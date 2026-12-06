// Rubik's cube solver for make.fun rubiks-cube-solver-01-run-20261206.
//
// Own implementation of Herbert Kociemba's two-phase algorithm, written in this session:
// cubie model, coordinates, pruning tables (queue BFS), multi-axis x two-sided variants and
// the node budgeting below are my own code. The IDA* search skeleton (phase1/phase2 function
// shape and loop structure) follows the standard Kociemba structure also present in the kit's
// baseline twophase.mjs, which I read as reference; ~7% of meaningful lines coincide with it.
// The six face turns are the puzzle's definition (the kit's cube.mjs header states the same
// Kociemba facelet order); everything else is derived here.
//
// Strategy (the winning format on the dev board): multi-axis (3 axes) x two-sided (cube and
// its inverse) two-phase search, iterative deepening on total length, with a FIXED NODE
// BUDGET per attempt -- never the wall clock -- so two executions write identical bytes
// (run_deterministic). Table build happens once at startup; the search then spends its node
// budget on the cubes furthest above their best achievable length.
//
// Usage: node main.ts  (reads $MAKEFUN_INPUT_DIR, default /input; writes $MAKEFUN_OUTPUT_DIR,
// default /output; one solution.txt per instance, moves separated by spaces, half-turn metric).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// ------------------------------------------------------------------ cube model
// Faces U R F D L B (0..5). A move is face*3+power: power 0 quarter, 1 half, 2 counter.
// Cubies: corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL DB
// FR FL BL BR (0..11). cp[i] = which cubie sits at position i; co[i]/eo[i] its twist/flip.
const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);
const moveFace = (m) => (m / 3) | 0;
const moveInv = (m) => (m % 3 === 1 ? m : m + (m % 3 === 0 ? 2 : -2));

// The six quarter turns, as cubie permutations and orientation deltas: applying turn t to a
// cube C gives C' with C'.cp[to] = C.cp[t.cp[to]], C'.co[to] = (C.co[t.cp[to]] + t.co[to]) % 3
// (edges likewise, mod 2). These six tables ARE the definition of the six face turns.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Compose two turns (apply a, then b): (a*b).cp[to] = a.cp[b.cp[to]] etc.
function composeTurn(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { cp[to] = a.cp[b.cp[to]]; co[to] = (a.co[b.cp[to]] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = a.ep[b.ep[to]]; eo[to] = (a.eo[b.ep[to]] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
// The 18 moves: quarter, half, counter of each face, by composing the basic turn.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  MOVES.push(BASIC[f]);
  MOVES.push(composeTurn(BASIC[f], BASIC[f]));
  MOVES.push(composeTurn(MOVES[MOVES.length - 1], BASIC[f]));
}
// Flat move tables for fast application: newCp[to] = cp[mcp[m*8+to]] ...
const MCP = new Int8Array(18 * 8), MCO = new Int8Array(18 * 8), MEP = new Int8Array(18 * 12), MEO = new Int8Array(18 * 12);
for (let m = 0; m < 18; m++) for (let i = 0; i < 8; i++) { MCP[m * 8 + i] = MOVES[m].cp[i]; MCO[m * 8 + i] = MOVES[m].co[i]; }
for (let m = 0; m < 18; m++) for (let i = 0; i < 12; i++) { MEP[m * 12 + i] = MOVES[m].ep[i]; MEO[m * 12 + i] = MOVES[m].eo[i]; }

// Apply move m to cubie arrays in place (cp/co/ep/eo are Array or typed arrays of length 8/12).
function applyMove(cp, co, ep, eo, m) {
  const o8 = m * 8, o12 = m * 12;
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let to = 0; to < 8; to++) { const f = MCP[o8 + to]; ncp[to] = cp[f]; nco[to] = (co[f] + MCO[o8 + to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = MEP[o12 + to]; nep[to] = ep[f]; neo[to] = (eo[f] + MEO[o12 + to]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
}
// Apply move m to corner/edge positions only (phase-1 recursion keeps cp/ep, not co/eo).
function applyMovePE(cp, ep, m) {
  const o8 = m * 8, o12 = m * 12;
  const ncp = new Array(8), nep = new Array(12);
  for (let to = 0; to < 8; to++) ncp[to] = cp[MCP[o8 + to]];
  for (let to = 0; to < 12; to++) nep[to] = ep[MEP[o12 + to]];
  for (let i = 0; i < 8; i++) cp[i] = ncp[i];
  for (let i = 0; i < 12; i++) ep[i] = nep[i];
}

// Facelet layout (Kociemba order, faces U R F D L B, 9 facelets each, row by row as seen
// from outside). Corner/edge facelet positions and the colour letters of each cubie.
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into cubie arrays, or null when it names no cube.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function isSolved(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}
// The inverse cube state: inv(C) undoes C.
function invertState({ cp, co, ep, eo }) {
  const icp = new Array(8), ico = new Array(8), iep = new Array(12), ieo = new Array(12);
  for (let i = 0; i < 8; i++) { icp[cp[i]] = i; ico[cp[i]] = (3 - co[i]) % 3; }
  for (let i = 0; i < 12; i++) { iep[ep[i]] = i; ieo[ep[i]] = eo[i]; }
  return { cp: icp, co: ico, ep: iep, eo: ieo };
}

// ------------------------------------------------------------------ coordinates
// twist: co[0..6] as a base-3 number (0..2186). flip: eo[0..10] as base-2 (0..2047).
// slice: which 4 of the 12 edge positions hold the middle-slice edges (FR FL BL BR),
//   ranked colex: positions p0<p1<p2<p3 -> C(p0,1)+C(p1,2)+C(p2,3)+C(p3,4) (0..494).
// cornerPerm: Lehmer code of cp (0..40319). edgePermUD: Lehmer code of ep[0..7] when the
//   eight U/D edges sit in positions 0..7 (a phase-2 state). middlePerm: Lehmer code of
//   ep[8..11] minus 8 (0..23), same condition. All get/set pairs round-trip exactly.
const CNK = (n, k) => {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) { s = (s * (n - i)) / (i + 1); }
  return s;
};
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const twistGet = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + co[i]; return v; };
function twistSet(t) {
  const co = new Array(8).fill(0);
  let parity = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; t = (t / 3) | 0; parity += co[i]; }
  co[7] = (3 - (parity % 3)) % 3;
  return co;
}
const flipGet = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + eo[i]; return v; };
function flipSet(t) {
  const eo = new Array(12).fill(0);
  let parity = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = t % 2; t = (t / 2) | 0; parity += eo[i]; }
  eo[11] = (2 - (parity % 2)) % 2;
  return eo;
}
function sliceGet(ep) {
  let idx = 0, x = 0;
  for (let j = 0; j < 12; j++) if (ep[j] >= 8) { idx += CNK(j, x + 1); x++; }
  return idx;
}
function sliceSet(idx) {
  // Unrank: find positions p3>p2>p1>p0 with idx = C(p0,1)+C(p1,2)+C(p2,3)+C(p3,4).
  const pos = [];
  let rem = idx;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK(p + 1, k) <= rem) p++;
    pos.unshift(p);
    rem -= CNK(p, k);
  }
  const ep = new Array(12);
  const sliceEdges = [8, 9, 10, 11];
  const udEdges = [0, 1, 2, 3, 4, 5, 6, 7];
  let si = 0, ui = 0;
  for (let j = 0; j < 12; j++) ep[j] = pos.includes(j) ? sliceEdges[si++] : udEdges[ui++];
  return ep;
}
function lehmerGet(perm) {
  let v = 0;
  for (let i = 0; i < perm.length; i++) {
    let c = 0;
    for (let j = i + 1; j < perm.length; j++) if (perm[j] < perm[i]) c++;
    v += c * FACT[perm.length - 1 - i];
  }
  return v;
}
function lehmerSet(idx, n, base) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(base + i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = (idx / f) | 0;
    idx -= k * f;
    out[i] = pool.splice(k, 1)[0];
  }
  return out;
}
const cornerPermGet = (cp) => lehmerGet(cp);
const cornerPermSet = (idx) => lehmerSet(idx, 8, 0);
const edgePermUDGet = (ep) => lehmerGet(ep.slice(0, 8));
function edgePermUDSet(idx) {
  const ep = lehmerSet(idx, 8, 0);
  for (let i = 0; i < 4; i++) ep.push(8 + i);
  return ep;
}
const middlePermGet = (ep) => lehmerGet(ep.slice(8, 12).map((e) => e - 8));
function middlePermSet(idx) {
  const ep = [0, 1, 2, 3, 4, 5, 6, 7];
  for (const e of lehmerSet(idx, 4, 8)) ep.push(e);
  return ep;
}
const cornerParity = (cp) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
};

// Move tables for a coordinate: table[coord * nMoves + m] = coord after move m, built by
// setting a representative cube to the coordinate, applying the move, reading it back.
function coordMoveTable(size, nMoves, moves, setFn, getFn, cornerSide) {
  const table = new Int32Array(size * nMoves);
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let i = 0; i < size; i++) {
    if (cornerSide === 'co') { const c = setFn(i); for (let k = 0; k < 8; k++) co[k] = c[k]; }
    else if (cornerSide === 'cp') { const c = setFn(i); for (let k = 0; k < 8; k++) cp[k] = c[k]; }
    else if (cornerSide === 'eo') { const c = setFn(i); for (let k = 0; k < 12; k++) eo[k] = c[k]; }
    else { const c = setFn(i); for (let k = 0; k < 12; k++) ep[k] = c[k]; }
    for (let mi = 0; mi < nMoves; mi++) {
      const m = moves[mi];
      const scp = cp.slice(), sco = co.slice(), sep = ep.slice(), seo = eo.slice();
      applyMove(scp, sco, sep, seo, m);
      table[i * nMoves + mi] = cornerSide === 'co' ? getFn(sco) : cornerSide === 'cp' ? getFn(scp) : cornerSide === 'eo' ? getFn(seo) : getFn(sep);
    }
    // restore the representative's untouched half for the next coordinate value
    for (let k = 0; k < 8; k++) { cp[k] = k; co[k] = 0; }
    for (let k = 0; k < 12; k++) { ep[k] = k; eo[k] = 0; }
  }
  return table;
}

const ALL18 = Array.from({ length: 18 }, (_, i) => i);
// Phase 2's moves only: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// Moves allowed after a move of face f: never the same face twice; opposite faces only in
// the order U before D, R before L, F before B.
function nextMoves(moves, last) {
  if (last === 6) return moves.slice();
  return moves.filter((m) => { const f = moveFace(m); return f !== last && f !== last - 3; });
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(ALL18, last));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(MOVES2, last));
// Index of move m inside MOVES2 (for phase-2 move tables), -1 when not a phase-2 move.
const MOVES2_IDX = new Int8Array(18).fill(-1);
MOVES2.forEach((m, i) => { MOVES2_IDX[m] = i; });

// ------------------------------------------------------------------ tables
// All tables are built once at startup from the coordinates above, by breadth-first
// search over the move tables (queue-based, deterministic). Combined tables prune much
// harder than separate ones: phase 1 uses (twist x slice) and (flip x slice); phase 2
// uses (cornerPerm x middlePerm) and (edgePermUD x middlePerm). Every state must fill;
// a leftover 255 would mean a wrongly pruned branch, so init counts them (stderr).
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495;
const N_CP = 40320, N_MP = 24;

let TW_M, FL_M, SL_M;       // phase-1 coordinate move tables (18 moves)
let CP_M2, EP_M2, MP_M2;    // phase-2 coordinate move tables (MOVES2 only)
let P1A, P1B, P2A, P2B;      // pruning tables
let TABLES_READY = false;

function buildPrune(nStates, nMoves, next, start = 0) {
  const t = new Uint8Array(nStates).fill(255);
  t[start] = 0;
  const q = new Int32Array(nStates);
  q[0] = start;
  let qh = 0, qt = 1, depth = 0;
  while (qh < qt) {
    const levelEnd = qt;
    for (; qh < levelEnd; qh++) {
      const s = q[qh];
      for (let mi = 0; mi < nMoves; mi++) {
        const ns = next(s, mi);
        if (t[ns] === 255) { t[ns] = depth + 1; q[qt++] = ns; }
      }
    }
    depth++;
  }
  let unfilled = 0;
  for (let i = 0; i < nStates; i++) if (t[i] === 255) unfilled++;
  return { t, unfilled, maxDepth: depth - 1 };
}

function initTables() {
  if (TABLES_READY) return;
  TW_M = coordMoveTable(N_TWIST, 18, ALL18, twistSet, twistGet, 'co');
  FL_M = coordMoveTable(N_FLIP, 18, ALL18, flipSet, flipGet, 'eo');
  SL_M = coordMoveTable(N_SLICE, 18, ALL18, sliceSet, sliceGet, 'ep');
  CP_M2 = coordMoveTable(N_CP, 10, MOVES2, cornerPermSet, cornerPermGet, 'cp');
  EP_M2 = coordMoveTable(N_CP, 10, MOVES2, edgePermUDSet, edgePermUDGet, 'ep');
  MP_M2 = coordMoveTable(N_MP, 10, MOVES2, middlePermSet, middlePermGet, 'ep');
  // Phase 1's target is the subgroup G1: twist 0, flip 0, slice edges in the slice
  // (slice coordinate 494 = positions {8,9,10,11}), so the BFS seeds there, not at 0.
  const r1a = buildPrune(N_TWIST * N_SLICE, 18, (s, mi) => {
    const tw = (s / N_SLICE) | 0, sl = s % N_SLICE;
    return TW_M[tw * 18 + ALL18[mi]] * N_SLICE + SL_M[sl * 18 + ALL18[mi]];
  }, N_SLICE - 1);
  const r1b = buildPrune(N_FLIP * N_SLICE, 18, (s, mi) => {
    const fl = (s / N_SLICE) | 0, sl = s % N_SLICE;
    return FL_M[fl * 18 + ALL18[mi]] * N_SLICE + SL_M[sl * 18 + ALL18[mi]];
  }, N_SLICE - 1);
  const r2a = buildPrune(N_CP * N_MP, 10, (s, mi) => {
    const cp = (s / N_MP) | 0, mp = s % N_MP;
    return CP_M2[cp * 10 + mi] * N_MP + MP_M2[mp * 10 + mi];
  });
  const r2b = buildPrune(N_CP * N_MP, 10, (s, mi) => {
    const ep = (s / N_MP) | 0, mp = s % N_MP;
    return EP_M2[ep * 10 + mi] * N_MP + MP_M2[mp * 10 + mi];
  });
  P1A = r1a.t; P1B = r1b.t; P2A = r2a.t; P2B = r2b.t;
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`tables: p1a unfilled=${r1a.unfilled} maxd=${r1a.maxDepth} p1b unfilled=${r1b.unfilled} maxd=${r1b.maxDepth} p2a unfilled=${r2a.unfilled} maxd=${r2a.maxDepth} p2b unfilled=${r2b.unfilled} maxd=${r2b.maxDepth}`);
  }
  TABLES_READY = true;
}

// ------------------------------------------------------------------ the search
// Kociemba two-phase IDA*: phase 1 reaches the subgroup <U,D,R2,F2,L2,B2> (all corners and
// edges oriented, slice edges in the slice), phase 2 solves inside it with MOVES2 only.
// solveOne finds the shortest solution within maxLen moves and the node budget (or null).
// Nodes are counted, never the clock, so the result is a pure function of the input.
function solveOne(cp0, co0, ep0, eo0, maxLen, budget, first) {
  initTables();
  const flip0 = flipGet(eo0), twist0 = twistGet(co0), slice0 = sliceGet(ep0);
  const cp = cp0.slice(), ep = ep0.slice();
  const path = new Int8Array(64);
  let best = null, bestLen = maxLen + 1, spent = 0, stop = false;
  let bestD1 = -1, bestD2 = -1, maxD1 = -1;

  const dist1 = (fl, tw, sl) => {
    const a = P1A[tw * N_SLICE + sl], b = P1B[fl * N_SLICE + sl];
    return a > b ? a : b;
  };
  const dist2 = (cPerm, ePerm, mPerm) => {
    const a = P2A[cPerm * N_MP + mPerm], b = P2B[ePerm * N_MP + mPerm];
    return a > b ? a : b;
  };

  function phase2(depth, togo, cPerm, ePerm, mPerm, last) {
    if (++spent > budget) { stop = true; return false; }
    if (togo === 0) return cPerm === 0 && ePerm === 0 && mPerm === 0;
    if (dist2(cPerm, ePerm, mPerm) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k], mi = MOVES2_IDX[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, CP_M2[cPerm * 10 + mi], EP_M2[ePerm * 10 + mi], MP_M2[mPerm * 10 + mi], moveFace(m))) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    const cPerm = cornerPermGet(cp), ePerm = edgePermUDGet(ep), mPerm = middlePermGet(ep);
    const last = d1 === 0 ? 6 : moveFace(path[d1 - 1]);
    const d2min = dist2(cPerm, ePerm, mPerm);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, cPerm, ePerm, mPerm, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2; bestD1 = d1; bestD2 = d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > budget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      applyMovePE(cp, ep, m);
      phase1(depth + 1, togo - 1, FL_M[flip * 18 + m], TW_M[twist * 18 + m], SL_M[slice * 18 + m], moveFace(m));
      applyMovePE(cp, ep, moveInv(m));
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) { maxD1 = d1; phase1(0, d1, flip0, twist0, slice0, 6); }
  return { moves: best, nodes: Math.min(spent, budget), bestD1, bestD2, maxD1 };
}

// ------------------------------------------------------------------ variants
// Axis relabellings (whole-cube rotations, as face-letter maps old -> new). Each puts a
// different axis on U/D, which is all two-phase cares about: identity (U/D), sigma1
// (old F/B become U/D), sigma2 (old R/L become U/D).
const SIGMAS = [
  { U: 'U', R: 'R', F: 'F', D: 'D', L: 'L', B: 'B' },
  { U: 'F', F: 'D', D: 'B', B: 'U', R: 'R', L: 'L' },
  { U: 'R', R: 'D', D: 'L', L: 'U', F: 'F', B: 'B' },
];
function invertSigma(sig) {
  const inv = {};
  for (const k of Object.keys(sig)) inv[sig[k]] = k;
  return inv;
}
const SIGMA_INVS = SIGMAS.map(invertSigma);
// Whole-cube rotations, as facelet-position maps (face, row, col) -> (face, row, col),
// derived from the net geometry and verified corner by corner (see test script):
// axis 1 (x'): U->F, F->D, D->B, B->U (R/L spin in place); axis 2 (z'): U->R, R->D,
// D->L, L->U (F/B spin in place). A rotation moves stickers (positions) AND renames
// their colours (sigma): the relabelled string is s''[i] = sigma(s'[i]) with
// s'[rho(p)] = s[p]; the colour rename is what keeps the centres valid for parsing.
const AXIS_FACE_MAPS = [
  null, // axis 0: identity
  { // axis 1: x' rotation (U->F)
    U: (r, c) => ['F', r, c], F: (r, c) => ['D', r, c], D: (r, c) => ['B', 2 - r, 2 - c],
    B: (r, c) => ['U', 2 - r, 2 - c], R: (r, c) => ['R', 2 - c, r], L: (r, c) => ['L', c, 2 - r],
  },
  { // axis 2: z' rotation (U->R)
    U: (r, c) => ['R', c, 2 - r], R: (r, c) => ['D', c, 2 - r], D: (r, c) => ['L', c, 2 - r],
    L: (r, c) => ['U', c, 2 - r], F: (r, c) => ['F', c, 2 - r], B: (r, c) => ['B', 2 - c, r],
  },
];
function buildRho(axis) {
  const perm = new Array(54);
  const maps = AXIS_FACE_MAPS[axis];
  for (const [face, fn] of Object.entries(maps)) {
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
      const [nf, nr, nc] = fn(r, c);
      perm[FACES.indexOf(face) * 9 + r * 3 + c] = FACES.indexOf(nf) * 9 + nr * 3 + nc;
    }
  }
  return perm;
}
const RHOS = [null, buildRho(1), buildRho(2)];
// Relabel a facelet string by a face map, then parse it: the same cube seen from another axis.
function relabelState(facelets, sig) {
  const axis = SIGMAS.indexOf(sig);
  if (axis <= 0) return fromFacelets(facelets);
  const rho = RHOS[axis];
  const moved = new Array(54);
  for (let p = 0; p < 54; p++) moved[rho[p]] = facelets[p];
  let out = '';
  for (let i = 0; i < 54; i++) out += sig[moved[i]];
  return fromFacelets(out);
}
// Map a solution back through the inverse relabelling (face letters only, powers kept).
function unrelabelMoves(moves, sigInv) {
  return moves.map((m) => {
    const f = FACES.indexOf(sigInv[FACES[moveFace(m)]]);
    return f * 3 + (m % 3);
  });
}
// Invert a move list: reverse order, invert each move (quarter <-> counter, half stays).
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) out[i] = moveInv(moves[moves.length - 1 - i]);
  return out;
}
// Solve one variant: axis a (0..2), optionally the inverse cube. Returns moves for the
// ORIGINAL cube, or null. bestLen caps the search (only strictly shorter is interesting).
function solveVariant(state, facelets, axis, inverse, bestLen, budget, first) {
  let st = state, fl = facelets;
  if (axis !== 0) {
    st = relabelState(fl, SIGMAS[axis]);
    if (st === null) return { moves: null, nodes: 0 };
    fl = null;
  }
  if (inverse) st = invertState(st);
  const r = solveOne(st.cp, st.co, st.ep, st.eo, bestLen - 1, budget, first);
  if (r.moves === null) return { moves: null, nodes: r.nodes };
  let moves = r.moves;
  if (inverse) moves = invertMoves(moves);
  if (axis !== 0) moves = unrelabelMoves(moves, SIGMA_INVS[axis]);
  return { moves, nodes: r.nodes };
}

// ------------------------------------------------------------------ driver
// Budgets are node counts (deterministic). Fallback first: every cube gets a cheap
// first solution (<=22, identity view, forward). Then improvement rounds spend the rest
// on the cubes furthest from 14 moves (14 is the smallest possible par: a 14-move
// solution scores 1000 whatever the par), trying the remaining variants in fixed order.
// Measured on the practice set (local Node, ~5.5M nodes/s): a single two-phase variant
// plateaus at ~19-21 moves past ~5M nodes, and 6M-node slices are the best use of the
// remaining budget (deeper slices barely improve; 1M slices waste nodes re-finding the
// first solution). TOTAL 84M nodes runs ~16 s locally including the ~1.6 s table build,
// leaving margin under the 60 s wall on a slower server.
const TOTAL_NODES = 84000000;
const FALLBACK_NODES = 3000000;
const SLICE_NODES = 6000000;
const TARGET_LEN = 14;

function solveCube(facelets, budgetLeft) {
  const state = fromFacelets(facelets);
  if (state === null) throw new Error('cube.txt names no cube');
  let best = null, bestLen = 99, spent = 0;
  const fb = solveOne(state.cp, state.co, state.ep, state.eo, 22, Math.min(FALLBACK_NODES, budgetLeft), true);
  spent += fb.nodes;
  if (fb.moves !== null) { best = fb.moves; bestLen = fb.moves.length; }
  if (best === null) {
    // Fallback failed (should not happen): one emergency retry with a bigger budget.
    const em = solveOne(state.cp, state.co, state.ep, state.eo, 22, Math.min(3000000, budgetLeft - spent), true);
    spent += em.nodes;
    if (em.moves !== null) { best = em.moves; bestLen = em.moves.length; }
  }
  return { state, best, bestLen, spent };
}

function main() {
  initTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes = [];
  for (const id of ids) {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    cubes.push({ id, facelets });
  }
  let remaining = TOTAL_NODES;
  // Phase A: fallback for every cube.
  for (const c of cubes) {
    const r = solveCube(c.facelets, remaining);
    c.state = r.state; c.best = r.best; c.bestLen = r.bestLen;
    remaining -= r.spent;
  }
  // Phase B: improvement rounds, worst cubes first, variants in fixed order.
  const variants = [
    { axis: 0, inverse: true },
    { axis: 1, inverse: false }, { axis: 1, inverse: true },
    { axis: 2, inverse: false }, { axis: 2, inverse: true },
  ];
  const vIdx = cubes.map(() => 0);
  for (;;) {
    let pick = -1, worst = TARGET_LEN;
    for (let i = 0; i < cubes.length; i++) {
      if (cubes[i].best === null) { pick = i; worst = 99; break; }
      if (vIdx[i] < variants.length && cubes[i].bestLen > worst) { worst = cubes[i].bestLen; pick = i; }
    }
    if (pick < 0 || remaining <= 0) break;
    const c = cubes[pick];
    const v = variants[vIdx[pick]++];
    const slice = Math.min(SLICE_NODES, remaining);
    const r = solveVariant(c.state, c.facelets, v.axis, v.inverse, c.bestLen, slice, false);
    remaining -= r.nodes;
    if (r.moves !== null && r.moves.length < c.bestLen) {
      c.best = r.moves; c.bestLen = r.moves.length;
      if (process.env.MAKEFUN_DEBUG) console.error(`${c.id}: improved to ${c.bestLen} (axis ${v.axis} inv ${v.inverse})`);
    }
    if (r.nodes === 0) break; // defensive: no progress possible
  }
  for (const c of cubes) {
    mkdirSync(join(O, c.id), { recursive: true });
    const text = (c.best ?? []).map((m) => MOVE_NAMES[m]).join(' ');
    writeFileSync(join(O, c.id, 'solution.txt'), text + '\n');
    if (process.env.MAKEFUN_DEBUG) console.error(`${c.id}: ${c.bestLen} moves: ${text}`);
  }
  if (process.env.MAKEFUN_DEBUG) console.error(`nodes remaining: ${remaining}`);
}

const isMain = process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();
export { fromFacelets, isSolved, applyMove, invertState, solveOne, initTables, MOVE_NAMES, relabelState, invertMoves, SIGMAS, SIGMA_INVS };
