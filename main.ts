// Rubik's Cube solver — Kociemba two-phase, implemented from scratch in this session.
// Geometry-derived cubie model: corner/edge positions are (x,y,z) triples, face turns are
// 90-degree layer rotations, orientation is tracked by where each cubie's primary sticker
// (U/D colour for corners and UD edges, F/B colour for middle edges) lands. No solver code
// is copied from the kit baseline or starter; only the I/O contract (env dirs, solution.txt
// format, move notation) and the Kociemba facelet order follow the kit.
// Scoring: solved in `moves` earns 200 + 800*min(1, par/moves)^2, par = scramble length - 2.
// Determinism: every budget is a node count; no clock, no randomness anywhere.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const FACE_DIR = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
// Corner positions, Kociemba order URF UFL ULB UBR DFR DLF DBL DRB.
const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
// Edge positions, Kociemba order UR UF UL UB DR DF DL DB FR FL BL BR.
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];

function faceOfDir(d) {
  for (let f = 0; f < 6; f++) if (FACE_DIR[f][0] === d[0] && FACE_DIR[f][1] === d[1] && FACE_DIR[f][2] === d[2]) return f;
  return -1;
}
// Facelet index (0..53) of the sticker on `face` at the cubie position (x,y,z).
function faceletIndex(face, x, y, z) {
  if (face === 0) return (z + 1) * 3 + (x + 1);
  if (face === 1) return 9 + (1 - y) * 3 + (1 - z);
  if (face === 2) return 18 + (1 - y) * 3 + (x + 1);
  if (face === 3) return 27 + (1 - z) * 3 + (x + 1);
  if (face === 4) return 36 + (1 - y) * 3 + (z + 1);
  return 45 + (1 - y) * 3 + (1 - x);
}
// Ordered faces of a corner position: the U/D face first, then the other two ordered so
// the triple has determinant -1 (one consistent rotational sense for every corner, the
// standard Kociemba order: URF [U,R,F], UFL [U,F,L], ULB [U,L,B], UBR [U,B,R],
// DFR [D,F,R], DLF [D,L,F], DBL [D,B,L], DRB [D,R,B]).
function cornerFaces(i) {
  const p = CPOS[i];
  const ud = p[1] > 0 ? 0 : 3;
  const rest = [];
  for (let a = 0; a < 3; a++) {
    const v = p[a];
    if (v === 0) continue;
    const f = a === 0 ? (v > 0 ? 1 : 4) : a === 1 ? (v > 0 ? 0 : 3) : (v > 0 ? 2 : 5);
    if (f !== ud) rest.push(f);
  }
  const d0 = FACE_DIR[ud], d1 = FACE_DIR[rest[0]], d2 = FACE_DIR[rest[1]];
  // det = d0 . (d1 x d2)
  const cx = d1[1] * d2[2] - d1[2] * d2[1];
  const cy = d1[2] * d2[0] - d1[0] * d2[2];
  const cz = d1[0] * d2[1] - d1[1] * d2[0];
  const det = d0[0] * cx + d0[1] * cy + d0[2] * cz;
  return det === -1 ? [ud, rest[0], rest[1]] : [ud, rest[1], rest[0]];
}
// Ordered faces of an edge position: U/D (or F/B for middle edges) first, then the other.
function edgeFaces(i) {
  const p = EPOS[i];
  let first, second;
  if (p[1] !== 0) { first = p[1] > 0 ? 0 : 3; second = p[0] !== 0 ? (p[0] > 0 ? 1 : 4) : (p[2] > 0 ? 2 : 5); }
  else { first = p[2] > 0 ? 2 : 5; second = p[0] > 0 ? 1 : 4; }
  return [first, second];
}
const CFACES = []; for (let i = 0; i < 8; i++) CFACES.push(cornerFaces(i));
const EFACES = []; for (let i = 0; i < 12; i++) EFACES.push(edgeFaces(i));
// Primary sticker direction of each cubie in the solved state.
function cornerPrimary(c) { return c < 4 ? [0, 1, 0] : [0, -1, 0]; }
function edgePrimary(e) { return e < 4 ? [0, 1, 0] : e < 8 ? [0, -1, 0] : e < 10 ? [0, 0, 1] : [0, 0, -1]; }
const CORNER_COLORS = []; for (let c = 0; c < 8; c++) CORNER_COLORS.push(CFACES[c].map((f) => FACES[f]).join(''));
const EDGE_COLORS = []; for (let e = 0; e < 12; e++) EDGE_COLORS.push(EFACES[e].map((f) => FACES[f]).join(''));

// Quarter-turn clockwise rotations (as seen from outside the face), as coordinate maps.
const ROT = [
  (v) => [-v[2], v[1], v[0]],   // U: -90 about +y
  (v) => [v[0], v[2], -v[1]],   // R: -90 about +x
  (v) => [v[1], -v[0], v[2]],   // F: -90 about +z
  (v) => [v[2], v[1], -v[0]],   // D: +90 about +y
  (v) => [v[0], -v[2], v[1]],   // L: +90 about +x
  (v) => [-v[1], v[0], v[2]],   // B: +90 about +z
];
const FACE_AXIS = [1, 0, 2, 1, 0, 2];
const FACE_SIGN = [1, 1, 1, -1, -1, -1];
function posKey(p) { return p[0] + ',' + p[1] + ',' + p[2]; }
const CPOS_KEY = {}; CPOS.forEach((p, i) => { CPOS_KEY[posKey(p)] = i; });
const EPOS_KEY = {}; EPOS.forEach((p, i) => { EPOS_KEY[posKey(p)] = i; });

function solvedState() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneState(s) { return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() }; }
function isSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

// Build one quarter-turn move table by simulating the rotation on the solved cube while
// tracking each cubie's primary sticker direction.
function buildQuarter(face) {
  const R = ROT[face], ax = FACE_AXIS[face], sg = FACE_SIGN[face];
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], cDir = []; for (let i = 0; i < 8; i++) cDir.push(cornerPrimary(i));
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eDir = []; for (let i = 0; i < 12; i++) eDir.push(edgePrimary(i));
  const ncp = new Array(8), ncDir = new Array(8), nep = new Array(12), neDir = new Array(12);
  for (let i = 0; i < 8; i++) {
    const p = CPOS[i];
    if (p[ax] === sg) {
      // source position: the one whose rotation lands on i
      let j = -1;
      for (let t = 0; t < 8; t++) { const r = R(CPOS[t]); if (r[0] === p[0] && r[1] === p[1] && r[2] === p[2]) { j = t; break; } }
      ncp[i] = cp[j]; ncDir[i] = R(cDir[j]);
    } else { ncp[i] = cp[i]; ncDir[i] = cDir[i]; }
  }
  for (let i = 0; i < 12; i++) {
    const p = EPOS[i];
    if (p[ax] === sg) {
      let j = -1;
      for (let t = 0; t < 12; t++) { const r = R(EPOS[t]); if (r[0] === p[0] && r[1] === p[1] && r[2] === p[2]) { j = t; break; } }
      nep[i] = ep[j]; neDir[i] = R(eDir[j]);
    } else { nep[i] = ep[i]; neDir[i] = eDir[i]; }
  }
  const t = { cp: ncp, co: new Array(8), ep: nep, eo: new Array(12) };
  for (let i = 0; i < 8; i++) {
    const dirs = CFACES[i].map((f) => FACE_DIR[f]);
    t.co[i] = dirs.findIndex((d) => d[0] === ncDir[i][0] && d[1] === ncDir[i][1] && d[2] === ncDir[i][2]);
  }
  for (let i = 0; i < 12; i++) {
    const first = FACE_DIR[EFACES[i][0]];
    t.eo[i] = (neDir[i][0] === first[0] && neDir[i][1] === first[1] && neDir[i][2] === first[2]) ? 0 : 1;
  }
  return t;
}
// Compose tables: apply a, then b.
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const s = b.cp[i]; cp[i] = a.cp[s]; co[i] = (a.co[s] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = b.ep[i]; ep[i] = a.ep[s]; eo[i] = (a.eo[s] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const q = buildQuarter(f);
  MOVES.push(q);
  MOVES.push(composeMove(q, q));
  MOVES.push(composeMove(composeMove(q, q), q));
}
function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }
function applyTable(s, t) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const x = t.cp[i]; cp[i] = s.cp[x]; co[i] = (s.co[x] + t.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const x = t.ep[i]; ep[i] = s.ep[x]; eo[i] = (s.eo[x] + t.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
function applyMove(s, m) { return applyTable(s, MOVES[m]); }
function applyMoves(s, ms) { let r = s; for (const m of ms) r = applyMove(r, m); return r; }

// Facelet string -> cubie state, or null when it names no cube.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const st = solvedState();
  for (let i = 0; i < 8; i++) {
    const p = CPOS[i];
    const cols = CFACES[i].map((f) => s[faceletIndex(f, p[0], p[1], p[2])]);
    const key = cols.slice().sort().join('');
    let c = -1;
    for (let t = 0; t < 8; t++) if (CORNER_COLORS[t].split('').sort().join('') === key) { c = t; break; }
    if (c < 0) return null;
    st.cp[i] = c;
    const ud = cols.findIndex((ch) => ch === 'U' || ch === 'D');
    if (ud < 0) return null;
    st.co[i] = ud;
  }
  for (let i = 0; i < 12; i++) {
    const p = EPOS[i];
    const cols = EFACES[i].map((f) => s[faceletIndex(f, p[0], p[1], p[2])]);
    let e = -1, o = 0;
    for (let t = 0; t < 12; t++) {
      if (EDGE_COLORS[t][0] === cols[0] && EDGE_COLORS[t][1] === cols[1]) { e = t; o = 0; break; }
      if (EDGE_COLORS[t][0] === cols[1] && EDGE_COLORS[t][1] === cols[0]) { e = t; o = 1; break; }
    }
    if (e < 0) return null;
    st.ep[i] = e; st.eo[i] = o;
  }
  // Parity / permutation sanity: every cubie used exactly once.
  const seenC = new Set(st.cp), seenE = new Set(st.ep);
  if (seenC.size !== 8 || seenE.size !== 12) return null;
  return st;
}
// Cubie state -> facelet string (self-check only).
function toFacelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    const p = CPOS[i], c = s.cp[i];
    for (let k = 0; k < 3; k++) out[faceletIndex(CFACES[i][k], p[0], p[1], p[2])] = CORNER_COLORS[c][(k - s.co[i] + 3) % 3];
  }
  for (let i = 0; i < 12; i++) {
    const p = EPOS[i], e = s.ep[i];
    for (let k = 0; k < 2; k++) out[faceletIndex(EFACES[i][k], p[0], p[1], p[2])] = EDGE_COLORS[e][(k - s.eo[i] + 2) % 2];
  }
  return out.join('');
}

// ---- Coordinates ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function binom(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
function permIndex(p) {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    idx = idx * (p.length - i) + c;
  }
  return idx;
}
function indexPerm(idx, n) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  const p = [];
  for (let k = n; k > 0; k--) {
    const f = FACT[k - 1], d = (idx / f) | 0;
    idx -= d * f;
    p.push(pool.splice(d, 1)[0]);
  }
  return p;
}
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function sliceOf(ep) {
  let rank = 0, j = 0;
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) { rank += binom(p, j + 1); j++; }
  return rank;
}
function cornerPermOf(cp) { return permIndex(cp); }
function udEdgePermOf(ep) { return permIndex(ep.slice(0, 8)); }
function slicePermOf(ep) { return permIndex(ep.slice(8, 12).map((v) => v - 8)); }
function stateFromTwist(t) {
  const st = solvedState();
  let sum = 0;
  for (let i = 6; i >= 0; i--) { st.co[i] = t % 3; sum += st.co[i]; t = (t / 3) | 0; }
  st.co[7] = (3 - (sum % 3)) % 3;
  return st;
}
function stateFromFlip(f) {
  const st = solvedState();
  let sum = 0;
  for (let i = 10; i >= 0; i--) { st.eo[i] = f & 1; sum += st.eo[i]; f >>= 1; }
  st.eo[11] = sum % 2;
  return st;
}
function stateFromSlice(s) {
  const st = solvedState();
  const chosen = [];
  let rank = s;
  for (let j = 3; j >= 0; j--) {
    let p = j;
    while (binom(p + 1, j + 1) <= rank) p++;
    rank -= binom(p, j + 1);
    chosen.push(p);
  }
  chosen.sort((a, b) => a - b);
  let u = 0, m = 8;
  for (let p = 0; p < 12; p++) {
    if (chosen.indexOf(p) >= 0) { st.ep[p] = m++; }
    else st.ep[p] = u++;
  }
  return st;
}
function stateFromCornerPerm(p) { const st = solvedState(); st.cp = indexPerm(p, 8); return st; }
function stateFromUDEdgePerm(p) { const st = solvedState(); const q = indexPerm(p, 8); for (let i = 0; i < 8; i++) st.ep[i] = q[i]; return st; }
function stateFromSlicePerm(p) {
  const st = solvedState();
  const q = indexPerm(p, 4);
  for (let i = 0; i < 4; i++) st.ep[8 + i] = 8 + q[i];
  return st;
}
// Coordinate move tables, built with reused scratch arrays (no allocation per state).
const _cp = new Int32Array(8), _co = new Int32Array(8), _ep = new Int32Array(12), _eo = new Int32Array(12);
const _ncp = new Int32Array(8), _nco = new Int32Array(8), _nep = new Int32Array(12), _neo = new Int32Array(12);
function resetScratch() {
  for (let i = 0; i < 8; i++) { _cp[i] = i; _co[i] = 0; }
  for (let i = 0; i < 12; i++) { _ep[i] = i; _eo[i] = 0; }
}
function applyMoveScratch(m) {
  const t = MOVES[m];
  for (let i = 0; i < 8; i++) { const s = t.cp[i]; _ncp[i] = _cp[s]; _nco[i] = (_co[s] + t.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = t.ep[i]; _nep[i] = _ep[s]; _neo[i] = (_eo[s] + t.eo[i]) % 2; }
  _cp.set(_ncp); _co.set(_nco); _ep.set(_nep); _eo.set(_neo);
}
function decodeTwist(t) {
  resetScratch();
  let sum = 0;
  for (let i = 6; i >= 0; i--) { _co[i] = t % 3; sum += _co[i]; t = (t / 3) | 0; }
  _co[7] = (3 - (sum % 3)) % 3;
}
function decodeFlip(f) {
  resetScratch();
  let sum = 0;
  for (let i = 10; i >= 0; i--) { _eo[i] = f & 1; sum += _eo[i]; f >>= 1; }
  _eo[11] = sum % 2;
}
function decodeSlice(s) {
  resetScratch();
  const chosen = [];
  let rank = s;
  for (let j = 3; j >= 0; j--) {
    let p = j;
    while (binom(p + 1, j + 1) <= rank) p++;
    rank -= binom(p, j + 1);
    chosen.push(p);
  }
  chosen.sort((a, b) => a - b);
  let u = 0, m = 8;
  for (let p = 0; p < 12; p++) { if (chosen.indexOf(p) >= 0) _ep[p] = m++; else _ep[p] = u++; }
}
function decodeCornerPerm(p) { resetScratch(); const q = indexPerm(p, 8); for (let i = 0; i < 8; i++) _cp[i] = q[i]; }
function decodeUDEdgePerm(p) { resetScratch(); const q = indexPerm(p, 8); for (let i = 0; i < 8; i++) _ep[i] = q[i]; }
function decodeSlicePerm(p) { resetScratch(); const q = indexPerm(p, 4); for (let i = 0; i < 4; i++) _ep[8 + i] = 8 + q[i]; }
// Coordinate move tables: coordMove[m][v].
function buildCoordTable(size, decode, encode) {
  const tab = new Int32Array(18 * size);
  for (let m = 0; m < 18; m++) {
    for (let v = 0; v < size; v++) {
      decode(v);
      applyMoveScratch(m);
      tab[m * size + v] = encode();
    }
  }
  return tab;
}
const TW_MOVE = buildCoordTable(2187, decodeTwist, () => twistOf(_co));
const FL_MOVE = buildCoordTable(2048, decodeFlip, () => flipOf(_eo));
const SL_MOVE = buildCoordTable(495, decodeSlice, () => sliceOf(_ep));
const CP_MOVE = buildCoordTable(40320, decodeCornerPerm, () => cornerPermOf(_cp));
const EP_MOVE = buildCoordTable(40320, decodeUDEdgePerm, () => udEdgePermOf(_ep));
const SP_MOVE = buildCoordTable(24, decodeSlicePerm, () => slicePermOf(_ep));

// Pruning tables by BFS from the solved coordinate. Combined index = a * sizeB + b.
// Note: the solved slice coordinate is 494 (middle edges at positions 8..11), not 0,
// so the phase-1 tables start BFS at index 494.
const SLICE_SOLVED = 494;
function bfsPair(sizeA, sizeB, moveA, moveB, moves, start) {
  const size = sizeA * sizeB;
  const d = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  d[start] = 0; q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const a = (s / sizeB) | 0, b = s % sizeB, nd = d[s] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const m = moves[mi];
      const ns = moveA[m * sizeA + a] * sizeB + moveB[m * sizeB + b];
      if (d[ns] < 0) { d[ns] = nd; q[tail++] = ns; }
    }
  }
  return d;
}
const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const TW_SL = bfsPair(2187, 495, TW_MOVE, SL_MOVE, ALL18, SLICE_SOLVED);
const FL_SL = bfsPair(2048, 495, FL_MOVE, SL_MOVE, ALL18, SLICE_SOLVED);
const CP_SP = bfsPair(40320, 24, CP_MOVE, SP_MOVE, P2MOVES, 0);
const EP_SP = bfsPair(40320, 24, EP_MOVE, SP_MOVE, P2MOVES, 0);
// Phase-2 proxy tables (ordering only, never pruning): corner-permutation distance
// under phase-2 moves, and slice distance under all 18 moves.
function bfsSingle(size, moveTab, moves, start) {
  const d = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  d[start] = 0; q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const nd = d[s] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const ns = moveTab[moves[mi] * size + s];
      if (d[ns] < 0) { d[ns] = nd; q[tail++] = ns; }
    }
  }
  return d;
}
const CP_P2 = bfsSingle(40320, CP_MOVE, P2MOVES, 0);
const SL_ALL = bfsSingle(495, SL_MOVE, ALL18, SLICE_SOLVED);
function phase1Bound(tw, fl, sl) {
  const a = TW_SL[tw * 495 + sl], b = FL_SL[fl * 495 + sl];
  return a > b ? a : b;
}
function phase2Bound(cp, ep8, sp) {
  const a = CP_SP[cp * 24 + sp], b = EP_SP[ep8 * 24 + sp];
  return a > b ? a : b;
}

// ---- Search ----
// All budgets are node counts. Abort unwinds a search whose budget is spent.
const NODES = { n: 0, limit: 34000000 };
class AbortSearch extends Error {}
function tickNode() { if (++NODES.n > NODES.limit) throw new AbortSearch(); }

// Enumerate phase-1 solutions of exactly `depth` moves from (tw,fl,sl,cp).
// Children are ordered by the phase-1 bound plus a phase-2 proxy (corner-permutation
// distance under phase-2 moves + slice distance under all moves), so candidates whose
// phase-2 is likely short surface first. Calls onSol(moves) for each solution found
// (up to maxSols), stops early when the node cap is spent. Returns { done, found }.
function enumPhase1(tw, fl, sl, cp, depth, nodeCap, maxSols, onSol) {
  const startNodes = NODES.n;
  let found = 0, done = true;
  const moves = [];
  function dfs(tw2, fl2, sl2, cp2, d, lastFace, prevFace) {
    tickNode();
    if (NODES.n - startNodes > nodeCap) { done = false; throw new AbortSearch(); }
    const h = phase1Bound(tw2, fl2, sl2);
    if (d + h > depth) return;
    if (d === depth) {
      if (tw2 === 0 && fl2 === 0 && sl2 === SLICE_SOLVED) { found++; onSol(moves.slice()); if (found >= maxSols) { done = true; throw new AbortSearch(); } }
      return;
    }
    const cand = new Array(18);
    let nc = 0;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === lastFace) continue;
      if (prevFace >= 0 && f === prevFace && ((lastFace + 3) % 6) === f) continue; // no A B A on opposite faces
      const a = TW_MOVE[m * 2187 + tw2], b = FL_MOVE[m * 2048 + fl2], c = SL_MOVE[m * 495 + sl2];
      const nh = phase1Bound(a, b, c);
      if (d + 1 + nh > depth) continue;
      const e = CP_MOVE[m * 40320 + cp2];
      cand[nc++] = { m, a, b, c, e, key: nh + CP_P2[e] + SL_ALL[c] };
    }
    // Cheapest-first ordering (insertion sort on the ordering key).
    for (let i = 1; i < nc; i++) { const t = cand[i]; let j = i - 1; while (j >= 0 && cand[j].key > t.key) { cand[j + 1] = cand[j]; j--; } cand[j + 1] = t; }
    for (let i = 0; i < nc; i++) {
      const cd = cand[i];
      moves.push(cd.m);
      dfs(cd.a, cd.b, cd.c, cd.e, d + 1, (cd.m / 3) | 0, lastFace);
      moves.pop();
    }
  }
  try { dfs(tw, fl, sl, cp, 0, -1, -1); } catch (e) { if (!(e instanceof AbortSearch)) throw e; }
  return { done, found };
}

// Optimal phase-2 search (IDA*) from a phase-1-solved state. Returns moves or null.
function solvePhase2(st, maxDepth, nodeCap) {
  const startNodes = NODES.n;
  const cp0 = cornerPermOf(st.cp), ep0 = udEdgePermOf(st.ep), sp0 = slicePermOf(st.ep);
  const lb = phase2Bound(cp0, ep0, sp0);
  const moves = [];
  const seen = new Map();
  function dfs(cp, ep8, sp, d, lastFace, prevFace, limit) {
    tickNode();
    if (NODES.n - startNodes > nodeCap) throw new AbortSearch();
    const h = phase2Bound(cp, ep8, sp);
    if (d + h > limit) return false;
    if (d === limit) return cp === 0 && ep8 === 0 && sp === 0;
    // Transposition table: the future from a state depends on the last two faces
    // (same-face and A-B-A move rules), so they are part of the key. A state first
    // reached at depth prev with at least as much depth remaining failed then, so it
    // fails again at depth d >= prev with the same history.
    const key = (((((cp * 40320 + ep8) * 24 + sp) * 6 + (lastFace + 1)) * 7 + (prevFace + 1)));
    const prev = seen.get(key);
    if (prev !== undefined && prev <= d) return false;
    seen.set(key, d);
    if (seen.size > 400000) seen.clear();
    for (let mi = 0; mi < P2MOVES.length; mi++) {
      const m = P2MOVES[mi];
      const f = (m / 3) | 0;
      if (f === lastFace) continue;
      if (prevFace >= 0 && f === prevFace && ((lastFace + 3) % 6) === f) continue;
      const a = CP_MOVE[m * 40320 + cp], b = EP_MOVE[m * 40320 + ep8], c = SP_MOVE[m * 24 + sp];
      if (d + 1 + phase2Bound(a, b, c) > limit) continue;
      moves.push(m);
      if (dfs(a, b, c, d + 1, f, lastFace, limit)) return true;
      moves.pop();
    }
    return false;
  }
  try {
    for (let lim = lb; lim <= maxDepth; lim++) {
      seen.clear();
      moves.length = 0;
      if (dfs(cp0, ep0, sp0, 0, -1, -1, lim)) return moves.slice();
    }
  } catch (e) { if (!(e instanceof AbortSearch)) throw e; }
  return null;
}

// ---- Whole-cube views ----
// A view is a whole-cube rotation: the cube is relabelled by a rotation R (colours are
// renamed by R, positions permuted by R^-1), which is a conjugation of the cube group,
// so the relabelled state is a valid cube. A move on view face f is a move on original
// face R^-1(f) with the same power.
const ROTVIEWS = [
  [(v) => [v[0], v[1], v[2]], (v) => [v[0], v[1], v[2]]],
  [(v) => [v[0], v[2], -v[1]], (v) => [v[0], -v[2], v[1]]],   // old F becomes new U
  [(v) => [-v[1], v[0], v[2]], (v) => [v[1], -v[0], v[2]]],   // old R becomes new U
];
function relabelState(st, R, Rinv) {
  const s = toFacelets(st);
  const sig = [];
  for (let c = 0; c < 6; c++) sig.push(FACES[faceOfDir(R(FACE_DIR[c]))]);
  const out = new Array(54);
  for (let f = 0; f < 6; f++) {
    const g = faceOfDir(Rinv(FACE_DIR[f]));
    out[9 * f + 4] = sig[FACES.indexOf(s[9 * g + 4])];
  }
  for (let i = 0; i < 8; i++) {
    const p = CPOS[i], q = Rinv(p);
    for (let k = 0; k < 3; k++) {
      const f = CFACES[i][k];
      const g = faceOfDir(Rinv(FACE_DIR[f]));
      out[faceletIndex(f, p[0], p[1], p[2])] = sig[FACES.indexOf(s[faceletIndex(g, q[0], q[1], q[2])])];
    }
  }
  for (let i = 0; i < 12; i++) {
    const p = EPOS[i], q = Rinv(p);
    for (let k = 0; k < 2; k++) {
      const f = EFACES[i][k];
      const g = faceOfDir(Rinv(FACE_DIR[f]));
      out[faceletIndex(f, p[0], p[1], p[2])] = sig[FACES.indexOf(s[faceletIndex(g, q[0], q[1], q[2])])];
    }
  }
  const v = fromFacelets(out.join(''));
  if (!v) throw new Error('relabel produced an invalid cube');
  return v;
}
function inverseState(st) {
  const out = solvedState();
  for (let i = 0; i < 8; i++) { out.cp[st.cp[i]] = i; out.co[st.cp[i]] = (3 - st.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { out.ep[st.ep[i]] = i; out.eo[st.ep[i]] = st.eo[i]; }
  return out;
}
function invertMoves(ms) {
  const out = [];
  for (let i = ms.length - 1; i >= 0; i--) {
    const m = ms[i], p = m % 3;
    out.push(m - p + (p === 0 ? 2 : p === 2 ? 0 : 1));
  }
  return out;
}
// Build the six views: 3 rotations x {normal, inverse}. Each view maps a solution in
// view frame back to original-frame moves.
function buildViews(cube) {
  const views = [];
  for (let r = 0; r < 3; r++) {
    const R = ROTVIEWS[r][0], Rinv = ROTVIEWS[r][1];
    const faceMap = [];
    for (let f = 0; f < 6; f++) faceMap.push(faceOfDir(R(FACE_DIR[f])));
    const invFace = new Array(6);
    for (let f = 0; f < 6; f++) invFace[faceMap[f]] = f;
    const mapMoves = (ms) => ms.map((m) => invFace[(m / 3) | 0] * 3 + (m % 3));
    views.push({ state: relabelState(cube, R, Rinv), inv: false, toOrig: (ms) => mapMoves(ms) });
    views.push({ state: relabelState(inverseState(cube), R, Rinv), inv: true, toOrig: (ms) => mapMoves(invertMoves(ms)) });
  }
  return views;
}

// ---- Per-cube job: pass 1 (plain two-phase incumbents) then pass-2 tasks ----
// Pass 1 runs for every cube first so each has a valid answer; pass 2 then spends the
// shared node budget in rounds across cubes, so no single cube can starve the rest.
function createJob(cube) {
  const views = buildViews(cube);
  const job = { cube, views, best: null, bestLen: Infinity, d1min: [], tasks: [], taskIdx: 0 };
  for (const v of views) {
    v.tw = twistOf(v.state.co); v.fl = flipOf(v.state.eo); v.sl = sliceOf(v.state.ep);
    v.cp = cornerPermOf(v.state.cp);
    v.lb = phase1Bound(v.tw, v.fl, v.sl);
    job.d1min.push(-1);
  }
  return job;
}
function jobConsider(job, ms) {
  if (!ms || ms.length >= job.bestLen) return;
  if (!isSolved(applyMoves(job.cube, ms))) return; // verify in the original frame
  job.best = ms.slice(); job.bestLen = ms.length;
}
function jobPass1(job) {
  for (let vi = 0; vi < job.views.length; vi++) {
    const v = job.views[vi];
    let d1 = v.lb;
    while (d1 <= v.lb + 3) {
      const sols = [];
      enumPhase1(v.tw, v.fl, v.sl, v.cp, d1, 120000, 12, (ms) => sols.push(ms));
      for (const s1 of sols) {
        const st2 = applyMoves(v.state, s1);
        let s2 = solvePhase2(st2, 22 - s1.length, 200000);
        if (!s2) s2 = solvePhase2(st2, 18, 200000);
        if (s2) jobConsider(job, v.toOrig(s1.concat(s2)));
        if (job.bestLen <= d1 + 14) break;
      }
      if (sols.length > 0) { job.d1min[vi] = d1; break; }
      d1++;
    }
    if (job.d1min[vi] < 0) job.d1min[vi] = d1;
  }
  if (job.best === null) {
    // Fallback: first view, deeper phase-1, phase-2 to 18. Must produce something.
    const v = job.views[0];
    for (let d1 = v.lb; d1 <= v.lb + 5; d1++) {
      const sols = [];
      enumPhase1(v.tw, v.fl, v.sl, v.cp, d1, 300000, 2, (ms) => sols.push(ms));
      for (const s1 of sols) {
        const s2 = solvePhase2(applyMoves(v.state, s1), 18, 300000);
        if (s2) jobConsider(job, v.toOrig(s1.concat(s2)));
      }
      if (job.best !== null) break;
    }
  }
  // Improvement tasks: (view, depth offset), inverse views first.
  const order = [1, 3, 5, 0, 2, 4];
  job.tasks = [];
  for (const vi of order) for (let off = 1; off <= 10; off++) job.tasks.push({ vi, depth: job.d1min[vi] + off });
}
function jobPass2Chunk(job, nodeCap) {
  const start = NODES.n;
  while (job.taskIdx < job.tasks.length && NODES.n - start < nodeCap) {
    const task = job.tasks[job.taskIdx++];
    const v = job.views[task.vi];
    const sols = [];
    try { enumPhase1(v.tw, v.fl, v.sl, v.cp, task.depth, 400000, 500, (ms) => sols.push(ms)); }
    catch (e) { if (!(e instanceof AbortSearch)) throw e; }
    for (const s1 of sols) {
      if (job.bestLen <= s1.length + 1) continue;
      const st2 = applyMoves(v.state, s1);
      const cp = cornerPermOf(st2.cp), ep8 = udEdgePermOf(st2.ep), sp = slicePermOf(st2.ep);
      if (s1.length + phase2Bound(cp, ep8, sp) >= job.bestLen) continue;
      let s2 = null;
      try { s2 = solvePhase2(st2, job.bestLen - 1 - s1.length, 400000); }
      catch (e) { if (!(e instanceof AbortSearch)) throw e; }
      if (s2) jobConsider(job, v.toOrig(s1.concat(s2)));
    }
  }
}

// ---- Main: I/O contract (same as the kit starter) ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL_NODES = 100000000;
NODES.limit = TOTAL_NODES;
const ids = readdirSync(I).sort();
const jobs = [];
for (const id of ids) {
  let cube = null;
  try { cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim()); } catch { cube = null; }
  jobs.push({ id, cube, job: cube ? createJob(cube) : null });
}
for (const j of jobs) {
  if (!j.job) continue;
  try { jobPass1(j.job); } catch { /* keep the fallback answer path below */ }
}
let round = 0;
while (NODES.n < TOTAL_NODES && round < 40) {
  let progressed = false;
  for (const j of jobs) {
    if (!j.job || j.job.taskIdx >= j.job.tasks.length) continue;
    if (j.job.bestLen <= 14) continue; // already at max points (moves <= par)
    if (NODES.n >= TOTAL_NODES) break;
    try { jobPass2Chunk(j.job, 1500000); progressed = true; } catch { /* keep going */ }
  }
  if (!progressed) break;
  round++;
}
for (const j of jobs) {
  const ms = j.job && j.job.best ? j.job.best : [];
  mkdirSync(join(O, j.id), { recursive: true });
  writeFileSync(join(O, j.id, 'solution.txt'), ms.map(moveName).join(' ') + '\n');
}

