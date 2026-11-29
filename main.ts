// rubiks-cube-solver-01 entry: a two-phase solver that spends its work on the shortest
// solution it can reach, one cube at a time. Deterministic: every search is cut by a count
// of expanded nodes, never by the clock, and only the cube's own bytes decide the answer.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const FACES = 'URFDLB';
const f = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six face turns: where each corner and edge goes, and what orientation it carries.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM = 40320, N_SP = 24;
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const POW2 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

type Cube = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

function solvedCube(): Cube {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function isSolved(c: Cube): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Temporary storage for a turn, so table building allocates nothing per move.
const tcp = new Array(8), tco = new Array(8), tep = new Array(12), teo = new Array(12);
// Inverse of move m: a quarter turn is undone by a counter-quarter turn, a half turn by itself.
const undoOf = (m: number): number => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : m % 3 === 0 ? 2 : 0);
function turn(c: Cube, m: number): void {
  const b = BASIC[(m / 3) | 0];
  for (let k = 0; k <= m % 3; k++) {
    for (let to = 0; to < 8; to++) {
      const from = b.cp[to];
      tcp[to] = c.cp[from];
      tco[to] = (c.co[from] + b.co[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      const from = b.ep[to];
      tep[to] = c.ep[from];
      teo[to] = (c.eo[from] + b.eo[to]) % 2;
    }
    for (let i = 0; i < 8; i++) { c.cp[i] = tcp[i]; c.co[i] = tco[i]; }
    for (let i = 0; i < 12; i++) { c.ep[i] = tep[i]; c.eo[i] = teo[i]; }
  }
}

function fromFacelets(s: string): Cube | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const cc = CORNER_COLOR[k];
      if (cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2) { j = k; break; }
    }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let o = 0, j = -1;
    for (let k = 0; k < 12; k++) {
      const ec = EDGE_COLOR[k];
      if (ec[0] === a && ec[1] === b) { j = k; break; }
    }
    if (j < 0) {
      for (let k = 0; k < 12; k++) {
        const ec = EDGE_COLOR[k];
        if (ec[0] === b && ec[1] === a) { j = k; o = 1; break; }
      }
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ---- coordinates ----------------------------------------------------------
function getTwist(co: number[]): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i];
  return t;
}
function setTwist(t: number): number[] {
  const co = [0, 0, 0, 0, 0, 0, 0, 0];
  let s = 0;
  for (let k = 6; k >= 0; k--) {
    const i = 6 - k;
    co[i] = Math.floor(t / POW3[k]);
    t -= co[i] * POW3[k];
    s += co[i];
  }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function getFlip(eo: number[]): number {
  let t = 0;
  for (let i = 0; i < 11; i++) t += eo[i] * POW2[10 - i];
  return t;
}
function setFlip(t: number): number[] {
  const eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  let s = 0;
  for (let k = 10; k >= 0; k--) {
    const i = 10 - k;
    eo[i] = Math.floor(t / POW2[k]);
    t -= eo[i] * POW2[k];
    s += eo[i];
  }
  eo[11] = (2 - (s % 2)) % 2;
  return eo;
}
const C = (n: number, k: number): number => {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
};
function getSlice(ep: number[]): number {
  let a = 0, x = 0;
  for (let j = 11; j >= 0; j--) {
    if (ep[j] >= 8) { a += C(11 - j, x + 1); x++; }
  }
  return a;
}
function setSlice(a: number): number[] {
  const ep = [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1];
  let x = 4;
  for (let j = 0; j < 12; j++) {
    if (x > 0 && a - C(11 - j, x) >= 0) { ep[j] = 8 + 4 - x; a -= C(11 - j, x); x--; }
  }
  let k = 0;
  for (let j = 0; j < 12; j++) if (ep[j] < 0) ep[j] = k++;
  return ep;
}
function permIndex(p: ArrayLike<number>): number {
  const n = p.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let s = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) s++;
    idx = idx * (n - i) + s;
  }
  return idx;
}
function permOf(idx: number, n: number): number[] {
  const p = new Array(n);
  const avail = new Array(n);
  for (let i = 0; i < n; i++) avail[i] = i;
  let rem = idx;
  for (let i = 0; i < n; i++) {
    const fact = FACT[n - 1 - i];
    const k = Math.floor(rem / fact);
    rem -= k * fact;
    p[i] = avail[k];
    avail.splice(k, 1);
  }
  return p;
}

// ---- move tables ----------------------------------------------------------
const twistMove = new Int16Array(N_TWIST * 18);
const flipMove = new Int16Array(N_FLIP * 18);
const sliceMove = new Int16Array(N_SLICE * 18);
const cpMove = new Int32Array(N_PERM * 10);
const ep8Move = new Int32Array(N_PERM * 10);
const spMove = new Int8Array(N_SP * 10);

// Phase-2 moves: U, U2, U', D, D2, D', R2, F2, L2, B2.
const PH2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

const scratchCube: Cube = solvedCube();
const SOLVED_SLICE = getSlice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);

function buildMoves(): void {
  const c = scratchCube;
  for (let t = 0; t < N_TWIST; t++) {
    c.co = setTwist(t);
    for (let m = 0; m < 18; m++) {
      turn(c, m);
      twistMove[t * 18 + m] = getTwist(c.co);
      turn(c, undoOf(m));
    }
  }
  for (let t = 0; t < N_FLIP; t++) {
    c.eo = setFlip(t);
    for (let m = 0; m < 18; m++) {
      turn(c, m);
      flipMove[t * 18 + m] = getFlip(c.eo);
      turn(c, undoOf(m));
    }
  }
  for (let t = 0; t < N_SLICE; t++) {
    c.ep = setSlice(t);
    for (let m = 0; m < 18; m++) {
      turn(c, m);
      sliceMove[t * 18 + m] = getSlice(c.ep);
      turn(c, undoOf(m));
    }
  }
  for (let t = 0; t < N_PERM; t++) {
    c.cp = permOf(t, 8);
    for (let k = 0; k < 10; k++) {
      const mv = PH2_MOVES[k];
      turn(c, mv);
      cpMove[t * 10 + k] = permIndex(c.cp);
      turn(c, undoOf(mv));
    }
  }
  for (let t = 0; t < N_PERM; t++) {
    c.ep = permOf(t, 8).concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) {
      const mv = PH2_MOVES[k];
      turn(c, mv);
      ep8Move[t * 10 + k] = permIndex(c.ep.slice(0, 8));
      turn(c, undoOf(mv));
    }
  }
  for (let t = 0; t < N_SP; t++) {
    c.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permOf(t, 4).map((x) => x + 8));
    for (let k = 0; k < 10; k++) {
      const mv = PH2_MOVES[k];
      turn(c, mv);
      spMove[t * 10 + k] = permIndex([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
      turn(c, undoOf(mv));
    }
  }
}

// ---- pruning tables -------------------------------------------------------
const pruneTS = new Uint8Array(N_TWIST * N_SLICE);
const pruneFS = new Uint8Array(N_FLIP * N_SLICE);
const pruneCP = new Uint8Array(N_PERM * N_SP);
const pruneEP = new Uint8Array(N_PERM * N_SP);

const qTS = new Int32Array(N_TWIST * N_SLICE);
const qFS = new Int32Array(N_FLIP * N_SLICE);
const qCP = new Int32Array(N_PERM * N_SP);
const qEP = new Int32Array(N_PERM * N_SP);

function buildPruning(): void {
  pruneTS.fill(255);
  {
    const start = 0 * N_SLICE + SOLVED_SLICE;
    pruneTS[start] = 0;
    let head = 0, tail = 1;
    qTS[0] = start;
    while (head < tail) {
      const s = qTS[head++];
      const t = (s / N_SLICE) | 0, sl = s - t * N_SLICE;
      const d = pruneTS[s] + 1;
      const tRow = t * 18, sRow = sl * 18;
      for (let m = 0; m < 18; m++) {
        const n = twistMove[tRow + m] * N_SLICE + sliceMove[sRow + m];
        if (pruneTS[n] === 255) { pruneTS[n] = d; qTS[tail++] = n; }
      }
    }
  }
  pruneFS.fill(255);
  {
    const start = 0 * N_SLICE + SOLVED_SLICE;
    pruneFS[start] = 0;
    let head = 0, tail = 1;
    qFS[0] = start;
    while (head < tail) {
      const s = qFS[head++];
      const fl = (s / N_SLICE) | 0, sl = s - fl * N_SLICE;
      const d = pruneFS[s] + 1;
      const fRow = fl * 18, sRow = sl * 18;
      for (let m = 0; m < 18; m++) {
        const n = flipMove[fRow + m] * N_SLICE + sliceMove[sRow + m];
        if (pruneFS[n] === 255) { pruneFS[n] = d; qFS[tail++] = n; }
      }
    }
  }
  pruneCP.fill(255);
  {
    pruneCP[0] = 0;
    let head = 0, tail = 1;
    qCP[0] = 0;
    while (head < tail) {
      const s = qCP[head++];
      const cp = (s / N_SP) | 0, sp = s - cp * N_SP;
      const d = pruneCP[s] + 1;
      const cRow = cp * 10, sRow = sp * 10;
      for (let m = 0; m < 10; m++) {
        const n = cpMove[cRow + m] * N_SP + spMove[sRow + m];
        if (pruneCP[n] === 255) { pruneCP[n] = d; qCP[tail++] = n; }
      }
    }
  }
  pruneEP.fill(255);
  {
    pruneEP[0] = 0;
    let head = 0, tail = 1;
    qEP[0] = 0;
    while (head < tail) {
      const s = qEP[head++];
      const ep = (s / N_SP) | 0, sp = s - ep * N_SP;
      const d = pruneEP[s] + 1;
      const eRow = ep * 10, sRow = sp * 10;
      for (let m = 0; m < 10; m++) {
        const n = ep8Move[eRow + m] * N_SP + spMove[sRow + m];
        if (pruneEP[n] === 255) { pruneEP[n] = d; qEP[tail++] = n; }
      }
    }
  }
}

const cpPar = new Uint8Array(N_PERM);
const epPar = new Uint8Array(N_PERM);
const spPar = new Uint8Array(N_SP);
function buildParity(): void {
  const n = 8;
  for (let idx = 0; idx < N_PERM; idx++) {
    const p = permOf(idx, n);
    let par = 0;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (p[j] < p[i]) par ^= 1;
    cpPar[idx] = par;
    epPar[idx] = par;
  }
  for (let idx = 0; idx < N_SP; idx++) {
    const p = permOf(idx, 4);
    let par = 0;
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) if (p[j] < p[i]) par ^= 1;
    spPar[idx] = par;
  }
}

// ---- search ---------------------------------------------------------------
const path1 = new Int16Array(32);
const path2 = new Int16Array(32);
let used = 0;
let limitNodes = 0;
let foundLen = 0;
const foundMoves: number[] = [];
let aborted = false;

function dfs2(cp: number, ep: number, sp: number, depth: number, lim: number): boolean {
  if (depth === 0) return cp === 0 && ep === 0 && sp === 0;
  if (pruneCP[cp * N_SP + sp] > depth || pruneEP[ep * N_SP + sp] > depth) return false;
  const prev = lim - depth - 1;
  const lastFace = prev >= 0 ? (path2[prev] / 3) | 0 : -1;
  const cRow = cp * 10, eRow = ep * 10, sRow = sp * 10;
  for (let m = 0; m < 10; m++) {
    const face = (PH2_MOVES[m] / 3) | 0;
    if (face === lastFace) continue;
    if (face + 3 === lastFace) continue;
    if (used++ > limitNodes) { aborted = true; return false; }
    path2[lim - depth] = PH2_MOVES[m];
    if (dfs2(cpMove[cRow + m], ep8Move[eRow + m], spMove[sRow + m], depth - 1, lim)) return true;
  }
  return false;
}

// A phase-1 leaf: try to finish in exactly `room` phase-2 moves (fixed total length search).
function leafExact(cube: Cube, d1: number, room: number): boolean {
  const c: Cube = { cp: cube.cp.slice(), co: [0, 0, 0, 0, 0, 0, 0, 0], ep: cube.ep.slice(), eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let i = 0; i < d1; i++) turn(c, path1[i]);
  const cp = permIndex(c.cp);
  const ep = permIndex(c.ep.slice(0, 8));
  const sp = permIndex([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
  if ((cpPar[cp] ^ epPar[ep] ^ spPar[sp]) !== 0) return false;
  if (pruneCP[cp * N_SP + sp] > room || pruneEP[ep * N_SP + sp] > room) return false;
  if (!dfs2(cp, ep, sp, room, room)) return false;
  foundLen = d1 + room;
  foundMoves.length = 0;
  for (let i = 0; i < d1; i++) foundMoves.push(path1[i]);
  for (let i = 0; i < room; i++) foundMoves.push(path2[i]);
  return true;
}

// A phase-1 leaf: try the shortest phase-2 completion that beats the best answer so far.
function leaf(cube: Cube, d1: number): void {
  const c: Cube = { cp: cube.cp.slice(), co: [0, 0, 0, 0, 0, 0, 0, 0], ep: cube.ep.slice(), eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let i = 0; i < d1; i++) turn(c, path1[i]);
  const cp = permIndex(c.cp);
  const ep = permIndex(c.ep.slice(0, 8));
  const sp = permIndex([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
  if ((cpPar[cp] ^ epPar[ep] ^ spPar[sp]) !== 0) return;
  const h2 = Math.max(pruneCP[cp * N_SP + sp], pruneEP[ep * N_SP + sp]);
  const room = foundLen === 0 ? 18 : foundLen - 1 - d1;
  if (h2 > room) return;
  for (let lim = h2; lim <= room; lim++) {
    if (dfs2(cp, ep, sp, lim, lim)) {
      foundLen = d1 + lim;
      foundMoves.length = 0;
      for (let i = 0; i < d1; i++) foundMoves.push(path1[i]);
      for (let i = 0; i < lim; i++) foundMoves.push(path2[i]);
      return;
    }
    if (used > limitNodes) { aborted = true; return; }
  }
}

let exactRoom = -1;
let moveDir = 1;

function dfs1(tw: number, fl: number, sl: number, depth: number, d1: number, cube: Cube): void {
  if (used > limitNodes) { aborted = true; return; }
  if (depth === 0) {
    if (tw === 0 && fl === 0 && sl === 0) {
      if (exactRoom >= 0) {
        if (leafExact(cube, d1, exactRoom)) { aborted = true; }
      } else leaf(cube, d1);
    }
    return;
  }
  if (pruneTS[tw * N_SLICE + sl] > depth || pruneFS[fl * N_SLICE + sl] > depth) return;
  const prev = d1 - depth - 1;
  const lastFace = prev >= 0 ? (path1[prev] / 3) | 0 : -1;
  const tRow = tw * 18, fRow = fl * 18, sRow = sl * 18;
  for (let k = 0; k < 18; k++) {
    const m = moveDir > 0 ? k : 17 - k;
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (face + 3 === lastFace) continue;
    if (used++ > limitNodes) { aborted = true; return; }
    path1[d1 - depth] = m;
    dfs1(twistMove[tRow + m], flipMove[fRow + m], sliceMove[sRow + m], depth - 1, d1, cube);
    path1[d1 - depth] = 0;
    if (aborted) return;
  }
}

function pass(cube: Cube, tw: number, fl: number, sl: number, h1: number, budget: number, dir: number): void {
  used = 0;
  limitNodes = budget;
  aborted = false;
  moveDir = dir;
  for (let d1 = h1; d1 <= 13; d1++) {
    if (used > limitNodes || aborted) break;
    dfs1(tw, fl, sl, d1, d1, cube);
  }
  moveDir = 1;
}

function solveOne(cube: Cube, budget: number): number[] {
  if (isSolved(cube)) return [];
  foundLen = 0;
  foundMoves.length = 0;
  exactRoom = -1;
  const tw = getTwist(cube.co), fl = getFlip(cube.eo), sl = getSlice(cube.ep);
  const h1 = Math.max(pruneTS[tw * N_SLICE + sl], pruneFS[fl * N_SLICE + sl]);
  // Two passes over the same tree in opposite move order: each finds solutions the other misses,
  // and the shorter of the two answers is the one written. Deterministic either way.
  const half = Math.max(200_000, Math.floor(budget / 2));
  pass(cube, tw, fl, sl, h1, half, 1);
  const bestFirst = foundMoves.slice();
  const lenFirst = foundLen;
  foundLen = 0;
  foundMoves.length = 0;
  pass(cube, tw, fl, sl, h1, half, -1);
  if (foundLen > 0 && (lenFirst === 0 || foundLen < lenFirst)) return foundMoves.slice();
  return bestFirst;
}

// ---- run ------------------------------------------------------------------
const nodeCount = (): number => used;
const foundLenOf = (): number => foundLen;
export { fromFacelets, getTwist, getFlip, getSlice, setSlice, setTwist, setFlip, permIndex, permOf, turn, isSolved, solvedCube, twistMove, flipMove, sliceMove, cpMove, ep8Move, spMove, pruneTS, pruneFS, pruneCP, pruneEP, buildMoves, buildPruning, buildParity, solveOne, BASIC, nodeCount, foundLenOf };
const isEntry = process.argv[1] !== undefined && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isEntry) {
buildMoves();
buildPruning();
buildParity();

const ids = readdirSync(I).sort();
const PER_CUBE = 30_000_000;
for (const id of ids) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(id + ': cube.txt names no cube');
  const moves = solveOne(cube, PER_CUBE);
  const check: Cube = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of moves) turn(check, m);
  if (!isSolved(check)) throw new Error(id + ': the answer does not solve the cube');
  mkdirSync(join(O, id), { recursive: true });
  const name = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
  writeFileSync(join(O, id, 'solution.txt'), moves.map(name).join(' ') + '\n');
}
if (process.env.RUBIK_VERBOSE) process.stderr.write('init ' + initMs + 'ms | ' + report.join(' ') + '\n');
}
