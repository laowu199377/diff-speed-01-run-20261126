// solve.js — a faster drop-in for makefun-diff 1.0.0.
//
// Answers exactly as makefun-diff 1.0.0's diffPatch on every input, but faster.
// The reference (vendor/makefun-diff/index.js, jsdiff's Myers) builds a linked
// list of path objects, one allocation per diagonal per edit depth; this one
// interns lines to integer ids and runs Myers' greedy search over Int32Arrays,
// keeping the V array of every depth in one flat buffer for backtracking.
// The search, the tie-break (a deletion wins when deletion and insertion reach
// the same point; a move past either text's end is no candidate; no edge
// diagonal is pruned) and the patch are the reference's rule, reproduced
// exactly. Nothing is kept from one run() call to the next.

// Scratch space for Myers' V history, reused across calls: every slot the
// search reads was written by that same search, so nothing carries over
// from one case to the next (no answer or input is kept).
let scratch = new Int32Array(0);

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const lines = new Array(last + 1);
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') lines[last] = parts[last];
  else lines.length = last;
  return lines;
}

/**
 * Myers' greedy search on the middle slices A (length N) and B (length M).
 * Vhist holds, at offset d*d, the furthest x reached on each diagonal k of
 * depth d (slot d*d + k + d); -1 where that diagonal has no path. Returns the
 * edit distance D. Vhist is grown as needed and returned via the out object.
 */
function myers(A, N, B, M) {
  let vhist = scratch;
  // Depth 0: the snake from (0, 0) on diagonal 0.
  let x = 0;
  let y = 0;
  while (x < N && y < M && A[x] === B[y]) {
    x++;
    y++;
  }
  vhist[0] = x;
  if (x >= N && y >= M) { scratch = vhist; return { D: 0, vhist }; }
  for (let d = 1; d <= N + M; d++) {
    const base = d * d;
    const prevBase = (d - 1) * (d - 1);
    const dMinus1 = d - 1;
    if (base + 2 * d + 1 > vhist.length) {
      let cap = vhist.length === 0 ? 4096 : vhist.length;
      while (cap < base + 2 * d + 1) cap *= 2;
      const next = new Int32Array(cap);
      next.set(vhist);
      vhist = next;
    }
    // Edge k = -d: only the insertion candidate (from diagonal -(d-1)) can exist.
    {
      const v = vhist[prevBase];
      let nx = -1;
      if (v >= 0 && v - 1 + d < M) nx = v;
      if (nx < 0) {
        vhist[base] = -1;
      } else {
        let xx = nx;
        const lim = N < M - d ? N : M - d;
        let yy = xx + d;
        while (xx < lim && A[xx] === B[yy]) {
          xx++;
          yy++;
        }
        vhist[base] = xx;
        if (xx >= N && yy >= M) { scratch = vhist; return { D: d, vhist }; }
      }
    }
    // Interior k in [-d+2, d-2]: both neighbour diagonals are in range.
    let iDel = prevBase;
    let iIns = prevBase + 2;
    let iWr = base + 2;
    let mk = M - d + 2; // M + k for the current k
    for (let k = -d + 2; k <= d - 2; k += 2) {
      const vDel = vhist[iDel];
      const vIns = vhist[iIns];
      const xDel = vDel >= 0 && vDel < N ? vDel + 1 : -1;
      const xIns = vIns >= 0 && vIns - 1 - k < M ? vIns : -1;
      const nx = xDel >= xIns ? xDel : xIns;
      if (nx < 0) {
        vhist[iWr] = -1;
      } else {
        let xx = nx;
        const lim = N < mk ? N : mk;
        let yy = xx - k;
        while (xx < lim && A[xx] === B[yy]) {
          xx++;
          yy++;
        }
        vhist[iWr] = xx;
        if (xx >= N && yy >= M) { scratch = vhist; return { D: d, vhist }; }
      }
      iDel += 2;
      iIns += 2;
      iWr += 2;
      mk += 2;
    }
    // Edge k = d: only the deletion candidate (from diagonal d-1) can exist.
    {
      const v = vhist[prevBase + 2 * dMinus1];
      let nx = -1;
      if (v >= 0 && v < N) nx = v + 1;
      if (nx < 0) {
        vhist[base + 2 * d] = -1;
      } else {
        let xx = nx;
        const lim = N < M + d ? N : M + d;
        let yy = xx - d;
        while (xx < lim && A[xx] === B[yy]) {
          xx++;
          yy++;
        }
        vhist[base + 2 * d] = xx;
        if (xx >= N && yy >= M) { scratch = vhist; return { D: d, vhist }; }
      }
    }
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

/** The runs of the edit script of A into B, [{ kind, count }], in order. */
function editRuns(A, N, B, M, vhist, D) {
  // Walk back from (N, M) at depth D, diagonal N - M, redoing each depth's
  // choice with the same tie-break and boundary rules as the forward search.
  let x = N;
  let k = N - M;
  let d = D;
  const rev = [];
  while (d > 0) {
    const prevBase = (d - 1) * (d - 1);
    const dMinus1 = d - 1;
    let xDel = -1;
    if (k - 1 >= -dMinus1) {
      const v = vhist[prevBase + (k - 1) + dMinus1];
      if (v >= 0 && v < N) xDel = v + 1;
    }
    let xIns = -1;
    if (k + 1 <= dMinus1) {
      const v = vhist[prevBase + (k + 1) + dMinus1];
      if (v >= 0 && v - 1 - k < M) xIns = v;
    }
    let isDel;
    let xMove;
    let prevK;
    if (xDel >= 0 && (xIns < 0 || xDel >= xIns)) {
      isDel = true;
      prevK = k - 1;
      xMove = xDel;
    } else if (xIns >= 0) {
      isDel = false;
      prevK = k + 1;
      xMove = xIns;
    } else {
      throw new Error('makefun-diff: the backtrack found no path');
    }
    const snake = x - xMove;
    if (snake > 0) rev.push([KEEP, snake]);
    rev.push([isDel ? DELETE : INSERT, 1]);
    x = isDel ? xMove - 1 : xMove;
    k = prevK;
    d--;
  }
  // The depth-0 snake, from (0, 0) to (x, x).
  if (x > 0) rev.push([KEEP, x]);
  // Reverse and merge neighbours of one kind.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const step = rev[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === step[0]) last[1] += step[1];
    else runs.push([step[0], step[1]]);
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every line to an id; two lines are equal exactly when their ids are.
  const map = new Map();
  const aIds = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = a[i];
    let id = map.get(s);
    if (id === undefined) {
      id = map.size;
      map.set(s, id);
    }
    aIds[i] = id;
  }
  const bIds = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const s = b[i];
    let id = map.get(s);
    if (id === undefined) {
      id = map.size;
      map.set(s, id);
    }
    bIds[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;

  const A = aIds.subarray(prefix, n - suffix);
  const B = bIds.subarray(prefix, m - suffix);
  const N = A.length;
  const M = B.length;
  const { D, vhist } = myers(A, N, B, M);
  const middle = editRuns(A, N, B, M, vhist, D);

  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  for (const r of middle) runs.push(r);
  if (suffix > 0) runs.push([KEEP, suffix]);

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r[0] === KEEP) {
      o += r[1];
      p += r[1];
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r[0] === DELETE) {
      c.dels += r[1];
      o += r[1];
      deleted += r[1];
    } else {
      c.ins += r[1];
      p += r[1];
      inserted += r[1];
    }
  }

  // The hunks: change runs at most 2 * 3 kept lines apart share one.
  const CONTEXT = 3;
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
