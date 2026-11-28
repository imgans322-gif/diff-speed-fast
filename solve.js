// Faster drop-in for makefun-diff 1.0.0: same patch, computed with integer line ids and a typed-array Myers search.

const CONTEXT = 3;

function tokenize(text, map, lines, ids) {
  let pos = 0;
  const len = text.length;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    const end = nl === -1 ? len : nl + 1;
    const line = text.slice(pos, end);
    lines.push(line);
    let id = map.get(line);
    if (id === undefined) {
      id = map.size;
      map.set(line, id);
    }
    ids.push(id);
    pos = end;
  }
}

// Exact edit distance of a small segment (Myers, no trace).
function segmentDistance(A, a0, n, B, b0, m) {
  while (n > 0 && m > 0 && A[a0] === B[b0]) {
    a0++;
    b0++;
    n--;
    m--;
  }
  while (n > 0 && m > 0 && A[a0 + n - 1] === B[b0 + m - 1]) {
    n--;
    m--;
  }
  if (n === 0) return m;
  if (m === 0) return n;
  let x = 0;
  let y = 0;
  while (x < n && y < m && A[a0 + x] === B[b0 + y]) {
    x++;
    y++;
  }
  if (x >= n && y >= m) return 0;
  let prev = new Int32Array([x]);
  for (let d = 1; d <= n + m; d++) {
    const cur = new Int32Array(d + 1);
    for (let idx = 0; idx <= d; idx++) {
      const k = -d + 2 * idx;
      const xDelPrev = idx > 0 ? prev[idx - 1] : -1;
      const xInsPrev = idx < d ? prev[idx] : -1;
      const canDel = xDelPrev >= 0 && xDelPrev < n;
      const canIns = xInsPrev >= 0 && xInsPrev - k <= m;
      if (!canDel && !canIns) {
        cur[idx] = -1;
        continue;
      }
      const delX = canDel ? xDelPrev + 1 : -1;
      const insX = canIns ? xInsPrev : -1;
      let xx = delX >= insX ? delX : insX;
      let yy = xx - k;
      while (xx < n && yy < m && A[a0 + xx] === B[b0 + yy]) {
        xx++;
        yy++;
      }
      cur[idx] = xx;
      if (xx >= n && yy >= m) return d;
    }
    prev = cur;
  }
  return n + m;
}

// An upper bound on the middle's edit distance: match the longest increasing run of lines that occur
// exactly once in each middle, and solve each segment between anchors exactly (or trivially when large).
// Any such script is a valid script, so its length bounds the optimum; the banded search below only
// prunes diagonals that cannot reach the end within the bound, which never touches the optimal path.
function upperBound(A, a0, n, B, b0, m, distinct) {
  const countA = new Int32Array(distinct);
  const countB = new Int32Array(distinct);
  const posB = new Int32Array(distinct).fill(-1);
  for (let i = 0; i < n; i++) countA[A[a0 + i]]++;
  for (let j = 0; j < m; j++) {
    const id = B[b0 + j];
    countB[id]++;
    if (posB[id] === -1) posB[id] = j;
  }
  const pairI = [];
  const pairJ = [];
  for (let i = 0; i < n; i++) {
    const id = A[a0 + i];
    if (countA[id] === 1 && countB[id] === 1) {
      pairI.push(i);
      pairJ.push(posB[id]);
    }
  }
  // Longest strictly increasing subsequence of pairJ (patience), with reconstruction.
  const tails = [];
  const tailsIdx = [];
  const parent = new Int32Array(pairI.length).fill(-1);
  for (let i = 0; i < pairJ.length; i++) {
    const v = pairJ[i];
    let lo = 0;
    let hi = tails.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (tails[mid] < v) lo = mid + 1;
      else hi = mid;
    }
    if (lo > 0) parent[i] = tailsIdx[lo - 1];
    tails[lo] = v;
    tailsIdx[lo] = i;
  }
  const anchors = [];
  if (tailsIdx.length > 0) {
    let i = tailsIdx[tailsIdx.length - 1];
    while (i !== -1) {
      anchors.push(i);
      i = parent[i];
    }
    anchors.reverse();
  }
  let total = 0;
  let prevI = -1;
  let prevJ = -1;
  for (let s = 0; s <= anchors.length; s++) {
    const ai = s < anchors.length ? pairI[anchors[s]] : n;
    const aj = s < anchors.length ? pairJ[anchors[s]] : m;
    const segN = ai - prevI - 1;
    const segM = aj - prevJ - 1;
    if (segN > 0 || segM > 0) {
      total += segN + segM <= 512 ? segmentDistance(A, a0 + prevI + 1, segN, B, b0 + prevJ + 1, segM) : segN + segM;
    }
    prevI = ai;
    prevJ = aj;
  }
  return total;
}

// Myers furthest-reaching search on id arrays A[a0..a0+n), B[b0..b0+m), restricted to diagonals that can
// still reach the end within dub edits. Returns matched ranges [x, y, len] in middle coordinates, ascending,
// or null if the end was not reached (caller retries unbanded).
function myersMatches(A, a0, n, B, b0, m, dub) {
  const Am = A.subarray(a0, a0 + n);
  const Bm = B.subarray(b0, b0 + m);
  const finalK = n - m;
  const traceV = [];
  const traceK0 = [];
  {
    let x = 0;
    let y = 0;
    while (x < n && y < m && Am[x] === Bm[y]) {
      x++;
      y++;
    }
    traceV.push(new Int32Array([x]));
    traceK0.push(0);
    if (x >= n && y >= m) return x > 0 ? [[0, 0, x]] : [];
  }
  let D = -1;
  for (let d = 1; d <= dub; d++) {
    const prev = traceV[d - 1];
    const prevK0 = traceK0[d - 1];
    const prevLen = prev.length;
    let kMin = -d;
    const bandLo = finalK - (dub - d);
    if (bandLo > kMin) kMin = bandLo;
    let kMax = d;
    const bandHi = finalK + (dub - d);
    if (bandHi < kMax) kMax = bandHi;
    if (((kMin + d) & 1) !== 0) kMin++;
    if (kMin > kMax) {
      traceV.push(new Int32Array(0));
      traceK0.push(kMin);
      continue;
    }
    const count = ((kMax - kMin) >> 1) + 1;
    const cur = new Int32Array(count);
    const delOff = (kMin - 1 - prevK0) >> 1;
    const insOff = (kMin + 1 - prevK0) >> 1;
    const delLo = delOff < 0 ? -delOff : 0;
    const delHi = prevLen - delOff < count ? prevLen - delOff : count;
    const insLo = insOff < 0 ? -insOff : 0;
    const insHi = prevLen - insOff < count ? prevLen - insOff : count;
    let k = kMin;
    for (let idx = 0; idx < count; idx++, k += 2) {
      const xDelPrev = idx >= delLo && idx < delHi ? prev[idx + delOff] : -1;
      const xInsPrev = idx >= insLo && idx < insHi ? prev[idx + insOff] : -1;
      const canDel = xDelPrev >= 0 && xDelPrev < n;
      const canIns = xInsPrev >= 0 && xInsPrev - k <= m;
      if (!canDel && !canIns) {
        cur[idx] = -1;
        continue;
      }
      const delX = canDel ? xDelPrev + 1 : -1;
      const insX = canIns ? xInsPrev : -1;
      let x = delX >= insX ? delX : insX;
      let y = x - k;
      while (x < n && y < m && Am[x] === Bm[y]) {
        x++;
        y++;
      }
      cur[idx] = x;
      if (x >= n && y >= m) {
        D = d;
        break;
      }
    }
    traceV.push(cur);
    traceK0.push(kMin);
    if (D !== -1) break;
  }
  if (D === -1) return null;
  // Backtrack.
  const ranges = [];
  let x = n;
  let y = m;
  let k = finalK;
  for (let d = D; d >= 1; d--) {
    const prev = traceV[d - 1];
    const prevK0 = traceK0[d - 1];
    const prevLen = prev.length;
    const di = (k - 1 - prevK0) >> 1;
    const ii = (k + 1 - prevK0) >> 1;
    const xDelPrev = di >= 0 && di < prevLen ? prev[di] : -1;
    const xInsPrev = ii >= 0 && ii < prevLen ? prev[ii] : -1;
    const canDel = xDelPrev >= 0 && xDelPrev < n;
    const canIns = xInsPrev >= 0 && xInsPrev - k <= m;
    const delX = canDel ? xDelPrev + 1 : -1;
    const insX = canIns ? xInsPrev : -1;
    if (delX >= insX) {
      const px = delX;
      const py = px - k;
      if (x > px) ranges.push([px, py, x - px]);
      x = xDelPrev;
      k = k - 1;
      y = x - k;
    } else {
      const px = insX;
      const py = px - k;
      if (x > px) ranges.push([px, py, x - px]);
      x = xInsPrev;
      k = k + 1;
      y = x - k;
    }
  }
  if (x > 0) ranges.push([0, 0, x]);
  ranges.reverse();
  return ranges;
}

function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

export function run(input) {
  const aLines = [];
  const bLines = [];
  const aIdsArr = [];
  const bIdsArr = [];
  const map = new Map();
  tokenize(input.old, map, aLines, aIdsArr);
  tokenize(input.new, map, bLines, bIdsArr);
  const A = Int32Array.from(aIdsArr);
  const B = Int32Array.from(bIdsArr);
  const n = A.length;
  const m = B.length;

  let prefix = 0;
  const limP = n < m ? n : m;
  while (prefix < limP && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;
  const ranges = [];
  if (prefix > 0) ranges.push([0, 0, prefix]);
  if (midN > 0 && midM > 0) {
    const dub = upperBound(A, prefix, midN, B, prefix, midM, map.size);
    let mid = myersMatches(A, prefix, midN, B, prefix, midM, dub);
    if (mid === null) mid = myersMatches(A, prefix, midN, B, prefix, midM, midN + midM);
    for (const r of mid) ranges.push([r[0] + prefix, r[1] + prefix, r[2]]);
  }
  if (suffix > 0) ranges.push([n - suffix, m - suffix, suffix]);

  // Change runs from gaps between matched ranges.
  const changes = [];
  let prevA = 0;
  let prevB = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of ranges) {
    const dels = r[0] - prevA;
    const ins = r[1] - prevB;
    if (dels > 0 || ins > 0) {
      changes.push({ o: prevA, p: prevB, dels, ins });
      deleted += dels;
      inserted += ins;
    }
    prevA = r[0] + r[2];
    prevB = r[1] + r[2];
  }
  {
    const dels = n - prevA;
    const ins = m - prevB;
    if (dels > 0 || ins > 0) {
      changes.push({ o: prevA, p: prevB, dels, ins });
      deleted += dels;
      inserted += ins;
    }
  }

  // Group changes into hunks (gap of at most 2*CONTEXT kept lines shares a hunk).
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    if (h !== undefined) {
      const prev = h[h.length - 1];
      if (c.o - (prev.o + prev.dels) <= 2 * CONTEXT) {
        h.push(c);
        continue;
      }
    }
    hunks.push([c]);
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
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}
