import assert from "node:assert/strict";

// Independent spot-check of concrete numerical examples and algebraic identities
// cited in "Rank Geometry of Lattice Disk Matrices".
//
// Usage: node check_examples.ts

function isqrt(n: bigint): bigint {
  if (n < 2n) return n;
  let x = 1n << BigInt((n.toString(2).length + 1) >> 1);
  while (true) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}

// 1. Table 1 values: centred and quarter-shifted ranks
const tableCases: Array<[number, number, number]> = [
  [5, 4, 6],
  [10, 7, 12],
  [100, 60, 118],
  [1000, 587, 1172],
];
for (const [R, expCenter, expQuarter] of tableCases) {
  const c = 2 * R + 1 - Number(isqrt(2n * BigInt(R) ** 2n));
  const q = 4 * R - Number(isqrt(8n * BigInt(R) ** 2n));
  assert.equal(c, expCenter, `R=${R} centred`);
  assert.equal(q, expQuarter, `R=${R} quarter`);
}

// 2. Changed entries between D_1000(0,0) and D_1000(1/4,1/4) on [-1000,1000]^2
function countDiskDiff(R: number): number {
  const bR = BigInt(R);
  const r2 = bR * bR;
  const rhsQ = 16n * r2;
  let diff = 0;
  for (let i = -R; i <= R; i++) {
    const bi = BigInt(i);
    // Centred: j^2 <= R^2 - i^2
    const remC = r2 - bi * bi;
    const jC = Number(isqrt(remC));
    const loC = -jC;
    const hiC = jC;
    // Quarter: (4i-1)^2 + (4j-1)^2 <= 16 R^2
    const dx = 4n * bi - 1n;
    const remQ = rhsQ - dx * dx;
    let loQ = 1;
    let hiQ = 0;
    if (remQ >= 0n) {
      const root = isqrt(remQ);
      // 1 - root <= 4j <= 1 + root
      hiQ = Number((1n + root) / 4n);
      const numLo = 1n - root;
      loQ = Number(numLo >= 0n ? (numLo + 3n) / 4n : -((-numLo) / 4n));
    }
    const lenC = hiC - loC + 1;
    const lenQ = hiQ >= loQ ? hiQ - loQ + 1 : 0;
    const ovLo = Math.max(loC, loQ);
    const ovHi = Math.min(hiC, hiQ);
    const overlap = ovHi >= ovLo ? ovHi - ovLo + 1 : 0;
    diff += lenC + lenQ - 2 * overlap;
  }
  return diff;
}
assert.equal(countDiskDiff(1000), 1429);

// 3. Example in Section 2.1: R=5 centred row lengths 11,9,9,9,7,1 -> 4 distinct lengths {1,7,9,11}
const lengthsR5 = [0, 1, 2, 3, 4, 5].map((i) => 2 * Math.floor(Math.sqrt(25 - i * i)) + 1);
assert.deepEqual(lengthsR5, [11, 9, 9, 9, 7, 1]);
assert.deepEqual([...new Set(lengthsR5)].sort((a, b) => a - b), [1, 7, 9, 11]);

// 4. Average slope constant (Theorem 3.2): 4 - (4/3)*(sqrt(2) + ln(1 + sqrt(2)))
const avgSlope = 4 - (4 / 3) * (Math.SQRT2 + Math.log(1 + Math.SQRT2));
assert.equal(avgSlope.toFixed(10), "0.9392171341");

// 5. Proposition (parity, part a): canvas-inscribed Euclidean disk on {0..n-1}^2, radius (n-1)/2
// Exact term rank via maximum bipartite matching (Kuhn's algorithm): tau = n-1 (odd n>=3), n-2 (even n>=2)
function maxMatching(adj: number[][], numCols: number): number {
  const matchCol = Array<number>(numCols).fill(-1);
  let matched = 0;
  for (let u = 0; u < adj.length; u++) {
    const seen = Array<boolean>(numCols).fill(false);
    const dfs = (r: number): boolean => {
      for (const c of adj[r]) {
        if (seen[c]) continue;
        seen[c] = true;
        if (matchCol[c] === -1 || dfs(matchCol[c])) {
          matchCol[c] = r;
          return true;
        }
      }
      return false;
    };
    if (dfs(u)) matched++;
  }
  return matched;
}

for (let n = 2; n <= 40; n++) {
  const adj: number[][] = [];
  const lim = (n - 1) * (n - 1);
  for (let i = 0; i < n; i++) {
    const u = 2 * i - (n - 1);
    const row: number[] = [];
    for (let j = 0; j < n; j++) {
      const v = 2 * j - (n - 1);
      if (u * u + v * v <= lim) row.push(j);
    }
    adj.push(row);
  }
  const tau = maxMatching(adj, n);
  const expected = n % 2 === 1 ? n - 1 : n - 2;
  assert.equal(tau, expected, `Canvas-inscribed exact term rank failed at n=${n}`);
}

// 6. Proposition (zero-fill elimination, part b): outside-in update count satisfies |count - n^3/6| <= 6 n^2
function outsideInUpdateCount(R: number, pNum: number, pDen: number): number {
  const bR = BigInt(R);
  const bDen = BigInt(pDen);
  const bNum = BigInt(pNum);
  const rhs = bR * bR * bDen * bDen;
  const lengths: number[] = [];
  for (let i = -R + 1; i <= R; i++) {
    const dx = BigInt(i) * bDen - bNum;
    const rem = rhs - dx * dx;
    assert.ok(rem >= 0n, `empty row at R=${R}, i=${i}`);
    const root = isqrt(rem);
    const jHi = (bNum + root) / bDen;
    const diff = bNum - root;
    const jLo = diff >= 0n ? (diff + bDen - 1n) / bDen : -((-diff) / bDen);
    lengths.push(Number(jHi - jLo + 1n));
  }
  lengths.sort((a, b) => a - b);
  const n = 2 * R;
  assert.equal(lengths.length, n);
  let updates = 0;
  for (let k = 1; k <= n; k++) {
    assert.ok(lengths[k - 1] >= k, `Hall condition failed at R=${R}, k=${k}`);
    updates += (n - k) * (lengths[k - 1] - k);
  }
  return updates;
}

for (const [R, pNum, pDen] of [
  [10, 1, 2],
  [40, 1, 2],
  [160, 1, 2],
  [640, 1, 2],
  [10, 1, 4],
  [40, 1, 4],
  [160, 1, 4],
  [640, 1, 4],
]) {
  const n = 2 * R;
  const updates = outsideInUpdateCount(R, pNum, pDen);
  const leading = (n * n * n) / 6;
  assert.ok(Math.abs(updates - leading) <= 6 * n * n, `O(n^2) bound 6n^2 failed at R=${R}`);
}

// 9. Subsection 3.3 (maximisers): Pell families, R=1 inner rectangle, and exact inner-rectangle checks
const pellDeltaPlus1 = [1, 6, 35, 204];
for (const R of pellDeltaPlus1) {
  const bR = BigInt(R);
  const m = isqrt(8n * bR * bR);
  assert.equal((m + 1n) * (m + 1n) - 8n * bR * bR, 1n, `Delta_+=1 failed at R=${R}`);
}
const pellDeltaPlus4 = [2, 12, 70, 408];
for (const R of pellDeltaPlus4) {
  const bR = BigInt(R);
  const m = isqrt(8n * bR * bR);
  assert.equal((m + 1n) * (m + 1n) - 8n * bR * bR, 4n, `Delta_+=4 failed at R=${R}`);
}
const pellDeltaMinus4 = [1, 5, 29, 169];
for (const R of pellDeltaMinus4) {
  const bR = BigInt(R);
  const m = isqrt(8n * bR * bR);
  assert.equal(8n * bR * bR - m * m, 4n, `Delta_-=4 failed at R=${R}`);
}
const pellDeltaMinus7 = [2, 4, 11, 23, 64];
for (const R of pellDeltaMinus7) {
  const bR = BigInt(R);
  const m = isqrt(8n * bR * bR);
  assert.equal(8n * bR * bR - m * m, 7n, `Delta_-=7 failed at R=${R}`);
}

function exactDiskRankRational(R: number, aNum: bigint, bNum: bigint, den: bigint): number {
  const r2 = BigInt(R) * BigInt(R) * den * den;
  const seen = new Set<string>();
  for (let i = -R; i <= R; i++) {
    const dx = BigInt(i) * den - aNum;
    const rem = r2 - dx * dx;
    if (rem < 0n) continue;
    const root = isqrt(rem);
    const jHi = (bNum + root) / den;
    const numLo = bNum - root;
    const jLo = numLo >= 0n ? (numLo + den - 1n) / den : -((-numLo) / den);
    if (jHi >= jLo) seen.add(`${jLo}:${jHi}`);
  }
  return seen.size;
}

// Check Theorem (inner rectangle) on sample rational points inside R_R for several radii including Pell radii
for (const R of [1, 2, 6, 12, 29, 35]) {
  const bR = BigInt(R);
  const m = Number(isqrt(8n * bR * bR));
  const dMinus = 8 * R * R - m * m;
  const dPlus = (m + 1) * (m + 1) - 8 * R * R;
  const A = Math.min(1 / (10 * Math.sqrt(R)), dPlus / (4 * (m + 1)));
  const B = Math.sqrt(dMinus) / (10 * m);
  const den = 100000n;
  // Pick a point near 0.9*(A, B) in rotated coordinates (w+, w-)
  const wp = 0.9 * A;
  const wm = 0.9 * B;
  const u = (wp + wm) / 2;
  const v = m % 2 === 0 ? (wp - wm) / 2 : (wm - wp) / 2;
  const aNum = BigInt(Math.round((0.25 + u) * Number(den)));
  const bNum = BigInt(Math.round((0.25 + v) * Number(den)));
  assert.equal(exactDiskRankRational(R, aNum, bNum, den), 4 * R - m, `Inner rectangle rank failed at R=${R}`);
}

// 10. Subsection 4.2 (annuli): exact threshold r_E, real-R counterexample to tau <= N-2, unit-width annulus
function annulusTermRankScaled(r2Scaled: bigint, R2Scaled: bigint, aNum: bigint, bNum: bigint, den: bigint, Rbound: number): number {
  const rows: number[][] = [];
  const lo = -Rbound - 1;
  const hi = Rbound + 1;
  const numCols = hi - lo + 1;
  for (let i = lo; i <= hi; i++) {
    const dx = BigInt(i) * den - aNum;
    const dx2 = dx * dx;
    if (dx2 > R2Scaled) continue;
    const adj: number[] = [];
    for (let j = lo; j <= hi; j++) {
      const dy = BigInt(j) * den - bNum;
      const d2 = dx2 + dy * dy;
      if (d2 > r2Scaled && d2 <= R2Scaled) adj.push(j - lo);
    }
    if (adj.length > 0) rows.push(adj);
  }
  return maxMatching(rows, numCols);
}

// Check Theorem (exact threshold r_E) across R=1..12 and five centres including (0, 1/8)
const thresholdCentres: Array<[number, number, number]> = [
  [0, 0, 1],
  [1, 1, 4],
  [1, 1, 2],
  [0, 1, 2],
  [0, 1, 8],
];
for (const [aN, bN, denN] of thresholdCentres) {
  const den = BigInt(denN);
  const aNum = BigInt(aN);
  const bNum = BigInt(bN);
  for (let R = 1; R <= 12; R++) {
    const R2 = BigInt(R) * BigInt(R) * den * den;
    const tauDisk = annulusTermRankScaled(-1n, R2, aNum, bNum, den, R);
    const dk = (t: bigint, k: number): bigint => {
      const m = BigInt((k - 1) >> 1);
      return k % 2 === 1 ? m * den + t : (m + 1n) * den - t;
    };
    let rE2 = -1n;
    for (let k = 1; k <= tauDisk; k++) {
      const u = dk(aNum, k);
      const v = dk(bNum, 2 * R + 1 - k);
      const d2 = u * u + v * v;
      if (rE2 === -1n || d2 < rE2) rE2 = d2;
    }
    const s = BigInt(R) * den - (bNum - aNum);
    assert.ok(2n * rE2 >= s * s && 2n * rE2 <= s * s + den * den, `r_E^2 bounds failed at R=${R}`);
    assert.equal(annulusTermRankScaled(rE2 - 1n, R2, aNum, bNum, den, R), tauDisk, `r < r_E failed at R=${R}`);
    assert.ok(annulusTermRankScaled(rE2, R2, aNum, bNum, den, R) <= tauDisk - 1, `r >= r_E failed at R=${R}`);
  }
}

// Non-integer R counterexample to tau <= N-2: (0,0), R=8.5, r=7.5 -> N=12, tau=12
{
  const pairs: Array<[number, number]> = [
    [6, 5], [-6, -5], [5, 6], [-5, -6],
    [7, 3], [-7, -3], [3, 7], [-3, -7],
    [8, 1], [-8, -1], [1, 8], [-1, -8],
  ];
  const rowSet = new Set(pairs.map(([i]) => i));
  const colSet = new Set(pairs.map(([, j]) => j));
  assert.equal(rowSet.size, 12);
  assert.equal(colSet.size, 12);
  for (const [i, j] of pairs) {
    const d2 = 4 * (i * i + j * j);
    assert.ok(d2 > 15 * 15 && d2 <= 17 * 17, `Real-R annulus pair (${i},${j}) out of range`);
  }
  const tau = annulusTermRankScaled(225n, 289n, 0n, 0n, 2n, 9);
  assert.equal(tau, 12);
}

// Unit-width closed annulus lower bound (Corollary) at R=6, 10, 15
for (const R of [6, 10, 15]) {
  for (const [aN, bN, denN] of [[0, 0, 4], [1, 1, 4]] as Array<[number, number, number]>) {
    const den = BigInt(denN);
    const lo2 = BigInt(2 * R - 1) * BigInt(2 * R - 1) * (den * den) / 4n;
    const hi2 = BigInt(2 * R + 1) * BigInt(2 * R + 1) * (den * den) / 4n;
    // Closed inner boundary: d2 >= lo2 <=> d2 > lo2 - 1
    const tau = annulusTermRankScaled(lo2 - 1n, hi2, BigInt(aN), BigInt(bN), den, R + 1);
    const lb = (4 - 2 * Math.SQRT2) * R - 14 + Math.SQRT2;
    assert.ok(tau >= lb, `Unit-width annulus bound failed at R=${R}: ${tau} < ${lb}`);
  }
}

// 11. Section 5 (radial polynomial fillings): real-radius counterexample, nonvanishing counterexamples, Hessenberg identity
function bareissDetBigInt(M: bigint[][]): bigint {
  const n = M.length;
  const A = M.map((row) => row.slice());
  let sign = 1n;
  let prevPivot = 1n;
  for (let k = 0; k < n; k++) {
    let piv = k;
    while (piv < n && A[piv][k] === 0n) piv++;
    if (piv === n) return 0n;
    if (piv !== k) {
      [A[k], A[piv]] = [A[piv], A[k]];
      sign = -sign;
    }
    const akk = A[k][k];
    for (let i = k + 1; i < n; i++) {
      for (let j = k + 1; j < n; j++) {
        A[i][j] = (A[i][j] * akk - A[i][k] * A[k][j]) / prevPivot;
      }
      A[i][k] = 0n;
    }
    prevPivot = akk;
  }
  return sign * A[n - 1][n - 1];
}

function exactRankBigInt(M: bigint[][]): number {
  const m = M.length;
  const n = M[0].length;
  const A = M.map((row) => row.slice());
  let r = 0;
  let prevPivot = 1n;
  for (let col = 0; col < n && r < m; col++) {
    let piv = r;
    while (piv < m && A[piv][col] === 0n) piv++;
    if (piv === m) continue;
    if (piv !== r) [A[r], A[piv]] = [A[piv], A[r]];
    const p = A[r][col];
    for (let i = r + 1; i < m; i++) {
      for (let j = col + 1; j < n; j++) {
        A[i][j] = (A[i][j] * p - A[i][col] * A[r][j]) / prevPivot;
      }
      A[i][col] = 0n;
    }
    prevPivot = p;
    r++;
  }
  return r;
}

// 11a. Real-radius counterexample: rho=3.02, a=b=0.01
{
  const dists = [1, 99, 101, 199, 201, 299, 301];
  const r2 = 302 * 302;
  const lambda = dists.map((x) => dists.filter((y) => x * x + y * y <= r2).length);
  assert.deepEqual(lambda, [7, 5, 5, 5, 5, 1, 1]);
  const Pmax = Math.max(...lambda.map((l, idx) => idx + 1 + l));
  assert.equal(Pmax, 10);
  const B = 7 + 7 + 1 - Pmax;
  assert.equal(B, 5);
  // Greedy mu_d for d=2,3,4
  const greedyMu = (d: number): number => {
    const is: number[] = [];
    const cs: number[] = [];
    while (true) {
      const t = is.length + 1;
      const prevI = t === 1 ? 0 : is[t - 2];
      const prevC = t === 1 ? 8 : cs[t - 2];
      const exclC = t - d <= 0 ? 8 : cs[t - d - 1];
      let minI = 1;
      while (minI <= lambda.length && lambda[minI - 1] >= exclC) minI++;
      const it = Math.max(prevI + 1, minI);
      if (it > lambda.length) break;
      const ct = Math.min(prevC - 1, lambda[it - 1]);
      if (ct < 1) break;
      is.push(it);
      cs.push(ct);
    }
    return is.length;
  };
  assert.deepEqual([2, 3, 4].map(greedyMu), [4, 5, 6]);
}

// 11b. Linear counterexample at (0,0): g(t) = 2(s+1)^2 - t drops rank to r at R=4,5,7,8
for (const R of [4, 5, 7, 8]) {
  const s = Math.floor(R / Math.SQRT2);
  assert.ok(s * s + (s + 1) * (s + 1) <= R * R && R * R < 2 * (s + 1) * (s + 1));
  const c0 = BigInt(2 * (s + 1) * (s + 1));
  const M: bigint[][] = [];
  for (let i = 0; i <= R; i++) {
    const row: bigint[] = [];
    for (let j = 0; j <= R; j++) {
      const d2 = i * i + j * j;
      if (d2 <= R * R) {
        const val = c0 - BigInt(d2);
        assert.ok(val > 0n);
        row.push(val);
      } else {
        row.push(0n);
      }
    }
    M.push(row);
  }
  const r = 2 * R + 1 - Math.floor(Math.SQRT2 * R);
  assert.equal(exactRankBigInt(M), r, `Linear counterexample rank failed at R=${R}`);
}

// 11c. Positive-coefficient quadratic counterexample on D_2(1/4, 1/4)
{
  const u = [1n, 9n, 25n, 49n];
  const detForC1 = (c1: bigint): bigint => {
    const M = u.map((ui) =>
      u.map((vj) => {
        const t = ui + vj;
        return t <= 64n ? 1n + c1 * t + t * t : 0n;
      })
    );
    return bareissDetBigInt(M);
  };
  assert.equal(detForC1(1n), -558907253056n);
  assert.equal(detForC1(10n), 99938374784n);
}

// 11d. Hessenberg determinant identity (Theorem, m=1) for l=2..5
{
  const c0 = 7n;
  const c1 = 3n;
  const us = [2n, 5n, 11n, 19n, 31n];
  const vs = [1n, 4n, 10n, 17n, 29n];
  for (let ell = 2; ell <= 5; ell++) {
    const M: bigint[][] = [];
    for (let i = 0; i < ell; i++) {
      const mu = i === 0 ? ell : ell + 1 - i;
      const row: bigint[] = [];
      for (let j = 0; j < ell; j++) {
        row.push(j < mu ? c0 + c1 * (us[i] + vs[j]) : 0n);
      }
      M.push(row);
    }
    const lhs = bareissDetBigInt(M);
    const sign = (((ell * (ell + 1)) / 2) % 2 === 0) ? 1n : -1n;
    let rhs = sign * c1 * c1 * (us[1] - us[0]) * (vs[1] - vs[0]);
    for (let r = 3; r <= ell; r++) {
      rhs *= c0 + c1 * (us[r - 1] + vs[ell + 2 - r]);
    }
    assert.equal(lhs, rhs, `Hessenberg determinant identity failed at ell=${ell}`);
  }
}

// 11e. (1+t)^3 is not a universal witness: R=2, centre (a,a), a in [1/4,1/3]
{
  // Folded distances scaled by q for a = p/q: a, 1-a, 1+a, 2-a, 2+a
  const scaledDists = (p: bigint, q: bigint): bigint[] => [p, q - p, q + p, 2n * q - p, 2n * q + p];
  const rowLengths = (p: bigint, q: bigint): number[] => {
    const sq = scaledDists(p, q).map((d) => d * d);
    const lim = 4n * q * q;
    return sq.map((x) => sq.filter((y) => x + y <= lim).length).filter((l) => l > 0);
  };
  // Shape (4,4,3,2) at every rational a = p/1200 in [1/4, 1/3], plus the exact endpoints
  for (let p = 300n; p <= 400n; p++) {
    assert.deepEqual(rowLengths(p, 1200n), [4, 4, 3, 2], `Cube witness shape failed at a=${p}/1200`);
  }
  // Generic rank: r = 3 distinct lengths, Pmax = 6, B = 3, delta = 0, kappa_4 = greedy mu_4 = 4
  const lambda = [4, 4, 3, 2];
  const r = new Set(lambda).size;
  const Pmax = Math.max(...lambda.map((l, idx) => idx + 1 + l));
  const B = 4 + 4 + 1 - Pmax;
  assert.deepEqual([r, Pmax, B, B - r], [3, 6, 3, 0]);
  const greedyMuGeneral = (lam: number[], d: number): number => {
    const M = lam[0];
    const is: number[] = [];
    const cs: number[] = [];
    while (true) {
      const t = is.length + 1;
      const prevI = t === 1 ? 0 : is[t - 2];
      const prevC = t === 1 ? M + 1 : cs[t - 2];
      const exclC = t - d <= 0 ? M + 1 : cs[t - d - 1];
      let minI = 1;
      while (minI <= lam.length && lam[minI - 1] >= exclC) minI++;
      const it = Math.max(prevI + 1, minI);
      if (it > lam.length) break;
      const ct = Math.min(prevC - 1, lam[it - 1]);
      if (ct < 1) break;
      is.push(it);
      cs.push(ct);
    }
    return is.length;
  };
  assert.equal(greedyMuGeneral(lambda, 4), 4);
  assert.equal(Math.min(4, 4, B + 3), 4);
  // q^24 det A~ = det((q^2 + U_i + V_j)^3 on the support), with U, V the squared scaled distances
  const scaledDet = (p: bigint, q: bigint): bigint => {
    const sq = scaledDists(p, q).slice(0, 4).map((d) => d * d);
    const lim = 4n * q * q;
    const M = sq.map((x) => sq.map((y) => (x + y <= lim ? (q * q + x + y) ** 3n : 0n)));
    return bareissDetBigInt(M);
  };
  assert.deepEqual(rowLengths(1n, 4n), [4, 4, 3, 2]);
  assert.deepEqual(rowLengths(1n, 3n), [4, 4, 3, 2]);
  const detQuarter = scaledDet(1n, 4n);
  const detThird = scaledDet(1n, 3n);
  assert.equal(detQuarter, 3053609660711632896n);
  assert.equal(detThird, -2198819347750800n);
  assert.ok(detQuarter > 0n && detThird < 0n);
  // The 3x3 lower-triangular minor (rows 1,3,4 against columns 4,3,2 reversed) stays invertible
  const sqQ = scaledDists(1n, 4n).slice(0, 4).map((d) => d * d);
  const tri = [0, 2, 3].map((i) => [3, 2, 1].map((j) => (sqQ[i] + sqQ[j] <= 64n ? (16n + sqQ[i] + sqQ[j]) ** 3n : 0n)));
  assert.notEqual(bareissDetBigInt(tri), 0n);
}

// 12. Nowhere-zero fillings over GF(3) on D_2(0,0) and D_2(1/4,1/4) (relation to previous work)
{
  const rankMod3 = (m: number[][]): number => {
    const a = m.map((r) => r.slice());
    let rank = 0;
    for (let c = 0; c < a[0].length && rank < a.length; c++) {
      const piv = a.findIndex((r, k) => k >= rank && r[c] !== 0);
      if (piv < 0) continue;
      [a[rank], a[piv]] = [a[piv], a[rank]];
      const inv = a[rank][c];
      a[rank] = a[rank].map((x) => (x * inv) % 3);
      for (let r = 0; r < a.length; r++) {
        if (r === rank || a[r][c] === 0) continue;
        const f = a[r][c];
        a[r] = a[r].map((x, k) => (((x - f * a[rank][k]) % 3) + 3) % 3);
      }
      rank++;
    }
    return rank;
  };
  // Centre (p/4, p/4), closed radius 2: (4i-p)^2 + (4j-p)^2 <= 64
  const gf3Case = (p: number) => {
    const cells: Array<[number, number]> = [];
    for (let i = -3; i <= 3; i++)
      for (let j = -3; j <= 3; j++) if ((4 * i - p) ** 2 + (4 * j - p) ** 2 <= 64) cells.push([i, j]);
    const rows = [...new Set(cells.map((c) => c[0]))].sort((x, y) => x - y);
    const cols = [...new Set(cells.map((c) => c[1]))].sort((x, y) => x - y);
    const lengths = rows.map((i) => cells.filter((c) => c[0] === i).length).sort((x, y) => y - x);
    const antiDiagonals: number[] = [];
    lengths.forEach((len, r) => {
      for (let c = 0; c < len; c++) antiDiagonals[r + c] = (antiDiagonals[r + c] ?? 0) + 1;
    });
    let rank4 = 0;
    for (let mask = 0; mask < 1 << cells.length; mask++) {
      const m = rows.map(() => cols.map(() => 0));
      cells.forEach(([i, j], k) => {
        m[rows.indexOf(i)][cols.indexOf(j)] = (mask >> k) & 1 ? 2 : 1;
      });
      if (rankMod3(m) === 4) rank4++;
    }
    return { area: cells.length, antiDiagonals, rank4 };
  };
  const centred = gf3Case(0);
  const quarter = gf3Case(1);
  assert.equal(centred.area, 13);
  assert.equal(quarter.area, 13);
  assert.deepEqual(centred.antiDiagonals, [1, 2, 3, 4, 3]);
  assert.deepEqual(quarter.antiDiagonals, [1, 2, 3, 4, 3]);
  assert.equal(centred.rank4, 4096);
  assert.equal(quarter.rank4, 5248);
}

// 13. Distinct chord lengths equal distinct nonempty rows (flat structuring elements)
// Centre (p/8, q/8), squared radius K/64; boundary test (8i-p)^2 + (8j-q)^2 <= K.
function rowRuns(p: number, q: number, K: number): Array<[number, number]> {
  const span = Math.ceil(Math.sqrt(K) / 8) + 2;
  const runs: Array<[number, number]> = [];
  for (let i = -span; i <= span; i++) {
    const cells: number[] = [];
    for (let j = -span; j <= span; j++) {
      if ((8 * i - p) ** 2 + (8 * j - q) ** 2 <= K) cells.push(j);
    }
    if (cells.length === 0) continue;
    const lo = cells[0];
    const hi = cells[cells.length - 1];
    assert.equal(hi - lo + 1, cells.length, "row is a single run");
    runs.push([lo, hi]);
  }
  return runs;
}
let chordCases = 0;
for (let K = 1; K <= 64 * 144; K += 37) {
  for (let p = 0; p <= 8; p++) {
    for (let q = 0; q <= 8; q++) {
      const runs = rowRuns(p, q, K);
      const distinctRows = new Set(runs.map(([lo, hi]) => `${lo},${hi}`)).size;
      const distinctLengths = new Set(runs.map(([lo, hi]) => hi - lo + 1)).size;
      assert.equal(distinctLengths, distinctRows, `chords p=${p} q=${q} K=${K}`);
      chordCases++;
    }
  }
}
const distinctRowCount = (p: number, q: number, K: number) =>
  new Set(rowRuns(p, q, K).map(([lo, hi]) => `${lo},${hi}`)).size;
assert.equal(distinctRowCount(2, 2, 64 * 64 * 64), 75, "R=64 quarter shift");
assert.equal(distinctRowCount(0, 4, 64 * 64 * 64), 37, "R=64 centre (0,1/2)");

console.log("All spot-checks passed:");
console.log("  Table 1 ranks, R=1000 diff = 1429, R=5 lengths, average slope = " + avgSlope.toFixed(10));
console.log("  Canvas-inscribed exact term rank verified for 2 <= n <= 40");
console.log("  Outside-in elimination |updates - n^3/6| <= 6 n^2 verified through R=640");
console.log("  Maximisers: 4 Pell families and inner-rectangle ranks verified");
console.log("  Annuli: exact r_E threshold (R<=12, 5 centres), R=8.5/r=7.5 real-R case, unit-width annulus verified");
console.log("  Radial fillings: real-radius counterexample, linear & quadratic counterexamples, Hessenberg identity verified");
console.log("  Radial fillings: (1+t)^3 witness counterexample: shape (4,4,3,2) on a in [1/4,1/3], generic rank 4, endpoint determinants of opposite sign");
console.log("  GF(3) nowhere-zero rank-4 counts 4096 and 5248 on D_2(0,0) and D_2(1/4,1/4), anti-diagonals (1,2,3,4,3)");
console.log(`  Distinct chord lengths = distinct rows in ${chordCases} cases (denominator-8 centres, real radii to 12); R=64 ranks 75 at (1/4,1/4), 37 at (0,1/2)`);

// Outline indicator ranks: the same modulo 2, 3 and 1000003, and the centred 4-boundary rule.
function rankModP(rows: number[][], p: number): number {
  const M = rows.map((row) => row.slice());
  let rank = 0;
  for (let col = 0; col < M[0].length && rank < M.length; col++) {
    const pivot = M.findIndex((row, i) => i >= rank && row[col] !== 0);
    if (pivot < 0) continue;
    [M[rank], M[pivot]] = [M[pivot], M[rank]];
    let inverse = 1n;
    for (let e = p - 2, base = BigInt(M[rank][col]); e > 0; e >>= 1) {
      if (e & 1) inverse = (inverse * base) % BigInt(p);
      base = (base * base) % BigInt(p);
    }
    for (let i = rank + 1; i < M.length; i++) {
      if (M[i][col] === 0) continue;
      const factor = (M[i][col] * Number(inverse)) % p;
      for (let j = col; j < M[i].length; j++) M[i][j] = (((M[i][j] - factor * M[rank][j]) % p) + p) % p;
    }
    rank++;
  }
  return rank;
}

type OutlineKind = "inner4" | "inner8" | "annulus";

// Radius K/den and centre (p/den, q/den), with integer comparisons throughout.
function outlineMatrix(kind: OutlineKind, K: number, p: number, q: number, den: number): number[][] {
  const d2 = (i: number, j: number) => (den * i - p) ** 2 + (den * j - q) ** 2;
  const inDisk = (i: number, j: number) => d2(i, j) <= K * K;
  const reach = Math.ceil(K / den) + 2;
  const indices = Array.from({ length: 2 * reach + 1 }, (_, k) => k - reach);
  const member = (i: number, j: number): boolean => {
    if (kind === "annulus") return 4 * d2(i, j) >= (2 * K - den) ** 2 && 4 * d2(i, j) <= (2 * K + den) ** 2;
    if (!inDisk(i, j)) return false;
    return [-1, 0, 1].some((di) =>
      [-1, 0, 1].some((dj) => (kind === "inner8" || di === 0 || dj === 0) && !inDisk(i + di, j + dj)),
    );
  };
  return indices.map((i) => indices.map((j) => (member(i, j) ? 1 : 0)));
}

let outlineCases = 0;
for (let K = 8; K <= 8 * 12; K += 3) {
  for (const [p, q] of [[0, 0], [2, 2], [0, 4], [1, 3], [3, 4], [1, 1]]) {
    for (const kind of ["inner4", "inner8", "annulus"] as const) {
      const M = outlineMatrix(kind, K, p, q, 8);
      const ranks = [2, 3, 1000003].map((prime) => rankModP(M, prime));
      assert.equal(new Set(ranks).size, 1, `${kind} rank depends on the field at K=${K}, (${p},${q})/8: ${ranks}`);
      outlineCases++;
    }
  }
}
const pellRadii: number[] = [];
for (let R = 1; R <= 100; R++) {
  const excess = rankModP(outlineMatrix("inner4", R, 0, 0, 1), 3) - (2 * R + 1 - Number(isqrt(2n * BigInt(R * R))));
  assert.ok(excess === 0 || excess === 1, `inner4 excess ${excess} at R=${R}`);
  if (excess === 1) pellRadii.push(R);
}
assert.deepEqual(pellRadii, [3, 17, 99]);
console.log(`Outline indicator ranks agree modulo 2, 3 and 1000003 in ${outlineCases} cases; centred inner4 exceeds the disk rank only at R=${pellRadii} for R<=100.`);
