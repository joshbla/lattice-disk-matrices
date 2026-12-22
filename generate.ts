// Data for the paper figures. Closed Euclidean disk of integer radius R on the full
// integer lattice, uncropped, 0/1 entries; centre (p/Q, r/Q) with (a,b) in [0,1/2]^2.
// Every membership test is the integer comparison (Qi-p)^2 + (Qj-r)^2 <= (QR)^2.
// Rank is computed twice, independently: as the number of distinct nonempty row
// intervals, and as the number of maximal points of the folded quarter disk. Small
// cases are also checked by Gaussian elimination modulo a prime.
//
// Usage: node generate.ts (writes the .dat files next to this script)

import { writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const out = (name: string, text: string): void => writeFileSync(join(here, name), text);

const isqrt = (n: number): number => {
  if (n < 0) return -1;
  let s = Math.floor(Math.sqrt(n));
  while (s * s > n) s--;
  while ((s + 1) * (s + 1) <= n) s++;
  return s;
};

const assertSafe = (Q: number, R: number): void => {
  if ((2 * Q * (R + 2)) ** 2 >= Number.MAX_SAFE_INTEGER) throw new Error("integer overflow risk");
};

// Rank as the number of distinct nonempty row supports (each support is an interval).
const rankByRows = (R: number, Q: number, p: number, r: number): number => {
  assertSafe(Q, R);
  const N = (Q * R) ** 2;
  const rows = new Set<string>();
  for (let i = -R - 1; i <= R + 1; i++) {
    const T = N - (Q * i - p) ** 2;
    if (T < 0) continue;
    const s = isqrt(T);
    const lo = Math.ceil((r - s) / Q);
    const hi = Math.floor((r + s) / Q);
    if (lo <= hi) rows.add(`${lo},${hi}`);
  }
  return rows.size;
};

// Folded scaled distances {|Qi - p|} for lattice points with |i - p/Q| <= R.
const folded = (R: number, Q: number, p: number): number[] => {
  const s = new Set<number>();
  for (let i = -R - 1; i <= R + 1; i++) {
    const d = Math.abs(Q * i - p);
    if (d <= Q * R) s.add(d);
  }
  return [...s].sort((x, y) => x - y);
};

// Points of the folded quarter disk and its componentwise maximal points (scaled by Q).
const foldedDisk = (R: number, Q: number, p: number, r: number) => {
  assertSafe(Q, R);
  const N = (Q * R) ** 2;
  const X = folded(R, Q, p);
  const Y = folded(R, Q, r);
  const inside: [number, number][] = [];
  const top = new Map<number, number>();
  for (const x of X)
    for (const y of Y)
      if (x * x + y * y <= N) {
        inside.push([x, y]);
        top.set(x, Math.max(top.get(x) ?? -1, y));
      }
  const maximal: [number, number][] = [];
  let best = -1;
  for (const x of [...X].reverse()) {
    const y = top.get(x);
    if (y !== undefined && y > best) {
      maximal.push([x, y]);
      best = y;
    }
  }
  maximal.reverse();
  return { inside, maximal };
};

const rankByMaximal = (R: number, Q: number, p: number, r: number): number =>
  foldedDisk(R, Q, p, r).maximal.length;

const rankByElimination = (R: number, Q: number, p: number, r: number): number => {
  const prime = 1_000_003;
  const N = (Q * R) ** 2;
  const a: number[][] = [];
  for (let i = -R - 1; i <= R + 1; i++) {
    const row: number[] = [];
    for (let j = -R - 1; j <= R + 1; j++) row.push((Q * i - p) ** 2 + (Q * j - r) ** 2 <= N ? 1 : 0);
    a.push(row);
  }
  const pow = (b: number, e: number): number => {
    let res = 1n;
    let bb = BigInt(b);
    let ee = e;
    while (ee > 0) {
      if (ee & 1) res = (res * bb) % BigInt(prime);
      bb = (bb * bb) % BigInt(prime);
      ee >>= 1;
    }
    return Number(res);
  };
  let rank = 0;
  const n = a.length;
  for (let c = 0; c < n && rank < n; c++) {
    const piv = a.findIndex((row, i) => i >= rank && row[c] !== 0);
    if (piv < 0) continue;
    [a[rank], a[piv]] = [a[piv], a[rank]];
    const iv = pow(a[rank][c], prime - 2);
    for (let i = 0; i < n; i++) {
      if (i === rank || a[i][c] === 0) continue;
      const f = Number((BigInt(a[i][c]) * BigInt(iv)) % BigInt(prime));
      for (let k = c; k < n; k++) a[i][k] = (((a[i][k] - f * a[rank][k]) % prime) + prime) % prime;
    }
    rank++;
  }
  return rank;
};

const rank = (R: number, Q: number, p: number, r: number): number => {
  const x = rankByRows(R, Q, p, r);
  const y = rankByMaximal(R, Q, p, r);
  if (x !== y) throw new Error(`rank mismatch at R=${R}, centre ${p}/${Q},${r}/${Q}: ${x} vs ${y}`);
  return x;
};

const slope = (a: number, b: number): number => {
  let s = 0;
  for (const g of [2 * a, 1 - 2 * a]) for (const h of [2 * b, 1 - 2 * b]) s += Math.hypot(g, h);
  return 4 - s;
};

const fmt = (v: number, d = 6): string => Number(v.toFixed(d)).toString();

// Independent checks against the closed forms at integer radius.
const sqrtFloor = (k: number, R: number): number => isqrt(k * R * R); // floor(sqrt(k) R)
for (let R = 1; R <= 60; R++) {
  const centred = 2 * R + 1 - sqrtFloor(2, R);
  const quarter = 4 * R - sqrtFloor(8, R);
  const half = 2 * R - sqrtFloor(2, R);
  const m = sqrtFloor(8, R);
  const mixed = 2 * R - Math.ceil(m / 2);
  const got = [rank(R, 4, 0, 0), rank(R, 4, 1, 1), rank(R, 4, 2, 2), rank(R, 4, 0, 2)];
  const want = [centred, quarter, half, mixed];
  if (got.some((g, k) => g !== want[k])) throw new Error(`closed form mismatch at R=${R}: ${got} vs ${want}`);
}
for (const R of [3, 5, 8])
  for (const [p, r] of [[0, 0], [1, 1], [2, 2], [0, 2], [3, 7], [11, 5]]) {
    const Q = 24;
    const e = rankByElimination(R, Q, p, r);
    if (e !== rank(R, Q, p, r)) throw new Error(`elimination mismatch at R=${R}, ${p}/${Q},${r}/${Q}`);
  }
console.log("checks passed: closed forms at R<=60 (four centres), elimination at R in {3,5,8}");

// Figure 1: folded quarter disks at R = 5, centres (0,0) and (1/4,1/4).
const R1 = 5;
for (const [name, p, r] of [["centred", 0, 0], ["quarter", 1, 1]] as const) {
  const Q = 4;
  const { inside, maximal } = foldedDisk(R1, Q, p, r);
  const pts = (list: [number, number][]): string =>
    "x y\n" + list.map(([x, y]) => `${fmt(x / Q)} ${fmt(y / Q)}`).join("\n") + "\n";
  out(`corners-${name}-inside.dat`, pts(inside));
  out(`corners-${name}-maximal.dat`, pts(maximal));
  const stair: [number, number][] = [[0, maximal[0][1]]];
  maximal.forEach(([x, y], k) => {
    stair.push([x, y]);
    stair.push([x, k + 1 < maximal.length ? maximal[k + 1][1] : 0]);
  });
  out(`corners-${name}-staircase.dat`, pts(stair));
  console.log(
    `corners R=${R1} ${name}: rank ${rankByRows(R1, Q, p, r)}, ${inside.length} folded points, maximal`,
    maximal.map(([x, y]) => `(${x / Q},${y / Q})`).join(" "),
  );
}

// Figure 2: slope c(a,b) on a grid, plus contour segments by marching squares.
{
  const n = 40;
  let text = "a b c\n";
  let lo = Infinity;
  let hi = -Infinity;
  for (let j = 0; j <= n; j++) {
    for (let i = 0; i <= n; i++) {
      const c = slope(i / (2 * n), j / (2 * n));
      lo = Math.min(lo, c);
      hi = Math.max(hi, c);
      text += `${fmt(i / (2 * n))} ${fmt(j / (2 * n))} ${fmt(c)}\n`;
    }
    text += "\n";
  }
  out("slope-grid.dat", text);
  console.log(`slope grid ${n + 1}x${n + 1}: min ${fmt(lo)} (2-sqrt2=${fmt(2 - Math.SQRT2)}), max ${fmt(hi)} (4-sqrt8=${fmt(4 - Math.sqrt(8))})`);
  console.log(`slope at (1/4,1/4)=${fmt(slope(0.25, 0.25))}, (0,0)=${fmt(slope(0, 0))}, (0,1/2)=${fmt(slope(0, 0.5))}, (1/2,1/2)=${fmt(slope(0.5, 0.5))}`);

  const m = 100;
  const h = 0.5 / m;
  const levels = [0.7, 0.8, 0.9, 1.0, 1.1];
  let seg = "a b\n";
  const lerp = (x0: number, y0: number, v0: number, x1: number, y1: number, v1: number, L: number): [number, number] => {
    const t = (L - v0) / (v1 - v0);
    return [x0 + t * (x1 - x0), y0 + t * (y1 - y0)];
  };
  for (const L of levels) {
    for (let i = 0; i < m; i++)
      for (let j = 0; j < m; j++) {
        const x0 = i * h;
        const y0 = j * h;
        const corners: [number, number, number][] = [
          [x0, y0, slope(x0, y0)],
          [x0 + h, y0, slope(x0 + h, y0)],
          [x0 + h, y0 + h, slope(x0 + h, y0 + h)],
          [x0, y0 + h, slope(x0, y0 + h)],
        ];
        const cross: [number, number][] = [];
        for (let k = 0; k < 4; k++) {
          const [xa, ya, va] = corners[k];
          const [xb, yb, vb] = corners[(k + 1) % 4];
          if ((va < L) !== (vb < L)) cross.push(lerp(xa, ya, va, xb, yb, vb, L));
        }
        // c is concave, so saddle cells (four crossings) do not occur.
        if (cross.length === 2) seg += `${fmt(cross[0][0])} ${fmt(cross[0][1])}\n${fmt(cross[1][0])} ${fmt(cross[1][1])}\nnan nan\n`;
      }
  }
  out("slope-contours.dat", seg);
}

// Figure 3: exact rank over a grid of cell-centre placements, and along the diagonal a = b.
{
  const R = 40;
  const n = 40;
  const Q = 4 * n; // cell centres (2k+1)/(4n)
  let text = "a b rank rankOverR\n";
  let lo = Infinity;
  let hi = -Infinity;
  let worst = 0;
  for (let j = 0; j < n; j++) {
    for (let i = 0; i < n; i++) {
      const p = 2 * i + 1;
      const r = 2 * j + 1;
      const k = rank(R, Q, p, r);
      lo = Math.min(lo, k);
      hi = Math.max(hi, k);
      worst = Math.max(worst, Math.abs(k - slope(p / Q, r / Q) * R));
      text += `${fmt(p / Q)} ${fmt(r / Q)} ${k} ${fmt(k / R)}\n`;
    }
    text += "\n";
  }
  out("rank-grid.dat", text);
  console.log(`rank grid R=${R}, ${n}x${n} cell centres: min ${lo}, max ${hi}, max |rank - cR| ${fmt(worst, 3)}`);
  console.log(`  closed forms at R=${R}: min 2R-round(sqrt2 R)=${2 * R - Math.ceil(sqrtFloor(8, R) / 2)}, max 4R-floor(sqrt8 R)=${4 * R - sqrtFloor(8, R)}`);

  const d = 400;
  const Qd = 4 * d; // a = b = (2k+1)/(4d)
  let diag = "a rank cR\n";
  for (let k = 0; k < d; k++) {
    const p = 2 * k + 1;
    diag += `${fmt(p / Qd)} ${rank(R, Qd, p, p)} ${fmt(slope(p / Qd, p / Qd) * R, 4)}\n`;
  }
  out("rank-diagonal.dat", diag);
  const spot = [[1, 4], [1, 2], [0, 1]].map(([u, v]) => `rank(${u}/${v},${u}/${v})=${rank(R, 4 * v, 4 * u, 4 * u)} cR=${fmt(slope(u / v, u / v) * R, 3)}`);
  console.log(`  diagonal ${d} cell centres; ${spot.join(", ")}`);
}
