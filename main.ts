import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
let W = 0; // deterministic work counter (no clock): 1 per line solve, 2 per marginal DP
function parse(t: string) {
  const l = t.trim().split('\n');
  const [w, h] = l[0].split(' ').map(Number);
  const c = (s: string) => (s.trim() === '0' ? [] : s.trim().split(' ').map(Number));
  return { w, h, rows: l.slice(1, 1 + h).map(c), cols: l.slice(1 + h, 1 + h + w).map(c) };
}
// Exact line solve: forced cells (0 unknown) or null. fwd/bwd existence DP.
function solveLine(line: Int8Array, clue: number[]) {
  const L = line.length, k = clue.length;
  const eb = new Int32Array(L + 1), fb = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) { eb[i + 1] = eb[i] + (line[i] === E ? 1 : 0); fb[i + 1] = fb[i] + (line[i] === F ? 1 : 0); }
  const noE = (a: number, b: number) => eb[b] - eb[a] === 0, noF = (a: number, b: number) => fb[b] - fb[a] === 0;
  const W1 = L + 1, fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W1 + s - 1] === 1;
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return null;
  const W2 = L + 2, bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const out = new Int8Array(L), canE = new Uint8Array(L), fill = new Int32Array(L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      if (j === 0 ? fwd[s] !== 1 : !(s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1)) continue;
      const e = s + len;
      if (j === k - 1 ? bwd[k * W2 + e] !== 1 : !(e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1)) continue;
      fill[s]++; fill[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fill[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return null;
    out[c] = f && e ? U : f ? F : E;
  }
  return out;
}
// Fixed-point line solving with dirty lines. Returns 'solved'|'stuck'|'contradiction'.
function lineSolve(p: any, g: Int8Array, dr?: Uint8Array, dc?: Uint8Array) {
  const Wd = p.w, H = p.h;
  const rd = dr ?? new Uint8Array(H).fill(1), cd = dc ?? new Uint8Array(Wd).fill(1);
  const rb = new Int8Array(Wd), cb = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let unk = 0;
      for (let x = 0; x < Wd; x++) { rb[x] = g[y * Wd + x]; if (rb[x] === U) unk++; }
      if (!unk) continue;
      W++;
      const o = solveLine(rb, p.rows[y]);
      if (!o) return 'contradiction';
      for (let x = 0; x < Wd; x++) if (o[x] !== U && o[x] !== rb[x]) { g[y * Wd + x] = o[x]; cd[x] = 1; more = true; }
    }
    for (let x = 0; x < Wd; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cb[y] = g[y * Wd + x]; if (cb[y] === U) unk++; }
      if (!unk) continue;
      W++;
      const o = solveLine(cb, p.cols[x]);
      if (!o) return 'contradiction';
      for (let y = 0; y < H; y++) if (o[y] !== U && o[y] !== cb[y]) { g[y * Wd + x] = o[y]; rd[y] = 1; more = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
  return 'solved';
}
// Single-cell probing to a fixed point: tries each unknown cell both ways.
function probe(p: any, g: Int8Array, budget: number) {
  let r = lineSolve(p, g);
  if (r !== 'stuck') return r;
  let A: Int8Array | null = null;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U || W > budget) continue;
      let solved: Int8Array | null = null;
      for (const v of [F, E]) {
        const t = g.slice();
        t[cell] = v;
        const dr = new Uint8Array(p.h), dc = new Uint8Array(p.w);
        dr[(cell / p.w) | 0] = 1; dc[cell % p.w] = 1;
        const s = lineSolve(p, t, dr, dc);
        if (s === 'solved') { solved = t; break; }
        if (s === 'contradiction') { g[cell] = 3 - v; moved = true; break; }
        if (v === F) A = t;
        else if (A) {
          let ch = false;
          for (let i = 0; i < g.length; i++) if (g[i] === U && A[i] !== U && A[i] === t[i]) { g[i] = t[i]; ch = true; }
          if (ch) moved = true;
        }
      }
      if (solved) { g.set(solved); return 'solved'; }
      if (W > budget) return 'stuck';
    }
    if (moved) {
      const s2 = lineSolve(p, g);
      if (s2 !== 'stuck') return s2;
    }
  }
  return 'stuck';
}
// Weighted line marginals (exact DP over placements, beliefs as weights).
function lineMarg(clue: number[], bel: Float64Array) {
  const L = bel.length, k = clue.length;
  const lp = new Float64Array(L + 1);
  for (let i = 0; i < L; i++) lp[i + 1] = lp[i] + (bel[i] <= 0 ? -1e9 : Math.log(bel[i]));
  const prod = (a: number, b: number) => Math.exp(lp[b] - lp[a]);
  const fwd = new Float64Array((k + 1) * (L + 1)), bwd = new Float64Array((k + 1) * (L + 2));
  fwd[0] = 1;
  for (let i = 0; i < L; i++) fwd[i + 1] = fwd[i] * (1 - bel[i]);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * (L + 1), pb = (j - 1) * (L + 1);
    for (let i = 1; i <= L; i++) {
      let v = fwd[base + i - 1] * (1 - bel[i - 1]);
      const s = i - len;
      if (s >= 0) {
        const pr = prod(s, i);
        if (pr > 0) v += j === 1 ? fwd[s] * pr : s >= 1 ? fwd[pb + s - 1] * (1 - bel[s - 1]) * pr : 0;
      }
      fwd[base + i] = v;
    }
  }
  const tot = fwd[k * (L + 1) + L];
  if (tot <= 0) return null;
  for (let i = L; i >= 0; i--) bwd[k * (L + 2) + i] = i === L ? 1 : bwd[k * (L + 2) + i + 1] * (1 - bel[i]);
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * (L + 2), nb = (j + 1) * (L + 2);
    for (let i = L - 1; i >= 0; i--) {
      let v = bwd[base + i + 1] * (1 - bel[i]);
      const e = i + len;
      if (e <= L) {
        const pr = prod(i, e);
        if (pr > 0) v += j === k - 1 ? bwd[k * (L + 2) + e] * pr : e < L ? bwd[nb + e + 1] * (1 - bel[e]) * pr : 0;
      }
      bwd[base + i] = v;
    }
  }
  const m = new Float64Array(L);
  for (let i = 0; i < L; i++) {
    let s = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let st0 = i - len + 1; st0 <= i; st0++) {
        if (st0 < 0 || st0 + len > L) continue;
        const pr = prod(st0, st0 + len);
        if (pr === 0) continue;
        const e = st0 + len;
        const left = j === 0 ? fwd[st0] : st0 >= 1 ? fwd[j * (L + 1) + st0 - 1] * (1 - bel[st0 - 1]) : 0;
        const right = j === k - 1 ? bwd[k * (L + 2) + e] : e < L ? bwd[(j + 1) * (L + 2) + e + 1] * (1 - bel[e]) : 0;
        s += left * pr * right;
      }
    }
    m[i] = s / tot;
  }
  return m;
}
// Two-message loopy BP, few iterations (early stop keeps beliefs calibrated).
function beliefProp(p: any, g: Int8Array, iters: number) {
  const Wd = p.w, H = p.h, n = Wd * H;
  let tot = 0;
  for (let y = 0; y < H; y++) for (const c of p.rows[y]) tot += c;
  const prior = tot / n, lp = Math.log(prior / (1 - prior));
  const r = new Float64Array(n).fill(prior), c = new Float64Array(n).fill(prior), b = new Float64Array(n);
  const rb = new Float64Array(Wd), cb = new Float64Array(H);
  const clamp = (v: number) => (v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v);
  const cmb = (l1: number, l2: number) => 1 / (1 + Math.exp(-(l1 + l2)));
  for (let it = 0; it < iters; it++) {
    let maxd = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < Wd; x++) {
        const i = y * Wd + x;
        rb[x] = g[i] === F ? 1 : g[i] === E ? 0 : clamp(cmb(lp, Math.log(c[i] / (1 - c[i]))));
      }
      W += 2;
      const m = lineMarg(p.rows[y], rb);
      if (!m) return null;
      for (let x = 0; x < Wd; x++) {
        const i = y * Wd + x;
        if (g[i] !== U) continue;
        const d = Math.abs(m[x] - r[i]);
        if (d > maxd) maxd = d;
        r[i] = r[i] * 0.5 + m[x] * 0.5;
      }
    }
    for (let x = 0; x < Wd; x++) {
      for (let y = 0; y < H; y++) {
        const i = y * Wd + x;
        cb[y] = g[i] === F ? 1 : g[i] === E ? 0 : clamp(cmb(lp, Math.log(r[i] / (1 - r[i]))));
      }
      W += 2;
      const m = lineMarg(p.cols[x], cb);
      if (!m) return null;
      for (let y = 0; y < H; y++) {
        const i = y * Wd + x;
        if (g[i] !== U) continue;
        const d = Math.abs(m[y] - c[i]);
        if (d > maxd) maxd = d;
        c[i] = c[i] * 0.5 + m[y] * 0.5;
      }
    }
    if (maxd < 0.002) break;
  }
  for (let i = 0; i < n; i++) {
    if (g[i] === F) { b[i] = 1; continue; }
    if (g[i] === E) { b[i] = 0; continue; }
    b[i] = cmb(lp + Math.log(r[i] / (1 - r[i])), Math.log(c[i] / (1 - c[i])));
  }
  return b;
}
function solveOne(p: any) {
  const n = p.w * p.h;
  const budget = n >= 2500 ? 100000 : n >= 1500 ? 220000 : 60000;
  const startW = W;
  const g = new Int8Array(n);
  const pr = probe(p, g, startW + 120000);
  if (pr === 'solved') return g;
  let beliefs: Float64Array | null = null, sinceBP = 1e9;
  const rec = (gg: Int8Array): Int8Array | null => {
    if (W - startW > budget) return null;
    const s = lineSolve(p, gg);
    if (s === 'contradiction' || W - startW > budget) return null;
    if (s === 'solved') return gg;
    if (!beliefs || sinceBP >= 4) { beliefs = beliefProp(p, gg, 3); sinceBP = 0; }
    const b = beliefs;
    if (b) {
      let bi = -1, bc = -1;
      for (let i = 0; i < n; i++) if (gg[i] === U) { const cc = Math.abs(b[i] - 0.5); if (cc > bc) { bc = cc; bi = i; } }
      if (bi >= 0) {
        for (const v of b[bi] >= 0.5 ? [F, E] : [E, F]) {
          const g2 = gg.slice();
          g2[bi] = v;
          sinceBP++;
          const r = rec(g2);
          if (r) return r;
          if (W - startW > budget) return null;
        }
        return null;
      }
    }
    for (let i = 0; i < n; i++) if (gg[i] === U) {
      for (const v of [F, E]) {
        const g2 = gg.slice();
        g2[i] = v;
        const r = rec(g2);
        if (r) return r;
        if (W - startW > budget) return null;
      }
      return null;
    }
    return null;
  };
  return rec(g) ?? g;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = solveOne(p);
  const rows: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0; x < p.w; x++) s += g[y * p.w + x] === F ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
