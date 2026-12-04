// Nonogram solver v2: kit line-solve + probe (small puzzles) + BP(3)-guided DFS.
// Deterministic: budgets are work counters only (no clock, no unseeded random).
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt for i001..i010.
import fs from 'node:fs';
const U = 0, F = 1, E = 2;
function readPuzzle(id) {
  const lines = fs.readFileSync(`/input/${id}/puzzle.txt`, 'utf8').trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = l => l.trim() === '0' ? [] : l.trim().split(' ').map(Number);
  return { width: W, height: H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}
// Exact line solve (kit's fwd/bwd reachability). Writes forced cells into out; false = contradiction.
function solveLine(line, clue, out) {
  const L = line.length, k = clue.length;
  const eb = new Int32Array(L + 1), fb = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) { eb[i + 1] = eb[i] + (line[i] === E ? 1 : 0); fb[i + 1] = fb[i] + (line[i] === F ? 1 : 0); }
  const noE = (a, b) => eb[b] - eb[a] === 0, noF = (a, b) => fb[b] - fb[a] === 0;
  const W1 = L + 1, fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2, bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const canE = new Uint8Array(L), fill = new Int32Array(L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fill[s]++; fill[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fill[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}
function verify(p, g) {
  const { width: W, height: H } = p;
  const clueOf = (cells) => { const o = []; let r = 0; for (const c of cells) { if (c === F) r++; else if (r) { o.push(r); r = 0; } } if (r) o.push(r); return o; };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(clueOf(g.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
  for (let x = 0; x < W; x++) if (!same(clueOf(Array.from({ length: H }, (_, y) => g[y * W + x])), p.cols[x])) return false;
  return true;
}
// Line solving to fixpoint (dirty tracking). Returns {status, work}.
function lineSolve(p, g, budget, dr, dc) {
  const { width: W, height: H, rows, cols } = p;
  const rowDirty = dr ?? new Uint8Array(H).fill(1);
  const colDirty = dc ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W), rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H), colOut = new Int8Array(H);
  let work = 0;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rowBuf[x] = g[y * W + x]; if (rowBuf[x] === U) unk++; }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf, rows[y], rowOut)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) if (rowOut[x] !== rowBuf[x]) { g[y * W + x] = rowOut[x]; colDirty[x] = 1; more = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { colBuf[y] = g[y * W + x]; if (colBuf[y] === U) unk++; }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf, cols[x], colOut)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) if (colOut[y] !== colBuf[y]) { g[y * W + x] = colOut[y]; rowDirty[y] = 1; more = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return { status: 'stuck', work };
  return { status: verify(p, g) ? 'solved' : 'contradiction', work };
}
function trial(p, g, cell, value, budget) {
  const gg = g.slice(); gg[cell] = value;
  const { width: W, height: H } = p;
  const dr = new Uint8Array(H), dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
  const r = lineSolve(p, gg, budget, dr, dc);
  return { grid: gg, status: r.status, work: r.work };
}
// Probing: each unknown cell tried both ways; a contradicting value is ruled out.
function probe(p, g, budget) {
  let work = 0;
  let r = lineSolve(p, g, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      const a = trial(p, g, cell, F, budget - work);
      work += a.work;
      if (a.status === 'solved') { g.set(a.grid); return { status: 'solved', work }; }
      const b = trial(p, g, cell, E, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contradiction') { g.set(b.grid); return { status: 'solved', work }; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', work };
      let changed = false;
      if (a.status === 'contradiction') { g.set(b.grid); changed = true; }
      else if (b.status === 'contradiction') { g.set(a.grid); changed = true; }
      else {
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) { g[i] = a.grid[i]; changed = true; }
        }
        if (changed) {
          r = lineSolve(p, g, budget - work);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}
// Weighted line marginals (counting DP). bel[i] in (0,1). Returns Float64Array or null.
function lineMarg(clue, bel) {
  const L = bel.length, k = clue.length;
  const lp = new Float64Array(L + 1);
  for (let i = 0; i < L; i++) lp[i + 1] = lp[i] + (bel[i] <= 0 ? -1e9 : Math.log(bel[i]));
  const prod = (a, b) => Math.exp(lp[b] - lp[a]);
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
        if (pr > 0) {
          if (j === 1) v += fwd[s] * pr;
          else if (s >= 1) v += fwd[pb + s - 1] * (1 - bel[s - 1]) * pr;
        }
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
        if (pr > 0) {
          if (j === k - 1) v += bwd[k * (L + 2) + e] * pr;
          else if (e < L) v += bwd[nb + e + 1] * (1 - bel[e]) * pr;
        }
      }
      bwd[base + i] = v;
    }
  }
  const m = new Float64Array(L);
  for (let i = 0; i < L; i++) {
    let s = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s0 = i - len + 1; s0 <= i; s0++) {
        if (s0 < 0 || s0 + len > L) continue;
        const e = s0 + len, pr = prod(s0, e);
        if (pr === 0) continue;
        const left = j === 0 ? fwd[s0] : (s0 >= 1 ? fwd[j * (L + 1) + s0 - 1] * (1 - bel[s0 - 1]) : 0);
        const right = j === k - 1 ? bwd[k * (L + 2) + e] : (e < L ? bwd[(j + 1) * (L + 2) + e + 1] * (1 - bel[e]) : 0);
        s += left * pr * right;
      }
    }
    m[i] = s / tot;
  }
  return m;
}
// Loopy BP (3 iters, damping 0.5). Returns beliefs or null. st.work counts DP calls.
function beliefProp(p, g, st) {
  const { width: W, height: H } = p;
  const n = W * H;
  let tot = 0;
  for (let y = 0; y < H; y++) for (const c of p.rows[y]) tot += c;
  const prior = tot / n, lp = Math.log(prior / (1 - prior));
  const r = new Float64Array(n).fill(prior), c = new Float64Array(n).fill(prior), b = new Float64Array(n);
  const rb = new Float64Array(W), cb = new Float64Array(H);
  const clamp = v => v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v;
  const combine = (l1, l2) => 1 / (1 + Math.exp(-(l1 + l2)));
  for (let it = 0; it < 3; it++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) { const i = y * W + x; rb[x] = g[i] === F ? 1 : g[i] === E ? 0 : clamp(combine(lp, Math.log(c[i] / (1 - c[i])))); }
      st.work++;
      const m = lineMarg(p.rows[y], rb);
      if (!m) return null;
      for (let x = 0; x < W; x++) { const i = y * W + x; if (g[i] === U) r[i] = r[i] * 0.5 + m[x] * 0.5; }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) { const i = y * W + x; cb[y] = g[i] === F ? 1 : g[i] === E ? 0 : clamp(combine(lp, Math.log(r[i] / (1 - r[i])))); }
      st.work++;
      const m = lineMarg(p.cols[x], cb);
      if (!m) return null;
      for (let y = 0; y < H; y++) { const i = y * W + x; if (g[i] === U) c[i] = c[i] * 0.5 + m[y] * 0.5; }
    }
  }
  for (let i = 0; i < n; i++) {
    if (g[i] === F) { b[i] = 1; continue; }
    if (g[i] === E) { b[i] = 0; continue; }
    b[i] = combine(lp + Math.log(r[i] / (1 - r[i])), Math.log(c[i] / (1 - c[i])));
  }
  return b;
}
// Solve one puzzle. Work budget is deterministic (line-solve calls).
function solvePuzzle(p, budget) {
  const st = { work: 0, nodes: 0, sinceBP: 1e9, beliefs: null };
  const g0 = new Int8Array(p.width * p.height);
  const n = p.width * p.height;
  // Probe at root for small/medium puzzles (helps i005-class); skip for the big ones.
  if (n < 2500) {
    const pr = probe(p, g0, Math.min(200000, budget));
    st.work += pr.work;
    if (pr.status === 'solved') return { grid: g0, work: st.work };
    if (pr.status === 'contradiction') return { grid: null, work: st.work };
  }
  const rec = (g) => {
    if (st.work > budget) return null;
    const s = lineSolve(p, g, budget - st.work);
    st.work += s.work;
    if (s.status === 'contradiction') return null;
    if (s.status === 'solved') return g;
    if (!st.beliefs || st.sinceBP >= 4) { st.beliefs = beliefProp(p, g, st); st.sinceBP = 0; }
    const b = st.beliefs;
    st.nodes++;
    if (b) {
      let bi = -1, bc = -1;
      for (let i = 0; i < g.length; i++) if (g[i] === U) { const cc = Math.abs(b[i] - 0.5); if (cc > bc) { bc = cc; bi = i; } }
      if (bi >= 0) {
        for (const v of b[bi] >= 0.5 ? [F, E] : [E, F]) {
          const g2 = g.slice(); g2[bi] = v;
          st.sinceBP++;
          const r = rec(g2);
          if (r) return r;
          if (st.work > budget) return null;
        }
        return null;
      }
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) {
      for (const v of [F, E]) {
        const g2 = g.slice(); g2[i] = v;
        const r = rec(g2);
        if (r) return r;
        if (st.work > budget) return null;
      }
      return null;
    }
    return null;
  };
  const r = rec(g0);
  if (r) return { grid: r, work: st.work };
  // Best effort: propagate once more and fill remaining unknowns by belief (or '.').
  const g = g0.slice();
  const s = lineSolve(p, g, budget - st.work);
  st.work += s.work;
  const b = beliefProp(p, g, st);
  for (let i = 0; i < g.length; i++) if (g[i] === U) g[i] = b && b[i] >= 0.5 ? F : E;
  return { grid: g, work: st.work };
}
for (let i = 1; i <= 10; i++) {
  const id = 'i' + String(i).padStart(3, '0');
  const p = readPuzzle(id);
  const budget = 100000;
  const { grid } = solvePuzzle(p, budget);
  const outDir = `/output/${id}`;
  fs.mkdirSync(outDir, { recursive: true });
  const content = Array.from({ length: p.height }, (_, y) =>
    Array.from({ length: p.width }, (_, x) => grid[y * p.width + x] === F ? '#' : '.').join('')).join('\n') + '\n';
  fs.writeFileSync(`${outDir}/solution.txt`, content);
}
