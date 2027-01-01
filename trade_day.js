// Trade machine v2 (11/29). Data: window.TD (trade_data.js, rebuilt every morning by gm_tools.py), window.NAMES.
(function () {
const D = window.TD, NM = window.NAMES, $ = s => document.querySelector(s);
// 12/5 Jacob: title odds are never 0. Even a long shot has a chance, so they show at least 0.1%
const TITLE_MIN = .001; Object.values(D.teams || {}).forEach(T => { if (T.title != null) T.title = Math.max(TITLE_MIN, T.title) });
const TEAMS = Object.keys(D.teams).sort();
const PL = {}, PK = {};
function reindex() {   // rebuild the roster and pick lookups from D (GM mode calls this after it moves players and picks)
  Object.keys(PL).forEach(k => delete PL[k]); Object.keys(PK).forEach(k => delete PK[k]);
  D.players.forEach(p => { if (p.out && p.mpg0 == null) { p.mpg0 = p.mpg; p.mpg = Math.round((p.mpg || 0) * (p.play_frac || 0) * 10) / 10 } });   // 12/6: out long term plays only the share of the season he'll be back for
  D.players.filter(p => !p.dead).forEach(p => { (PL[p.team] = PL[p.team] || []).push(p) });
  Object.values(PL).forEach(a => a.sort((x, y) => y.sal - x.sal));
  Object.entries(D.picks).forEach(([t, a]) => a.forEach(p => PK[p.id] = Object.assign({ owner: t }, p)));
}
reindex();
const f1 = v => (v >= 0 ? '+' : '−') + Math.abs(v).toFixed(1), f2 = v => (v >= 0 ? '+' : '−') + Math.abs(v).toFixed(2), m1 = v => '$' + v.toFixed(1) + 'M', sm = v => (v >= 0 ? '+' : '−') + '$' + Math.abs(v).toFixed(1) + 'M';
const pc = v => Math.round(v * 100) + '%', esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const nk = s => String(s).normalize('NFKD').replace(/[̀-ͯ]/g, '').toLowerCase().replace(/[^a-z ]/g, '').replace(/ (jr|sr|ii|iii|iv)\b/g, '').trim();
function findP(t, n) { const a = PL[t] || []; return a.find(p => p.name === n) || a.find(p => nk(p.name) === nk(n)) }
const PROT = [0, 1, 3, 4, 5, 8, 10, 14, 20];

// ---------- pick math: where a pick lands (simulated), what it is worth, protections, swaps ----------
function dist(orig, y, rd) { const d = D.dist[orig] && D.dist[orig][y]; return d ? d[rd - 1] : null }
function slotVal(i, rd) { return D.curve[(rd === 1 ? 0 : 30) + i] }
function ev(orig, y, rd, prot) { const d = dist(orig, y, rd); if (!d) return null; let v = 0, c = 0; d.forEach((p, i) => { if (i >= (prot || 0)) { v += p * slotVal(i, rd); c += p } }); return { v, c } }
function swapGain(a, b, y, rd, mode) {   // holder owns pick b; gets the better ('best') or worse ('worst') of a and b. Change in the holder's value.
  const da = dist(a, y, rd), db = dist(b, y, rd); if (!da || !db) return 0; let e = 0, eb = 0;
  db.forEach((pb, j) => { eb += pb * slotVal(j, rd); da.forEach((pa, i) => { e += pa * pb * slotVal(mode === 'worst' ? Math.max(i, j) : Math.min(i, j), rd) }) });
  return e - eb;
}
function mate(p, R) { return (D.picks[R] || []).find(q => q.year === p.year && q.rd === p.rd && q.clean && q.orig === R) || (D.picks[R] || []).find(q => q.year === p.year && q.rd === p.rd && q.clean) }

// ---------- state ----------
let S = { teams: ['BOS', 'ORL'], sel: {}, dest: {}, cash: {}, tpe: {}, date: D.asof, rep: {}, prot: {}, swap: {} };
function key(kind, id) { return kind + ':' + id }
function stateFromHash(hs) {
  const st = { teams: ['BOS', 'ORL'], sel: {}, dest: {}, cash: {}, tpe: {}, date: D.asof, rep: {}, prot: {}, swap: {} };
  const h = new URLSearchParams(hs.replace(/^#/, '')); if (!h.get('t')) return null;
  st.teams = h.get('t').split(',').filter(t => D.teams[t]).slice(0, 3);
  (h.get('a') || '').split('|').filter(Boolean).forEach(x => { let [k, d] = x.split('>'); if (k[0] === 'p') { const [t, n] = k.slice(2).split('~'), p = findP(t, n); if (!p) return; k = 'p:' + t + '~' + p.name } st.sel[k] = 1; if (d) st.dest[k] = d });
  (h.get('c') || '').split('|').filter(Boolean).forEach(x => { const [t, v] = x.split(':'); st.cash[t] = parseFloat(v) || 0 });
  (h.get('x') || '').split('|').filter(Boolean).forEach(x => { const [t, v] = x.split(':'); st.tpe[t] = parseInt(v) });
  (h.get('pr') || '').split('|').filter(Boolean).forEach(x => { const [k, v] = x.split('='); st.prot['k:' + k] = parseInt(v) });
  (h.get('sw') || '').split('|').filter(Boolean).forEach(x => { const [k, v] = x.split('='); st.swap['k:' + k] = v });
  st.date = h.get('d') || D.asof; return st;
}
function hashOf(st) {
  const a = Object.keys(st.sel).map(k => k + (st.teams.length > 2 && st.dest[k] ? '>' + st.dest[k] : '')).join('|');
  const c = Object.entries(st.cash).filter(([t, v]) => v > 0).map(([t, v]) => t + ':' + v).join('|');
  const x = Object.entries(st.tpe).filter(([t, v]) => v >= 0).map(([t, v]) => t + ':' + v).join('|');
  const pr = Object.entries(st.prot).filter(([k, v]) => v > 0 && st.sel[k]).map(([k, v]) => k.slice(2) + '=' + v).join('|');
  const sw = Object.entries(st.swap).filter(([k, v]) => v && st.sel[k]).map(([k, v]) => k.slice(2) + '=' + v).join('|');
  return '#t=' + st.teams.join(',') + (a ? '&a=' + encodeURIComponent(a) : '') + (c ? '&c=' + c : '') + (x ? '&x=' + x : '') + (pr ? '&pr=' + pr : '') + (sw ? '&sw=' + sw : '') + (st.date !== D.asof ? '&d=' + st.date : '');
}
function readHash() { const st = stateFromHash(location.hash); if (st) { st.rep = S.rep; S = st } }
function _oldRead() {
  const h = new URLSearchParams(location.hash.slice(1)); if (!h.get('t')) return;
  S.teams = h.get('t').split(',').filter(t => D.teams[t]).slice(0, 3); S.sel = {}; S.dest = {}; S.cash = {}; S.tpe = {}; S.prot = {}; S.swap = {};
  (h.get('a') || '').split('|').filter(Boolean).forEach(x => { let [k, d] = x.split('>'); if (k[0] === 'p') { const [t, n] = k.slice(2).split('~'), p = findP(t, n); if (!p) return; k = 'p:' + t + '~' + p.name } S.sel[k] = 1; if (d) S.dest[k] = d });
  (h.get('c') || '').split('|').filter(Boolean).forEach(x => { const [t, v] = x.split(':'); S.cash[t] = parseFloat(v) || 0 });
  (h.get('x') || '').split('|').filter(Boolean).forEach(x => { const [t, v] = x.split(':'); S.tpe[t] = parseInt(v) });
  (h.get('pr') || '').split('|').filter(Boolean).forEach(x => { const [k, v] = x.split('='); S.prot['k:' + k] = parseInt(v) });
  (h.get('sw') || '').split('|').filter(Boolean).forEach(x => { const [k, v] = x.split('='); S.swap['k:' + k] = v });
  S.date = h.get('d') || D.asof;
}
function writeHash() { history.replaceState(null, '', hashOf(S)) }
function ownerOf(k) { const [kind, id] = k.split(':'); if (kind === 'p') return id.split('~')[0]; return PK[id] ? PK[id].owner : null }
function destOf(k, st) { st = st || S; const o = ownerOf(k); if (st.teams.length === 2) return st.teams.find(t => t !== o); return st.dest[k] || st.teams.find(t => t !== o) }
function player(k) { const [t, n] = k.slice(2).split('~'); return findP(t, n) }
const clone = st => JSON.parse(JSON.stringify(st));

// ---------- rules + evaluation (pure: takes a state, returns results) ----------
/* 12/11: rates since 2025-26 (CBA Art. VII Sec. 2(d)(2)) */ function tax(over, rep) { if (over <= 0) return 0; const r = rep ? [3, 3.25, 5.5, 6.75] : [1, 1.25, 3.5, 4.75]; let t = 0, i = 0; while (over > 1e-9) { const rate = i < 4 ? r[i] : r[3] + 0.5 * (i - 3), c = Math.min(D.tax_step, over); t += c * rate; over -= c; i++ } return t }
/* 12/11: p = tax payroll (tax, cap), x = what the apron payroll counts on top of it (unlikely incentives) */ function status(p, x = 0) { return p + x >= D.a2 ? 'Over 2nd apron' : p + x >= D.a1 ? 'Over 1st apron' : p >= D.tax ? 'Over tax' : p >= D.cap ? 'Over cap' : 'Under cap' }
const xaOf = T => (T && T.xa) || 0, repOf = (t, st) => st.rep[t] ?? !!D.teams[t].rep;
function share(p) { return Math.min(p.mpg || 0, 34) / 48 }
// 12/5: team strength per player = 50% impact + 50% box score quality (gm_tools str, backtest/star_power_test.py). Falls back to impact
// 12/7 Jacob (eye test: Capela for Okongwu fair, Kalkbrenner for Thiero an F): the engine picked who plays by overall but scored them on
// impact alone, so a 75 overall with a weak impact number made his new team worse. Now each player's strength is 50% str and 50% what his
// overall says (str fit on overall among 15+ mpg players, r = .87), and a role check: a player in fewer than 20 minutes a night this season
// (5+ games) is pulled toward replacement level by his share of 20. Team strength vs this season's net rating: r .715 -> .737
let SVF = null;
function svFit() { const r = PL_ALL().filter(p => !p.dead && (p.mpg || 0) >= 15 && p.str != null && p.ovr), n = r.length; if (n < 30) return { a: 0, b: 0, R: -1, ok: false };
  const mx = r.reduce((s, p) => s + p.ovr, 0) / n, my = r.reduce((s, p) => s + p.str, 0) / n, a = r.reduce((s, p) => s + (p.ovr - mx) * (p.str - my), 0) / r.reduce((s, p) => s + (p.ovr - mx) ** 2, 0);
  const st = r.map(p => p.str).sort((x, y) => x - y); return { a, b: my - a * mx, R: st[Math.floor(.1 * n)], ok: true } }
function PL_ALL() { return D.players || [] }
function sv(p) { let s = p.str != null ? p.str : (p.imp || 0); SVF = SVF || svFit();
  if (SVF.ok && p.ovr) s = .5 * s + .5 * (SVF.a * p.ovr + SVF.b);
  if (SVF.ok && s > SVF.R && (p.gp || 0) >= 5) s = SVF.R + (s - SVF.R) * Math.min(1, (p.mpg0 ?? p.mpg ?? 0) / 20);   // mpg0: real minutes before the injury discount
  return s }
// 12/5 Jacob: a trade used to count each player at his OLD team's minutes, so minutes weren't conserved (send out 148 a night, take back
// 110, and the missing 38 counted as nothing). Now a team's strength is its full 240 minute rotation, built the way the Roster page
// suggests minutes: top 10 players who play, by overall; each gets 70% from a ladder (34 for the best down to 8 for the 10th) and
// 30% from his real minutes, scaled to 240, max 40. A move's on paper change = strength after minus strength before
const ROT_LADDER = [34, 33, 32, 31, 30, 24, 20, 16, 12, 8];
// 12/26 Jacob (Sengun, Davis, Clingan and Queta together graded as a great team): only so many minutes exist at each spot. 48 a night at
// each of the five, and players slide to any spot they've really played (10%+ of their minutes, posmix.py), so lineups reshuffle to fit. Down the list by overall, each player takes the next
// slot as far as his spot has room. What he can't use goes to the next man who fits
const spotsOf = p => p.omsp || ({ PG: 1, SG: 2, SF: 4, PF: 8, C: 16 })[p.pp] || 31, N1 = [...Array(32)].map((_, i) => [1, 2, 4, 8, 16].filter(b => i & b).length);
function rotMin(ps) {   // [player, minutes, minutes he'd get if position didn't matter]
  const L = ps.filter(p => !p.dead && (p.mpg || 0) > 0).sort((a, b) => (b.ovr || 0) - (a.ovr || 0) || (b.mpg || 0) - (a.mpg || 0)), load = Array(32).fill(0), out = []; if (!L.length) return out;
  const n = Math.min(10, L.length), k = 240 / ROT_LADDER.slice(0, n).reduce((a, b) => a + b, 0), 
    // the most minutes he can get if everyone else is allowed to slide to another spot they play: for every group of spots, players who can only play there can't pass 48 a spot
    free = p => { const m = spotsOf(p); let f = 48; for (let S = 1; S < 32; S++) if ((S & m) === m) f = Math.min(f, 48 * N1[S] - load[S]); return f }, use = (p, x) => { const m = spotsOf(p); for (let S = 1; S < 32; S++) if ((S & m) === m) load[S] += x }; let slot = 0, tot = 0, carry = 0;
  L.forEach((p, i) => { const full = i < n ? Math.min(40, ROT_LADDER[i] * k) : 0; if (slot >= n) { if (full) out.push([p, 0, full]); return } const want = Math.min(38, ROT_LADDER[slot] * k + carry), m = Math.max(0, Math.min(want, free(p))); if (m < 6) { if (full) out.push([p, 0, full]); return } use(p, m); out.push([p, m, full]); tot += m; carry = Math.max(0, ROT_LADDER[slot] * k + carry - m); slot++ });
  for (const r of [...out].reverse()) { if (tot >= 239.9) break; if (!r[1]) continue; const a = Math.max(0, Math.min(38 - r[1], free(r[0]), 240 - tot)); r[1] += a; tot += a; use(r[0], a) }
  if (tot < 239.9 && L.length > 5) out.push([null, 240 - tot, 0]); return out }
function rotStr(ps) { const R = rotMin(ps); return R.reduce((a, [p, m]) => a + (p ? sv(p) : Math.min(-.6, SVF && SVF.ok ? SVF.R : -1)) * m / 48, 0) + mixOf(R).tot }
// ---------- skills: what players bring and what teams lack (12/27 Jacob: "a team that needs shooting or interior defense") ----------
// eight grades per player from skill_grades.py (75 = average rotation player). Everything here works on the roster as it is now, so needs change with every trade.
// Tested on 386 team seasons (War Room/Research/skill_needs/curve.py): at the same talent, extra shot creators overlap (the first one is free, the ones after him take each other's shots) and a team
// without good passers plays below its talent. Better in 11 of 13 left out seasons, same size in 2014 to 2019 and 2020 to 2026. We use a third of what was measured. Threes, defense and rebounding showed no extra effect
const SKN = ['Inside Scoring', '3s', 'Shot Creation', 'Passing', 'Inside Defense', 'Outside Defense', 'Offensive Rebounding', 'Defensive Rebounding'], SKTOP = [5, 5, 5, 5, 3, 5, 3, 3], SKG = [45, 56, 66, 75, 83, 90, 95, 99], SKZ = [-2.6, -1.28, -.67, 0, .67, 1.28, 1.88, 2.6];
let SKB = null;   // where the 30 teams started: set once when the page loads, so everyone is ranked against the same league
const skz = (p, i) => lerp(p.sk[i], SKG, SKZ);
const passTop = R => { const q = R.filter(([p, m]) => p && p.sk && m > 6).map(([p, m]) => skz(p, 3) * Math.min(1, m / 22)).sort((a, b) => b - a); return q.length > 1 ? (q[0] + q[1]) / 2 : null };
function mixOf(R) { if (!SKB) return { pass: 0, create: 0, tot: 0 }; let sum = 0, top = 0; R.forEach(([p, m]) => { if (p && p.sk && m) { const x = Math.max(0, skz(p, 2) - .67) * m / 48; sum += x; top = Math.max(top, x) } }); const b = passTop(R);
  const pass = b == null ? 0 : .85 * Math.min(0, Math.max(-1.2, b - SKB.pass)), create = -1.1 * Math.min(1.5, sum - top); return { pass, create, tot: pass + create } }
// how a trade changes those two, in points per 100
function mixDelta(t, inP, outP) { const out = new Set(outP.map(p => p.name)), cur = (PL[t] || []).filter(p => !p.dead), a = mixOf(rotMin(cur)), b = mixOf(rotMin([...cur.filter(p => !out.has(p.name)), ...inP])); return { pass: b.pass - a.pass, create: b.create - a.create, was: a, now: b } }
// a team is as good at a skill as its best few players at it, by how much they play
const skTeam = ps => { const mn = p => (p.play_frac || 0) >= .25 ? p.mpg0 ?? p.mpg ?? 0 : p.mpg || 0, L = ps.filter(p => !p.dead && p.sk && mn(p) > 0), W = [1, .7, .45, .3, .2];   // an injured player who'll be back this season still counts: nobody replaces a star over a few weeks
  return SKN.map((_, i) => { const q = L.map(p => (p.sk[i] - 60) * Math.min(1, mn(p) / 28)).sort((a, b) => b - a).slice(0, SKTOP[i]); return q.length ? q.reduce((a, x, k) => a + x * W[k], 0) / W.slice(0, q.length).reduce((a, x) => a + x, 0) : 0 }) };
function skBase() { const ts = Object.keys(PL).filter(t => D.teams[t]); if ((D.players || []).filter(p => p.sk).length < 250) return; const V = {}, P = ts.map(t => passTop(rotMin(PL[t]))).filter(x => x != null).sort((x, y) => x - y); ts.forEach(t => { V[t] = skTeam(PL[t]) }); SKB = { V, pass: P[Math.floor(P.length / 2)] } }
let skC = new WeakMap();
function skRanks(t) { const L = PL[t]; if (!SKB || !L) return null; let r = skC.get(L); if (!r) { const v = skTeam(L); r = SKN.map((_, i) => 1 + Object.keys(SKB.V).filter(u => u !== t && SKB.V[u][i] > v[i]).length); skC.set(L, r) } return r }
// a team's biggest needs right now, worst first: [skill number, rank, how badly 0 to 1]
const needsOf = t => { const r = skRanks(t); return r ? r.map((x, i) => [i, x, Math.max(0, (x - 16) / 14)]).filter(x => x[2] > 0).sort((a, b) => b[1] - a[1]).slice(0, 3) : [] };
// what he specializes in: strong for the league AND clearly above the rest of his own game (Jacob 12/27)
const goodAt = p => { if (!p.sk) return []; const m = p.sk.reduce((a, x) => a + x, 0) / p.sk.length; return p.sk.map((g, i) => [i, g]).filter(x => x[1] >= 83 && x[1] - m >= 8).sort((a, b) => b[1] - a[1]) };
// does he bring what they lack? About 0 for an ordinary player, up to 1
const skMatch = (p, N) => p.sk ? Math.max(-1, Math.min(1, N.reduce((a, [i, , n], k) => a + [1, .7, .5][k] * n * Math.max(-.5, Math.min(1, (p.sk[i] - 75) / 18)), 0))) : 0;
// a tiebreaker, up to a quarter of a 1st. Of 674 traded rotation players since 2014 only 51% went to a team that lacked their best skill, so it never decides a deal that isn't close
const FITMAX = .25;
function fitPush(t, inP, outP, w) { const N = needsOf(t); if (!N.length) return { v: 0 }; const f = p => Math.max(0, Math.min(1, (oOf(p) - 66) / 10)) * skMatch(p, N), S = a => a.reduce((x, p) => x + f(p), 0), v = FITMAX * (.2 + .8 * w) * Math.max(-1, Math.min(1, S(inP) - S(outP))), L = v > 0 ? inP : outP;
  let bi = null, bv = .05, bn = 0; N.forEach(([i, , n], k) => L.forEach(p => { if (p.sk) { const x = n * [1, .7, .5][k] * (p.sk[i] - 75) / 18; if (x > bv) { bv = x; bi = i; bn = n } } })); return { v, i: bi, big: bn >= .34, skill: bi == null ? null : SKN[bi], who: v > 0 ? 'in' : 'out' } }
// change in a team's strength when players leave and join it
function rotDelta(t, inP, outP) { const out = new Set(outP.map(p => p.name)), cur = (PL[t] || []).filter(p => !p.dead);
  return rotStr([...cur.filter(p => !out.has(p.name)), ...inP]) - rotStr(cur) }
function sig(z) { return 1 / (1 + Math.exp(-z)) }
function pickEntry(k, st) {
  const p = PK[k.slice(2)], R = destOf(k, st), sw = st.swap[k], pr = st.prot[k] || 0;
  if (sw && p.clean) { const m = mate(p, R); if (m) { const g = swapGain(p.orig, m.orig, p.year, p.rd, sw); return { p, kind: 'swap', mode: sw, mate: m, v: g, label: `${p.year} ${p.rd === 1 ? '1st' : '2nd'} swap (${R} gets the ${sw === 'worst' ? 'worse' : 'better'} of ${p.orig}'s and ${m.orig}'s)`, conv: 1 } } }
  if (pr && p.clean) { const e = ev(p.orig, p.year, p.rd, pr); return { p, kind: 'pick', v: e.v, conv: e.c, label: `${p.label.split(' (')[0]} (top ${pr} protected)` } }
  return { p, kind: 'pick', v: p.value, conv: p.conveys ?? 1, label: p.label };
}
function yesParts(t, side) {
  const st = D.teams[t].tl_status, vi = side.inP.reduce((s, p) => s + p.imp, 0), vo = side.outP.reduce((s, p) => s + p.imp, 0);
  const ag = a => a.length ? a.reduce((s, p) => s + (p.age || 27) * Math.max(p.sal, .5), 0) / a.reduce((s, p) => s + Math.max(p.sal, .5), 0) : 27;
  const dI = vi - vo, dA = ag(side.inP) - ag(side.outP), dS = side.inc - side.out, np = side.pkIn.reduce((s, e) => s + e.v, 0) - side.pkOut.reduce((s, e) => s + e.v, 0);
  const Z = { abs_imp: Math.abs(dI), abs_age: Math.abs(dA), abs_sal: Math.abs(dS), abs_pick: Math.abs(np), imp_vs_picks: Math.abs(dI + 1.5 * np) };
  ['contender', 'middle', 'rebuilder'].forEach(s => { const m = s === st ? 1 : 0; Z[s + '_d_imp'] = m * dI; Z[s + '_d_age'] = m * dA; Z[s + '_d_sal'] = m * dS; Z[s + '_picks'] = m * np });
  const c = {}; D.tl.cols.forEach((k, i) => { c[k] = D.tl.coef[i] * Z[k] });
  const grp = { 'Impact': ['abs_imp', st + '_d_imp'], 'Age': ['abs_age', st + '_d_age'], 'Salary': ['abs_sal', st + '_d_sal'], 'Picks': ['abs_pick', st + '_picks'], 'Balance of impact and picks': ['imp_vs_picks'] };
  const parts = Object.entries(grp).map(([g, ks]) => [g, ks.reduce((s, k) => s + (c[k] || 0), 0)]);
  return { p: sig(D.tl.b + Object.values(c).reduce((a, b) => a + b, 0)), dI, dA, dS, np, parts, st };
}
// ---------- would they do it: each team's gain by its own goals, in average-first-round-pick units ----------
// A deal gets done when BOTH teams come out ahead by what they are trying to do. Teams want different things
// (a contender pays future value for title odds, a seller takes it), which is why both can win the same trade.
const FIRST_M = 20;                                   // $20M of contract value or money = one average first
const GW = { Buy: { title: .2, top6: .03, sur: .5, pick: .7, money: .5 }, Hold: { title: .2, top6: .03, sur: 1, pick: 1, money: .5 }, Sell: { title: 0, top6: 0, sur: 1, pick: 1.25, money: .5 } };
const DEPTH_K = 10, DEPTH_LAM = 0.4;                // rotation size, and how much a bench bargain's surplus counts
const SIM_MAX = 0.5;                                  // similar players: only a deal within half a first of even is a real toss up
const CLOSE = 0.25;                                   // within a quarter of a first: a 2nd or two closes it
// ---- TEAM VALUE (test copy, 12/25). Research: War Room/Research/trade_value/REPORT.md
// A team adds up what a player gives it each season for six seasons, weighted by when that team needs to win. Units: average firsts.
// Stars sit on a steep curve (real trades: 8 overall points = about 4 times the price). Pay only matters for players who aren't stars.
const TV = { a: -.58, k: 1.45, H: { c: [1, .5, .22, .1, .05, .03], h: [.7, .7, .55, .4, .3, .22], r: [.2, .45, .7, .75, .65, .5] }, pick: { c: .8, r: 1.2 } };
Object.values(TV.H).forEach(h => { const s = h.reduce((a, x) => a + x, 0); h.forEach((x, i) => h[i] = x / s) });
const lerp = (x, X, Y) => { if (x <= X[0]) return Y[0]; for (let i = 1; i < X.length; i++) if (x <= X[i]) return Y[i - 1] + (Y[i] - Y[i - 1]) * (x - X[i - 1]) / (X[i] - X[i - 1]); return Y[Y.length - 1] };
const AGEX = [19, 20.5, 22.5, 24.5, 26.5, 28.5, 30.5, 32.5, 34.5, 37], AGEY = [1.6, 1.5, .8, .2, -.4, -1, -1.6, -1.9, -2.3, -2.9], VARX = [20, 22, 25, 29, 31], VARY = [7, 7, 5, 3, 2];
const PAYX = [64, 70, 73, 76, 79, 82, 85, 88, 92, 98], PAYY = [.014, .015, .023, .036, .069, .126, .2, .256, .293, .33];   // what free agents got for that overall, share of the cap (839 deals, 2018 to 2026)
const fairPay = o => lerp(o, PAYX, PAYY) * D.cap, oOf = p => p.ovr ?? 66;
// how much this team needs to win now, 1 = contender, 0 = rebuilder. An old core pushes a team that isn't winning toward selling
function coreAge(t) { const L = (PL[t] || []).filter(p => !p.dead).sort((a, b) => oOf(b) - oOf(a)).slice(0, 6); let s = 0, w = 0; L.forEach(p => { const x = Math.max(1, oOf(p) - 72); s += x * (p.age || 27); w += x }); return w ? s / w : 27 }
function nowOf(t) { const T = D.teams[t], base = T.stance === 'Buy' ? 1 : T.stance === 'Sell' ? 0 : .5; return T.stance === 'Hold' ? Math.max((PL[t] || []).some(p => !p.dead && oOf(p) >= 92 && (p.age || 27) <= 33) ? .55 : .2, Math.min(.7, base - .07 * (coreAge(t) - 27.5))) : base }
// young core: young on average, or built around a star 24 or under (Flagg, Şengün), whatever vets are next to him
const youngCore = t => { const L = (PL[t] || []).filter(p => !p.dead).sort((a, b) => oOf(b) - oOf(a)), b = L[0]; return coreAge(t) < 26 || !!b && L.slice(0, 2).some(p => (p.age || 27) <= 24.5 && oOf(p) >= 88) };
const mixW = (w, c, h, r) => w >= .5 ? h + (w - .5) * 2 * (c - h) : r + w * 2 * (h - r);
// years in the league count too: at the same age and overall, each extra season costs a young player about two thirds of what a year of age does
// (1,918 player seasons 2011 to 2023, years.py). So a 24 year old rookie grows like a younger player, and a 22 year old in his 4th season like an older one
const TYPX = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], TYPY = [1, 1.42, 1.97, 2.34, 2.83, 3.52, 4.23, 5.03, 5.69, 6.63, 7.4];
const yAge = p => { const a = p.age || 27; return p.exp == null || !p.age ? a : a + Math.max(-1.5, Math.min(1.5, .48 * (p.exp + 1 - lerp(a - .5, TYPX, TYPY)))) * lerp(a, [28, 31], [1, 0]) * lerp(oOf(p), [76, 82], [1, 0]) };   // not clear for good players, so it fades out by 82 (years2.py)
// how ready a team is to move on from a young player who hasn't worked out: 4+ seasons in, 24 to 26, still only a bench player
// (the 22 real in season swaps of a young player for just an older one were mostly these; Jacob 12/26: Mathurin for Finney-Smith is a toss up)
const moveOn = p => { const a = p.age || 27, c01 = x => Math.max(0, Math.min(1, x)); return (p.exp || 0) >= 4 && a <= 26.5 ? c01((yAge(p) - 24.2) / .8) * c01((75 - oOf(p)) / 2) : 0 };
function playParts(p, w) {
  let o = oOf(p), a = yAge(p), s2 = 0, v = 0;
  for (let y = 0; y < 6; y++) { v += mixW(w, TV.H.c[y], TV.H.h[y], TV.H.r[y]) * Math.exp(TV.a + TV.k * (Math.min(o, 99) - 84) / 8 + Math.min(.9, .5 * (TV.k / 8) ** 2 * s2)); o += lerp(a, AGEX, AGEY); s2 += lerp(a, VARX, VARY); a++ }
  // since 2020 good starters and stars under 30 have cost close to twice what they used to (recent.py)
  v *= 1 + .8 * Math.min(1, Math.max(0, (oOf(p) - 82) / 3)) * (oOf(p) < 87 ? lerp(p.age || 27, [28, 30], [1, 0]) : lerp(p.age || 27, [29, 33], [1, .3]));   // starters 84 to 86 who are 30+ have gone cheap
  if (oOf(p) < 71 && (p.age || 27) > 24) v *= .5;                                   // replacement level: anyone can sign this player for the minimum
  // a rookie keeps most of the value of the pick that got him. After that, draft slot says nothing his play doesn't (1,750 seasons, jacob3.py), so it fades fast,
  // and by year three only the ones who actually play well keep any (teams still pay a little for a young former lottery pick)
  if (p.dpk && (p.exp || 0) <= 3) v = Math.max(v, 2.1 * Math.pow(Math.max(0, (32 - p.dpk) / 31), 2.4) * [.68, .42, .3, .2][Math.min(3, p.exp || 0)] * (!p.exp ? Math.max(.35, Math.min(1, (oOf(p) - 62) / 12)) : Math.max(.2, Math.min(1, (oOf(p) - ((p.exp || 0) > 1 ? 67 : 62)) / 10))) * mixW(w, .65, .95, 1.05));
  const yrs = Math.min(3.5, (p.years || 1) - 1 + (D.left_frac ?? .5)), gap = p.sal - fairPay(oOf(p)), over = (gap > 0 ? Math.max(0, p.sal - 1.1 * fairPay(oOf(p))) : gap) * yrs, f = Math.max((p.age || 27) >= 31 ? .35 : 0, Math.min(1, Math.max(0, (88 - oOf(p)) / 6)));
  const pay = f * (over > 0 ? -Math.min(1.5, over / 55) * (.6 + .55 * w) : Math.min(.35, -over / 30 * .25));
  return { v, pay, tot: v + pay } }
const teamVal = (p, t) => playParts(p, nowOf(t)).tot;
// a first is worth more to a team that has few left, most of all when few of its own are left (Clippers, Bucks)
function pickNeed(t) { const F = (D.picks[t] || []).filter(p => p.rd === 1 && !p.frozen), tot = F.reduce((a, p) => a + p.value, 0), own = new Set(F.filter(p => p.orig === t || /\bown\b/i.test(p.label)).map(p => p.year)).size;
  return 1 + .35 * Math.max(0, 1 - tot / 6) + .35 * Math.max(0, 1 - own / 7) }
const TIERS = [1, .92, .75, .55, .4];                                               // the third and fourth piece in a pile is worth less than it looks: only so many minutes and roster spots
const ICON = { 'Stephen Curry': 'GSW', 'Nikola Jokić': 'DEN', 'Jayson Tatum': 'BOS', 'Joel Embiid': 'PHI', 'Devin Booker': 'PHX', 'Jamal Murray': 'DEN', 'Bam Adebayo': 'MIA', 'Damian Lillard': 'POR' };   // stars with 8+ seasons for this team: the fans and the owner come first (Jacob 12/25)
const age0 = p => p.age || 27;
const isIcon = (t, p) => ICON[p.name] === t && oOf(p) >= 84;
function franchise(t, p) { const o = oOf(p); return !p.talk && (o >= 92 || (o >= 88 && (p.age || 27) <= 31) || (o >= 86 && (p.age || 27) <= 26.9) || (o >= 80 && (p.age || 27) <= 24.5) || (p.dpk && p.dpk <= 5 && (p.exp || 0) <= 1 && o >= 72) || isIcon(t, p)) }
function gainOf(t, r, date) {
  const T = D.teams[t], w = nowOf(t), g = GW[T.stance] || GW.Hold, k = r.dNet / 2, mon = (r.taxB - r.taxA) + r.cash, sm1 = v => fu(v);
  // a team with a young or middle aged core doesn't go all in on a player 33 or older
  const oldIn = p => (p.age || 27) >= 32.5 && coreAge(t) < 28 ? .55 : 1, inV = r.s.inP.map(p => { const x = playParts(p, w), c = oldIn(p); return c === 1 ? x : { v: x.v * c, pay: x.pay, tot: x.v * c + x.pay } }), outV = r.s.outP.map(p => { const x = playParts(p, w); if (oOf(p) >= 88 && (p.age || 27) <= 24.5) { const m = Math.max(x.v, playParts(p, 0).v, playParts(p, 1).v); return { v: m, pay: x.pay, tot: m + x.pay } }
    // a team that wants to win now still knows what a rebuilder would pay for its young players, so it won't sell one for less
    if ((p.age || 27) <= 24.5) { const m = Math.max(x.v, .9 * playParts(p, 0).v); return { v: m, pay: x.pay, tot: m + x.pay } } return x }), S1 = a => a.reduce((x, y) => x + y, 0);
  const need = pickNeed(t), pm = mixW(w, TV.pick.c, 1, TV.pick.r) * (T.stance === 'Buy' && youngCore(t) ? .85 : 1), pin = r.s.pkIn.map(e => e.v * pm * (e.p && e.p.rd === 1 ? need : 1)), pout = r.s.pkOut.map(e => e.v * pm * (e.p && e.p.rd === 1 ? need : 1));
  const pile = inV.map(x => x.v).sort((a, b) => b - a), inP = S1(pile.map((x, i) => x * (TIERS[i] ?? .3))), pay = S1(inV.map(x => x.pay)) - S1(outV.map(x => x.pay));
  // room under the tax and apron lines: worth more to teams trying to win, since it decides what they can do next
  const room = [[D.tax, .08], [D.a1, .22], [D.a2, .4]].reduce((a, [l, c]) => a + (.5 + w) * (r.beforeA > l && r.afterA <= l ? c : r.beforeA <= l && r.afterA > l ? -c : 0), 0);
  // saving money moves role players. Teams don't sell their stars over a tax bill
  const topOut = Math.max(0, ...r.s.outP.map(oOf)), relief = Math.max(.15, Math.min(1, (82 - topOut) / 10)), cut = x => x > 0 ? x * relief : x;
  const now = w * (.1 * (T.d_title || 0) * 100 * k + .012 * (T.d_top6 || 0) * 100 * k);
  const parts = [['Players', inP - S1(outV.map(x => x.v)), ''], ['Helps them win now', Math.max(-1, Math.min(1, now)), `${r.dNet > 0 ? '+' : ''}${(+r.dNet).toFixed(1)} per 100`], ['Contracts (role players)', pay, sm(r.sur)], ['Draft picks', S1(pin) - S1(pout), f2(r.pkv)], ['Money (tax saved + cash)', cut(.5 * mon / FIRST_M), sm(mon)]];
  if (Math.abs(room) > .001) parts.push(['Room under the tax and aprons', cut(room), room > 0 ? 'gets under a line' : 'goes over a line']);
  if (r.cut && r.cut.length) parts.push(['Roster spots', -.06 * r.cut.length, `must waive ${r.cut.length}`]);
  { const outN = new Set(r.s.outP.map(p => p.name)), aft = rotMin([...(PL[t] || []).filter(p => !outN.has(p.name)), ...r.s.inP]); let c = 0; r.s.inP.forEach((p, i) => { const z = aft.find(x => x[0] === p); if (z && z[2] >= 14) c += Math.max(0, 1 - z[1] / z[2] - .15) * Math.max(0, inV[i].v) * (.25 + .35 * w) }); if (c > .02) parts.push(['No minutes at his spot', -Math.min(1.2, c), 'they already have players there']) }
  { const f = r.fitp = fitPush(t, r.s.inP, r.s.outP, w); if (Math.abs(f.v) >= .02) parts.push(['Skill fit', f.v, f.skill ? (f.v > 0 ? `they need ${f.skill}` : `they would lose ${f.skill}`) : f.v > 0 ? 'fits what they need' : 'does not bring what they need']) }
  if (r.opin) parts.push(['Their read on the players', r.opin, `${fu(r.opin)} of a 1st`]);
  { const mo = Math.max(0, ...r.s.outP.map(p => r.s.inP.some(q => oOf(q) >= oOf(p)) ? moveOn(p) : 0)); if (mo > .05) parts.push(['Ready to move on', .2 * mo, "he hasn't worked out here"]) }
  let tot = parts.reduce((a, x) => a + x[1], 0);
  // two rules Jacob approved 12/4 (not backtested), kept from the old values
  const big = a => a.length ? [...a].sort((x, y) => y.sal - x.sal)[0] : null, bi = big(r.s.inP), bo = big(r.s.outP); let clash = false;
  if (T.stance === 'Sell' && bi && bo && moveOn(bo) < .5 && (bi.age || 27) >= 30 && (bo.age || 27) <= 25.5 && r.pkv <= 0.1 && tot > -0.3) { parts.push(['Plan clash', -0.3 - tot, 'young for old']); tot = -0.3; clash = true }
  const prosVet = r.s.outP.some(p => p.dpk) && r.s.inP.some(p => (p.age || 27) >= 31) && !r.s.pkIn.some(e => e.p && e.p.rd === 1 && e.kind === 'pick');
  if (prosVet && tot > -0.6) { parts.push(['Prospect for a vet', -0.6 - tot, 'keeps its young pick']); tot = -0.6 }
  // cornerstones: a fair price isn't enough. They want more than he's worth, and one real centerpiece coming back
  const cp = window.TE && window.TE.corePlayers ? window.TE.corePlayers(t, r.s.outP) : r.s.outP.filter(p => franchise(t, p)); let cf = 0;
  r.s.outP.forEach((p, i) => { const fr = franchise(t, p), core = cp.includes(p); if (!fr && !core) return; const V = outV[i].v; cf += V * (fr ? (T.stance === 'Buy' ? .4 : .3) : .12) + (fr ? .15 : .05) + (isIcon(t, p) ? .7 + .5 * V : 0);
    if (fr && (p.age || 27) <= 21.5) { const bq = Math.max(0, ...r.s.inP.filter(q => (q.age || 27) <= 28).map(oOf)), f = Math.max(0, Math.min(1, (95 - bq) / 4)); cf += f * (.1 + .75 * V + Math.max(0, S1(inV.map(x => x.v)) - V) * .8) }   // nobody goes all in with a 19 to 21 year old they built around (Jacob 12/25: Boozer)
    // a star is never one of many: without a real centerpiece back they keep him (89+ since 2011: an 84 back and two 1sts, middle case)
    if (fr && T.stance !== 'Sell' && oOf(p) >= 88) { const gp = oOf(p) - Math.max(0, ...r.s.inP.map(oOf)); if (gp > 5) cf += Math.min(1, (gp - 5) / 6) * (.3 + .4 * V) }
    if (fr) { const back = Math.max(0, ...inV.map(x => x.v), S1(pin.filter((x, j) => r.s.pkIn[j].p && r.s.pkIn[j].p.rd === 1))); if (back < .4 * V) cf += .5 * (.4 * V - back) + .3 } });
  // things a team wants extra for, on top of a fair price. Only the biggest one counts
  { const o1 = Math.max(0, ...r.s.outP.map(oOf)), i1 = Math.max(0, ...r.s.inP.map(oOf)), asks = [], rk = (PL[t] || []).filter(p => !p.dead).sort((a, b) => oOf(b) - oOf(a)).map(p => p.name), top6 = rk.slice(0, 6), top8 = rk.slice(0, 8), f1 = S1(pin.filter((x, j) => r.s.pkIn[j].p && r.s.pkIn[j].p.rd === 1)), raw1 = r.s.pkIn.reduce((a, e) => a + (e.p && e.p.rd === 1 ? e.v : 0), 0);
    r.s.outP.forEach((p, i) => { const V = Math.max(0, outV[i].v), o = oOf(p);
      // a team that just traded for a good player keeps him for about two months unless the offer is huge (Jacob 12/31: AD, right after the Warriors got him)
      if (p.hold && p.hold > (date || D.asof) && o >= 76) asks.push([lerp(o, [76, 84], [.4, 1]) * (.8 + .9 * V) * lerp(i1 - o, [-5, -1, 2, 7], [1.6, 1.1, 1, .25]), 'Just traded for him', 'they got him in the last two months and want to keep him']);
      if (o > 82 && i1 < o - 3 && !(age0(p) >= 27 && (p.years || 1) >= 2 && p.sal > 1.55 * fairPay(o))) asks.push([.3 * V * Math.min(1, (o - 82) / 3), 'Giving up the best player', 'they want extra for a pile of smaller pieces']);
      // good teams that trade a top 6 player in season usually get a similar player right back (57%, 46 trades)
      if (T.stance === 'Buy' && o >= 78 && i1 < o - 3 && top6.includes(p.name)) asks.push([.25 + .3 * V, 'Needs him this season', 'a contender wants someone who can replace him']);
      // contenders don't sell the players they win with for picks: 0 of 33 did it in season since 2011 (contend.py). Fading players on bad deals are the exception (Odom, Granger)
      { const gp = o - i1, xc = p.sal / fairPay(o), fade = Math.max(age0(p) >= 27 && (p.years || 1) >= 2 ? Math.max(0, Math.min(1, (xc - 1.6) / .8)) : 0, age0(p) >= 31 && xc > 1.25 ? .5 : 0);
        if (T.stance === 'Buy' && o >= 77 && top8.includes(p.name) && gp > 1.5) asks.push([(1 - .65 * fade) * (lerp(gp, [1.5, 3, 6], [.3, .75, 1]) * (.45 + .8 * V) + lerp(gp, [2, 4], [0, .75]) * f1), 'Needs him this season', 'contenders do not sell a rotation player for picks']);
        // a good player on a tiny deal can't be replaced by a team over the tax (Jacob 12/26: Pritchard, Queta)
        if (T.stance === 'Buy' && r.beforeA > D.tax - 6 && o >= 79 && xc < .5 && i1 < o + 2) asks.push([.2 + .5 * V + (o >= i1 ? .1 : 0), 'Needs him this season', 'they could never replace him at that price']);
        // good starters in their prime cost 3 to 6 firsts lately (Bane, Bridges, Jackson), not one
        if (o >= 83 && age0(p) <= 28.5 && xc < 1.6 && gp > 3.5) asks.push([(o >= 85 && age0(p) <= 27 ? 1.7 : 1) * (.5 + .6 * V) * lerp(gp, [3.5, 7], [0, 1]) * lerp(raw1, o >= 85 && age0(p) <= 27 ? [1.5, 3.5] : [1.1, 2], [1, .1]), 'Wants a real piece back', 'a good starter in his prime takes several 1sts or a real player']);
        if (o >= 84 && gp > 8 && T.stance !== 'Sell') asks.push([(1 - .7 * fade) * (.2 + .35 * V) * lerp(gp, [8, 14], [0, 1]), 'Wants a real piece back', 'nobody close to him is coming back']) }
      // a good player 25 or under is worth more to his team than one or two picks: a player close to him, or a real haul of 1sts (Jacob 12/26: Clingan for Capela, Smart and picks)
      if (o >= 82 && age0(p) <= 25.5 && !p.talk) { const bk = Math.max(0, ...r.s.inP.map(q => oOf(q) - Math.max(0, age0(q) - 28) * .8)), gp = o - bk; if (gp > 2) asks.push([(.9 + 1.1 * V) * lerp(gp, [2, 5], [0, 1]) * lerp(raw1, [1.5, 5], [1, .1]), 'Keeps its young players', 'it takes a player close to him, or a real haul of 1sts']) }
      // lottery picks in their first or second year cost the most, even from a rebuilding team; a third year player some (Jacob 12/26: Acuff and Ace Bailey need more than two 1sts, Keyonte George doesn't)
      if (o >= 75 && age0(p) <= 24.5 && p.dpk && p.dpk <= 14 && p.exp != null && p.exp <= 2 && !p.talk) { const gp = o - Math.max(0, ...r.s.inP.map(q => oOf(q) - Math.max(0, age0(q) - 23) * .8)); if (gp > 0) asks.push([[1, 1, .4][p.exp] * lerp(o, [75, 78], [.8, 2.4]) * lerp(gp, [0, 3], [0, 1]) * lerp(raw1, [2, 4], [1, .1]), 'Keeps its young players', 'he was a lottery pick a year or two ago, and they are building around him']) }
      // a young star for a slightly worse, older one: close, but it takes two 1sts on top, not one (Jacob 12/26: Mobley for Morant)
      if (T.stance !== 'Sell' && o >= 86 && age0(p) <= 27 && !p.talk && r.s.inP.length) { const b2 = [...r.s.inP].sort((x, y) => oOf(y) - oOf(x))[0], gp = o - oOf(b2) + Math.max(0, age0(b2) - age0(p)) * .25; if (gp > 1) asks.push([1.4 * lerp(gp, [1, 2.2], [0, 1]), 'Keeps its young players', 'he is better and younger, so one 1st on top is not enough']) }
      // a team built on young players doesn't give a good one 27 or under for someone 33 or older, unless he's a star (Jacob 12/26: Vassell for Harden)
      if (T.stance !== 'Sell' && age0(p) <= 27.5 && o >= 76 && coreAge(t) < 27.5 && r.s.inP.length && !p.talk && !r.s.inP.some(q => (age0(q) < 32.5 && oOf(q) >= o - 1) || (oOf(q) >= 90 && oOf(q) >= o + 6))) { const b1 = [...r.s.inP].sort((a, b) => oOf(b) - oOf(a))[0]; if (age0(b1) >= 32) asks.push([Math.min(1, age0(b1) - 32) * (.8 + .6 * V), 'Keeps its young players', 'too young a team to trade him for a player that old']) }
      // young teams that win now keep their young players unless it's a big upgrade. They'd rather send picks
      if (T.stance !== 'Sell' && youngCore(t) && (p.age || 27) <= 23.5 && o >= 68 && !r.s.inP.some(q => oOf(q) >= Math.max(82, o + 10) && (oOf(q) >= 88 || (q.age || 27) <= 33))) asks.push([.35 + .5 * V, 'Keeps its young players', 'only moves them for a big upgrade']);
      // nobody sells a good young player for an older one who is only a little better
      if (yAge(p) < 26 && (p.age || 27) < 26 && o >= 76 && !r.s.inP.some(q => oOf(q) >= o + 6 || (oOf(q) >= o - 1 && (q.age || 27) <= Math.max(24.5, (p.age || 27) + 1.5)))) asks.push([(.3 + .4 * V) * Math.min(1, (26 - yAge(p)) / 1.5), 'Keeps its young players', 'he is good already and still improving']);
      // a good player doesn't leave for a much worse one plus cap relief or a pile of 2nds. It takes a 1st or a real prospect (Jacob 12/25)
      const age = p.age || 27, bestIn = r.s.inP.filter(q => oOf(q) >= i1 - 1).sort((a, b) => age0(a) - age0(b))[0], older = bestIn && age0(bestIn) >= 30 ? Math.max(0, Math.min(6, age0(bestIn) - age - 2)) * .5 : 0, gap = o - i1 + (o >= i1 ? older : 0), xp = p.sal / fairPay(o), badF = age >= 27 && (p.years || 1) >= 2 ? Math.max(0, Math.min(1, (xp - 1.8) / 1)) : 0;   // 0 = fair enough, 1 = nobody wants the deal (Jacob 12/26: Brooks for Mann, Ingram for Poole)
      const real = S1(pin.filter((x, j) => r.s.pkIn[j].p && r.s.pkIn[j].p.rd === 1)) + S1(inV.map((x, j) => (r.s.inP[j].age || 27) <= 23.5 && oOf(r.s.inP[j]) >= 72 ? Math.max(0, x.v) : 0));
      if (o >= 76 && badF < 1 && gap >= (age <= 30 ? 3 : age < 32 && bestIn && age0(bestIn) >= age ? 4 : 5) && age <= 33 && real < V + .1) asks.push([(1 - badF) * (.35 + .5 * V + .03 * Math.max(0, gap - 5)) * Math.max(.3, 1 - real / Math.max(.1, V + .1)), 'Wants a real piece back', 'a 1st or a good prospect, not salary relief and 2nds']);
      // lottery rookies almost never move during the season (3 since 2011): it takes a real step up (Jacob 12/26)
      if (p.dpk && p.dpk <= 14 && !(p.exp || 0) && o >= 68 && !r.s.inP.some(q => oOf(q) >= Math.max(84, o + 10) && age0(q) <= 29)) asks.push([.25 + .4 * V, 'Keeps its young players', 'a lottery pick in his first season']);
      // a first round pick in his first three seasons: of 75 traded in season since 2011, only 11 brought back just a bench vet and 2 of those were in their first two years (recent_firsts.py; Jacob 12/26: Topić for Potter or Bamba)
      if (p.dpk && p.dpk <= 30 && (p.exp || 0) <= 2 && (p.age || 27) <= 24.5 && !p.talk && real < .3 && !r.s.inP.some(q => oOf(q) >= Math.max(77, o + 5) || (oOf(q) >= Math.max(75, o) && (q.age || 27) <= 26.5) || ((q.age || 27) <= 24.5 && (oOf(q) >= o + 3 || (oOf(q) >= o - 1 && q.dpk && q.dpk <= p.dpk + 8 && (q.exp || 0) <= (p.exp || 0) + 1))))) asks.push([((p.exp || 0) <= 1 ? (p.dpk <= 14 ? .45 : .35) : p.dpk <= 14 ? .25 : .15) * (1 - real / .3) + .3 * V, 'Keeps its young players', 'a recent first round pick for just a bench player']);
      // a young player for just an older one: 22 of 106 real in season trades of a young rotation player since 2011, mostly former picks who hadn't worked out (Jacob 12/26: Scoot for Strus)
      if (yAge(p) <= 26 && o >= 67 && !p.talk && bestIn && i1 < o + 9 && !r.s.inP.some(q => (q.age || 27) <= 24.5 && oOf(q) >= o - 4)) { const c01 = x => Math.max(0, Math.min(1, x)), ba = age0(bestIn), ya = yAge(p), old = c01((ba - ya - 3) / 2) * c01((ba - 26) / 2.5) * c01((26 - ya) / 1.2) * c01((o + 9 - i1) / 4) * c01(1 - real / .4) * (1 - moveOn(p)); if (old > .05) asks.push([old * (.2 + .6 * V), 'Keeps its young players', 'only an older player coming back']) }
      // contenders don't give up a player 27 or under for an older one who isn't better
      if (T.stance === 'Buy' && o >= 78 && age <= 27.5 && !r.s.inP.some(q => oOf(q) >= o + 3 || (oOf(q) >= o - 2 && (q.age || 27) <= age + 2))) asks.push([.25 + .4 * V, 'Needs him this season', 'he is the best player in the deal and still young']);
      // and not for two lesser ones either (Jacob 12/26: McDaniels for Hield and Tre Jones, Suggs for Patrick Williams and Tre Jones)
      if (T.stance === 'Buy' && o >= 80 && age <= 29 && i1 < o && r.s.inP.length > r.s.outP.length && real < .5) asks.push([Math.min(1, .5 + .5 * (o - i1 - 1)) * Math.min(1, (30 - age) / 2) * (.25 + .4 * V) * (1 - real / .5), 'Needs him this season', 'two lesser players do not replace him']);
      // small savings don't sell a clearly better player who isn't older (Jacob 12/26: Gui Santos for Plowden, Jović for A.J. Green)
      if (o >= 71 && o < 76 && bestIn && i1 <= o - 4 && age <= 30 && age <= Math.max(25.5, age0(bestIn) + 2) && real < .3) asks.push([(.25 + .04 * Math.min(5, o - i1 - 4) + .5 * V) * (1 - badF) * (1 - real / .3), 'Wants a real piece back', 'he is clearly the better player']);
      // a useful vet still costs something (McConnell for Batum)
      if (o >= 75 && (age > 33 || (o < 76 && age > 30)) && bestIn && i1 <= o - 5 && !r.s.pkIn.length) asks.push([.15 + .03 * Math.min(5, o - i1 - 5), 'Wants a real piece back', 'he still helps, so it takes a pick or a better player']) });
    // nobody gives a useful player on a fair deal away for nothing, or for a much worse player on the same bad kind of deal
    if (!r.s.pkIn.length) r.s.outP.forEach((p, i) => { const o = oOf(p), xp = p.sal / fairPay(o); if (o >= 74 && !r.s.inP.length && xp < 1.6) asks.push([.2 + .04 * Math.min(6, o - 74) + .3 * Math.max(0, outV[i].v), 'Wants a real piece back', 'he can still play, so it takes at least a 2nd']); if (o >= 74 && o < 78 && age0(p) <= 24.5 && r.s.inP.length && i1 <= o - 3) asks.push([.45 + .5 * Math.max(0, outV[i].v), 'Keeps its young players', 'he is better and younger than what comes back']) });
    const q = asks.sort((a, b) => b[0] - a[0])[0]; if (q && cf < q[0]) { parts.push([q[1], cf - q[0], q[2]]); tot -= q[0] - cf } }
  // one player for one player: teams mostly stay put unless there's a clear reason (Jacob 12/26). Only 6 of 785 real two team trades sent a good player 23 or under each way
  let stay = 0;
  { const mainO = r.s.outP.filter(p => oOf(p) >= 72), mainI = r.s.inP.filter(p => oOf(p) >= 72);
    if (mainO.length === 1 && mainI.length === 1 && oOf(mainO[0]) >= 74 && !mainO[0].talk) { const p = mainO[0], q = mainI[0], V = Math.max(0, outV[r.s.outP.indexOf(p)].v), yng = age0(p) <= 24.5 && age0(q) <= 24.5;
      const alike = Math.max(0, 1 - Math.abs(age0(p) - age0(q)) / 8) * Math.max(0, 1 - Math.max(0, oOf(q) - oOf(p)) / 6), f1 = S1(pin.filter((x, j) => r.s.pkIn[j].p && r.s.pkIn[j].p.rd === 1));
      stay = Math.max(0, alike * (yng ? .15 + .3 * V : .06 + .12 * V) - .5 * f1);
      if (stay > .02) { parts.push(['Would rather stay put', -stay, 'too close to who they already have']); tot -= stay } else stay = 0 } }
  if (cf > 0) { parts.push(['Core player', -cf, 'they want a clear overpay']); tot -= cf }
  let lift = 0;
  // two players this close: front offices disagree, so a deal already within half a first of even is never a flat no
  if (bi && bo && !cf && !prosVet && !(stay && age0(bi) <= 24.5 && age0(bo) <= 24.5) && bi.sal / Math.max(bo.sal, .5) >= .7 && bi.sal / Math.max(bo.sal, .5) <= 1.43 && oOf(bo) < 88 && Math.abs(oOf(bi) - oOf(bo)) <= 3 && Math.abs((bi.age || 27) - (bo.age || 27)) <= 4) { const pkO = Math.min(0, S1(pin) - S1(pout)), floor = -.3 + pkO; if (tot < floor && tot >= -SIM_MAX + pkO) { parts.push(['Similar players', floor - tot, `close call · ${sm1(tot)} without this`]); lift = floor - tot; tot = floor } }
  const od = (d, l) => `${d * k * 100 >= 0 ? '+' : '−'}${Math.abs(d * k * 100).toFixed(1)} points`;
  return { odds: [od(T.d_title || 0), od(T.d_top6 || 0)], total: tot, raw: tot - lift, parts, g, stance: T.stance || 'Hold', now: w, clash, similar: lift > 0, core: cf, corePrem: cf, coreP: cp, get: S1(inV.map(x => Math.max(0, x.v))) + S1(pin), give: S1(outV.map(x => Math.max(0, x.v))) + S1(pout) };
}
function dealCheck(res) {
  const ts = Object.keys(res), G = ts.map(t => [t, res[t].gain.total]).sort((a, b) => a[1] - b[1]);
  const lo = G[0], hi = G[G.length - 1], sum = G.reduce((a, x) => a + x[1], 0);
  const kind = lo[1] >= 0 ? 'yes' : lo[1] >= -CLOSE ? 'close' : 'no';
  return { kind, lo, hi, sum, G, room: sum > 0 };
}
const fu = v => Math.abs(v) < .005 ? '0.00' : `${v > 0 ? '+' : '−'}${Math.abs(v).toFixed(2)}`;
const okFor = (res, t) => res[t].gain.total >= 0;

// trade kickers (12/4, Jacob: "the whole point is to teach CBA"): a bonus of kick% of what's left on his deal (option years left out),
// paid by the team that trades him. It raises his salary for the team that gets him, this season and later, and that bigger number is
// what the receiving team must match. The sending team matches his salary before the bonus.
function kickOf(p) {
  if (!p || !p.kick || p.dead) return null;
  const left = D.left_frac ?? .5, yrs = Math.max(0, (p.years || 1) - 1 - (p.opt ? 1 : 0)), nx = p.next > 0 ? p.next : p.sal;
  const now = p.kick / 100 * p.sal * left, later = p.kick / 100 * nx;
  return { pct: p.kick, now, later, yrs, bonus: now + later * yrs };
}
function evaluate(st) {
  st = st || S;
  const side = {}; st.teams.forEach(t => side[t] = { outP: [], inP: [], pkOut: [], pkIn: [], out: 0, inc: 0, cashOut: st.cash[t] || 0, cashIn: 0, kickPaid: 0, kicks: [], kicksOut: [] });
  Object.keys(st.sel).forEach(k => {
    const o = ownerOf(k), d = destOf(k, st); if (!side[o] || !side[d]) return;
    if (k[0] === 'p') { const p = player(k); if (!p) return; const kk = kickOf(p); side[o].outP.push(p); side[o].out += p.sal; side[d].inP.push(p); side[d].inc += p.sal + (kk ? kk.now : 0);
      if (kk) { side[o].kickPaid += kk.bonus; side[o].kicksOut.push([p, kk, d]); side[d].kicks.push([p, kk, o]) } }
    else { const e = pickEntry(k, st); e.k = k; side[o].pkOut.push(e); side[d].pkIn.push(e) }
  });
  if (st.teams.length === 2) { const [a, b] = st.teams; side[a].cashIn = side[b].cashOut; side[b].cashIn = side[a].cashOut }
  else if (st.cashTo) Object.entries(st.cashTo).forEach(([t, to]) => { if (side[t] && side[to]) side[to].cashIn += side[t].cashOut });   // 3 team trades: who gets each team's cash (GM mode sets this)
  const res = {};
  st.teams.forEach(t => {
    const T = D.teams[t], s = side[t], before = T.pay, after = before - s.out + s.inc, xa = xaOf(T), afterA = after + xa, R = [];
    const add = (kind, txt, tag) => R.push({ kind, txt, tag: tag || '' });
    let hard = T.hard_cap ? (T.hard_which === 'second' ? D.a2 : D.a1) : null;   // 12/3 fix: 4 teams are hard capped at the 2nd apron, not the 1st
    const tpeI = st.tpe[t] ?? -1, tpe = tpeI >= 0 ? T.tpe[tpeI] : null; let absorbed = 0, absorbedP = null;
    if (tpe && s.inP.length) { absorbedP = [...s.inP].sort((a, b) => b.sal - a.sal).find(p => p.sal <= tpe.amount + D.buffer); if (absorbedP) absorbed = absorbedP.sal }
    if (tpe && s.inP.length && !absorbedP) add('bad', `No incoming player fits in the ${m1(tpe.amount)} exception.`, 'match');
    const incM = Math.max(0, s.inc - absorbed), outM = s.out;
    if (absorbedP) {
      if (afterA >= D.a1) add('bad', `Can't absorb ${esc(absorbedP.name)} with the exception: payroll after (${m1(afterA)}) would be over the 1st apron, and teams over it can't take on more salary than they send.`, 'match');
      else add('info', `${esc(absorbedP.name)} (${m1(absorbed)}) goes into the ${m1(tpe.amount)} exception from the ${esc(tpe.from)}, leaving ${m1(Math.max(0, tpe.amount - absorbed))} of it. No salary has to match for him.`);
    }
    s.kicks.forEach(([p, kk, from]) => add('info', `Trade kicker: ${esc(p.name)} gets a ${kk.pct}% bonus (${m1(kk.bonus)}), paid by ${from}. His salary for ${t} goes up ${m1(kk.now)} this season${kk.yrs ? ` and ${m1(kk.later)} a year after` : ''}, and ${t} must match the bigger number.`, 'kick'));
    if (incM <= 1e-9) { if (!absorbedP && s.inc === 0) add('info', 'Takes back no salary.') }
    else if (after <= D.cap + 1e-9) add('info', `Under the cap after the trade (${m1(after)} vs ${m1(D.cap)}): cap room absorbs it.`);
    else if (afterA > D.a2) { if (incM > outM + 1e-9) add('bad', `Over the 2nd apron after: can only take back what it sends. Takes ${m1(incM)} for ${m1(outM)}.`, 'match') }
    else if (afterA > D.a1) { if (incM > outM + 1e-9) add('bad', `Over the 1st apron after: can take back at most 100% of what it sends (CBA Art. VII Sec. 6(j)). Takes ${m1(incM)} for ${m1(outM)}.`, 'match') }
    else {
      const lim = Math.max(Math.min(2 * outM + D.buffer, outM + D.tpe_scale), 1.25 * outM + D.buffer);
      if (incM > lim + 1e-9) add('bad', `Takes back too much salary: ${m1(incM)} for ${m1(outM)} sent (limit ${m1(lim)} under the 1st apron).`, 'match');
      else if (incM > outM + 1e-9) { add('warn', `Takes back ${incM - outM < .1 ? '$' + ((incM - outM) * 1000).toFixed(0) + 'K' : m1(incM - outM)} more than it sends: that hard caps them at the 1st apron (${m1(D.a1)}) for the rest of the season.`, 'hard1'); hard = Math.min(hard || 1e9, D.a1) }
    }
    const usedOut = s.outP.filter(p => p.sal > 0);
    if (incM > 1e-9 && after > D.cap && usedOut.length >= 2 && incM > Math.max(...usedOut.map(p => p.sal)) + D.buffer) {
      if (afterA > D.a2) add('bad', 'Over the 2nd apron after: can\'t combine two or more salaries to take back a bigger one.', 'agg');
      else { add('warn', 'Combines two or more salaries to match: that hard caps them at the 2nd apron for the rest of the season.', 'hard2'); hard = Math.min(hard || 1e9, D.a2) }
      usedOut.filter(p => p.agg && p.agg > st.date).forEach(p => add('bad', `${esc(p.name)} was acquired by trade in the last two months: he can be traded alone but not combined with other salary until ${p.agg}.`, 'agg60'));
    }
    if (hard && afterA >= hard - 1e-9) add('bad', `Hard capped at ${m1(hard)}${T.hard_cap ? ' (Spotrac: already hard capped this season, from signings or earlier trades)' : ''} and ${xa > .05 ? 'apron ' : ''}payroll after would be ${m1(afterA)}.`, 'hard');
    if (absorbedP && outM > 0 && incM <= 1e-9) add('info', `Sending ${m1(outM)} out without taking salary back for it creates a new ${m1(outM)} trade exception for a year (not tracked here).`);
    s.outP.filter(p => p.ntc).forEach(p => add('warn', `${esc(p.name)} can veto this trade (${NTC_WHY[p.ntc] || 'no-trade rights'}). It only goes through if he agrees.`, 'ntc'));   /* 12/8 Jacob: no-trade clauses */
    s.outP.filter(p => p.elig && p.elig > st.date).forEach(p => add('bad', `${esc(p.name)} signed this offseason: not tradeable until ${p.elig}.`, 'elig:' + p.elig));
    if (s.cashOut > 0) { if (s.cashOut > D.cash_limit + 1e-9) add('bad', `Cash over the season limit (${m1(D.cash_limit)}).`, 'cash'); if (afterA > D.a2) add('bad', 'Over the 2nd apron after: can\'t send cash.', 'cash') }
    s.pkOut.filter(e => e.p.frozen).forEach(e => add('bad', `${esc(e.p.label)} is frozen (2nd apron penalty) and can't be traded.`, 'frozen'));
    if (afterA > D.a2) s.pkOut.filter(e => e.p.rd === 1 && e.p.year === 2033).forEach(e => add('bad', `Over the 2nd apron after: its 1st round pick 7 years out (${e.p.year}) can't be traded.`, 'pick7'));
    s.pkOut.filter(e => st.swap[e.k] && !e.mate).forEach(e => add('bad', `A swap needs ${destOf(e.k, st)} to own its own ${e.p.year} ${e.p.rd === 1 ? '1st' : '2nd'} outright.`, 'swap'));
    const fr = Object.assign({}, T.firsts); s.pkOut.filter(e => e.kind === 'pick' && e.p.rd === 1).forEach(e => fr[e.p.year] = (fr[e.p.year] || 0) - 1); s.pkIn.filter(e => e.kind === 'pick' && e.p.rd === 1).forEach(e => fr[e.p.year] = (fr[e.p.year] || 0) + 1);
    for (let y = 2027; y < 2033; y++) { if ((T.firsts[y] || 0) + (T.firsts[y + 1] || 0) > 0 && (fr[y] || 0) + (fr[y + 1] || 0) <= 0) add('bad', `Stepien rule: would have no 1st round pick in both ${y} and ${y + 1}.`, 'stepien') }
    s.pkOut.filter(e => e.kind === 'pick' && st.prot[e.k] > 0).forEach(e => add('info', `${esc(e.label)}: conveys ${pc(e.conv)} of the time. If it lands in the top ${st.prot[e.k]}, ${t} keeps it (real deals usually roll the protection to the next year; not modeled).`));
    s.pkOut.filter(e => e.kind === 'swap').forEach(e => add('info', `Swap: ${t} keeps a ${e.p.year} ${e.p.rd === 1 ? '1st' : '2nd'} either way; it just might end up with the worse of the two. Swaps don't count against the Stepien rule.`));
    const ros = T.roster - s.outP.length + s.inP.length;
    const MX = Math.max(15, T.ros_max || 15); if (ros > MX) add('warn', `Roster goes to ${ros} standard contracts: must waive ${ros - MX} first.`, 'ros+');   // 12/4: a team that started over 15 (hardship spots) keeps that count as its limit
    if (ros < 14) add('warn', `Roster drops to ${ros}: must sign back to 14 within two weeks (a minimum deal works).`, 'ros-');
    if (after < D.min_team) add('info', `Below the salary floor (${m1(D.min_team)}): teams are checked on opening day, and any gap then goes to the NBA and is split among all 30 teams.`);
    if (!T.verified) add('info', 'Exceptions and hard cap not verified for this team.');
    const firstsOut = s.pkOut.filter(e => e.p.rd === 1 && e.kind === 'pick');
    if (firstsOut.length && T.stance === 'Buy' && T.buy_level !== 'firsts') add('warn', `Plan says buy cheap: one good player adds only ${(T.d_title * 100).toFixed(1)} points of title odds here (firsts OK at ${Math.round(D.cuts.title_first * 100)}+).`, 'plan');
    if (firstsOut.length && T.stance === 'Hold') add('warn', 'Plan says hold: keep the firsts until the tripwires pick a direction.', 'plan');
    const dNet = rotDelta(t, s.inP, s.outP);
    // depth: only a team's top 10 by value play real minutes. A bargain outside that rotation counts 40% (he can be re-traded,
    // but he isn't helping). Stops five cheap bench guys from outvaluing a starter plus firsts. Backtest 12/4 (depth_test.py): neutral on real trades
    const rotOf = pool => new Set(pool.filter(p => !p.dead).sort((a, b) => (b.value ?? 0) - (a.value ?? 0)).slice(0, DEPTH_K).map(p => p.name));
    const mine = PL[t] || [], outN = new Set(s.outP.map(p => p.name)), rB = rotOf(mine), rA = rotOf([...mine.filter(p => !outN.has(p.name)), ...s.inP]);
    const eff = (p, rot) => p.surplus < 0 || rot.has(p.name) ? p.surplus : DEPTH_LAM * p.surplus;
    const sur = s.inP.reduce((a, p) => a + eff(p, rA), 0) - s.outP.reduce((a, p) => a + eff(p, rB), 0);
    const bench = s.inP.filter(p => p.surplus > 0 && !rA.has(p.name)).map(p => p.name);
    // over 15 after the trade: the lowest value players must be waived. A waived player still gets paid but gives you nothing,
    // so the team loses his production value (surplus + the pay it still owes). Real CBA roster limit, not a guess
    const cut = [];
    if (T.roster - s.outP.length + s.inP.length > Math.max(15, T.ros_max || 15)) { const n = T.roster - s.outP.length + s.inP.length - Math.max(15, T.ros_max || 15);
      [...mine.filter(p => !outN.has(p.name)), ...s.inP].sort((a, b) => (a.value ?? 0) - (b.value ?? 0)).slice(0, n).forEach(p => { const pay = p.sal * ((D.left_frac ?? .5) + Math.max(0, (p.years || 1) - 1)); cut.push({ name: p.name, cost: Math.max(0, eff(p, rA) + pay) }) }) }
    const sur2 = sur - cut.reduce((a, c) => a + c.cost, 0);
    const opF = window.TE && window.TE.opinion, opin = opF ? Math.max(-.35, Math.min(.35, s.inP.reduce((a, p) => a + opF(t, p, st), 0) - s.outP.reduce((a, p) => { const o = opF(t, p, st); return a + (o < 0 && (p.ovr || 66) >= 78 ? .5 * o : o) }, 0))) : 0;
    const pkv = s.pkIn.reduce((a, e) => a + e.v, 0) - s.pkOut.reduce((a, e) => a + e.v, 0);
    const nxt = s.inP.reduce((a, p) => a + p.next, 0) - s.outP.reduce((a, p) => a + p.next, 0);
    const w = [3, 2, 1], nd = T.needs; const fit = s.inP.map(p => { let a = 0, b = 0; nd.forEach((n, i) => { if (p.skills[n.need] != null) { a += w[i] * p.skills[n.need]; b += w[i] } }); return b ? a / b : null });
    res[t] = { s, before, after, xa, beforeA: before + xa, afterA, R, legal: !R.some(r => r.kind === 'bad'), taxB: tax(before - D.tax, repOf(t, st)), taxA: tax(after - D.tax, repOf(t, st)), dNet, sur: sur2, opin, pkv, nxt, fit, cut, yes: yesParts(t, s), cash: s.cashIn - s.cashOut - s.kickPaid, ros, bench };
    res[t].gain = gainOf(t, res[t], st.date);
  });
  return res;
}

// ---------- suggestions: small changes that make the deal work, each one checked ----------
const NTC_WHY = { clause: 'a no-trade clause in his contract', resign: 'he re-signed for one year with his own team, which gives him a veto for the season', offersheet: 'his team matched his offer sheet, which gives him a veto for a year' };
function eligible(p, st) { return !(p.elig && p.elig > st.date) }
function suggestions(res) {
  const out = [], seen = new Set(), legalAll = r => Object.values(r).every(x => x.legal);
  const push = (txt, apply) => { if (!seen.has(txt) && out.length < 6) { seen.add(txt); out.push({ txt, apply }) } };
  S.teams.forEach(t => {
    const r = res[t];
    if (r.R.some(x => x.tag === 'match' || x.tag === 'hard')) {
      const cand = (PL[t] || []).filter(p => !S.sel[key('p', t + '~' + p.name)] && eligible(p, S)).sort((a, b) => a.sal - b.sal);
      for (const p of cand) { const st = clone(S); st.sel[key('p', t + '~' + p.name)] = 1; if (legalAll(evaluate(st))) { push(`Add ${p.name} (${m1(p.sal)}) to what ${t} sends: makes the salaries work.`, st); break } }
      const inK = Object.keys(S.sel).filter(k => k[0] === 'p' && destOf(k) === t).sort((a, b) => player(a).sal - player(b).sal);
      for (const k of inK) { const st = clone(S); delete st.sel[k]; if (Object.keys(st.sel).length && legalAll(evaluate(st))) { push(`Take ${player(k).name} out of the deal: the rest is legal.`, st); break } }
      if ((D.teams[t].tpe || []).length && (S.tpe[t] ?? -1) < 0) { const st = clone(S); st.tpe[t] = 0; if (legalAll(evaluate(st))) push(`Use ${t}'s ${m1(D.teams[t].tpe[0].amount)} trade exception for the incoming player.`, st) }
    }
    r.R.filter(x => x.tag.startsWith('elig:')).forEach(x => { const d = x.tag.slice(5); const st = clone(S); st.date = d; push(`Set the trade date to ${d}, when he becomes tradeable.`, st) });
    if (!okFor(res, t)) {
      const opts = [];
      S.teams.filter(u => u !== t).forEach(u => (D.picks[u] || []).forEach(p => { const k = key('k', p.id); if (!S.sel[k] && !p.frozen && !p.stub) opts.push({ u, p, k }) }));
      opts.sort((a, b) => a.p.value - b.p.value);
      let found = false;
      for (const o of opts) { const st = clone(S); st.sel[o.k] = 1; if (S.teams.length > 2) st.dest[o.k] = t; const r2 = evaluate(st); if (okFor(r2, t) && okFor(r2, o.u) && r2[o.u].legal && r2[t].legal) { push(`Add ${o.u}'s ${o.p.label}: ${t} goes ${fu(r.gain.total)} → ${fu(r2[t].gain.total)} and ${o.u} still comes out ahead (${fu(r2[o.u].gain.total)}). Both say yes.`, st); found = true; break } }
      if (!found) for (const o of opts) { const st = clone(S); st.sel[o.k] = 1; if (S.teams.length > 2) st.dest[o.k] = t; const r2 = evaluate(st); if (okFor(r2, t) && r2[o.u].legal && r2[t].legal) { push(`Add ${o.u}'s ${o.p.label}: gets ${t} to yes (${fu(r.gain.total)} → ${fu(r2[t].gain.total)}), but then ${o.u} drops to ${fu(r2[o.u].gain.total)}.`, st); break } }
    }
    if (r.R.some(x => x.tag === 'plan')) {
      const f = r.s.pkOut.find(e => e.p.rd === 1 && e.kind === 'pick'); const partner = destOf(f.k);
      const secs = (D.picks[t] || []).filter(p => p.rd === 2 && !p.frozen && !p.stub && !S.sel[key('k', p.id)]).sort((a, b) => b.value - a.value).slice(0, 2);
      if (secs.length) { const st = clone(S); delete st.sel[f.k]; secs.forEach(p => { st.sel[key('k', p.id)] = 1 }); const r2 = evaluate(st); push(`Offer ${secs.map(p => p.label.split(' ·')[0] + ' 2nd').join(' + ')} instead of the first: ${partner} goes ${fu(res[partner].gain.total)} → ${fu(r2[partner].gain.total)}${okFor(r2, partner) ? ', still a yes for them' : ', not enough for them'}.`, st) }
      if (f && f.p.clean && !S.prot[f.k]) { const st = clone(S); st.prot[f.k] = 10; const r2 = evaluate(st); push(`Or protect the first (top 10): ${partner} goes ${fu(res[partner].gain.total)} → ${fu(r2[partner].gain.total)}${okFor(r2, partner) ? ', still a yes for them' : ', not enough for them'}.`, st) }
    }
    if (r.R.some(x => x.tag === 'stepien')) push(`Stepien rule: send a first from a different year, or take a first back in one of those two years.`, null);
    if (r.R.some(x => x.tag === 'ros+')) { const cheap = (PL[t] || []).filter(p => !r.s.outP.includes(p)).sort((a, b) => a.sal - b.sal || a.imp - b.imp).slice(0, 2).map(p => p.name); push(`${t} needs to waive ${r.ros - 15} first: cheapest options ${cheap.join(', ')}.`, null) }
  });
  const sp = Object.keys(S.sel).filter(k => k[0] === 'k' && !S.swap[k]).map(k => PK[k.slice(2)]);
  sp.forEach(a => sp.forEach(b => { if (a.id < b.id && a.year === b.year && a.rd === b.rd && a.owner !== b.owner && a.clean && b.clean) push(`${a.owner} and ${b.owner} are both sending a ${a.year} ${a.rd === 1 ? '1st' : '2nd'}. Trading two own picks for each other is close to nothing; a swap (one team gets the better of the two) is the usual way to do it. Tick one and choose "Make it a swap".`, null) }));
  return out;
}

// ---------- simulation: whole league, rest of season and playoffs, same random numbers with and without the trade ----------
function rngf(seed) { return function () { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296 } }
function simulate(delta, n) {
  const r = rngf(2026), nz = () => { let u = 0, v = 0; while (u === 0) u = r(); v = r(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v) };
  const conf = { East: [], West: [] }; TEAMS.forEach(t => conf[D.teams[t].conf].push(t));
  const out = {}; TEAMS.forEach(t => out[t] = { w0: [], w1: [], s0: [0, 0], s1: [0, 0], better: 0, c0: 0, c1: 0 });
  const W0 = {}, W1 = {}, R0 = {}, R1 = {}, H = 0.06; let rb = r;
  const gp = (a, b, R, h) => Math.min(.98, Math.max(.02, .5 + D.wpp * (R[a] - R[b]) + h));
  const game = (a, b, R) => rb() < gp(a, b, R, H) ? a : b;
  const series = (a, b, R) => { let w = 0;[1, 1, 0, 0, 1, 0, 1].forEach(h => { if (rb() < gp(a, b, R, h ? H : -H)) w++ }); return w >= 4 ? a : b };
  const ser = (a, b, W, R) => W[a] >= W[b] ? series(a, b, R) : series(b, a, R);
  function bracket(W, R) {
    const ch = ['East', 'West'].map(c => { const o = [...conf[c]].sort((a, b) => W[b] - W[a]); const s7 = game(o[6], o[7], R), l78 = s7 === o[6] ? o[7] : o[6], s8 = game(l78, game(o[8], o[9], R), R);
      const sd = [o[0], o[1], o[2], o[3], o[4], o[5], s7, s8]; const r1 = [series(sd[0], sd[7], R), series(sd[3], sd[4], R), series(sd[1], sd[6], R), series(sd[2], sd[5], R)];
      return ser(ser(r1[0], r1[1], W, R), ser(r1[2], r1[3], W, R), W, R) });
    return ser(ch[0], ch[1], W, R);
  }
  for (let i = 0; i < n; i++) {
    TEAMS.forEach(t => {
      const b = D.teams[t].base, d = delta[t] || [0, 0], z1 = nz(), z2 = nz(), z3 = nz();
      const r0 = b.fwd + b.sd * z1, r1 = r0 + d[0] + d[1] * z3;
      const g = (rest) => { const wp = Math.min(.98, Math.max(.02, .5 + D.wpp * rest)), m = b.left * wp, sd = Math.sqrt(b.left * wp * (1 - wp)); return b.w0 + Math.max(0, Math.min(b.left, Math.round(m + sd * z2))) };
      const tb = r() * .5; W0[t] = g(r0) + tb; W1[t] = g(r1) + tb; R0[t] = r0; R1[t] = r1; out[t].w0.push(Math.floor(W0[t])); out[t].w1.push(Math.floor(W1[t])); if (W1[t] > W0[t]) out[t].better++;
    });
    ['East', 'West'].forEach(c => { [[W0, 's0'], [W1, 's1']].forEach(([W, k]) => { const o = [...conf[c]].sort((a, b) => W[b] - W[a]); o.forEach((t, j) => { if (j < 6) out[t][k][0]++; if (j < 10) out[t][k][1]++ }) }) });
    rb = rngf(7919 * i + 1); out[bracket(W0, R0)].c0++; rb = rngf(7919 * i + 1); out[bracket(W1, R1)].c1++;
  }
  const med = a => { const b = [...a].sort((x, y) => x - y); return b[Math.floor(b.length / 2)] };
  TEAMS.forEach(t => { const o = out[t]; o.m0 = med(o.w0); o.m1 = med(o.w1); o.top6_0 = o.s0[0] / n; o.top6_1 = o.s1[0] / n; o.top10_0 = o.s0[1] / n; o.top10_1 = o.s1[1] / n; o.better /= n; o.title0 = Math.max(TITLE_MIN, o.c0 / n); o.title1 = Math.max(TITLE_MIN, o.c1 / n); delete o.w0; delete o.w1 });
  return out;
}

// ---------- panels ----------
function teamOpts(cur) { return TEAMS.map(t => `<option value="${t}"${t === cur ? ' selected' : ''}>${t} · ${NM[t]}</option>`).join('') }
function destSel(k, o) { if (S.teams.length < 3 || !S.sel[k]) return ''; return `<div class="sendto"><span>→ goes to</span>${S.teams.filter(t => t !== o).map(t => `<button type="button" class="dbtn${destOf(k) === t ? ' on' : ''}" data-k="${esc(k)}" data-to="${t}">${t}</button>`).join('')}</div>` }
function planLabel(T) { return T.stance === 'Buy' ? (T.buy_level === 'firsts' ? 'Buy · firsts OK' : 'Buy cheap') : T.stance }
function panels() {
  const box = $('#tm-panels'); box.style.gridTemplateColumns = `repeat(${S.teams.length},minmax(0,1fr))`;
  const mates = {}; Object.keys(S.sel).filter(k => k[0] === 'k').forEach(k => { const p = PK[k.slice(2)], R = destOf(k); const m = p && p.clean && mate(p, R); if (m) mates[m.id] = { from: p, on: !!S.swap[k], R } });
  const three = S.teams.length > 2;
  box.innerHTML = S.teams.map((t, i) => {
    const T = D.teams[t], ps = PL[t] || [], pk = (D.picks[t] || []);
    const rows = ps.map(p => {
      const k = key('p', t + '~' + p.name), on = S.sel[k] ? ' checked' : '';
      const fl = [p.elig && p.elig > S.date ? `<span class="flag p-lean" title="Signed as a free agent this offseason">tradeable ${p.elig.slice(5).replace('-', '/')}</span>` : '', p.agg && p.agg > S.date ? `<span class="flag p-lean" title="Acquired by trade within two months: can be traded alone but not combined with other salary">alone only until ${p.agg.slice(5).replace('-', '/')}</span>` : '', p.opt ? `<span class="flag" title="Option on next season">${p.opt} opt</span>` : '', p.ntc ? `<span class="flag p-lean" title="Can veto any trade: ${NTC_WHY[p.ntc]}">can veto</span>` : ''].join('');
      return `<tr class="${on ? 'selrow' : ''}"><td><input type="checkbox" data-k="${esc(k)}"${on} aria-label="Trade ${esc(p.name)}"></td><td class="nm">${esc(p.name)} ${fl}${destSel(k, t)}</td><td>${m1(p.sal)}</td>${three ? '' : `<td>${p.years}y</td>`}<td>${p.age ? Math.round(p.age) : '—'}</td><td class="${p.imp > .5 ? 'pos' : p.imp < -.5 ? 'neg' : ''}">${f1(p.imp)}</td>${three ? '' : `<td class="${p.surplus > 2 ? 'pos' : p.surplus < -2 ? 'neg' : ''}">${sm(p.surplus)}</td>`}</tr>`
    }).join('');
    const prow = pk.map(p => {
      const k = key('k', p.id), on = !!S.sel[k], mt = mates[p.id];
      let ctl = '';
      if (on) {
        const R = destOf(k), m = mate(p, R), e = pickEntry(k, S);
        const protSel = p.clean && !S.swap[k] ? `<label>Protection <select class="prot" data-k="${esc(k)}">${PROT.map(n => `<option value="${n}"${(S.prot[k] || 0) === n ? ' selected' : ''}>${n ? (n === 14 ? 'Top 14 (lottery)' : 'Top ' + n) : 'None'}</option>`).join('')}</select></label>` : '';
        const swapSel = p.clean && m ? `<label>Make it a swap <select class="swap" data-k="${esc(k)}"><option value="">No, trade the pick</option><option value="best"${S.swap[k] === 'best' ? ' selected' : ''}>Swap best: ${R} gets the better pick</option><option value="worst"${S.swap[k] === 'worst' ? ' selected' : ''}>Swap worst: ${R} gets the worse pick</option></select></label>` : (p.clean ? `<span class="note">No swap: ${R} doesn't own its own ${p.year} ${p.rd === 1 ? '1st' : '2nd'}.</span>` : `<span class="note">Already has terms (hover the pick), so no new protection or swap.</span>`);
        const expl = S.swap[k] && m ? `<div class="note">Both teams keep a ${p.year} pick, but ${R} can trade places. <b>Swap best</b>: ${R} ends up with whichever of the two picks is earlier in the draft (the better one) and ${t} gets the other. <b>Swap worst</b>: the reverse. This one is worth <b>${f2(e.v)}</b> to ${R} (1 = an average first).</div>`
          : (S.prot[k] ? `<div class="note">Top ${S.prot[k]} protected: if the pick lands in the top ${S.prot[k]}, ${t} keeps it. Conveys ${pc(e.conv)} of the time; worth <b>${e.v.toFixed(2)}</b> to ${R} instead of ${(ev(p.orig, p.year, p.rd, 0) || { v: p.value }).v.toFixed(2)}.</div>` : '');
        ctl = `<tr class="ctlrow"><td></td><td colspan="2"><div class="pickctl">${protSel}${swapSel}</div>${expl}</td></tr>`;
      }
      const mtxt = mt ? `<div class="note" style="color:var(--accent)">${mt.on ? '⇄ swaps with' : '⇄ would swap with'} ${mt.from.owner}'s ${mt.from.year} ${mt.from.rd === 1 ? '1st' : '2nd'}</div>` : '';
      return `<tr class="${on ? 'selrow' : ''}${mt ? ' mate' : ''}"><td><input type="checkbox" data-k="${esc(k)}"${on ? ' checked' : ''}${p.frozen ? ' disabled' : ''} aria-label="Trade ${esc(p.label)}"></td><td class="nm" title="${esc(p.text)} | How it was valued: ${esc(p.how || '')}; conveys in ${Math.round((p.conveys ?? 1) * 100)}% of simulations">${esc(p.label)}${p.frozen ? ' <span class="flag p-real">frozen</span>' : ''}${mtxt}${destSel(k, t)}</td><td>${p.value.toFixed(2)}</td></tr>${ctl}`
    }).join('');
    const tpe = (T.tpe || []).length ? `<label class="note" style="display:block;margin-top:8px">Absorb an incoming player with a trade exception: <select class="tpe" data-t="${t}"><option value="-1">none</option>${T.tpe.map((e, j) => `<option value="${j}"${S.tpe[t] === j ? ' selected' : ''}>$${e.amount.toFixed(1)}M · ${esc(e.from)}</option>`).join('')}</select></label>` : '';
    return `<section class="card"><div class="ch"><h2 style="display:flex;gap:8px;align-items:center;flex-wrap:wrap"><select class="tsel jump" data-i="${i}" aria-label="Team ${i + 1}">${teamOpts(t)}</select><span class="pill ${T.stance === 'Buy' ? 'p-luck' : T.stance === 'Sell' ? 'p-real' : 'p-lean'}">${planLabel(T)}</span></h2>${S.teams.length > 2 ? `<button class="btn" type="button" data-rm="${i}">Remove</button>` : ''}</div><div class="cb">
<p class="note" style="margin:0 0 6px">${T.w}-${T.l} · ${pc(T.top6)} top 6 · ${(T.title * 100).toFixed(1)}% title · payroll ${m1(T.pay)}${xaOf(T) > .05 ? ` (${m1(T.pay + T.xa)} for the aprons)` : ''}${T.dead ? ` (incl. ${m1(T.dead)} dead money)` : ''} · ${T.status}${T.hard_cap ? ` · <b>hard capped at the ${T.hard_which === 'second' ? '2nd' : '1st'} apron</b>` : ''}${T.mle && T.mle.available > 0.5 ? ` · ${T.mle.type.toLowerCase()} left ${m1(T.mle.available)}` : ''}. Needs: ${T.needs.map(n => n.need.toLowerCase()).join(', ')}.</p>${three ? '<p class="note" style="margin:0 0 6px;color:var(--accent)">Three teams: tick a player or pick, then choose which team he goes to right under his name.</p>' : ''}
<div class="tw" style="max-height:330px;overflow-y:auto"><table class="tmt"><thead><tr><th></th><th style="text-align:left">Player</th><th>2026-27</th>${three ? '' : '<th>Yrs</th>'}<th>Age</th><th title="Impact per 100: ${window.GM_PUBLIC ? 'RAPM (shrunk for small samples)' : 'average of our RAPM (shrunk for small samples) and databallr RAPM'}, as of the end of last season">Impact</th>${three ? '' : '<th title="Contract value minus salary, rest of the deal">Surplus</th>'}</tr></thead><tbody>${rows}</tbody></table></div>
<h3 style="font-size:12px;margin:10px 0 4px">Draft picks <span class="note">(1 = an average first; tick one to add protection or make it a swap)</span></h3><div class="tw" style="max-height:260px;overflow-y:auto"><table class="tmt"><thead><tr><th></th><th style="text-align:left">Pick (hover for the exact terms)</th><th>Value</th></tr></thead><tbody>${prow || '<tr><td colspan=4 class=note>No tradeable picks listed</td></tr>'}</tbody></table></div>
<label class="note" style="display:block;margin-top:8px">Cash sent: $<input class="cash" data-t="${t}" type="number" min="0" max="${D.cash_limit}" step="0.5" value="${S.cash[t] || 0}" style="width:70px">M <span>(limit ${m1(D.cash_limit)} a season)</span></label>
<label class="note" style="display:block"><input type="checkbox" class="rep" data-t="${t}"${repOf(t, S) ? ' checked' : ''}> Repeater tax rates</label>${tpe}
</div></section>`
  }).join('');
  box.querySelectorAll('input[data-k]').forEach(c => c.addEventListener('change', () => { if (c.checked) S.sel[c.dataset.k] = 1; else { delete S.sel[c.dataset.k]; delete S.prot[c.dataset.k]; delete S.swap[c.dataset.k] } go(true) }));
  box.querySelectorAll('.dbtn').forEach(c => c.addEventListener('click', () => { S.dest[c.dataset.k] = c.dataset.to; go(true) }));
  box.querySelectorAll('select.prot').forEach(c => c.addEventListener('change', () => { S.prot[c.dataset.k] = parseInt(c.value); go(true) }));
  box.querySelectorAll('select.swap').forEach(c => c.addEventListener('change', () => { S.swap[c.dataset.k] = c.value; if (c.value) delete S.prot[c.dataset.k]; go(true) }));
  box.querySelectorAll('select.tsel').forEach(c => c.addEventListener('change', () => { const old = S.teams[+c.dataset.i]; S.teams[+c.dataset.i] = c.value; Object.keys(S.sel).forEach(k => { if (ownerOf(k) === old) delete S.sel[k] }); go(true) }));
  box.querySelectorAll('input.cash').forEach(c => c.addEventListener('change', () => { S.cash[c.dataset.t] = Math.max(0, parseFloat(c.value) || 0); go(false) }));
  box.querySelectorAll('input.rep').forEach(c => c.addEventListener('change', () => { S.rep[c.dataset.t] = c.checked; go(false) }));
  box.querySelectorAll('select.tpe').forEach(c => c.addEventListener('change', () => { S.tpe[c.dataset.t] = parseInt(c.value); go(false) }));
  box.querySelectorAll('[data-rm]').forEach(b => b.addEventListener('click', () => { const t = S.teams[+b.dataset.rm]; S.teams.splice(+b.dataset.rm, 1); Object.keys(S.sel).forEach(k => { if (ownerOf(k) === t) delete S.sel[k] }); go(true) }));
}

// ---------- render ----------
const NSIM = 10000; let simTimer = null, simKey = '', simCache = null;
function ruleList(R) {
  const icon = { bad: '✕', warn: '!', info: '·' }, col = { bad: 'var(--bad)', warn: 'var(--warn)', info: 'var(--muted)' };
  return `<ul class="rules">${[...R].sort((a, b) => ['bad', 'warn', 'info'].indexOf(a.kind) - ['bad', 'warn', 'info'].indexOf(b.kind)).map(x => `<li style="color:${col[x.kind]}"><span>${icon[x.kind]}</span><span>${x.txt}</span></li>`).join('')}</ul>`;
}
function middle(dc, res) {
  if (dc.G.length < 2) return '';
  // 12/10: a "similar players" long shot shows -0.30, but getting to yes takes closing the real gap, so this note uses the number without that rule
  const G = dc.G.map(([t]) => [t, res[t].gain.raw]).sort((a, b) => a[1] - b[1]), [lt, lv] = G[0], [ht, hv] = G[G.length - 1], sum = G.reduce((a, x) => a + x[1], 0), lifted = Object.values(res).some(x => x.gain.similar);
  let txt;
  if (dc.kind === 'yes') txt = `<b>Both teams come out ahead by what they're trying to do</b> (${dc.G.map(x => `${x[0]} ${fu(x[1])}`).join(', ')}). That's how real deals get done: each side gets the thing it values more.`;
  else if (sum > 0) txt = `<b>There's a middle ground.</b> Together the teams gain ${fu(sum)}, so the deal creates value; it's just split unevenly. ${ht} is up ${fu(hv)} and ${lt} is short ${Math.abs(lv).toFixed(2)}. Moving about ${Math.abs(lv).toFixed(2)} of value from ${ht} to ${lt} (a 2nd is worth about 0.23, an average 1st 1.00) gets both to yes.${lifted ? ' That is the real gap; the score above is kinder because front offices disagree on players this close.' : ''}`;
  else txt = `<b>No middle ground as built.</b> Together the teams lose value (${fu(sum)}), so shuffling picks between them only moves the loss around. Change the players: one side has to get something it values more than the other side does.`;
  return `<div class="mid ${dc.kind}">${txt}</div>`;
}
function render() {
  const res = evaluate(), any = Object.keys(S.sel).length || Object.values(S.cash).some(v => v > 0);
  const legal = Object.values(res).every(r => r.legal), dc = dealCheck(res), yesAll = dc.kind === 'yes';
  const sug = any ? suggestions(res) : [];
  const nb = Object.values(res).reduce((a, r) => a + r.R.filter(x => x.kind === 'bad').length, 0);
  $('#tm-verdict').innerHTML = !any ? '<p style="margin:0">Pick players, picks or cash to send. Everything below updates as you go.</p>' : `
${S.teams.length > 2 ? `<div class="flow">${S.teams.map(t => `<div><div class="vl">${t} gets</div><div>${[...res[t].s.inP.map(p => `${esc(p.name)} <span class="note">from ${p.team}</span>`), ...res[t].s.pkIn.map(e => `${esc(e.label.split(' (')[0])} <span class="note">from ${e.p.owner}</span>`)].join('<br>') || '<span class="note">nothing yet</span>'}</div></div>`).join('')}</div>` : ''}<div class="vgrid"><div><div class="vl">Legal?</div><div class="vv" style="color:${legal ? 'var(--good)' : 'var(--bad)'}">${legal ? 'Yes' : `No · ${nb} problem${nb > 1 ? 's' : ''}`}</div><div class="note">on ${S.date}</div></div>
<div><div class="vl">Would they do it?</div><div class="vv" style="color:${dc.kind === 'yes' ? 'var(--good)' : dc.kind === 'close' ? 'var(--warn)' : 'var(--bad)'}">${dc.kind === 'yes' ? 'Yes, both sides win' : dc.kind === 'close' ? `Close: ${dc.lo[0]} is short` : `No: ${dc.lo[0]} says no`}</div><div class="note">${S.teams.map(t => `${t} ${fu(res[t].gain.total)}`).join(' · ')} (gain by their own goals, in firsts)</div></div>
<div><div class="vl">Who wins now</div><div class="vv">${S.teams.map(t => `${t} ${f1(res[t].dNet)}`).join(' · ')}</div><div class="note">on paper, per 100</div></div></div>
${middle(dc, res)}
${sug.length ? `<h3 class="bh" style="margin-top:12px">Suggestions to get it done</h3><div class="sugs">${sug.map((x, i) => `<div class="sug"><span>${esc(x.txt)}</span>${x.apply ? `<button class="btn" type="button" data-sug="${i}">Apply</button>` : ''}</div>`).join('')}</div>` : (legal && yesAll ? '<p class="note" style="margin-top:10px">Nothing to fix: legal for every team and every team comes out ahead.</p>' : '')}`;
  document.querySelectorAll('[data-sug]').forEach(b => b.addEventListener('click', () => { const x = sug[+b.dataset.sug]; S = clone(x.apply); controls(); go(true) }));
  $('#tm-results').style.gridTemplateColumns = `repeat(${S.teams.length},minmax(0,1fr))`;
  $('#tm-results').innerHTML = S.teams.map(t => {
    const r = res[t], s = r.s, T = D.teams[t], y = r.yes;
    const inl = s.inP.map(p => esc(p.name)).concat(s.pkIn.map(e => esc(e.label))).concat(r.cash > 0 ? [m1(r.cash) + ' cash'] : []).join(', ') || 'nothing';
    const outl = s.outP.map(p => esc(p.name)).concat(s.pkOut.map(e => esc(e.label))).concat(s.cashOut > 0 ? [m1(s.cashOut) + ' cash'] : []).join(', ') || 'nothing';
    const drv = [...y.parts].filter(x => Math.abs(x[1]) > .005).sort((a, b) => b[1] - a[1]);
    const plus = drv.filter(x => x[1] > 0).slice(0, 2).map(x => x[0].toLowerCase()), minus = drv.filter(x => x[1] < 0).reverse().slice(0, 2).map(x => x[0].toLowerCase());
    const gn = r.gain, GWN = { Buy: 'a buyer, title odds come first and picks count a bit less', Hold: 'a team on hold, value now and later count the same', Sell: 'a seller, this season counts for nothing and picks count extra' };
    const gainTxt = `<p class="note" style="margin:0 0 6px">As ${GWN[gn.stance]}. Each line is in average firsts.</p><div class="caprows">${gn.parts.map(x => `<div>${x[0]} <span class="note">(${x[2]})</span></div><div class="${x[1] > .02 ? 'pos' : x[1] < -.02 ? 'neg' : ''}">${fu(x[1])}</div>`).join('')}<div><b>Total</b></div><div class="${gn.total >= 0 ? 'pos' : 'neg'}"><b>${fu(gn.total)}</b></div></div>`;
    const yesTxt = `<div class="caprows"><div>Impact in minus out</div><div>${f1(y.dI)}</div><div>Salary in minus out</div><div>${sm(y.dS)}</div><div>Picks in minus out</div><div>${f2(y.np)}</div><div>Age in minus out</div><div>${f1(y.dA)} yrs</div></div><p class="note">As a ${y.st} right now, what helps this score: ${plus.join(' and ') || 'nothing much'}. What hurts it: ${minus.join(' and ') || 'nothing much'}. Real trades score ${pc(D.tl.cut)} or more. Tested on past seasons this barely tells real trades from made-up ones, so it no longer decides the verdict.</p>`;
    const later = `<div class="caprows"><div>Contract value</div><div class="${r.sur > 1 ? 'pos' : r.sur < -1 ? 'neg' : ''}">${sm(r.sur)}</div><div>Picks (1 = average 1st)</div><div class="${r.pkv > .05 ? 'pos' : r.pkv < -.05 ? 'neg' : ''}">${f2(r.pkv)}</div><div>Next season salary</div><div>${sm(r.nxt)}</div><div>Fit at their needs</div><div style="font-family:var(--sans)">${r.fit.filter(v => v != null).length ? r.fit.map((v, i) => `${esc(s.inP[i].name.split(' ').slice(-1)[0])} ${v == null ? '—' : pc(v)}`).join(' · ') : '—'}</div></div>`;
    const money = `<div class="caprows"><div>Payroll</div><div>${m1(r.before)} → <b>${m1(r.after)}</b></div>${r.xa > .05 ? `<div>For the aprons <span class="note">(adds unlikely bonuses)</span></div><div>${m1(r.beforeA)} → <b>${m1(r.afterA)}</b></div>` : ''}<div>Status</div><div style="font-family:var(--sans)">${status(r.before, r.xa)} → <b>${status(r.after, r.xa)}</b></div><div>Tax bill${repOf(t, S) ? ' (repeater)' : ''}</div><div>${m1(r.taxB)} → <b>${m1(r.taxA)}</b></div><div>Cost of the trade</div><div>${sm(r.after - r.before + r.taxA - r.taxB - r.cash)}</div></div>`;
    const verdict = [r.dNet > .3 ? 'better now' : r.dNet < -.3 ? 'worse now' : 'about the same now', r.sur + 12 * r.pkv > 3 ? 'better later' : r.sur + 12 * r.pkv < -3 ? 'worse later' : 'even later'];
    const fitsStance = T.stance === 'Buy' ? r.dNet > .3 && !r.R.some(x => x.tag === 'plan') : T.stance === 'Sell' ? r.sur + 12 * r.pkv > 0 : r.pkv >= -0.3;
    const bad = r.R.filter(x => x.kind === 'bad').length;
    return `<section class="card"><div class="ch"><h2>${t}</h2><span class="note">Plan: ${planLabel(T)} · ${fitsStance ? 'this fits it' : 'this goes against it'}</span></div><div class="cb">
<p class="note" style="margin:0 0 6px"><b>Gets:</b> ${inl}<br><b>Sends:</b> ${outl}</p><p style="margin:4px 0 8px;font-size:13px"><b>${t} is ${verdict.join(' and ')}.</b></p>
<details open class="sec"><summary><span class="sn">1</span> Is it legal? <b style="color:${r.legal ? 'var(--good)' : 'var(--bad)'}">${r.legal ? 'Yes' : `No (${bad})`}</b></summary>${ruleList(r.R)}</details>
<details open class="sec"><summary><span class="sn">2</span> Would they do it? <b style="color:${gn.total >= 0 ? 'var(--good)' : gn.total >= -CLOSE ? 'var(--warn)' : 'var(--bad)'}">${gn.total >= 0 ? 'Yes' : gn.total >= -CLOSE ? 'Close' : 'No'} ${fu(gn.total)}</b></summary>${gainTxt}<details class="sec" style="margin-top:6px"><summary>Old check: does it look like real trades? ${pc(y.p)} <span class="note">(weak signal)</span></summary>${yesTxt}</details></details>
<details open class="sec"><summary><span class="sn">3</span> Does it help this season?</summary><div class="simbox" data-t="${t}"><p class="note">Running ${NSIM.toLocaleString()} simulations…</p></div></details>
<details class="sec"><summary><span class="sn">4</span> Later: contracts, picks, fit</summary>${later}</details>
<details class="sec"><summary><span class="sn">5</span> Money</summary>${money}</details></div></section>`
  }).join('');
  const delta = {}; S.teams.forEach(t => delta[t] = [res[t].dNet, 0.5 * Math.abs(res[t].dNet)]);
  const kk = JSON.stringify(delta); clearTimeout(simTimer);
  const fill = sim => S.teams.forEach(t => { const si = sim[t], el = document.querySelector(`.simbox[data-t="${t}"]`); if (!el) return;
    el.innerHTML = `<div class="caprows"><div>On paper, per 100</div><div class="${res[t].dNet > .2 ? 'pos' : res[t].dNet < -.2 ? 'neg' : ''}">${f1(res[t].dNet)}</div><div>Projected wins</div><div>${si.m0} → <b>${si.m1}</b></div><div>Top 6 seed</div><div>${pc(si.top6_0)} → <b>${pc(si.top6_1)}</b></div><div>Top 10 (play-in+)</div><div>${pc(si.top10_0)} → <b>${pc(si.top10_1)}</b></div><div>Win the title</div><div>${(si.title0 * 100).toFixed(1)}% → <b>${(si.title1 * 100).toFixed(1)}%</b></div><div>Sims where they win more</div><div>${pc(si.better)}</div></div>` });
  if (!any) return;
  if (kk === simKey && simCache) fill(simCache); else simTimer = setTimeout(() => { simCache = simulate(delta, NSIM); simKey = kk; fill(simCache) }, 30);
}
function go(rebuild) { if (rebuild) panels(); render(); writeHash() }

// ---------- controls ----------
function controls() {
  const sug = D.suggested.map((x, i) => `<option value="${i}">${x.team} gets ${esc(x.player)} (${x.partner})${x.send ? ' for ' + esc(x.send) : ' with the exception'}</option>`).join('');
  $('#tm-controls').innerHTML = `<div class="filters"><button class="btn" type="button" id="add3">Add a third team</button>
<select class="jump" id="sug" aria-label="Load a suggested deal"><option value="">Load a deal the console suggests…</option>${sug}</select>
<label class="note">Trade date <input type="date" id="tdate" value="${S.date}" min="${D.asof}" max="${D.deadline}" style="font:12.5px var(--sans);padding:5px;border:1px solid var(--line);border-radius:4px;background:var(--panel);color:var(--fg)"></label>
<button class="btn" type="button" id="clear">Clear</button><button class="btn pri" type="button" id="copy">Copy link to this trade</button><span class="note" id="copied"></span></div>`;
  $('#add3').onclick = () => { if (S.teams.length < 3) { S.teams.push(TEAMS.find(t => !S.teams.includes(t))); go(true) } };
  $('#clear').onclick = () => { S.sel = {}; S.dest = {}; S.cash = {}; S.tpe = {}; S.prot = {}; S.swap = {}; go(true) };
  $('#tdate').onchange = e => { S.date = e.target.value || D.asof; go(true) };
  $('#copy').onclick = () => { writeHash(); try { navigator.clipboard.writeText(location.href); $('#copied').textContent = 'Copied' } catch (e) { $('#copied').textContent = location.href } };
  $('#sug').onchange = e => {
    const x = D.suggested[+e.target.value]; if (!x) return;
    S.teams = [x.team, x.partner]; S.sel = {}; S.dest = {}; S.cash = {}; S.tpe = {}; S.prot = {}; S.swap = {};
    S.date = D.asof; const pin = findP(x.partner, x.player), p = x.send ? findP(x.team, x.send) : null;
    if (pin) S.sel[key('p', x.partner + '~' + pin.name)] = 1; if (p) S.sel[key('p', x.team + '~' + p.name)] = 1;
    if (x.tpe) S.tpe[x.team] = 0;
    [p, pin].forEach(q => { if (q && q.elig && q.elig > S.date) S.date = q.elig });
    controls(); go(true);
  };
}
// ---------- find me a deal: cheapest legal package both sides would say yes to ----------
function costOf(st, B) {
  const r = evaluate(st)[B], s = r.s;
  const players = s.outP.reduce((a, p) => a + Math.max(0, p.imp) * share(p) * 4 + Math.max(0, p.surplus) / 15, 0);
  const picks = s.pkOut.reduce((a, e) => a + e.v, 0);
  return { r, cost: players + picks + Math.max(0, r.taxA - r.taxB) / 40, players, picks };
}
function findDeals(B, target, allowFirsts, offer, n = 3) {   // offer: a call to the user's team, so the seller only has to be close to even (within CLOSE), the buyer must like it
  const sOk = offer ? (r => r[target.team].gain.total >= -CLOSE) : (r => okFor(r, target.team));
  const Sx = target.team, base = { teams: [B, Sx], sel: {}, dest: {}, cash: {}, tpe: {}, date: D.asof, rep: {}, prot: {}, swap: {} };
  if (target.elig && target.elig > base.date) base.date = target.elig;
  base.sel[key('p', Sx + '~' + target.name)] = 1;
  const roster = (PL[B] || []).filter(p => !(p.elig && p.elig > base.date) && p.sal > 0).sort((a, b) => a.sal - b.sal);
  const core = new Set([...roster].sort((a, b) => b.sal - a.sal).slice(0, 2).concat([...roster].sort((a, b) => b.imp - a.imp).slice(0, 3)).map(p => p.name));
  const pool = roster.filter(p => !core.has(p.name)).slice(0, 14);
  const salaryOpts = [];
  const tryState = st => { const r = evaluate(st); return r[B].legal && r[Sx].legal };
  if ((D.teams[B].tpe || []).length) { const st = clone(base); st.tpe[B] = 0; if (tryState(st)) salaryOpts.push(st) }
  const combos = [[]]; pool.forEach((p, i) => { pool.slice(i + 1).forEach((q, j) => { combos.push([p, q]); pool.slice(i + j + 2).forEach(r => combos.push([p, q, r])) }); combos.push([p]) });
  combos.forEach(c => { if (!c.length && salaryOpts.length) return; const st = clone(base); c.forEach(p => { st.sel[key('p', B + '~' + p.name)] = 1 }); if (tryState(st)) salaryOpts.push(st) });
  salaryOpts.sort((a, b) => costOf(a, B).cost - costOf(b, B).cost);
  const picks = (D.picks[B] || []).filter(p => !p.frozen && !p.stub && (allowFirsts || p.rd === 2)).sort((a, b) => a.value - b.value);
  const deals = [];
  for (const st0 of salaryOpts.slice(0, 60)) {
    let st = clone(st0), r = evaluate(st);
    for (const p of picks) { if (sOk(r)) break; const s2 = clone(st); s2.sel[key('k', p.id)] = 1; const r2 = evaluate(s2); if (r2[B].legal && r2[Sx].legal && r2[Sx].gain.total > r[Sx].gain.total) { st = s2; r = r2 } if (Object.keys(st.sel).filter(k => k[0] === 'k').length >= 3) break }
    if (sOk(r) && r[B].legal && r[Sx].legal) { const c = costOf(st, B); deals.push({ st, r, cost: c.cost, players: c.players, picks: c.picks }) }
  }
  const seen = new Set(); return deals.sort((a, b) => (okFor(b.r, B) - okFor(a.r, B)) || (b.r[B].gain.total - a.r[B].gain.total) || (a.cost - b.cost)).filter(d => { const k = hashOf(d.st); if (seen.has(k)) return false; seen.add(k); return true }).slice(0, n);
}
function finder() {
  const box = $('#tm-find'); if (!box) return;
  const all = D.players.filter(p => !p.dead && p.sal > 0).sort((a, b) => (b.tc || 0) - (a.tc || 0));
  box.innerHTML = `<section class="card"><div class="ch"><h2>Find me a deal</h2><span class="note">pick a team and a player; it builds legal packages, best first for the team buying, that the other side says yes to</span></div><div class="cb">
<div class="filters"><select class="jump" id="fd-b" aria-label="Team that gets the player">${teamOpts(S.teams[0])}</select><span class="note">gets</span>
<input id="fd-q" list="fd-list" placeholder="Type a player (most likely to be traded first)" style="min-width:240px"><datalist id="fd-list">${all.map(p => `<option value="${esc(p.name)} (${p.team})">`).join('')}</datalist>
<label class="note"><input type="checkbox" id="fd-f"> Allow firsts</label><button class="btn pri" type="button" id="fd-go">Find deals</button></div><div id="fd-out"></div></div></section>`;
  const setF = () => { const T = D.teams[$('#fd-b').value]; $('#fd-f').checked = T.stance === 'Buy' && T.buy_level === 'firsts' };
  $('#fd-b').onchange = setF; setF();
  $('#fd-go').onclick = () => {
    const B = $('#fd-b').value, m = $('#fd-q').value.match(/^(.*) \(([A-Z]{3})\)$/), out = $('#fd-out');
    const tgt = m && findP(m[2], m[1]); if (!tgt) { out.innerHTML = '<p class="note">Pick a player from the list.</p>'; return }
    if (tgt.team === B) { out.innerHTML = '<p class="note">He already plays for them.</p>'; return }
    out.innerHTML = '<p class="note">Searching packages…</p>';
    setTimeout(() => {
      const ds = findDeals(B, tgt, $('#fd-f').checked);
      if (!ds.length) { out.innerHTML = `<p class="note">No legal package from ${B} gets ${tgt.team} to a yes${$('#fd-f').checked ? '' : ' without firsts. Try ticking "Allow firsts"'}. Searched every 1 to 3 player salary match from their non-core players, their exception, and up to 3 picks.</p>`; return }
      const none = !okFor(ds[0].r, B) ? `<p class="note" style="margin:0 0 6px;color:var(--warn)">No package found that both teams say yes to: ${tgt.team} says yes to these, but ${B} gives up more than ${esc(tgt.name)} is worth to it. These are the closest.</p>` : '';
      out.innerHTML = none + '<div class="sugs">' + ds.map((d, i) => { const sB = d.r[B].s; const send = sB.outP.map(p => `${p.name} (${m1(p.sal)})`).concat(sB.pkOut.map(e => e.label.split(' (')[0])).join(' + ') || (d.st.tpe[B] >= 0 ? 'nothing: absorbed into the trade exception' : 'nothing');
        return `<div class="sug"><span><b>Option ${i + 1}:</b> ${esc(send)}${d.st.tpe[B] >= 0 ? ' · uses the exception' : ''}. Would they do it: ${tgt.team} ${fu(d.r[tgt.team].gain.total)}, ${B} ${fu(d.r[B].gain.total)} (gain in firsts; ${okFor(d.r, B) ? 'both say yes' : B + ' overpays by its own goals'}). ${B} on paper ${f1(d.r[B].dNet)} per 100${d.st.date !== D.asof ? ` · from ${d.st.date}` : ''}.</span><button class="btn" type="button" data-fd="${i}">Load</button></div>` }).join('') + `</div><p class="note">Deals both teams say yes to come first, then the best for ${B} by its own goals (title odds, contract value, picks, tax). Core players (top 2 salaries, top 3 impact) are never offered. Searched ${(PL[B] || []).length} players and ${(D.picks[B] || []).length} picks.</p>`;
      out.querySelectorAll('[data-fd]').forEach(b => b.onclick = () => { S = clone(ds[+b.dataset.fd].st); controls(); go(true); $('#tm-verdict').scrollIntoView({ behavior: 'smooth', block: 'start' }) });
    }, 20);
  };
}

// ---------- saved trades (kept in this browser) and side-by-side compare ----------
const SKEY = 'dsco-saved-trades';
function loadSaved() { try { return JSON.parse(localStorage.getItem(SKEY) || '[]') } catch (e) { return null } }
function storeSaved(a) { try { localStorage.setItem(SKEY, JSON.stringify(a)); return true } catch (e) { return false } }
function savedUI() {
  const box = $('#tm-saved'); if (!box) return; const list = loadSaved();
  if (list === null) { box.innerHTML = '<section class="card"><div class="cb"><p class="note">Saving isn\'t available in this browser. Use "Copy link to this trade" instead.</p></div></section>'; return }
  box.innerHTML = `<section class="card"><div class="ch"><h2>Saved trades</h2><span class="note">kept in this browser · tick up to 3 to compare</span></div><div class="cb">
<div class="filters"><input id="sv-name" placeholder="Name this trade (e.g. Reid with the Simons exception)" style="min-width:280px"><button class="btn pri" type="button" id="sv-save">Save this trade</button><button class="btn" type="button" id="sv-cmp">Compare ticked</button></div>
${list.length ? '<div class="sugs">' + list.map((x, i) => `<div class="sug"><label style="display:flex;gap:8px;align-items:center"><input type="checkbox" class="sv-pick" data-i="${i}"><span><b>${esc(x.name)}</b> <span class="note">${esc(x.summary)} · saved ${x.at}</span></span></label><span style="display:flex;gap:6px"><button class="btn" type="button" data-ld="${i}">Load</button><button class="btn" type="button" data-del="${i}">Delete</button></span></div>`).join('') + '</div>' : '<p class="note">Nothing saved yet.</p>'}
<div id="sv-cmp-out"></div></div></section>`;
  $('#sv-save').onclick = () => {
    if (!Object.keys(S.sel).length) return; const r = evaluate();
    const summ = S.teams.map(t => `${t} gets ${r[t].s.inP.map(p => p.name).concat(r[t].s.pkIn.map(e => e.label.split(' ·')[0] + (e.kind === 'swap' ? ' swap' : ''))).join(', ') || 'nothing'}`).join(' · ');
    const a = loadSaved() || []; a.unshift({ name: $('#sv-name').value.trim() || summ.slice(0, 60), hash: hashOf(S), summary: summ, at: new Date().toISOString().slice(0, 10) }); storeSaved(a.slice(0, 30)); savedUI();
  };
  box.querySelectorAll('[data-ld]').forEach(b => b.onclick = () => { const st = stateFromHash(list[+b.dataset.ld].hash); if (st) { S = st; controls(); go(true); window.scrollTo({ top: 0, behavior: 'smooth' }) } });
  box.querySelectorAll('[data-del]').forEach(b => b.onclick = () => { const a = loadSaved() || []; a.splice(+b.dataset.del, 1); storeSaved(a); savedUI() });
  $('#sv-cmp').onclick = () => {
    const pick = [...box.querySelectorAll('.sv-pick:checked')].map(c => list[+c.dataset.i]).slice(0, 3), out = $('#sv-cmp-out');
    if (pick.length < 2) { out.innerHTML = '<p class="note">Tick two or three saved trades.</p>'; return }
    out.innerHTML = '<p class="note">Simulating each trade 10,000 times…</p>';
    setTimeout(() => {
      const rows = pick.map(x => { const st = stateFromHash(x.hash), r = evaluate(st); const delta = {}; st.teams.forEach(t => delta[t] = [r[t].dNet, 0.5 * Math.abs(r[t].dNet)]); return { x, st, r, sim: simulate(delta, NSIM) } });
      const teamsAll = [...new Set(rows.flatMap(z => z.st.teams))];
      const line = (lab, f) => `<tr><td style="font-family:var(--sans);text-align:left">${lab}</td>${rows.map(z => `<td style="font-family:var(--sans);text-align:left;white-space:normal">${f(z)}</td>`).join('')}</tr>`;
      const per = (z, f) => z.st.teams.map(t => `${t} ${f(z, t)}`).join('<br>');
      out.innerHTML = `<div class="tw" style="margin-top:10px"><table><thead><tr><th></th>${rows.map(z => `<th style="text-align:left">${esc(z.x.name)}</th>`).join('')}</tr></thead><tbody>
${line('Legal?', z => Object.values(z.r).every(q => q.legal) ? '<b style="color:var(--good)">Yes</b>' : '<b style="color:var(--bad)">No</b>')}
${line('Would they do it (gain in firsts)', z => per(z, (z, t) => `<b style="color:${okFor(z.r, t) ? 'var(--good)' : z.r[t].gain.total >= -CLOSE ? 'var(--warn)' : 'var(--bad)'}">${fu(z.r[t].gain.total)}</b>`))}
${line('On paper, per 100', z => per(z, (z, t) => f1(z.r[t].dNet)))}
${line('Projected wins', z => per(z, (z, t) => `${z.sim[t].m0} → ${z.sim[t].m1}`))}
${line('Top 6 seed', z => per(z, (z, t) => `${pc(z.sim[t].top6_0)} → ${pc(z.sim[t].top6_1)}`))}
${line('Win the title', z => per(z, (z, t) => `${(z.sim[t].title0 * 100).toFixed(1)}% → ${(z.sim[t].title1 * 100).toFixed(1)}%`))}
${line('Contract value', z => per(z, (z, t) => sm(z.r[t].sur)))}
${line('Picks (1 = avg 1st)', z => per(z, (z, t) => f2(z.r[t].pkv)))}
${line('Cost of the trade', z => per(z, (z, t) => sm(z.r[t].after - z.r[t].before + z.r[t].taxA - z.r[t].taxB - z.r[t].cash)))}
</tbody></table></div><p class="note">Same 10,000 simulations and the same random draws for every trade, so the differences come from the trades.</p>`;
    }, 20);
  };
}
// engine for GM mode (gm.js): same rules, same "would they do it", same simulation
skBase();
window.TE = { SKN, needsOf, goodAt, skMatch, skRanks, mixDelta, coreAge, yAge, teamVal, playParts, nowOf, pickNeed, fairPay, kickOf, PROT, mate, ev, swapGain, D, PL, PK, TEAMS, reindex, evaluate, dealCheck, okFor, gainOf, simulate, findDeals, findP, key, clone, share, sv, rotStr, rotMin, rotDelta, tax, status, pickEntry, CLOSE, FIRST_M, GW, DEPTH_K, DEPTH_LAM };
if (document.getElementById('tm-controls')) {
readHash(); controls(); go(true); finder(); savedUI();
window.addEventListener('hashchange', () => { readHash(); controls(); go(true) });
}
})();
