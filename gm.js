// GM mode v2 (12/3). Fix a team this season, on the trade machine's engine (window.TE from trade.js).
// Jacob's decisions: move by move, no undo; other teams answer like real GMs; graded by your team's own goal.
// v2: data locked at the start of a run (gm.html loads the saved copy), a game clock to the deadline with the other
// 29 teams trading among themselves and sending you offers, 3 team trades, cash, pick protections and swaps,
// and signings with the mid-level, bi-annual exception or cap room.
(function () {
const E = window.TE, D = E.D, NM = window.NAMES, $ = s => document.querySelector(s);
const SKEY = 'dsco-gm-run-v2', SNAP = 'dsco-gm-snap-v2', NSIM = 4000, SIGN_MPG = 12, DAY = 864e5;
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const m1 = v => '$' + v.toFixed(1) + 'M', sm = v => (v >= 0 ? '+' : '−') + '$' + Math.abs(v).toFixed(1) + 'M';
const fu = v => Math.abs(v) < .005 ? '0.00' : `${v > 0 ? '+' : '−'}${Math.abs(v).toFixed(2)}`, f1 = v => (v >= 0 ? '+' : '−') + Math.abs(v).toFixed(1);
const pc = v => (v * 100).toFixed(1) + '%';
const addDays = (d, n) => { const x = new Date(d + 'T12:00:00'); x.setDate(x.getDate() + n); return x.toISOString().slice(0, 10) };
const days = (a, b) => Math.round((new Date(b + 'T12:00:00') - new Date(a + 'T12:00:00')) / DAY);
const fmtD = d => new Date(d + 'T12:00:00').toLocaleDateString('en-US', { month: 'short', day: 'numeric' });
const blankSt = (a, b) => ({ teams: [a, b], sel: {}, dest: {}, cash: {}, cashTo: {}, tpe: {}, date: D.asof, rep: {}, prot: {}, swap: {} });
function rngf(seed) { return function () { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296 } }
const hashStr = s => { let h = 7; for (const c of s) h = Math.imul(h, 31) + c.charCodeAt(0) | 0; return h };

// ---------- run state: events are the save; the world is rebuilt by replaying them on the locked data ----------
let G = null, T0 = null, desk = null, DA = {}, DI = {}, simCache = {};
const START_DATE = D.asof, DEADLINE = D.deadline;
function save() { try { localStorage.setItem(SKEY, JSON.stringify(G)) } catch (e) { } }
function load() { try { return JSON.parse(localStorage.getItem(SKEY) || 'null') } catch (e) { return null } }
function bump(delta, t, dNet) { const d = delta[t] || [0, 0]; delta[t] = [d[0] + dNet, Math.sqrt(d[1] * d[1] + 0.25 * dNet * dNet)] }
function bumpAll(t, dNet, ai) { bump(DA, t, dNet); if (ai) bump(DI, t, dNet); simCache = {} }
const cashUsed = t => (D.teams[t].cash_out || 0);

// ---------- rules GM mode adds on top of the engine ----------
function extraRules(st, res) {
  const out = [];
  st.teams.forEach(t => { const c = st.cash[t] || 0; if (c > 0 && cashUsed(t) + c > D.cash_limit + 1e-9) out.push([t, `has already sent ${m1(cashUsed(t))} in cash this season; the limit is ${m1(D.cash_limit)}.`]) });
  if (st.teams.length > 2) st.teams.forEach(t => { if ((st.cash[t] || 0) > 0 && !(st.cashTo || {})[t]) out.push([t, 'pick who gets the cash.']) });
  if (st.date > DEADLINE) out.push(['', `the trade deadline (${fmtD(DEADLINE)}) has passed.`]);
  return out;
}
const legalAll = (st, res) => Object.values(res).every(r => r.legal) && !extraRules(st, res).length;

// ---------- applying moves to the world (D), shared by live play and replay ----------
function applyTrade(st, ai) {
  const res = E.evaluate(st);
  if (!legalAll(st, res)) throw new Error('not legal');
  const ent = {}; Object.keys(st.sel).filter(k => k[0] === 'k').forEach(k => { ent[k] = E.pickEntry(k, st) });
  st.teams.forEach(t => {
    const T = D.teams[t], r = res[t], tpeI = st.tpe[t] ?? -1;
    if (tpeI >= 0 && T.tpe[tpeI] && r.s.inP.length) { const tp = T.tpe[tpeI], ab = [...r.s.inP].sort((a, b) => b.sal - a.sal).find(p => p.sal <= tp.amount + D.buffer); if (ab) tp.amount = Math.max(0, tp.amount - ab.sal) }
    if (r.R.some(x => x.tag === 'hard1')) { T.hard_cap = D.a1; T.hard_which = 'first' }
    else if (r.R.some(x => x.tag === 'hard2') && !T.hard_cap) { T.hard_cap = D.a2; T.hard_which = 'second' }
    T.pay = r.after; T.roster = r.ros; T.status = E.status(r.after);
    T.cash_out = (T.cash_out || 0) + (st.cash[t] || 0);
    r.s.pkOut.forEach(e => { if (e.p.rd === 1 && e.kind === 'pick') T.firsts[e.p.year] = (T.firsts[e.p.year] || 0) - 1 });
    r.s.pkIn.forEach(e => { if (e.p.rd === 1 && e.kind === 'pick') T.firsts[e.p.year] = (T.firsts[e.p.year] || 0) + 1 });
  });
  const destOf = k => { const [kind, id] = k.split(':'), o = kind === 'p' ? id.split('~')[0] : E.PK[id].owner; return st.teams.length === 2 ? st.teams.find(t => t !== o) : (st.dest[k] || st.teams.find(t => t !== o)) };
  Object.keys(st.sel).forEach(k => {
    const [kind, id] = k.split(':'), to = destOf(k);
    if (kind === 'p') { const p = E.findP(id.split('~')[0], id.split('~')[1]); p.team = to; p.agg = addDays(st.date, 60); return }
    const from = E.PK[id].owner, e = ent[k], q = D.picks[from].find(x => x.id === id);
    if (e.kind === 'swap') {   // the sender keeps its pick but may end up with the worse one; the receiver's own pick gets the upside
      const mt = D.picks[to].find(x => x.id === e.mate.id);
      q.value = +(q.value - e.v).toFixed(3); q.clean = false; q.label = q.label.split(' (')[0] + ` (swapped with ${to})`;
      if (mt) { mt.value = +(mt.value + e.v).toFixed(3); mt.clean = false; mt.label = mt.label.split(' (')[0] + ` (+ swap with ${from})` }
      return;
    }
    D.picks[from] = D.picks[from].filter(x => x.id !== id);
    if (st.prot[k]) { q.value = +e.v.toFixed(3); q.conveys = e.conv; q.clean = false; q.label = q.label.split(' (')[0] + ` (top ${st.prot[k]} protected)` }
    if (/ · own\b/.test(q.label)) q.label = q.label.replace(' · own', ' · ' + from);   // name the original team once it leaves home
    (D.picks[to] = D.picks[to] || []).push(q);
  });
  st.teams.forEach(t => bumpAll(t, res[t].dNet, ai));
  E.reindex();
  return res;
}
function waiveInfo(p) {
  const fut = (p.next > 0 ? p.next : p.sal) * Math.max(0, (p.years || 1) - 1), pay = D.left_frac * p.sal + fut;
  return { dNet: -p.imp * E.share(p), sur: -(p.surplus + pay) };
}
function applyWaive(t, name, ai) {
  const p = E.findP(t, name); if (!p) throw new Error('no player');
  const T = D.teams[t], w = waiveInfo(p);
  p.dead = true; T.roster -= 1; T.dead = (T.dead || 0) + p.sal; bumpAll(t, w.dNet, !!ai); E.reindex();
  return w;
}

// ---------- signings: minimum, mid-level, bi-annual or cap room ----------
const prorate = f => f.sal / f.full;   // share of a full season left, same as the minimum's proration
function signWays(t, f) {
  const T = D.teams[t], m = T.mle || {}, ways = [['min', `Minimum (${m1(f.full)})`]];
  if (m.available > 0.5) ways.push(['mle', `${m.type} (${m1(m.available)} left)`]);
  if ((T.bae || 0) > 0.5) ways.push(['bae', `Bi-annual exception (${m1(T.bae)} left)`]);
  if (T.pay < D.cap - 0.5) ways.push(['room', `Cap room (${m1(D.cap - T.pay)})`]);
  return ways;
}
function signCheck(t, f, how, salary) {
  const T = D.teams[t], m = T.mle || {}, hit = how === 'min' ? f.sal : salary * prorate(f), after = T.pay + hit, R = [];
  let hard = null;
  if (T.roster >= 15) R.push('Roster is full (15). Waive someone first.');
  if (how === 'min') { if (Math.abs(salary - f.full) > .01) R.push(`A minimum deal pays exactly ${m1(f.full)}.`) }
  else if (how === 'mle') {
    if (salary > m.available + 1e-9) R.push(`Only ${m1(m.available)} of the ${m.type} is left.`);
    if (/Non-Taxpayer/.test(m.type)) { hard = D.a1; if (after > D.a1) R.push(`The non-taxpayer mid-level hard caps you at the 1st apron (${m1(D.a1)}); payroll would be ${m1(after)}.`) }
    else if (/Taxpayer/.test(m.type)) { hard = D.a2; if (after > D.a2) R.push(`The taxpayer mid-level can't take you over the 2nd apron (${m1(D.a2)}).`) }
  } else if (how === 'bae') { hard = D.a1; if (salary > T.bae + 1e-9) R.push(`Only ${m1(T.bae)} of the bi-annual is left.`); if (after > D.a1) R.push(`The bi-annual hard caps you at the 1st apron (${m1(D.a1)}); payroll would be ${m1(after)}.`) }
  else if (how === 'room') { if (after > D.cap + 1e-9) R.push(`Not enough cap room: ${m1(D.cap - T.pay)} left, this deal counts ${m1(hit)}.`) }
  if (T.hard_cap && after > T.hard_cap + 1e-9) R.push(`Hard capped at ${m1(T.hard_cap)}: payroll would go to ${m1(after)}.`);
  return { R, hit, hard, after };
}
function applySign(t, ev, ai) {
  const f = D.fa.find(x => x.name === ev.name), T = D.teams[t]; if (!f || f.signed) throw new Error('no free agent');
  const c = signCheck(t, f, ev.how, ev.salary); if (c.R.length) throw new Error('not allowed');
  if (ev.salary < f.ask - 1e-9 && ev.how !== 'min') throw new Error('below ask');
  const p = { name: f.name, team: t, pid: f.pid, sal: c.hit, next: ev.years > 1 ? +(ev.salary * 1.05).toFixed(2) : 0, years: ev.years, opt: '', expiring: ev.years > 1 ? 0 : 1, age: f.age, imp: f.imp, rapm: null, prev_poss: f.prev_poss, mpg: SIGN_MPG, gp: 0, pos: '', exp: f.yos, tc: null, skills: f.skills || {},
    elig: [addDays(ev.date, 90), '2026-12-15'].sort().pop(), agg: null, dead: false, value: f.ask, surplus: 0 };
  p.surplus = +((f.ask - ev.salary) * (D.left_frac + Math.max(0, ev.years - 1))).toFixed(2);
  D.players.push(p); f.signed = t;
  if (ev.how === 'mle') T.mle.available = Math.max(0, T.mle.available - ev.salary);
  if (ev.how === 'bae') T.bae = Math.max(0, T.bae - ev.salary);
  if (c.hard && (!T.hard_cap || c.hard < T.hard_cap)) { T.hard_cap = c.hard; T.hard_which = c.hard === D.a1 ? 'first' : 'second' }
  T.pay = c.after; T.roster += 1; T.status = E.status(T.pay); bumpAll(t, f.imp * E.share(p), !!ai); E.reindex();
  return { p, c };
}

// ---------- the league moves: other teams trade among themselves each week ----------
// Each player's chance of being traded by the deadline (DSCO's trade chance) becomes a chance per week. Two tweaks:
// trades bunch up near the deadline (density 1 + 4x^3 over the window, about 40% in the last two weeks), and only
// about 1 call in 3 finds a deal both sides like, so each call is made at his full chance. Tested 12/3: about 25 to 30
// league trades from early December to the deadline, close to a normal in-season pace.
const TRADES_PER_PLAYER = 1;   // about 1 in 3 calls turns into a deal, so this lands near 25 league trades by the deadline (12/3 test: 1/2.5 gave 10)
function windowShare(from, to) {
  const total = Math.max(1, days(START_DATE, DEADLINE)), F = x => x + Math.pow(x, 4);
  const a = Math.min(1, Math.max(0, days(START_DATE, from) / total)), b = Math.min(1, Math.max(0, days(START_DATE, to) / total));
  return (F(b) - F(a)) / 2;
}
function weekChance(p, from, to) { return TRADES_PER_PLAYER * (1 - Math.pow(1 - Math.min(.95, p.tc || 0), windowShare(from, to))) }
function buyersFor(p) {
  const want = (D.want[p.name] || []).map(x => x.team);
  const rest = E.TEAMS.filter(t => !want.includes(t)).sort((a, b) => (D.teams[b].stance === 'Buy') - (D.teams[a].stance === 'Buy') || (D.teams[b].d_title || 0) - (D.teams[a].d_title || 0));
  return [...want, ...rest].filter(t => t !== p.team && t !== G.team).slice(0, 3);
}
function describeTrade(st, res) {
  return st.teams.map(t => { const s = res[t].s, inn = s.inP.map(p => p.name).concat(s.pkIn.map(e => (e.kind === 'swap' ? e.label : e.label.split(' ·')[0]) + ((e.label.match(/ \(top \d+ protected\)/) || [''])[0]))).concat(s.cashIn ? [m1(s.cashIn) + ' cash'] : []); return `${t} gets ${inn.join(', ') || 'nothing'}` }).join('; ');
}
// After a deal, an AI team gets back to a legal roster the way real teams do: over 15, waive the least useful cheap
// player (lowest impact among deals of $5M or less, so nobody eats a big contract); under 14, sign the best free agent
// left to a minimum deal, if its hard cap allows. Each step is saved as its own event, so the replay is exact.
function aiFixRoster(t, date) {
  if (t === G.team) return;
  const T = D.teams[t];
  for (let i = 0; i < 6 && T.roster > 15; i++) {
    const ps = (E.PL[t] || []).filter(p => !p.dead), cheap = ps.filter(p => p.sal <= 5), pool = cheap.length ? cheap : ps;
    const p = pool.slice().sort((a, b) => (a.imp || 0) - (b.imp || 0))[0]; if (!p) break;
    applyWaive(t, p.name, true);
    G.events.push({ kind: 'waive', ai: true, team: t, name: p.name, date, text: `${t} waives ${p.name} to get back to 15` });
  }
  for (let i = 0; i < 6 && T.roster < 14; i++) {
    const f = D.fa.filter(x => !x.signed && !signCheck(t, x, 'min', x.full).R.length).sort((a, b) => b.imp - a.imp)[0]; if (!f) break;
    const ev = { kind: 'sign', ai: true, team: t, name: f.name, how: 'min', salary: f.full, years: 1, date };
    applySign(t, ev, true);
    G.events.push(Object.assign(ev, { text: `${t} signs ${f.name} to a minimum deal to get back to 14` }));
  }
}
async function leagueWeek(from, to, progress) {
  const rnd = rngf(hashStr(G.seed + from)), offers = [], moved = new Set();
  E.TEAMS.forEach(t => aiFixRoster(t, to));   // teams that start the run over 15 (or short) get legal before anyone calls
  const pool = D.players.filter(p => !p.dead && p.sal > 0 && (p.tc || 0) > 0 && !(p.elig && p.elig > to));
  const targets = pool.filter(p => p.team !== G.team && rnd() < weekChance(p, from, to)).sort(() => rnd() - .5).slice(0, 8);
  for (const p of targets) {
    if (p.dead || moved.has(p.name) || p.team === G.team) continue;
    progress(`around the league, calls about ${p.name}…`); await new Promise(r => setTimeout(r, 0));
    for (const b of buyersFor(p)) {
      const T = D.teams[b], seller = p.team;
      const d = E.findDeals(b, p, T.stance === 'Buy' && T.buy_level === 'firsts').find(x => E.okFor(x.r, b) && E.okFor(x.r, seller));
      if (!d) continue;
      const st = E.clone(d.st); st.date = to; st.cashTo = {}; const res = E.evaluate(st);
      if (!legalAll(st, res) || !E.okFor(res, b) || !E.okFor(res, seller)) continue;
      applyTrade(st, true);
      G.events.push({ kind: 'trade', ai: true, st, date: to, text: describeTrade(st, res) });
      st.teams.forEach(t => aiFixRoster(t, to));
      Object.keys(st.sel).filter(k => k[0] === 'p').forEach(k => moved.add(k.split('~')[1]));
      break;
    }
  }
  // offers for your players
  const mine = pool.filter(p => p.team === G.team && rnd() < Math.min(.6, 4 * weekChance(p, from, to))).slice(0, 3);
  for (const p of mine) {
    progress(`teams calling about ${p.name}…`); await new Promise(r => setTimeout(r, 0));
    for (const b of buyersFor(p)) {
      const T = D.teams[b], d = E.findDeals(b, p, T.stance === 'Buy' && T.buy_level === 'firsts', true).find(x => E.okFor(x.r, b));
      if (!d) continue;
      const st = E.clone(d.st); st.date = to; st.cashTo = {}; offers.push({ from: b, player: p.name, st }); break;
    }
    if (offers.length >= 2) break;
  }
  return offers;
}

// ---------- grading: by your team's goal, only for what YOU did ----------
function sims() {
  const k = JSON.stringify([DA, DI]); if (simCache.k === k) return simCache.v;
  const t = G.team, a = E.simulate(DA, NSIM)[t], i = E.simulate(DI, NSIM)[t];
  simCache = { k, v: { all: a, ai: i } }; return simCache.v;
}
function runScore() {
  const g = E.GW[T0.stance] || E.GW.Hold, S = sims(), a = S.all, i = S.ai;
  let sur = 0, pkv = 0, mon = 0;
  G.events.filter(e => e.mine).forEach(e => { sur += e.mine.sur; pkv += e.mine.pkv; mon += e.mine.mon });
  const dT = (a.title1 - i.title1) * 100, d6 = (a.top6_1 - i.top6_1) * 100;
  const parts = [['Title odds', g.title * dT, `${pc(i.title1)} → ${pc(a.title1)}`], ['Top 6 seed odds', g.top6 * d6, `${Math.round(i.top6_1 * 100)}% → ${Math.round(a.top6_1 * 100)}%`],
    ['Contracts (worth minus pay)', g.sur * sur / E.FIRST_M, sm(sur)], ['Draft picks', g.pick * pkv, fu(pkv) + ' firsts'], ['Money (tax and cash)', g.money * mon / E.FIRST_M, sm(mon)]];
  const total = parts.reduce((x, y) => x + y[1], 0);
  return { total, parts, grade: letter(total), wins0: i.m1, wins1: a.m1, league: (i.title1 - a.title0) * 100, start: a.title0 };
}
function letter(v) { return v >= 1.5 ? 'A+' : v >= 1 ? 'A' : v >= .6 ? 'A−' : v >= .35 ? 'B+' : v >= .15 ? 'B' : v >= .05 ? 'B−' : v > -.05 ? 'C' : v >= -.25 ? 'D' : 'F' }
const GOAL = { Buy: 'win now: title odds count most, and future value only matters as the price', Hold: 'stay flexible: title odds and future value both count', Sell: 'build for later: picks, good contracts and money count, title odds don\'t' };
const mineOf = r => ({ sur: r.sur, pkv: r.pkv, mon: (r.taxB - r.taxA) + r.cash });

// ---------- other teams' answers ----------
function reason(r, t) {
  const T = D.teams[t], worst = [...r.gain.parts].sort((a, b) => a[1] - b[1])[0];
  const why = { Buy: 'they are trying to win now', Hold: 'they are holding: they want value back', Sell: 'they are selling, so they want picks and good contracts, not win-now salary' }[T.stance] || '';
  return `${t} says no: ${why}. Biggest problem for them: ${worst[0].toLowerCase()} (${worst[2]}). They come out ${fu(r.gain.total)} firsts.`;
}
function counter(st) {   // smallest add from your picks that gets every other team to yes (fixes the team furthest short first)
  const me = G.team; let cur = E.clone(st); const adds = [];
  for (let round = 0; round < 3; round++) {
    const res = E.evaluate(cur), short = cur.teams.filter(t => t !== me && !E.okFor(res, t)).sort((a, b) => res[a].gain.total - res[b].gain.total);
    if (!short.length) return adds.length ? { st: cur, r: res, add: adds.join(' and ') } : null;
    if (round === 2) return null;
    const t = short[0], picks = (D.picks[me] || []).filter(p => !p.frozen && !cur.sel[E.key('k', p.id)]).sort((a, b) => a.value - b.value);
    let got = null;
    for (const p of picks) { const s2 = E.clone(cur); s2.sel[E.key('k', p.id)] = 1; if (s2.teams.length > 2) s2.dest[E.key('k', p.id)] = t; const r2 = E.evaluate(s2); if (legalAll(s2, r2) && E.okFor(r2, t)) { got = { s2, p }; break } }
    if (!got) return null;
    cur = got.s2; adds.push(`your ${got.p.label.split(' ·')[0]}${cur.teams.length > 2 ? ` to ${t}` : ''}`);
  }
  return null;
}

// ---------- screens ----------
async function start(t) {
  let locked = false;
  try { const txt = await (await fetch('trade_data.js', { cache: 'no-store' })).text(); localStorage.setItem(SNAP, txt.slice(txt.indexOf('=') + 1).trim().replace(/;$/, '')); locked = true } catch (e) { }
  G = { team: t, began: D.asof, date: D.asof, seed: String(Date.now()), events: [], offers: [], done: false, locked }; save(); location.reload();
}
function pickScreen() {
  const opts = E.TEAMS.map(t => { const T = D.teams[t]; return `<option value="${t}">${t} · ${esc(NM[t])} (${T.w}-${T.l}, ${T.stance.toLowerCase()})</option>` }).join('');
  $('#gm').innerHTML = `<section class="card"><div class="ch"><h2>Pick your team</h2></div><div class="cb">
<p class="note" style="margin-top:0">You take over one team on ${fmtD(D.asof)} with real rosters, contracts, picks and cap rules, locked in as of today so later data can't change your run. Trade, sign and waive, then advance the calendar a week at a time to the deadline (${fmtD(D.deadline)}). The other 29 teams make their own deals as the weeks go by. Every move is final, and you're graded on your team's own goal.</p>
<div class="filters"><select class="jump" id="gm-t" aria-label="Team">${opts}</select><button class="btn pri" type="button" id="gm-go">Take over</button></div></div></section>`;
  $('#gm-go').onclick = () => { $('#gm-go').disabled = true; start($('#gm-t').value) };
}
function report() {
  const t = G.team, T = D.teams[t], tp = (T.tpe || []).filter(x => x.amount > 0.5), left = Math.max(0, days(G.date, DEADLINE));
  return `<section class="card"><div class="ch"><h2>${esc(NM[t])}</h2>${window.GM_PUBLIC ? '' : `<a class="note" href="teams/${t}.html" style="color:var(--accent)">Full DSCO console (today's data)</a>`}</div><div class="cb">
<div class="feed">
<div class="fi"><span class="dt">Date</span><span><b>${fmtD(G.date)}</b> · ${left ? `${left} days to the deadline (${fmtD(DEADLINE)})` : 'deadline passed: no more trades'}. Data locked as of ${fmtD(G.began)}${G.locked ? '' : ' (this browser could not save a copy, so a refresh may change it)'}.</span></div>
<div class="fi"><span class="dt">Record</span><span>${T0.w}-${T0.l} when you took over, net ${f1(T0.net)} per 100 (looks say ${f1(T0.xnet)}). Projected ${T0.wins} wins then.</span></div>
<div class="fi"><span class="dt">Goal</span><span><b>${T0.stance}</b>: ${GOAL[T0.stance]}.</span></div>
<div class="fi"><span class="dt">Weak spots</span><span>${T0.needs.map(n => `${esc(n.need)} (${n.rank}${[11, 12, 13].includes(n.rank % 100) ? 'th' : ['th', 'st', 'nd', 'rd'][n.rank % 10] || 'th'})`).join(', ')}</span></div>
<div class="fi"><span class="dt">Cap</span><span>Payroll ${m1(T.pay)}, <b>${E.status(T.pay)}</b>. Tax ${m1(D.tax)}, aprons ${m1(D.a1)} and ${m1(D.a2)}.${T.hard_cap ? ` Hard capped at ${m1(T.hard_cap)}.` : ''} Roster ${T.roster} of 15.</span></div>
<div class="fi"><span class="dt">Tools</span><span>${tp.length ? tp.map(x => `${m1(x.amount)} trade exception (${esc(x.from)})`).join('; ') + '.' : 'No usable trade exceptions.'} ${T.mle && T.mle.available > 0.5 ? `${esc(T.mle.type)}: ${m1(T.mle.available)} left.` : 'No mid-level left.'} ${T.bae > 0.5 ? `Bi-annual: ${m1(T.bae)}.` : ''} Cash left to send: ${m1(Math.max(0, D.cash_limit - cashUsed(t)))}. Firsts: ${Object.entries(T.firsts).filter(([y, n]) => n > 0).map(([y, n]) => n > 1 ? `${y} (${n})` : y).join(', ') || 'none'}.</span></div>
</div></div></section>`;
}
function scoreCard(sc) {
  const col = sc.total >= .05 ? 'var(--good)' : sc.total > -.05 ? 'var(--fg)' : 'var(--bad)', n = G.events.filter(e => !e.ai && e.kind !== 'week').length;
  return `<section class="card"><div class="ch"><h2>${G.done ? 'Final grade' : 'Your grade so far'}</h2><span class="note">graded on your goal: ${T0.stance.toLowerCase()}</span></div><div class="cb">
<div style="display:flex;gap:18px;align-items:center;flex-wrap:wrap"><div style="font:700 44px/1 var(--sans);color:${col}">${sc.grade}</div>
<div><div><b>${fu(sc.total)}</b> firsts of value, by what ${G.team} is trying to do</div><div class="note">Projected wins ${sc.wins0} → ${sc.wins1} from your ${n} move${n === 1 ? '' : 's'}</div></div></div>
<div class="tw" style="margin-top:10px"><table><thead><tr><th style="text-align:left">Part</th><th>Without your moves → with</th><th>Counts as</th></tr></thead><tbody>
${sc.parts.map(p => `<tr><td style="text-align:left">${p[0]}</td><td>${p[2]}</td><td>${fu(p[1])}</td></tr>`).join('')}</tbody></table></div>
<p class="note">Title odds were ${pc(sc.start)} when you took over. Other teams' deals moved them ${sc.league >= 0 ? 'up' : 'down'} ${Math.abs(sc.league).toFixed(1)} points; that isn't graded, only what you did. C means you stood pat or broke even; B− +0.05, B +0.15, B+ +0.35, A− +0.6, A +1, A+ +1.5 firsts. ${NSIM.toLocaleString()} season simulations, same random draws every time.</p></div></section>`;
}
function logCard() {
  const mine = G.events.filter(e => !e.ai && e.kind !== 'week'), league = G.events.filter(e => e.ai).slice().reverse();
  return (mine.length ? `<section class="card"><div class="ch"><h2>Your moves</h2></div><div class="cb"><div class="feed">${mine.map(m => `<div class="fi"><span class="dt">${fmtD(m.date)}</span><span>${esc(m.text)}<br><span class="note">${esc(m.note)}</span></span></div>`).join('')}</div></div></section>` : '') +
    (league.length ? `<section class="card"><div class="ch"><h2>Around the league</h2><span class="note">${(n => `${n} trade${n === 1 ? '' : 's'}`)(league.filter(m => m.kind === 'trade').length)}, ${(n => `${n} signing${n === 1 ? '' : 's'} and waiver${n === 1 ? '' : 's'}`)(league.filter(m => m.kind !== 'trade').length)} by other teams</span></div><div class="cb"><div class="feed" style="max-height:320px;overflow:auto">${league.map(m => `<div class="fi"><span class="dt">${fmtD(m.date)}</span><span>${esc(m.text)}</span></div>`).join('')}</div></div></section>` : '');
}
function offersCard() {
  if (!G.offers || !G.offers.length) return '';
  const rows = G.offers.map((o, i) => {
    let res; try { res = E.evaluate(o.st) } catch (e) { return '' }
    if (!legalAll(o.st, res)) return '';
    const s = res[G.team].s, get = s.inP.map(p => `${p.name} (${m1(p.sal)})`).concat(s.pkIn.map(e => e.label.split(' (')[0])).join(' + ') || 'cap relief';
    return `<div class="sug"><span><b>${o.from}</b> wants ${esc(o.player)} and offers ${esc(get)}. By your goal you come out <b style="color:${res[G.team].gain.total >= 0 ? 'var(--good)' : 'var(--bad)'}">${fu(res[G.team].gain.total)}</b> firsts.</span><span><button class="btn pri" type="button" data-oa="${i}">Accept</button> <button class="btn" type="button" data-od="${i}">Decline</button></span></div>` }).join('');
  return rows ? `<section class="card"><div class="ch"><h2>Offers on your desk</h2><span class="note">gone when you advance the week</span></div><div class="cb"><div class="sugs">${rows}</div></div></section>` : '';
}
function wireOffers() {
  document.querySelectorAll('#gm [data-oa]').forEach(b => b.onclick = () => { const o = G.offers[+b.dataset.oa]; if (!confirmBox(`Accept ${o.from}'s offer for ${o.player}? Moves are final.`)) return; G.offers.splice(+b.dataset.oa, 1); commitTrade(o.st, `Accepted ${o.from}'s offer.`) });
  document.querySelectorAll('#gm [data-od]').forEach(b => b.onclick = () => { G.offers.splice(+b.dataset.od, 1); save(); render(true) });
}

// trade desk
function assetRows(t, label) {
  const st = desk, ps = (E.PL[t] || []), ks = (D.picks[t] || []), three = st.teams.length > 2;
  const dsel = k => three && st.sel[k] ? `<select class="jump" data-dest="${esc(k)}" style="margin-top:4px">${st.teams.filter(x => x !== t).map(x => `<option value="${x}"${(st.dest[k] || st.teams.find(y => y !== t)) === x ? ' selected' : ''}>goes to ${x}</option>`).join('')}</select>` : '';
  const row = (k, lab, sub, dis, extra) => `<div class="fi" style="opacity:${dis ? .5 : 1}"><span class="dt"><input type="checkbox" data-k="${esc(k)}"${st.sel[k] ? ' checked' : ''}${dis ? ' disabled' : ''} aria-label="Select"></span><span>${lab}<br><span class="note">${sub}</span>${dsel(k)}${extra || ''}</span></div>`;
  const pickExtra = q => { const k = E.key('k', q.id); if (!st.sel[k] || !q.clean) return '';
    return `<div style="margin-top:4px;display:flex;gap:6px;flex-wrap:wrap"><select class="jump" data-prot="${esc(k)}"${st.swap[k] ? ' disabled' : ''}>${E.PROT.map(n => `<option value="${n}"${(st.prot[k] || 0) === n ? ' selected' : ''}>${n ? `top ${n} protected` : 'unprotected'}</option>`).join('')}</select>
<select class="jump" data-swap="${esc(k)}"${st.prot[k] ? ' disabled' : ''}><option value="">send the pick</option><option value="best"${st.swap[k] === 'best' ? ' selected' : ''}>swap instead: they get the better of the two</option><option value="worst"${st.swap[k] === 'worst' ? ' selected' : ''}>swap: they get the worse</option></select></div>` };
  const cashTo = three && (st.cash[t] || 0) > 0 ? `<select class="jump" data-cto="${t}">${['', ...st.teams.filter(x => x !== t)].map(x => `<option value="${x}"${(st.cashTo[t] || '') === x ? ' selected' : ''}>${x ? 'to ' + x : 'cash goes to…'}</option>`).join('')}</select>` : '';
  return `<h3 class="bh" style="margin:6px 0">${label}</h3>
<div class="filters" style="margin-bottom:6px"><label class="note">Cash ($M) <input type="number" min="0" step="0.5" max="${Math.max(0, D.cash_limit - cashUsed(t)).toFixed(2)}" value="${st.cash[t] || 0}" data-cash="${t}" style="width:70px"></label>${cashTo}</div>
<div class="feed" style="max-height:360px;overflow:auto">` +
    ps.map(p => { const k = E.key('p', t + '~' + p.name), lock = p.elig && p.elig > st.date; return row(k, `<b>${esc(p.name)}</b> ${m1(p.sal)}${p.years > 1 ? ` · ${p.years} yrs` : ''}`, `impact ${f1(p.imp)} · ${p.mpg} mpg · worth ${sm(p.surplus)} over the deal${lock ? ` · can't be traded until ${fmtD(p.elig)}` : ''}`, lock) }).join('') +
    ks.map(q => row(E.key('k', q.id), esc(q.label), `worth ${q.value.toFixed(2)} firsts${q.frozen ? ' · frozen' : ''}`, q.frozen, pickExtra(q))).join('') + '</div>';
}
function deskCard() {
  if (!desk) return '';
  desk.date = G.date;
  const me = G.team, others = desk.teams.filter(t => t !== me), res = E.evaluate(desk), r = res[me], any = Object.keys(desk.sel).length || Object.values(desk.cash).some(v => v > 0);
  const tpes = (D.teams[me].tpe || []).map((x, i) => [x, i]).filter(([x]) => x.amount > 0.5);
  const rules = [...desk.teams.flatMap(t => res[t].R.map(x => [t, x])).filter(([, x]) => x.kind !== 'info' || /exception|absorb|conveys|Swap/.test(x.txt)), ...extraRules(desk, res).map(([t, txt]) => [t, { kind: 'bad', txt }])];
  const legal = legalAll(desk, res);
  return `<section class="card"><div class="ch"><h2>Trade desk: ${desk.teams.join(', ')}</h2><span>${desk.teams.length < 3 ? `<select class="jump" id="gm-add3"><option value="">Add a third team…</option>${E.TEAMS.filter(t => !desk.teams.includes(t)).map(t => `<option value="${t}">${t}</option>`).join('')}</select>` : '<button class="btn" type="button" id="gm-drop3">Back to two teams</button>'} <button class="btn" type="button" id="gm-close">Close</button></span></div><div class="cb">
<div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(250px,1fr));gap:12px">${desk.teams.map(t => `<div>${assetRows(t, t === me ? 'You send' : `${t} sends`)}</div>`).join('')}</div>
${tpes.length ? `<div class="filters" style="margin-top:8px"><label class="note">Take a player into a trade exception: <select class="jump" id="gm-tpe"><option value="-1">Don't use one</option>${tpes.map(([x, i]) => `<option value="${i}"${desk.tpe[me] === i ? ' selected' : ''}>${m1(x.amount)} (${esc(x.from)})</option>`).join('')}</select></label></div>` : ''}
${any ? `<div style="margin-top:10px"><b>Rules:</b> ${legal ? '<span style="color:var(--good)">legal for every team</span>' : '<span style="color:var(--bad)">not legal yet</span>'}
${rules.length ? `<ul style="margin:6px 0 0;padding-left:18px">${rules.map(([t, x]) => `<li style="color:${x.kind === 'bad' ? 'var(--bad)' : x.kind === 'warn' ? 'var(--warn)' : 'inherit'}">${t ? t + ': ' : ''}${x.txt}</li>`).join('')}</ul>` : ''}
<p style="margin:8px 0 0">Your side, by your goal: <b style="color:${r.gain.total >= 0 ? 'var(--good)' : 'var(--bad)'}">${fu(r.gain.total)} firsts</b> <span class="note">(${r.gain.parts.filter(p => Math.abs(p[1]) >= .005).map(p => `${p[0].toLowerCase()} ${fu(p[1])}`).join(', ') || 'nothing yet'})</span>. ${others.join(' and ')} answer${others.length > 1 ? '' : 's'} when you offer.</p>
<div class="filters" style="margin-top:8px"><button class="btn pri" type="button" id="gm-offer"${legal ? '' : ' disabled'}>Offer this trade</button></div></div>` : '<p class="note">Tick what each side sends.</p>'}
<div id="gm-answer"></div></div></section>`;
}
function wireDesk() {
  if (!desk) return;
  const re = () => render(true);
  $('#gm-close').onclick = () => { desk = null; render(true) };
  const a3 = $('#gm-add3'); if (a3) a3.onchange = () => { if (a3.value) { desk.teams.push(a3.value); re() } };
  const d3 = $('#gm-drop3'); if (d3) d3.onclick = () => { const t = desk.teams.pop(); Object.keys(desk.sel).forEach(k => { if (k.startsWith('p:' + t + '~') || (k[0] === 'k' && E.PK[k.slice(2)].owner === t)) delete desk.sel[k] }); desk.dest = {}; desk.cashTo = {}; delete desk.cash[t]; re() };
  document.querySelectorAll('#gm [data-k]').forEach(c => c.onchange = () => { const k = c.dataset.k; if (c.checked) desk.sel[k] = 1; else { delete desk.sel[k]; delete desk.prot[k]; delete desk.swap[k]; delete desk.dest[k] } re() });
  document.querySelectorAll('#gm [data-dest]').forEach(s => s.onchange = () => { desk.dest[s.dataset.dest] = s.value; re() });
  document.querySelectorAll('#gm [data-prot]').forEach(s => s.onchange = () => { const v = +s.value; if (v) desk.prot[s.dataset.prot] = v; else delete desk.prot[s.dataset.prot]; re() });
  document.querySelectorAll('#gm [data-swap]').forEach(s => s.onchange = () => { if (s.value) desk.swap[s.dataset.swap] = s.value; else delete desk.swap[s.dataset.swap]; re() });
  document.querySelectorAll('#gm [data-cash]').forEach(s => s.onchange = () => { const v = Math.max(0, +s.value || 0); if (v) desk.cash[s.dataset.cash] = v; else delete desk.cash[s.dataset.cash]; re() });
  document.querySelectorAll('#gm [data-cto]').forEach(s => s.onchange = () => { if (s.value) desk.cashTo[s.dataset.cto] = s.value; else delete desk.cashTo[s.dataset.cto]; re() });
  const tp = $('#gm-tpe'); if (tp) tp.onchange = () => { const v = +tp.value; if (v < 0) delete desk.tpe[G.team]; else desk.tpe[G.team] = v; re() };
  const of = $('#gm-offer'); if (of) of.onclick = () => offer(desk);
}
function commitTrade(st, how) {
  st = E.clone(st); st.date = G.date; st.cashTo = st.cashTo || {};
  const before = E.evaluate(st), me = G.team, others = st.teams.filter(t => t !== me);
  applyTrade(st, false);
  G.events.push({ kind: 'trade', st, date: G.date, text: describeTrade(st, before), note: `${how} On paper ${f1(before[me].dNet)} per 100 for you. ${others.map(t => `${t} ${fu(before[t].gain.total)}`).join(', ')}, you ${fu(before[me].gain.total)} (firsts, each by its own goal).`, mine: mineOf(before[me]) });
  desk = null; save(); render();
}
function offer(st) {
  const me = G.team, res = E.evaluate(st), others = st.teams.filter(t => t !== me), box = $('#gm-answer');
  const no = others.filter(t => !E.okFor(res, t));
  if (!no.length) { commitTrade(st, `${others.join(' and ')} said yes.`); return }
  const far = no.filter(t => res[t].gain.total < -E.CLOSE);
  if (!far.length) {
    const c = counter(st);
    if (c) {
      box.innerHTML = `<div style="margin-top:10px;padding:10px;border:1px solid var(--line);border-radius:6px"><b>${no.join(' and ')} counter${no.length > 1 ? '' : 's'}:</b> "Add ${esc(c.add)} and we have a deal." With it: ${others.map(t => `${t} ${fu(c.r[t].gain.total)}`).join(', ')}, you ${fu(c.r[me].gain.total)} firsts by your goal.
<div class="filters" style="margin-top:8px"><button class="btn pri" type="button" id="gm-acc">Accept the counter</button><button class="btn" type="button" id="gm-dec">Keep working</button></div></div>`;
      $('#gm-acc').onclick = () => commitTrade(c.st, `${no.join(' and ')} countered (add ${c.add}) and you accepted.`);
      $('#gm-dec').onclick = () => { box.innerHTML = '' };
      return;
    }
    box.innerHTML = `<p style="margin-top:10px;color:var(--warn)">${no.join(' and ')} ${no.length > 1 ? 'are' : 'is'} close but no pick from your side gets it done. Try adding a player or a better pick.</p>`;
    return;
  }
  box.innerHTML = far.map(t => `<p style="margin-top:10px;color:var(--bad)">${reason(res[t], t)}</p>`).join('');
}

// shop for a player
function shopCard() {
  const me = G.team, all = D.players.filter(p => !p.dead && p.sal > 0 && p.team !== me).sort((a, b) => (b.tc || 0) - (a.tc || 0));
  return `<section class="card"><div class="ch"><h2>Shop for a player</h2><span class="note">packages from your roster the other team would say yes to</span></div><div class="cb">
<div class="filters"><input id="gm-q" list="gm-list" placeholder="Type a player (most likely to be traded first)" style="min-width:240px"><datalist id="gm-list">${all.map(p => `<option value="${esc(p.name)} (${p.team})">`).join('')}</datalist>
<label class="note"><input type="checkbox" id="gm-f"${T0.stance === 'Buy' && T0.buy_level === 'firsts' ? ' checked' : ''}> Allow firsts</label><button class="btn" type="button" id="gm-shop">Find packages</button>
<span class="note">or</span><select class="jump" id="gm-p" aria-label="Open a blank trade with"><option value="">Open a trade with…</option>${E.TEAMS.filter(t => t !== me).map(t => `<option value="${t}">${t} · ${esc(NM[t])} (${D.teams[t].stance.toLowerCase()})</option>`).join('')}</select></div><div id="gm-shopout"></div></div></section>`;
}
function wireShop() {
  const me = G.team;
  $('#gm-p').onchange = e => { if (e.target.value) { desk = blankSt(me, e.target.value); render(); $('#gm-desk').scrollIntoView({ behavior: 'smooth' }) } };
  $('#gm-shop').onclick = () => {
    const m = $('#gm-q').value.match(/^(.*) \(([A-Z]{3})\)$/), out = $('#gm-shopout'), tgt = m && E.findP(m[2], m[1]);
    if (!tgt) { out.innerHTML = '<p class="note">Pick a player from the list.</p>'; return }
    out.innerHTML = '<p class="note">Searching…</p>';
    setTimeout(() => {
      const ds = E.findDeals(me, tgt, $('#gm-f').checked).filter(d => d.st.date <= G.date && legalAll(d.st, d.r));
      if (!ds.length) { out.innerHTML = `<p class="note">No legal package gets ${tgt.team} to a yes${$('#gm-f').checked ? '' : ' without firsts (try allowing them)'}. ${tgt.elig && tgt.elig > G.date ? `He can't be traded until ${fmtD(tgt.elig)}. ` : ''}You can still build one by hand.</p>`; return }
      out.innerHTML = '<div class="sugs">' + ds.map((d, i) => { const s = d.r[me].s; const send = s.outP.map(p => `${p.name} (${m1(p.sal)})`).concat(s.pkOut.map(e => e.label.split(' (')[0])).join(' + ') || 'nothing (into your trade exception)';
        return `<div class="sug"><span><b>Option ${i + 1}:</b> ${esc(send)}. ${tgt.team} ${fu(d.r[tgt.team].gain.total)}, you ${fu(d.r[me].gain.total)} firsts by your goal.</span><button class="btn" type="button" data-o="${i}">Put on the desk</button></div>` }).join('') + '</div>';
      out.querySelectorAll('[data-o]').forEach(b => b.onclick = () => { desk = Object.assign(blankSt(me, tgt.team), E.clone(ds[+b.dataset.o].st)); desk.cashTo = desk.cashTo || {}; render(); $('#gm-desk').scrollIntoView({ behavior: 'smooth' }) });
    }, 20);
  };
}

// roster and free agents
let signing = null;
function rosterCard() {
  const me = G.team, T = D.teams[me], ps = (E.PL[me] || []).slice().sort((a, b) => b.mpg - a.mpg);
  const fa = D.fa.filter(f => !f.signed).slice(0, 15);
  let form = '';
  if (signing) {
    const f = D.fa.find(x => x.name === signing.name), ways = signWays(me, f), c = signCheck(me, f, signing.how, signing.salary);
    form = `<div style="margin:10px 0;padding:10px;border:1px solid var(--line);border-radius:6px"><b>Offer to ${esc(f.name)}</b> <span class="note">(he wants ${f.ask > f.full + .01 ? m1(f.ask) + ' a year' : 'the minimum'})</span>
<div class="filters" style="margin-top:6px"><select class="jump" id="gm-how">${ways.map(([k, l]) => `<option value="${k}"${signing.how === k ? ' selected' : ''}>${esc(l)}</option>`).join('')}</select>
<label class="note">Salary ($M a year) <input type="number" id="gm-sal" step="0.1" min="0" value="${signing.salary}" style="width:80px"${signing.how === 'min' ? ' disabled' : ''}></label>
<label class="note">Years <select class="jump" id="gm-yrs">${[1, 2, 3, 4].filter(y => (signing.how !== 'min' && signing.how !== 'bae') || y <= 2).map(y => `<option${signing.years === y ? ' selected' : ''}>${y}</option>`).join('')}</select></label>
<button class="btn pri" type="button" id="gm-sgo"${c.R.length ? ' disabled' : ''}>Make the offer</button><button class="btn" type="button" id="gm-sx">Cancel</button></div>
<p class="note" style="margin:6px 0 0">Counts ${m1(c.hit)} on this season's cap (prorated). Payroll after: ${m1(c.after)}.${c.hard && !(T.hard_cap && T.hard_cap <= c.hard) ? ` Hard caps you at ${m1(c.hard)} for the season.` : ''}</p>
${c.R.length ? `<ul style="margin:6px 0 0;padding-left:18px;color:var(--bad)">${c.R.map(x => `<li>${esc(x)}</li>`).join('')}</ul>` : ''}<div id="gm-smsg"></div></div>`;
  }
  return `<section class="card"><div class="ch"><h2>Roster and free agents</h2><span class="note">${T.roster} of 15 · payroll ${m1(T.pay)} · ${E.status(T.pay)}</span></div><div class="cb">
<div class="tw"><table><thead><tr><th style="text-align:left">Player</th><th>Salary</th><th>Impact</th><th>MPG</th><th></th></tr></thead><tbody>
${ps.map(p => `<tr><td style="text-align:left">${esc(p.name)}</td><td>${m1(p.sal)}</td><td>${f1(p.imp)}</td><td>${p.mpg}</td><td><button class="btn" type="button" data-w="${esc(p.name)}">Waive</button></td></tr>`).join('')}</tbody></table></div>
<h3 class="bh" style="margin:12px 0 6px">Free agents</h3>${form}
<div class="tw"><table><thead><tr><th style="text-align:left">Player</th><th>Age</th><th>Asks</th><th>Impact</th><th></th></tr></thead><tbody>
${fa.map(f => `<tr><td style="text-align:left">${esc(f.name)}${f.rated ? '' : ' <span class="note">(no NBA rating)</span>'}</td><td>${f.age ?? ''}</td><td>${f.ask > f.full + .01 ? m1(f.ask) : 'minimum'}</td><td>${f1(f.imp)}</td><td><button class="btn" type="button" data-s="${esc(f.name)}"${T.roster >= 15 ? ' disabled title="Roster is full"' : ''}>Offer</button></td></tr>`).join('')}</tbody></table></div>
<p class="note">Free agents ask the minimum plus about $4M per point of impact above +0.25 (still unsigned in December means the market didn't pay more). Waived players stay on your cap. New signings play ${SIGN_MPG} minutes a night and can't be traded for 90 days.</p><div id="gm-rmsg"></div></div></section>`;
}
function wireRoster() {
  const me = G.team, T = D.teams[me];
  document.querySelectorAll('#gm [data-w]').forEach(b => b.onclick = () => {
    const p = E.findP(me, b.dataset.w), w = waiveInfo(p);
    if (!confirmBox(`Waive ${p.name}? His ${m1(p.sal)} stays on your cap, and you lose ${f1(-w.dNet)} per 100 of play. Moves are final.`)) return;
    applyWaive(me, p.name);
    G.events.push({ kind: 'waive', name: p.name, date: G.date, text: `Waived ${p.name} (${m1(p.sal)} stays on the cap).`, note: `${f1(w.dNet)} per 100 on paper. Contract value ${sm(w.sur)}: you still pay him and get nothing back.`, mine: { sur: w.sur, pkv: 0, mon: 0 } });
    save(); render(true);
  });
  document.querySelectorAll('#gm [data-s]').forEach(b => b.onclick = () => { const f = D.fa.find(x => x.name === b.dataset.s); const ways = signWays(me, f); const how = f.ask > f.full + .01 ? (ways.find(w => w[0] !== 'min') || ways[0])[0] : 'min'; signing = { name: f.name, how, salary: how === 'min' ? f.full : f.ask, years: 1 }; render(true) });
  if (!signing) return;
  const f = D.fa.find(x => x.name === signing.name);
  $('#gm-how').onchange = e => { signing.how = e.target.value; if (signing.how === 'min') { signing.salary = f.full; signing.years = Math.min(signing.years, 2) } else if (signing.salary < f.ask) signing.salary = f.ask; if (signing.how === 'bae') signing.years = Math.min(signing.years, 2); render(true) };
  $('#gm-sal').onchange = e => { signing.salary = Math.max(0, +e.target.value || 0); render(true) };
  $('#gm-yrs').onchange = e => { signing.years = +e.target.value; render(true) };
  $('#gm-sx').onclick = () => { signing = null; render(true) };
  $('#gm-sgo').onclick = () => {
    if (signing.how !== 'min' && signing.salary < f.ask - 1e-9) { $('#gm-smsg').innerHTML = `<p style="color:var(--bad)">${esc(f.name)} turns it down: he wants ${m1(f.ask)} a year.</p>`; return }
    if (signing.how === 'min' && f.ask > f.full + .01) { $('#gm-smsg').innerHTML = `<p style="color:var(--bad)">${esc(f.name)} turns down the minimum: he wants ${m1(f.ask)} a year.</p>`; return }
    if (!confirmBox(`Sign ${f.name}: ${m1(signing.salary)} a year for ${signing.years} year${signing.years > 1 ? 's' : ''}? Moves are final.`)) return;
    const taxB = E.tax(T.pay - D.tax, false), ev = { kind: 'sign', name: f.name, how: signing.how, salary: signing.salary, years: signing.years, date: G.date };
    const mleType = (T.mle || {}).type, { p, c } = applySign(me, ev), taxA = E.tax(T.pay - D.tax, false);
    const via = { min: 'a minimum deal', mle: `the ${mleType}`, bae: 'the bi-annual exception', room: 'cap room' }[signing.how];
    ev.text = `Signed ${f.name} with ${via}: ${m1(signing.salary)} a year, ${signing.years} year${signing.years > 1 ? 's' : ''} (${m1(c.hit)} on this season's cap).`;
    ev.note = `${f1(f.imp * E.share(p))} per 100 on paper${taxA > taxB ? `, adds ${m1(taxA - taxB)} of luxury tax` : ''}${p.surplus < -0.05 ? `, paid ${sm(-p.surplus)} more than he asked` : ''}${c.hard && T.hard_cap === c.hard ? `. Hard capped at ${m1(c.hard)}` : ''}.`;
    ev.mine = { sur: p.surplus, pkv: 0, mon: taxB - taxA };
    G.events.push(ev); signing = null; save(); render(true);
  };
}
function confirmBox(msg) { return window.confirm(msg) }
function alertBox(msg) { const b = $('#gm-rmsg'); if (b) { b.innerHTML = `<p style="color:var(--bad)">${esc(msg)}</p>`; b.scrollIntoView({ behavior: 'smooth', block: 'center' }) } }

// ---------- the calendar ----------
async function advance(toDeadline) {
  document.querySelectorAll('#gm button').forEach(b => b.disabled = true);
  const msg = $('#gm-clock');
  do {
    const from = G.date, to = [addDays(from, 7), DEADLINE].sort()[0];
    const offers = await leagueWeek(from, to, s => { if (msg) msg.textContent = `${fmtD(to)}: ${s}` });
    G.date = to; D.asof = to; G.offers = toDeadline ? [] : offers;
    G.events.push({ kind: 'week', date: to });
    save();
  } while (toDeadline && G.date < DEADLINE);
  render();
}
function clockCard() {
  const left = Math.max(0, days(G.date, DEADLINE));
  return `<section class="card"><div class="cb" style="display:flex;gap:10px;align-items:center;flex-wrap:wrap"><b>${fmtD(G.date)}</b><span class="note">${left ? `${left} days to the deadline` : 'Deadline passed'}</span>
${left ? `<button class="btn pri" type="button" id="gm-week">Advance a week</button><button class="btn" type="button" id="gm-dl">Sim to the deadline</button>` : ''}
<button class="btn" type="button" id="gm-end">${left ? 'Finish now' : 'Finish: final grade'}</button><span class="note" id="gm-clock"></span></div></section>`;
}

// ---------- page ----------
function render(keepScroll) {
  const y = window.scrollY, sc = runScore();
  if (G.done) {
    $('#gm').innerHTML = `<section class="card"><div class="ch"><h2>Run over</h2></div><div class="cb"><p style="margin-top:0">You ran ${esc(NM[G.team])} from ${fmtD(G.began)} to ${fmtD(G.date)}. Goal: <b>${T0.stance}</b>, ${GOAL[T0.stance]}.</p></div></section>` + scoreCard(sc) + logCard() +
      `<div class="filters" style="margin-top:12px"><button class="btn pri" type="button" id="gm-new">New run</button></div>`;
    $('#gm-new').onclick = newRun; return;
  }
  const open = days(G.date, DEADLINE) > 0;
  $('#gm').innerHTML = `${clockCard()}<div class="two">${report()}${scoreCard(sc)}</div>${offersCard()}${open ? shopCard() + `<div id="gm-desk">${deskCard()}</div>` : ''}${rosterCard()}${logCard()}
<div class="filters" style="margin-top:12px"><button class="btn" type="button" id="gm-new">Quit and start over</button></div>`;
  if (open) { wireShop(); wireDesk() } wireRoster(); wireOffers();
  const wk = $('#gm-week'); if (wk) wk.onclick = () => advance(false);
  const dl = $('#gm-dl'); if (dl) dl.onclick = () => { if (confirmBox('Sim to the deadline? The league keeps making deals; you make no more trades.')) advance(true) };
  $('#gm-end').onclick = async () => {
    const ros = D.teams[G.team].roster;
    if (ros < 14 || ros > 15) { alertBox(`Roster is at ${ros}. Teams must carry 14 or 15 players: ${ros < 14 ? 'sign a free agent' : 'waive someone'} first.`); return }
    if (!confirmBox(open ? 'Finish now? The league keeps dealing until the deadline, then you get your final grade.' : 'Finish the run and get your final grade?')) return;
    if (open) await advance(true);
    G.done = true; save(); render();
  };
  $('#gm-new').onclick = () => { if (confirmBox('Quit this run? It will be lost.')) newRun() };
  if (keepScroll) window.scrollTo(0, y);
}
function newRun() { try { localStorage.removeItem(SKEY); localStorage.removeItem(SNAP) } catch (e) { } location.reload() }

// ---------- boot: replay the run on the locked data ----------
G = load();
if (!G || !D.teams[G.team]) { try { localStorage.removeItem(SNAP) } catch (e) { } pickScreen(); return }
T0 = JSON.parse(JSON.stringify(D.teams[G.team]));
G.offers = G.offers || [];
let ok = true;
for (const ev of G.events) {
  try {
    if (ev.kind === 'week') { D.asof = ev.date; continue }
    if (ev.kind === 'trade') applyTrade(ev.st, !!ev.ai);
    else if (ev.kind === 'waive') applyWaive(ev.team || G.team, ev.name, !!ev.ai);
    else if (ev.kind === 'sign') applySign(ev.team || G.team, ev, !!ev.ai);
  } catch (e) { ok = false; break }
}
D.asof = G.date;
if (!ok) {
  $('#gm').innerHTML = `<section class="card"><div class="cb"><p>This run couldn't be rebuilt (its saved data is missing or from an older version). Start a new run.</p><button class="btn pri" type="button" id="gm-new">New run</button></div></section>`;
  $('#gm-new').onclick = newRun; return;
}
render();
})();
