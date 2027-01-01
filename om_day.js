// GM mode v2 (12/3). Fix a team this season, on the trade machine's engine (window.TE from trade.js).
// Jacob's decisions: move by move, no undo; other teams answer like real GMs; graded by your team's own goal.
// v2: data locked at the start of a run (gm.html loads the saved copy), a game clock to the deadline with the other
// 29 teams trading among themselves and sending you offers, 3 team trades, cash, pick protections and swaps,
// and signings with the mid-level, bi-annual exception or cap room.
(function () {
const E = window.TE, D = E.D, NM = window.NAMES, $ = s => document.querySelector(s);
window.__gm = { get dailyCands() { return dailyCands }, get dIsDaily() { return dIsDaily }, get pickDaily() { return pickDaily }, get E() { return E }, get D() { return D }, get userBlock() { return userBlock }, get legalAll() { return legalAll }, get tierOf() { return tierOf }, get offer() { return offer }, get bestOffer() { return bestOffer }, get mcBots() { return mcBots }, get mcTree() { return mcTree }, get bestFive() { return bestFive }, get dRel() { return dRel }, get goodOffer() { return goodOffer }, get patOf() { return patOf }, get sideWorth() { return sideWorth }, get counterOpts() { return counterOpts }, get doCounter() { return doCounter }, get chance() { return chance }, get G() { return G }, get rngf() { return rngf }, get hashStr() { return hashStr }, get runScore() { return runScore }, get scoreOf() { return scoreOf }, get goalList() { return goalList }, get reportCard() { return reportCard }, get dailyPool() { return dailyPool }, get lineScore() { return lineScore }, get bestLine() { return bestLine }, get dailyLab() { return dailyLab }, get dScore() { return dScore }, get scoreLetter() { return scoreLetter }, get advance() { return advance }, setDesk: d => { desk = d } };   // test hook
if (/[?&]reset\b/.test(location.search)) { 0; history.replaceState(null, '', location.pathname) }   /* 12/6 Jacob: replay today's daily */
const PREBUILD = /[?&]prebuild\b/.test(location.search), PRACTICE = /[?&]practice\b/.test(location.search), DAILY = false, SKEY = PRACTICE ? 'dsco-gm-prac-v1' : DAILY ? 'dsco-gm-daily-v1' : 'dsco-gm-run-v2', SNAP = PRACTICE ? 'dsco-gm-psnap-v1' : DAILY ? 'dsco-gm-dsnap-v1' : 'dsco-gm-snap-v2', NSIM = 4000, SIGN_MPG = 12, DAY = 864e5;
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const m1 = v => '$' + v.toFixed(1) + 'M', sm = v => (v >= 0 ? '+' : '−') + '$' + Math.abs(v).toFixed(1) + 'M';
const fu = v => Math.abs(v) < .005 ? '0.00' : `${v > 0 ? '+' : '−'}${Math.abs(v).toFixed(2)}`, f1 = v => (v >= 0 ? '+' : '−') + Math.abs(v).toFixed(1);
const pc = v => (v * 100).toFixed(1) + '%';
const addDays = (d, n) => { const x = new Date(d + 'T12:00:00'); x.setDate(x.getDate() + n); return x.toISOString().slice(0, 10) };
const addMonths = (d, n) => { const [y, m, dd] = d.split('-').map(Number), t = new Date(Date.UTC(y, m - 1 + n, 1)), last = new Date(Date.UTC(t.getUTCFullYear(), t.getUTCMonth() + 1, 0)).getUTCDate(); t.setUTCDate(Math.min(dd, last)); return t.toISOString().slice(0, 10) };
// 12/15 CBA p. 266: a player acquired with an exception can't be combined for 2 calendar months; acquired by Dec 16, he's free from the day before the deadline
const aggUntil = d => { const a = addMonths(d, 2), e = addDays(D.deadline, -1); return d <= '2026-12-16' && e < a ? e : a };
const days = (a, b) => Math.round((new Date(b + 'T12:00:00') - new Date(a + 'T12:00:00')) / DAY);
const fmtD = d => new Date(d + 'T12:00:00').toLocaleDateString('en-US', { month: 'short', day: 'numeric' });
const blankSt = (a, b) => ({ teams: [a, b], sel: {}, dest: {}, cash: {}, cashTo: {}, tpe: {}, date: D.asof, rep: {}, prot: {}, swap: {} });
function rngf(seed) { return function () { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296 } }
const hashStr = s => { let h = 7; for (const c of s) h = Math.imul(h, 31) + c.charCodeAt(0) | 0; return h };

// ---------- run state: events are the save; the world is rebuilt by replaying them on the locked data ----------
let REPLAY = false, G = null, T0 = null, desk = null, DA = {}, DI = {}, simCache = {};
const START_DATE = D.asof, DEADLINE = D.deadline;
function save() { return; try { localStorage.setItem(SKEY, JSON.stringify(G, (k, v) => k === '_opts' || k === '_lc' ? undefined : v)) } catch (e) { } }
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
  // 12/5 Jacob got stuck at 12 players, hard capped with no room for a minimum deal. A hard cap holds even for minimums,
  // so block a trade of yours that leaves you short of 14 without room under the hard cap to sign back up
  if (!REPLAY && G && st.teams.includes(G.team) && res[G.team]) { const t = G.team, r = res[t], T = D.teams[t];
    const cap = Math.min(T.hard_cap || Infinity, r.R.some(x => x.tag === 'hard1') ? D.a1 : Infinity, r.R.some(x => x.tag === 'hard2') ? D.a2 : Infinity), xt = xa(T), need = Math.max(0, 14 - r.ros);
    if (need && cap < Infinity && r.after + xt + need * minHit() > cap + 1e-9) out.push([t, `leaves you at ${r.ros} players, hard capped at ${m1(cap)}. Payroll after is ${m1(r.after + xt)}, and ${need} minimum deal${need > 1 ? 's' : ''} to get back to 14 would take it to ${m1(r.after + xt + need * minHit())}. A hard cap holds even for minimum deals, so you'd be stuck. Send out more salary or take back more players.`]) }
  return out;
}
const minHit = () => Math.min(...D.fa.filter(f => !f.signed && f.ask <= f.full + .01).map(f => f.sal), 2);
const xa = T => (T && T.xa) || 0, apr = T => T.pay + xa(T);   // 12/11: T.pay = tax payroll (tax line, tax bill, cap room). apr = apron payroll (aprons, hard caps): it also counts unlikely bonuses
const gapTo = (T, line) => (line === D.tax || line === D.cap ? T.pay : apr(T)) - line;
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
    T.pay = r.after; T.roster = r.ros; T.status = E.status(r.after, xa(T));
    T.cash_out = (T.cash_out || 0) + (st.cash[t] || 0);
    r.s.pkOut.forEach(e => { if (e.p.rd === 1 && e.kind === 'pick') T.firsts[e.p.year] = (T.firsts[e.p.year] || 0) - 1 });
    r.s.pkIn.forEach(e => { if (e.p.rd === 1 && e.kind === 'pick') T.firsts[e.p.year] = (T.firsts[e.p.year] || 0) + 1 });
  });
  const destOf = k => { const [kind, id] = k.split(':'), o = kind === 'p' ? id.split('~')[0] : E.PK[id].owner; return st.teams.length === 2 ? st.teams.find(t => t !== o) : (st.dest[k] || st.teams.find(t => t !== o)) };
  Object.keys(st.sel).forEach(k => {
    const [kind, id] = k.split(':'), to = destOf(k);
    if (kind === 'p') { const p = E.findP(id.split('~')[0], id.split('~')[1]), kk = E.kickOf(p); if (kk) { p.sal = +(p.sal + kk.now).toFixed(3); if (p.next > 0 && kk.yrs) p.next = +(p.next + kk.later).toFixed(3); p.kick = null }   // trade kicker paid once
      p.team = to; p.hold = null; p.agg = res[to].after <= D.cap + 1e-9 ? null : aggUntil(st.date);   /* taken into cap room: no wait */ if (p.talk) { p.talk = 0; p.tc = Math.min(p.tc || 0, .1) } return }   // 12/5: the new team isn't shopping him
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
    D.picks[to].sort((a, b) => a.year - b.year || a.rd - b.rd);   // 12/5 Jacob: a pick you trade for slots in by year (1st before 2nd), not at the bottom
  });
  st.teams.forEach(t => bumpAll(t, res[t].dNet, ai));
  E.reindex();
  return res;
}
function waiveInfo(p) {
  const fut = (p.next > 0 ? p.next : p.sal) * Math.max(0, (p.years || 1) - 1), pay = D.left_frac * p.sal + fut;
  return { dNet: E.rotDelta(p.team, [], [p]), sur: -(p.surplus + pay) };
}
function applyWaive(t, name, ai) {
  const p = E.findP(t, name); if (!p) throw new Error('no player');
  const T = D.teams[t], w = waiveInfo(p);
  p.dead = true; T.roster -= 1; T.dead = (T.dead || 0) + p.sal; bumpAll(t, w.dNet, !!ai); E.reindex();
  return w;
}

// ---------- buyouts (12/4, Jacob: in-season CBA) ----------
// A buyout is a waiver where the player first gives back part of what he's owed so he can pick his next team. The give back
// lowers his cap hit; the rest stays as dead money. He becomes a free agent. Rules taught: teams over the 1st apron can't sign
// a bought out player who made more than the non-taxpayer mid-level, and a team can't bring back a player it just bought out.
// Give back (game rule, NOT backtested): older, bench and expiring players give back more, up to 20% of what's left.
const NT_MLE = () => Math.max(0, ...Object.values(D.teams).map(T => T.mle && /Non-Taxpayer/.test(T.mle.type || '') ? T.mle.available : 0)) || 15;
function buyoutInfo(p) {
  const w = waiveInfo(p), fut = (p.next > 0 ? p.next : p.sal) * Math.max(0, (p.years || 1) - 1), rem = D.left_frac * p.sal + fut;
  let sh = 0.03 + 0.02 * Math.max(0, Math.min(6, (p.age || 27) - 29)) + ((p.mpg || 0) < 15 ? 0.05 : 0) + ((p.years || 1) <= 1 ? 0.03 : 0);
  if ((p.age || 27) < 27 && (p.mpg || 0) >= 20) sh = 0.01;
  sh = Math.min(0.2, sh); const gb = +(sh * rem).toFixed(2), now = rem > 0 ? +(gb * D.left_frac * p.sal / rem).toFixed(2) : 0, later = rem > 0 && p.next > 0 ? +(gb * p.next / rem).toFixed(2) : 0;
  return Object.assign(w, { rem, gb, sh, capCut: Math.min(p.sal, now), nextCut: later, sur: w.sur + gb });
}
function applyBuyout(t, name, ai) {
  const p = E.findP(t, name); if (!p) throw new Error('no player');
  const T = D.teams[t], b = buyoutInfo(p), pre = p.sal, ref = D.fa.find(x => x.yos != null && x.yos === p.exp) || D.fa.find(x => x.yos >= 10) || D.fa[0];
  p.sal = +(p.sal - b.capCut).toFixed(3); if (p.next > 0) p.next = +(p.next - b.nextCut).toFixed(3); p.dead = true; T.roster -= 1; T.dead = (T.dead || 0) + p.sal; T.pay = +(T.pay - b.capCut).toFixed(3); T.status = E.status(T.pay, xa(T));
  bumpAll(t, b.dNet, !!ai);
  D.fa.push({ name: p.name, age: Math.floor(p.age || 0) || null, yos: p.exp, pid: p.pid, imp: p.imp, str: p.str, rated: true, sal: ref.sal, full: ref.full, prev_poss: p.prev_poss, skills: p.skills || {}, ask: ref.full, ovr: p.ovr, box: p.box, bought: { from: t, pre } });
  E.reindex(); return b;
}

// ---------- signings: minimum, mid-level, bi-annual or cap room ----------
const prorate = f => f.sal / f.full;   // share of a full season left, same as the minimum's proration
function signWays(t, f) {
  const T = D.teams[t], m = T.mle || {}, ways = [['min', `Minimum (${m1(f.full)})`]];
  if (m.available > 0.5) ways.push(['mle', `${m.type === 'Room' ? 'Room exception' : m.type} (${m1(m.available)} left)`]);
  if ((T.bae || 0) > 0.5) ways.push(['bae', `Bi-annual exception (${m1(T.bae)} left)`]);
  if (T.pay < D.cap - 0.5) ways.push(['room', `Cap room (${m1(D.cap - T.pay)})`]);
  return ways;
}
function signCheck(t, f, how, salary) {
  const T = D.teams[t], m = T.mle || {}, hit = how === 'min' ? f.sal : salary * prorate(f), after = T.pay + hit, aA = after + xa(T), R = [];
  let hard = null;
  if (T.roster >= 15) R.push(`Roster is full (15 standard contracts; hardship spots can't be refilled). Waive someone first.`);
  if (f.bought && f.bought.from === t) R.push(`You bought him out this season, so you can't bring him back.`);
  if (f.bought && f.bought.pre > NT_MLE() + 1e-9 && aA > D.a1) R.push(`Buyout rule: he made ${m1(f.bought.pre)} before his buyout, more than the non-taxpayer mid-level (${m1(NT_MLE())}), so teams over the 1st apron (${m1(D.a1)}) can't sign him. Payroll would be ${m1(aA)}.`);
  if (how === 'min') { if (Math.abs(salary - f.full) > .01) R.push(`A minimum deal pays exactly ${m1(f.full)}.`) }
  else if (how === 'mle') {
    if (salary > m.available + 1e-9) R.push(`Only ${m1(m.available)} of the ${m.type} is left.`);
    if (/Non-Taxpayer/.test(m.type)) { hard = D.a1; if (aA > D.a1) R.push(`The non-taxpayer mid-level hard caps you at the 1st apron (${m1(D.a1)}); payroll would be ${m1(aA)}.`) }
    else if (/Taxpayer/.test(m.type)) { hard = D.a2; if (aA > D.a2) R.push(`The taxpayer mid-level can't take you over the 2nd apron (${m1(D.a2)}).`) }
  } else if (how === 'bae') { hard = D.a1; if (salary > T.bae + 1e-9) R.push(`Only ${m1(T.bae)} of the bi-annual is left.`); if (aA > D.a1) R.push(`The bi-annual hard caps you at the 1st apron (${m1(D.a1)}); payroll would be ${m1(aA)}.`) }
  else if (how === 'room') { if (after > D.cap + 1e-9) R.push(`Not enough cap room: ${m1(D.cap - T.pay)} left, this deal counts ${m1(hit)}.`) }
  if (T.hard_cap && aA > T.hard_cap + 1e-9) R.push(`Hard capped at ${m1(T.hard_cap)}: payroll would go to ${m1(aA)}.`);
  return { R, hit, hard, after };
}
function applySign(t, ev, ai) {
  const f = D.fa.find(x => x.name === ev.name), T = D.teams[t]; if (!f || f.signed) throw new Error('no free agent');
  const c = signCheck(t, f, ev.how, ev.salary); if (c.R.length) throw new Error('not allowed');
  if (ev.salary < f.ask - 1e-9 && ev.how !== 'min') throw new Error('below ask');
  const p = { name: f.name, team: t, pid: f.pid, sal: c.hit, next: ev.years > 1 ? +(ev.salary * 1.05).toFixed(2) : 0, years: ev.years, opt: '', expiring: ev.years > 1 ? 0 : 1, age: f.age, ovr: f.ovr, imp: f.imp, str: f.str, rapm: null, prev_poss: f.prev_poss, mpg: SIGN_MPG, gp: 0, pos: '', exp: f.yos, tc: null, skills: f.skills || {},
    elig: [addMonths(ev.date, 3), '2026-12-15'].sort().pop(), agg: null, dead: false, value: f.ask, surplus: 0 };
  p.surplus = +((f.ask - ev.salary) * (D.left_frac + Math.max(0, ev.years - 1))).toFixed(2);
  D.players.push(p); f.signed = t;
  if (ev.how === 'mle') T.mle.available = Math.max(0, T.mle.available - ev.salary);
  if (ev.how === 'bae') T.bae = Math.max(0, T.bae - ev.salary);
  // room exception (12/4): a team that signs with cap room gives up its mid-level and bi-annual and gets the smaller room exception instead
  if (ev.how === 'room' && !(T.mle && T.mle.type === 'Room')) { T.mle = { type: 'Room', available: +(D.cap * 0.05678).toFixed(2) }; T.bae = 0; T.usedRoom = true }
  if (c.hard && (!T.hard_cap || c.hard < T.hard_cap)) { T.hard_cap = c.hard; T.hard_which = c.hard === D.a1 ? 'first' : 'second' }
  const dn = E.rotDelta(t, [p], []); T.pay = c.after; T.roster += 1; T.status = E.status(T.pay, xa(T)); bumpAll(t, dn, !!ai); E.reindex();
  return { p, c, dn };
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
// how many league trades happen in a window (Jacob 12/4): 1 to 2 a week, 3 to 5 the week before deadline week,
// 5 to 10 in the 6 days before the deadline, 4 to 7 on deadline day
function tradeTarget(from, to, rnd) {
  const ri = (a, b) => a + Math.floor(rnd() * (b - a + 1)); let n = 0;
  let normal = 0, pre = 0, dw = 0, dd = 0;
  for (let d = addDays(from, 1); d <= to; d = addDays(d, 1)) { const left = days(d, DEADLINE); if (left === 0) dd++; else if (left <= 6) dw++; else if (left <= 13) pre++; else normal++ }
  const part = (k, len, a, b) => { if (!k) return 0; const x = ri(a, b) * k / len; return Math.floor(x) + (rnd() < x % 1 ? 1 : 0) };
  n += part(normal, 7, 1, 2) + part(pre, 7, 3, 5) + part(dw, 6, 5, 10) + (dd ? ri(4, 7) : 0);
  return n;
}
// cornerstones almost never move: a team's 2 best players, anyone 88+, and young core (24 or under, 80+). Better players move less
// 12/5 Jacob: players in real trade talks (data/trade_talks.json: AD, Zion, Trey Murphy, Herb Jones) are never core
function coreOf(t) { const ps = (E.PL[t] || []).filter(p => !p.dead && !p.talk); const top = ps.slice().sort((a, b) => (b.value || 0) - (a.value || 0)).slice(0, 2).map(p => p.name); return new Set([...top, ...ps.filter(p => ov(p) >= 88 || ((p.age || 30) <= 24.5 && ov(p) >= 80) || (p.dpk && p.dpk <= 5 && (p.exp || 0) <= 3)).map(p => p.name)]) }
// 12/5 Jacob: a core player isn't "not available" to you; his team wants a clear overpay. Only for deals with you
// (AI to AI deals still never move a core player). The price has two parts, in firsts:
// 1) premium, shaped like Jacob's reverse bell curve: young players with upside and 90+ stars cost the most, prime age (27 to 31)
//    players under 90 cost the least. premium = 0.3 + bigger of (star, young) + half the smaller one
//    star: 90+ overall, 0.8 at 90 plus 0.3 per point (95 = 2.3). young: full at 23 and under, fades to 0 by 26,
//    0.15 per overall point over 75 (max 1.8) plus 0.5 for a top 5 pick still in his first 4 years
// 2) contract floor: a team never treats its own cornerstone as overpaid, so a negative contract value is cancelled out
//    (12/5 test: Keyonte George went for two bench players at break even before this)
// 12/21 (Chris Bubernak: real trades happen because teams value players differently): every other team has its own read on every player,
// up to 0.3 of a 1st above or below ours. Two thirds scouting (random, fixed for the run), one third need (is he strong where they're weak).
// Only in deals you're part of, only in runs started after this shipped (G.op), never in the daily. Trades between AI teams keep their tuning
const OPMAX = .3, OPMIN = .12, _op = new Map();
function opinion(t, p) {
  if (!G || !G.op || DAILY || t === G.team || !p || p.dead) return 0;
  const k = G.seed + '|' + t + '|' + p.name, ck = k + '|' + p.team; if (_op.has(ck)) return _op.get(ck);
  const r = rngf(hashStr('op|' + k)), n = r() + r() - 1, v = OPMAX * Math.min(1, (p.value || 0) / 25) * Math.max(-1, Math.min(1, 1.2 * n + (p.sk ? 0 : .4 * (2 * fitOf(p, t) - 1))));   // 12/27: what they need is its own line now (Skill fit), so it isn't counted twice
  const o = Math.abs(v) < OPMIN || (v < 0 && p.team === t && coreOf(t).has(p.name)) ? 0 : +v.toFixed(3); _op.set(ck, o); return o;   // a team is never down on its own core players
}
E.opinion = (t, p, st) => st.teams.includes(G && G.team) ? opinion(t, p) : 0;
const opFor = (t, p) => { const o = opinion(t, p), f = p.sk ? .5 : fitOf(p, t); return !o ? null : { up: o > 0, v: o, why: o > 0 && f >= .6 ? 'he\'s strong where they\'re weak' : o < 0 && f <= .4 ? 'he doesn\'t help their weak spots' : o > 0 ? 'their scouts are high on him' : 'their scouts aren\'t sold' } };
const opTag = (t, p, mine) => { const o = opFor(t, p); return o ? `<span class="gx-op ${o.up ? 'up' : 'dn'}" title="${esc(NM[t])}: ${esc(o.why)}">${o.up ? '📈' : '📉'} ${mine ? `${t} ${o.up ? 'likes him more' : 'likes him less'} than you do` : o.up ? 'they rate him higher than you do' : 'they\'re lower on him than you are'}</span>` : '' };
const opTeams = p => { if (!G || !G.op || DAILY) return ''; const L = E.TEAMS.filter(t => t !== G.team && t !== p.team).map(t => [t, opinion(t, p)]).filter(x => x[1]).sort((a, b) => b[1] - a[1]), hi = L.filter(x => x[1] > 0).slice(0, 3), lo = L.filter(x => x[1] < 0).slice(-3).reverse(); return (hi.length ? `<br><b>📈 Highest on him:</b> ${hi.map(x => x[0]).join(', ')}` : '') + (lo.length ? `<br><b>📉 Lowest on him:</b> ${lo.map(x => x[0]).join(', ')}` : '') };
E.corePlayers = (t, outP) => { if (!G || t === G.team || !outP.length) return []; const core = coreOf(t); return outP.filter(p => core.has(p.name)) };
E.corePrem = p => { const o = ov(p), age = p.age || 30, star = o >= 90 ? .8 + .3 * (o - 90) : 0, y = Math.min(1, Math.max(0, (26 - age) / 3)),
  young = y * (Math.min(1.8, Math.max(0, .15 * (o - 75))) + (p.dpk && p.dpk <= 5 && (p.exp || 0) <= 4 ? .5 : 0));
  return .3 + Math.max(star, young) + .5 * Math.min(star, young) };
E.coreFloor = p => Math.max(0, -(p.surplus || 0)) / E.FIRST_M;
E.coreCost = (t, outP) => E.corePlayers(t, outP).reduce((a, p) => a + E.corePrem(p) + E.coreFloor(p), 0);
function untouchable(p) { if (p.talk) return false; const o = ov(p), ps = (E.PL[p.team] || []).filter(q => !q.dead), best = ps.slice().sort((a, b) => (b.value || 0) - (a.value || 0))[0]; return o >= 88 || ((p.age || 30) <= 24.5 && o >= 82) || (best && best.name === p.name && o >= 85) }
function moveWeight(p, core) { if (p.talk) return 2;   // 12/5: shopped players get called about most weeks
  if (core.has(p.name)) return 0.01 * (p.tc || .05); const o = ov(p); return (p.tc || .05) * (o >= 85 ? .25 : o >= 81 ? .55 : 1) }
// position and fit (Jacob 12/4: "a contender should trade for a position and play style they need"; Myles Turner to a Miami
// that already has Giannis and Bam). Game rule, not backtested. Groups: bigs (any C, or a forward who rebounds like a big:
// top 30% on the defensive glass), guards (G), wings (everyone else). Rotation = top 8 by minutes after the trade.
const grpOf = p => { const s = p.pos || ''; return s.includes('C') || (s[0] === 'F' && ((p.skills || {})['Defensive rebounding'] ?? 0) >= .7) ? 'B' : s === 'G' ? 'G' : 'W' };
const GRP_CAP = { B: 2, G: 3, W: 3 }, GRP_W = { B: 'big', G: 'guard', W: 'wing' };
function posCheck(t, inP, outP) {   // { ok, why }: would a team that's trying to win actually want this player?
  if (D.teams[t].stance === 'Sell' || !inP.length) return { ok: true };
  const main = inP.slice().sort((a, b) => ov(b) - ov(a))[0]; if (ov(main) >= 84) return { ok: true, why: 'star' };
  // 12/5 Jacob (Cam Johnson for PJ Washington): a like for like swap always fits. If a rotation player going out plays within one
  // spot of the incoming player's position and is no more than 5 overall better, the new guy just takes his minutes
  const swap = outP.find(o => (o.mpg || 0) >= 10 && Math.abs(posNum(o) - posNum(main)) <= 1 && ov(main) >= ov(o) - 5);
  if (swap) return { ok: true, why: `takes ${swap.name}'s spot` };
  const out = new Set(outP.map(p => p.name)), g = grpOf(main);
  const rot = liveRoster(t).filter(p => !out.has(p.name)).sort((a, b) => (b.mpg || 0) - (a.mpg || 0)).slice(0, 8), same = rot.filter(p => grpOf(p) === g).sort((a, b) => ov(b) - ov(a));
  const fit = fitOf(main, t), cap = GRP_CAP[g];
  if (same.length < cap) return { ok: true, why: `needs a ${GRP_W[g]}` };
  if (ov(main) > ov(same[cap - 1])) return { ok: true, why: `upgrade at ${GRP_W[g]}` };
  if (fit >= .65) return { ok: true, why: 'fixes a weak spot' };
  return { ok: false, why: `already has ${same.slice(0, cap).map(p => p.name).join(' and ')} ahead of him at ${GRP_W[g]}, and he doesn't fix a weak spot` };
}
function realDeal(st, res, b, seller) {
  if (!E.okFor(res, b) || !E.okFor(res, seller)) return false;
  if (st.teams.some(t => res[t].s.outP.some(q => q.ntc))) return false;   /* 12/9: computer teams never move a player who can veto (Isaac and Javonte Green got moved in a sim) */
  for (const t of st.teams) { const s = res[t].s; if (!s.inP.length && !s.pkIn.length && !(s.cashIn > 0)) return false;   // "GSW gets nothing" is not a trade
    if (res[t].yes && res[t].yes.p < 0.3) return false;                                                          // doesn't look like trades teams make
    if (res[t].gain.total > 1.2) return false;                                                                   // one side fleeced
    if (res[t].gain.clash || res[t].gain.similar) return false;
    if (s.outP.some(p => coreOf(t).has(p.name))) return false;
    // shapes real front offices make (12/4 playtest: Edey + two 1sts for Dean Wade, five pieces for Melton)
    const firstsOut = s.pkOut.filter(e => e.p && e.p.rd === 1).length, best = a => a.reduce((m, p) => Math.max(m, ov(p)), 0);
    if (s.outP.length + s.pkOut.length > 4 || s.outP.length > 3) return false;                                  // at most 4 pieces a side
    if (firstsOut >= 2 && best(s.inP) < 82) return false;                                                        // two 1sts only buy a real starter
    if (firstsOut >= 1 && best(s.inP) < 78) return false;                                                        // a 1st only buys a real rotation player
    if (firstsOut >= 1 && best(s.outP) > best(s.inP) + 2) return false;                                          // the team giving the best player doesn't also pay a 1st
    if (res[t].gain.total > 0.6) return false;
    if (!posCheck(t, s.inP, s.outP).ok) return false; }                                                                 // nobody wins by more than about half a 1st
  return true;
}
// an offer worth your time: they like it, you come out about even or better, and you get something real back
// an offer a real GM would actually make (12/4): no cornerstones, at most 3 pieces back, and not a steal for you (over 0.8 of a first)
function saneOffer(r, b) { const me = G.team, s = r[me].s, n = s.inP.length + s.pkIn.length, core = coreOf(b); return n > 0 && n <= 3 && r[me].gain.total <= 0.8 && !s.inP.some(p => core.has(p.name) || p.out || (E.PL[b] || []).some(z => z.name === p.name && (z.out || z.dead))) && posCheck(b, r[b].s.inP, r[b].s.outP).ok }
// 12/4 Jacob "make it harder": your offers now face the rules AI to AI deals do. Before this, a team would hand you its core young
// player if the value math said yes (bot playtest: 100 on all three plans). Returns a reply to show, or '' if the deal can be considered
const POS_PAY = 0.5;
function userBlock(st, res) {
  const me = G.team, out = [];
  for (const t of st.teams) { if (t === me) continue; const s = res[t].s, core = coreOf(t), c = s.outP.filter(p => core.has(p.name));
    if (!s.inP.length && !s.pkIn.length && !(s.cashIn > 0)) out.push([t, 'We get nothing back here.', 'Every team in a trade has to get something: a player, a pick or cash.']);
    else if (s.outP.length > 3 || s.outP.length + s.pkOut.length > 4) out.push([t, 'That\'s too many pieces from us.', 'Real deals send at most 3 players and 4 pieces a side.']);
    else if (res[me].gain.total > 1.2) out.push([t, 'Our analytics staff flagged this one. No.', 'You come out more than a 1st ahead by your own goals. Teams don\'t take deals that lopsided, even when the price looks fair to them.']);
    else { const pc = posCheck(t, s.inP, s.outP), main = s.inP.slice().sort((a, b) => ov(b) - ov(a))[0];   // 12/5 Jacob: a clear overpay (half a 1st+) gets them to take a player they don't need
      if (!pc.ok && res[t].gain.total < POS_PAY) out.push([t, `We don't need ${esc(main.name)}.`, `They ${esc(pc.why)}. Teams take a player they don't need only when they're paid for it: you'd have to beat their price by about half a 1st (you're at ${res[t].gain.total >= 0 ? '+' : ''}${res[t].gain.total.toFixed(1)}).`]) } }
  return out.map(([t, q, why]) => `<div class="gx-reply no"><b>${esc(NM[t])}: "${q}"</b><p class="gx-sub">${tiT(why)}</p></div>`).join('');
}
function goodOffer(r, b) { return E.okFor(r, b) && r[G.team].gain.total >= -0.05 && saneOffer(r, b) }
// 12/6 Jacob: incoming offers were "usually pretty terrible". findDeals sorts by what's best for the BUYER, and we took the first one that
// cleared your floor, so every call was their lowball. Now: look at all their deals plus each one with a cheap sweetener pick, keep the ones
// they'd still say yes to, and lead with the best for you (fewer junk pieces break ties).
function bestOffer(b, p, date) {
  const me = G.team, T = D.teams[b], firsts = T.stance === 'Buy' && T.buy_level === 'firsts'; let ds = [];
  try { ds = E.findDeals(b, p, firsts, true, 8) } catch (e) { return null }
  const c = [], seen = new Set();
  const consider = st0 => { const st = E.clone(st0); st.date = date; st.cashTo = {}; const k = JSON.stringify(Object.keys(st.sel).filter(x => st.sel[x]).sort()); if (seen.has(k)) return null; seen.add(k);
    let r; try { r = E.evaluate(st) } catch (e) { return null } if (!E.okFor(r, b)) return null; if (goodOffer(r, b) && legalAll(st, r) && !userBlock(st, r)) c.push({ st, r }); return { st, r } };
  // they still come out ahead? let them add a cheap pick or two (2nds unless they're buying with firsts)
  const sweeten = (st0, depth) => { if (!depth) return; (D.picks[b] || []).filter(q => !q.frozen && !q.stub && (firsts || q.rd === 2) && !st0.sel[E.key('k', q.id)]).sort((x, y) => x.value - y.value).slice(0, 3)
      .forEach(q => { const st = E.clone(st0); st.sel[E.key('k', q.id)] = 1; const o = consider(st); if (o && o.r[b].gain.total > .04) sweeten(o.st, depth - 1) }) };
  ds.forEach(d => { const o = consider(d.st); if (o && o.r[b].gain.total > .04) sweeten(o.st, 2) });
  const sc = o => { const s = o.r[me].s; return Math.min(o.r[me].gain.total, .5) - .04 * (s.inP.length + s.pkIn.length) };
  return c.sort((x, y) => sc(y) - sc(x))[0] || null;
}
function buyersFor(p, rnd, n = 3) {   // 12/5: a player in trade talks gets calls from 10 teams, not 3
  rnd = rnd || Math.random;
  const want = new Set((D.want[p.name] || []).map(x => x.team));
  const w = t => (want.has(t) ? 3 : 1) * (D.teams[t].stance === 'Buy' ? 1.5 : 1) * (posCheck(t, [p], []).ok ? 1 : 0.15) * (0.4 + rnd());
  return E.TEAMS.filter(t => t !== p.team && t !== G.team).map(t => [t, w(t)]).sort((a, b) => b[1] - a[1]).slice(0, n).map(x => x[0]);
}
function describeTrade(st, res) {
  return st.teams.map(t => { const s = res[t].s, inn = s.inP.map(p => p.name).concat(s.pkIn.map(e => (e.kind === 'swap' ? e.label : e.label.split(' ·')[0]) + ((e.label.match(/ \(top \d+ protected\)/) || [''])[0]))).concat(s.pkOut.filter(e => e.kind === 'swap' && e.mate).map(e => `${e.mate.year} ${e.mate.rd === 1 ? '1st' : '2nd'} swap (other half)`)).concat(s.cashIn ? [m1(s.cashIn) + ' cash'] : []); return `${t} gets ${inn.join(', ') || 'nothing'}` }).join('; ');
}
// After a deal, an AI team gets back to a legal roster the way real teams do: over 15, waive the least useful cheap
// player (lowest impact among deals of $5M or less, so nobody eats a big contract); under 14, sign the best free agent
// left to a minimum deal, if its hard cap allows. Each step is saved as its own event, so the replay is exact.
function aiFixRoster(t, date) {
  if (t === G.team) return;
  const T = D.teams[t];
  for (let i = 0; i < 6 && T.roster > Math.max(15, T.ros_max || 15); i++) {
    const ps = (E.PL[t] || []).filter(p => !p.dead), cheap = ps.filter(p => p.sal <= 5), pool = cheap.length ? cheap : ps;
    const p = pool.slice().sort((a, b) => E.sv(a) - E.sv(b))[0]; if (!p) break;
    applyWaive(t, p.name, true);
    G.events.push({ kind: 'waive', ai: true, team: t, name: p.name, date, text: `${t} waives ${p.name} to get back to 15` });
  }
  for (let i = 0; i < 6 && T.roster < 14; i++) {
    const f = D.fa.filter(x => !x.signed && !signCheck(t, x, 'min', x.full).R.length).sort((a, b) => E.sv(b) - E.sv(a))[0]; if (!f) break;
    const ev = { kind: 'sign', ai: true, team: t, name: f.name, how: 'min', salary: f.full, years: 1, date };
    applySign(t, ev, true);
    G.events.push(Object.assign(ev, { text: `${t} signs ${f.name} to a minimum deal to get back to 14` }));
  }
}
async function leagueWeek(from, to, progress) {
  const rnd = rngf(hashStr(G.seed + from)), offers = [], moved = new Set();
  E.TEAMS.forEach(t => aiFixRoster(t, to));   // teams that start the run over 15 (or short) get legal before anyone calls
  const pool = D.players.filter(p => !p.dead && p.sal > 0 && !(p.elig && p.elig > to) && !p.ntc);
  const want = tradeTarget(from, to, rnd); let made = 0, tries = 0;
  const cores = {}; E.TEAMS.forEach(t => cores[t] = coreOf(t));
  let cand = pool.filter(p => p.team !== G.team).map(p => ({ p, w: moveWeight(p, cores[p.team]) })).filter(x => x.w > 0);
  while (made < want && tries < want * 4 + 4 && cand.length) {
    tries++;
    const tot = cand.reduce((a, x) => a + x.w, 0); let r = rnd() * tot, i = 0; while (i < cand.length - 1 && (r -= cand[i].w) > 0) i++;
    const p = cand.splice(i, 1)[0].p;
    if (p.dead || moved.has(p.name) || p.team === G.team) continue;
    progress(`around the league, calls about ${p.name}…`); await new Promise(r => setTimeout(r, 0));
    const buyers = buyersFor(p, rnd, p.talk ? 10 : 3);
    for (const b of buyers) {
      const T = D.teams[b], seller = p.team;
      let ds; try { ds = E.findDeals(b, p, T.stance === 'Buy' && T.buy_level === 'firsts') } catch (e) { continue }
      const d = ds.find(x => realDeal(x.st, x.r, b, seller)); if (!d) continue;
      const st = E.clone(d.st); st.date = to; st.cashTo = {}; const res = E.evaluate(st);
      if (!legalAll(st, res) || !realDeal(st, res, b, seller)) continue;
      applyTrade(st, true);
      G.events.push({ kind: 'trade', ai: true, st, date: to, text: describeTrade(st, res) });
      st.teams.forEach(t => aiFixRoster(t, to));
      Object.keys(st.sel).filter(k => k[0] === 'p').forEach(k => moved.add(k.split('~')[1]));
      made++; break;
    }
  }
  // offers for your players
  const blk = pool.filter(p => p.team === G.team && onBlock(p.name)), cap = blk.length ? 3 : 2;   // block players always get calls, and from more teams
  const mine = blk.sort(() => rnd() - .5).slice(0, 3).concat(pool.filter(p => p.team === G.team && !onBlock(p.name) && rnd() < Math.min(.6, 4 * weekChance(p, from, to))).slice(0, 3)).slice(0, 4);
  for (const p of mine) {
    progress(`teams calling about ${p.name}…`); await new Promise(r => setTimeout(r, 0));
    for (const b of buyersFor(p, rnd, onBlock(p.name) ? 6 : 3)) {
      const d = bestOffer(b, p, to); if (!d) continue;
      offers.push({ from: b, player: p.name, st: d.st }); break;
    }
    if (offers.length >= cap) break;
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
    ['Player value', g.sur * sur / E.FIRST_M, fu(sur / E.FIRST_M) + ' of a first'], ['Draft picks', g.pick * pkv, fu(pkv) + ' of a first'], ['Money (tax and cash)', g.money * mon / E.FIRST_M, sm(mon)]];
  const total = parts.reduce((x, y) => x + y[1], 0), season = parts[0][1] + parts[1][1] + parts[4][1], long = parts[2][1] + parts[3][1];
  const sc = { total, season, long, parts, wins0: i.m1, wins1: a.m1, league: (i.title1 - a.title0) * 100, start: a.title0 };
  sc.grade = scoreLetter(scoreOf(sc).total); return sc;
}
// score out of 100: trade value sets the base (same cut points as the letter grade, so C = stood pat = 70, A+ = 96),
// the best runs climb to 97, and each owner goal you finish adds 1. A perfect 100 = huge value AND all 3 goals
const SX = [-2, -1, -.25, -.05, 0, .05, .15, .35, .6, 1.2, 2, 4], SY = [0, 20, 50, 65, 70, 73, 78, 83, 88, 93, 96, 97];
// 12/4 Jacob: "it should be graded by plan". Two grades on the same 0 to 100 curve: this season (title odds, top 6 odds, money)
// and long term (contract value over every future year, picks). Blended by plan: win now 80/20, stay flexible 50/50, build for later 20/80.
// Each owner goal finished adds 5. 100 = a great run on both AND the goals
const BLEND = { Buy: .8, Hold: .5, Sell: .2 }, GOAL_PTS = 3;   // 12/4 harder: was 5, so 85 + three goals hit 100. Now the base must be 91+. Win now .7 -> .8 (12/4 Jacob: each plan 3 to 5%; win now was about 2%)
const curve = v => { if (v <= SX[0]) return 0; if (v >= SX[SX.length - 1]) return 97; for (let i = 1; i < SX.length; i++) if (v <= SX[i]) return SY[i - 1] + (SY[i] - SY[i - 1]) * (v - SX[i - 1]) / (SX[i] - SX[i - 1]); return 97 };
// 12/5 Jacob: letters follow the standard school scale, and A+ is only a perfect 100. The 0 to 100 score itself is unchanged
const LCUT = [[100, 'A+'], [93, 'A'], [90, 'A−'], [87, 'B+'], [83, 'B'], [80, 'B−'], [77, 'C+'], [73, 'C'], [70, 'C−'], [67, 'D+'], [63, 'D'], [60, 'D−']];
const scoreLetter = n => (LCUT.find(c => Math.round(n) >= c[0]) || [0, 'F'])[1];
function scoreOf(sc) {
  const w = BLEND[T0.stance] ?? .5, s = Math.round(curve(sc.season)), l = Math.round(curve(sc.long)), b = Math.round(w * s + (1 - w) * l);
  let gd = 0; try { gd = G.events.some(e => !e.ai && (e.kind === 'trade' || e.kind === 'sign')) ? goalList(sc).filter(g => g[2] >= g[3]).length : 0 } catch (e) { }   // standing pat finishes "don't lose value" style goals: goals only pay once you've made a move
  return { season: s, long: l, w, base: b, goals: gd, total: Math.min(100, b + GOAL_PTS * gd) };
}
function letter(v) { return scoreLetter(curve(v)) }
const GOAL = { Buy: 'win now: title odds count most, and future value only matters as the price', Hold: 'stay flexible: title odds and future value both count', Sell: 'build for later: picks, good contracts and money count, title odds don\'t' };
const mineOf = r => ({ sur: r.gain.parts.filter(x => x[0] === 'Players' || x[0] === 'Contracts (role players)').reduce((a, x) => a + x[1], 0) * E.FIRST_M, pkv: r.pkv, mon: (r.taxB - r.taxA) + r.cash });

function gmCounter(st) {   // what the other GM asks for on a far off deal: up to 2 changes (your player, your pick, or taking back their bad salary)
  const me = G.team, others = st.teams.filter(t => t !== me);
  const ok = (s2, r) => legalAll(s2, r) && others.every(t => E.okFor(r, t)) && !userBlock(s2, r),   // 12/6: a counter must pass the same rules your own offer would
    lo = r => Math.min(...others.map(t => r[t].gain.total));
  const opts = cur => { const c = [];
    (E.PL[me] || []).forEach(p => { if (p.dead || (p.elig && p.elig > G.date)) return; const k = E.key('p', me + '~' + p.name); if (!cur.sel[k]) c.push([k, `${p.name}`, 0]) });
    (D.picks[me] || []).filter(q => !q.frozen && !q.stub).forEach(q => { const k = E.key('k', q.id); if (!cur.sel[k]) c.push([k, `your ${shortPick(q.label)}`, 0]) });
    others.forEach(t => (E.PL[t] || []).forEach(p => { if (p.dead || (p.elig && p.elig > G.date)) return; const k = E.key('p', t + '~' + p.name); if (!cur.sel[k]) c.push([k, `take back ${p.name} (${m1(p.sal)})`, 1]) }));
    return c };
  let cur = E.clone(st); const asks = [];
  for (let step = 0; step < 2; step++) {
    let best = null, win = null;
    for (const [k, label] of opts(cur)) { const s2 = E.clone(cur); s2.sel[k] = 1; let r; try { r = E.evaluate(s2) } catch (e) { continue }
      if (ok(s2, r)) { if (!win || r[me].gain.total > win.r[me].gain.total) win = { s2, r, label } }
      else { const sc = lo(r) + (legalAll(s2, r) ? .05 : 0); if (!best || sc > best.sc) best = { s2, r, label, sc } } }
    if (win) { asks.push(win.label); return win.r[me].gain.total > -.6 ? { st: win.s2, r: win.r, add: askPhrase(asks) } : null }
    if (!best || best.sc <= lo(E.evaluate(cur))) return null; cur = best.s2; asks.push(best.label);
  }
  return null;
}
// 12/6 Jacob: "Add take back Isaac Okoro" isn't English. Adds and take backs read as one sentence
function askPhrase(L) { const tb = L.filter(x => x.startsWith('take back')), ad = L.filter(x => !x.startsWith('take back')), parts = [];
  if (ad.length) parts.push('add ' + ad.join(' and ')); tb.forEach(x => parts.push(x)); const t = parts.join(', '); return t[0].toUpperCase() + t.slice(1) }
const selKey = st => Object.keys(st.sel).sort().join('|');
function counter(st) {   // smallest add from your picks that gets every other team to yes (fixes the team furthest short first)
  const me = G.team; let cur = E.clone(st); const adds = [];
  for (let round = 0; round < 3; round++) {
    const res = E.evaluate(cur), short = cur.teams.filter(t => t !== me && !E.okFor(res, t)).sort((a, b) => res[a].gain.total - res[b].gain.total);
    if (!short.length) return adds.length ? { st: cur, r: res, add: askPhrase(adds) } : null;
    if (round === 2) return null;
    const t = short[0], picks = (D.picks[me] || []).filter(p => !p.frozen && !p.stub && !cur.sel[E.key('k', p.id)]).sort((a, b) => a.value - b.value);
    let got = null;
    for (const p of picks) { const s2 = E.clone(cur); s2.sel[E.key('k', p.id)] = 1; if (s2.teams.length > 2) s2.dest[E.key('k', p.id)] = t; const r2 = E.evaluate(s2); if (legalAll(s2, r2) && E.okFor(r2, t) && !userBlock(s2, r2)) { got = { s2, p }; break } }
    if (!got) return null;
    cur = got.s2; adds.push(`your ${got.p.label.split(' ·')[0]}${cur.teams.length > 2 ? ` to ${t}` : ''}`);
  }
  return null;
}


async function start(t) {
  let locked = false;
  try { const txt = await (await fetch('trade_data.js', { cache: 'no-store' })).text(); localStorage.setItem(SNAP, txt.slice(txt.indexOf('=') + 1).trim().replace(/;$/, '')); locked = true } catch (e) { }
  G = { team: t, began: D.asof, date: D.asof, seed: String(Date.now()), op: 1, events: [], offers: [], results: {}, done: false, locked }; save(); location.reload();
}

// ---------- styles for the tabbed layout (injected once; works on the DSCO site and the public War Room page) ----------
(function () {
  if (document.getElementById('gx-css')) return;
  const s = document.createElement('style'); s.id = 'gx-css';
  s.textContent = `
.pagehead{display:none}
.gx{--o:var(--accent,#ff8a3d);--gd:var(--gold,#f5c96a);--pn:var(--panel,#0f1729);--ln:var(--line,#1f2b45);--l2:var(--line2,#172138);font-size:14px}
.gx *{box-sizing:border-box}
.gx-sub{font-size:12.5px;color:var(--muted)}
.gx .pos{color:var(--good)}.gx .neg{color:var(--bad)}
.gx-top{display:flex;flex-wrap:wrap;align-items:center;gap:12px 20px;padding:14px 16px;border:1px solid var(--ln);border-radius:16px;background:linear-gradient(135deg,rgba(255,138,61,.14),rgba(110,168,255,.08) 60%,transparent),var(--pn);box-shadow:0 10px 30px rgba(0,0,0,.25)}
.gx-id{display:flex;align-items:center;gap:12px;min-width:0}
.gx-id b{display:block;font:800 19px/1.15 var(--sans)}.gx-id span{font-size:12.5px;color:var(--muted)}
.gx-logo{display:inline-grid;place-items:center;flex:none;width:46px;height:46px;border-radius:12px;background:rgba(255,138,61,.16);color:#ffb27a;font:800 13px/1 var(--sans);letter-spacing:.02em;box-shadow:inset 0 0 0 1.5px rgba(255,138,61,.6)}
.gx-logo.sm{width:34px;height:34px;border-radius:9px;font-size:10.5px;background:rgba(255,255,255,.07);color:var(--fg);box-shadow:inset 0 0 0 1px var(--ln)}
.gx-logo.xs{width:28px;height:20px;border-radius:5px;font-size:9.5px;background:rgba(255,255,255,.07);color:var(--fg);box-shadow:inset 0 0 0 1px var(--ln);vertical-align:middle}
.gx-logo.own{background:linear-gradient(160deg,#f5c96a,#c9962f);color:#1a1404}.gx-logo.lg{background:rgba(110,168,255,.18);color:#bcd4ff}
.gx-clock b{display:block;font:800 17px var(--sans)}.gx-clock span{font-size:12.5px;color:var(--muted)}
.gx-gr{display:flex;align-items:center;gap:8px;font-size:12px;color:var(--muted)}
.gx-letter{display:inline-grid;place-items:center;min-width:40px;height:40px;padding:0 6px;border-radius:10px;font:900 20px/1 var(--sans);background:rgba(255,255,255,.07);color:var(--fg)}
.gx-letter.big{min-width:68px;height:68px;font-size:36px;border-radius:14px}
.gx-letter.g-A{background:var(--good-bg);color:var(--good)}.gx-letter.g-B{background:rgba(110,168,255,.15);color:#9cc2ff}.gx-letter.g-D,.gx-letter.g-F{background:var(--bad-bg);color:var(--bad)}
.gx-simple .gx-ntags{display:none}.gx-simple .gx-roster tr:not(.gx-pd)>:is(:nth-child(3),:nth-child(5),:nth-child(6),:nth-child(7)),.gx-simple .gx-fat tr>:nth-child(6){display:none}.gx-acts{margin-left:auto;display:flex;gap:6px;flex-wrap:nowrap}.gx-top .gx-acts .gx-btn{padding:7px 11px;font-size:13px;white-space:nowrap}@media(min-width:900px){.gx-top:not(.gx-dtop){flex-wrap:nowrap}}
.gx-btn{display:inline-flex;align-items:center;gap:6px;font:700 13px/1 var(--sans);padding:10px 16px;border-radius:999px;border:1px solid var(--ln);background:rgba(255,255,255,.05);color:var(--fg);cursor:pointer;white-space:nowrap}
.gx-btn:hover:not(:disabled){border-color:var(--muted)}.gx-btn:disabled{opacity:.45;cursor:not-allowed}
.gx-btn.pri{background:linear-gradient(180deg,#ff9a52,#f07a2a);border-color:#f07a2a;color:#1b0e04;box-shadow:0 6px 18px rgba(255,138,61,.25)}
.gx-btn.ghost{background:transparent}.gx-btn.sm{padding:7px 12px;font-size:12px}.gx-btn.big{padding:13px 24px;font-size:15px}
.gx-tabs{display:flex;gap:4px;margin:14px 0 4px;overflow-x:auto;scrollbar-width:none;border-bottom:1px solid var(--ln)}
.gx-tabs button{font:700 14px var(--sans);color:var(--muted);background:none;border:0;border-bottom:3px solid transparent;padding:10px 14px 11px;cursor:pointer;white-space:nowrap}
.gx-tabs button:hover{color:var(--fg)}.gx-tabs button.on{color:var(--fg);border-bottom-color:var(--o)}
.gx-dot{font-style:normal;display:inline-grid;place-items:center;min-width:18px;height:18px;border-radius:9px;background:var(--o);color:#1b0e04;font-size:11px;margin-left:4px}
.gx-status{min-height:18px;font-size:12.5px;color:var(--gd);padding:4px 2px}
.gx-body{display:grid;gap:14px}
.gx-card{background:linear-gradient(180deg,rgba(255,255,255,.025),transparent 40%),var(--pn);border:1px solid var(--ln);border-radius:16px;padding:16px;min-width:0;box-shadow:0 10px 30px rgba(0,0,0,.2)}
.gx-ch{display:flex;justify-content:space-between;align-items:baseline;gap:10px;margin-bottom:12px}
.gx-ch h3{margin:0;font:800 16px var(--sans);letter-spacing:-.005em}
.gx-h4{margin:16px 0 8px;font:800 13px var(--sans);text-transform:uppercase;letter-spacing:.06em;color:var(--gd)}.gx-h4 .gx-sub{text-transform:none;letter-spacing:0;font-weight:500;margin-left:6px}
.gx-row{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-top:10px}
.gx-two{display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr);gap:14px;align-items:start}.gx-two>div{display:grid;gap:14px}
.gx-home{display:grid;grid-template-columns:minmax(0,1.45fr) minmax(0,1fr);gap:14px;align-items:start}.gx-home>div{display:grid;gap:14px}
.gx-tiles{display:grid;grid-template-columns:repeat(6,minmax(0,1fr));gap:12px}
.gx-tile{background:var(--pn);border:1px solid var(--ln);border-radius:14px;padding:12px 14px;min-width:0}
.gx-tile span{display:block;font:700 11px var(--sans);letter-spacing:.07em;text-transform:uppercase;color:var(--muted)}
.gx-tile b{display:block;font:800 26px/1.15 var(--sans);margin:4px 0 2px;white-space:nowrap}.gx-tile i{font-style:normal;font-size:12px;color:var(--faint)}
.gx-msgs{display:grid;gap:12px}
.gx-msg{border:1px solid var(--l2);border-radius:12px;padding:14px;background:rgba(255,255,255,.02)}
.gx-msg.offer{border-color:rgba(255,138,61,.45);box-shadow:inset 3px 0 0 var(--o)}.gx-msg.owner{box-shadow:inset 3px 0 0 var(--gd)}
.gx-msg p{margin:8px 0 0;line-height:1.5}
.gx-mfrom{display:flex;align-items:center;gap:10px;flex-wrap:wrap}.gx-mfrom b{font-size:14.5px}
.gx-tag{font:700 11px var(--sans);padding:3px 8px;border-radius:999px;background:rgba(255,255,255,.07);color:var(--muted);white-space:nowrap}
.gx-tag.Buy{background:var(--good-bg);color:var(--good)}.gx-tag.Sell{background:var(--bad-bg);color:var(--bad)}.gx-tag.Hold{background:var(--warn-bg);color:var(--warn)}
.gx-chip{display:inline-block;font:600 12px var(--sans);padding:4px 10px;border-radius:999px;background:rgba(255,255,255,.06);border:1px solid var(--ln);margin:2px 2px 0 0}
.gx-ovr{display:inline-grid;place-items:center;flex:none;width:34px;height:28px;border-radius:7px;font:800 14px/1 var(--sans);font-variant-numeric:tabular-nums}
.gx-ovr.e{background:linear-gradient(160deg,#f5c96a,#c9962f);color:#1a1404}.gx-ovr.g{background:rgba(79,209,139,.18);color:var(--good)}.gx-ovr.m{background:rgba(110,168,255,.15);color:#9cc2ff}.gx-ovr.l{background:rgba(255,255,255,.06);color:var(--muted)}
.gx-pk{display:inline-grid;place-items:center;flex:none;width:34px;height:28px;border-radius:7px;font:800 11.5px/1 var(--sans);background:rgba(255,255,255,.06);color:var(--muted)}.gx-pk.r1{background:rgba(255,138,61,.18);color:var(--o)}
.gx-list{display:grid;gap:2px}
.gx-li{display:flex;align-items:center;gap:10px;padding:8px 0;border-bottom:1px solid var(--l2)}.gx-li:last-child{border-bottom:0}
.gx-li>span:nth-child(2){flex:1;min-width:0}.gx-li b{display:block;font-size:14px}.gx-li small,.gx-t small{display:block;font-size:12px;color:var(--muted);font-weight:400}
.gx-feed{display:grid;gap:0}.gx-fi{display:grid;grid-template-columns:58px minmax(0,1fr);gap:10px;padding:8px 0;border-bottom:1px solid var(--l2);font-size:13px}.gx-fi:last-child{border-bottom:0}.gx-bpok{display:block;font-size:17px;margin-top:4px}.gx-fi>span{color:var(--faint);font-size:12px}.gx-mg{display:inline-block;min-width:26px;text-align:center;font:800 11px/1 var(--sans);padding:3px 5px;border-radius:6px;margin-right:7px;vertical-align:1px;background:rgba(255,255,255,.08);color:var(--fg)}.gx-mg.g-A{background:var(--good-bg);color:var(--good)}.gx-mg.g-B{background:rgba(110,168,255,.15);color:#9cc2ff}.gx-mg.g-C{background:rgba(243,207,107,.14);color:#f3cf6b}.gx-mg.g-D,.gx-mg.g-F{background:var(--bad-bg);color:var(--bad)}
.gx-i{display:inline-grid;place-items:center;width:16px;height:16px;margin-left:5px;padding:0;border-radius:50%;border:1px solid currentColor;background:none;color:var(--muted);font:italic 700 10px/1 Georgia,serif;cursor:pointer;vertical-align:2px;opacity:.75}.gx-i:hover{opacity:1;color:var(--fg)}
#gx-term{position:absolute;z-index:60;display:none;padding:12px 14px;border-radius:12px;background:#111a2e;border:1px solid var(--line);box-shadow:0 12px 30px rgba(0,0,0,.45);font-size:13px;line-height:1.45;color:var(--fg)}#gx-term.on{display:block}#gx-term b{font-size:14px}#gx-term p{margin:4px 0 6px;color:var(--muted)}#gx-term a{color:var(--accent);font-size:12px}
@media(min-width:1001px){.gx-tiles.s4{grid-template-columns:repeat(4,minmax(0,1fr))}}@media(max-width:1000px) and (min-width:641px){.gx-tiles.s4{grid-template-columns:repeat(2,minmax(0,1fr))}}
.gx-sw{display:inline-flex;align-items:center;gap:7px;border:1px solid var(--l2);background:rgba(255,255,255,.04);color:var(--text);font:700 13px var(--sans);padding:6px 12px 6px 7px;border-radius:999px;cursor:pointer;min-width:138px;white-space:nowrap}.gx-sw i{position:relative;width:28px;height:16px;border-radius:9px;background:rgba(255,255,255,.18);transition:background .15s}.gx-sw i::after{content:'';position:absolute;top:2px;left:2px;width:12px;height:12px;border-radius:50%;background:#fff;transition:left .15s}.gx-sw.on i{background:var(--good)}.gx-sw.on i::after{left:14px}
details.gx-db-why summary{cursor:pointer;font-weight:700;font-size:13px;color:var(--muted);margin:6px 0}
#gx-tip1{position:absolute;z-index:70;display:none;padding:12px 14px;border-radius:12px;background:#1b2440;border:1px solid #f08a3c;box-shadow:0 12px 30px rgba(0,0,0,.5);font-size:13px;line-height:1.45;color:var(--fg)}#gx-tip1.on{display:block}#gx-tip1 small{color:var(--muted);font-size:11px}#gx-tip1 b{display:block;font-size:15px;margin:2px 0}#gx-tip1 p{margin:0 0 10px;color:var(--muted)}#gx-tip1 div{display:flex;gap:8px;justify-content:flex-end}
.gx-tiphi{outline:2px solid #f08a3c;outline-offset:4px;border-radius:10px}
.gx-mc{max-width:640px;margin:0 auto}.gx-hook{font:900 26px/1.1 var(--disp,var(--sans));letter-spacing:-.02em;color:#fff;text-align:center;margin:2px 0 14px}.gx-hook small{display:block;font:500 13px var(--sans);letter-spacing:0;color:var(--muted);margin-top:5px}.gx-mc-h{display:flex;gap:12px;align-items:center;margin-bottom:10px}.gx-mc-h b{display:block;font-size:18px}.gx-mc-h small{color:var(--muted)}
.gx-mcst{margin-top:10px;padding:8px 10px;border-radius:10px;background:rgba(255,255,255,.035);border:1px solid var(--l2);display:grid;gap:5px;font-size:12.5px}.gx-mcst div{display:flex;justify-content:space-between;gap:8px;align-items:baseline}.gx-mcst span{color:var(--muted)}.gx-mcst b{text-align:right;font-weight:700}.gx-mcst small{display:block;color:var(--muted);font-weight:600;font-size:11.5px}.gx-mcst small.ok{color:var(--good)}.gx-mcst small.no{color:var(--bad)}.gx-mc-story{font-size:15px;line-height:1.5;margin:0 0 6px}.gx-ctx{margin:0 0 12px}.gx-ctx summary{cursor:pointer;font-size:12.5px;color:var(--muted);list-style:none}.gx-ctx summary::-webkit-details-marker{display:none}.gx-ctx summary::before{content:'▸ '}.gx-ctx[open] summary::before{content:'▾ '}.gx-ctx p{margin:6px 0 0}
.gx-ctx summary{font-size:13.5px;font-weight:700}
.gx-stage{grid-column:3;grid-row:1/span 2;align-self:center;font-size:12px;font-style:normal;padding:5px 10px}.gx-mc-h .gx-stg ul{display:inline-block;text-align:left;margin:2px 0 0;padding:0;list-style:none;font-weight:500;color:var(--muted);font-size:12.5px}.gx-mc-h .gx-stg li::before{content:'• '}.gx-mc-h .gx-stg li{display:block}.gx-mc-h .gx-stg{margin-left:auto;text-align:right;max-width:46%;font-size:13.5px;line-height:1.35}.gx-stg.Buy{color:var(--good)}.gx-stg.Sell{color:var(--bad)}.gx-stg.Hold{color:var(--warn)}.gx-mc-goal{display:grid;grid-template-columns:auto 1fr auto;gap:2px 10px;align-items:baseline;padding:10px 14px;border-radius:12px;background:rgba(255,255,255,.04);border:1px solid var(--l2);border-left:4px solid var(--tc,#ff8a3d);margin:0 0 14px}.gx-mc-goal span{grid-row:span 2;color:var(--muted);font-size:12px;font-weight:700}.gx-mc-goal b{font-size:15px;grid-column:2}.gx-mc-goal i{grid-column:2;font-style:normal;color:var(--muted);font-size:13px}.gx-mc-goal.ok{border-left-color:var(--good)}.gx-mcbest{margin-top:4px}.gx-mcbest>p{margin:6px 0 2px;font-size:13px}.gx-mcbest>div ul{margin:4px 0 2px;padding-left:18px;font-size:13px;line-height:1.5}.gx-rulechip{display:flex;flex-wrap:wrap;align-items:baseline;gap:4px 8px;margin:0 0 14px;padding:10px 14px;border-radius:12px;border:2px solid rgba(255,138,61,.45);background:linear-gradient(135deg,rgba(255,138,61,.16),rgba(255,138,61,.05));font-size:14px;color:#ffb27d}.gx-rulechip b{color:var(--ink,#fff);font-size:16px}.gx-rulechip small{color:var(--muted);font-size:12px;margin-left:auto}.gx-lesson.big{box-shadow:0 0 0 1px rgba(255,138,61,.2),0 8px 30px rgba(255,138,61,.12)}.gx-lesson.big b{font-size:22px}.gx-lesson.big p{font-size:16px}.gx-mcwhy{margin-top:6px}.gx-mcwhy summary{font-size:12.5px;color:var(--muted);cursor:pointer}.gx-mcwhy ul{margin:6px 0 2px;padding-left:18px;font-size:13px;line-height:1.5}.gx-mcwhy li small{display:block;color:var(--muted);font-size:12px}.gx-lesson.big{margin:14px 0 16px;padding:16px 18px;border-width:2px;border-color:rgba(255,138,61,.45);background:linear-gradient(135deg,rgba(255,138,61,.16),rgba(255,138,61,.05))}.gx-lesson.big span{font-size:13px;letter-spacing:.04em;text-transform:uppercase;color:#ffb27d}.gx-lesson.big b{display:block;font-size:20px;margin:2px 0}.gx-lesson.big p{font-size:15px}.gx-mc-bp li{margin-bottom:6px}.gx-mcg{display:grid;grid-template-columns:minmax(0,640px);justify-content:center;gap:22px;align-items:start}.gx-mcl1,.gx-mcr1{display:none}@media(min-width:1180px){.gx-mcg{grid-template-columns:250px minmax(0,640px) 250px}.gx-mcl1,.gx-mcr1{display:block;position:sticky;top:76px;padding:12px;border-radius:14px;background:rgba(255,255,255,.03);border:1px solid var(--l2)}.gx-mcl1{grid-column:1;grid-row:1}.gx-mc{grid-column:2;grid-row:1}.gx-mcr1{grid-column:3;grid-row:1}}@media(min-width:1180px){.gx-mobl{display:none}}.gx-mcg h5{margin:0 0 8px;font-size:12px;color:var(--muted);text-transform:uppercase;letter-spacing:.06em}.gx-mcg h6{margin:10px 0 6px;font-size:11px;color:var(--muted);text-transform:uppercase;letter-spacing:.06em}.gx-mcs{list-style:none;margin:0;padding:0;display:grid;gap:4px}.gx-mcs li{display:grid;grid-template-columns:28px auto 1fr auto;gap:7px;align-items:center;padding:4px 6px;border-radius:8px;background:rgba(255,255,255,.035);font-size:13px}.gx-mcs li small{font-size:10.5px;font-weight:800;color:var(--muted)}.gx-mcs li b{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:600}.gx-mcs li i{font-style:normal;font-size:10px;font-weight:800;padding:1px 5px;border-radius:5px}.gx-mcs li i.up{color:var(--good)!important;background:none!important;font-size:12px}.gx-mcs li.new{background:rgba(80,200,120,.12)}.gx-mcs li.new i{color:#7fe0a0}.gx-mcs li.weak{outline:1px dashed rgba(255,110,110,.5)}.gx-mcs li.weak i{color:#ff9d9d}.gx-mcgone{margin:8px 0;font-size:12.5px;color:#ff9d9d}.gx-mcwrap{position:relative}.gx-mcwrap .gx-mco{width:100%;padding-bottom:34px}.gx-mcpv{position:absolute;right:12px;bottom:10px;font:inherit;font-size:12px;font-weight:700;letter-spacing:.01em;color:var(--muted);background:rgba(255,255,255,.05);border:1px solid var(--l2);border-radius:999px;padding:4px 12px;cursor:pointer;transition:color .15s,background .15s,border-color .15s}.gx-mcpv:hover{color:inherit;background:rgba(255,255,255,.1);border-color:var(--tc,#ff8a3d)}.gx-mcpv.on{background:var(--tc,#ff8a3d);color:#111;border-color:transparent}.gx-mcin{margin:6px 0 4px;padding:10px 12px;border-radius:12px;background:rgba(255,255,255,.04);border:1px solid var(--l2)}.gx-outt{display:inline-block;margin-left:6px;padding:1px 6px;border-radius:6px;background:rgba(255,90,90,.14);color:#ff9d9d;font-size:11px;font-weight:700;white-space:nowrap}.gx-ovr.out{opacity:.45;filter:grayscale(1)}.gx-mc-lu{margin:0 0 14px;padding:10px 12px;border-radius:12px;background:rgba(255,255,255,.03);border:1px solid var(--l2)}.gx-mc-lu h5{margin:0 0 8px;font-size:12px;color:var(--muted);text-transform:uppercase;letter-spacing:.06em}.gx-mc-five{display:grid;grid-template-columns:repeat(5,1fr);gap:6px}.gx-mc-five>div{display:flex;flex-direction:column;align-items:center;gap:3px;padding:6px 2px;border-radius:9px;background:rgba(255,255,255,.04);min-width:0;text-align:center}.gx-mc-five>div.weak{background:rgba(255,90,90,.1);outline:1px dashed rgba(255,110,110,.55)}.gx-mc-five small{font-size:11px;font-weight:800;color:var(--muted)}.gx-mc-five b{font-size:13px;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.gx-mc-five i{font-style:normal;font-size:10px;color:#ff8f8f;font-weight:700}.gx-mc-bench{margin:8px 0 0;font-size:12.5px;color:var(--muted)}.gx-mc-bench span{font-weight:800;margin-right:6px}.gx-mc-bench em,.gx-mcl em{font-style:normal;opacity:.75;font-size:11.5px}.gx-mco small.gx-mcl{display:block;margin-top:4px;color:var(--ink,#e8e8e8);opacity:.85}.gx-mco .gx-mcl b{display:inline;font-size:inherit;margin:0;font-weight:800}@media(max-width:520px){.gx-mc-five{gap:4px}.gx-mc-five b{font-size:11.5px}}
.gx-mc-r{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin:4px 0 10px}.gx-mc-r b{font-size:16px}.gx-mc-r small{color:var(--muted);margin-left:auto}
.gx-plm{margin:16px 0}.gx-plm h4{margin:0 0 10px;font-size:18px}.gx-plm>div{display:grid;grid-template-columns:1fr 1fr;gap:10px}.gx-plm button{display:grid;gap:7px;align-content:start;text-align:left;padding:16px;border-radius:14px;border:1px solid var(--line);background:rgba(255,255,255,.03);color:var(--fg);font:inherit;cursor:pointer}.gx-plm button:hover{border-color:var(--tc,#ff8a3d);background:rgba(255,255,255,.06)}.gx-plm b{font-size:17px}.gx-plm span{font-size:13.5px;line-height:1.45;color:var(--muted)}.gx-plm i{font-style:normal;font-size:12px;font-weight:700;color:#f5c96a}.gx-plm small{display:block;margin-top:10px;text-align:center;color:var(--muted);font-size:12.5px}
.gx-plan{position:sticky;top:calc(var(--hh,70px) + 6px);z-index:4;margin:14px 0 10px;padding:10px;border-radius:14px;border:1px solid var(--line);background:#0d1220;box-shadow:0 10px 24px rgba(0,0,0,.45)}.gx-plt{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px}.gx-plt button{border:1px solid var(--line);background:none;border-radius:999px;padding:6px 12px;font:600 12.5px var(--sans);color:var(--muted);cursor:pointer}.gx-plt .on{border-color:var(--tc,#ff8a3d);background:rgba(255,255,255,.08);color:var(--fg)}.gx-plt .add{border-style:dashed}
.gx-plss{display:flex;gap:6px;align-items:stretch}.gx-plss>span{align-self:center;color:var(--faint)}.gx-pls{flex:1 1 0;min-width:0;display:grid;gap:2px;align-content:start;text-align:left;padding:8px 10px;border-radius:10px;border:1px dashed var(--line);background:none;color:var(--fg);font:inherit;cursor:pointer}.gx-pls.has{border-style:solid;background:rgba(255,255,255,.04)}.gx-pls.on{border-color:var(--tc,#ff8a3d);box-shadow:0 0 0 1px var(--tc,#ff8a3d)}.gx-pls em{font-style:normal}.gx-pls:disabled{opacity:.5;cursor:default}.gx-pls small,.gx-pls i{font-size:11.5px;font-style:normal;color:var(--muted);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.gx-pls b{font-size:12.5px;line-height:1.3;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
.gx-pln{margin:0 0 10px;padding:9px 12px;border-radius:10px;background:rgba(245,201,106,.1);color:#f5c96a;font-size:13px}.gx-plo{position:relative;border-radius:14px}.gx-plo.sel>.gx-mcwrap>.gx-mco,.gx-plo.sel>.gx-mco{border-color:var(--good);box-shadow:0 0 0 1px var(--good)}.gx-pli{position:absolute;top:12px;right:14px;font-size:12px;font-weight:700;color:var(--good);pointer-events:none}.gx-pld button{border:0;background:none;color:#8fb8ff;font:600 13px var(--sans);padding:8px 14px;cursor:pointer}.gx-pld ul{margin:0 0 8px;padding:0 14px 0 32px;font-size:13px;line-height:1.5;color:var(--muted)}.gx-pld li{margin:3px 0}
.gx-plr{padding:16px;border-radius:14px;border:1px solid var(--line);background:rgba(255,255,255,.03)}.gx-plr h4{margin:0 0 8px;font-size:17px}.gx-plr ol{margin:0 0 12px;padding-left:20px;font-size:14px;line-height:1.45}.gx-plr li{margin:6px 0}.gx-plr li small{display:block;color:var(--good);font-size:12.5px}.gx-plr p{margin:10px 0;font-size:13.5px;color:var(--muted)}.gx-plgo{width:100%;justify-content:center;font-size:16px;padding:13px}.gx-plf{display:block;margin-top:8px;text-align:center;color:var(--muted);font-size:12.5px}
.gx-plk{text-align:center;margin:8px 0}.gx-plk span{display:inline-block;padding:5px 12px;border-radius:999px;border:1px solid #8fb8ff;color:#8fb8ff;font-size:12.5px;font-weight:700}.gx-plk.blind span{border-color:#f5c96a;color:#f5c96a}
@media(max-width:560px){.gx-plm>div{grid-template-columns:1fr}.gx-plss>span,.gx-pls i{display:none}.gx-plan{display:contents}.gx-plt{margin:14px 0 8px}.gx-plss{position:sticky;top:calc(var(--hh,70px) + 4px);z-index:4;margin:0 0 12px;padding:6px;border-radius:12px;border:1px solid var(--line);background:#0d1220;box-shadow:0 8px 18px rgba(0,0,0,.45)}.gx-pls{padding:5px 8px;gap:0}.gx-pls em{display:none}.gx-pls b{font-size:12px;-webkit-line-clamp:1}.gx-pli{top:auto;bottom:auto;position:static;display:block;padding:6px 14px 0}}
.gx-mc-os{display:grid;gap:10px}.gx-mcb{flex:1;min-width:0}.gx-mcw{display:block;font-size:14px;margin-bottom:6px}.gx-mct{display:grid;grid-template-columns:minmax(0,1fr) auto minmax(0,1fr);gap:8px;align-items:start}.gx-mct em{display:block;font:700 10.5px var(--sans);letter-spacing:.06em;text-transform:uppercase;color:var(--faint);margin-bottom:4px;font-style:normal}.gx-mct ul{list-style:none;margin:0;padding:0;display:grid;gap:5px}.gx-mct li{display:flex;gap:7px;align-items:center;min-width:0}.gx-mct li span{min-width:0}.gx-mct li b{display:block;font-size:13px;font-weight:700;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.gx-mct li small{display:block;color:var(--muted);font-size:11.5px}.gx-mcx{align-self:center;color:var(--faint);font-style:normal;font-size:16px}.gx-mcpk{font-style:normal;width:30px;text-align:center}.gx-mcb .gx-mcp{display:block;margin-top:6px}@media(max-width:480px){.gx-mct{grid-template-columns:1fr}.gx-mcx{display:none}}
.gx-mco{display:flex;gap:12px;align-items:flex-start;text-align:left;width:100%;padding:14px;border-radius:14px;border:1px solid var(--line);background:rgba(255,255,255,.03);color:var(--fg);font:inherit;cursor:pointer;transition:transform .08s,border-color .15s,background .15s}
.gx-mco:hover{border-color:var(--tc,#ff8a3d);background:rgba(255,255,255,.06)}.gx-mco:active{transform:scale(.99)}
.gx-mco b{display:block;font-size:15px;line-height:1.35}.gx-mco small{display:block;color:var(--muted);font-size:13px;margin-top:3px}.gx-mco .gx-mcp{color:var(--faint);font-size:12px}
.gx-mcn{flex:none;width:28px;height:28px;border-radius:8px;display:grid;place-items:center;font-weight:800;background:var(--tc,#ff8a3d);color:#111}
.gx-mco.stay .gx-mcn{background:rgba(255,255,255,.12);color:var(--fg)}
.gx-mc-so{margin-top:14px;padding:10px 14px;border-radius:12px;background:rgba(255,255,255,.03)}.gx-mc-so h5{margin:0 0 4px}.gx-mc-so ol{margin:0;padding-left:20px;font-size:13px}.gx-mc-so small{color:var(--muted)}
.gx-lesson{margin:16px 0 4px;padding:12px 14px;border-radius:12px;background:rgba(255,138,61,.08);border:1px solid rgba(255,138,61,.25)}.gx-lesson span{display:block;font-size:12px;font-weight:700;color:var(--muted)}.gx-lesson b{font-size:15px}.gx-lesson p{margin:4px 0 6px;font-size:14px;line-height:1.5}.gx-lesson a{font-size:13px}
.gx-mc-bp{margin:6px 0 0;padding-left:20px;font-size:14px}.gx-fi p{margin:0}.gx-fib{min-width:0;text-align:left}.gx-fih{display:flex;gap:8px;align-items:baseline}.gx-fih .gx-mg{flex:none}.gx-fitt{font-weight:800;font-size:14px}.gx-fib>small{font-size:12px;font-weight:400;margin-top:2px}.gx-fib .gx-whyd.gx-mcbest>summary{font-weight:500!important;font-size:12px!important;padding:4px 11px!important;margin:4px 0!important;color:var(--muted)!important;background:none!important;border:0!important;padding-left:0!important}.gx-fib .gx-whyd.gx-mcbest>summary b{font-weight:500}.gx-bpf{margin-top:8px}.gx-fi small{display:block;color:var(--muted)}
.gx-grade{display:flex;gap:14px;align-items:center;margin-bottom:10px}.gx-grade p{margin:4px 0 0}
.gx-tw{overflow-x:auto}
.gx-t{width:100%;border-collapse:collapse;font-size:13.5px}
.gx-t th{font:700 11px var(--sans);letter-spacing:.06em;text-transform:uppercase;color:var(--muted);padding:6px 8px;border-bottom:1px solid var(--ln);text-align:left;white-space:nowrap}
.gx-t td{padding:8px;border-bottom:1px solid var(--l2);vertical-align:middle;font-family:var(--sans);font-weight:400;white-space:normal;text-align:left;font-variant-numeric:tabular-nums}.gx-t td.r{white-space:nowrap}
.gx-t .r{text-align:right}.gx-t .l{text-align:left}.gx-t tr.gone{opacity:.45}.gx-t tr.me td{background:rgba(255,138,61,.1)}.gx-t tr.cut td{border-bottom:1px dashed var(--muted)}
.gx-sm{font-size:12.5px;color:var(--muted)}
.gx-pr{cursor:pointer}.gx-pr:hover td{background:rgba(255,255,255,.03)}.gx-pr.on td{background:rgba(255,138,61,.08)}
.gx-q{color:var(--muted);font-size:.86em;margin-left:2px}.gx-q::before{content:'('}.gx-q::after{content:')'}.gx-pd td{background:rgba(255,138,61,.05);padding:4px 12px 14px}.gx-pdin{display:flex;flex-wrap:wrap;justify-content:space-between;gap:10px;align-items:flex-end}.gx-pdin p{margin:6px 0 0;max-width:560px;line-height:1.5}
.gx-cap{position:relative;height:16px;border-radius:999px;background:rgba(255,255,255,.06);margin:46px 0 8px}
.gx-capfill{position:absolute;inset:0 auto 0 0;border-radius:999px;background:linear-gradient(90deg,#4fd18b,#6ea8ff)}.gx-capfill.warm{background:linear-gradient(90deg,#6ea8ff,#f2c14e)}.gx-capfill.hot{background:linear-gradient(90deg,#f2c14e,#ff6b6b)}
.gx-capmk{position:absolute;top:-6px;height:28px;border-left:2px dashed rgba(255,255,255,.35)}
.gx-capmk i,.gx-capmk em{position:absolute;left:-40px;width:80px;text-align:center;font-size:10.5px;font-style:normal;white-space:nowrap}.gx-capmk i{bottom:30px;color:var(--muted);font-weight:700}.gx-capmk.up i{bottom:44px}.gx-capmk.up{top:-20px;height:42px}.gx-caplg{display:grid;grid-template-columns:1fr 1fr;gap:6px;margin:10px 0 4px}.gx-caplg span{display:flex;flex-direction:column;background:rgba(255,255,255,.03);border:1px solid var(--l2);border-radius:8px;padding:5px 8px;font-size:11px}.gx-caplg i{font-style:normal;color:var(--muted)}.gx-caplg b{font-size:13px}.gx-caplg em{font-style:normal;color:var(--faint)}.gx-caplg span.over em{color:#f0a35e}.gx-capmk em{top:30px;color:var(--faint)}
.gx-kv{display:grid;grid-template-columns:auto 1fr;gap:6px 14px;font-size:13.5px}.gx-kv span{color:var(--muted)}.gx-kv b{text-align:right;font-weight:600}
.gx-in{font:14px var(--sans);padding:9px 12px;border:1px solid var(--ln);border-radius:10px;background:#0b1222;color:var(--fg);min-width:260px}.gx-in.sm{min-width:0;width:80px;padding:6px 8px}
.gx-dest,.gx select{font:13px var(--sans);padding:6px 8px;border:1px solid var(--ln);border-radius:8px;background:#0b1222;color:var(--fg)}
.gx-teams{display:grid;grid-template-columns:repeat(auto-fill,minmax(200px,1fr));gap:8px}
.gx-team{display:flex;align-items:center;gap:10px;text-align:left;padding:10px;border-radius:12px;border:1px solid var(--ln);background:rgba(255,255,255,.03);color:var(--fg);cursor:pointer;font:inherit}
.gx-team:hover{border-color:var(--o);background:rgba(255,138,61,.07)}.gx-team b{display:block;font-size:13.5px}.gx-team small{font-size:12px;color:var(--muted)}
.gx-team.Buy{box-shadow:inset 3px 0 0 var(--good)}.gx-team.Sell{box-shadow:inset 3px 0 0 var(--bad)}.gx-team.Hold{box-shadow:inset 3px 0 0 var(--warn)}
.gx-bhead{display:flex;align-items:center;gap:12px;flex-wrap:wrap}.gx-bhead h3{margin:0;font:800 17px var(--sans)}
.gx-board{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.15fr) minmax(0,1fr);gap:14px;align-items:start}
.gx-board.n3{grid-template-columns:repeat(3,minmax(0,1fr))}.gx-board.n3 .gx-mid{grid-column:1/-1;order:9!important}
.gx-side{background:var(--pn);border:1px solid var(--ln);border-radius:16px;overflow:hidden;min-width:0}
.gx-sh{display:flex;align-items:center;gap:10px;padding:12px;border-bottom:1px solid var(--l2)}.gx-sh b{flex:1;font-size:14.5px}
.gx-assets{max-height:560px;overflow:auto;padding:6px;overscroll-behavior:contain}
.gx-asset{display:flex;align-items:center;gap:10px;width:100%;text-align:left;padding:8px;border-radius:10px;border:1px solid transparent;background:none;color:var(--fg);cursor:pointer;font:inherit}
.gx-asset:hover:not(:disabled){background:rgba(255,255,255,.04)}.gx-asset:disabled{opacity:.45;cursor:not-allowed}
.gx-asset.on{background:rgba(255,138,61,.12);border-color:rgba(255,138,61,.5)}
.gx-an{flex:1;min-width:0}.gx-an b{display:block;font-size:13.5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.gx-an small{font-size:12px;color:var(--muted)}
.gx-add{flex:none;width:26px;height:26px;border-radius:50%;display:grid;place-items:center;border:1px solid var(--ln);color:var(--muted);font-weight:800}.gx-asset.on .gx-add{background:var(--o);border-color:var(--o);color:#1b0e04}
.gx-mid{position:sticky;top:76px}
.gx-tray{background:linear-gradient(180deg,rgba(255,138,61,.07),transparent 50%),var(--pn);border:1px solid rgba(255,138,61,.35);border-radius:16px;padding:14px;display:grid;gap:12px}
.gx-recv h4{margin:0 0 6px;font:800 12px var(--sans);text-transform:uppercase;letter-spacing:.06em;color:var(--gd)}
.gx-ti{display:flex;align-items:center;gap:8px;padding:6px 0;border-bottom:1px solid var(--l2);font-size:13.5px}.gx-ti>span:nth-child(2){flex:1;min-width:0}.gx-ti small{color:var(--muted)}
.gx-x{flex:none;width:26px;height:26px;border-radius:50%;border:1px solid var(--ln);background:none;color:var(--muted);cursor:pointer;font-size:15px;line-height:1}
.gx-pko{display:flex;flex-wrap:wrap;gap:4px;margin-top:4px}.gx-pko select,.gx-ti .gx-dest{font-size:12px;padding:4px 6px}
.gx-legal{border-radius:12px;padding:10px 12px;font-size:13px;display:grid;gap:4px}.gx-legal.ok{background:var(--good-bg)}.gx-legal.ok b{color:var(--good)}.gx-legal.bad{background:var(--bad-bg)}.gx-legal.bad b{color:var(--bad)}
.gx-legal span{color:var(--muted);font-size:12.5px}.gx-legal ul,.gx-bad{margin:4px 0 0;padding-left:18px;font-size:12.5px}.gx-legal li.bad,.gx-bad li{color:var(--bad)}.gx-legal li.warn{color:var(--warn)}
.gx-ans{border:1px solid var(--l2);border-radius:12px;padding:12px}.gx-ans.me{opacity:.92}
.gx-op{display:block;font:600 11.5px/1.35 var(--sans);margin:1px 0}.gx-op.up{color:var(--good)}.gx-op.dn{color:#8fb8ff}
.gx-winrow{display:flex;flex-wrap:wrap;align-items:baseline;gap:2px 10px;margin-top:10px;padding-top:10px;border-top:1px solid var(--l2);font:700 13.5px var(--sans)}.gx-winrow b{margin-left:auto}.gx-winrow small{flex-basis:100%;font:400 12px var(--sans);color:var(--muted)}
.gx-meter{display:grid;gap:6px}.gx-mtop{display:flex;justify-content:space-between;align-items:baseline;font:700 13.5px var(--sans)}
.gx-mtop b{font:900 15px var(--sans)}.gx-mtop b.yes{color:var(--good)}.gx-mtop b.close{color:var(--warn)}.gx-mtop b.no{color:var(--bad)}
.gx-mbar{position:relative;display:flex;height:12px;border-radius:999px;overflow:visible;background:rgba(255,255,255,.05)}
.gx-mbar i{display:block;height:100%}.mz-no{width:55.9%;background:linear-gradient(90deg,rgba(255,107,107,.55),rgba(255,107,107,.25));border-radius:999px 0 0 999px}.mz-close{width:14.7%;background:rgba(242,193,78,.4)}.mz-yes{flex:1;background:linear-gradient(90deg,rgba(79,209,139,.35),rgba(79,209,139,.7));border-radius:0 999px 999px 0}
.gx-mk{position:absolute;top:-5px;width:6px;height:22px;margin-left:-3px;border-radius:3px;background:#fff;box-shadow:0 0 0 2px #0b1222,0 0 12px rgba(255,255,255,.6);transition:left .35s cubic-bezier(.2,.8,.2,1)}
.gx-mlab{position:relative;height:14px;font-size:11px;color:var(--faint)}.gx-mlab span{position:absolute;top:0}.gx-mlab span:nth-child(1){left:0}.gx-mlab span:nth-child(2){left:63.2%;transform:translateX(-50%)}.gx-mlab span:nth-child(3){right:0}
.gx-deep h5{margin:10px 0 2px;font:700 12.5px var(--sans);color:var(--text)}.gx-deep summary{color:var(--accent,#f08a3c)}.gx-nw{white-space:nowrap}.gx-gfoot{justify-content:flex-end}
.gx-dcta{display:grid;grid-template-columns:auto 1fr auto;grid-template-rows:auto auto;column-gap:14px;align-items:center;margin:0 0 16px;padding:14px 18px;border-radius:16px;border:1px solid rgba(255,138,61,.55);background:linear-gradient(135deg,rgba(255,138,61,.2),rgba(110,168,255,.08));color:var(--fg);text-decoration:none}
.gx-dcta>span{grid-row:1/3;font-size:28px}.gx-dcta b{font:800 17px var(--sans)}.gx-dcta small{grid-column:2;color:var(--muted)}.gx-dcta i{grid-row:1/3;grid-column:3;font:800 14px var(--sans);font-style:normal;color:#ffb27a}
.gx-dmv{display:flex;align-items:center;gap:5px;font-size:12px;color:var(--muted)}.gx-dmv i{width:14px;height:14px;border-radius:4px;border:1.5px solid var(--muted)}.gx-dmv i.on{background:var(--o);border-color:var(--o)}.gx-dmv span{margin-left:4px}
.gx-dhero{display:flex;gap:14px;align-items:flex-start;margin:14px 0;padding:16px 18px;border-radius:16px;border:1px solid var(--ln);background:var(--pn)}.gx-dhero h2{margin:0 0 4px;font:800 20px var(--sans)}.gx-dhero p{margin:0;color:var(--muted)}.gx-dk{font-size:30px}
.gx-vc{display:inline-block;white-space:nowrap;min-width:58px;text-align:center;padding:2px 6px;border-radius:7px;font:800 11.5px var(--sans)}.gx-vc.g{background:var(--good-bg);color:var(--good)}.gx-vc.y{background:rgba(243,207,107,.15);color:#f3cf6b}.gx-vc.r{background:var(--bad-bg);color:var(--bad)}
.gx-dres{max-width:640px;margin:10px auto;padding:20px 22px;border-radius:18px;border:1px solid var(--ln);background:linear-gradient(160deg,color-mix(in srgb,var(--tc) 18%,transparent),transparent 55%),var(--pn)}
.gx-dres-h{display:flex;gap:12px;align-items:center}.gx-dres-h b{display:block;font:800 18px var(--sans)}.gx-dres-h small{color:var(--muted)}
.gx-blocks{font-size:34px;letter-spacing:4px;margin:6px 0 8px}.gx-shr{gap:10px;margin-bottom:10px}.gx-dres-s{display:flex;align-items:baseline;gap:8px;margin:14px 0 2px}.gx-dres-s b{font:900 64px/1 var(--sans)}.gx-dres-s i{color:var(--muted);font-style:normal}.gx-dres-s .gx-letter{margin-left:10px;align-self:center}
.gx-streak{margin:0 0 10px;font-size:22px}.gx-streak b{font-size:24px}.gx-dres-p{margin:4px 0 6px;color:var(--muted)}.gx-dres-p b{color:var(--fg)}.gx-curve{width:100%;height:auto;color:var(--muted);margin-bottom:6px}
.gx-dres-k{display:grid;grid-template-columns:auto 1fr;gap:5px 12px;font-size:13px;margin:8px 0}.gx-dres-k span{color:var(--muted)}
.gx-best{margin-top:12px;padding:10px 12px;border:1px dashed var(--ln);border-radius:12px}.gx-best summary{cursor:pointer;font-weight:700}
.gx-drules{display:grid;grid-template-columns:repeat(4,1fr);gap:10px;margin:0 0 14px}@media(max-width:900px){.gx-drules{grid-template-columns:1fr 1fr}}
.gx-drules>div{padding:12px 14px;border-radius:14px;border:1px solid var(--ln);background:var(--pn);display:flex;flex-direction:column;gap:3px}
.gx-drules>div.ok{border-color:var(--good)}.gx-drules span{font:800 11px var(--sans);text-transform:uppercase;letter-spacing:.07em;color:var(--o)}
.gx-drules b{font:800 17px/1.2 var(--sans)}.gx-drules i{font-style:normal;font-size:12.5px;color:var(--muted)}.gx-drules small{font-size:12px;color:var(--muted);margin-top:4px;line-height:1.35}
.gx-dwarn{margin:8px 0;padding:8px 10px;border-radius:10px;background:var(--bad-bg);color:var(--bad);font-size:13px}
.gx-pracb{margin:12px 0 0;padding:7px 10px;border-radius:9px;border:1px dashed var(--muted);font:700 12px var(--sans);color:var(--muted);letter-spacing:.03em}
.gx-pracc{font:800 10px var(--sans);font-style:normal;padding:2px 6px;border-radius:5px;background:var(--muted);color:var(--pn,#0f1729);letter-spacing:.06em}
.gx-endbar{display:flex;flex-wrap:wrap;align-items:center;gap:12px 16px;margin:0 0 18px;padding:14px 18px;border-radius:16px;border:1px solid color-mix(in srgb,var(--tc) 55%,var(--ln));background:linear-gradient(120deg,color-mix(in srgb,var(--tc) 26%,transparent),rgba(255,138,61,.10) 70%,transparent),var(--pn);box-shadow:0 10px 30px rgba(0,0,0,.25)}
.gx-endt{display:flex;flex-direction:column;gap:2px;min-width:0}.gx-endt b{font:800 17px var(--sans)}.gx-endt small{color:var(--muted);font-size:12.5px}
.gx-endb{margin-left:auto;display:flex;gap:10px;flex-wrap:wrap;align-items:center}@media(max-width:640px){.gx-endb{margin-left:0;width:100%}.gx-endb .gx-btn{flex:1;justify-content:center}}
.gx-dload{max-width:520px;margin:30px auto;text-align:center}
.gx-blk{display:inline-block;margin-left:6px;padding:1px 6px;border-radius:9px;font-size:11px;font-weight:700;background:rgba(245,166,35,.18);color:#f5a623;vertical-align:middle}
.gx-blkbar{margin:10px 0 4px;padding:8px 10px;border:1px dashed rgba(245,166,35,.5);border-radius:10px;font-size:13px}.gx-blkbar small{display:block;opacity:.75;margin-top:2px}
.gx-btn.on{border-color:#f5a623;color:#f5a623}.gx-cpanel .gx-own{display:block;width:100%;margin-top:8px;border-style:dashed}.gx-flash{animation:gxFlash 1.2s ease-out}@keyframes gxFlash{0%{box-shadow:0 0 0 3px var(--ta,#ffb37a)}100%{box-shadow:0 0 0 0 transparent}}.gx-blink{outline:3px solid transparent;outline-offset:2px;animation:gxBlink 1.1s ease-in-out infinite}@keyframes gxBlink{0%,100%{outline-color:transparent;filter:brightness(1)}50%{outline-color:var(--ta,#ffb37a);filter:brightness(1.3)}}@media (prefers-reduced-motion:reduce){.gx-blink{animation:none;outline-color:var(--ta,#ffb37a)}}.gx-atabs{display:flex;gap:4px;margin:0 0 8px;background:linear-gradient(rgba(255,255,255,.04),rgba(255,255,255,.04)),var(--pn);box-shadow:0 -8px 0 var(--pn);border-radius:10px;padding:3px;position:sticky;top:0;z-index:2}.gx-atabs button{flex:1;border:0;background:none;color:var(--muted);font:700 12.5px var(--sans);padding:6px;border-radius:8px;cursor:pointer}.gx-atabs button.on{background:#2a2f3a;color:var(--text)}.gx-atabs i{font-style:normal;background:#f08a3c;color:#111;border-radius:999px;padding:0 6px;margin-left:4px;font-size:11px}.gx-sidetabs{display:none;gap:6px;margin-bottom:10px}.gx-sidetabs button{flex:1;border:1px solid var(--l2);background:none;color:var(--muted);font:700 13px var(--sans);padding:8px;border-radius:10px;cursor:pointer}.gx-sidetabs button.on{background:rgba(240,138,60,.15);border-color:#f08a3c;color:var(--text)}@media (max-width:640px){.gx-sidetabs{display:flex}.gx-board .gx-side:not(.cur){display:none}}.gx-sub2{margin:3px 0 2px;padding-left:16px;list-style:disc}.gx-sub2 li{margin:1px 0;color:var(--muted);font-size:12.5px}.gx-why>li{margin:7px 0}.gx-whyd>summary,.gx-deep>summary,.gx-math>summary{display:inline-flex;align-items:center;gap:6px;list-style:none;cursor:pointer;margin:10px 0 4px;padding:7px 14px;border-radius:999px;font:800 13px var(--sans)!important;letter-spacing:.01em}.gx-whyd>summary::-webkit-details-marker,.gx-deep>summary::-webkit-details-marker,.gx-math>summary::-webkit-details-marker{display:none}.gx-whyd>summary::before,.gx-deep>summary::before,.gx-math>summary::before{content:'▸'}.gx-whyd[open]>summary::before,.gx-deep[open]>summary::before,.gx-math[open]>summary::before{content:'▾'}.gx-whyd>summary{background:rgba(240,138,60,.16);border:1px solid rgba(240,138,60,.6);color:#ffb070!important}.gx-deep>summary{background:rgba(110,170,255,.14);border:1px solid rgba(110,170,255,.55);color:#9cc4ff!important}.gx-math>summary{background:rgba(120,220,160,.12);border:1px solid rgba(120,220,160,.5);color:#8fe0b0!important}.gx-fix{margin:10px 0;padding:10px 12px;border:1px solid rgba(240,200,80,.45);background:rgba(240,200,80,.06);border-radius:12px}.gx-fix h5{margin:0 0 4px;font:800 13.5px var(--sans);color:#f3cf6b}.gx-fixi{display:flex;align-items:center;gap:10px;justify-content:space-between;padding:7px 0;border-top:1px solid var(--l2)}.gx-fixi span{display:flex;flex-direction:column}.gx-fixi small{color:var(--muted);font-size:12px}.gx-asort{margin:0 0 8px}.gx-asort .gx-seg button{padding:4px 9px;font-size:11.5px}.gx-sth{cursor:pointer;user-select:none;white-space:nowrap}.gx-sth.on{color:#f08a3c}.gx-stw{max-height:620px;overflow:auto}.gx-notes{margin-top:12px}.gx-bhead .gx-btn.pri{margin-left:auto}.gx-notes2{margin:6px 0 2px;padding-left:2px;list-style:none}.gx-notes2 li{margin:4px 0}.gx-goals{display:flex;flex-direction:column;gap:10px}.gx-goal{padding:8px 10px;border:1px solid var(--l2);border-radius:10px}.gx-goal.ok{border-color:rgba(95,211,148,.6);background:rgba(95,211,148,.06)}.gx-gh{display:flex;gap:8px;align-items:center}.gx-gh i{margin-left:auto;font-style:normal;color:var(--muted);font-size:12.5px}.gx-gbar{height:7px;border-radius:99px;background:rgba(255,255,255,.07);margin:6px 0 3px;overflow:hidden}.gx-gbar i{display:block;height:100%;background:linear-gradient(90deg,#f08a3c,#f3cf6b);border-radius:99px}.gx-goal.ok .gx-gbar i{background:#5fd394}.gx-goal small{color:var(--faint);font-size:11.5px}.gx-cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(130px,1fr));gap:8px}.gx-cbac{border:1px dashed var(--l2);border-radius:10px;padding:8px;font-size:12.5px;color:var(--faint);display:flex;gap:6px;align-items:center}.gx-cbac.on{border:1px solid rgba(240,138,60,.55);background:rgba(240,138,60,.07);color:var(--text);display:block}.gx-cbac.on summary{cursor:pointer;list-style:none;display:flex;gap:6px}.gx-cbac.on summary::-webkit-details-marker{display:none}.gx-cbac ul{margin:6px 0 0;padding-left:16px;color:var(--muted)}.gx-dlb{margin:0 0 10px;padding:10px 14px;border-radius:12px;border:1px solid rgba(243,207,107,.5);background:rgba(243,207,107,.08)}.gx-dlb.hot{border-color:#ff7b72;background:rgba(255,123,114,.1);animation:gxp 1.6s ease-in-out infinite}@keyframes gxp{50%{box-shadow:0 0 0 4px rgba(255,123,114,.15)}}.gx-tkh{font-size:13.5px}.gx-ticker{max-height:320px;overflow:auto;display:flex;flex-direction:column;gap:4px;margin:0 0 10px;padding:8px 12px;border-radius:12px;background:rgba(255,123,114,.07);border:1px solid rgba(255,123,114,.35);font-size:13px}.gx-bals{margin:8px 0;padding:10px 12px;border:1px solid var(--l2);border-radius:12px}.gx-bals h5{margin:0 0 6px;font:800 13px var(--sans)}.gx-bals small{color:var(--faint);font-size:11.5px}.gx-bal{margin:6px 0}.gx-balh{display:flex;gap:8px;flex-wrap:wrap;align-items:baseline;font-size:12.5px}.gx-balh span{color:var(--muted)}.gx-balh em{margin-left:auto;font-style:normal;font-size:12px}.gx-balbar{position:relative;height:10px;border-radius:99px;background:rgba(255,255,255,.06);margin-top:4px}.gx-balbar i{position:absolute;left:0;top:0;bottom:0;border-radius:99px}.gx-balbar i.ok{background:rgba(95,211,148,.35)}.gx-balbar i.in{background:#79b8ff;height:4px;top:3px}.gx-balbar i.in.over{background:#ff7b72}.gx-call{border-color:rgba(121,184,255,.6)!important;background:rgba(121,184,255,.07)!important;animation:gxring .5s ease-in-out 2}@keyframes gxring{25%{transform:rotate(-.6deg)}75%{transform:rotate(.6deg)}}.gx-callh{font-size:15px;margin-bottom:4px}.gx-star{display:flex!important;align-items:center;gap:6px;margin-top:3px}.gx-star .gx-ovr{transform:scale(.85)}.gx-reveal{text-align:center;margin:12px auto 16px;max-width:760px}.gx-cards.fin{justify-content:center}.gx-final .gx-letter.big{animation:gxpop .9s cubic-bezier(.2,1.6,.4,1) both}@keyframes gxpop{0%{transform:scale(.2);opacity:0}100%{transform:scale(1);opacity:1}}.gx-capped{scrollbar-width:thin}.gx-capped .gx-ch{position:sticky;top:-14px;z-index:3;background:var(--pn,var(--card,#151a24))}#gx-ring{position:fixed;left:50%;top:14px;transform:translate(-50%,-140%);transition:transform .35s cubic-bezier(.2,1.4,.4,1);z-index:60}#gx-ring.on{transform:translate(-50%,0)}.gx-ringc{display:flex;align-items:center;gap:10px;padding:10px 12px;border-radius:16px;background:#1b2433;border:1px solid rgba(121,184,255,.7);box-shadow:0 10px 30px rgba(0,0,0,.5);max-width:94vw}.gx-ringc small{display:block;color:var(--muted)}.gx-ringi{font-size:22px;animation:gxbuzz .4s linear infinite}@keyframes gxbuzz{25%{transform:rotate(-14deg)}75%{transform:rotate(14deg)}}.gx-cpanel{margin-top:8px;padding:8px 10px;border:1px dashed rgba(121,184,255,.5);border-radius:10px;display:flex;flex-wrap:wrap;gap:6px;align-items:center}.gx-cpanel>b{width:100%;font-size:13px}.gx-cpanel small{opacity:.75;margin-left:4px}.gx-cpanel>small{width:100%}.gx-gmsay{margin:6px 0;padding:6px 10px;border-radius:10px;background:rgba(121,184,255,.08);font-style:italic}.gx-pat{font-size:12px;color:var(--muted);white-space:nowrap}.gx-patrow{margin:6px 2px;font-size:12.5px}.gx-hang{border-color:rgba(255,123,114,.7)!important}.gx-score{display:inline-flex;flex-direction:column;align-items:center;justify-content:center;margin:0 10px 0 2px}.gx-score b{font:900 24px/1 var(--sans)}.gx-score i{font-style:normal;font-size:11px;color:var(--muted)}.gx-bigscore{position:relative;width:170px;height:170px;margin:6px auto 4px}.gx-bsn{position:absolute;inset:0;display:flex;flex-direction:column;align-items:center;justify-content:center}.gx-bsn b{font:900 52px/1 var(--sans)}.gx-bsn i{font-style:normal;color:var(--muted);font-size:14px}.gx-ring{animation:gxfill 1.4s ease-out both}@keyframes gxfill{from{stroke-dashoffset:var(--c)}}.gx-bsm{text-align:center;margin:4px 0}.gx-bsl{max-width:320px;margin:6px auto 10px;text-align:left}#gx-ask{position:fixed;inset:0;display:none;place-items:center;background:rgba(3,6,14,.6);z-index:80}#gx-ask.on{display:grid}.gx-askc{max-width:420px;margin:16px;padding:18px;border-radius:16px;background:#121a2c;border:1px solid var(--l2);box-shadow:0 20px 60px rgba(0,0,0,.5)}.gx-askc p{margin:0 0 14px;line-height:1.5}.gx-tray{min-height:380px;align-content:start}.gx-tgets{display:grid;gap:10px}.gx-tact{position:sticky;top:0;z-index:4;padding:8px 0;background:linear-gradient(180deg,var(--pn,#0f1729) 70%,transparent);align-items:center}.gx-legal-chip{font-size:12px;padding:3px 9px;border-radius:999px;margin-left:auto}.gx-legal-chip.ok{background:rgba(95,211,148,.12);color:#5fd394}.gx-legal-chip.bad{background:rgba(255,123,114,.12);color:#ff7b72}.gx-checks>summary{cursor:pointer;font:700 13px var(--sans);color:var(--muted);padding:4px 0}.gx-empty{padding:40px 6px;text-align:center}@media (min-width:1001px){.gx-mid{max-height:calc(100vh - 90px);overflow:auto;scrollbar-width:thin}}.gx-sth i{font-style:normal;margin-left:3px;opacity:.55;font-size:10px}.gx-sth.on i{opacity:1}.gx-tot td{border-top:1px solid var(--l2)}.gx-none{padding:14px;border:1px dashed var(--l2);border-radius:10px;text-align:center;margin-top:10px}.gx-none b{font-size:15px}.gx-boxw{display:grid;grid-template-columns:1fr 1fr;gap:10px;padding:8px 0 12px}.gx-boxw .gx-sub{grid-column:1/-1;margin:0}.gx-box td,.gx-box th{padding:3px 6px;font-size:12px}@media(max-width:700px){.gx-boxw{grid-template-columns:1fr}}.gx-min{width:58px;text-align:right;padding:4px 6px}.gx-rot tr.set td{background:rgba(110,168,255,.07)}#gx-deal{position:fixed;inset:0;display:none;place-items:center;background:rgba(3,6,14,.65);z-index:85;overflow:auto;padding:16px}#gx-deal.on{display:grid}.gx-dbc{position:relative;max-width:640px;width:100%;padding:20px 22px;border-radius:16px;background:#121a2c;border:1px solid rgba(95,211,148,.55);box-shadow:0 20px 60px rgba(0,0,0,.55);max-height:calc(100vh - 32px);overflow:auto}.gx-dbc h3{margin:0 0 4px;font:900 22px var(--sans)}.gx-db-x{position:absolute;top:10px;right:12px;width:34px;height:34px;border-radius:50%;border:1px solid var(--l2);background:rgba(255,255,255,.05);color:var(--text);font-size:20px;cursor:pointer}.gx-db-x:hover{background:rgba(255,255,255,.12)}.gx-db-sides{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:12px;margin:12px 0}.gx-db-sides h5,.gx-db-why h5{margin:0 0 6px;font:800 13.5px var(--sans);display:flex;align-items:center;gap:8px}.gx-db-list{list-style:none;margin:0;padding:0;display:grid;gap:6px}.gx-db-list li{display:flex;align-items:center;gap:7px;font-size:13.5px}.gx-db-list small{color:var(--muted)}.gx-db-why{margin-top:12px;padding-top:10px;border-top:1px solid var(--l2)}.gx-db-why ul{margin:0;padding-left:2px;list-style:none}.gx-db-why li{margin:5px 0;font-size:13.5px}.gx-db-why p{margin:4px 0;font-size:13.5px}.gx-db-full{margin-top:8px;font-size:13.5px}.gx-dbc{overscroll-behavior:contain}.gx-rr{display:grid;grid-template-columns:34px minmax(0,1fr) minmax(0,1.15fr);gap:8px;align-items:center;padding:6px 0;border-bottom:1px solid var(--l2)}.gx-rr.st .gx-rs{background:rgba(240,138,60,.18);color:#ffb070}.gx-rs{font:800 11px var(--mono,monospace);text-align:center;padding:3px 0;border-radius:6px;background:rgba(255,255,255,.05);color:var(--muted)}.gx-rn{display:flex;flex-direction:column;min-width:0}.gx-rn b,.gx-rn select{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.gx-rn small{color:var(--faint);font-size:11px;line-height:1.3}.gx-rr>*{min-width:0}.gx-sl{min-width:0;display:block}.gx-ssel{padding:3px 6px;font-weight:700;width:100%;min-width:0;max-width:100%}.gx-sl{width:100%;accent-color:#f08a3c}.gx-rm{text-align:right;font-variant-numeric:tabular-nums}.gx-rtot{position:relative;padding:8px 10px;border-radius:10px;border:1px solid var(--l2);margin:6px 0 4px;overflow:hidden;display:flex;flex-wrap:wrap;gap:4px 10px;align-items:baseline}.gx-rtot span{font-size:12.5px;color:var(--muted)}.gx-rtot i{position:absolute;left:0;bottom:0;height:3px;width:var(--w);background:#f08a3c}.gx-rtot.ok{border-color:rgba(95,211,148,.6)}.gx-rtot.ok i{background:#5fd394}.gx-rtot.off{border-color:rgba(243,207,107,.6)}.gx-ntags{display:flex;flex-wrap:wrap;gap:4px;margin:3px 0 2px}.gx-ntag{font:700 10.5px var(--sans);padding:2px 7px;border-radius:999px;background:rgba(95,211,148,.12);border:1px solid rgba(95,211,148,.4);color:#7ee0a8;white-space:nowrap}.gx-capg{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.25fr);gap:14px;align-items:start;margin-bottom:14px}@media(min-width:901px){.gx-capg>div>section+section{margin-top:14px}.gx-sumkv{border-top:1px solid rgba(255,255,255,.08);margin-top:10px;padding-top:10px}}@media(max-width:900px){.gx-capg{grid-template-columns:1fr}}.gx-pkgrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:8px}.gx-pkc{display:flex;gap:8px;align-items:center;padding:8px 10px;border:1px solid var(--l2);border-radius:10px;background:rgba(255,255,255,.02)}.gx-pkc span:last-child{display:flex;flex-direction:column;min-width:0}.gx-pkc small{color:var(--muted);font-size:11.5px}.gx-gqb{border:1px solid var(--l2);background:rgba(255,255,255,.04);color:var(--text);font:700 13px var(--sans);padding:7px 12px;border-radius:999px;cursor:pointer}.gx-gqb.on,.gx-gqb:hover{border-color:#f08a3c}.gx-gq{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin:8px 0 0;padding:10px 12px;border:1px solid var(--l2);border-radius:12px;background:rgba(255,255,255,.03)}.gx-gq span{font-size:13px;padding:4px 10px;border-radius:999px;background:rgba(255,255,255,.04)}.gx-gq span.ok{background:rgba(95,211,148,.1)}.gx-gq i{font-style:normal;color:var(--muted)}.gx-caph{margin-top:8px;padding:8px 10px;border-radius:10px;background:rgba(243,207,107,.06);border:1px solid rgba(243,207,107,.35);display:grid;gap:6px;font-size:13px}.gx-capo{display:flex;gap:8px;align-items:center;justify-content:space-between}.gx-capo small{display:block;color:var(--muted)}.gx-owner{margin-top:8px;padding:8px 10px;border-radius:10px;border:1px dashed var(--l2);display:flex;gap:8px;align-items:center;justify-content:space-between;flex-wrap:wrap;font-size:13px}.gx-owner.ok{border:1px solid rgba(255,138,61,.6);background:rgba(255,138,61,.08)}.gx-owner.no{border:1px solid rgba(255,123,114,.5);background:rgba(255,123,114,.07)}.gx-whyd{margin-top:8px}.gx-math{margin-top:6px}.gx-math summary{cursor:pointer;font:600 12px var(--sans);color:var(--faint)}.gx-statbox{display:flex;flex-wrap:wrap;gap:8px;margin:8px 0}.gx-statbox span{background:rgba(255,255,255,.04);border:1px solid var(--l2);border-radius:10px;padding:6px 10px;min-width:84px}.gx-statbox i{display:block;font-style:normal;font-size:11px;color:var(--muted)}.gx-statbox b{font-size:15px}.gx-whyd summary{cursor:pointer;font:700 12.5px var(--sans);color:var(--muted)}
.gx-why-h{margin:8px 0 4px;font-weight:600;font-size:13.5px;line-height:1.45}
.gx-why{margin:0;padding-left:0;list-style:none;display:grid;gap:6px;font-size:13px;line-height:1.45}.gx-why li{padding-left:10px;border-left:2px solid var(--ln)}.gx-why-h b{font-weight:800}.gx-why li b{margin-right:4px}
.gx-reply{border-radius:12px;padding:12px;font-size:13.5px}.gx-reply.no{background:var(--bad-bg)}.gx-reply.close{background:var(--warn-bg)}.gx-reply p{margin:6px 0 0}
.gx-more{border-top:1px solid var(--l2);padding-top:8px}.gx-more summary{cursor:pointer;font:700 12.5px var(--sans);color:var(--muted)}.gx-moreb{display:grid;gap:8px;margin-top:8px}
.gx-offers{display:grid;gap:8px;margin-top:10px}
.gx-offer{display:flex;align-items:center;gap:10px;padding:10px;border:1px solid var(--ln);border-radius:12px;background:rgba(255,255,255,.02)}.gx-offer>span:nth-child(2){flex:1;min-width:0}.gx-offer b{display:block;font-size:13.5px}.gx-offer small{color:var(--muted);font-size:12px}
.gx-seg{display:inline-flex;border:1px solid var(--ln);border-radius:999px;padding:3px;gap:2px}.gx-seg button{font:700 12.5px var(--sans);padding:6px 12px;border-radius:999px;border:0;background:none;color:var(--muted);cursor:pointer}.gx-seg button.on{background:rgba(255,255,255,.1);color:var(--fg)}
.gx-fit{display:inline-block;min-width:44px;padding:3px 6px;border-radius:6px;text-align:right;font-weight:700;background:linear-gradient(90deg,rgba(79,209,139,.3) var(--w),rgba(255,255,255,.05) var(--w))}
.gx-sign{border:1px solid rgba(255,138,61,.45);border-radius:14px;padding:14px;margin:12px 0;background:rgba(255,138,61,.05)}
.gx-wk{border:1px solid var(--l2);border-radius:12px;padding:10px 12px;margin-top:10px}.gx-wk.cur{border-color:rgba(255,138,61,.55);background:rgba(255,138,61,.05)}.gx-wk.after{opacity:.55}
.gx-wkh{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:6px}
.gx-games{display:grid;gap:2px}
.gx-g{display:grid;grid-template-columns:110px 34px minmax(0,1fr) auto;gap:10px;align-items:center;padding:6px 0;font-size:13.5px}
.gx-gd{color:var(--muted);font-size:12.5px}.gx-go small{display:block;color:var(--faint);font-size:11.5px}.gx-gr2{text-align:right}.gx-gr2 small{color:var(--muted)}
.gx-g.w .gx-gr2 b{color:var(--good);font-size:15px}.gx-g.l .gx-gr2 b{color:var(--bad);font-size:15px}
.gx-newsl{display:grid;gap:10px;max-height:640px;overflow:auto}
.gx-news{border:1px solid var(--l2);border-radius:12px;padding:10px 12px;font-size:13.5px}.gx-news.sm{display:flex;gap:8px;align-items:center;border:0;border-bottom:1px solid var(--l2);border-radius:0;padding:6px 0;font-size:13px}
.gx-nh{display:flex;align-items:center;gap:6px;margin-bottom:6px}.gx-nh>b{font:800 11px var(--sans);letter-spacing:.08em;color:var(--o);margin-right:4px}
.gx-nd{color:var(--faint);font-size:12px;min-width:46px}.gx-nl{padding:2px 0}.gx-nl b{color:var(--muted);font-weight:600}
.gx-foot{display:flex;flex-wrap:wrap;gap:12px;align-items:center;margin-top:18px}
.gx-pick{text-align:center;padding:18px 10px 4px}.gx-pick h2,.gx-final h2{font:900 34px/1.1 var(--sans);margin:0 0 8px}.gx-pick p{max-width:680px;margin:0 auto;color:var(--muted);line-height:1.55}
.gx-teams.big{grid-template-columns:repeat(auto-fill,minmax(230px,1fr))}
.gx-final{text-align:center;padding:20px 10px}.gx-final .gx-logo{margin:0 auto 10px;width:60px;height:60px;font-size:16px}.gx-final p{color:var(--muted);max-width:620px;margin:0 auto}
.gx-toast{position:fixed;left:50%;bottom:22px;transform:translate(-50%,30px);opacity:0;pointer-events:none;z-index:50;max-width:min(560px,92vw);padding:12px 18px;border-radius:12px;background:#1b2540;border:1px solid var(--ln);color:var(--fg);font:600 14px var(--sans);box-shadow:0 14px 40px rgba(0,0,0,.45);transition:all .25s}
.gx-toast.good,.gx-toast.bad,.gx-toast.show{opacity:1;transform:translate(-50%,0)}.gx-toast.good{border-color:var(--good)}.gx-toast.bad{border-color:var(--bad)}
@media (max-width:1000px){.gx-board{grid-template-columns:minmax(0,1fr) minmax(0,1fr)}.gx-board .gx-mid{grid-column:1/-1;order:9!important;position:static}.gx-tiles{grid-template-columns:repeat(3,minmax(0,1fr))}.gx-two,.gx-home{grid-template-columns:minmax(0,1fr)}}
@media (max-width:640px){.gx-board,.gx-board.n3{grid-template-columns:minmax(0,1fr)}.gx-assets{max-height:340px}.gx-tiles{grid-template-columns:repeat(2,minmax(0,1fr))}.gx-acts{margin-left:0;width:100%}.gx-acts .gx-btn{flex:1;justify-content:center}.gx-g{grid-template-columns:84px 30px minmax(0,1fr) auto}.gx-in{min-width:0;width:100%}.hide-s{display:none}}
@media (max-width:420px){.hide-xs{display:none}}
@media (prefers-reduced-motion:reduce){.gx-mk,.gx-toast{transition:none}}
`;
  document.head.appendChild(s);
})();

// ---------- v3 (12/3): tabs like a franchise mode. Home, Roster, Trade, Free agents, Schedule, League ----------
// Same engine and rules as v2. What changed is how it's shown: one job per tab, a 0 to 99 rating, and trade answers in
// plain words (which players, how much value) instead of a bare number in "firsts".
// ---------- 12/6 Jacob: small ⓘ next to real CBA terms keeps screens clean; tap it for two lines and a link to the full guide
const GL = {
  cap: ['Salary cap', () => `${m1(D.cap)}. Under it, a team can sign or trade for players using cap room. Over it, trades have to match salaries.`],
  tax: ['Luxury tax', () => `${m1(D.tax)}. Every $1 of payroll over it costs $1 or more in tax. The rate jumps to $3.50 about $12M over, and repeat taxpayers start at $3.`],
  a1: ['1st apron', () => `${m1(D.a1)}. Aprons count a little more than the tax does: they add bonuses a player isn't expected to hit. Over it, a team can't take back more salary than it sends in a trade, can't do sign and trades, and gets a smaller mid-level exception.`],
  a2: ['2nd apron', () => `${m1(D.a2)}. Over it, a team can't combine salaries in a trade or send cash, and its 1st round pick 7 years out gets frozen.`],
  match: ['Salary matching', () => 'Over the cap, the salary you take back in a trade has to be close to what you send out. That is why trades often include extra contracts.'],
  dead: ['Dead money', () => 'Salary still owed to a player you waived or bought out. It stays on your books and counts toward the cap and the tax.'],
  hard: ['Hard cap', () => 'Some moves lock a team under an apron for the rest of the season. Once hard capped, it can never go over that line, no matter what.'],
  min: ['Minimum contract', () => 'The smallest deal a player can sign. Any team can always sign a player to the minimum, even way over the cap.'],
  buyout: ['Buyout', () => 'The team and player agree to end the contract for less money. What the team still pays counts as dead money.'],
  stepien: ['Stepien rule', () => 'A team can never be without a 1st round pick in two drafts in a row, so some picks can\'t be traded.'],
  req: ['Trade request', () => 'A player asks to be moved. Every team knows you have to deal him, so they offer less.'],
  tpe: ['Trade exception', () => 'When a team sends out more salary than it takes back, it can get a trade exception for the difference. For a year it can use it to take in a player without sending salary back.'],
  agg60: ['Recently traded players', () => 'A player a team just got in a trade can be flipped again by himself, but for two months he can\'t be packaged with other salaries. If he came by Dec 16, the wait ends the day before the deadline. Players taken into cap room don\'t have to wait.'],
  elig: ['Recently signed players', () => 'A free agent who signs or re-signs can\'t be traded for 3 months, or until Dec 15, whichever is later. If his own team was over the cap and gave him a raise above 20%, it\'s Jan 15.'],
  ntc: ['No-trade rights', () => 'A few players can veto any trade. Some negotiated a no-trade clause into their contract. Others got one automatically: a player who re-signs with his own team for one year (or one year plus an option) can veto trades all season, and so can a player whose team matched his offer sheet, for a year. If he agrees to a trade, he keeps the veto with his new team.'],
  cash: ['Cash in trades', () => `A team can send at most ${m1(D.cash_limit)} in cash in trades all season, and get at most that much. Teams over the 2nd apron can\'t send any.`],
  deadline: ['Trade deadline', () => 'After the deadline, no more trades for the rest of the season. Teams can still sign free agents and waive players.'],
  agg: ['Aggregation', () => 'Combining two or more contracts to match one bigger salary in a trade. Not allowed over the 2nd apron, or with a player acquired by trade in the last two months.'],
  roster: ['Roster limits', () => 'At most 15 players on standard deals, at least 14 in season (13 for up to two weeks). Waived players still count against the cap as dead money.'],
  room: ['Cap room', () => `The cap (${m1(D.cap)}) minus what a team owes. Room lets a team sign free agents or take in salary without matching.`],
  swap: ['Pick swap', () => 'The right to trade places with another team\'s pick if theirs lands higher. A team has to own its own pick that year to offer one.'] };
// 12/6 Jacob: put the ⓘ on trade rejection lines too. Finds up to 2 terms in a rule message and puts the button right after each
const TERMRX = [[/2nd apron/, 'a2'], [/1st apron/, 'a1'], [/Stepien rule/, 'stepien'], [/[Hh]ard cap(?:ped|s)?\b/, 'hard'], [/trade exception|the exception|exception/, 'tpe'],
  [/in the last (60 days|two months)/, 'agg60'], [/signed this offseason/, 'elig'], [/can veto/, 'ntc'], [/swap/, 'swap'], [/trade deadline/, 'deadline'], [/[Cc]ash/, 'cash'], [/too much salary|salary matching/, 'match'], [/minimum deal/, 'min'], [/luxury tax/, 'tax']];
const tiT = txt => { let n = 0, seen = {}; for (const [rx, k] of TERMRX) { if (n >= 2 || seen[k]) continue; const m = String(txt).match(rx); if (!m || /<button/.test(txt.slice(m.index, m.index + m[0].length))) continue;
  const at = m.index + m[0].length; txt = txt.slice(0, at) + ti(k) + txt.slice(at); n++; seen[k] = 1 } return txt };
const ti = k => GL[k] ? `<button type="button" class="gx-i" data-act="term" data-k="${k}" aria-label="What is ${GL[k][0]}?">i</button>` : '';
const stKey = (p, x = 0) => p + x >= D.a2 ? 'a2' : p + x >= D.a1 ? 'a1' : p >= D.tax ? 'tax' : 'cap';
const stI = (p, x = 0) => `${E.status(p, x)}${ti(stKey(p, x))}`;
function termPop(btn) {
  let o = $('#gx-term'); if (o && o.dataset.k === btn.dataset.k && o.classList.contains('on')) { o.classList.remove('on'); return }
  if (!o) { o = document.createElement('div'); o.id = 'gx-term'; o.setAttribute('role', 'dialog'); document.body.appendChild(o) }
  const [t, f] = GL[btn.dataset.k]; o.dataset.k = btn.dataset.k;
  o.innerHTML = `<b>${t}</b><p>${f()}</p><a href="how#cba">More in the CBA guide ▸</a>`;
  const r = btn.getBoundingClientRect(), w = Math.min(300, window.innerWidth - 20);
  o.style.width = w + 'px'; o.style.left = Math.max(10, Math.min(window.innerWidth - w - 10, r.left + r.width / 2 - w / 2)) + window.scrollX + 'px'; o.style.top = r.bottom + 8 + window.scrollY + 'px'; o.classList.add('on');
}
document.addEventListener('keydown', e => { if (e.key === 'Escape') { const o = $('#gx-term'); if (o) o.classList.remove('on') } });
const vm = v => Math.abs(v * E.FIRST_M) < .05 ? '$0' : (v >= 0 ? '+' : '−') + '$' + Math.abs(v * E.FIRST_M).toFixed(1) + 'M';   // value shown in dollars: $20M = one average first
const chance = v => 1 / (1 + Math.exp(-(v + 0.08) / 0.1));   // yes chance from a team's gain by its own goals: even = about 70%, a couple of 2nds short = about 15%
const OVR = imp => Math.max(50, Math.min(99, Math.round(75 + 3 * (imp || 0))));   // impact per 100 on a familiar scale: 0 (average) = 75, +5 = 90
const ovrCls = o => o >= 86 ? 'e' : o >= 80 ? 'g' : o >= 73 ? 'm' : 'l';
const ov = p => p.ovr != null ? p.ovr : OVR(p.imp);   // overall: how good he is, from box score production (build_ovr.py), ranked on a 0 to 99 scale
const outWhen = p => !p.out ? '' : p.out === 'away' ? 'Stepped away' : p.out === 'season' || p.out > '2027-04-11' ? 'Out for season' : `Out until ${fmtD(p.out)}`;
const outTag = p => p.out ? `<span class="gx-outt" title="${esc(outWhen(p))}${p.out_why ? ': ' + esc(p.out_why) : ''}. Valued by the games he'll actually play.">🚑 ${esc(outWhen(p))}</span>` : '';
const badge = p => { const o = ov(p); return `<span class="gx-ovr ${ovrCls(o)}${p.out ? ' out' : ''}" title="Overall ${o}: how good he is, from his production (scoring, efficiency, box score plus/minus) ranked against every player">${o}</span>` };
// need tags (Jacob 12/4): which of YOUR team's 3 weak spots a player is good at (top quarter of the league), shown under his name
const NEEDW = { 'Shot quality': ['🎯', 'Good looks'], 'Shot making': ['🔥', 'Shot making'], 'Shot quality allowed': ['🛡️', 'Shot defense'], 'Three point volume': ['🏹', '3pt volume'], 'Turnovers': ['🤲', 'Low turnovers'], 'Offensive rebounding': ['🔁', 'Off. boards'], 'Defensive rebounding': ['🧱', 'Def. boards'], 'Getting to the line': ['🎟️', 'Gets to the line'], 'Fouling': ['🧊', 'Doesn\'t foul'], 'Forcing turnovers': ['🖐️', 'Forces turnovers'] };
const SKI = ['💪', '🏹', '🔥', '🎁', '🛡️', '🧤', '🔁', '🧱'], capW = s => s[0].toUpperCase() + s.slice(1);
const needTags = p => { if (!G || !p || p.team === G.team || !p.skills) return '';
  if (p.sk && E.skRanks(G.team)) { const L = E.needsOf(G.team).filter(x => p.sk[x[0]] >= 83); return L.length ? `<span class="gx-ntags">${L.map(([i, r]) => `<span class="gx-ntag" title="Fixes one of your weak spots: ${E.SKN[i]} (your team is ${r}${ord(r)})">${SKI[i]} ${capW(E.SKN[i])}</span>`).join('')}</span>` : '' }
  const nd = (D.teams[G.team].needs || []).filter(n => (p.skills[n.need] ?? 0) >= .75);
  return nd.length ? `<span class="gx-ntags">${nd.map(n => `<span class="gx-ntag" title="Fixes one of your weak spots: ${esc(n.need)} (your team is ${n.rank}th)">${(NEEDW[n.need] || ['✓', n.need])[0]} ${esc((NEEDW[n.need] || ['', n.need])[1])}</span>`).join('')}</span>` : '' };
const statLine = p => p.box ? `${p.box.ppg} pts · ${p.box.rpg} reb · ${p.box.apg} ast${p.box.ts ? ` · ${Math.round(p.box.ts * 100)}% TS` : ''}` : 'no NBA stats yet';
const mktPay = p => p.value != null ? p.value : (o => { const X = [60, 70, 74, 78, 82, 86, 90, 93], Y = [2.3, 3, 6, 11, 20, 32, 46, 58]; if (o <= X[0]) return Y[0]; for (let i = 1; i < X.length; i++) if (o <= X[i]) return Y[i - 1] + (Y[i] - Y[i - 1]) * (o - X[i - 1]) / (X[i] - X[i - 1]); return Y[Y.length - 1] })(ov(p));   // what his production is worth a year (gm_tools: production ranked vs veterans, priced like the market)
const xCost = p => mktPay(p) / Math.max(p.sal, .5);   // production divided by cost: 1.0 = paid exactly what he produces
const contractWord = p => { const r = p.sal / mktPay(p); return r <= .6 ? 'a bargain contract' : r <= .85 ? 'a good contract' : r <= 1.25 ? 'a fair contract' : r <= 1.7 ? 'an overpaid contract' : 'a badly overpaid contract' };
const impactWord = imp => imp >= 3 ? 'his team plays much better with him on the floor' : imp >= 1 ? 'his team plays better with him on the floor' : imp >= -1 ? 'his team plays about the same with or without him' : 'his team plays worse with him on the floor';
const dealWord = v => v >= .5 ? 'a great deal' : v >= .15 ? 'a good deal' : v >= -.15 ? 'about even' : v >= -.5 ? 'a bit of an overpay' : 'a big overpay';
const nick = t => NM[t].replace(/^(Los Angeles|LA|New York|New Orleans|Oklahoma City|San Antonio|Golden State|Portland Trail) /, '').split(' ').slice(-1)[0];
const STANCE = { Buy: 'Buying', Hold: 'Holding', Sell: 'Selling' };
const STAGE = { Buy: ['🏆 Contending', 'You are contending', ['Wins this season', 'Title odds', 'Proven players']], Hold: ['⚖️ Holding', 'You are holding', ['Staying competitive', 'Fair value', 'Flexibility']], Sell: ['🌱 Rebuilding', 'You are rebuilding', ['Picks', 'Young players', 'Clean books']] };   // 12/6 Jacob: show the team's stage in the job box
const GOAL_SHORT = { Buy: 'Win now', Hold: 'Stay flexible', Sell: 'Build for later' };
const thru = p => p.years > 1 ? `thru ${String(2026 + p.years).slice(2)}` : 'expiring';
const shortPick = l => l.split(' (')[0].replace(/ · own$/, '');
function worthWords(v) { v = Math.abs(v); return v < .1 ? 'about a late 2nd round pick' : v < .25 ? 'about one 2nd round pick' : v < .45 ? 'about a couple of 2nds' : v < .75 ? 'about half a first round pick' : v < 1.5 ? 'about one first round pick' : `about ${Math.max(2, Math.round(v))} first round picks` }
const VAL_NOTE = 'Value is in dollars, judged by each team\'s own goal: what a player should give this team over the next six seasons, with contracts counting for role players. Everything is converted at about $20M per average first round pick.';

// plain reasons for one team's answer: which players, how much value, in that team's terms
function whyLines(r, t) {
  const me = t === G.team, who = me ? 'you' : t, g = r.gain, s = r.s, L = [];
  const part = n => (g.parts.find(x => x[0].startsWith(n)) || [0, 0])[1];
  const tv = p => E.teamVal ? E.teamVal(p, t) : 0, vw = p => { const x = tv(p); return x < -.05 ? `a bad contract to ${who}` : x < .05 ? `worth about nothing to ${who}` : `worth ${x.toFixed(1)} 1sts to ${who}` };
  const pl = a => a.map(p => `${p.name} (${ov(p)} overall${p.age ? `, ${Math.round(p.age)}` : ''}, ${m1(p.sal)} ${thru(p)}, ${vw(p)})`).join(' and ');
  const c = part('Players') + part('Contracts');
  if (Math.abs(c) >= .03 || s.inP.length || s.outP.length) {
    const txt = !s.outP.length ? `${me ? 'You get' : `${t} gets`} ${pl(s.inP)} for no players back.` : !s.inP.length ? `${me ? 'You give' : `${t} gives`} up ${pl(s.outP)} and takes no player back.` :
      `${me ? 'You get' : `${t} gets`} ${pl(s.inP)} and ${me ? 'give' : 'gives'} up ${pl(s.outP)}.`;
    L.push({ v: c, k: 'Players', t: txt + { Buy: ' A contender cares most about the next two seasons.', Hold: '', Sell: ' A rebuilder cares most about two to four years from now.' }[g.stance] });
  }
  if (s.pkIn.length || s.pkOut.length) {
    const li = s.pkIn.map(e => shortPick(e.label)), lo = s.pkOut.map(e => shortPick(e.label));
    L.push({ v: part('Draft picks'), k: 'Picks', t: `${li.length ? `${me ? 'You get' : `${t} gets`} ${li.join(', ')}` : ''}${li.length && lo.length ? '; ' : ''}${lo.length ? `${me ? 'you give' : 'gives'} up ${lo.join(', ')}` : ''}: worth ${fu(r.pkv)} of a first${{ Sell: ', and a rebuilder counts picks extra', Buy: ', and a contender counts picks a little less' }[g.stance] || ''}.` });
  }
  const wn = part('Helps them'); if (Math.abs(wn) >= .02) L.push({ v: wn, k: 'Winning now', t: `${wn > 0 ? 'Helps' : 'Hurts'} ${who} this season.` });
  const co = part('Core player') + part('Giving up'); if (co) L.push({ v: co, k: 'Best player', t: `${me ? 'You are' : `${t} is`} giving up a key player, so a fair price isn't enough.` });
  const nh = part('Needs him'); if (nh) L.push({ v: nh, k: 'This season', t: `${me ? 'You need' : `${t} needs`} someone who can replace him right away.` });
  const rp = part('Wants a real'); if (rp) L.push({ v: rp, k: 'Real piece', t: `${me ? 'You are' : `${t} is`} giving up a good player. That takes a 1st or a good prospect, not salary relief.` });
  const mo_ = part('Ready to move on'); if (mo_) L.push({ v: mo_, k: 'Fresh start', t: `${me ? 'You have' : t + ' has'} waited years on a young player who still comes off the bench, so moving him is easier.` });
  const ky = part('Keeps its young'); if (ky) L.push({ v: ky, k: 'Young core', t: `${me ? 'You' : t} would rather keep young players, so they only move for a real upgrade. Picks are easier to get.` });
  const sp = part('Would rather stay'); if (sp) L.push({ v: sp, k: 'Stay put', t: `These two are close, so ${me ? 'you' : t} would rather keep the player already here unless the deal is clearly better.` });
  const rm = part('Room'); if (Math.abs(rm) >= .02) L.push({ v: rm, k: 'Tax and aprons', t: rm > 0 ? `Gets ${who} under a tax or apron line.` : `Puts ${who} over a tax or apron line.` });
  const sf = g.parts.find(x => x[0] === 'Skill fit'); if (sf) L.push({ v: sf[1], k: 'What they need', t: me ? (sf[1] > 0 ? `This helps with ${r.fitp.skill || 'what you lack'}, which you need.` : `This doesn't help what you lack${r.fitp.skill ? `, and you give up ${r.fitp.skill}` : ''}.`) : sf[1] > 0 ? `${t} needs ${r.fitp.skill || 'what he brings'}, so this is worth a little extra to them.` : r.fitp.skill ? `${t} is already short on ${r.fitp.skill}, and this makes it worse.` : `This doesn't bring what ${t} needs.` });
  const od = part('Their read'); if (od) L.push({ v: od, k: 'Their read', t: `${t} sees ${[...s.inP, ...s.outP].filter(p => opFor(t, p)).map(p => p.name).join(' and ')} differently than your numbers do.` });
  const mo = part('Money');
  if (Math.abs(mo) >= .02) L.push({ v: mo, k: 'Money', t: `${sm((r.taxB - r.taxA) + r.cash)} in luxury tax saved and cash.` });
  return L.sort((a, b) => Math.abs(b.v) - Math.abs(a.v));
}
const zoneOf = v => v >= 0 ? 'yes' : v >= -E.CLOSE ? 'close' : 'no';
// 12/21 (Chris Bubernak couldn't tell what wins games): every trade shows its win change, from the same formula the sim plays games with
const gamesLeft = t => Math.max(0, 82 - D.teams[t].w - D.teams[t].l);
const winsOf = (r, t) => r.dNet * D.wpp * gamesLeft(t);
const winTxt = v => Math.abs(v) < .05 ? 'no change in wins' : `${v > 0 ? '+' : '−'}${Math.abs(v).toFixed(1)} win${Math.abs(v).toFixed(1) === '1.0' ? '' : 's'}`;
const winShort = r => DAILY ? '' : ` · ${winTxt(winsOf(r, G.team))}`;
const WINNOTE = `<details class="gx-whyd gx-wwin"><summary>🏀 What wins games?</summary><ul class="gx-notes2">
<li><b>Talent times minutes.</b> Your ten best players split the 240 minutes: 34 for the best, 8 for the 10th.</li>
<li><b>Upgrades at the top count most.</b> Make your best player 4 overall better and you win about 2 more games a season. Your 10th man? About half a win.</li>
<li><b>Stars or balance?</b> Whichever adds more talent to your top five. Turn two good starters into one star and a deep bench player, and you usually lose games.</li>
<li><b>Overall isn't everything.</b> Impact counts too, so two players with the same overall can move your wins differently.</li>
<li><b>Fit and positions don't change wins here.</b> Use them to judge a deal, not to predict the standings.</li></ul></details>`;
const winRow = r => { if (DAILY) return ''; const v = winsOf(r, G.team), n = gamesLeft(G.team); return `<div class="gx-winrow"><span>Wins this season</span><b class="${v >= .05 ? 'pos' : v <= -.05 ? 'neg' : ''}">${Math.abs(v) < .05 ? 'No change' : winTxt(v)}</b><small>expected over your last ${n} games</small></div>` };
function meter(v, label, mine) {   // where a team sits between "no way" and "yes", by its own goal
  const pos = Math.max(0, Math.min(1, (v + 1.2) / 1.7)), z = zoneOf(v), c = chance(v);
  return `<div class="gx-meter"><div class="gx-mtop"><span>${label}</span><b class="${z}">${mine ? dealWord(v)[0].toUpperCase() + dealWord(v).slice(1) : `${c > .99 ? '99' : c < .01 ? '<1' : Math.round(c * 100)}% yes chance`}</b></div>
<div class="gx-mbar"><i class="mz-no"></i><i class="mz-close"></i><i class="mz-yes"></i><span class="gx-mk" style="left:${(pos * 100).toFixed(1)}%"></span></div>
<div class="gx-mlab"><span>No way</span><span>Close</span><span>Deal</span></div></div>`;
}
// in depth: same deal, with the technical reasons a front office would use, still in plain English
const ul = a => `<ul class="gx-why">${a.filter(Boolean).map(x => `<li>${x}</li>`).join('')}</ul>`;
const sub = a => `<ul class="gx-sub2">${a.filter(Boolean).map(x => `<li>${x}</li>`).join('')}</ul>`;
const cword = p => contractWord(p).replace(/^an? /, '').replace(' contract', '');
function deepHtml(r, t) {
  const me = t === G.team, g = r.gain, s = r.s, st = g.stance, we = me ? 'you' : 'they', our = me ? 'Your' : 'Their';
  const B = [], F = [], M = [];
  const role = p => p.mpg >= 30 ? 'starter, big minutes' : p.mpg >= 22 ? 'regular rotation player' : p.mpg >= 12 ? 'bench player' : 'deep bench';
  const pts = v => `${v >= 0 ? '+' : '−'}${Math.abs(v).toFixed(1)}`;
  const skl = k => ({ 'Shot quality': 'getting good looks', 'Shot making': 'making tough shots', 'Shot quality allowed': 'defending shots', 'Three point volume': 'shooting a lot of threes', 'Turnovers': 'taking care of the ball', 'Offensive rebounding': 'offensive rebounding', 'Defensive rebounding': 'defensive rebounding', 'Getting to the line': 'getting to the line', 'Fouling': 'not fouling', 'Forcing turnovers': 'forcing turnovers' }[k] || esc(k).toLowerCase());
  const tsW = x => x >= .6 ? 'efficient' : x >= .55 ? 'about average' : x >= .5 ? 'a bit below average' : 'well below average';
  const desc = (p, verb) => { const sk = strengths(p.skills);
    return `<b>${verb} ${esc(p.name)}</b>` + sub([`Role: ${role(p)} (${p.mpg ? p.mpg.toFixed(0) : 0} min a night)`, sk.good.length && `Good at: ${sk.good.slice(0, 3).map(skl).join(', ')}`, sk.bad.length && `Weak at: ${sk.bad.slice(0, 2).map(skl).join(', ')}`, p.box && p.box.ts && `Shooting: ${Math.round(p.box.ts * 100)}% TS, ${tsW(p.box.ts)} (league ≈ 57%)`, `Impact: ${pts(p.imp)} per 100 possessions`]) };
  s.outP.forEach(p => B.push(desc(p, me ? 'Out:' : 'Out:')));
  s.inP.forEach(p => B.push(desc(p, 'In:')));
  if (s.inP.length || s.outP.length) B.push(`<b>Net: ${pts(r.dNet)} per 100 for ${me ? 'you' : 'them'}</b>` + sub(['Weighted by the minutes each player would play', '1 point per 100 ≈ 2 wins over a season']));
  else B.push('No players move: the team on the floor stays the same.');
  B.push('<b>What is impact?</b>' + sub(['Plus/minus, adjusted for teammates and opponents (RAPM)', 'Catches defense, spacing and screens that box scores miss', 'Front offices trust it more than points per game']));

  F.push(`<b>${our} plan: ${GOAL_SHORT[st].toLowerCase()}</b>` + sub({ Buy: ['Wins this season count most', 'Will overpay a little in the future for help now'], Sell: ['Wins this season count for nothing', 'Want picks, young players, cheap contracts'], Hold: ['Want fair value back', 'Keep firsts until the direction is clear'] }[st]));
  [...s.inP.map(p => ['In', p]), ...s.outP.map(p => ['Out', p])].filter(x => x[1].age).forEach(([d, p]) => { const a = Math.floor(p.age), fits = st === 'Sell' ? a <= 25 : st === 'Buy' ? true : a <= 29;
    F.push(`<b>${esc(p.name)}, age ${a}</b>` + sub([a <= 24 ? 'Young: still getting better' : a >= 31 ? 'Older: decline usually starts around now' : 'In his prime', d === 'In' && (fits ? `Fits a team that wants to ${GOAL_SHORT[st].toLowerCase()}` : `Awkward fit for a team trying to ${GOAL_SHORT[st].toLowerCase()}`), d === 'In' && (p.years > 1 ? `Signed ${p.years} more seasons: a known price, no free agency bidding` : 'Expiring: can leave next summer, or be re-signed with Bird rights')])) });
  const pkd = (a, verb) => [1, 2].forEach(rd => { const g2 = a.filter(e => e.p.rd === rd); if (!g2.length) return;
    F.push(`<b>${verb} ${g2.map(x => esc(shortPick(x.label))).join(' and ')}</b>` + sub(rd === 1 ? ['Firsts are the best trade chip in the league', 'An average one becomes a rotation player about half the time', 'Comes on a cheap 4 year rookie deal'] : ['A 2nd becomes a real rotation player about 1 time in 10', 'Mostly used as sweeteners to close deals'])) });
  pkd(s.pkOut, me ? 'You give up' : 'They give up'); pkd(s.pkIn, me ? 'You get' : 'They get');
  if (Math.abs(r.dNet) > .2) F.push('<b>Playoff picture</b>' + sub([`Title odds: ${g.odds[0]}`, `Top 6 seed odds: ${g.odds[1]} (a top 6 seed skips the play in)`, { Buy: 'For a contender, this is the whole point', Sell: 'A rebuilder ignores this; losing can even mean a better pick', Hold: 'A middle team counts this a little' }[st]]));

  const sOut = s.outP.reduce((a, p) => a + p.sal, 0), sIn = s.inP.reduce((a, p) => a + p.sal, 0);
  const zone = x => x + (r.xa || 0) > D.a2 ? ['Over the 2nd apron', 'Strictest level: no combining salaries, no cash, no first 7 years out'] : x + (r.xa || 0) > D.a1 ? ['Over the 1st apron', `Can only take back as much salary as ${we} send`] : x > D.tax ? ['Over the tax line', 'Every dollar over costs extra in tax'] : x > D.cap ? ['Over the cap, under the tax', 'Where most teams sit'] : ['Under the cap', 'Cap room can absorb salary'];
  const z = zone(r.after);
  M.push(`<b>Salary</b>` + sub([`Out: ${m1(sOut)} · In: ${m1(sIn)}`, Math.abs(r.after - r.before) < .05 ? `Payroll stays at ${m1(r.after)}` : `Payroll: ${m1(r.before)} → ${m1(r.after)}`, `${z[0]}: ${z[1]}`]));
  if (Math.abs(r.taxB - r.taxA) > .1) M.push(`<b>Luxury tax ${r.taxA < r.taxB ? `saved: ${m1(r.taxB - r.taxA)}` : `added: ${m1(r.taxA - r.taxB)}`}</b>` + sub(['Charged at $1+ per dollar over the line, and it climbs', 'Why expensive teams dump salary at the deadline']));
  const val = (p, d) => p.value != null && M.push(`<b>${d}: ${esc(p.name)}</b>` + sub([`Makes ${m1(p.sal)}${p.years > 1 ? ` for ${p.years} more seasons` : ', expiring'}`, `Produces like a ${m1(mktPay(p))} a year player`, `Production ÷ cost: ${xCost(p).toFixed(1)}x (1.0x = paid exactly right)`, `So: ${cword(p)} contract`, `Over the whole deal: ${p.surplus >= 0 ? `${m1(p.surplus)} more production than pay` : `${m1(-p.surplus)} more pay than production`}`]));
  s.outP.forEach(p => val(p, 'Out')); s.inP.forEach(p => val(p, 'In'));
  if (r.cash) M.push(`<b>Cash: ${r.cash > 0 ? 'gets' : 'sends'} ${m1(Math.abs(r.cash))}</b>` + sub([`Limit is ${m1(D.cash_limit)} a season`]));

  return `<details class="gx-deep"><summary>In depth: basketball, front office, money</summary><h5>🏀 Basketball</h5>${ul(B)}<h5>📋 Front office</h5>${ul(F)}<h5>💰 Money</h5>${ul(M)}</details>`;
}
function reasonHtml(r, t) {   // short bullets first; in depth and the math are folded away
  const me = t === G.team, g = r.gain, s = r.s, st = g.stance, tot = r.gain.total, who = me ? 'You' : `The ${nick(t)}`;
  const L = [];
  L.push(me ? `<b>Your plan:</b> ${GOAL_SHORT[st].toLowerCase()}` : `<b>${who}:</b> ${{ Sell: 'rebuilding. They want picks, young players, cheap deals', Buy: 'trying to win now. They want help this season', Hold: 'in the middle. They want fair value' }[st]}`);
  const pl = (p, verb) => `<b>${verb} ${esc(p.name)}</b> · ${ov(p)} overall` + sub([statLine(p), `Contract: ${cword(p)}, ${p.years > 1 ? `through ${2026 + p.years}` : 'expiring'}`, `On court: ${impactWord(p.imp).replace(/^his team /, 'team ')}`]);
  s.outP.forEach(p => L.push(pl(p, me ? 'You give up' : 'They give up')));
  s.inP.forEach(p => L.push(pl(p, me ? 'You get' : 'They get')));
  if (s.inP.length && s.outP.length) { const di = s.inP.reduce((a, p) => a + p.imp, 0) - s.outP.reduce((a, p) => a + p.imp, 0), oi = s.inP.reduce((a, p) => a + ov(p), 0) / s.inP.length - s.outP.reduce((a, p) => a + ov(p), 0) / s.outP.length;
    const nm = a => a.length > 1 ? 'the players' : esc(a[0].name);
    if (di < -.75) L.push(`<b>Key difference:</b> ${me ? 'you' : 'they'} play better with ${nm(s.outP)} than ${nm(s.inP)}` + sub([oi > 0 && 'Even though the overall says otherwise', 'Teams pay for on-court impact, not just box scores']));
    else if (di > .75) L.push(`<b>Key difference:</b> ${nm(s.inP)} ${s.inP.length > 1 ? 'help' : 'helps'} winning more than ${nm(s.outP)}` + sub([oi < 0 && 'Even though the overall says otherwise', 'Teams pay for on-court impact, not just box scores'])) }
  if (g.core > 0 && !me && (g.coreP || []).length) { const cp = g.coreP; L.push(`<b>⭐ Core player:</b> ${cp.map(p => esc(p.name)).join(' and ')} ${cp.length > 1 ? 'are' : 'is'} part of their core` + sub(['Teams only move a cornerstone for a clear overpay', cp.some(p => (p.surplus || 0) < 0) ? 'They don\'t see his contract as an overpay, even though our numbers do' : '', `Their overpay ask: about ${(g.corePrem || g.core).toFixed(1)} of a 1st on top of what he's worth`])) }
  if (!me) [...s.outP.map(p => [p, 1]), ...s.inP.map(p => [p, 0])].forEach(([p, out]) => { const o = opFor(t, p); if (o) L.push(`<b>${o.up ? '📈' : '📉'} They ${o.up ? 'like' : 'rate'} ${esc(p.name)} ${o.up ? 'more' : 'lower'} than you do</b>` + sub([o.why[0].toUpperCase() + o.why.slice(1), out === o.up * 1 ? 'That makes this deal harder' : 'That helps this deal'])) });
  if (g.similar) L.push(`<b>🤔 Similar players:</b> our numbers say no, but it's close` + sub(['Front offices disagree on players this close', 'They say yes about 1 time in 10']));
  if (g.clash) L.push(`<b>🧭 Plan clash:</b> rebuilders rarely swap a young piece for a 30+ vet` + sub(['They say yes about 1 time in 10', 'Add a pick and the clash goes away']));
  if (r.cut && r.cut.length) L.push(`<b>✂️ Roster goes over 15:</b> must waive ${r.cut.map(c => esc(c.name)).join(', ')}` + sub(['Waived players still get paid', `Costs ${m1(r.cut.reduce((a, c) => a + c.cost, 0))} of value`]));
  if (r.bench && r.bench.length) L.push(`<b>🪑 Bench, not rotation:</b> ${r.bench.map(esc).join(', ')}` + sub([`Wouldn't crack ${me ? 'your' : 'their'} top 10`, `Cheap contract only counts ${Math.round(E.DEPTH_LAM * 100)}%: you can't play 15 guys`]));
  const pk = (a, verb) => { if (!a.length) return; const f = a.some(e => e.p.rd === 1); L.push(`<b>${verb} ${a.map(e => esc(shortPick(e.label))).join(', ')}</b>` + sub([f ? 'A first is a real asset, especially to a rebuilder' : '2nds rarely become rotation players: small value'])) };
  pk(s.pkOut, me ? 'You give up' : 'They give up'); pk(s.pkIn, me ? 'You get' : 'They get');
  if (st === 'Buy' && Math.abs(r.dNet) > .2) L.push(`<b>This season:</b> ${r.dNet > 0 ? 'better' : 'worse'}` + sub([`Title odds ${g.odds[0]}`, `Top 6 odds ${g.odds[1]}`]));
  if ((r.taxB - r.taxA) > .5) L.push('<b>Money:</b> saves luxury tax'); else if ((r.taxA - r.taxB) > .5) L.push('<b>Money:</b> adds luxury tax');
  const verdict = me ? `<b>Verdict: ${dealWord(tot)} for you</b>` : tot >= 0 ? `<b>Verdict: it works for them</b>` : `<b>Verdict: not enough for them</b>` + sub([`They want ${worthWords(tot)} more`, { Sell: 'Like more picks or a young player on a cheap deal', Buy: 'Like a player who helps now', Hold: '' }[st]]);
  const math = whyLines(r, t);
  return `<div class="gx-why-h">${verdict}</div>${ul(L)}
${deepHtml(r, t)}<details class="gx-math"><summary>Show the math</summary><ul class="gx-why">${math.map(x => `<li><b class="${x.v > .02 ? 'pos' : x.v < -.02 ? 'neg' : ''}">${x.k} ${Math.abs(x.v) >= .005 ? vm(x.v) : ''}</b> ${esc(x.t)}</li>`).join('')}</ul><p class="gx-sub">Total ${vm(tot)} by ${me ? 'your' : 'their'} goals. ${VAL_NOTE}</p></details>`;
}

// ---------- schedule: real games, played a week at a time ----------
let SCHED = D.sched || [];
const inWeek = (g, from, to) => (g[0] > from || (from === G.began && g[0] === from)) && g[0] <= to;   // the first week also plays the games on the start date (records run through the night before)
const SLOTS = ['PG', 'SG', 'SF', 'PF', 'C'];
const posFit = (p, slot) => { const s = p.pos || '', g = s.includes('G'), f = s.includes('F'), c = s.includes('C');
  return slot === 'PG' || slot === 'SG' ? (s[0] === 'G' ? 2 : g ? 1 : 0) : slot === 'SF' ? (s[0] === 'F' && !c ? 2 : f ? 1 : 0) : slot === 'PF' ? (f ? (c ? 2 : 1.5) : 0) : (s[0] === 'C' ? 2 : c ? 1 : 0) };
const liveRoster = t => (E.PL[t] || []).filter(p => !p.dead);
// suggested minutes (Jacob 12/5: "mostly off of overall"): the 10 best players who are playing (overall order) split 240.
// Each gets 70% from a minutes ladder by his overall rank (34 for the best down to 8 for the 10th) and 30% from his real minutes
const ROT_LADDER = [34, 33, 32, 31, 30, 24, 20, 16, 12, 8];
function rotDefault(t) {
  const ps = liveRoster(t), play = ps.filter(p => (p.mpg || 0) > 0).sort((a, b) => ov(b) - ov(a) || (b.mpg || 0) - (a.mpg || 0)).slice(0, 10);
  const realTot = play.reduce((a, p) => a + (p.mpg || 0), 0) || 1, rk = new Map(play.map((p, i) => [p.name, i]));
  const w = ps.map(p => rk.has(p.name) ? Math.min(40, .7 * ROT_LADDER[rk.get(p.name)] + .3 * (p.mpg || 0) * 240 / realTot) : 0);
  const m = split(240, w), o = {}; ps.forEach((p, i) => o[p.name] = Math.min(40, m[i])); return o }
function rotCur() {   // what the sliders show: your minutes if you've set them, else normal minutes
  const ps = liveRoster(G.team); if (!G.rot || !Object.keys(G.rot).length) return rotDefault(G.team);
  const o = {}; ps.forEach(p => o[p.name] = G.rot[p.name] != null ? G.rot[p.name] : 0); return o }
const rotTotal = o => Object.values(o).reduce((a, b) => a + b, 0);
const rotOn = () => G.rot && Object.keys(G.rot).length && rotTotal(rotCur()) === 240;   // only used once it adds to exactly 240
// positions (Jacob 12/5): every player has one primary position (PG, SG, SF, PF or C; Basketball Reference's current listing with
// Jacob's fixes in data/positions.json). He can play one spot up or one down from it, plus listed exceptions (LeBron at PG). Only the primary is shown.
const PP_FALL = { G: 'PG', 'G-F': 'SG', 'F-G': 'SF', F: 'SF', 'F-C': 'PF', 'C-F': 'C', C: 'C' };
const primary = p => p.pp || PP_FALL[p.pos] || 'SF';
const posNum = p => SLOTS.indexOf(primary(p)) + 1;
const slotOk = (p, sl) => !(p.pn || []).includes(sl) && (Math.abs(posNum(p) - (SLOTS.indexOf(sl) + 1)) <= 1 || (p.px || []).includes(sl));   // 12/8 Jacob: pn = spots he never plays (Jalen Johnson at C)
const slotDist = (p, sn) => (p.pn || []).includes(SLOTS[sn - 1]) ? 5 : (p.px || []).includes(SLOTS[sn - 1]) ? 1 : Math.abs(posNum(p) - sn);
function starters() {   // PG to C: your picks if still on the roster, else the best five that fit. 12/5 Jacob: best players start (Kawhi over Walter), minutes only break ties, nobody out of the rotation
  const ps = liveRoster(G.team), cur = rotCur(), out = {}, used = new Set(), byN = Object.fromEntries(ps.map(p => [p.name, p]));
  SLOTS.forEach(sl => { const n = (G.start || {})[sl], p = byN[n]; if (p && !used.has(n)) { out[sl] = n; used.add(n) } });
  const open = SLOTS.filter(sl => !out[sl]); if (!open.length) return out;
  const pool = ps.filter(p => !used.has(p.name) && (cur[p.name] || 0) > 0).sort((a, b) => (cur[b.name] || 0) - (cur[a.name] || 0)).slice(0, 10);
  let best = null;
  const go = (i, picked, sc) => {
    if (i === open.length) { if (!best || sc > best.sc) best = { sc, picked: picked.slice() }; return }
    const sn = SLOTS.indexOf(open[i]) + 1;
    pool.forEach(p => { if (picked.includes(p)) return; const d = slotDist(p, sn), pen = d <= 1 ? 12 * d : 200 + 40 * d; picked.push(p); go(i + 1, picked, sc + 2 * ov(p) + .5 * (cur[p.name] || 0) - pen); picked.pop() });
  };
  go(0, [], 0); if (best) open.forEach((sl, i) => { out[sl] = best.picked[i].name });
  return out;
}
function rotMins(t) {   // minutes per player: your rotation (when it adds to 240), else his real minutes scaled to 240
  const ps = liveRoster(t), top = new Set(ps.slice().sort((a, b) => (b.mpg || 0) - (a.mpg || 0)).slice(0, 10).map(p => p.name)), def = ps.map(p => [p, top.has(p.name) ? (p.mpg || 0) : 0]);
  const scale = a => { const tot = a.reduce((x, [, m]) => x + m, 0) || 1; return a.map(([p, m]) => [p, Math.min(44, m * 240 / tot)]) };
  if (t === G.team) { const c = rotOn() ? rotCur() : rotDefault(t); return { now: ps.map(p => [p, c[p.name] || 0]), def: scale(def) } }
  return { now: scale(def), def: scale(def) };
}
function rotDelta() {   // points per 100 the rotation adds: sum of team strength (impact + box) x (new minutes minus normal minutes) / 48
  if (!G || !G.rot || !Object.keys(G.rot).length) return 0;
  const { now, def } = rotMins(G.team), dm = new Map(def.map(([p, m]) => [p.name, m]));
  const d = now.reduce((a, [p, m]) => a + E.sv(p) * (m - (dm.get(p.name) || 0)) / 48, 0);
  return Math.max(-3, Math.min(3, d));
}
const rating = t => D.teams[t].base.fwd + ((DA[t] || [0])[0] || 0) + (t === G.team ? rotDelta() : 0);
const homeWin = (a, h) => Math.min(.95, Math.max(.05, .5 + D.wpp * (rating(h) - rating(a)) + .06));
function playGames(from, to) {   // returns a string of 1 (home won) / 0 for every league game in (from, to]
  return SCHED.filter(g => inWeek(g, from, to)).map(g => rngf(hashStr(G.seed + g.join('')))() < homeWin(g[1], g[2]) ? '1' : '0').join('');
}
function gameScore(g, hw) {   // final score from the run's seed: margin about 10 on average, total about 224
  const r = rngf(hashStr(G.seed + g.join('') + 's')), u = Math.max(1e-6, r()), m = Math.min(38, 1 + Math.floor(-Math.log(u) * 10));
  const nz = (r() + r() + r() + r() - 2) * 1.73, tot = Math.round(224 + 13 * nz), win = Math.round((tot + m) / 2), lose = win - m;
  return hw ? [lose, win] : [win, lose];   // [away, home]
}
function split(total, w) {   // whole numbers that add up to total, in proportion to w
  const s = w.reduce((a, b) => a + b, 0) || 1, raw = w.map(x => x * total / s), out = raw.map(Math.floor); let left = total - out.reduce((a, b) => a + b, 0);
  raw.map((x, i) => [x - Math.floor(x), i]).sort((a, b) => b[0] - a[0]).forEach(([, i]) => { if (left > 0) { out[i]++; left-- } }); return out;
}
// 12/4 play types (NBA stats) and teammate lift (our ridge on every shot): shown in the roster detail
const PCT = v => v >= .8 ? 'elite' : v >= .6 ? 'good' : v >= .4 ? 'average' : v >= .2 ? 'below average' : 'poor';
const styleLines = p => (p.pt && p.pt.length ? `<br><b>Plays:</b> ${p.pt.map(([n, s, q]) => `${esc(n.replace('Pick and roll', 'P&R'))} ${Math.round(s * 100)}% <span class="gx-q">${PCT(q)}</span>`).join(', ')}` : '') +
  (p.lift ? `<br><b>Teammates' looks:</b> ${p.lift[0] > 0 ? '+' : ''}${p.lift[0]} pts per 100 shots with him on <span class="gx-q">${p.lift[1] >= .5 ? 'better than ' + Math.min(99, Math.round(p.lift[1] * 100)) + '%' : 'worse than ' + Math.min(99, Math.round((1 - p.lift[1]) * 100)) + '%'} of players</span>` : '');
// 12/4 Jacob: fire next to a player whose last 5 (or 10) games are well above his season (box_rates.py sets p.hot)
const HOT = (() => { const m = {}; try { (window.TD.players || []).forEach(x => { if (x.hot) m[x.name] = x.hot }) } catch (e) { } return m })();   // from today's data, so saved runs get it too
const fire = p => { const h = p && (p.hot || HOT[p.name]); return h ? ` <span class="gx-fire" title="Last ${h.n} games: ${h.ppg} pts, ${h.rpg} reb, ${h.apg} ast (season ${h.sppg} / ${h.srpg} / ${h.sapg})">🔥</span>` : '' };
function boxFor(t, pts, r) {
  let lineup = rotMins(t).now.filter(([, m]) => m >= 1).sort((a, b) => b[1] - a[1]).slice(0, 11);
  if (t === G.team) { const sv = Object.values(starters()); lineup = lineup.slice().sort((a, b) => (sv.includes(b[0].name) - sv.includes(a[0].name))) }
  const mins = split(240, lineup.map(([, m]) => m)), per = (p, f, d) => { const k = { ppg: 'pts', rpg: 'reb', apg: 'ast' }[f], q = p.box && p.box.p36; return q && q[k] != null ? q[k] / 36 : p.box && p.box.mpg > 0 && p.box[f] != null ? p.box[f] / p.box.mpg : d };   // 12/4: career + this season + last 10 blend (box_rates.py)
  const j = () => .55 + .9 * r();
  const P = split(pts, lineup.map(([p], i) => per(p, 'ppg', .35) * mins[i] * j()));
  const R = split(38 + Math.floor(r() * 12), lineup.map(([p], i) => per(p, 'rpg', .15) * mins[i] * j()));
  const A = split(21 + Math.floor(r() * 10), lineup.map(([p], i) => per(p, 'apg', .08) * mins[i] * j()));
  return lineup.map(([p], i) => [p.name, mins[i], P[i], R[i], A[i]]);
}
function boxGames(from, to, res, first) {   // box scores for your games, saved when they're played (rosters change later)
  G.box = G.box || {}; const gs = SCHED.filter(g => inWeek(g, from, to));
  gs.forEach((g, i) => { if (res[i] == null || (g[1] !== G.team && g[2] !== G.team)) return; const k = g.join('|'); if (G.box[k]) return;
    const sc = gameScore(g, res[i] === '1'), r = rngf(hashStr(G.seed + k + 'box'));
    G.box[k] = { a: boxFor(g[1], sc[0], r), h: boxFor(g[2], sc[1], r) } });
}
function applyGames(from, to, res) {
  const gs = SCHED.filter(g => inWeek(g, from, to));
  gs.forEach((g, i) => { if (res[i] == null) return; const hw = res[i] === '1', A = D.teams[g[1]], H = D.teams[g[2]]; if (hw) { H.w++; A.l++ } else { A.w++; H.l++ } G.results[g.join('|')] = hw ? g[2] : g[1] });
}

// ---------- shell ----------
let tab = (() => { try { return sessionStorage.getItem('gx-tab') || 'home' } catch (e) { return 'home' } })();
const fitOf = (p, t) => { if (p.sk && E.skRanks(t || G.team)) return Math.max(0, Math.min(1, .5 + .5 * E.skMatch(p, E.needsOf(t || G.team))));
  const w = [3, 2, 1], nd = (D.teams[t || G.team].needs || []); let a = 0, b = 0; nd.forEach((n, i) => { if (p.skills && p.skills[n.need] != null) { a += w[i] * p.skills[n.need]; b += w[i] } }); return b ? a / b : 0 };   // how well he covers a team's 3 weakest spots (0 to 1)
const SORTS = [['ovr', 'Overall'], ['sal', 'Salary'], ['fit', 'Team fit']];
const sortBy = (arr, k, t) => arr.slice().sort((a, b) => k === 'sal' ? b.sal - a.sal : k === 'fit' ? fitOf(b, t) - fitOf(a, t) || ov(b) - ov(a) : ov(b) - ov(a) || b.mpg - a.mpg);
const segHtml = (opts, cur, act, extra) => `<span class="gx-seg">${opts.map(([k, l]) => `<button type="button" class="${cur === k ? 'on' : ''}" data-act="${act}" data-s="${k}"${extra || ''}>${l}</button>`).join('')}</span>`;
const RS = { k: 'ovr', d: -1 }, FS = { k: 'ovr', d: -1 };   // roster and free agent sort: key + direction (-1 = high first)
const RGET = { ovr: p => ov(p), name: p => p.name, min: p => p.mpg || 0, pts: p => p.box ? p.box.ppg : -1, reb: p => p.box ? p.box.rpg : -1, ast: p => p.box ? p.box.apg : -1, ts: p => p.box && p.box.ts ? p.box.ts : -1, sal: p => p.sal, con: p => xCost(p), age: p => p.age || 0 };
const FGET = { ovr: x => ov(x.f), name: x => x.f.name, age: x => x.f.age || 0, ask: x => x.f.ask, fit: x => x.fit };
const sortS = (arr, S, get) => arr.slice().sort((a, b) => { const x = get[S.k](a), y = get[S.k](b); return (typeof x === 'string' ? x.localeCompare(y) : x - y) * (S.d === 1 ? 1 : -1) * (typeof x === 'string' ? -1 : 1) });
const thS = (S, k, label, act, cls) => `<th class="gx-sth ${cls || ''}${S.k === k ? ' on' : ''}" data-act="${act}" data-s="${k}" aria-sort="${S.k === k ? (S.d === 1 ? 'ascending' : 'descending') : 'none'}">${label}<i>${S.k === k ? (S.d === 1 ? '▲' : '▼') : '↕'}</i></th>`;
let finderMode = 'for', finderOut = '', finderName = '', rSort = 'ovr', aSort = 'ovr', stView = 'teams', stSort = { teams: 'w', mine: 'ovr', league: 'ovr' }, stTeam = '', teamDeals = null;
let busy = false, rosterOpen = null, faSort = 'rating', faShowSigned = false, shopOut = '';
// ---------- surprise calls: now and then a GM rings out of nowhere with an offer for one of your players (at most one a week)
// 12/5 Jacob: a trade block. Players you put on it get offers more often and from more teams, and calls come more often
const onBlock = n => (G.block || []).includes(n);
const blockLive = () => (E.PL[G.team] || []).filter(p => !p.dead && onBlock(p.name) && !(p.elig && p.elig > G.date));
const CALL_RATE = 0.12, CALL_RATE_BLOCK = 0.35;   // chance per screen change, once the week's call hasn't happened yet
function surpriseCall() {
  if (DAILY) return;
  if (!G || G.done || days(G.date, DEADLINE) <= 0) return;
  const blk = blockLive(), maxCalls = blk.length ? 2 : 1;   // a block player can bring a second call in a week
  if ((G.offers || []).length >= (blk.length ? 4 : 3) || (G.callWk === wkIdx() && (G.callN || 1) >= maxCalls)) return;
  const rnd = rngf(hashStr(G.seed + G.date + 'call' + (G.calls || 0))); G.calls = (G.calls || 0) + 1;
  if (rnd() > (blk.length ? CALL_RATE_BLOCK : CALL_RATE)) return;
  const free = p => !(G.offers || []).some(o => o.player === p.name);
  const mine = blk.filter(free).sort(() => rnd() - .5).concat((E.PL[G.team] || []).filter(p => !p.dead && !onBlock(p.name) && !(p.elig && p.elig > G.date) && !p.ntc && p.sal > 2.5 && free(p)).sort(() => rnd() - .5)).slice(0, 5);
  for (const p of mine) for (const b of buyersFor(p, null, onBlock(p.name) ? 6 : 3).filter(b => !madAt(b))) {
    const d = bestOffer(b, p, G.date); if (!d) continue;
    const st = d.st; G.callN = G.callWk === wkIdx() ? (G.callN || 1) + 1 : 1; G.callWk = wkIdx(); G.offers.unshift({ from: b, player: p.name, st, call: 1, rounds: 0, wk: wkIdx() }); save(); if (tab === 'home') render(true);
    ring(b, p.name); return;
  }
}
function ring(b, name) {
  let o = $('#gx-ring'); if (!o) { o = document.createElement('div'); o.id = 'gx-ring'; document.body.appendChild(o) }
  o.innerHTML = `<div class="gx-ringc"><div class="gx-ringi">📞</div><div><b>${esc(NM[b])} GM is on the line</b><small>They want ${esc(name)}</small></div><button class="gx-btn pri" type="button" data-act="answer">Answer</button><button class="gx-btn ghost" type="button" data-act="ignore">Later</button></div>`;
  o.className = 'on';
}
// ---------- counter an offer: ask for more, they say yes, meet you halfway, or hang up after 3 tries
function counterOpts(o) {
  const me = G.team, b = o.from, r0 = E.evaluate(o.st), out = [];
  const tryAdd = (k, label) => { const st = E.clone(o.st); st.sel[k] = 1; let r; try { r = E.evaluate(st) } catch (e) { return } if (legalAll(st, r) && r[me].gain.total > r0[me].gain.total + .02) out.push({ st, r, label }) };
  const pk = (D.picks[b] || []).filter(q => !q.frozen && !q.stub && !o.st.sel[E.key('k', q.id)]).sort((x, y) => x.value - y.value);
  const p2 = pk.find(q => q.rd === 2), p1 = pk.filter(q => q.rd === 1).pop();
  if (p2) tryAdd(E.key('k', p2.id), `their ${shortPick(p2.label)}`);
  if (p1) tryAdd(E.key('k', p1.id), `their ${shortPick(p1.label)}`);
  (E.PL[b] || []).filter(p => !p.dead && !(p.elig && p.elig > G.date) && !p.ntc && !o.st.sel[E.key('p', b + '~' + p.name)]).sort((x, y) => (y.value || 0) - (x.value || 0)).slice(0, 6).forEach(p => { if (out.length < 5) tryAdd(E.key('p', b + '~' + p.name), `${p.name} (${ov(p)})`) });
  return out.slice(0, 5);
}
function doCounter(i, j) { const o = G.offers[i]; counterOn(o, j, () => { const k = G.offers.indexOf(o); if (k >= 0) G.offers.splice(k, 1) }) }
function counterOn(o, j, drop) {   // o: an offer (inbox or the call you answered); drop removes it once it's settled
  const me = G.team, b = o.from, opts = o._opts || counterOpts(o), c = opts[j], call = o === G.callO; if (!c) return;
  o.rounds = (o.rounds || 0) + 1;
  const tier = tierOf(c.r[b]);
  const yes = tier !== 'insult' && mindOf(b, c.r[b].s) < chance(c.r[b].gain.total);
  if (yes) { drop(); if (call) { G.callO = null; G.answer = '' } commitTrade(c.st, `Countered ${b}'s offer (asked for ${c.label}) and they said yes.`); unlockCard('first'); toast(`🤝 ${nick(b)} said yes to ${c.label}. Deal done.`, 'good'); return }
  if (usePat(b, tier)) { drop(); if (call) { G.callO = null; desk = null; G.answer = hangHtml(b, tier === 'insult') } save(); toast(tier === 'insult' ? `📵 ${nick(b)} hung up: "That's insulting." Offer gone.` : `📵 ${nick(b)} hung up. Out of patience this week.`, 'bad'); render(true); return }
  const mid = opts.filter(x => x !== c && E.okFor(x.r, b) && x.r[me].gain.total > E.evaluate(o.st)[me].gain.total).sort((x, y) => y.r[me].gain.total - x.r[me].gain.total)[0];
  if (mid) { o.st = mid.st; o.reply = `"Can't do ${c.label}. We'll add ${mid.label} instead. Final offer."`; o.rounds = Math.max(o.rounds, 2) }
  else o.reply = `"${c.label}? No chance. The offer stands."`;
  o._opts = null; o.showC = false;
  if (call) { desk = Object.assign(blankSt(me, b), E.clone(o.st)); desk.cashTo = desk.cashTo || {}; desk.theirs = Object.keys(o.st.sel).sort().join('|'); G.answer = callHtml(o) }
  save(); render(true);
}
// the call you answered (Jacob 12/4: no way to counter once it opened in Trade). Accept, ask for one more thing, or change it yourself
function callHtml(o) {
  const opts = o._opts = o._opts || counterOpts(o), me = G.team; let res; try { res = E.evaluate(o.st) } catch (e) { return '' }
  return `<div class="gx-reply close gx-call"><div class="gx-callh">📞 <b>${esc(NM[o.from])} GM:</b> "We want ${esc(o.player)}. Here's our offer."</div>
${o.reply ? `<p class="gx-gmsay">💬 ${esc(o.reply)}</p>` : ''}${meter(res[me].gain.total, 'Good for you?', true)}${winRow(res[me])}
<div class="gx-row"><button class="gx-btn pri" type="button" data-act="ca">✅ Accept as is</button><button class="gx-btn ghost" type="button" data-act="cdec">Decline</button></div>
<div class="gx-cpanel"><b>↩️ Counter: ask for one more thing</b>${opts.length ? opts.map((c, j) => `<button class="gx-btn" type="button" data-act="cc" data-j="${j}">+ ${esc(c.label)} <small>${TIERW[tierOf(c.r[o.from])]}</small></button>`).join('') : '<p class="gx-sub">Nothing more they could add that keeps it legal.</p>'}<button class="gx-btn gx-own" type="button" data-act="ownc">✏️ Make your own counter</button><small class="gx-sub">${patBar(o.from)} · insulting asks end the call</small></div></div>`;
}
function setTab(t) { tab = t; boxOpen = ''; try { sessionStorage.setItem('gx-tab', t) } catch (e) { } render(); window.scrollTo(0, 0); setTimeout(() => { try { surpriseCall() } catch (e) { } }, 900) }
// 12/6 Jacob + friends ("too much info"): Simple view, on by default. Same run, same rules; it hides the deep dive tabs and numbers.
let SIMPLE = (() => { try { return localStorage.getItem('dsco-gm-simple') !== '0' } catch (e) { return true } })();
const SHIDE = ['cap', 'stats', 'sched'];
const TABS = [['home', 'Home'], ['roster', 'Roster'], ['trade', 'Trade'], ['fa', 'Free agents'], ['cap', 'Cap'], ['stats', 'Stats'], ['sched', 'Schedule'], ['league', 'League']];
function topBar(sc) {
  teamTheme(G.team);
  const t = G.team, T = D.teams[t], left = Math.max(0, days(G.date, DEADLINE)), off = (G.offers || []).length;
  return `<div class="gx-top"><div class="gx-id"><span class="gx-logo">${t}</span><div><b>${esc(NM[t])}</b><span>${T.w}-${T.l} · ${GOAL_SHORT[T0.stance]}</span></div></div>
<div class="gx-clock"><b>${fmtD(G.date)}</b><span>${left ? `${left} days to the deadline` : 'Deadline passed'}</span></div>
<button class="gx-gqb${goalsQ ? ' on' : ''}" type="button" data-act="goalsq" aria-expanded="${goalsQ}">🎯 Goals ${(() => { try { return goalList(sc).filter(g => g[2] >= g[3]).length } catch (e) { return '?' } })()}/3</button>
<button class="gx-sw${SIMPLE ? ' on' : ''}" type="button" role="switch" aria-checked="${SIMPLE}" data-act="simple" title="Simple view hides the deep dive tabs and numbers. Advanced view shows everything. Same game, same rules."><i></i>${SIMPLE ? 'Simple view' : 'Advanced view'}</button>
<div class="gx-acts">${left ? `<button class="gx-btn pri" type="button" data-act="game">Sim 1 game ▸</button><button class="gx-btn" type="button" data-act="week">Sim a week</button><button class="gx-btn" type="button" data-act="sim">Sim to deadline</button>` : ''}${left ? '<button class="gx-btn ghost" type="button" data-act="finish">Finish</button>' : '<button class="gx-btn pri gx-blink" type="button" data-act="finish">🏁 See your final grade</button>'}</div></div>
<nav class="gx-tabs" role="tablist">${TABS.filter(x => !SIMPLE || !SHIDE.includes(x[0])).map(([k, l]) => `<button type="button" role="tab" aria-selected="${tab === k}" class="${tab === k ? 'on' : ''}" data-tab="${k}">${l}${k === 'home' && off ? ` <i class="gx-dot">${off}</i>` : ''}</button>`).join('')}</nav>
${goalsQuick(sc)}<div class="gx-status" id="gm-clock" aria-live="polite"></div>`;
}
const card = (title, body, extra, cls) => `<section class="gx-card ${cls || ''}"><div class="gx-ch"><h3>${title}</h3>${extra || ''}</div>${body}</section>`;

// ---------- Home: your hub ----------
// ---------- CBA cards: collect one the first time you run into a rule (teach it the moment it matters)
const CARDS = [
  ['first', '🤝', 'Your first trade', ['Both teams must say yes', 'The league checks every trade against the cap rules']],
  ['match', '⚖️', 'Salary matching', ['Over the cap, you must send out salary to take salary back', 'Under the 1st apron: take back up to 125% (+$250K)', 'Over the 1st apron: only 100%']],
  ['apron1', '🧱', 'The 1st apron', [`About ${m1(D.a1)} this season`, 'Over it: no taking back extra salary in trades', 'No sign and trades, smaller mid-level']],
  ['apron2', '⛔', 'The 2nd apron', [`About ${m1(D.a2)} this season`, 'Over it: no combining salaries, no sending cash', 'Can\'t trade a 1st 7 years out']],
  ['tax', '💸', 'Luxury tax', [`Line: ${m1(D.tax)}`, 'Every $1 over costs $1 or more in tax', 'About $12M over, the rate jumps to $3.50', 'Repeat taxpayers start at $3']],
  ['hard1', '🔒', 'Hard cap', ['Taking back more salary than you send hard caps you at the 1st apron', 'Hard capped = you can\'t go over it all season']],
  ['agg', '➕', 'Aggregation', ['Combining 2+ salaries to take back 1 bigger one', 'Banned over the 2nd apron']],
  ['pick7', '📅', 'Pick limits', ['Teams can trade picks up to 7 drafts out', 'Stepien rule: can\'t leave yourself without a 1st in back to back years']],
  ['tpe', '🎟️', 'Trade exception', ['A credit from an earlier uneven trade', 'Lets you take in a player without sending salary back']],
  ['cash', '💵', 'Cash in trades', [`Up to ${m1(D.cash_limit)} a season`, 'Not allowed over the 2nd apron']],
  ['min', '✍️', 'Minimum contract', ['Any team can sign a player for the minimum', 'Even teams way over the cap']],
  ['mle', '🧾', 'Mid-level exception', ['Lets an over the cap team sign a real free agent', 'Size depends on your payroll (aprons shrink it)']],
  ['bae', '🎫', 'Bi-annual exception', ['A smaller signing exception', 'Only teams under the 1st apron, every other year']],
  ['waive', '🗑️', 'Dead money', ['Waived players still get paid', 'Their salary stays on your cap sheet']],
  ['prot', '🛡️', 'Protections and swaps', ['A protected pick stays home if it lands in the protected range', 'A swap lets the other team take the better of two picks']],
  ['kick', '💰', 'Trade kicker', ['A bonus some players get when traded, up to 15% of what\'s left', 'The team trading him pays it; his salary goes up for the new team']],
  ['buyout', '✂️', 'Buyouts', ['A player gives back money to be released and pick his next team', 'Over the 1st apron? You can\'t sign one who made more than the mid-level']],
  ['room', '🏠', 'Room exception', ['Teams that sign with cap room lose the mid-level and bi-annual', `They get a smaller room exception (about ${m1(D.cap * 0.05678)}) instead`]],
  ['elig', '🆕', 'Newly signed', ['Players who signed this offseason can\'t be traded until Dec 15', 'Own free agents with a raise above 20% from a team over the cap wait until Jan 15', 'Players signed in season wait 3 months']],
  ['ntc', '✋', 'No-trade rights', ['A few players can veto any trade they\'re in', 'Some have it in their contract; one-year re-signs get it automatically']],
  ['roster', '👥', 'Roster size', ['14 to 15 players on standard deals', 'Fewer than 14 for too long is against the rules']],
];
function unlockCard(id) {
  if (!G || !CARDS.some(c => c[0] === id)) return; G.cards = G.cards || {}; if (G.cards[id]) return;
  G.cards[id] = G.date; save(); const c = CARDS.find(c => c[0] === id); setTimeout(() => toast(`${c[1]} New CBA card: ${c[2]}. ${c[3][0]}`, 'good'), 30);
}
function cardScan() {   // cards earned from things you did
  const me = G.team, T = D.teams[me];
  G.events.filter(e => !e.ai).forEach(e => { if (e.kind === 'trade') unlockCard('first'); if (e.kind === 'sign') unlockCard(e.how); if (e.kind === 'waive') unlockCard('waive') });
  if (T.pay > D.tax) unlockCard('tax'); if (apr(T) > D.a1) unlockCard('apron1'); if (apr(T) > D.a2) unlockCard('apron2');
}
function cardsCard() {
  const got = G.cards || {}, n = Object.keys(got).length;
  return card('CBA cards', `<p class="gx-sub" style="margin-top:0">Run into a rule, keep the card. ${n} of ${CARDS.length} collected. <a href="how#cba" target="_blank" rel="noopener">Read the CBA guide</a></p><div class="gx-cards">${CARDS.filter(c => got[c[0]]).map(([id, ic, t, b]) => `<details class="gx-cbac on"><summary><span>${ic}</span><b>${t}</b></summary><ul>${b.map(x => `<li>${x}</li>`).join('')}</ul></details>`).join('')}${n < CARDS.length ? `<div class="gx-cbac"><span>🔒</span><b>${CARDS.length - n} more to find</b></div>` : ''}</div>`, `<span class="gx-sub">${n}/${CARDS.length}</span>`);
}
// ---------- owner goals: 3 quick goals with progress bars
// owner goals (live). Cap goals tell you who to move to get under, and a contender can ask the owner to go all in (Jacob 12/4)
function goalList(sc) {
  const me = G.team, T = D.teams[me], S = sims().all, st = T0.stance;
  const fr = t => Object.values(t.firsts || {}).reduce((a, b) => a + b, 0), part = n => (sc.parts.find(p => p[0].startsWith(n)) || [0, 0])[1];
  const gs = { Buy: [
      ['📈', 'Raise title odds 2+ points', (S.title1 - S.title0) * 100, 2, `${((S.title1 - S.title0) * 100 >= 0 ? '+' : '')}${((S.title1 - S.title0) * 100).toFixed(1)} pts`, 'Win now teams trade future for present'],
      ['🏆', `Projected wins ${sc.wins0 + 2}+`, sc.wins1 - sc.wins0, 2, `${sc.wins1} now`, 'One good player ≈ 2 to 4 wins'],
      T0.pay < D.tax ? ['💸', 'Stay under the tax', T.pay < D.tax ? 1 : 0, 1, T.pay < D.tax ? `${m1(D.tax - T.pay)} under` : `${m1(T.pay - D.tax)} over`, `Every $1 over ${m1(D.tax)} costs $1+`] :
      [apr(T0) > D.a2 ? '⛔' : '🧱', apr(T0) > D.a2 ? 'Get under the 2nd apron' : 'Stay under the 2nd apron', apr(T) < D.a2 ? 1 : 0, 1, apr(T) < D.a2 ? `${m1(D.a2 - apr(T))} under` : `${m1(apr(T) - D.a2)} over`, 'Over it: no combining salaries, no cash']],
    Sell: [
      ['🎟️', 'Add a 1st round pick worth of picks', part('Draft picks'), 1, `${part('Draft picks').toFixed(2)} of a first`, 'Rebuilders stock picks'],
      ['💸', T0.pay > D.tax ? 'Get under the tax' : 'Cut $10M of payroll', T0.pay > D.tax ? (T.pay < D.tax ? 1 : 0) : (T0.pay - T.pay) / 10, 1, T0.pay > D.tax ? (T.pay < D.tax ? 'under' : `${m1(T.pay - D.tax)} over`) : `${m1(Math.max(0, T0.pay - T.pay))} cut`, 'Cheap teams can absorb salary for picks'],
      ['🌱', 'Don\'t lose value', G.done ? (sc.total >= -0.02 ? 1 : 0) : 0, 1, G.done ? (sc.total >= -0.02 ? 'done' : vm(sc.total)) : '🔒 at the end', 'Never sell for less than a player is worth']],
    Hold: [
      ['⚖️', 'Win your trades (grade B or better)', G.done ? Math.max(0, sc.total) / .15 : 0, 1, G.done ? vm(sc.total) : '🔒 at the end', 'Get more value than you give'],
      ['🔐', 'Keep all your 1sts', fr(T) >= fr(T0) ? 1 : 0, 1, `${fr(T)} of ${fr(T0)}`, 'Middle teams save 1sts for later'],
      ['💸', 'Stay under the tax', T.pay < D.tax ? 1 : 0, 1, T.pay < D.tax ? `${m1(D.tax - T.pay)} under` : `${m1(T.pay - D.tax)} over`, `Every $1 over ${m1(D.tax)} costs $1+`]] }[st];
  const capLine = { Buy: T0.pay < D.tax ? D.tax : D.a2, Hold: D.tax, Sell: T0.pay > D.tax ? D.tax : null }[st];
  const ci = gs.findIndex(g => g[0] === '💸' || g[0] === '⛔' || g[0] === '🧱');
  gs.forEach((g, i) => g[6] = i === ci && capLine ? capLine : null);
  if (allInOk() && ci >= 0) { const need = st === 'Buy' ? 4 : 3, dT = (S.title1 - S.title0) * 100; gs[ci] = ['🔥', `All in: title odds +${need} pts`, dT, need, `${dT >= 0 ? '+' : ''}${dT.toFixed(1)} pts`, `The owner OK'd going over the ${capLine === D.a2 ? '2nd apron' : 'tax'} on ${fmtD(G.allIn.date)}. Now it has to pay off`, null] }
  return gs;
}
const allInOk = () => !!(G.allIn && G.allIn.ok);
function askAllIn() {
  const S = sims().all, st = T0.stance, odds = S.title1, bar = st === 'Buy' ? .04 : .05;
  const ok = st !== 'Sell' && odds >= bar;
  G.allIn = { ok, date: G.date, wk: wkIdx(), odds, st };
  save(); render(true);
}
function capHelp(line) {   // who you could move, taking nothing back, to get under the line
  const me = G.team, T = D.teams[me], over = gapTo(T, line); if (over <= 0) return '';
  const ps = liveRoster(me).filter(p => !(p.elig && p.elig > G.date) && p.sal > 0.5), cost = p => Math.max(0, p.surplus || 0);
  const takers = sal => E.TEAMS.filter(t => t !== me && (D.cap - D.teams[t].pay >= sal || (D.teams[t].tpe || []).some(x => x.amount >= sal && (!x.expires || x.expires > G.date))));
  let opts = ps.filter(p => p.sal >= over - 1e-6 && p.sal <= over * 3 + 12).sort((a, b) => cost(a) - cost(b) || a.sal - b.sal).slice(0, 3).map(p => ({ ps: [p], sal: p.sal, cost: cost(p) }));
  if (!opts.length) { const pr = []; ps.forEach((a, i) => ps.slice(i + 1).forEach(b => { if (a.sal + b.sal >= over) pr.push({ ps: [a, b], sal: a.sal + b.sal, cost: cost(a) + cost(b) }) })); opts = pr.sort((x, y) => x.cost - y.cost).slice(0, 2) }
  if (!opts.length) return `<p class="gx-sub">You're ${m1(over)} over. No one or two players cover that alone: it takes a bigger deal.</p>`;
  return `<div class="gx-caph"><b>${m1(over)} over. Who you could move, taking no salary back:</b>${opts.map(o => { const tk = takers(o.ps[0].sal).slice(0, 3);
    return `<div class="gx-capo"><span><b>${o.ps.map(p => esc(p.name)).join(' + ')}</b> <small>${m1(o.sal)} · gets you ${m1(o.sal - over)} under · ${o.cost < .3 ? 'no real value lost (paid about what he\'s worth or more)' : `costs about ${m1(o.cost)} of value`}${tk.length ? ` · could absorb him: ${tk.join(', ')}` : ' · nobody has room or an exception big enough, so you\'d take some salary back'}</small></span><button class="gx-btn sm" type="button" data-act="dumpfind" data-n="${esc(o.ps[0].name)}">Find offers</button></div>` }).join('')}<small class="gx-sub">Cheapest to give up first: the least value over his contract. Taking a smaller salary back still works if it keeps you under.</small></div>`;
}
function allInHtml(line) {
  const st = T0.stance, T = D.teams[G.team], a = G.allIn, what = line === D.a2 ? '2nd apron' : 'tax';
  if (st === 'Sell' || !line || gapTo(T, line) <= 0 && !a) return '';
  if (a && a.ok) return `<div class="gx-owner ok"><b>🏢 Owner:</b> "We're going for it. Go over the ${what}. Just bring back a title shot."</div>`;
  if (a && !a.ok && a.wk === wkIdx()) return `<div class="gx-owner no"><b>🏢 Owner:</b> "At ${(a.odds * 100).toFixed(1)}% title odds? No. Get us back under the ${what}." <small>Ask again next week.</small></div>`;
  return `<div class="gx-owner"><span>Think this is your year? The owner might let you go over the ${what}.</span><button class="gx-btn sm" type="button" data-act="allin">🔥 Ask to go all in</button></div>`;
}
function ownerGoals(sc) {
  const gs = goalList(sc), done = gs.filter(g => g[2] >= g[3]).length; ownerGoals.done = done;
  return card('Owner goals', `<div class="gx-goals">${gs.map(([ic, t, v, tgt, now, tip, line]) => { const pct = Math.max(0, Math.min(1, v / tgt)), ok = v >= tgt; return `<div class="gx-goal${ok ? ' ok' : ''}"><div class="gx-gh"><span>${ok ? '✅' : ic}</span><b>${t}</b><i>${now}</i></div><div class="gx-gbar"><i style="width:${(pct * 100).toFixed(0)}%"></i></div><small>${tip}</small>${line ? (ok ? '' : capHelp(line)) + allInHtml(line) : ''}</div>` }).join('')}</div>`, `<span class="gx-sub">${done}/3 done</span>`);
}
let goalsQ = false;
function goalsQuick(sc) {
  if (!goalsQ) return ''; const gs = goalList(sc);
  return `<div class="gx-gq">${gs.map(([ic, t, v, tgt, now]) => `<span class="${v >= tgt ? 'ok' : ''}">${v >= tgt ? '✅' : ic} <b>${t}</b> <i>${now}</i></span>`).join('')}<button class="gx-btn sm ghost" type="button" data-act="goalshome">Details and help ▸</button></div>`;
}
// middle teams pick a direction (Jacob 12/4: "you can kind of choose if you're gonna reset or go for it, and be graded on your plan").
// Open until your first sim or move, so you can't wait and pick whichever grades better
const dirLocked = () => G.events.some(e => !e.ai);
function dirPick() {
  if (DAILY || T0.stance !== 'Hold' || G.dir || dirLocked()) return '';
  return `<li class="gx-dirp">🧭 <b>Your call: pick a direction</b> before your first sim or move.<div class="gx-row"><button class="gx-btn pri sm" type="button" data-act="dir" data-d="Buy" title="Win now goals">🏆 Go for it <small>80% this season</small></button><button class="gx-btn sm" type="button" data-act="dir" data-d="Sell" title="Rebuild goals">🌱 Reset <small>80% long term</small></button><button class="gx-btn ghost sm" type="button" data-act="dir" data-d="Hold">⚖️ Stay flexible <small>50/50</small></button></div></li>`;
}
// team primary colors (Jacob 12/4: color the trade partner cards; groups stay by plan)
const TCOL = { ATL: '#E03A3E', BOS: '#007A33', BKN: '#3a3a3a', CHA: '#00788C', CHI: '#CE1141', CLE: '#860038', DAL: '#00538C', DEN: '#0E2240', DET: '#C8102E', GSW: '#1D428A', HOU: '#CE1141', IND: '#002D62', LAC: '#C8102E', LAL: '#552583', MEM: '#5D76A9', MIA: '#98002E', MIL: '#00471B', MIN: '#0C2340', NOP: '#0C2340', NYK: '#006BB6', OKC: '#007AC1', ORL: '#0077C0', PHI: '#006BB6', PHX: '#1D1160', POR: '#E03A3E', SAC: '#5A2D81', SAS: '#C4CED4', TOR: '#CE1141', UTA: '#753BBD', WAS: '#002B5C' };
// team colors for your run (12/4, Jacob: "color coordinate certain things to the team you choose"). Second color is the team's other main color;
// --ta is whichever of the two reads better on the dark page, lifted toward white if both are too dark (Denver navy, Brooklyn black)
const TCOL2 = { ATL: '#C1D32F', BOS: '#BA9653', BKN: '#FFFFFF', CHA: '#1D1160', CHI: '#000000', CLE: '#FDBB30', DAL: '#B8C4CA', DEN: '#FEC524', DET: '#1D42BA', GSW: '#FFC72C', HOU: '#C4CED4', IND: '#FDBB30', LAC: '#1D428A', LAL: '#FDB927', MEM: '#12173F', MIA: '#F9A01B', MIL: '#EEE1C6', MIN: '#78BE20', NOP: '#85714D', NYK: '#F58426', OKC: '#EF3B24', ORL: '#C4CED4', PHI: '#ED174C', PHX: '#E56020', POR: '#000000', SAC: '#63727A', SAS: '#000000', TOR: '#000000', UTA: '#000000', WAS: '#E31837' };
const _rgb = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)), _lum = h => { const [r, g, b] = _rgb(h).map(v => { v /= 255; return v <= .03928 ? v / 12.92 : Math.pow((v + .055) / 1.055, 2.4) }); return .2126 * r + .7152 * g + .0722 * b };
const _mix = (h, w) => '#' + _rgb(h).map(v => Math.round(v + (255 - v) * w).toString(16).padStart(2, '0')).join('');
function tLift(t, min = .07) {   // a team's main color for the dark page: very dark navies switch to the team's second color (Denver gold), else lift toward white
  let base = TCOL[t] || '#555555'; const c2 = TCOL2[t], sat = h => { const v = _rgb(h); return Math.max(...v) - Math.min(...v) };
  if (_lum(base) < .035 && c2 && sat(c2) > 60 && _lum(c2) > .05) base = c2;
  let c = base; for (let w = .08; _lum(c) < min && w < .9; w += .08) c = _mix(base, w); return c }   // a team's main color, lifted just enough to show on the dark page
function teamTheme(t) {
  const R = document.documentElement; if (!t || !TCOL[t]) { R.classList.remove('tm'); return }
  const rgb = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)), lum = h => { const [r, g, b] = rgb(h).map(v => { v /= 255; return v <= .03928 ? v / 12.92 : Math.pow((v + .055) / 1.055, 2.4) }); return .2126 * r + .7152 * g + .0722 * b };
  const mix = (h, w) => '#' + rgb(h).map(v => Math.round(v + (255 - v) * w).toString(16).padStart(2, '0')).join('');
  const c1 = TCOL[t], c2 = TCOL2[t] || c1, best = [c1, c2].filter(c => lum(c) < .85).sort((a, b) => lum(b) - lum(a))[0] || c1;
  let ta = best; for (let w = .1; lum(ta) < .16 && w < .9; w += .1) ta = mix(best, w);   // readable on the dark panels
  const p1 = tLift(t), fill = lum(p1) > .5 ? c2 : p1;   // the solid fill for badges and buttons (San Antonio silver → black)
  R.style.setProperty('--t1', fill); R.style.setProperty('--t2', fill === c2 ? c1 : c2); R.style.setProperty('--ta', ta);
  R.style.setProperty('--tf', lum(fill) > .35 ? '#10141c' : '#ffffff'); R.classList.add('tm');
}
// where a team sits on the cap ladder, only the highest line it's past (Jacob 12/4: show it when picking a trade partner)
function capChip(t) { const p = D.teams[t].pay, x = xa(D.teams[t]), [k, l] = p + x >= D.a2 ? ['a2', '2nd apron'] : p + x >= D.a1 ? ['a1', '1st apron'] : p >= D.tax ? ['tx', 'In the tax'] : p >= D.cap ? ['oc', 'Over cap'] : ['uc', 'Under cap'];
  return `<i class="gx-capc ${k}" title="Payroll ${m1(p)}${x > .05 ? `, ${m1(p + x)} for the aprons` : ''}">${l} · ${m1(p)}</i>` }
function homeTab(sc) {
  const t = G.team, T = D.teams[t], S = sims().all, mine = G.events.filter(e => !e.ai && e.kind !== 'week');
  const weeks = G.events.filter(e => e.kind === 'week'), lw = weeks[weeks.length - 1];
  let lastWeek = '';
  if (lw && lw.g != null) { const gs = SCHED.filter(g => inWeek(g, lw.from, lw.date) && (g[1] === t || g[2] === t)); const w = gs.filter(g => G.results[g.join('|')] === t).length; lastWeek = `${w}-${gs.length - w}` }
  const lgN = lw ? G.events.filter(e => e.ai && e.kind === 'trade' && e.date === lw.date).length : 0;
  const tiles = [['Record', `${T.w}-${T.l}`, lastWeek ? `last week ${lastWeek}` : `${T0.w}-${T0.l} when you took over`], ['Projected wins', sc.wins1, sc.wins1 !== sc.wins0 ? `${sc.wins0} before your moves` : 'over 82 games'],
    ['Title odds', pc(S.title1), `top 6 seed ${Math.round(S.top6_1 * 100)}%`], ['Payroll', m1(T.pay), stI(T.pay, xa(T)) + (xa(T) > .05 ? ` · ${m1(apr(T))} for the aprons` : '')], ['Roster', `${T.roster}/${Math.max(15, T.ros_max || 15)}`, T.roster < 14 ? 'need 14: sign someone' : T.roster > Math.max(15, T.ros_max || 15) ? 'too many: waive someone' : T.roster > 15 ? 'legal (hardship spots)' : 'legal']];
  const msgs = [];
  (G.offers || []).forEach((o, i) => { let res; try { res = E.evaluate(o.st) } catch (e) { return } if (!res[t] || !legalAll(o.st, res)) return; const s = res[t].s;
    const get = s.inP.map(p => `${p.name} (${ov(p)})`).concat(s.pkIn.map(e => shortPick(e.label))).join(' + ') || 'cap relief';
    if (o.showC && !o._opts) o._opts = counterOpts(o);
    const cp = o.showC ? `<div class="gx-cpanel"><b>Counter: ask for one more thing</b>${o._opts.length ? o._opts.map((c, j) => `<button class="gx-btn" type="button" data-act="oc" data-i="${i}" data-j="${j}">+ ${esc(c.label)} <small>${TIERW[tierOf(c.r[o.from])]}</small></button>`).join('') : '<p class="gx-sub">Nothing more they could add that keeps it legal.</p>'}<button class="gx-btn gx-own" type="button" data-act="oopen" data-i="${i}">✏️ Make your own counter</button><small class="gx-sub">${patBar(o.from)} · insulting asks end the call, close ones barely cost patience</small></div>` : '';
    msgs.push(`<div class="gx-msg offer${o.call ? ' gx-call' : ''}" id="gx-off-${i}"><div class="gx-mfrom"><span class="gx-logo sm">${o.from}</span><b>${o.call ? '📞 ' : ''}Trade offer from ${esc(NM[o.from])}</b><span class="gx-tag">open until the week ends</span></div>
${o.reply ? `<p class="gx-gmsay">💬 ${esc(o.reply)}</p>` : ''}<ul class="gx-notes2"><li>They want <b>${esc(o.player)}</b></li><li>They give <b>${esc(get)}</b></li></ul>
<div class="gx-row"><button class="gx-btn pri" type="button" data-act="oa" data-i="${i}">Accept</button><button class="gx-btn" type="button" data-act="ocshow" data-i="${i}">↩️ Counter</button><button class="gx-btn" type="button" data-act="oopen" data-i="${i}">See details</button><button class="gx-btn ghost" type="button" data-act="od" data-i="${i}">Decline</button></div>${cp}</div>`) });
  if (lw) msgs.push(`<div class="gx-msg"><div class="gx-mfrom"><span class="gx-logo sm lg">NBA</span><b>Week recap · ${fmtD(lw.date)}</b></div><ul class="gx-notes2">${lastWeek ? `<li>🏀 Went <b>${lastWeek}</b> · now ${T.w}-${T.l}</li>` : ''}<li>${lgN ? `🚨 <b>${lgN} trade${lgN > 1 ? 's' : ''}</b> around the league` : '😴 No trades around the league'}</li></ul><div class="gx-row"><button class="gx-btn" type="button" data-tab="league">League news</button><button class="gx-btn" type="button" data-tab="sched">Schedule</button></div></div>`);
  msgs.push(`<div class="gx-msg owner"><div class="gx-mfrom"><span class="gx-logo sm own">GM</span><b>From the owner</b><span class="gx-tag">${fmtD(G.began)}</span></div>
<ul class="gx-notes2"><li>🎯 Plan: <b>${GOAL_SHORT[T0.stance].toLowerCase()}</b>${T0.hold ? ' (your call)' : ''}</li>${dirPick()}<li>📅 Deadline: <b>${fmtD(DEADLINE)}</b></li><li>📉 Fix these: ${E.needsOf(G.team).length ? E.needsOf(G.team).map(([i, r]) => `<span class="gx-chip">${capW(E.SKN[i])} · ${r}${ord(r)}</span>`).join(' ') : T0.needs.map(n => `<span class="gx-chip">${esc(n.need)} · ${n.rank}${ord(n.rank)}</span>`).join(' ')}</li><li>📞 Other teams will call with offers</li><li>⚠️ Every move is final</li></ul></div>`);
  const fits = faList().filter(f => !f.f.signed).slice(0, 9), dl = days(G.date, DEADLINE);
  const news = G.events.slice(G.simFrom || 0).filter(e => e.ai && e.kind === 'trade').reverse();   // every league trade since your last sim (Jacob 12/4)
  const top = `${dl > 0 && dl <= 14 ? `<div class="gx-dlb${dl <= 7 ? ' hot' : ''}">⏰ <b>${dl} day${dl > 1 ? 's' : ''} to the deadline</b>${dl <= 7 ? ' · deadline week: teams are desperate, prices move' : ' · teams start making moves'}</div>` : ''}${news.length ? `<div class="gx-ticker"><b class="gx-tkh">🚨&nbsp; ${news.length} trade${news.length > 1 ? 's' : ''} since your last sim</b>${news.map(e => `<div class="gx-tk"><span class="gx-nd">${fmtD(e.date)}</span>${tradeRows(e)}</div>`).join('')}</div>` : ''}`;
  tiles.splice(1, 0, ['Deadline', dl > 0 ? `${dl} days` : 'passed', fmtD(DEADLINE)]);
  const tl = SIMPLE ? tiles.filter(x => ['Record', 'Title odds', 'Payroll', 'Roster'].includes(x[0])) : tiles;
  return `${top}<div class="gx-tiles${SIMPLE ? ' s4' : ''}">${tl.map(([l, v, n]) => `<div class="gx-tile"><span>${l}</span><b>${v}</b><i>${n}</i></div>`).join('')}</div>
<div class="gx-home"><div>${card('Inbox', `<div class="gx-msgs">${msgs.join('')}</div>`, `<span class="gx-sub">${(G.offers || []).length ? `${G.offers.length} offer${G.offers.length > 1 ? 's' : ''} waiting` : 'no offers right now'}</span>`)}</div>
<div>${ownerGoals(sc)}${SIMPLE ? '' : gradeCard(sc)}
${SIMPLE && T.roster >= 14 ? '' : card('Free agents who fit', `<div class="gx-list">${fits.map((x, i) => `<div class="gx-li${i > 2 ? ' gx-extra' : ''}"${i > 2 ? ' style="display:none"' : ''}>${badge(x.f)}<span><b>${esc(x.f.name)}</b><small>asks ${x.f.ask > x.f.full + .01 ? m1(x.f.ask) : 'the minimum'} · ${x.good.slice(0, 2).map(esc).join(', ') || 'no clear strength'}</small></span></div>`).join('') || '<p class="gx-sub">Nobody left who fits.</p>'}</div><div class="gx-row gx-foot"><button class="gx-btn" type="button" data-tab="fa">Open free agency</button></div>`)}
${cardsCard()}${mine.length ? card('Your moves', `<div class="gx-feed">${mine.slice().reverse().map(m => `<div class="gx-fi"><span>${fmtD(m.date)}</span><p>${esc(m.text)}</p></div>`).join('')}</div>`) : ''}</div></div>`;
}
const ord = n => [11, 12, 13].includes(n % 100) ? 'th' : ['th', 'st', 'nd', 'rd'][n % 10] || 'th';
function gradeCard(sc) {
  if (!G.done) return card('Your grade', `<div class="gx-grade"><span class="gx-letter big">🔒</span><div><b>${days(G.date, DEADLINE) > 0 ? 'Revealed at the deadline' : 'The deadline has passed: your grade is ready'}</b><ul class="gx-notes2"><li>Graded on your plan: ${GOAL_SHORT[T0.stance].toLowerCase()}</li><li>Only your moves count</li><li>Score out of 100: beat your friends</li></ul></div></div>${days(G.date, DEADLINE) > 0 ? '' : '<div class="gx-row gx-foot gx-gfoot"><button class="gx-btn pri gx-blink" type="button" data-act="finish">🏁 See your final grade</button></div>'}`);
  const names = { 'Title odds': 'Title odds', 'Top 6 seed odds': 'Top 6 seed odds', 'Player value': 'Player value', 'Draft picks': 'Draft picks', 'Money (tax and cash)': 'Money' };
  return card(G.done ? 'Final grade' : 'Your grade so far', `<div class="gx-grade"><span class="gx-letter big g-${sc.grade[0]}">${sc.grade}</span>${(n => `<span class="gx-score sm"><b>${n.total}</b><i>/100</i></span>`)(scoreOf(sc))}<div><b>${sc.total >= .05 ? 'Ahead' : sc.total > -.05 ? 'Even' : 'Behind'}: ${vm(sc.total)} in value</b><ul class="gx-notes2"><li>Graded on your plan: ${GOAL_SHORT[T0.stance].toLowerCase()} (${Math.round((BLEND[T0.stance] ?? .5) * 100)}% this season, ${Math.round((1 - (BLEND[T0.stance] ?? .5)) * 100)}% long term)</li><li>Only your moves count</li><li>C = you stood pat</li></ul></div></div>
${(() => { const n = scoreOf(sc), row = p => `<tr><td>${names[p[0]] || p[0]}</td><td class="r">${p[2]}</td><td class="r ${p[1] > .005 ? 'pos' : p[1] < -.005 ? 'neg' : ''}">${vm(p[1])}</td></tr>`, hd = (t, v, w) => `<tr class="gx-th2"><td colspan="2"><b>${t}</b> · counts ${Math.round(w * 100)}%</td><td class="r"><b>${v} (${scoreLetter(v)})</b></td></tr>`;
  return `<table class="gx-t"><tbody>${hd('📅 This season', n.season, n.w)}${[0, 1, 4].map(i => row(sc.parts[i])).join('')}${hd('🔭 Long term', n.long, 1 - n.w)}${[2, 3].map(i => row(sc.parts[i])).join('')}<tr class="gx-th2"><td colspan="2"><b>🎯 Owner goals</b> · ${n.goals} of 3</td><td class="r"><b>+${GOAL_PTS * n.goals}</b></td></tr>${goalList(sc).map(g => `<tr><td>${g[2] >= g[3] ? '✅' : '⬜'} ${esc(g[1])}</td><td class="r" colspan="2">${esc(String(g[4]))}</td></tr>`).join('')}</tbody></table>` })()}
<details class="gx-math"><summary>How grading works</summary><ul class="gx-why"><li>Sims the season ${NSIM.toLocaleString()} times with and without your moves</li><li>Player value = what they should give your team over the next six seasons</li><li>$20M ≈ one average 1st round pick</li></ul></details>`);
}

// ---------- Roster ----------
function strengths(sk) { const e = Object.entries(sk || {}); return { good: e.filter(([, v]) => v >= .75).sort((a, b) => b[1] - a[1]).map(x => x[0]), bad: e.filter(([, v]) => v <= .25).sort((a, b) => a[1] - b[1]).map(x => x[0]) } }
function capBar(T) {
  const mx = D.a2 * 1.08, pct = v => (Math.min(v, mx) / mx * 100).toFixed(1);
  return `<div class="gx-cap"><div class="gx-capfill ${apr(T) >= D.a1 ? 'hot' : T.pay >= D.tax ? 'warm' : ''}" style="width:${pct(T.pay)}%"></div>${[['Cap', D.cap], ['Tax', D.tax], ['1st', D.a1], ['2nd', D.a2]].map(([l, v], i) => `<span class="gx-capmk${i % 2 ? ' up' : ''}" style="left:${pct(v)}%"><i>${l}</i></span>`).join('')}</div><div class="gx-caplg">${[['Salary cap', D.cap], ['Luxury tax', D.tax], ['1st apron', D.a1], ['2nd apron', D.a2]].map(([l, v]) => `<span class="${gapTo(T, v) >= 0 ? 'over' : ''}"><i>${l}</i><b>${m1(v)}</b><em>${gapTo(T, v) >= 0 ? `${m1(gapTo(T, v))} over` : `${m1(-gapTo(T, v))} under`}</em></span>`).join('')}</div>`;
}
function blockLine() { const b = (E.PL[G.team] || []).filter(p => !p.dead && onBlock(p.name)); return `<div class="gx-blkbar"><b>🏷️ Trade block</b> ${b.length ? b.map(p => esc(p.name)).join(', ') + '<small>Teams call about these players every week, more teams call, and surprise calls come more often (up to 2 a week).</small>' : '<small>Nobody yet. Tap a player, then "Put on the trade block" to get more offers for him.</small>'}</div>` }
function rosterTab() {
  const me = G.team, T = D.teams[me], ps = sortS((E.PL[me] || []).filter(p => !p.dead), RS, RGET), open = days(G.date, DEADLINE) > 0;
  const rows = ps.map(p => {
    const k = p.name, on = rosterOpen === k, st = strengths(p.skills), lock = p.elig && p.elig > G.date;
    return `<tr class="gx-pr${on ? ' on' : ''}" data-act="ropen" data-n="${esc(k)}"><td>${badge(p)}</td><td class="l"><b>${esc(p.name)}</b>${fire(p)}${onBlock(k) ? '<span class="gx-blk" title="On your trade block">🏷️ Block</span>' : ''}<small>${[primary(p), p.age ? Math.floor(p.age) + ' yrs' : ''].filter(Boolean).join(' · ')}</small></td><td class="r hide-s">${p.mpg ? Math.round(p.mpg) : ''}</td><td class="r">${p.box ? p.box.ppg : '—'}</td><td class="r hide-xs">${p.box ? p.box.rpg : '—'}</td><td class="r hide-xs">${p.box ? p.box.apg : '—'}</td><td class="r hide-s">${p.box && p.box.ts ? Math.round(p.box.ts * 100) : '—'}</td><td class="r">${m1(p.sal)}<small>${thru(p)}</small></td><td class="l hide-xs gx-sm">${contractWord(p).replace(/^an? /, '').replace(' contract', '')}</td></tr>` +
      (on ? `<tr class="gx-pd"><td colspan="10"><div class="gx-pdin"><div><p><b>Good at:</b> ${st.good.map(esc).join(', ') || 'nothing stands out'}<br><b>Weak at:</b> ${st.bad.map(esc).join(', ') || 'nothing stands out'}${styleLines(p)}${opTeams(p)}</p>
<div class="gx-statbox"><span><i>Overall</i><b>${ov(p)}</b></span><span><i>Minutes</i><b>${p.mpg}</b></span><span><i>Impact</i><b class="${p.imp >= 0 ? 'pos' : 'neg'}">${f1(p.imp)}</b></span><span><i>Value ÷ $</i><b class="${xCost(p) >= 1.5 ? 'pos' : xCost(p) < .8 ? 'neg' : ''}">${xCost(p).toFixed(1)}x</b></span><span><i>Contract</i><b>${contractWord(p).replace(/^an? /, '').replace(' contract', '')}</b></span><span><i>Trade chance</i><b>${p.tc != null ? Math.round(p.tc * 100) + '%' : '—'}</b></span></div>
<p class="gx-sub"><b>Overall</b> is how good he is, from his production. <b>Impact</b> is different: how many points per 100 possessions better his team plays with him on the floor (plus/minus with teammates and opponents adjusted for). Teams trade on impact and contract, so a player can be worth more in a trade than his overall says. <b>Contract</b> compares his pay to what players like him get. ${impactWord(p.imp)[0].toUpperCase() + impactWord(p.imp).slice(1)}.${lock ? ` Can't be traded until ${fmtD(p.elig)}.` : ''}</p></div>
<div class="gx-row">${open && !lock ? `<button class="gx-btn pri" type="button" data-act="shop" data-n="${esc(k)}">Shop him: find offers</button>` : ''}${open ? `<button class="gx-btn${onBlock(k) ? ' on' : ''}" type="button" data-act="block" data-n="${esc(k)}" title="Teams call about block players more often, and more teams call">${onBlock(k) ? '✓ On the trade block (take off)' : '🏷️ Put on the trade block'}</button>` : ''}<button class="gx-btn ghost" type="button" data-act="buyout" data-n="${esc(k)}" title="He gives back part of what he's owed, then becomes a free agent">Buy out${p.sal > 2.6 ? ` (he gives back ${m1(buyoutInfo(p).gb)})` : ''}</button><button class="gx-btn ghost" type="button" data-act="waive" data-n="${esc(k)}">Waive</button></div></div>${shopOut && rosterOpen === k ? `<div id="gm-shopme">${shopOut}</div>` : ''}</td></tr>` : '')
  }).join('');
  return `<div class="gx-two">${card('Roster', `<div class="gx-tw"><table class="gx-t gx-roster"><thead><tr>${thS(RS, 'ovr', 'Ovr', 'rsort')}${thS(RS, 'name', 'Player', 'rsort', 'l')}${thS(RS, 'min', 'Min', 'rsort', 'r hide-s')}${thS(RS, 'pts', 'Pts', 'rsort', 'r')}${thS(RS, 'reb', 'Reb', 'rsort', 'r hide-xs')}${thS(RS, 'ast', 'Ast', 'rsort', 'r hide-xs')}${thS(RS, 'ts', 'TS%', 'rsort', 'r hide-s')}${thS(RS, 'sal', 'Salary', 'rsort', 'r')}${thS(RS, 'con', 'Contract', 'rsort', 'l hide-xs')}</tr></thead><tbody>${rows}</tbody></table></div>${blockLine()}<p class="gx-sub">Tap a column to sort, tap again to flip it. Tap a player for impact, contract, offers and waiving.</p>`, `<span class="gx-sub">${rosTxt(T)}</span>`)}
<div>${rotationCard()}</div></div>`;
}
// ---------- Cap page (Jacob 12/4): everything money in one place
function rotationCard() {
  const me = G.team, ps = liveRoster(me), cur = rotCur(), tot = rotTotal(cur), st = starters(), inStart = new Set(Object.values(st)), on = rotOn();
  const d = rotDelta(), wp = d * D.wpp * 100, P = n => ps.find(p => p.name === n);
  const row = (p, lab, slot) => `<div class="gx-rr${inStart.has(p.name) ? ' st' : ''}" data-row="${esc(p.name)}"><span class="gx-rs">${lab}</span><span class="gx-rn"><b class="gx-drag" data-drag="${esc(p.name)}" title="Drag onto another player to swap">⠿ ${esc(p.name)}${fire(p)}</b><small>${slot && !slotOk(p, slot) ? '<i class="gx-oop">out of position</i> ' : ''}${primary(p)} · ${ov(p)} ovr · usually ${Math.round(p.mpg || 0)} min</small></span><div class="gx-rsl"><input type="range" class="gx-sl" min="0" max="48" step="1" value="${cur[p.name] || 0}" data-rot="${esc(p.name)}" aria-label="Minutes for ${esc(p.name)}"><div class="gx-pm"><button type="button" class="gx-pmb" data-act="rotm" data-n="${esc(p.name)}" aria-label="One less minute for ${esc(p.name)}">−</button><b class="gx-rm" data-rm="${esc(p.name)}">${cur[p.name] || 0}</b><button type="button" class="gx-pmb" data-act="rotp" data-n="${esc(p.name)}" aria-label="One more minute for ${esc(p.name)}">+</button></div></div></div>`;
  const bench = ps.filter(p => !inStart.has(p.name)).sort((a, b) => (cur[b.name] || 0) - (cur[a.name] || 0) || ov(b) - ov(a));
  const left = 240 - tot;
  return card('Rotation', `<p class="gx-sub" style="margin-top:0">Drag a name onto another to swap them. Minutes must add up to 240. More minutes = more of that player's impact.</p>
<div class="gx-rtot ${left === 0 ? 'ok' : 'off'}" id="gm-rtot"><b>${tot} of 240 minutes</b><span>${left === 0 ? (on ? '✓ In use for your games' : '✓ Adds up') : left > 0 ? `${left} left to hand out. Until it's exactly 240 your games use the suggested minutes.` : ''}</span><i style="--w:${Math.min(100, tot / 2.4)}%"></i></div>
<div class="gx-rhead"><h4 class="gx-h4">Starters</h4><button class="gx-btn sm" type="button" data-act="rotreset">↺ Suggested minutes</button></div>${SLOTS.map(sl => P(st[sl]) ? row(P(st[sl]), sl, sl) : '').join('')}
<h4 class="gx-h4">Bench</h4>${bench.map(p => row(p, primary(p))).join('')}
<div class="gx-kv"><span>Effect on your team</span><b class="${d > .05 ? 'pos' : d < -.05 ? 'neg' : ''}">${d >= 0 ? '+' : ''}${d.toFixed(1)} pts per 100 · ${wp >= 0 ? '+' : ''}${wp.toFixed(1)}% a game</b></div>
<p class="gx-sub">Overalls don't move with minutes. Overall rates how good a player is per minute; minutes decide how much of that your team gets. Capped at ±3 points per 100. Nobody plays more than 48.</p>`);
}
function capTab() {
  const me = G.team, T = D.teams[me], tp = (T.tpe || []).filter(x => x.amount > 0.5), fr = Object.entries(T.firsts).filter(([, n]) => n > 0);
  const ps = (E.PL[me] || []).filter(p => !p.dead).sort((a, b) => b.sal - a.sal), yrs = [0, 1, 2, 3], Y = 2026;
  const cell = (p, y) => y < (p.years || 1) ? m1(y === 0 ? p.sal : (p.next > 0 ? p.next : p.sal)) : '';
  const tot = y => ps.reduce((a, p) => a + (y < (p.years || 1) ? (y === 0 ? p.sal : (p.next > 0 ? p.next : p.sal)) : 0), 0);
  const dead = (T.dead || []).reduce ? (T.dead || []).reduce((a, d) => a + (d.amount || 0), 0) : 0;
  // 12/4 polish: show dead money so payroll adds up, and so the left column isn't half empty
  const deadL = D.players.filter(p => p.team === me && p.dead).sort((a, b) => b.sal - a.sal), deadT = deadL.reduce((a, p) => a + p.sal, 0), other = T.pay - tot(0) - deadT;
  const deadCard = card('Dead money', `<p class="gx-sub" style="margin-top:0">Waived players you still pay. It counts on the cap.</p><div class="gx-kv">${deadL.map(p => `<span>${esc(p.name)}</span><b>${m1(p.sal)}</b>`).join('') || '<span>None</span><b>$0</b>'}</div>
<div class="gx-kv gx-sumkv"><span>Roster</span><b>${m1(tot(0))}</b><span>+ Dead money</span><b>${m1(deadT)}</b>${other > .3 ? `<span>+ Cap holds and other</span><b>${m1(other)}</b>` : ''}<span>= Payroll</span><b>${m1(T.pay)}</b></div>`);
  return `<div class="gx-capg"><div>${card('Cap sheet', `${capBar(T)}<div class="gx-kv"><span>Payroll</span><b>${m1(T.pay)}</b>${xa(T) > .05 ? `<span title="Aprons also count bonuses a player isn't expected to hit">For the aprons</span><b>${m1(apr(T))}</b>` : ''}<span>Status</span><b>${stI(T.pay, xa(T))}</b>${T.hard_cap ? `<span>Hard cap</span><b>${m1(T.hard_cap)}</b>` : ''}<span>Mid-level left</span><b>${T.mle && T.mle.available > .5 ? m1(T.mle.available) : 'none'}</b><span>Trade exceptions</span><b>${tp.map(x => `<span title="${esc(x.from)}">${m1(x.amount)} (${esc(/ with ([A-Z]{3})/.test(x.from) ? x.from.match(/ with ([A-Z]{3})/)[1] + ' deal' : x.from)})</span>`).join(', ') || 'none'}</b><span>Cash left to send</span><b>${m1(Math.max(0, D.cash_limit - cashUsed(me)))}</b><span>Own firsts</span><b>${fr.map(([y, n]) => n > 1 ? `${y} (${n})` : y).join(', ') || 'none'}</b></div>
<ul class="gx-notes2"><li>💸 Over ${m1(D.tax)}: luxury tax, $1+ per $1 over</li><li>🧱 Over ${m1(D.a1)}: no taking back extra salary in trades</li><li>⛔ Over ${m1(D.a2)}: no combining salaries, no cash</li></ul>`)}${deadCard}</div>
${card('Contracts by season', `<div class="gx-tw"><table class="gx-t"><thead><tr><th class="l">Player</th>${yrs.map(y => `<th class="r">${Y + y}-${String(Y + y + 1).slice(2)}</th>`).join('')}</tr></thead><tbody>${ps.map(p => `<tr><td class="l"><b>${esc(p.name)}</b>${p.opt ? `<small>${esc(p.opt)} option</small>` : ''}</td>${yrs.map(y => `<td class="r">${cell(p, y)}</td>`).join('')}</tr>`).join('')}<tr class="gx-tot"><td class="l"><b>Total</b></td>${yrs.map(y => `<td class="r"><b>${m1(tot(y))}</b></td>`).join('')}</tr></tbody></table></div><p class="gx-sub">Later seasons use each player's next salary as a flat estimate. Options and raises aren't modeled past next season.</p>`)}</div>
${card('Picks', `<div class="gx-pkgrid">${(D.picks[me] || []).map(q => `<div class="gx-pkc"><span class="gx-pk ${q.rd === 1 ? 'r1' : ''}">${q.rd === 1 ? '1st' : '2nd'}</span><span><b>${esc(shortPick(q.label))}</b><small>worth ${q.value.toFixed(2)} of a first${q.frozen ? ' · frozen' : ''}</small></span></div>`).join('')}</div>`)}`;
}
async function findAway(name) {
  const me = G.team, p = E.findP(me, name); if (!p) return; finderName = name;
  finderOut = '<p class="gx-sub">Calling around the league…</p>'; render(true);
  await new Promise(r => setTimeout(r, 30));
  const found = [];
  for (const b of E.TEAMS.filter(t => t !== me)) {   // every team, their firsts allowed: the best offer each would make that isn't a rip off for you
    let ds = []; try { ds = E.findDeals(b, p, true, true) } catch (e) { }
    const d = ds.filter(x => E.okFor(x.r, b) && x.r[me].gain.total >= -0.35 && saneOffer(x.r, b)).sort((x, y) => y.r[me].gain.total - x.r[me].gain.total)[0]; if (!d) continue;
    const st = E.clone(d.st); st.date = G.date; st.cashTo = {}; const r = E.evaluate(st); if (legalAll(st, r) && E.okFor(r, b) && saneOffer(r, b)) found.push({ b, st, r });
  }
  found.sort((x, y) => y.r[me].gain.total - x.r[me].gain.total).splice(5);
  window.__shop = found;
  finderOut = found.length ? `<div class="gx-offers">${found.map((o, i) => { const s = o.r[me].s, get = s.inP.map(x => `${x.name} (${ov(x)})`).concat(s.pkIn.map(e => shortPick(e.label))).join(' + ');
    return `<div class="gx-offer"><span class="gx-logo sm">${o.b}</span><span><b>${esc(get)}</b><small>from ${esc(NM[o.b])} · ${dealWord(o.r[me].gain.total)} for you${winShort(o.r[me])}</small></span><button class="gx-btn" type="button" data-act="shopload" data-i="${i}">Put on the table</button></div>` }).join('')}</div>` : `<div class="gx-none"><b>No trades found</b><p class="gx-sub">Nobody has an offer for ${esc(p.name)} that works for both sides right now.</p></div>`;
  render(true);
}
async function shopHim(name) {
  const me = G.team, p = E.findP(me, name); shopOut = '<p class="gx-sub">Calling around…</p>'; render(true);
  await new Promise(r => setTimeout(r, 30));
  const found = [];
  if (DAILY) {   // daily: every team, any fair offer (a trade request usually costs a little), best for you first
    for (const b of E.TEAMS.filter(t => t !== me)) { let ds = []; try { ds = E.findDeals(b, p, true, true) } catch (e) { }
      ds.forEach(x => { const st = E.clone(x.st); st.date = G.date; st.cashTo = {}; let r; try { r = E.evaluate(st) } catch (e) { return } if (legalAll(st, r) && E.okFor(r, b) && !userBlock(st, r)) found.push({ b, st, r }) }) }
    found.sort((x, y) => y.r[me].gain.total - x.r[me].gain.total); found.splice(5);
  } else
  for (const b of buyersFor(p).concat(E.TEAMS.filter(t => t !== me && D.teams[t].stance === 'Buy')).filter((t, i, a) => a.indexOf(t) === i).slice(0, 6)) {
    const d = bestOffer(b, p, G.date); if (d) found.push({ b, st: d.st, r: d.r });
    if (found.length >= 3) break;
  }
  shopOut = found.length ? `<div class="gx-offers">${found.map((o, i) => { const s = o.r[me].s, get = s.inP.map(x => `${x.name} (${ov(x)})`).concat(s.pkIn.map(e => shortPick(e.label))).join(' + ') || 'cap relief';
    return `<div class="gx-offer"><span class="gx-logo sm">${o.b}</span><span><b>${esc(get)}</b><small>${dealWord(o.r[me].gain.total)} for you${DAILY ? ` (${vm(o.r[me].gain.total)})` : ''}${winShort(o.r[me])} · payroll ${sm(o.r[me].after - D.teams[me].pay)} · ${o.b} would say yes</small></span><button class="gx-btn" type="button" data-act="shopload" data-i="${i}">Put on the table</button></div>` }).join('')}</div>` : `<p class="gx-sub">Nobody has a legal offer that works for them right now.</p>`;
  window.__shop = found; render(true);
}

// ---------- Trade ----------
function tradeTab() {
  if (days(G.date, DEADLINE) <= 0) return card('Trade', '<p class="gx-sub">The deadline has passed. No more trades this season.</p>');
  return desk ? tradeBoard() : partnerPicker();
}
function partnerPicker() {
  const me = G.team, all = D.players.filter(p => !p.dead && p.sal > 0 && p.team !== me).sort((a, b) => (b.tc || 0) - (a.tc || 0));
  const grp = s => E.TEAMS.filter(t => t !== me && D.teams[t].stance === s).sort((a, b) => (D.teams[b].w - D.teams[b].l) - (D.teams[a].w - D.teams[a].l));
  const myPs = (E.PL[me] || []).filter(p => !p.dead && !(p.elig && p.elig > G.date)).sort((a, b) => ov(b) - ov(a));
  const forBox = `<div class="gx-row"><input class="gx-in" id="gm-q" list="gm-list" placeholder="Type any player on another team"><datalist id="gm-list">${all.map(p => `<option value="${esc(p.name)} (${p.team})">`).join('')}</datalist>
<label class="gx-sub"><input type="checkbox" id="gm-f"${T0.stance === 'Buy' && T0.buy_level === 'firsts' ? ' checked' : ''}> Allow my firsts</label><button class="gx-btn pri" type="button" data-act="find">Find packages</button></div><div id="gm-shopout"></div>`;
  const awayBox = `<div class="gx-row"><select class="gx-in" id="gm-away">${myPs.map(p => `<option value="${esc(p.name)}"${finderName === p.name ? ' selected' : ''}>${ov(p)} · ${esc(p.name)} · ${m1(p.sal)}</option>`).join('')}</select><button class="gx-btn pri" type="button" data-act="findaway">Find offers</button></div><div id="gm-awayout">${finderOut}</div>`;
  return `${card('Trade Finder', `<p class="gx-sub" style="margin-top:0">${finderMode === 'for' ? 'Pick a player you want. The finder builds packages from your roster that his team would take.' : 'Pick one of your players. The finder calls around the league and brings back real offers.'}</p>${finderMode === 'for' ? forBox : awayBox}`, segHtml([['for', 'Trade for'], ['away', 'Trade away']], finderMode, 'fmode'))}
${card('Or pick a trade partner', ['Sell', 'Hold', 'Buy'].map(s => `<h4 class="gx-h4">${STANCE[s]} <span class="gx-sub">${{ Sell: 'want picks and young players on good contracts', Hold: 'want fair value back', Buy: 'pay for players who help now' }[s]}</span></h4>
<div class="gx-teams">${grp(s).map(t => `<button class="gx-team ${s} tc" type="button" data-act="partner" data-t="${t}" style="--tc:${TCOL[t] || '#555'}"><span class="gx-logo sm${t === 'SAS' ? ' lt' : ''}">${t}</span><span><b>${esc(NM[t])}</b><small>${D.teams[t].w}-${D.teams[t].l}</small>${capChip(t)}</span></button>`).join('')}</div>`).join(''))}`;
}
function assetList(t) {
  const st = desk, ps = E.PL[t] || [], ks = D.picks[t] || [];
  const row = (k, html, dis) => `<button type="button" class="gx-asset${st.sel[k] ? ' on' : ''}" data-act="tog" data-k="${esc(k)}"${dis ? ' disabled' : ''}>${html}<span class="gx-add">${st.sel[k] ? '✓' : '+'}</span></button>`;
  const view = (G.atab || {})[t] || 'p', nP = ps.filter(p => st.sel[E.key('p', t + '~' + p.name)]).length, nK = ks.filter(q => st.sel[E.key('k', q.id)]).length;
  const tabs = `<div class="gx-atabs" role="tablist"><button type="button" role="tab" class="${view === 'p' ? 'on' : ''}" data-act="atab" data-t="${t}" data-v="p">Players${nP ? ` <i>${nP}</i>` : ''}</button><button type="button" role="tab" class="${view === 'k' ? 'on' : ''}" data-act="atab" data-t="${t}" data-v="k">Picks${nK ? ` <i>${nK}</i>` : ''}</button></div>`;
  if (view === 'k') return tabs + (ks.map(q => row(E.key('k', q.id), `<span class="gx-pk ${q.rd === 1 ? 'r1' : ''}">${q.rd === 1 ? '1st' : '2nd'}</span><span class="gx-an"><b>${esc(shortPick(q.label))}</b><small>worth ${q.value.toFixed(2)} of a first${q.frozen ? ' · frozen' : ''}</small></span>`, q.frozen)).join('') || '<p class="gx-sub">No tradable picks.</p>');
  const fitT = t === G.team ? desk.teams.find(x => x !== t) : G.team;   // their players: fit for you; yours: fit for them
  const coreS = new Set();   // 12/5 Jacob: no core flag; core players just cost more (see E.coreCost)
  return tabs + `<div class="gx-asort">${segHtml(SORTS, aSort, 'asort')}</div>` + sortBy(ps, aSort, fitT).map(p => { const k = E.key('p', t + '~' + p.name), lock = p.elig && p.elig > st.date, isCore = t !== G.team && coreS.has(p.name);
    return row(k, `${badge(p)}<span class="gx-an"><b>${esc(p.name)}${fire(p)}</b>${outTag(p)}${needTags(p)}${t === G.team ? (desk.teams.length === 2 ? opTag(fitT, p, true) : '') : opTag(t, p)}<small>${primary(p)} · ${m1(p.sal)} ${thru(p)}${p.kick ? ` · <span class="gx-nw">💰 ${p.kick}% kicker</span>` : ''}${p.ntc ? ` · <span class="gx-nw" title="He can veto any trade he's in">✋ can veto</span>` : ''}${lock ? ` · locked until ${fmtD(p.elig)}` : p.box && !isCore && !SIMPLE ? ` · ${p.box.ppg} pts, ${p.box.rpg} reb, ${p.box.apg} ast` : ''}${aSort === 'fit' ? ` · fit ${Math.round(fitOf(p, fitT) * 100)}` : ''}</small></span>`, lock) }).join('');
}
function trayItems(res, t) {   // what team t receives
  const s = res[t].s, three = desk.teams.length > 2;
  const it = s.inP.map(p => { const k = E.key('p', p.team + '~' + p.name); return `<div class="gx-ti">${badge(p)}<span>${esc(p.name)} <small>${primary(p)} · ${m1(p.sal)}</small>${three ? destSel(k) : ''}</span><button type="button" class="gx-x" data-act="tog" data-k="${esc(k)}" aria-label="Remove">×</button></div>` })
    .concat(s.pkIn.map(e => { const k = e.k, q = e.p; return `<div class="gx-ti"><span class="gx-pk ${q.rd === 1 ? 'r1' : ''}">${q.rd === 1 ? '1st' : '2nd'}</span><span>${esc(shortPick(e.label))}${(tg => tg ? ` <small>${esc(tg)}</small>` : '')(e.kind === 'swap' ? 'swap' : (e.label.match(/top \d+ protected/) || [''])[0])}${three ? destSel(k) : ''}${q.clean ? `<span class="gx-pko"><select data-prot="${esc(k)}"${desk.swap[k] ? ' disabled' : ''}>${E.PROT.map(n => `<option value="${n}"${(desk.prot[k] || 0) === n ? ' selected' : ''}>${n ? `top ${n} protected` : 'unprotected'}</option>`).join('')}</select><select data-swap="${esc(k)}"${desk.prot[k] ? ' disabled' : ''}><option value="">send the pick</option><option value="best"${desk.swap[k] === 'best' ? ' selected' : ''}>swap: better of the two</option><option value="worst"${desk.swap[k] === 'worst' ? ' selected' : ''}>swap: worse of the two</option></select></span>` : ''}</span><button type="button" class="gx-x" data-act="tog" data-k="${esc(k)}" aria-label="Remove">×</button></div>` }))
    // 12/4 Jacob: a swap adds the other team's pick automatically. The sender of a swapped pick gets the other team's same year pick
    // back as its half of the swap (the engine already used it, it just wasn't shown). Removing either half removes the swap
    .concat(s.pkOut.filter(e => e.kind === 'swap' && e.mate).map(e => { const m = e.mate, R = desk.teams.length === 2 ? desk.teams.find(x => x !== t) : (desk.dest[e.k] || ''); return `<div class="gx-ti gx-swapmate"><span class="gx-pk ${m.rd === 1 ? 'r1' : ''}">${m.rd === 1 ? '1st' : '2nd'}</span><span>${esc(m.orig)} ${m.year} ${m.rd === 1 ? '1st' : '2nd'} <small>⇄ swap: you get the ${e.mode === 'best' ? 'worse' : 'better'} of the two</small></span><button type="button" class="gx-x" data-act="tog" data-k="${esc(e.k)}" aria-label="Remove the swap">×</button></div>` }))
.concat(s.cashIn ? [`<div class="gx-ti"><span class="gx-pk">$</span><span>${m1(s.cashIn)} cash</span></div>`] : []);
  return it.join('') || '<p class="gx-sub">Nothing yet</p>';
}
function destSel(k) { return `<select class="gx-dest" data-dest="${esc(k)}">${desk.teams.filter(x => x !== (k[0] === 'p' ? k.slice(2).split('~')[0] : E.PK[k.slice(2)].owner)).map(x => `<option value="${x}"${(desk.dest[k] || desk.teams.find(y => y !== (k[0] === 'p' ? k.slice(2).split('~')[0] : E.PK[k.slice(2)].owner))) === x ? ' selected' : ''}>to ${x}</option>`).join('')}</select>` }
// "How to make it work": try adding or removing one piece and show what each change does to legality and the yes chance
function fixIdeas(res) {
  const me = G.team, others = desk.teams.filter(t => t !== me), legal = legalAll(desk, res);
  const minYes = r => Math.min(...others.map(t => chance(r[t].gain.total)));
  const cur = minYes(res), told = !!G.answer; if (legal && (cur >= .6 || !told)) return '';
  const nameOf = k => k[0] === 'p' ? k.slice(2).split('~')[1] : (E.PK[k.slice(2)] ? shortPick(E.PK[k.slice(2)].label) : 'that pick');
  const cand = [];
  desk.teams.forEach(t => (E.PL[t] || []).forEach(p => { if (p.dead || (p.elig && p.elig > G.date)) return; const k = E.key('p', t + '~' + p.name); if (!desk.sel[k]) cand.push([k, t === me ? `Add ${p.name} (${m1(p.sal)})` : `Take ${p.name} (${m1(p.sal)}) too`]) }));
  (D.picks[me] || []).filter(q => !q.frozen && !q.stub).forEach(q => { const k = E.key('k', q.id); if (!desk.sel[k]) cand.push([k, `Add your ${shortPick(q.label)}`]) });
  Object.keys(desk.sel).forEach(k => cand.push([k, `Take out ${nameOf(k)}`, 1]));
  const ideas = [];
  cand.forEach(([k, label, rm]) => { const st = E.clone(desk); if (rm) { delete st.sel[k]; delete st.prot[k]; delete st.swap[k]; delete st.dest[k] } else st.sel[k] = 1;
    if (!Object.keys(st.sel).length) return; let r; try { r = E.evaluate(st) } catch (e) { return }
    const lg = legalAll(st, r), y = minYes(r); if (!lg && legal) return; if (!rm && userBlock(st, r).length) return; if (!told && !lg) return; if (!(lg && !legal) && y < cur + .08) return;
    ideas.push({ st, label, lg, y, mine: r[me].gain.total, r }) });
  ideas.sort((a, b) => (b.lg - a.lg) || ((b.y >= .5) - (a.y >= .5)) || (b.mine - a.mine));
  const top = ideas.slice(0, 4); window.__fix = top;
  const why = [];
  if (!legal) why.push('<b>Not legal yet:</b> the cap rules block it (see the red lines above)');
  if (told) others.forEach(t => { if (res[t].gain.total < 0) why.push(`<b>${t} wants more:</b> ${worthWords(res[t].gain.total)}`) });
  return `<div class="gx-fix"><h5>🔧 How to make it work</h5><ul class="gx-why">${why.map(x => `<li>${x}</li>`).join('')}</ul>${top.length ? `<div class="gx-fixl">${top.map((f, i) => `<div class="gx-fixi"><span><b>${esc(f.label)}</b><small>${f.lg ? '✓ legal' : '✕ still not legal'}${told ? ' · ' + others.map(t => `${t} ${TIERW[tierOf(f.r[t])]}`).join(' · ') : ''} · ${dealWord(f.mine)} for you${winShort(f.r[me])}</small></span><button class="gx-btn" type="button" data-act="fix" data-i="${i}">Try it</button></div>`).join('')}</div>` : '<p class="gx-sub">No single change fixes it. Try a bigger piece, or a different player.</p>'}</div>`;
}
// "Find deals with a team": packages for the players on their roster that fit you best
function findTeamDeals(t) {
  const me = G.team, out = [];
  const ps = (E.PL[t] || []).filter(p => !p.dead && !(p.elig && p.elig > G.date)).sort((a, b) => (fitOf(b, me) * 40 + ov(b)) - (fitOf(a, me) * 40 + ov(a))).slice(0, 5);
  ps.forEach(p => { let ds = []; try { ds = E.findDeals(me, p, false).filter(d => d.st.date <= G.date && legalAll(d.st, d.r) && !userBlock(d.st, d.r)) } catch (e) { }
    if (ds.length) { ds.sort((a, b) => b.r[me].gain.total - a.r[me].gain.total); out.push({ p, st: ds[0].st, r: ds[0].r }) } });
  return out.sort((a, b) => b.r[me].gain.total - a.r[me].gain.total);
}
function teamDealsHtml(t) {
  if (!teamDeals || teamDeals.t !== t) return '';
  if (!teamDeals.list) return '<p class="gx-sub">Calling the front office about their best fits for you… (takes a few seconds)</p>';
  if (!teamDeals.list.length) return `<p class="gx-sub">No legal deal gets ${t} to a yes without your firsts. Try building one by hand.</p>`;
  const me = G.team;
  return `<div class="gx-offers">${teamDeals.list.map((d, i) => { const s = d.r[me].s; const send = s.outP.map(p => `${p.name} (${ov(p)})`).concat(s.pkOut.map(e => shortPick(e.label))).join(' + ') || 'nothing (into your trade exception)';
    return `<div class="gx-offer">${badge(d.p)}<span><b>Get ${esc(d.p.name)} for ${esc(send)}</b>${needTags(d.p)}<small>${t} would say yes · ${dealWord(d.r[me].gain.total)} for you${winShort(d.r[me])} · fit ${Math.round(fitOf(d.p, me) * 100)}</small></span><button class="gx-btn" type="button" data-act="tdload" data-i="${i}">Put on the table</button></div>` }).join('')}</div>`;
}
function tradeBoard() {
  desk.date = G.date;
  if (desk.teams.includes(G.team) && desk.teams[0] !== G.team) desk.teams = [G.team, ...desk.teams.filter(t => t !== G.team)];   // 12/5 Jacob: your team always on the left, offers and counters included
  if (!desk._v) { desk._v = 1; G.atab = {}; aSort = 'ovr' }
  const me = G.team, others = desk.teams.filter(t => t !== me), res = E.evaluate(desk), any = Object.keys(desk.sel).length || Object.values(desk.cash).some(v => v > 0);
  const legal = legalAll(desk, res);
  const bad = [...desk.teams.flatMap(t => res[t].R.filter(x => x.kind !== 'info').map(x => [t, x])), ...extraRules(desk, res).map(([t, txt]) => [t, { kind: 'bad', txt }])];
  const sal = t => `${m1(res[t].s.out)} out, ${m1(res[t].s.inc)} in`;
  const TAGC = { match: 'match', agg: 'agg', agg60: 'agg', cash: 'cash', pick7: 'pick7', stepien: 'pick7', hard: 'hard1', ntc: 'ntc' };
  bad.forEach(([t, x]) => { if (TAGC[x.tag]) unlockCard(TAGC[x.tag]); if (/^elig/.test(x.tag || '')) unlockCard('elig'); if (/1st apron/.test(x.txt || '')) unlockCard('apron1'); if (/2nd apron/.test(x.txt || '')) unlockCard('apron2'); if (/Roster drops|roster/i.test(x.txt || '') && /14|15/.test(x.txt || '')) unlockCard('roster') });
  if (desk.tpe[me] >= 0 && desk.tpe[me] != null) unlockCard('tpe'); if (Object.values(desk.cash).some(v => v > 0)) unlockCard('cash');
  const balance = t => { const r = res[t], o = r.s.out, inc = r.s.inc; if (!o && !inc) return '';
    const lim = r.after <= D.cap ? null : r.after + (r.xa || 0) > D.a1 ? o : Math.max(Math.min(2 * o + D.buffer, o + D.tpe_scale), 1.25 * o + D.buffer);
    const mx = Math.max(inc, lim || inc, o, .1) * 1.1, ok = lim == null || inc <= lim + 1e-9;
    return `<div class="gx-bal"><div class="gx-balh"><b>${t}</b><span>sends ${m1(o)} · takes ${m1(inc)}</span><em class="${ok ? 'pos' : 'neg'}">${ok ? '✓' : '✕'} ${lim == null ? 'under the cap' : r.after + (r.xa || 0) > D.a1 ? 'over 1st apron: 100% max' : `max ${m1(lim)}`}</em></div><div class="gx-balbar">${lim != null ? `<i class="ok" style="width:${(Math.min(lim, mx) / mx * 100).toFixed(1)}%"></i>` : ''}<i class="in ${ok ? '' : 'over'}" style="width:${(inc / mx * 100).toFixed(1)}%"></i></div></div>` };
  const tpes = (D.teams[me].tpe || []).map((x, i) => [x, i]).filter(([x]) => x.amount > 0.5);
  const more = `<details class="gx-more"${G.moreOpen ? ' open' : ''}><summary>More options: cash, a third team${tpes.length ? ', trade exception' : ''}</summary><div class="gx-moreb">
${desk.teams.map(t => `<label class="gx-sub">${t} sends cash ($M) <input class="gx-in sm" type="number" min="0" step="0.5" max="${Math.max(0, D.cash_limit - cashUsed(t)).toFixed(2)}" value="${desk.cash[t] || 0}" data-cash="${t}"></label>${desk.teams.length > 2 && (desk.cash[t] || 0) > 0 ? `<select class="gx-dest" data-cto="${t}">${['', ...desk.teams.filter(x => x !== t)].map(x => `<option value="${x}"${(desk.cashTo[t] || '') === x ? ' selected' : ''}>${x ? 'to ' + x : 'cash goes to…'}</option>`).join('')}</select>` : ''}`).join('')}
${desk.teams.length < 3 ? `<select class="gx-dest" data-act="add3" id="gm-add3"><option value="">Add a third team…</option>${E.TEAMS.filter(t => !desk.teams.includes(t)).map(t => `<option value="${t}">${t} · ${esc(NM[t])}</option>`).join('')}</select>` : `<button class="gx-btn ghost" type="button" data-act="drop3">Back to two teams</button>`}
${tpes.length ? `<label class="gx-sub">Take a player into a trade exception <select class="gx-dest" id="gm-tpe"><option value="-1">Don't use one</option>${tpes.map(([x, i]) => `<option value="${i}"${desk.tpe[me] === i ? ' selected' : ''}>${m1(x.amount)} (${esc(x.from)})</option>`).join('')}</select></label>` : ''}
<p class="gx-sub">Picks you add show protection and swap options in the middle column.</p></div></details>`;
  const told = !!G.answer;   // their side stays hidden until you propose (Jacob 12/4: that's the point of proposing)
  const tray = `<div class="gx-tray">
<div class="gx-tgets">${desk.teams.map(t => `<div class="gx-recv" style="--tc:${tLift(t)}"><h4>${t === me ? 'You get' : `${t} gets`}</h4>${trayItems(res, t)}</div>`).join('')}</div>
${any ? `<div class="gx-row gx-tact"><button class="gx-btn pri big" type="button" data-act="propose"${legal ? '' : ' disabled'}>${legal ? 'Propose trade' : 'Not legal yet'}</button><button class="gx-btn ghost" type="button" data-act="clear">Clear</button><span class="gx-legal-chip ${legal ? 'ok' : 'bad'}">${legal ? '✓ legal' : '✕ cap rules'}</span></div>` : '<p class="gx-sub gx-empty">Tap players and picks on either side to build a deal.</p>'}
<div id="gm-answer">${G.answer || ''}${G.answer && !/gx-hang/.test(G.answer) ? `<div class="gx-patrow">${desk.teams.filter(t => t !== G.team).map(t => `${esc(nick(t))} ${patBar(t)}`).join(' · ')}</div>` : ''}</div>
${any ? `<div class="gx-ans me">${meter(res[me].gain.total, 'Good for you?', true)}${winRow(res[me])}<details class="gx-whyd"><summary>Why</summary>${reasonHtml(res[me], me)}</details>${WINNOTE}</div>
${!legal || told ? fixIdeas(res) : ''}
<details class="gx-checks"${legal ? '' : ' open'}><summary>⚖️ Cap check: ${legal ? 'legal' : `${bad.filter(([, x]) => x.kind === 'bad').length} problem${bad.filter(([, x]) => x.kind === 'bad').length === 1 ? '' : 's'}`}</summary><div class="gx-bals">${desk.teams.map(balance).join('')}<small>Green = most salary each team can take back</small></div><div class="gx-legal ${legal ? 'ok' : 'bad'}"><span>${desk.teams.map(t => `${t}: ${sal(t)}`).join(' · ')}</span>${bad.length ? `<ul>${bad.map(([t, x]) => `<li class="${x.kind}">${t ? t + ': ' : ''}${tiT(x.txt)}</li>`).join('')}</ul>` : ''}</div></details>` : ''}
${more}</div>`;
  return `<div class="gx-bhead"><button class="gx-btn ghost" type="button" data-act="close">← All teams</button><h3>${desk.teams.map(t => esc(NM[t])).join(' · ')}</h3>${others.length === 1 ? `<button class="gx-btn pri" type="button" data-act="tdeals" data-t="${others[0]}">🔎 Find deals with ${esc(nick(others[0]))}</button>` : ''}</div>${others.length === 1 ? teamDealsHtml(others[0]) : ''}
<div class="gx-sidetabs" role="tablist">${desk.teams.map(t => `<button type="button" role="tab" class="${(desk.teams.includes(G.side) ? G.side : me) === t ? 'on' : ''}" data-act="side" data-t="${t}">${t === me ? 'Your team' : esc(nick(t))}</button>`).join('')}</div><div class="gx-board n${desk.teams.length}" data-side="${G.side && desk.teams.includes(G.side) ? G.side : me}">${desk.teams.map((t, i) => `<div class="gx-side${(desk.teams.includes(G.side) ? G.side : me) === t ? ' cur' : ''}" data-team="${t}" style="order:${i === 0 ? 0 : i + 1};--tc:${tLift(t)}"><div class="gx-sh"><span class="gx-logo sm tcl${_lum(tLift(t)) > .4 ? ' dk' : ''}">${t}</span><b>${t === me ? 'Your team' : esc(NM[t])}</b><span class="gx-tag ${D.teams[t].stance}">${STANCE[D.teams[t].stance]}</span></div><div class="gx-assets" data-keep="as-${t}">${assetList(t)}</div></div>`).join('')}<div class="gx-mid" style="order:1">${tray}</div></div>`;
}
// ---------- patience: how a GM reacts to an offer depends on how close it is
// insulting = they hang up on the spot; long shot uses a lot of patience, maybe some, close a little, likely none (they never hang up)
const PAT = 3, PCOST = { long: 1, maybe: .5, close: .25, likely: 0 };
// insulting = lopsided, not just short: they'd get back under 30% of what they give (a 2nd for a 1st), or the gap is enormous.
// Asking for a 1st on top of a real offer is a long shot, not an insult
const sideWorth = r => ({ get: r.gain.get + Math.max(0, (r.taxB - r.taxA) + r.cash) / E.FIRST_M, give: r.gain.give });
// the core player premium (not the contract floor) makes a deal harder, never insulting: a fair offer for a cornerstone is a long shot, not an insult
const tierOf = r => { const g = r.gain.total, gx = g + (r.gain.corePrem || 0), w = sideWorth(r);
  if (gx < -2.5 || (gx < -0.5 && w.get < 0.3 * w.give)) return 'insult';
  const y = chance(g); return y < .4 ? 'long' : y < .6 ? 'maybe' : y < .75 ? 'close' : 'likely' };
const TIERW = { insult: '🚫 insulting', long: '🔴 long shot', maybe: '🟡 maybe', close: '🟢 close', likely: '🟢 likely' };
const wkIdx = d => Math.floor(days(G.began, d || G.date) / 7);   // patience, hang ups and calls reset each week of the run
function patOf(t) { G.pat = G.pat || {}; const p = G.pat[t]; return p && p.wk === wkIdx() ? p : (G.pat[t] = { wk: wkIdx(), used: 0 }) }
function madAt(t) { return (G.mad || {})[t] === wkIdx() }
function usePat(t, tier) {   // returns true if they hang up
  if (tier === 'insult') { (G.mad = G.mad || {})[t] = wkIdx(); return true }
  const p = patOf(t); p.used += PCOST[tier] || 0; if (p.used >= PAT - 1e-9) { (G.mad = G.mad || {})[t] = wkIdx(); return true } return false;
}
const patBar = t => { const left = Math.max(0, PAT - patOf(t).used); return `<span class="gx-pat" title="How many more lowball offers they'll take this week">😤 Patience ${'●'.repeat(Math.ceil(left))}${'○'.repeat(PAT - Math.ceil(left))}</span>` };
const hangHtml = (t, insult) => `<div class="gx-reply no gx-hang"><b>📵 ${esc(NM[t])} hung up.</b><p>${insult ? '"That\'s insulting. We\'re done here."' : '"We\'ve heard enough offers this week."'}</p><ul class="gx-notes2"><li>They won't take your calls until next week</li><li>${insult ? 'Offers way under value end talks on the spot' : 'Lowball offers use up patience. Close ones barely do'}</li></ul></div>`;
// 12/21: a team makes up its mind once per main swap (its biggest player in, biggest player out). Asking again tomorrow or adding junk
// doesn't get a new roll; only a better offer moves the yes chance past where they stand
const topOf = a => a.length ? a.reduce((x, y) => y.sal > x.sal ? y : x).name : '';
const mindOf = (t, s) => rngf(hashStr([G.seed, t, topOf(s.inP) || s.pkIn.map(e => e.k).sort().join(), topOf(s.outP) || s.pkOut.map(e => e.k).sort().join()].join('|')))();
function offer(st) {
  if (dGuard()) return;
  const me = G.team, res = E.evaluate(st), others = st.teams.filter(t => t !== me);
  const mad = others.filter(madAt); if (mad.length) { G.answer = mad.map(t => hangHtml(t, false).replace('hung up.', 'isn\'t taking your calls.')).join(''); render(true); return }
  const pc = window.__counter; if (pc && pc.st && selKey(pc.st) === selKey(st) && pc.st.teams.join() === st.teams.join()) { window.__counter = null; G.answer = ''; commitTrade(st, `${others.join(' and ')} countered and you made their deal.`); toast(`Deal done: ${describeTrade(st, res)}`, 'good'); return }   // 12/6 Jacob: building their counter yourself must get the same yes
  if (st.theirs && st.theirs === Object.keys(st.sel).sort().join('|')) { G.answer = ''; commitTrade(st, `Accepted ${others.join(' and ')}'s offer.`); toast(`Deal done: ${describeTrade(st, res)}`, 'good'); return }   // their own offer, as is
  const blk = userBlock(st, res); if (blk) { G.answer = blk; render(true); return }   // 12/4 "make it harder": the same realism rules AI deals follow
  const no = others.filter(t => mindOf(t, res[t].s) >= chance(res[t].gain.total));   // same swap, same answer until you improve it
  const hung = no.filter(t => usePat(t, tierOf(res[t])));
  if (hung.length) { G.answer = hung.map(t => hangHtml(t, tierOf(res[t]) === 'insult')).join(''); save(); render(true); return }
  if (!no.length) { G.answer = ''; commitTrade(st, `${others.join(' and ')} said yes.`); toast(`Deal done: ${describeTrade(st, res)}`, 'good'); return }
  const far = no.filter(t => res[t].gain.total < -E.CLOSE);
  if (!far.length && no.every(t => E.okFor(res, t))) { G.answer = `<div class="gx-reply close"><b>${no.map(t => esc(NM[t])).join(' and ')}: "We like it, but we're passing for now."</b><p class="gx-sub">It was a fair deal for them (${no.map(t => `${Math.round(chance(res[t].gain.total) * 100)}% yes chance`).join(', ')}), and this time they said no. Sweeten it a little. Asking again won\'t change their mind.</p></div>`; render(true); return }
  if (!far.length) {
    const c = counter(st);
    if (c) { window.__counter = c; G.answer = `<div class="gx-reply close"><b>${no.join(' and ')} counter${no.length > 1 ? '' : 's'}:</b> "${esc(c.add)} and we have a deal."<p class="gx-sub">With it: ${others.map(t => `${t} ${vm(c.r[t].gain.total)}`).join(', ')}, you ${vm(c.r[me].gain.total)} by your goal.</p><div class="gx-row"><button class="gx-btn pri" type="button" data-act="acc">Accept the counter</button><button class="gx-btn ghost" type="button" data-act="dec">Keep working</button></div></div>`; render(true); return }
    G.answer = `<div class="gx-reply close"><b>${no.join(' and ')}: "We're close, but not there."</b><p class="gx-sub">No single pick from your side gets it done. Try a better pick or a player.</p></div>`; render(true); return;
  }
  const gc = gmCounter(st);
  if (gc) { window.__counter = gc; G.answer = `<div class="gx-reply close gx-call"><div class="gx-callh">📞 <b>${far.map(t => esc(NM[t])).join(' and ')} GM is calling</b></div><p>"Not like that. <b>${esc(gc.add)}</b> and we have a deal."</p><ul class="gx-notes2"><li>${others.map(t => `${t}: ${vm(gc.r[t].gain.total)}`).join(' · ')}</li><li>You: ${vm(gc.r[me].gain.total)} by your goal · ${dealWord(gc.r[me].gain.total)}</li></ul><div class="gx-row"><button class="gx-btn pri" type="button" data-act="acc">Accept</button><button class="gx-btn ghost" type="button" data-act="dec">No thanks</button></div><details class="gx-math"><summary>Why they said no</summary>${far.map(t => reasonHtml(res[t], t)).join('')}</details></div>`; render(true); return }
  G.answer = far.map(t => `<div class="gx-reply no"><b>${esc(NM[t])}: "No thanks. Nothing close works for us."</b><details class="gx-whyd"><summary>Why</summary>${reasonHtml(res[t], t)}</details><p class="gx-sub">Try a different player, or 🔎 Find deals with them.</p></div>`).join(''); render(true);
}
function commitTrade(st, how) {
  if (dGuard()) return;
  st = E.clone(st); st.date = G.date; st.cashTo = st.cashTo || {};
  const before = E.evaluate(st), me = G.team, others = st.teams.filter(t => t !== me);
  applyTrade(st, false);
  G.events.push({ kind: 'trade', st, date: G.date, text: describeTrade(st, before), dv: before[me].gain.total, note: `${how} On paper ${f1(before[me].dNet)} per 100 for you. ${others.map(t => `${t} ${vm(before[t].gain.total)}`).join(', ')}, you ${vm(before[me].gain.total)} in value, each by its own goal.`, mine: mineOf(before[me]) });
  desk = null; G.answer = ''; save(); render();
  dealBox(st, before, how);
}
// trade accepted pop-up (Jacob 12/4): who gets what, why they said yes, how the money works. Stays up until you X out
function dealBox(st, res, how) {
  const me = G.team, others = st.teams.filter(t => t !== me), r = res[me];
  const gets = t => { const s = res[t].s; return s.inP.map(p => `<li>${badge(p)} <b>${esc(p.name)}</b> <small>${m1(p.sal)} ${thru(p)}</small></li>`).concat(s.pkOut.filter(e => e.kind === 'swap' && e.mate).map(e => `<li><span class="gx-pk ${e.mate.rd === 1 ? 'r1' : ''}">${e.mate.rd === 1 ? '1st' : '2nd'}</span> <b>${esc(e.mate.orig)} ${e.mate.year} ${e.mate.rd === 1 ? '1st' : '2nd'}</b> <small>⇄ swap, the ${e.mode === 'best' ? 'worse' : 'better'} of the two</small></li>`)).concat(s.pkIn.map(e => `<li><span class="gx-pk ${e.p.rd === 1 ? 'r1' : ''}">${e.p.rd === 1 ? '1st' : '2nd'}</span> <b>${esc(shortPick(e.label))}</b>${st.prot[e.k] ? ` <small>top ${st.prot[e.k]} protected</small>` : ''}${e.kind === 'swap' ? ' <small>swap</small>' : ''}</li>`)).concat(s.cashIn > 0 ? [`<li>💵 <b>${m1(s.cashIn)} cash</b></li>`] : []).join('') || '<li class="gx-sub">nothing</li>' };
  const why = t => { const R = res[t], L = whyLines(R, t).slice(0, 4); return `<div class="gx-db-why"><h5>Why ${esc(NM[t])} said yes <span class="gx-tag ${R.gain.stance}">${{ Buy: 'win now', Hold: 'stay flexible', Sell: 'build for later' }[R.gain.stance] || ''}</span></h5>
<ul>${L.map(x => `<li><span class="${x.v >= 0 ? 'pos' : 'neg'}">${x.v >= 0 ? '▲' : '▼'} ${x.k}</span> ${esc(x.t)}</li>`).join('') || '<li>It fit what they wanted.</li>'}</ul>
${meter(R.gain.total, `How ${esc(nick(t))} saw it`)}<div class="gx-db-full">${reasonHtml(R, t)}</div>
<p class="gx-sub">By their own goals they come out ${vm(R.gain.total)} (${dealWord(R.gain.total)} for them). On paper they get ${f1(R.dNet)} per 100${DAILY ? '' : ` (${winTxt(winsOf(R, t))} the rest of the way)`}.</p></div>` };
  const cashNet = r.cash || 0, cost = r.after - r.before + r.taxA - r.taxB - cashNet;
  const money = `<div class="gx-kv"><span>Payroll</span><b>${m1(r.before)} → ${m1(r.after)}</b><span>Status</span><b>${E.status(r.before, r.xa)} → ${stI(r.after, r.xa)}</b><span>Luxury tax bill${ti('tax')}</span><b>${m1(r.taxB)} → ${m1(r.taxA)}</b>${cashNet ? `<span>Cash</span><b>${cashNet > 0 ? 'you get ' : 'you send '}${m1(Math.abs(cashNet))}</b>` : ''}<span>This season's cost</span><b class="${cost > .05 ? 'neg' : cost < -.05 ? 'pos' : ''}">${cost > .05 ? 'you spend ' + m1(cost) : cost < -.05 ? 'you save ' + m1(-cost) : 'about even'}</b><span>Roster</span><b>${D.teams[me].roster} of 15</b></div>
<ul class="gx-notes2"><li>Salary in ${m1(r.s.inP.reduce((a, p) => a + p.sal, 0))}, salary out ${m1(r.s.outP.reduce((a, p) => a + p.sal, 0))}. ${r.after + (r.xa || 0) > D.a1 ? 'Over the 1st apron, you can only take back as much salary as you send.' : r.after > D.tax ? 'Over the tax, every $1 over costs $1 or more.' : 'Under the tax, so no tax bill from this.'}</li>${r.after + (r.xa || 0) > D.a2 ? '<li>⛔ Over the 2nd apron: no combining salaries or sending cash in later trades.</li>' : ''}${r.cut && r.cut.length ? `<li>✂️ Over 15 now: you'll need to waive ${r.cut.map(c => esc(c.name)).join(', ')} or another player.</li>` : ''}</ul>`;
  let o = $('#gx-deal'); if (!o) { o = document.createElement('div'); o.id = 'gx-deal'; document.body.appendChild(o) }
  o.innerHTML = `<div class="gx-dbc" role="dialog" aria-modal="true" aria-labelledby="gx-db-h"><button class="gx-db-x" type="button" data-act="dbx" aria-label="Close">×</button>
<h3 id="gx-db-h" class="gx-db-big">🤝 Trade done</h3><p class="gx-sub">${esc(how)}</p>
<div class="gx-db-sides">${st.teams.map(t => `<div><h5><span class="gx-logo sm">${t}</span> ${t === me ? 'You get' : esc(NM[t]) + ' gets'}</h5><ul class="gx-db-list">${gets(t)}</ul></div>`).join('')}</div>
${rulesHtml(tradeRules(r, st))}
${others.map(why).join('')}
<div class="gx-db-why"><h5>For you</h5><p>${dealWord(r.gain.total)[0].toUpperCase() + dealWord(r.gain.total).slice(1)} by your goals (${vm(r.gain.total)}). On paper you get ${f1(r.dNet)} per 100${!DAILY && Math.abs(winsOf(r, me)) >= .05 ? `, about ${Math.abs(winsOf(r, me)).toFixed(1)} ${r.dNet > 0 ? 'more' : 'fewer'} wins the rest of the way` : ''}. Your grade still waits for the deadline.</p></div>
${SIMPLE ? `<details class="gx-db-why"><summary>Cap details</summary>${money}</details>` : `<div class="gx-db-why"><h5>How the money works</h5>${money}</div>`}</div>`;
  o.className = 'on';
}

// ---------- the CBA, simply (Jacob 12/4: "the whole idea of it... super easy to tell, but super prominent") ----------
// every move you make shows the rules it ran into as big plain cards, and earns those CBA cards
const sumSal = a => a.reduce((x, p) => x + p.sal, 0);
function statusLines(before, after, x = 0) {
  const L = [], line = (v, ic, nm, up, dn) => { const b = before + (v === D.tax ? 0 : x), a = after + (v === D.tax ? 0 : x); if (b <= v && a > v) L.push([ic, `Now over the ${nm}`, up]); else if (b > v && a <= v) L.push(['✅', `Back under the ${nm}`, dn]) };
  line(D.tax, '💸', 'luxury tax', `Every $1 over ${m1(D.tax)} costs $1 or more in tax.`, 'No tax bill from here.');
  line(D.a1, '🧱', '1st apron', `In trades you can now only take back as much salary as you send.`, 'You can take back up to 125% in trades again.');
  line(D.a2, '⛔', '2nd apron', `No combining salaries and no cash in trades.`, 'Combining salaries and cash are allowed again.');
  return L.map(x => x.concat([x[0] === '💸' ? 'tax' : x[0] === '🧱' ? 'apron1' : x[0] === '⛔' ? 'apron2' : '']));
}
function tradeRules(r, st) {
  const s = r.s, out = sumSal(s.outP), inc = sumSal(s.inP), L = [], R = r.R || [], has = t => R.some(x => x.tag === t);
  const tpe = R.find(x => /goes into the .* exception/.test(x.txt || ''));
  if (tpe) L.push(['🎟️', 'Trade exception', tpe.txt.replace(/<[^>]+>/g, ''), 'tpe']);
  else if (inc <= 1e-9) L.push(['📤', 'No salary back', `You sent out ${m1(out)} and took no salary back.`, 'match']);
  else if (r.after <= D.cap + 1e-9) L.push(['💰', 'Cap room', `You're under the ${m1(D.cap)} cap after the trade, so the salaries didn't have to match.`, 'match']);
  else if (r.after + (r.xa || 0) > D.a1) L.push(['⚖️', 'Salary matching: 100%', `Over the 1st apron you can only take back what you send. You took ${m1(inc)} for ${m1(out)}.`, 'match']);
  else { const lim = Math.max(Math.min(2 * out + D.buffer, out + D.tpe_scale), 1.25 * out + D.buffer); L.push(['⚖️', 'Salary matching', `You sent out ${m1(out)}, so you could take back up to ${m1(lim)}. You took back ${m1(inc)}. ✓`, 'match']) }
  if (has('hard1')) L.push(['🔒', 'Hard capped', `You took back more salary than you sent, so you can't go over the 1st apron (${m1(D.a1)}) the rest of the season.`, 'hard1']);
  if (has('hard2') && has('hard1')) L.push(['➕', 'Aggregation', 'You combined salaries to take back one bigger contract. That also hard caps you at the 2nd apron, but the 1st apron cap above is stricter.', 'agg']);
  if (has('hard2') && !has('hard1')) L.push(['🔒', 'Hard capped', `You combined salaries, so you can't go over the 2nd apron (${m1(D.a2)}) the rest of the season.`, 'agg']);
  if (s.inP.length && r.after > D.cap) L.push(['⏳', 'Two month rule', `${s.inP.map(p => esc(p.name)).join(', ')} can be traded again, but can't be combined with other salary until ${fmtD(aggUntil(G.date))}.`, 'agg']);
  statusLines(r.before, r.after, r.xa).forEach(x => L.push(x));
  (s.kicks || []).forEach(([p, kk, from]) => L.push(['💰', 'Trade kicker', `${esc(p.name)} had a ${kk.pct}% trade kicker. ${from} paid him ${m1(kk.bonus)}, and his salary on your cap went up ${m1(kk.now)} this season, so you had to match the bigger number.`, 'kick']));
  (s.kicksOut || []).forEach(([p, kk]) => L.push(['💰', 'Trade kicker', `${esc(p.name)} had a ${kk.pct}% trade kicker, so trading him cost you a ${m1(kk.bonus)} bonus. The team that trades a player pays it.`, 'kick']));
  if (s.cashOut > 0 || s.cashIn > 0) L.push(['💵', 'Cash', `${s.cashOut > 0 ? `You sent ${m1(s.cashOut)}` : `You got ${m1(s.cashIn)}`}. Teams can send up to ${m1(D.cash_limit)} a season.`, 'cash']);
  if (s.pkOut.some(e => e.p.rd === 1)) L.push(['📅', 'Pick rules', 'You still own a 1st in every pair of years (Stepien rule), and no pick is more than 7 drafts out.', 'pick7']);
  R.filter(x => x.kind === 'info' && /conveys|Swap:/.test(x.txt || '')).forEach(x => L.push(['🛡️', /Swap:/.test(x.txt) ? 'Pick swap' : 'Protected pick', x.txt.replace(/<[^>]+>/g, ''), 'prot']));
  const ros = D.teams[G.team].roster, rmx = Math.max(15, D.teams[G.team].ros_max || 15); L.push(['👥', 'Roster', ros > rmx ? `${ros} players: waive ${ros - rmx} to get back to ${rmx}.` : ros > 15 ? `${ros} players. Legal with hardship spots.` : ros < 14 ? `${ros} players: sign ${14 - ros} to get back to 14.` : `${ros} of 15. Legal.`, 'roster']);
  return L;
}
function rulesHtml(L) {
  const had = Object.assign({}, G.cards || {}), fresh = new Set(); L.forEach(x => { if (x[3] && !had[x[3]]) { unlockCard(x[3]); if ((G.cards || {})[x[3]]) fresh.add(x[3]) } });
  return `<div class="gx-rules"><h4>📜 The rules this move used</h4><div class="gx-rgrid">${L.map(([ic, t, line, id]) => `<div class="gx-rcard"><span class="gx-ric">${ic}</span><div><b>${t}${fresh.has(id) ? ' <i class="gx-newc">🃏 new card</i>' : ''}</b><p>${line}</p></div></div>`).join('')}</div></div>`;
}
function txBox(title, how, body) {
  let o = $('#gx-deal'); if (!o) { o = document.createElement('div'); o.id = 'gx-deal'; document.body.appendChild(o) }
  o.innerHTML = `<div class="gx-dbc" role="dialog" aria-modal="true" aria-labelledby="gx-db-h"><button class="gx-db-x" type="button" data-act="dbx" aria-label="Close">×</button><h3 id="gx-db-h" class="gx-db-big">${title}</h3>${how ? `<p class="gx-sub">${how}</p>` : ''}${body}</div>`;
  o.className = 'on'; o.scrollTop = 0;
}
function signBox(ev, p, c, before, taxB, taxA, via) {
  const T = D.teams[G.team], L = []; let what = { min: ['✍️', 'Minimum contract', 'Any team can sign a player for the minimum, even way over the cap.', 'min'], mle: ['🧾', 'Mid-level exception', `Lets a team over the cap sign a real free agent. ${m1((T.mle || {}).available || 0)} of it left.`, 'mle'], bae: ['🎫', 'Bi-annual exception', 'A smaller signing exception for teams under the 1st apron.', 'bae'], room: ['💰', 'Cap room', `You had room under the ${m1(D.cap)} cap to fit his salary. Using room costs you the mid-level and bi-annual: you get the smaller room exception (${m1(D.cap * 0.05678)}) instead.`, 'room'] }[ev.how];
  if (ev.how === 'mle' && T.mle && T.mle.type === 'Room') what = ['🏠', 'Room exception', `Teams that used cap room get this smaller exception instead of the mid-level. No hard cap. ${m1(T.mle.available)} left.`, 'room'];
  L.push(what);
  L.push(['🧮', 'Cap hit', `${m1(c.hit)} counts on this season's cap (only the part of the season that's left).`, '']);
  statusLines(before, T.pay, xa(T)).forEach(x => L.push(x));
  if (taxA > taxB) L.push(['💸', 'More tax', `Adds ${m1(taxA - taxB)} to your luxury tax bill.`, 'tax']);
  if (c.hard && T.hard_cap === c.hard) L.push(['🔒', 'Hard capped', `Using this exception hard caps you at ${m1(c.hard)} the rest of the season.`, 'hard1']);
  L.push(['⏳', 'Trade wait', `He can't be traded until ${fmtD(p.elig)}.`, '']);
  L.push(['👥', 'Roster', `${rosTxt(T)}.`, 'roster']);
  txBox(`✍️ Signed ${esc(ev.name)}`, `${m1(ev.salary)} a year for ${ev.years} year${ev.years > 1 ? 's' : ''}, with ${via}.`, rulesHtml(L));
}
function buyoutBox(p, b, pre) {
  const T = D.teams[G.team];
  txBox(`✂️ Bought out ${esc(p.name)}`, `He gave back ${m1(b.gb)} of the ${m1(b.rem)} he was owed.`, rulesHtml([
    ['✂️', 'Buyout', `A buyout is a waiver with a give back. His cap hit drops from ${m1(pre)} to ${m1(p.sal)}, and that stays as dead money${p.years > 1 ? ' this season and later' : ''}.`, 'buyout'],
    ['🧱', 'Apron rule', pre > NT_MLE() ? `He made more than the non-taxpayer mid-level (${m1(NT_MLE())}), so teams over the 1st apron can't sign him.` : `He made less than the non-taxpayer mid-level (${m1(NT_MLE())}), so any team can sign him, even over the aprons.`, 'buyout'],
    ['🔁', 'No take backs', 'He is a free agent now. You can\'t re-sign him this season.', ''],
    ['👥', 'Roster', `${rosTxt(T)}${T.roster < 14 ? `: sign ${14 - T.roster} to get back to 14` : ''}.`, 'roster']]));
}
function waiveBox(p) {
  const T = D.teams[G.team];
  txBox(`🗑️ Waived ${esc(p.name)}`, '', rulesHtml([['🗑️', 'Dead money', `You still pay him. His ${m1(p.sal)} stays on your cap this season${p.years > 1 ? ' and every year left on his deal' : ''}.`, 'waive'], ['👥', 'Roster', `${T.roster} of 15${T.roster < 14 ? `: sign ${14 - T.roster} to get back to 14` : '. Legal'}.`, 'roster']]));
}

// ---------- sim report (Jacob 12/4): after every sim, what happened: your games, your players, the league, the rules, your goals ----------
function simSnap() { let g = []; try { g = goalList(runScore()).map(x => [x[1], x[4], x[2] >= x[3]]) } catch (e) { } const T = D.teams[G.team]; return { date: G.date, w: T.w, l: T.l, ev: G.events.length, cards: Object.keys(G.cards || {}), goals: g, pay: T.pay } }
function simReport(b) {
  const me = G.team, T = D.teams[me], w = T.w - b.w, l = T.l - b.l;
  const keys = Object.keys(G.box || {}).filter(k => { const g = k.split('|'); return g[0] > b.date && g[0] <= G.date && (g[1] === me || g[2] === me) }).sort();
  const games = keys.map(k => { const g = k.split('|'), sc = gameScore(g, G.results[k] === g[2]), home = g[2] === me, win = G.results[k] === me; return `<li><b class="${win ? 'pos' : 'neg'}">${win ? 'W' : 'L'}</b> ${home ? sc[1] + '-' + sc[0] : sc[0] + '-' + sc[1]} ${home ? 'vs' : 'at'} ${esc(nick(home ? g[1] : g[2]))} <small>${fmtD(g[0])}</small></li>` });
  const agg = {}; keys.forEach(k => { const g = k.split('|'), side = g[2] === me ? 'h' : 'a'; (G.box[k][side] || []).forEach(([n, m, pt, rb, as]) => { const a = agg[n] = agg[n] || [0, 0, 0, 0, 0]; if (m > 0) { a[0]++; a[1] += m; a[2] += pt; a[3] += rb; a[4] += as } }) });
  const rows = Object.entries(agg).filter(([, a]) => a[0]).sort((x, y) => y[1][1] / y[1][0] - x[1][1] / x[1][0]).slice(0, 10).map(([n, a]) => { const p = E.findP(me, n), sp = p && p.box ? p.box.ppg : null, d = a[2] / a[0] - (sp || 0);
    return `<tr><td>${esc(n)}</td><td>${a[0]}</td><td>${(a[1] / a[0]).toFixed(0)}</td><td>${(a[2] / a[0]).toFixed(1)}${sp != null && Math.abs(d) >= 2 ? ` <small class="${d > 0 ? 'pos' : 'neg'}">${d > 0 ? '▲' : '▼'}${Math.abs(d).toFixed(1)}</small>` : ''}</td><td>${(a[3] / a[0]).toFixed(1)}</td><td>${(a[4] / a[0]).toFixed(1)}</td></tr>` });
  const trades = G.events.slice(b.ev).filter(e => e.ai && e.kind === 'trade');
  const newCards = Object.keys(G.cards || {}).filter(k => !b.cards.includes(k)).map(k => CARDS.find(c => c[0] === k)).filter(Boolean);
  const all = Object.values(E.PL).flat(), free = all.filter(p => !p.dead && p.elig && p.elig > b.date && p.elig <= G.date), mine = free.filter(p => p.team === me);
  const agg60 = (E.PL[me] || []).filter(p => !p.dead && p.agg && p.agg > b.date && p.agg <= G.date);
  const cba = [];
  if (free.length) cba.push(`🔓 <b>${free.length} player${free.length > 1 ? 's' : ''}</b> signed this offseason can now be traded${mine.length ? `, including yours: ${mine.map(p => esc(p.name)).join(', ')}` : ''}`);
  agg60.forEach(p => cba.push(`➕ <b>${esc(p.name)}</b> can now be combined with other salary in trades`));
  newCards.forEach(c => cba.push(`🃏 New CBA card: <b>${c[1]} ${c[2]}</b>`));
  const dl = days(G.date, DEADLINE); if (dl > 0 && dl <= 14) cba.push(`⏰ <b>${dl} days</b> to the trade deadline`);
  const now = simSnap().goals, gl = now.map((g, i) => { const o = b.goals[i] || []; return `<li>${g[2] ? '✅' : '⬜'} ${esc(g[0])} <small>${o[1] && o[1] !== g[1] ? `${esc(o[1])} → ` : ''}<b>${esc(g[1])}</b></small></li>` });
  const offers = (G.offers || []).length, span = b.date === addDays(G.date, -1) || keys.length === 1 ? fmtD(G.date) : `${fmtD(addDays(b.date, 1))} to ${fmtD(G.date)}`;
  const sec = (h, x, w) => `<div class="gx-rep-s${w ? ' w' : ''}"><h4>${h}</h4>${x}</div>`;
  txBox(`📋 Report · ${span}`, `${keys.length ? `Went <b>${w}-${l}</b> · now ${T.w}-${T.l}` : 'No games for you'}${offers ? ` · 📞 ${offers} offer${offers > 1 ? 's' : ''} in your inbox` : ''}`,
    `<div class="gx-rep">${keys.length ? sec('🏀 Your games', `<ul class="gx-rep-g${games.length > 6 ? ' c2' : ''}">${games.join('')}</ul>`, 1) : ''}
${rows.length ? sec(`📊 Your players${keys.length > 1 ? `, last ${keys.length} games` : ''}`, `<table class="gx-rep-t"><thead><tr><th>Player</th><th>G</th><th>Min</th><th>Pts</th><th>Reb</th><th>Ast</th></tr></thead><tbody>${rows.join('')}</tbody></table><p class="gx-sub">▲▼ = points vs his season average</p>`, 1) : ''}
${(() => { const sm = [[`🚨 League moves${trades.length ? ` · ${trades.length}` : ''}`, trades.length ? `<ul class="gx-rep-l">${trades.map(e => `<li class="gx-tk"><span class="gx-nd">${fmtD(e.date)}</span>${tradeRows(e)}</li>`).join('')}</ul>` : '<p class="gx-sub">No trades around the league.</p>'],
  cba.length ? ['📜 CBA', `<ul class="gx-rep-l">${cba.map(x => `<li>${x}</li>`).join('')}</ul>`] : null, gl.length ? ['🎯 Goals', `<ul class="gx-rep-l">${gl.join('')}</ul>`] : null].filter(Boolean);
  const lg = trades.length ? sm.shift() : null;   // league trades get the full width so each team's line fits
  return (lg ? sec(lg[0], lg[1], true) : '') + sm.map((x, i) => sec(x[0], x[1], sm.length % 2 && i === sm.length - 1)).join('') })()}</div>
<div class="gx-row" style="justify-content:flex-end;margin-top:12px">${offers ? '<button class="gx-btn" type="button" data-act="dbx" data-go="home">See offers</button>' : ''}<button class="gx-btn pri" type="button" data-act="dbx">Got it</button></div>`);
}
document.head.insertAdjacentHTML('beforeend', `<style>
#gx-deal .gx-db-big{font-size:26px;margin:2px 0 6px}
.gx-rules{margin:16px 0;padding:14px;border-radius:14px;background:rgba(240,138,60,.08);border:2px solid rgba(240,138,60,.45)}
.gx-rules h4{margin:0 0 10px;font:800 17px var(--sans)}
.gx-rgrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:10px}
.gx-rcard{display:flex;gap:10px;align-items:flex-start;background:rgba(0,0,0,.25);border-radius:12px;padding:10px 12px}
.gx-ric{font-size:28px;line-height:1}.gx-rcard b{font:800 15px var(--sans);display:block}.gx-rcard p{margin:3px 0 0;font-size:13.5px;line-height:1.35;color:var(--text)}
.gx-newc{font-style:normal;font-size:11px;background:#f08a3c;color:#111;border-radius:999px;padding:1px 7px;margin-left:4px;vertical-align:2px}
.gx-th2 td{padding-top:10px;border-bottom:1px solid var(--l2)}.gx-dirp .gx-row{margin:6px 0 2px}
.gx-drag{cursor:grab;touch-action:none;user-select:none;-webkit-user-select:none}.gx-drag:hover{color:#ffb070}.gx-oop{font-style:normal;font-size:10.5px;color:#ffb070;background:rgba(240,138,60,.14);border-radius:999px;padding:0 6px;margin-right:2px;white-space:nowrap;font-weight:700}
.gx-rsl{display:flex;flex-direction:column;align-items:stretch;padding-left:6px}.gx-pm{display:flex;justify-content:center;align-items:center;gap:10px;margin-top:2px}
.gx-pmb{width:26px;height:22px;border-radius:7px;border:1px solid var(--l2);background:rgba(255,255,255,.05);color:var(--text);font:800 15px var(--sans);line-height:1;cursor:pointer;padding:0}.gx-pmb:hover{border-color:#f08a3c}
.gx-pm .gx-rm{min-width:22px;text-align:center}
.gx-dragging{opacity:.45}.gx-dropon{outline:2px dashed #f08a3c;outline-offset:2px;border-radius:8px}
.gx-ghost{position:fixed;z-index:9999;pointer-events:none;background:#f08a3c;color:#111;font:800 13px var(--sans);padding:4px 10px;border-radius:999px;box-shadow:0 6px 18px rgba(0,0,0,.4)}
.gx-team.tc{background:color-mix(in srgb,var(--tc) 22%,transparent);border-color:color-mix(in srgb,var(--tc) 55%,var(--ln))}.gx-team.tc:hover{background:color-mix(in srgb,var(--tc) 34%,transparent);border-color:var(--tc)}
html.tm body{background:radial-gradient(1200px 600px at 15% -10%,color-mix(in srgb,var(--t1) 30%,transparent),transparent 60%),radial-gradient(1000px 520px at 85% -10%,color-mix(in srgb,var(--t2) 14%,transparent),transparent 60%),var(--bg);background-attachment:fixed}
html.tm header.top{border-bottom-color:transparent}
html.tm header.top::after{display:block;content:'';position:absolute;left:0;right:0;bottom:-1px;height:3px;background:linear-gradient(90deg,var(--t1),var(--t2) 55%,var(--t1));opacity:.95}
html.tm .gx-top{background:linear-gradient(120deg,color-mix(in srgb,var(--t1) 42%,transparent),color-mix(in srgb,var(--t2) 12%,transparent) 62%,transparent),var(--pn);border-color:color-mix(in srgb,var(--ta) 40%,var(--ln));box-shadow:inset 0 3px 0 var(--ta),0 10px 30px rgba(0,0,0,.25)}
html.tm .gx-top .gx-logo{background:linear-gradient(160deg,var(--t1),color-mix(in srgb,var(--t1) 70%,#000));color:var(--tf);box-shadow:inset 0 0 0 2px var(--t2),0 4px 14px color-mix(in srgb,var(--t1) 45%,transparent)}
html.tm .gx-tabs button.on{border-bottom-color:var(--ta)}
html.tm .gx-btn.pri,html.tm .gx .btn.pri{background:linear-gradient(180deg,color-mix(in srgb,var(--t1) 85%,#fff),var(--t1))!important;border-color:var(--ta)!important;color:var(--tf)!important;box-shadow:0 6px 18px color-mix(in srgb,var(--t1) 40%,transparent)!important}
html.tm .gx-btn.pri:hover:not(:disabled){filter:brightness(1.1)}
.gx-side[data-team] .gx-sh{background:linear-gradient(90deg,color-mix(in srgb,var(--tc) 34%,transparent),transparent 85%);box-shadow:inset 3px 0 0 var(--tc)}
.gx-logo.sm.tcl{background:var(--tc);color:#fff;text-shadow:0 1px 2px rgba(0,0,0,.5);box-shadow:inset 0 0 0 1px rgba(255,255,255,.25)}
.gx-logo.sm.tcl.dk{color:#10141c;text-shadow:none}
.gx-tchip{display:inline-block;justify-self:start;padding:2px 8px;border-radius:6px;background:var(--tc);color:#fff;font:800 11.5px/1.45 var(--sans);letter-spacing:.01em;white-space:nowrap;text-shadow:0 1px 1px rgba(0,0,0,.4);box-shadow:inset 0 0 0 1px rgba(255,255,255,.18)}
.gx-tchip.dk{color:#10141c;text-shadow:none}.gx-talk{display:inline-block;font-style:normal;font-size:10.5px;font-weight:700;color:#9cc2ff;background:rgba(110,168,255,.14);border-radius:999px;padding:1px 7px;margin:2px 0 1px}.gx-trows .gx-tchip{min-width:94px;text-align:center}@media(max-width:600px){.gx-trows .gx-tchip{min-width:0}}
.gx-trows{display:grid;grid-template-columns:max-content 1fr;gap:5px 8px;align-items:baseline;min-width:0}.gx-trows>span{min-width:0;overflow-wrap:anywhere}
.gx-tk{display:grid;grid-template-columns:46px 1fr;gap:8px;align-items:baseline;padding:7px 0;border-top:1px solid var(--l2)}.gx-tk:first-of-type{border-top:0}
.gx-news .gx-trows{margin-top:2px}
.gx-recv[style] h4{color:color-mix(in srgb,var(--tc) 55%,#fff)}
.gx-team.tc .gx-logo{background:var(--tc);color:#fff;border:1px solid rgba(255,255,255,.28)}.gx-team.tc .gx-logo.lt{color:#111}
.gx-rc{border-radius:16px;padding:16px;background:linear-gradient(160deg,color-mix(in srgb,var(--tc) 38%,#10151f),#10151f 70%);border:1px solid color-mix(in srgb,var(--tc) 60%,transparent)}
.gx-rc-h{display:flex;align-items:center;gap:12px}.gx-rc-h .gx-logo{background:var(--tc);color:#fff}.gx-rc-h>div:nth-child(2){flex:1}.gx-rc-h b{display:block;font-size:18px}.gx-rc-h small{color:var(--muted)}
.gx-rc-s{text-align:right}.gx-rc-s b{font-size:38px;line-height:1;display:inline}.gx-rc-s i{font-style:normal;color:var(--muted)}.gx-rc-s span{display:block;font:800 16px var(--sans)}
.gx-rc-g{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin:14px 0}.gx-rc-g>div{background:rgba(0,0,0,.28);border-radius:12px;padding:8px 10px}.gx-rc-g span{display:block;font-size:12px;color:var(--muted)}.gx-rc-g b{font-size:22px}.gx-rc-g b small{font-size:13px;color:var(--muted)}.gx-rc-g i{display:block;font-style:normal;font-size:11px;color:var(--faint)}
.gx-rc-k{display:grid;grid-template-columns:auto 1fr auto 1fr;gap:4px 10px;font-size:13px}.gx-rc-k span{color:var(--muted)}
.gx-rc h5{margin:12px 0 4px}.gx-rc-l{list-style:none;padding:0;margin:8px 0 0;font-size:13px}.gx-rc-l li{margin:3px 0}.gx-rc-l small{color:var(--muted)}.gx-rc-f{margin-top:12px;font-size:12px;color:var(--muted);text-align:right}
.gx-capc{display:inline-block;font-style:normal;font-size:10.5px;font-weight:800;border-radius:999px;padding:1px 7px;margin-top:3px;white-space:nowrap}
.gx-capc.uc{background:rgba(95,211,148,.16);color:#5fd394}.gx-capc.oc{background:rgba(255,255,255,.08);color:var(--muted)}.gx-capc.tx{background:rgba(243,207,107,.16);color:#f3cf6b}.gx-capc.a1{background:rgba(240,138,60,.18);color:#ffb070}.gx-capc.a2{background:rgba(255,123,114,.18);color:#ff7b72}
.gx-rhead{display:flex;align-items:center;justify-content:space-between;gap:10px}.gx-rhead .gx-h4{margin-bottom:6px}
.gx-rep{display:grid;grid-template-columns:1fr 1fr;gap:12px}.gx-rep-s{background:rgba(255,255,255,.04);border-radius:12px;padding:10px 12px}.gx-rep-s h4{margin:0 0 6px;font:800 15px var(--sans)}
.gx-rep-s.w{grid-column:1/-1}.gx-rep-g.c2{columns:2;column-gap:24px}@media(max-width:600px){.gx-rep-g.c2{columns:1}}.gx-rep-g,.gx-rep-l{list-style:none;margin:0;padding:0}.gx-rep-g li,.gx-rep-l li{margin:4px 0;font-size:13.5px}
.gx-rep-t{width:100%;border-collapse:collapse;font-size:13.5px}.gx-rep-t th,.gx-rep-t td{padding:3px 6px;text-align:right}.gx-rep-t th:first-child,.gx-rep-t td:first-child{text-align:left}.gx-rep-t th{color:var(--muted);font-weight:700}
@media (max-width:700px){.gx-rep{grid-template-columns:1fr}}
</style>`);

// ---------- Free agents: the open market ----------
function faList() {
  const w = [3, 2, 1], nd = T0.needs;
  return D.fa.filter(f => faShowSigned || !f.signed).map(f => { let a = 0, b = 0; nd.forEach((n, i) => { if (f.skills && f.skills[n.need] != null) { a += w[i] * f.skills[n.need]; b += w[i] } }); const st = strengths(f.skills); return { f, fit: f.sk ? fitOf(f) : b ? a / b : 0, good: st.good, bad: st.bad } })
    .sort((x, y) => (!!x.f.signed - !!y.f.signed)).filter(() => true).sort((x, y) => { const a = FGET[FS.k](x), b = FGET[FS.k](y); return (!!x.f.signed - !!y.f.signed) || (typeof a === 'string' ? a.localeCompare(b) * FS.d : (a - b) * FS.d) });
}
// 12/5: explain a hard capped roster you can't fill, and the way out
function stuckHtml(T) { if (T.roster >= 14 || !T.hard_cap) return ''; const need = 14 - T.roster, gap = apr(T) + need * minHit() - T.hard_cap; if (gap <= 1e-9) return '';
  return `<div class="gx-reply no"><b>🔒 You can't get back to 14 players right now</b><p class="gx-sub">You're hard capped at ${m1(T.hard_cap)} and payroll is ${m1(apr(T))}. You need ${need} more player${need > 1 ? 's' : ''} to reach 14, and minimum deals count about ${m1(minHit())} each, so that would put you ${m1(gap)} over. A hard cap holds even for minimum deals. The way out is a trade: send out at least ${m1(gap)} more salary than you take back, and you can then fill the spots with minimum deals. Waiving doesn't help, since his salary stays on your cap.</p></div>` }
function faTab() {
  const me = G.team, T = D.teams[me], L = faList();
  let form = '';
  if (signing) {
    const f = D.fa.find(x => x.name === signing.name), ways = signWays(me, f), c = signCheck(me, f, signing.how, signing.salary);
    form = `<div class="gx-sign" id="gm-signbox"><div class="gx-sh">${badge(f)}<b>Offer to ${esc(f.name)}</b><span class="gx-sub">he wants ${f.ask > f.full + .01 ? m1(f.ask) + ' a year' : 'the minimum'}</span></div>
<div class="gx-row"><select class="gx-dest" id="gm-how">${ways.map(([k, l]) => `<option value="${k}"${signing.how === k ? ' selected' : ''}>${esc(l)}</option>`).join('')}</select>
<label class="gx-sub">Salary ($M a year) <input class="gx-in sm" type="number" id="gm-sal" step="0.1" min="0" value="${signing.salary}"${signing.how === 'min' ? ' disabled' : ''}></label>
<label class="gx-sub">Years <select class="gx-dest" id="gm-yrs">${[1, 2, 3, 4].filter(y => (signing.how !== 'min' && signing.how !== 'bae') || y <= 2).map(y => `<option${signing.years === y ? ' selected' : ''}>${y}</option>`).join('')}</select></label></div>
<p class="gx-sub">Counts ${m1(c.hit)} on this season's cap (prorated). Payroll after: ${m1(c.after)}.${c.hard && !(T.hard_cap && T.hard_cap <= c.hard) ? ` Hard caps you at ${m1(c.hard)} for the season.` : ''}</p>
${c.R.length ? `<ul class="gx-bad">${c.R.map(x => `<li>${esc(x)}</li>`).join('')}</ul>` : ''}<div class="gx-row"><button class="gx-btn pri" type="button" data-act="sgo"${c.R.length ? ' disabled' : ''}>Make the offer</button><button class="gx-btn ghost" type="button" data-act="sx">Cancel</button></div><div id="gm-smsg"></div></div>`;
  }
  return card('Free agency', `<p class="gx-sub" style="margin-top:0">Most December free agents take the minimum. Fit = how well he covers your weak spots (${(E.needsOf(G.team).length ? E.needsOf(G.team).map(x => E.SKN[x[0]]) : T0.needs.map(n => esc(n.need).toLowerCase())).join(', ')}).</p>
${stuckHtml(T)}<div class="gx-row"><label class="gx-sub"><input type="checkbox" data-act="fasigned"${faShowSigned ? ' checked' : ''}> Show players who signed</label><span class="gx-sub">Roster ${rosTxt(T)}</span></div>${form}
<div class="gx-tw"><table class="gx-t gx-fat"><thead><tr>${thS(FS, 'ovr', 'Ovr', 'fasort')}${thS(FS, 'name', 'Player', 'fasort', 'l')}${thS(FS, 'age', 'Age', 'fasort', 'r')}${thS(FS, 'ask', 'Asks', 'fasort', 'r')}${thS(FS, 'fit', 'Fit', 'fasort', 'r')}<th class="l hide-s">Good at</th><th></th></tr></thead><tbody>
${L.map(x => { const f = x.f; return `<tr class="${f.signed ? 'gone' : ''}"><td>${badge(f)}</td><td class="l"><b>${esc(f.name)}${f.bought ? ` <span class="gx-chip">✂️ bought out by ${f.bought.from}</span>` : ''}</b>${needTags(Object.assign({ team: 'FA' }, f))}<small>${f.box ? statLine(f) + ` (${f.box.season - 1}-${String(f.box.season).slice(2)})` : `${f.yos || 0} yrs in the league`}</small></td><td class="r">${f.age ?? ''}</td><td class="r">${f.ask > f.full + .01 ? m1(f.ask) : 'min'}</td><td class="r"><span class="gx-fit" style="--w:${Math.round(x.fit * 100)}%">${Math.round(x.fit * 100)}</span></td><td class="l hide-s gx-sm">${x.good.slice(0, 2).map(esc).join(', ')}</td><td class="r">${f.signed ? `<span class="gx-tag">signed, ${f.signed}</span>` : `<button class="gx-btn sm" type="button" data-act="sopen" data-n="${esc(f.name)}"${T.roster >= 15 ? ' disabled title="Roster is full: waive someone first"' : ''}>Offer</button>`}</td></tr>` }).join('')}</tbody></table></div>
<p class="gx-sub">Asking price: the minimum plus about $4M a year per point of impact above +0.25. New signings play ${SIGN_MPG} minutes a night and can't be traded for 3 months. Waived players stay on your cap.</p>`, `<span class="gx-sub">${D.fa.filter(f => !f.signed).length} unsigned</span>`);
}

// ---------- Schedule ----------
let boxOpen = '';
function boxHtml(g) {
  const b = G.box[g.join('|')], sc = gameScore(g, G.results[g.join('|')] === g[2]);
  const tb = (t, rows, pts) => `<table class="gx-t gx-box"><thead><tr><th class="l">${t} · ${pts}</th><th class="r">Min</th><th class="r">Pts</th><th class="r">Reb</th><th class="r">Ast</th></tr></thead><tbody>${rows.map(x => `<tr><td class="l">${esc(x[0])}</td><td class="r">${x[1]}</td><td class="r"><b>${x[2]}</b></td><td class="r">${x[3]}</td><td class="r">${x[4]}</td></tr>`).join('')}</tbody></table>`;
  return `<div class="gx-boxw">${tb(g[1], b.a, sc[0])}${tb(g[2], b.h, sc[1])}<p class="gx-sub">Box scores split the final score by each player's minutes and per-minute scoring, rebounding and passing, with game-to-game noise.</p></div>`;
}
function schedTab() {
  const t = G.team, T = D.teams[t], mine = SCHED.filter(g => g[1] === t || g[2] === t);
  if (!SCHED.length) return card('Schedule', '<p class="gx-sub">This run was started before the schedule was added. Start a new run to play the games out week by week.</p>');
  const wk = [], start = G.began; let d = start;
  while (d < '2027-03-01') { const e = addDays(d, 7), to = d < DEADLINE && e > DEADLINE ? DEADLINE : e; wk.push([d, to]); d = to }
  const rows = wk.map(([a, b]) => {
    const gs = mine.filter(g => inWeek(g, a, b)); if (!gs.length) return '';
    const cur = G.date >= a && G.date < b, after = a >= DEADLINE;
    const w = gs.filter(g => G.results[g.join('|')] === t).length, played = gs.filter(g => G.results[g.join('|')]).length;
    return `<div class="gx-wk${cur ? ' cur' : ''}${after ? ' after' : ''}"><div class="gx-wkh"><b>${fmtD(a === G.began ? a : addDays(a, 1))} to ${fmtD(b)}</b>${cur ? '<span class="gx-tag Buy">this week</span>' : ''}${played ? `<span class="gx-sub">${w}-${played - w}</span>` : ''}${b === DEADLINE ? '<span class="gx-tag Sell">trade deadline</span>' : ''}</div>
<div class="gx-games">${gs.map(g => { const home = g[2] === t, opp = home ? g[1] : g[2], O = D.teams[opp], r = G.results[g.join('|')], pw = home ? homeWin(g[1], g[2]) : 1 - homeWin(g[1], g[2]);
      return `<div class="gx-g${r ? (r === t ? ' w' : ' l') : ''}"><span class="gx-gd">${new Date(g[0] + 'T12:00:00').toLocaleDateString('en-US', { weekday: 'short', month: 'short', day: 'numeric' })}</span><span class="gx-logo sm">${opp}</span><span class="gx-go">${home ? 'vs' : '@'} ${esc(NM[opp])}<small>${O.w}-${O.l}</small></span><span class="gx-gr2">${r ? `<b>${r === t ? 'W' : 'L'}</b> ${(sc => home ? `${sc[1]}-${sc[0]}` : `${sc[0]}-${sc[1]}`)(gameScore(g, r === g[2]))}${G.box && G.box[g.join('|')] ? ` <button class="gx-btn sm ghost" type="button" data-act="box" data-k="${esc(g.join('|'))}">${boxOpen === g.join('|') ? 'Hide' : 'Box'}</button>` : ''}` : after ? '<small>after the deadline</small>' : `<small>${Math.round(pw * 100)}% to win</small>`}</span></div>${boxOpen === g.join('|') && G.box && G.box[g.join('|')] ? boxHtml(g) : ''}` }).join('')}</div></div>`;
  }).join('');
  return `<div class="gx-two">${card('Schedule', `<p class="gx-sub" style="margin-top:0">The real 2026-27 schedule, played out with every team's current rating (trades included).</p>${rows}`, `<span class="gx-sub">${T.w}-${T.l}</span>`)}
<div>${card('Standings', standings(D.teams[t].conf, true))}</div></div>`;
}

// ---------- League ----------
function standings(conf, compact) {
  const ts = E.TEAMS.filter(t => D.teams[t].conf === conf).sort((a, b) => (D.teams[b].w / Math.max(1, D.teams[b].w + D.teams[b].l)) - (D.teams[a].w / Math.max(1, D.teams[a].w + D.teams[a].l)) || D.teams[b].w - D.teams[a].w);
  const top = D.teams[ts[0]], gb = t => ((top.w - D.teams[t].w) + (D.teams[t].l - top.l)) / 2;
  return `<table class="gx-t"><thead><tr><th class="r">#</th><th class="l">${conf}</th><th class="r">W-L</th><th class="r">GB</th>${compact ? '' : '<th class="l hide-s">Plan</th>'}</tr></thead><tbody>${ts.map((t, i) => `<tr class="${t === G.team ? 'me' : ''}${i === 5 || i === 9 ? ' cut' : ''}"><td class="r">${i + 1}</td><td class="l"><span class="gx-logo xs">${t}</span> ${compact ? t : esc(NM[t])}</td><td class="r">${D.teams[t].w}-${D.teams[t].l}</td><td class="r">${gb(t) ? gb(t).toFixed(1) : '—'}</td>${compact ? '' : `<td class="l hide-s"><span class="gx-tag ${D.teams[t].stance}">${STANCE[D.teams[t].stance]}</span></td>`}</tr>`).join('')}</tbody></table>`;
}
// team chips for league trades (12/4, Jacob: "make a box around the team name and color it to the team"): city name on the team's color
const city = t => (t === 'LAL' || t === 'LAC') ? t : NM[t] ? NM[t].replace(new RegExp(' (Trail )?' + nick(t) + '$'), '') : t;
const tChip = t => { const c = tLift(t, .09); return `<span class="gx-tchip${_lum(c) > .4 ? ' dk' : ''}" style="--tc:${c}">${esc(city(t))}</span>` };
const tradeParts = e => e.text.split('; ').map(x => x.match(/^([A-Z]{3}) gets (.*)$/)).filter(Boolean);
const tradeRows = e => `<div class="gx-trows">${tradeParts(e).map(p => `${tChip(p[1])}<span>gets ${esc(p[2])}</span>`).join('')}</div>`;
function newsItem(m) {
  if (m.kind !== 'trade') return `<div class="gx-news sm"><span class="gx-nd">${fmtD(m.date)}</span>${tChip(m.team)}<span>${esc(m.text.replace(/^[A-Z]{3} /, ''))}</span></div>`;
  return `<div class="gx-news"><div class="gx-nh"><span class="gx-nd">${fmtD(m.date)}</span><b>TRADE</b><span class="gx-sub">${tradeParts(m).map(p => esc(nick(p[1]))).join(' ⇄ ')}</span></div>${tradeRows(m)}</div>`;
}
function statsTab() {
  const me = G.team, v = stView, k = stSort[v];
  const th = (key, l, cls, tip) => `<th class="${cls || 'r'} gx-sth${k === key ? ' on' : ''}" data-act="stsort" data-s="${key}"${tip ? ` title="${tip}"` : ''}>${l}${k === key ? ' ▾' : ''}</th>`;
  const pc = x => x == null ? '·' : `${Math.round(x * 100)}%`, n1 = x => x == null ? '·' : (+x).toFixed(1);
  const seg = segHtml([['teams', 'Teams'], ['mine', 'Your players'], ['league', 'League players']], v, 'stview');
  let body = '', notes = [];
  if (v === 'teams') {
    const top8 = t => { const a = (E.PL[t] || []).map(ov).sort((x, y) => y - x).slice(0, 8); return a.reduce((x, y) => x + y, 0) / Math.max(1, a.length) };
    const val = { w: t => D.teams[t].w / Math.max(1, D.teams[t].w + D.teams[t].l), net: t => D.teams[t].net, wins: t => D.teams[t].wins, title: t => D.teams[t].title, top6: t => D.teams[t].top6, pay: t => D.teams[t].pay, ovr8: top8 };
    const ts = E.TEAMS.slice().sort((a, b) => (val[k] || val.w)(b) - (val[k] || val.w)(a));
    body = `<table class="gx-t gx-stt"><thead><tr><th class="r">#</th><th class="l">Team</th>${th('w', 'W-L')}${th('net', 'Net', 'r', 'Points per 100 possessions better than opponents')}${th('wins', 'Proj W', 'r hide-xs', 'Projected wins over 82 games')}${th('title', 'Title', 'r', 'Title odds')}${th('top6', 'Top 6', 'r hide-xs', 'Odds of a top 6 seed (no play in)')}${th('ovr8', 'Top 8 ovr', 'r hide-s', 'Average overall of the 8 best players')}${th('pay', 'Payroll')}<th class="l hide-s">Plan</th></tr></thead><tbody>${ts.map((t, i) => { const T = D.teams[t]; return `<tr class="${t === me ? 'me' : ''}"><td class="r">${i + 1}</td><td class="l"><span class="gx-logo xs">${t}</span> ${esc(nick(t))}</td><td class="r">${T.w}-${T.l}</td><td class="r ${T.net >= 0 ? 'pos' : 'neg'}">${T.net >= 0 ? '+' : ''}${n1(T.net)}</td><td class="r hide-xs">${T.wins}</td><td class="r">${(T.title * 100).toFixed(1)}%</td><td class="r hide-xs">${Math.round(T.top6 * 100)}%</td><td class="r hide-s">${top8(t).toFixed(1)}</td><td class="r">${m1(T.pay)}</td><td class="l hide-s"><span class="gx-tag ${T.stance}">${STANCE[T.stance]}</span></td></tr>` }).join('')}</tbody></table>`;
    notes = ['<b>Net</b>: points per 100 possessions a team outscores opponents by. The best single number for how good a team is.', '+5 net is a contender. 0 is a .500 team. −5 is a lottery team.', '<b>Proj W</b>: projected wins over 82 games, from the record so far plus net rating.', '<b>Title</b> and <b>Top 6</b>: odds from simulating the rest of the season.', '<b>Payroll</b>: compare to the tax line (' + m1(D.tax) + ') and aprons (' + m1(D.a1) + ', ' + m1(D.a2) + ').'];
  } else {
    let ps = v === 'mine' ? (E.PL[me] || []).slice() : E.TEAMS.flatMap(t => E.PL[t] || []);
    ps = ps.filter(p => !p.dead && (v === 'mine' || !stTeam || p.team === stTeam));
    const bx = (p, f) => p.box && p.box[f] != null ? p.box[f] : -1;
    const val = { ovr: p => ov(p), age: p => p.age || 0, gp: p => bx(p, 'gp'), mpg: p => bx(p, 'mpg'), ppg: p => bx(p, 'ppg'), rpg: p => bx(p, 'rpg'), apg: p => bx(p, 'apg'), spg: p => bx(p, 'spg'), bpg: p => bx(p, 'bpg'), tpm: p => bx(p, 'tpm'), tpp: p => p.box && p.box.tpm >= 1 ? bx(p, 'tpp') : -1, ts: p => p.box && p.box.mpg >= 10 ? bx(p, 'ts') : -1, imp: p => p.imp, sal: p => p.sal, fit: p => fitOf(p, me), xc: p => xCost(p) };
    ps.sort((a, b) => (val[k] || val.ovr)(b) - (val[k] || val.ovr)(a));
    const shown = v === 'mine' ? ps : ps.slice(0, 150);
    const filt = v === 'league' ? `<select class="gx-dest" id="gm-stteam"><option value="">All teams</option>${E.TEAMS.map(t => `<option value="${t}"${stTeam === t ? ' selected' : ''}>${t} · ${esc(NM[t])}</option>`).join('')}</select>` : '';
    body = `${filt}<div class="gx-tw gx-stw"><table class="gx-t gx-stt"><thead><tr>${th('ovr', 'Ovr', 'l')}<th class="l">Player</th>${v === 'league' ? '<th class="l">Tm</th>' : ''}${th('age', 'Age', 'r hide-xs')}${th('gp', 'GP', 'r hide-xs', 'Games played')}${th('mpg', 'MIN')}${th('ppg', 'PTS')}${th('rpg', 'REB')}${th('apg', 'AST')}${th('spg', 'STL', 'r hide-s')}${th('bpg', 'BLK', 'r hide-s')}${th('tpm', '3PM', 'r hide-s', 'Threes made per game')}${th('tpp', '3P%', 'r hide-s')}${th('ts', 'TS%', 'r', 'True shooting: points per shot, counting threes and free throws')}${th('imp', 'Impact', 'r', 'Points per 100 possessions his team is better with him on the floor (RAPM)')}${th('fit', 'Fit', 'r hide-s', 'How well he covers your team weak spots')}${th('xc', 'Value ÷ $', 'r', 'Production divided by cost: 2.0x means he produces like a player paid twice his salary')}${th('sal', 'Salary')}</tr></thead><tbody>${shown.map(p => { const b = p.box || {}; return `<tr class="${p.team === me && v === 'league' ? 'me' : ''}"><td>${badge(p)}</td><td class="l"><b>${esc(p.name)}</b>${fire(p)}${outTag(p)}${needTags(p)}</td>${v === 'league' ? `<td class="l">${p.team}</td>` : ''}<td class="r hide-xs">${p.age ? Math.floor(p.age) : '·'}</td><td class="r hide-xs">${b.gp ?? '·'}</td><td class="r">${n1(b.mpg)}</td><td class="r">${n1(b.ppg)}</td><td class="r">${n1(b.rpg)}</td><td class="r">${n1(b.apg)}</td><td class="r hide-s">${n1(b.spg)}</td><td class="r hide-s">${n1(b.bpg)}</td><td class="r hide-s">${n1(b.tpm)}</td><td class="r hide-s">${pc(b.tpp)}</td><td class="r">${pc(b.ts)}</td><td class="r ${p.imp >= 0 ? 'pos' : 'neg'}">${p.imp >= 0 ? '+' : ''}${n1(p.imp)}</td><td class="r hide-s">${Math.round(fitOf(p, me) * 100)}</td><td class="r ${xCost(p) >= 1.5 ? 'pos' : xCost(p) < .8 ? 'neg' : ''}">${xCost(p).toFixed(1)}x</td><td class="r">${m1(p.sal)}</td></tr>` }).join('')}</tbody></table></div>${v === 'league' && ps.length > 150 ? `<p class="gx-sub">Showing the top 150 of ${ps.length}. Pick a team to see everyone on it.</p>` : ''}`;
    notes = ['<b>Ovr</b>: how good he is, on a 0 to 99 scale. Career baseline, nudged by this season.', '🔥: his last 5 games (or 10) are well above his season averages. Hover or tap it for the numbers.', '<b>TS%</b>: true shooting, points per shot counting threes and free throws. League average is about 57%.', '<b>Impact</b>: how much better his team plays with him on the floor, per 100 possessions (RAPM). This is what trades run on.', '<b>Fit</b>: how well he covers your team weak spots, 0 to 100.', '<b>Value ÷ $</b>: production divided by cost, how front offices size up a contract. Over 1.0x is a good deal for the team.', 'Stats are per game, this season (last season for players who haven\'t played yet).', 'Click any column header to sort.'];
  }
  return card('Stats', `<div class="gx-row" style="margin:0 0 10px">${seg}</div>${body}<ul class="gx-why gx-notes">${notes.map(x => `<li>${x}</li>`).join('')}</ul>`);
}
function leagueTab() {
  const lg = G.events.filter(e => e.ai).slice().reverse(), trades = lg.filter(e => e.kind === 'trade'), other = lg.filter(e => e.kind !== 'trade');
  const block = D.players.filter(p => !p.dead && p.team !== G.team && (p.tc || 0) > 0 && !(p.elig && p.elig > G.date) && !p.ntc).sort((a, b) => (b.talk || 0) - (a.talk || 0) || b.tc - a.tc).slice(0, 12);
  const open = days(G.date, DEADLINE) > 0;
  const blockRow = p => `<div class="gx-li">${badge(p)}<span><b>${esc(p.name)}${fire(p)}</b>${p.talk ? '<i class="gx-talk">📰&nbsp; in trade talks</i>' : ''}<small>${p.team} · ${m1(p.sal)} ${thru(p)} · ${Math.round(p.tc * 100)}% to move${(D.want[p.name] || []).length ? ` · fits ${(D.want[p.name] || []).slice(0, 3).map(x => x.team).join(', ')}` : ''}</small></span>${open ? `<button class="gx-btn sm" type="button" data-act="bid" data-t="${p.team}" data-n="${esc(p.name)}">Make an offer</button>` : ''}</div>`;
  // 12/4 polish: no league trades yet, so skip the empty news box and give the block list the full width
  if (!trades.length) return `${card('On the block', `<p class="gx-sub" style="margin-top:0">No league trades yet (most come close to the deadline). These players are the most likely to move, and who wants them.</p><div class="gx-list gx-cols2">${block.map(blockRow).join('')}</div>`)}
${other.length ? card('Signings and waivers', `<div class="gx-newsl">${other.slice(0, 30).map(newsItem).join('')}</div>`) : ''}
<div class="gx-two">${card('East', standings('East'))}${card('West', standings('West'))}</div>`;
  return `<div class="gx-two">${card('Trade news', trades.length ? `<div class="gx-newsl">${trades.map(newsItem).join('')}</div>` : `<p class="gx-sub">No trades yet. Teams start dealing as the weeks go by, and most deals come close to the deadline.</p>`, `<span class="gx-sub">${trades.length} trade${trades.length === 1 ? '' : 's'}</span>`)}
<div>${card('On the block', `<p class="gx-sub" style="margin-top:0">Players most likely to be traded by the deadline, and who wants them.</p><div class="gx-list">${block.map(blockRow).join('')}</div>`)}
${other.length ? card('Signings and waivers', `<div class="gx-newsl">${other.slice(0, 30).map(newsItem).join('')}</div>`) : ''}</div></div>
<div class="gx-two">${card('East', standings('East'))}${card('West', standings('West'))}</div>`;
}

// ---------- the calendar ----------
function nextGameDate() {
  const me = G.team, first = !G.events.some(e => e.kind === 'week');
  const g = SCHED.find(g => (g[1] === me || g[2] === me) && (g[0] > G.date || (first && g[0] === G.date)));
  let d = g ? g[0] : DEADLINE; if (d <= G.date) { const g2 = SCHED.find(x => (x[1] === me || x[2] === me) && x[0] > G.date); d = g2 ? g2[0] : DEADLINE }
  return d < DEADLINE ? d : DEADLINE;
}
async function advance(mode) {   // mode: 'game', 'week' or 'deadline'
  if (busy) return; const snap = simSnap(); busy = true; boxOpen = ''; G.simFrom = G.events.length; document.querySelectorAll('#gm button').forEach(b => b.disabled = true);
  const msg = $('#gm-clock'), toDeadline = mode === 'deadline' || mode === true;
  do {
    const from = G.date, to = mode === 'game' ? nextGameDate() : [addDays(from, 7), DEADLINE].sort()[0];
    const offers = await leagueWeek(from, to, s => { if (msg) msg.textContent = `${fmtD(to)}: ${s}` });
    const g = playGames(from, to); applyGames(from, to, g); boxGames(from, to, g);
    const wk = wkIdx(to), still = o => o.wk === wk && Object.keys(o.st.sel).filter(k => k[0] === 'p').every(k => { const [tm, nm] = k.slice(2).split('~'); return E.findP(tm, nm) });
    G.date = to; D.asof = to; offers.forEach(o => o.wk = wk); G.offers = toDeadline ? [] : (G.offers || []).filter(still).concat(offers).slice(0, 4); G.answer = ''; G.callO = null;
    G.events.push({ kind: 'week', date: to, from, g });
    save();
  } while (toDeadline && G.date < DEADLINE);
  busy = false; desk = desk ? Object.assign(desk, { date: G.date }) : null; tab = toDeadline ? 'home' : tab; render();
  try { if (!G.done && mode !== true) simReport(snap) } catch (e) { console.warn('report', e) }
  if (mode === 'game') { const k = Object.keys(G.box || {}).filter(k => k.split('|')[0] === G.date).pop(); if (k) { const g = k.split('|'), sc = gameScore(g, G.results[k] === g[2]), home = g[2] === G.team, w = G.results[k] === G.team; toast(`${w ? 'W' : 'L'} ${home ? sc[1] + '-' + sc[0] : sc[0] + '-' + sc[1]} ${home ? 'vs' : 'at'} ${home ? g[1] : g[2]}`, w ? 'good' : '') } }
}
function toast(msg, kind) { let b = $('#gx-toast'); if (!b) { b = document.createElement('div'); b.id = 'gx-toast'; document.body.appendChild(b) } b.className = 'gx-toast ' + (kind || ''); b.textContent = msg; clearTimeout(toast.t); toast.t = setTimeout(() => { b.className = 'gx-toast' }, 4200) }
function askBox(msg, ok, fn) {   // in-site popup, only for run-ending choices
  let o = $('#gx-ask'); if (!o) { o = document.createElement('div'); o.id = 'gx-ask'; document.body.appendChild(o) }
  window.__ask = fn; o.innerHTML = `<div class="gx-askc" role="dialog" aria-modal="true"><p>${msg}</p><div class="gx-row" style="justify-content:flex-end"><button class="gx-btn ghost" type="button" data-act="askno">Not yet</button><button class="gx-btn pri" type="button" data-act="askok">${ok}</button></div></div>`; o.className = 'on';
}

// ---------- page ----------
// even out two column pages: move cards from the bottom of the longer column to the shorter one until both end about level
// 12/4 polish: after balancing, a column that ends a little short gets its last card stretched to line up (only for gaps under 220px,
// so a card never turns into a big empty box)
// 12/4 polish: a list line that starts with an emoji gets the emoji in its own box with a gap (the emoji font crowded the text)
let _ept; new MutationObserver(() => { clearTimeout(_ept); _ept = setTimeout(() => { try { emojiPad() } catch (e) { } }, 0) }).observe(document.body, { childList: true, subtree: true });   // pop-ups and the final screen too
function emojiPad() {
  document.querySelectorAll('#gm li, #gm td, #gm h4, #gm h5, #gx-deal li, #gx-deal h4, #gx-deal h5, #gm .gx-btn').forEach(el => { let li = el, n = el.firstChild; if (n && n.nodeType === 1 && /^(B|STRONG)$/.test(n.tagName)) { li = n; n = n.firstChild } if (!n || n.nodeType !== 3) return; const m = n.nodeValue.match(/^\s*(\p{Extended_Pictographic}[\u{FE0F}\u{200D}\p{Extended_Pictographic}]*)\s*/u); if (!m) return;
    const sp = document.createElement('span'); sp.className = 'gx-ico'; sp.textContent = m[1]; n.nodeValue = n.nodeValue.slice(m[0].length); li.insertBefore(sp, n) });
}
// 12/4 Jacob: a stretched box fills its new room with more rows (hidden .gx-extra rows) and pushes its button (.gx-foot) to the bottom
// roster count: teams carrying hardship or 10 day players can legally sit above 15
function rosTxt(T) { const mx = Math.max(15, T.ros_max || 15); return T.roster > 15 && T.roster <= mx ? `${T.roster} (hardship spots)` : `${T.roster} of 15` }
function fillCard(card, h) {
  for (const x of card.querySelectorAll('.gx-extra')) { x.style.display = ''; if (card.getBoundingClientRect().height > h + 1) { x.style.display = 'none'; break } }
  const foot = card.querySelector('.gx-foot'), spare = h - card.getBoundingClientRect().height;
  if (foot && spare > 0) foot.style.marginTop = (parseFloat(getComputedStyle(foot).marginTop) || 0) + spare + 'px'; else card.style.minHeight = h + 'px';
}
function evenCols() {
  if (window.innerWidth <= 1000) return;
  document.querySelectorAll('#gm .gx-two, #gm .gx-home, #gm .gx-capg').forEach(g => {
    const cols = [...g.children]; if (cols.length !== 2) return;
    const last = c => [...c.querySelectorAll(':scope > section.gx-card, :scope > div > section.gx-card')].filter(x => !x.classList.contains('gx-capped')).pop();
    const bot = c => { const k = [...c.children].filter(x => x.offsetParent); return k.length ? k[k.length - 1].getBoundingClientRect().bottom : 0 };
    const b = cols.map(bot), lo = b[0] < b[1] ? 0 : 1, gap = Math.abs(b[0] - b[1]), card = last(cols[lo]);
    if (card && gap > 4 && gap < 220) fillCard(card, card.getBoundingClientRect().height + gap);
  });
}
function balanceCols() {
  if (window.innerWidth <= 1000) return;
  document.querySelectorAll('#gm .gx-two, #gm .gx-home').forEach(g => {
    const cols = [...g.children]; if (cols.length !== 2) return;
    cols.forEach((c, i) => { if (c.matches('section.gx-card')) { const w = document.createElement('div'); g.insertBefore(w, c); w.appendChild(c); cols[i] = w } });
    for (let n = 0; n < 12; n++) {
      const h = cols.map(c => c.getBoundingClientRect().height), [lo, hi] = h[0] <= h[1] ? [0, 1] : [1, 0];
      const kids = [...cols[hi].children].filter(k => k.matches('section.gx-card')).slice(1); if (!kids.length) break;   // the top card stays put
      const gap = h[hi] - h[lo]; let best = null, bd = gap;
      kids.forEach(k => { const kh = k.getBoundingClientRect().height + 14, d = Math.abs(gap - 2 * kh); if (d < bd - 20) { bd = d; best = k } });
      if (!best) break; cols[lo].appendChild(best);
    }
    // still uneven (one giant card)? cap the tallest card on the long side so it scrolls inside its box
    const h = cols.map(c => c.getBoundingClientRect().height), hi = h[0] > h[1] ? 0 : 1, ex = h[hi] - h[1 - hi];
    if (false && ex > 120) { const big = [...cols[hi].children].filter(k => k.matches('section.gx-card')).sort((a, b) => b.offsetHeight - a.offsetHeight)[0];
      if (big) { const tgt = Math.max(440, big.offsetHeight - ex); if (tgt < big.offsetHeight - 60) { big.style.maxHeight = tgt + 'px'; big.style.overflowY = 'auto'; big.classList.add('gx-capped') } } }
  });
}
let _bw = window.innerWidth; window.addEventListener('resize', () => { clearTimeout(window.__bt); window.__bt = setTimeout(() => { if ((_bw > 1000) !== (window.innerWidth > 1000) || window.innerWidth > 1000) { _bw = window.innerWidth; if (G && !G.done && typeof render === 'function') render(true) } }, 250) });
function render(keepScroll) {
  try { if (G && D && !DAILY) cardScan() } catch (e) { }
  const y = window.scrollY, keep = {}; document.querySelectorAll('#gm [data-keep]').forEach(e => keep[e.dataset.keep] = e.scrollTop);
  const capKey = e => (e.querySelector('h3') || {}).textContent || '', capK = {}; document.querySelectorAll('#gm .gx-capped').forEach(e => capK[capKey(e)] = e.scrollTop);   // 12/4 Jacob: the rotation box scrolls inside itself; keep its place too
  if (DAILY) { if (G.done) mcResult(); else mcScreen(); window.scrollTo(0, keepScroll ? y : 0); return }
  const sc = runScore();
  if (G.done) { finalScreen(sc); return }
  if (DAILY && !DTABS.includes(tab)) tab = 'home';
  if (!DAILY && SIMPLE && SHIDE.includes(tab)) tab = 'home';
  const body = { home: DAILY ? dailyHome : homeTab, roster: rosterTab, trade: tradeTab, fa: faTab, cap: capTab, sched: schedTab, league: leagueTab, stats: statsTab }[tab] || homeTab;
  $('#gm').innerHTML = `<div class="gx${!DAILY && SIMPLE ? ' gx-simple' : ''}">${DAILY ? dailyBar() : topBar(sc)}<div class="gx-body">${body(sc)}</div><div class="gx-foot"><button class="gx-btn ghost sm" type="button" data-act="quit">${PRACTICE ? '🎲 New random situation' : DAILY ? 'Start today\'s challenge over' : 'Quit and start over'}</button><span class="gx-sub">Run started ${fmtD(G.began)}, with data through the games of ${fmtD(addDays(G.began, -1))}, locked in${G.locked ? '' : ' (this browser could not save a copy, so a refresh may change it)'}.</span></div></div>`;
  document.querySelectorAll('#gm [data-keep]').forEach(e => { if (keep[e.dataset.keep] != null) e.scrollTop = keep[e.dataset.keep] });
  try { balanceCols() } catch (e) { }
  try { emojiPad() } catch (e) { }
  try { evenCols() } catch (e) { }
  if (keepScroll !== false) document.querySelectorAll('#gm .gx-capped').forEach(e => { const k = capKey(e); if (capK[k] != null) e.scrollTop = capK[k] });
  if (keepScroll !== false) window.scrollTo(0, y);   // 12/4 Jacob: changing minutes (or anything) must not jump you to the top. Only tab switches do (they scroll up themselves)
  try { tips() } catch (e) { }
}
// ---------- 12/6 first run: 3 quick tips, once per device, never again after "Got it" or Skip
const TIPS = [['.gx-id', '👋 This is your team', () => `You run the ${NM[G.team]} until the ${fmtD(DEADLINE)} deadline. Your plan: ${GOAL_SHORT[T0.stance].toLowerCase()}. You're graded on that plan.`],
  ['[data-tab="trade"]', '🔁 Make moves here', () => 'Trade for anyone. Teams also call you with offers, and they land in your Inbox on Home. Every move is final.'],
  ['[data-act="week"]', '▶️ Play it out', () => 'Sim a week at a time. Games get played, other teams trade, and your grade shows up at the deadline.']];
let tipI = null;
function tips() {
  if (DAILY || !G || G.done || tab !== 'home') { const o = $('#gx-tip1'); if (o) o.className = ''; document.querySelectorAll('.gx-tiphi').forEach(x => x.classList.remove('gx-tiphi')); return }
  let seen = '1'; try { seen = localStorage.getItem('dsco-gm-tips') } catch (e) { } if (seen === '1') return;
  if (tipI == null) tipI = 0; const t = TIPS[tipI], el = t && $(t[0]); if (!el) return;
  let o = $('#gx-tip1'); if (!o) { o = document.createElement('div'); o.id = 'gx-tip1'; o.setAttribute('role', 'dialog'); document.body.appendChild(o) }
  o.innerHTML = `<small>${tipI + 1} of ${TIPS.length}</small><b>${t[1]}</b><p>${esc(t[2]())}</p><div><button class="gx-btn sm ghost" type="button" data-act="tipskip">Skip</button><button class="gx-btn sm pri" type="button" data-act="tipnext">${tipI < TIPS.length - 1 ? 'Next ▸' : 'Got it'}</button></div>`;
  document.querySelectorAll('.gx-tiphi').forEach(x => x.classList.remove('gx-tiphi')); el.classList.add('gx-tiphi');
  { const q = el.getBoundingClientRect(); if (q.top < 130 || q.bottom > window.innerHeight - 200) window.scrollTo(0, Math.max(0, window.scrollY + q.top - 140)) }   /* 12/9: the first tip opened above the screen when you came from a scrolled team list */
  const r = el.getBoundingClientRect(), w = Math.min(300, window.innerWidth - 20);
  o.style.width = w + 'px'; o.style.left = Math.max(10, Math.min(window.innerWidth - w - 10, r.left + r.width / 2 - w / 2)) + window.scrollX + 'px'; o.style.top = r.bottom + 10 + window.scrollY + 'px'; o.className = 'on';
}
function tipsEnd() { try { localStorage.setItem('dsco-gm-tips', '1') } catch (e) { } const o = $('#gx-tip1'); if (o) o.remove(); document.querySelectorAll('.gx-tiphi').forEach(x => x.classList.remove('gx-tiphi')) }
// report card (Jacob 12/4): everything on the final page, summed up on one card you can copy or share
function reportCard() {
  const sc = runScore(), n = scoreOf(sc), T = D.teams[G.team], me = G.team, S = sims(), gl = goalList(sc), mine = G.events.filter(e => !e.ai && ['trade', 'sign', 'waive', 'buyout'].includes(e.kind));
  const got = Object.keys(G.cards || {}).length, L = scoreLetter(n.total), url = 'https://warroomhoops.com/';
  const sur = mine.reduce((a, e) => a + (e.mine ? e.mine.sur : 0), 0), pkv = mine.reduce((a, e) => a + (e.mine ? e.mine.pkv : 0), 0);   // 12/5 Jacob: player and pick value, start to finish
  const ff = v => Math.abs(v) < .005 ? 'even' : `${v >= 0 ? '+' : '−'}${Math.abs(v).toFixed(2)} of a 1st`, vc = v => v > .005 ? 'pos' : v < -.005 ? 'neg' : '';
  const line = e => e.kind === 'trade' ? e.text : e.text.split(':')[0];
  const txt = [`🏀 War Room report card: ${NM[me]} (${GOAL_SHORT[T0.stance].toLowerCase()})`, `Score ${n.total}/100 (${L})`, `📅 This season ${n.season} (${scoreLetter(n.season)}) · 🔭 Long term ${n.long} (${scoreLetter(n.long)}) · 🎯 Goals ${n.goals}/3`,
    `Record ${T0.w}-${T0.l} → ${T.w}-${T.l} · Title odds ${pc(S.ai.title1)} → ${pc(S.all.title1)}`, `Player value ${sm(sur)} (${ff(sur / E.FIRST_M)}) · Pick value ${ff(pkv)}`, ...gl.map(g => `${g[2] >= g[3] ? '✅' : '⬜'} ${g[1]} (${g[4]})`), ...mine.slice(0, 6).map(e => `• ${isMove(e) ? `[${letter(moveVal(e))}] ` : ''}${line(e)}`), mine.length > 6 ? `• +${mine.length - 6} more` : '', `🃏 ${got}/${CARDS.length} CBA cards`, `Beat me: ${url}`].filter(Boolean).join('\n');
  window.__rcText = txt;
  txBox('🧾 Report card', '', `<div class="gx-rc" style="--tc:${TCOL[me] || '#555'}">
<div class="gx-rc-h"><span class="gx-logo">${me}</span><div><b>${esc(NM[me])}</b><small>${GOAL_SHORT[T0.stance]} · ${fmtD(G.began)} to ${fmtD(G.date)}</small></div><div class="gx-rc-s"><b>${n.total}</b><i>/100</i><span class="g-${L[0]}">${L}</span></div></div>
<div class="gx-rc-g"><div><span>📅 This season</span><b>${n.season} <small>${scoreLetter(n.season)}</small></b><i>counts ${Math.round(n.w * 100)}%</i></div><div><span>🔭 Long term</span><b>${n.long} <small>${scoreLetter(n.long)}</small></b><i>counts ${Math.round((1 - n.w) * 100)}%</i></div><div><span>🎯 Goals</span><b>${n.goals}/3</b><i>+${GOAL_PTS * n.goals} pts</i></div></div>
<div class="gx-rc-k"><span>Record</span><b>${T0.w}-${T0.l} → ${T.w}-${T.l}</b><span>Title odds</span><b>${pc(S.ai.title1)} → ${pc(S.all.title1)}</b><span>Projected wins</span><b>${sc.wins0} → ${sc.wins1}</b><span>Payroll</span><b>${m1(T0.pay)} → ${m1(T.pay)}</b><span>Player value</span><b class="${vc(sur)}" title="What the players you got are worth to your team minus the ones you sent">${sm(sur)} <small>(${ff(sur / E.FIRST_M)})</small></b><span>Pick value</span><b class="${vc(pkv)}" title="Value of the picks you got minus the picks you gave">${ff(pkv)}</b></div>
<h5>🎯 Owner goals · ${n.goals} of 3</h5><ul class="gx-rc-l">${gl.map(g => `<li>${g[2] >= g[3] ? '✅' : '⬜'} ${esc(g[1])} <small>${esc(String(g[4]))}</small></li>`).join('')}</ul>
${mine.length ? `<h5>Moves</h5><ul class="gx-rc-l">${mine.slice(0, 8).map(e => `<li><small>${fmtD(e.date)}</small> ${gPill(e)}${esc(line(e))}</li>`).join('')}${mine.length > 8 ? `<li class="gx-sub">+${mine.length - 8} more</li>` : ''}</ul>` : '<p class="gx-sub">Stood pat.</p>'}
<div class="gx-rc-f">🃏 ${got}/${CARDS.length} CBA cards · War Room</div></div>
<div class="gx-row" style="justify-content:center;gap:10px;margin-top:12px"><button class="gx-btn pri" type="button" data-act="rcshare">📤 Share</button><button class="gx-btn" type="button" data-act="rccopy">📋 Copy as text</button></div><p class="gx-sub" style="text-align:center">Or screenshot the card.</p>`);
}
function finalScreen(sc) {
  const mine = G.events.filter(e => !e.ai && e.kind !== 'week'), T = D.teams[G.team];
  const col = tLift(G.team);   // 12/6 Jacob: coming back to a finished run lands here, so a new run button sits up top too
  $('#gm').innerHTML = `<div class="gx"><div class="gx-endbar" style="--tc:${col}"><span class="gx-logo sm">${G.team}</span><div class="gx-endt"><b>🏁 Run complete</b><small>${esc(NM[G.team])} · ${T.w}-${T.l} at the deadline · ${scoreOf(sc).total}/100</small></div><div class="gx-endb"><a class="gx-btn" href="daily">📅 Today's daily</a><button class="gx-btn pri big" type="button" data-act="new">🏀 Start a new Deadline Run</button></div></div><div class="gx-final"><span class="gx-logo">${G.team}</span><h2>Run over</h2><p>You ran the ${esc(NM[G.team])} from ${fmtD(G.began)} to ${fmtD(G.date)} and finished ${T.w}-${T.l} at the deadline. Goal: <b>${GOAL_SHORT[T0.stance].toLowerCase()}</b>.</p></div>
${(() => { const n = scoreOf(sc), pct = n.total / 100, C = 2 * Math.PI * 54, msg = n.total >= 100 ? 'PERFECT. Frame it.' : n.total >= 93 ? 'Elite front office work' : n.total >= 83 ? 'Strong run' : n.total >= 73 ? 'Solid, small wins' : n.total >= 65 ? 'Basically stood pat' : 'Rough deadline';
  const share = `I scored ${n.total}/100 (${sc.grade}) running the ${NM[G.team]} in War Room 🏀 Beat me: https://warroomhoops.com/`;
  return `<div class="gx-bigscore"><svg viewBox="0 0 120 120" width="170" height="170" aria-hidden="true"><circle cx="60" cy="60" r="54" fill="none" stroke="rgba(255,255,255,.08)" stroke-width="10"/><circle class="gx-ring" cx="60" cy="60" r="54" fill="none" stroke="${n.total >= 93 ? '#5fd394' : n.total >= 73 ? '#f3cf6b' : n.total >= 65 ? '#79b8ff' : '#ff7b72'}" stroke-width="10" stroke-linecap="round" stroke-dasharray="${C.toFixed(1)}" stroke-dashoffset="${(C * (1 - pct)).toFixed(1)}" style="--c:${C.toFixed(1)}" transform="rotate(-90 60 60)"/></svg><div class="gx-bsn"><b data-to="${n.total}">${n.total}</b><i>/ 100</i></div></div>
<p class="gx-bsm"><b>${msg}</b></p><ul class="gx-notes2 gx-bsl"><li>📅 This season: <b>${n.season}</b> (${scoreLetter(n.season)}) · counts ${Math.round(n.w * 100)}%</li><li>🔭 Long term: <b>${n.long}</b> (${scoreLetter(n.long)}) · counts ${Math.round((1 - n.w) * 100)}%</li><li>🎯 Owner goals: <b>+${GOAL_PTS * n.goals}</b> (${n.goals} of 3 done, ${GOAL_PTS} each${G.events.some(e => !e.ai && (e.kind === 'trade' || e.kind === 'sign')) ? '' : ': goals count once you make a trade or signing'})</li><li>💯 100 = a great run on both AND all 3 goals</li></ul>
<div class="gx-row" style="justify-content:center;gap:10px"><button class="gx-btn pri" type="button" data-act="share" data-s="${esc(share)}">📋 Copy my score</button><button class="gx-btn" type="button" data-act="rcard">🧾 Report card</button></div>` })()}
${(() => { const got = Object.keys(G.cards || {}); return `<div class="gx-reveal">${got.length ? `<p>🃏 <b>${got.length} of ${CARDS.length} CBA cards</b> earned</p><div class="gx-cards fin">${CARDS.filter(c => got.includes(c[0])).map(c => `<div class="gx-cbac on"><span>${c[1]}</span> <b>${c[2]}</b></div>`).join('')}</div>` : '<p>🃏 No CBA cards this run. Make a trade or a signing to start collecting</p>'}</div>` })()}
<div class="${mine.length > 3 ? 'gx-two' : 'gx-stack'}">${gradeCard(sc)}<div>${card('Your moves', mine.length ? `<div class="gx-feed">${mine.map(m => `<div class="gx-fi"><span>${fmtD(m.date)}</span><p>${gPill(m)}${esc(m.text)}<small>${esc(m.note || '')}</small></p></div>`).join('')}</div>` : '<p class="gx-sub">You stood pat.</p>')}</div></div>
<div class="gx-row" style="justify-content:center;margin:18px 0 20px"><button class="gx-btn pri big" type="button" data-act="new">New run</button></div>${(() => { const tr = G.events.filter(e => e.ai && e.kind === 'trade').slice().reverse(); return tr.length ? card('Around the league', `<div class="gx-newsl">${tr.map(newsItem).join('')}</div>`) : '' })()}</div>`;
  try { balanceCols() } catch (e) { }
}
function pickScreen() {
  teamTheme(null);
  const by = s => E.TEAMS.filter(t => D.teams[t].stance === s).sort((a, b) => (D.teams[b].w - D.teams[b].l) - (D.teams[a].w - D.teams[a].l));
  $('#gm').innerHTML = `<div class="gx"><div class="gx-pick"><h2>🏀 Deadline Run: pick your team</h2><p>You take over on ${fmtD(D.asof)} with real rosters, contracts, picks and cap rules, locked in so later data can't change your run. Trade, sign and waive, then play the weeks out to the deadline (${fmtD(D.deadline)}). Every move is final, and you're graded on your team's own goal.</p></div>
${['Buy', 'Hold', 'Sell'].map(s => `<h4 class="gx-h4">${{ Buy: 'Contenders: win now', Hold: 'In the middle: stay flexible', Sell: 'Rebuilding: build for later' }[s]}</h4><div class="gx-teams big">${by(s).map(t => `<button class="gx-team ${s}" type="button" data-act="take" data-t="${t}"><span class="gx-logo sm">${t}</span><span><b>${esc(NM[t])}</b><small>${D.teams[t].w}-${D.teams[t].l} · ${pc(D.teams[t].title)} title odds</small>${(b => b ? `<small class="gx-star">${badge(b)} ${esc(b.name)}</small>` : '')((E.PL[t] || []).filter(p => !p.dead).sort((a, b) => ov(b) - ov(a))[0])}</span></button>`).join('')}</div>`).join('')}</div>`;
}
function newRun() { try { localStorage.removeItem(SKEY); localStorage.removeItem(SNAP); sessionStorage.removeItem('gx-tab') } catch (e) { } location.reload() }

// ---------- Daily challenge (12/6 Jacob): one situation a day, the same for everyone. Up to 3 moves, graded on the spot.
// The date picks the scenario and the team, so there's no server. Score = how much value your moves added (by your plan, same
// meters as trades) on the 0 to 100 curve, +10 for fixing the problem (unfixed caps at 55). "Better than X%" is against 400
// simulated GMs who play the same day from the same trade pool; the best line is the top 1 to 3 move combo our search found.
const DAILY_EPOCH = '2026-12-06', DMAX = 3, DBONUS = 10, MOVE_K = ['trade', 'sign', 'waive', 'buyout'];
const localDay = () => { const d = new Date(); return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0') };
const dDate = d => new Date(Date.parse(DAILY_EPOCH + 'T12:00:00Z') + (d.id - 1) * 864e5).toLocaleDateString('en-US', { month: 'short', day: 'numeric', year: 'numeric', timeZone: 'UTC' });   /* 12/6 Jacob: the date, not #1 */
const dLab = d => d.prac ? '🎲 Practice' : `📅 Daily ${dDate(d)}`;   // 12/6 Jacob: practice = a random situation any time, its own save
const todayStr = () => new Intl.DateTimeFormat('en-CA', { timeZone: 'America/Los_Angeles', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date(Date.now() - 3 * 36e5));   /* 12/6 Jacob: a new daily at 3 AM Pacific for everyone */
const dailyId = (dt = todayStr()) => Math.max(1, days(DAILY_EPOCH, dt) + 1);   /* 12/6 Jacob: the daily flips at 3 AM Pacific. The morning job builds and checks the next 7 days, so there is always one ready */   // 12/6 Jacob: the daily changes when the data does (about 10:30 AM ET), not at midnight, so everyone that day gets the same puzzle
const shuf = (a, rnd) => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [a[i], a[j]] = [a[j], a[i]] } return a };
const isMove = e => e.kind === 'trade' || e.kind === 'buyout' || (e.kind === 'sign' && e.how !== 'min');   // 12/6 Jacob got stuck at 20 players: waivers and minimum signings are free roster cleanup (their value still counts)
const dMoves = () => G.events.filter(e => !e.ai && isMove(e)).length;
const dLeft = () => Math.max(0, DMAX - dMoves());
function dGuard() { if (!DAILY || G.done) return false; if (dLeft() > 0) return false; toast(`That's all ${DMAX} moves for today. You can still waive players or sign them to the minimum to fix your roster, then lock in.`, 'bad'); return true }
// 12/6 Jacob: a letter next to every move. Same scale as the run score (letter(v) = the score curve), so +0.15 of a 1st is a C+,
// +0.35 a B, +0.6 a B+, +1.2 an A. Free roster cleanup (waivers, minimum signings) gets no letter, just its value.
function gTag(v) { const L = letter(v); return `<span class="gx-mg g-${L[0]}" title="Move grade, on the same scale as your score">${L}</span>` }
function gPill(e) { return isMove(e) ? gTag(moveVal(e)) : '' }
function moveVal(e) { if (e.dv != null) return e.dv; const g = E.GW[T0.stance] || E.GW.Hold, m = e.mine || { sur: 0, pkv: 0, mon: 0 }; return (g.sur * m.sur + g.money * m.mon) / E.FIRST_M + g.pick * m.pkv }
// 12/6 Jacob: 100 came too easy, and some days it was impossible (the best value on offer runs from about 0 to +2 firsts).
// So a fixed daily is graded against that day's best line: within DTOL of it (or past it) = 100, then down 24 points per 0.9 of a 1st
// behind, floor 56. Calibrated on 22 random situations: about 7% of the sharp simulated GMs hit 100 (Jacob asked for 6 to 8%).
const DTOL = .08;
// 12/6 Jacob ("got 55 again"): unsolved paths all capped at exactly 55. Now they spread from about 10 to 59 by how close you got to the job
// (progress 0 to 1) plus a little for value, so near misses beat doing nothing. dProg: share of the job done by a line
const dProg = (d, r) => { if (!r) return 0; const c = x => Math.max(0, Math.min(1, x));
  if (d.kind === 'tax' || d.kind === 'a2' || d.kind === 'a1') { const line = d.kind === 'tax' ? D.tax : d.kind === 'a1' ? D.a1 : D.a2; return c((d.pay0 - r.pay) / Math.max(.1, d.pay0 + (d.kind === 'tax' ? 0 : xa(D.teams[d.team])) - line)) }
  if (d.kind === 'cut') return c((d.pay0 - r.pay) / d.amt); if (d.kind === 'exp') return .6 * c(-(r.nx || 0) / d.amt) + .4 * ((r.pki || 0) > 0 ? 1 : 0); if (d.kind === 'up' || d.kind === 'bench' || d.kind === 'hard' || d.kind === 'depth') return c(((r.low ?? d.low) - d.low) / (d.need || 3));
  if (d.kind === 'roster') return (r.ros0 ?? 15) <= 14 ? 1 : 0; if (d.kind === 'next') return c(-(r.nx || 0) / d.amt); return r.solved ? 1 : 0 };   // star, sell, over, cons
const dMiss = (v, p) => Math.max(8, Math.min(59, Math.round(12 + 34 * (p || 0) + .17 * curve(v))));
const dRel = (v, solved, vb, p) => { if (!solved) return dMiss(v, p); if (vb == null) return dScore(v, true); const gap = vb - v; return gap <= 1e-6 ? 100 : Math.max(56, Math.min(99, Math.round(99 - 43 * gap / Math.max(.25, vb)))) };   /* 12/6 Jacob: one path to 100, every other path spread below it */
const dScore = (v, solved, p) => { const b = Math.round(curve(v)); return solved ? Math.min(100, b + DBONUS) : dMiss(v, p) };
const DWHY = {   // 12/6 Jacob: 3 versions of every situation, each with its own reason
  tax: ['The owner won\'t pay the tax for a team that isn\'t a favorite.', 'Paying the tax again starts the clock on the repeater tax, which costs far more.', 'Ownership would rather bank the savings than pay for a few extra wins.'],
  a1: ['Above the 1st apron you can\'t take back more salary than you send, and that is choking every trade idea.', 'The front office wants the full mid-level exception back this summer, and that means getting under the 1st apron.', 'Ownership wants the flexibility to do sign and trades again.'],
  a2: ['Every season above the 2nd apron freezes your 1st round pick seven years out, and staying up here can push that pick to the end of the round.', 'Up there you can\'t combine salaries in trades, and the coach wants moves.', 'Ownership saw the tax bill at this level and wants out now.'],
  cut: ['Ownership is selling a minority stake and wants cleaner books.', 'Ticket revenue is down and the owner wants savings.', 'The owner wants money set aside for raises coming next year.'],
  next: ['A star free agent is on your list this summer.', 'Ownership wants options this summer instead of a locked in payroll.', 'Your young core gets paid soon and the money has to come from somewhere.'],
  exp: ['A new front office wants a clean slate.', 'Ownership wants to stop paying aging players for years to come.', 'The plan is a rebuild, and old contracts don\'t fit it.'],
  star: ['', '', ''], over: ['', 'The analytics staff flagged his deal as the worst on the team.', 'A new owner is going through every contract.'],
  sell: ['', 'Scouts from contenders have been at every game he plays.', 'His value will never be higher than right now.'],
  up: ['', 'The coach says this lineup can\'t guard anybody.', 'Your stars are asking for more help.'],
  bench: ['', 'Your bench has been losing leads all season.', 'The coach wants a 6th man he trusts in the playoffs.'],
  hard: ['', 'Using certain exceptions this summer (like the full mid-level) put a hard cap on you for the whole season.', 'Every dollar counts under a hard cap, including the minimum guys you sign to fill out the roster.'],
  depth: ['', 'Your starters are playing too many minutes and the coach is worried about injuries.', 'A long playoff run needs ten real players.'],
  cons: ['', 'Your depth is fine, but you have no one to take over a playoff game.', 'Two good players rarely beat one great one in the playoffs.'],
  young: ['', 'Ownership wants a face of the franchise for the next decade.', 'Your scouts like a few young players around the league who could be had.'],
  picks: ['', 'Your picks will land in the 20s anyway, so they are worth more to others than to you.', 'The window is now, and ownership has OK\'d spending future picks.'] };
/* 12/7 Jacob ("I like 1, 2, and 3 of the 5 versions"): versions 4 and 5 of every situation add a twist to the job */
const DTW = { k8: [' and keep your top 8 as good', 'The owner will sign off only if the team doesn\'t get worse.'], pk: [' and come out with an extra pick', 'A rival GM keeps calling, and the front office wants a pick out of today.'],
  n1: [' without trading a 1st', 'Ownership has put your 1st round picks off limits today.'], np: [' without adding payroll', 'The owner won\'t add a dollar to this year\'s payroll.'] };
const dTw = d => { const v = d.v || 0, k = d.kind; if (v < 3) return null;
  if (/^(tax|a1|a2|cut|next)$/.test(k)) return v === 3 ? 'n1' : 'k8'; if (k === 'star') return v === 3 ? 'pk' : 'np'; if (k === 'sell') return v === 3 ? 'k8' : 'np';   /* 12/7 check: trading your star and keeping your top 8 as good almost never works */
  if (k === 'over') return v === 3 ? 'np' : 'n1'; if (k === 'exp') return v === 3 ? 'k8' : 'n1'; if (k === 'picks') return v === 3 ? 'np' : 'k8'; return v === 3 ? 'n1' : 'np' };
const dWhy = d => dTw(d) ? '' : (DWHY[d.kind] || [])[d.v || 0] || '';
const dWing = p => /^(F|G-F|F-G)$/.test(p.pos || '');
/* 12/10 Jacob (Josh Hart wasn't a plus defender): a wing is anyone who plays SG, SF or PF (the NBA lists Hart, Derrick White and Caruso as guards), and plus defense is
   a strong defensive impact number, or a positive one with top defensive skills (shots allowed, forcing turnovers, defensive rebounding, average 75th percentile or better).
   Dailies saved before this keep the old test, so a finished game doesn't change its score */
const D_SK = ['Shot quality allowed', 'Forcing turnovers', 'Defensive rebounding'];
const dStop = (p, df, sv) => { const f = p.dfn ?? -9; if (!sv) return dWing(p) && f >= df; const k = p.skills || {};
  return p.pp !== 'C' && (dWing(p) || /^(SG|SF)$/.test(p.pp || '')) && (f >= df || (f >= 0 && (p.mpg || 0) >= 15 && D_SK.reduce((a, n) => a + (k[n] || 0), 0) / 3 >= .75)) };
/* roster numbers after a set of pool trades: top 8 total, shooters and wing stoppers in the top 8, 2nd best center (cached per set) */
function dMet(d, ix, pool) { const k = ix.slice().sort((a, b) => a - b).join(','), C = (d._mt = d._mt || {}); if (k in C) return C[k];
  let ps = liveRoster(d.team).slice(); ix.forEach(i => { const x = pool[i], o = new Set(x.out); ps = ps.filter(p => !o.has(p.name)).concat(x.get.map(g => mcPl(x.b, g)).filter(Boolean)) });
  ps = ps.filter(p => !p.out && !p.dead).sort((a, b) => ov(b) - ov(a)); const t8 = ps.slice(0, 8), cs = ps.filter(p => /C/.test(p.pos || ''));
  return (C[k] = { t8: t8.reduce((a, p) => a + ov(p), 0), sh: t8.filter(p => ((p.box || {}).tpm || 0) >= (d.sh || 2)).length, c2: cs[1] ? ov(cs[1]) : 0, st: t8.filter(p => dStop(p, d.df || .9, d.sv)).length }) }
const DKIND = {
  tax: { ic: '💸', t: 'Tax trouble', story: (d, T) => `The owner just saw the luxury tax bill. You're ${m1(T.pay - D.tax)} over the tax line, and he wants you under it today, without giving away the team.`, goal: () => `Get under the tax (${m1(D.tax)})` },
  a2: { ic: '⛔', t: 'Apron trap', story: (d, T) => `You're ${m1(apr(T) - D.a2)} over the 2nd apron. Up there you can't combine salaries or send cash, and your future picks start to freeze. Get under it today.`, goal: () => `Get under the 2nd apron (${m1(D.a2)})` },
  cut: { ic: '✂️', t: 'Budget cut', story: (d, T) => `You're ${T.pay > D.tax ? m1(T.pay - D.tax) + ' over' : m1(D.tax - T.pay) + ' under'} the luxury tax line, and one injury signing could put you over it. Ownership wants ${m1(d.amt)} off the payroll today for breathing room. Find the money without selling low.`, goal: d => `Cut ${m1(d.amt)} of payroll` },
  star: { ic: '📣', t: 'Trade request', story: d => `${d.star} just asked for a trade${d.why === 'ring' ? ': at his age he wants to chase a ring, not sit through a rebuild' : d.why === 'role' ? `: he's playing ${d.mpg} minutes a night and wants a bigger role somewhere else` : ', saying he needs a fresh start'}. It leaked, so every team knows you have to move him. Get the best deal you can today.`, goal: d => `Trade ${d.star}` },
  over: { ic: '🧾', t: 'Overpaid contract', story: d => `The owner thinks ${d.star} isn't worth his ${m1(d.sal)} a year (${d.yrs} more season${d.yrs > 1 ? 's' : ''}). Move his contract. Teams usually have to attach a pick to get rid of a deal like this, so that's allowed.`, goal: d => `Move ${d.star}'s contract (a pick can go with him)` },
  sell: { ic: '🔄', t: 'Sell a veteran', story: d => `You're rebuilding. ${d.star} (${d.age}, ${d.o} overall) won't be here when you're good again. Turn him into picks or young players (24 and under) today.`, goal: d => `Trade ${d.star} for picks or young players` },
  a1: { ic: '🚧', t: '1st apron', story: (d, T) => `You're ${m1(apr(T) - D.a1)} over the 1st apron. Up there you can't take back more salary than you send, and you can't sign the good buyout guys. Get under it today.`, goal: () => `Get under the 1st apron (${m1(D.a1)})` },
  hard: { ic: '🧱', t: 'Hard cap squeeze', story: d => `You're hard capped at ${m1(d.cap)} this season, and your weakest starter is ${d.who} at ${d.slot} (${d.low}). Upgrade him without going one dollar over the hard cap.`, goal: d => `Lowest starter to ${d.low + (d.need || 3)}+, under ${m1(d.cap)}` },
  roster: { ic: '🧍', t: 'Full roster', story: () => `A good veteran just got bought out and wants to sign with you, but you're full at 15. Open a roster spot with a trade (two players for one), without waiving anybody.`, goal: () => 'Get to 14 players with no waivers, and keep your top 8 as good' },
  next: { ic: '📅', t: 'Summer plans', story: d => `You already owe ${m1(d.nx)} for next season. Clear ${m1(d.amt)} of it and you'll have about ${m1(D.cap - d.nx + d.amt)} of cap room this summer.`, goal: d => `Cut ${m1(d.amt)} from next season's payroll` },
  depth: { ic: '🧱', t: 'More depth', story: d => `Your top guys are fine, but the end of the rotation is thin: your 8th best player is a ${d.low}. One injury and you're playing guys who shouldn't be out there. Add real rotation depth today.`, goal: d => `Raise your 8th best player to ${d.low + d.need}+` },
  exp: { ic: '⏳', t: 'Expiring contracts', story: d => `You owe ${m1(d.owe)} next season to older players on multi year deals. Ownership wants to get younger without giving away the future: move vets for contracts that expire this season, and get a pick for your trouble. You pay an expiring deal for the rest of this year, then the money is gone.`, goal: d => `Cut ${m1(d.amt)} from next season and get a pick back` },
  young: { ic: '🌱', t: 'Get younger', story: d => `Your core is getting old and there's nobody coming up behind it. Ownership wants a young player who can already play: someone 23 or under who's good enough to crack your top 8 (a ${d.tg}+ overall, better than your current 8th man).`, goal: d => `Trade for a player 23 or under who makes your top 8 (${d.tg}+)` },
  picks: { ic: '🎟️', t: 'Spend your picks', story: d => `You're contending and your future picks won't matter for years. Use a 1st round pick to add a player who makes your top 8 better: a ${d.tg}+ overall.`, goal: d => `Trade a 1st for a ${d.tg}+ player` },
  cons: { ic: '🧩', t: 'Consolidate', story: d => `You have depth but not enough star power. Turn two or more of your players into one ${d.tg}+ overall player today.`, goal: d => `Trade 2+ players for one ${d.tg}+ player` },
  shoot: { ic: '🏹', t: 'Find a shooter', story: d => `Only ${d.n} of your top 8 make${d.n === 1 ? 's' : ''} ${d.sh}+ threes a game, and playoff defenses will pack the paint against you. The coach wants another real shooter in the rotation today.`, goal: d => `Add a top 8 player who makes ${d.sh}+ threes a game` },
  center: { ic: '🗼', t: 'Backup center', story: d => `${d.c1n} can't play 48 minutes, and ${d.c2n ? `behind him your best center is ${d.c2n} (${d.c2})` : 'behind him you have no real center at all'}. You're getting killed in those minutes. Get a real backup big today.`, goal: d => `Get a ${d.tg}+ center to go with ${d.c1n}` },
  stop: { ic: '🛡️', t: 'Get a stopper', story: () => `You're winning, but none of the wings in your top 8 is a real defender. When you see the best teams in May, you need someone who can guard their best scorer. Add one today.`, goal: () => 'Add a top 8 wing with plus defense (🛡️)' },
  bench: { ic: '🪑', t: 'Bench upgrade', story: d => `You're a contender, but your best bench player is ${d.who} (${d.low} overall). Playoff rotations shorten, and the coach wants a real 6th man today without touching the starting five.`, goal: d => `Get a bench player to ${d.low + (d.need || 3)}+` },
  up: { ic: '📈', t: 'Lineup upgrade', story: d => `Your weakest starter is ${d.who} at ${d.slot} (${d.low} overall). The coach wants a better starting five, today, without gutting the bench.`, goal: d => `Get your lowest starter to ${d.low + (d.need || 3)}+` } };
Object.values(DKIND).forEach(K => { const g = K.goal; K.goal = d => g(d) + (dTw(d) ? DTW[dTw(d)][0] : '') });   // version 4 and 5 twists show in the job
// 12/6 Jacob: every daily teaches one CBA rule, explained on the results screen
const DLESSON = {
  tax: ['Luxury tax', `Every $1 of payroll over the tax line (${m1(D.tax || 0)}) costs $1 or more in tax, the rate jumps to $3.50 about $12M over, and teams that pay it year after year start at $3. That's why owners push to get under it, even if it costs a little talent.`],
  a2: ['2nd apron', `Over the 2nd apron (${m1(D.a2 || 0)}) a team can't combine salaries in a trade, can't send cash, and its 1st round pick 7 years out gets frozen. Getting under it opens all of that back up.`],
  cut: ['Salary matching and dead money', 'Over the cap, the salary you take back in a trade has to roughly match what you send. Waived players still count on your books (dead money), so trading salary away is usually cleaner than cutting it.'],
  depth: ['Roster limits and two for one trades', 'Teams can carry 15 standard contracts. Taking back more players than you send uses roster spots, and if a trade puts you over 15 you have to waive someone, and his salary still counts against your cap as dead money. Depth trades are a roster spot puzzle as much as a talent one.'],
  exp: ['Expiring contracts', 'An expiring contract ends this season. Whoever holds it pays the rest of this year, then the money comes off the books and turns into cap room. Contenders like long deals for good players; rebuilders take expirings instead, and ask for a pick to take on this year\'s money.'],
  young: ['Rookie scale contracts', 'First round picks sign rookie scale contracts: set salaries for up to four years, well below what good players earn. When the deal ends, the team can match any offer in restricted free agency. That is why a good young player on a rookie deal is the most valuable contract in a trade.'],
  picks: ['Trading future picks', 'Teams can trade picks up to seven drafts out, but the Stepien rule says a team can never be without a 1st in two straight future drafts. Teams get around it with protections (the pick only moves if it lands outside the top so many) and swaps (the right to trade places with another team).'],
  cons: ['Aggregation', 'Combining two or more contracts to match one bigger salary is called aggregation. It is how teams consolidate depth into a star. Teams over the 2nd apron cannot do it, and a player acquired by trade cannot be combined with other salary for two months.'],
  bench: ['Aggregation', 'A team can combine several contracts to match one bigger salary. That is called aggregation, and it is how contenders turn bench pieces into one better player. Teams over the 2nd apron cannot do it, and a player acquired by trade cannot be combined with other salary for two months.'],
  over: ['Contract value', 'A contract is worth what a player produces minus what he is paid, for every year left. Long deals for older players lose value as they age, which is why teams attach picks to move them, or take back a shorter deal to clear the money sooner.'],
  sell: ['Draft picks and the Stepien rule', 'A team can never be without a 1st round pick in two drafts in a row (the Stepien rule), and picks can carry protections, like top 10 protected, that keep them home if they land high. That is why a rebuilder\'s haul often mixes protected firsts, seconds and pick swaps.'],
  a1: ['1st apron', `Over the 1st apron (${m1(D.a1 || 0)}) a team can't take back more salary than it sends in a trade, can't sign a bought out player who made more than the mid-level exception, and gets a smaller mid-level. Getting under it opens those doors.`],
  hard: ['Hard cap', 'Some moves, like using the full mid-level exception or combining salaries in a trade, hard cap a team at an apron for the rest of the season. A hard capped team can never go over that line, not even to sign a minimum player, so every move has to fit under it.'],
  roster: ['Roster limits', 'In season a team carries at most 15 players on standard deals and at least 14 (13 for up to two weeks at a time). Waiving a player opens a spot, but his salary stays on your books as dead money. A two for one trade opens a spot without that.'],
  next: ['Cap room and expiring contracts', 'Next summer\'s cap room is the cap minus what you already owe for next season. Trading longer contracts for ones that end this season (expiring contracts) clears room. That is why expiring deals have real value at the deadline.'],
  up: ['Salary matching', 'Over the cap, a team has to send out salary close to what it takes in. That is why upgrading a starter usually costs a rotation player\'s contract plus a sweetener, not just a pick.'],
  shoot: ['Trade exceptions', 'When a team sends out more salary than it takes back, it can create a trade exception for the difference. For one year it can use it to take in a player without sending salary back, as long as his salary fits. It can\'t be combined with other contracts, and using one hard caps a team at the 1st apron for the rest of the season.'],
  center: ['Salary matching tiers', 'Over the cap, how much salary you can take back depends on how much you send. Small contracts can bring back about double, middle ones a fixed amount more, and big ones about 125%. The tiers grow with the cap. Teams over the 1st apron can only take back what they send, which is why backup bigs on cheap deals are so valuable.'],
  stop: ['Recently signed players', 'A free agent who signs in the summer can\'t be traded until December 15, or three months after signing if that is later. Some players who re-signed with their own team on a big raise (above 20%, from a team over the cap) have to wait until January 15. That is why the trade market really opens in mid December.'],
  star: ['Trade requests and salary matching', 'A star who wants out loses you leverage, since everyone knows you have to move him. Teams over the cap also have to send back salary close to what they take in, so a star trade usually brings back several contracts, not just picks.'] };
// 12/6 Jacob: "there needs to be a ton" of situations, and practice must never hand you the daily. Candidates now: up to 3 trade
// requests a team (80+ overall), a budget cut for every team not over the tax, tax and apron trouble, and a lineup upgrade for teams with
// a starter under 80. Each one is split for good by a hash of its key: about a third are daily only, the rest practice only.
const dKey = c => `${c.kind}:${c.team}:${c.star || c.who || ''}:${c.v || 0}`;
const dIsDaily = c => hashStr('wr-split-' + dKey(c)) % 3 === 0;
function dailyCands() {
  const out = [];
  E.TEAMS.forEach(t => { const T = D.teams[t]; if (T.roster < 14 || T.roster > Math.max(15, T.ros_max || 15)) return;
    const cont = T.stance === 'Buy' || (T.stance === 'Hold' && T.w >= T.l);   // 12/7 Jacob situational audit: contender jobs only for teams that are actually contending
    if (apr(T) > D.a2 && apr(T) - D.a2 < 20) out.push({ kind: 'a2', team: t });
    else if (apr(T) > D.a1 && apr(T) - D.a1 < 12) out.push({ kind: 'a1', team: t });
    else if (T.pay > D.tax + 1 && T.pay - D.tax < 25) out.push({ kind: 'tax', team: t });
    if (T.hard_cap && T.hard_cap - apr(T) < 10 && T.hard_cap - apr(T) > .5 && cont) { const f = bestFive(liveRoster(t)).st; if (f.length === 5) { const lo = f.reduce((m, p, i) => (p.age || 30) > 23 && !p.dpk && (m < 0 || ov(p) < ov(f[m])) ? i : m, -1); if (lo >= 0 && ov(f[lo]) < 78) out.push({ kind: 'hard', team: t, slot: SLOTS[lo], who: f[lo].name, low: ov(f[lo]), cap: T.hard_cap, need: 2 }) } }
    { const nx = liveRoster(t).reduce((a, p) => a + (p.years > 1 ? (p.next || 0) : 0), 0); if (T.stance !== 'Buy' && nx > D.cap - 25 && nx < D.cap + 5) out.push({ kind: 'next', team: t, nx: Math.round(nx * 10) / 10, amt: [6, 10, 15][hashStr('wr-nx-' + t) % 3] }) }
    if (T.pay <= D.tax + 1 && T.pay > D.tax - 4 && T.stance !== 'Buy') out.push({ kind: 'cut', team: t, amt: [5, 6, 8, 10, 12][hashStr('wr-amt-' + t) % 5] });   // 12/7 Jacob (Bucks, Mavericks way under the tax told to cut): only teams sitting right at the tax line, where a cushion matters
    (E.PL[t] || []).filter(p => !p.dead && !p.out && !(p.elig && p.elig > D.asof) && !p.ntc && ov(p) >= 78 && p.sal >= 10 && (p.age || 0) >= 26 && (p.years || 1) < 4 && !coreOf(t).has(p.name) && T.stance !== 'Buy')   // 12/6 Jacob (Mobley, McDaniels asking out): vets only, not core players, not fresh long deals, not on contenders
     .sort((a, b) => (b.value || 0) - (a.value || 0)).slice(0, 4)
      .forEach(p => out.push({ kind: 'star', team: t, star: p.name, why: T.stance === 'Sell' && (p.age || 0) >= 29 ? 'ring' : (p.mpg || 0) < 28 ? 'role' : 'fresh', mpg: Math.round(p.mpg || 0) }));
    (E.PL[t] || []).filter(p => !p.dead && !p.out && !(p.elig && p.elig > D.asof) && !p.ntc && (p.surplus || 0) < -10 && ov(p) >= 74 && p.sal >= 12 && (p.age || 0) >= 24 && !coreOf(t).has(p.name) && (T.stance !== 'Buy' || T.pay > D.tax))   /* 12/7: a winning team under the tax has no reason to dump a starter */.sort((a, b) => a.surplus - b.surplus).slice(0, 3)
      .forEach(p => out.push({ kind: 'over', team: t, star: p.name, sal: p.sal, yrs: p.years || 1 }));   // 12/6 Jacob: "the owner thinks he's overpaid" 
    // 12/6 Jacob (Nets, Mikel Brown Jr.): rebuilders don't chase a better starting five, and a young player or recent pick is never "the problem"
    const vetLo = f => { let lo = -1; f.forEach((p, i) => { if ((p.age || 30) > 23 && !p.dpk && (lo < 0 || ov(p) < ov(f[lo]))) lo = i }); return lo };
    const f = bestFive(liveRoster(t)).st; if (f.length === 5 && T.stance !== 'Sell') { const lo = vetLo(f);
      if (lo >= 0 && ov(f[lo]) < 80) out.push({ kind: 'up', team: t, slot: SLOTS[lo], who: f[lo].name, low: ov(f[lo]) });
      const lo2 = f.reduce((m, p, i) => i !== lo && (p.age || 30) > 23 && !p.dpk && (m < 0 || ov(p) < ov(f[m])) ? i : m, -1);   // and the next weakest spot, as its own job
      if (lo2 >= 0 && ov(f[lo2]) < 78) out.push({ kind: 'up', team: t, slot: SLOTS[lo2], who: f[lo2].name, low: ov(f[lo2]), alt: 1 }) }
    if (T.stance === 'Sell') (E.PL[t] || []).filter(p => !p.dead && !p.out && !(p.elig && p.elig > D.asof) && !p.ntc && (p.age || 0) >= 27 && ov(p) >= 75 && p.sal >= 5 && !coreOf(t).has(p.name)).sort((a, b) => ov(b) - ov(a)).slice(0, 3)
      .forEach(p => out.push({ kind: 'sell', team: t, star: p.name, age: Math.floor(p.age), o: ov(p) }));
    const bn = bestFive(liveRoster(t)).bench[0]; if (cont && bn && ov(bn) < 80) out.push({ kind: 'bench', team: t, who: bn.name, low: ov(bn), need: 2 });   // contenders: a better 6th man
    { const r8 = liveRoster(t).filter(p => !p.out && !p.dead).map(ov).sort((a, b) => b - a)[7] || 0; if (T.stance !== 'Sell' && r8 && r8 < 77) out.push({ kind: 'depth', team: t, low: r8, need: 2 }) }   // 12/6 Jacob: "you want more depth"
    if (T.stance !== 'Buy') { const vets = liveRoster(t).filter(p => !p.dead && !p.out && !(p.elig && p.elig > D.asof) && !p.ntc && (p.age || 0) >= 28 && (p.years || 1) >= 2 && p.sal >= 8 && !coreOf(t).has(p.name)), owe = vets.reduce((a, p) => a + (p.next || p.sal), 0);
      if (vets.length && owe >= 10) out.push({ kind: 'exp', team: t, owe: Math.round(owe * 10) / 10, amt: Math.min([8, 12, 15][Math.abs(hashStr('wr-exp-' + t)) % 3], Math.floor(owe * .6)) }) }   // 12/6 Jacob: older guys for expirings and picks
    { const R = liveRoster(t).filter(p => !p.out && !p.dead), r8 = R.map(ov).sort((a, b) => b - a)[7] || 0;   // 12/6 Jacob: more kinds of situations
      if (T.stance !== 'Buy' && R.filter(p => (p.age || 30) < 24 && ov(p) >= 74).length < 3) out.push({ kind: 'young', team: t, tg: Math.max(72, r8 + 1) });   // 12/7 Jacob ("76+ seems kind of stupid"): the bar is your own top 8
      if (cont && r8) out.push({ kind: 'picks', team: t, r8, tg: r8 + 4 }) }
    { const R = liveRoster(t).filter(p => !p.out && !p.dead).sort((a, b) => ov(b) - ov(a)), t8 = R.slice(0, 8), r8 = t8[7] ? ov(t8[7]) : 0, C = R.filter(p => /C/.test(p.pos || ''));   // 12/7 Jacob: new job types
      if (T.stance !== 'Sell' && r8) { const n = t8.filter(p => ((p.box || {}).tpm || 0) >= 2).length; if (n <= 2) out.push({ kind: 'shoot', team: t, n, sh: 2, r8 }) }
      if (T.stance !== 'Sell' && C.length && ov(C[0]) >= 76 && (C[1] ? ov(C[1]) : 0) < 75) out.push({ kind: 'center', team: t, c1n: C[0].name, c2n: C[1] ? C[1].name : '', c2: C[1] ? ov(C[1]) : 0, tg: Math.min(ov(C[0]), Math.max(74, (C[1] ? ov(C[1]) : 0) + 3)) });
      if (cont && r8 && !t8.some(p => dStop(p, .9, 1))) out.push({ kind: 'stop', team: t, df: .9, r8 });
      if (T.roster >= 15 && (T.ros_max || 15) <= 15 && T.stance !== 'Sell' && r8) out.push({ kind: 'roster', team: t, r8 }) }
    { const top = liveRoster(t).filter(p => !p.out).map(ov).sort((a, b) => b - a); if (cont && top.length >= 8 && top[7] >= 74) {   // only teams with depth to spare
      const tg = Math.max(78, top[3] + 2); if (tg <= 88) out.push({ kind: 'cons', team: t, low: tg - 3, need: 3, tg }) } }
  });
  const seenP = new Set();   // one situation per player (Ingram was a request, an overpaid contract and a sell job at once)
  // 12/6 Jacob ("tons and tons of variety"): every situation comes in 3 versions with a different reason, a different ask and a
  // different set of teams calling, so the same team and job can show up as 3 different puzzles
  return out.filter(c => !c.star || (seenP.has(c.team + c.star) ? false : (seenP.add(c.team + c.star), true))).flatMap(c => [0, 1, 2, 3, 4].map(v => {
    const x = Object.assign({}, c, { v });
    if (c.kind === 'cut') x.amt = [5, 8, 12, 6, 10][v]; if (c.kind === 'next') x.amt = Math.max(Math.ceil(c.nx - (D.cap - [10, 15, 20, 12, 18][v])), 4); /* enough to open real room: $10M, $15M or $20M under the cap */ if (c.kind === 'exp') x.amt = Math.min([8, 12, 15, 10, 12][v], Math.floor(c.owe * .6));
    return x }));
}
function dStatus(d, T) {
  d = d || G.daily; T = T || D.teams[G.team];
  if (d.kind === 'tax' || d.kind === 'a2' || d.kind === 'a1') { const line = d.kind === 'tax' ? D.tax : d.kind === 'a1' ? D.a1 : D.a2, gap = T.pay + (d.kind === 'tax' ? 0 : xa(D.teams[d.team || G.team])) - line; return { solved: gap < 0, now: gap < 0 ? `${m1(-gap)} under` : `${m1(gap)} over` } }
  if (d.kind === 'cut') { const c = d.pay0 - T.pay; return { solved: c >= d.amt - 1e-6, now: `${m1(Math.max(0, c))} of ${m1(d.amt)} cut` } }
  const here = !!(E.PL[G.team] || []).find(p => !p.dead && p.name === d.star); return { solved: !here, now: here ? 'still on your roster' : 'traded' };
}
// 12/6 Jacob ("make the tax and budget cut situations"): a salary dump. You send a player, the other team sends back less salary
// (or none, into cap room or a trade exception), and you attach your own picks, 2nds first, until they say yes. That is how tax teams
// really get under: it costs assets.
function dumpDeals(me, p, b) {
  const base = { teams: [me, b], sel: {}, dest: {}, cash: {}, tpe: {}, date: D.asof, rep: {}, prot: {}, swap: {} }; base.sel[E.key('p', me + '~' + p.name)] = 1;
  const core = coreOf(b), cheap = (E.PL[b] || []).filter(q => !q.dead && !(q.elig && q.elig > D.asof) && q.sal > 0 && !core.has(q.name)).sort((x, y) => x.sal - y.sal).slice(0, 5);
  const backs = cheap.map(q => [q]).concat([[cheap[0], cheap[1]]].filter(c => c[1]));   /* 12/6 Jacob: a dump still brings a cheaper player back, never nothing */
  const picks = (D.picks[me] || []).filter(q => !q.frozen && !q.stub).sort((x, y) => x.value - y.value), out = [];
  for (const c of backs) { const st = E.clone(base); if (c === 'tpe') st.tpe[b] = 0; else c.forEach(q => { st.sel[E.key('p', b + '~' + q.name)] = 1 });
    let r; try { r = E.evaluate(st) } catch (e) { continue } if (!r[me].legal || !r[b].legal || !(r[me].after < r[me].before - 2)) continue;
    for (const k of picks) { if (E.okFor(r, b)) break; if (Object.keys(st.sel).filter(x => x[0] === 'k').length >= 3) break; st.sel[E.key('k', k.id)] = 1; try { r = E.evaluate(st) } catch (e) { break } if (!r[me].legal || !r[b].legal) break }
    if (r[me].legal && r[b].legal && E.okFor(r, b)) { out.push(st); if (out.length >= 2) break } }
  return out;
}
/* 12/7 Jacob (Shannon 77 for Bronny 66 was on the path to 100): eye test. Sending out a rotation player for a clearly worse one
   (5+ overall lower) with no pick coming back always counts as a loss, whatever the on-court numbers say */
const dDown = s => { const outR = s.outP.filter(q => (q.mpg || 0) >= 12 && !q.out && !q.dead); if (!outR.length || s.pkIn.length) return false;
  const bo = Math.max(...outR.map(ov)), bi = s.inP.length ? Math.max(...s.inP.map(ov)) : 0; return bi <= bo - 5 };
async function dailyPool(d, say) {   // every fair offer for your players that a team would make today
  const me = d.team, T = D.teams[me], ps = liveRoster(me).filter(p => !(p.elig && p.elig > D.asof) && !p.ntc && p.sal > 1 && (p.name === d.star || !(T.stance === 'Sell' && (p.age || 30) <= 25.9)));   // a rebuilder never shops its young players, so don't call around about them
  const pool = [], add = (st0, b, mine) => { const st = E.clone(st0); st.date = D.asof; st.cashTo = {}; let r; try { r = E.evaluate(st) } catch (e) { return }
    if (!legalAll(st, r) || !E.okFor(r, b) || userBlock(st, r)) return;
    const s = r[me].s; if (!s.inP.length && !s.pkIn.length) return;
    if (d.kind === 'center' && s.outP.some(q => q.name === d.c1n)) return;
    if (R15(d) && s.inP.some(q => q.dpk && q.dpk <= 10 && (q.exp || 0) <= 3)) return;   /* 12/15 Jacob: the Bulls would never trade Caleb Wilson (4th pick) for Jarrett Allen. A team's recent top 10 pick is its future and isn't on the table */
    { const c1 = (add.c1 = add.c1 !== undefined ? add.c1 : (liveRoster(me).filter(p => !p.out && !p.dead && /C/.test(p.pos || '')).sort((x, y) => ov(y) - ov(x))[0] || null)); if (c1 && c1.name !== d.star && s.outP.some(q => q.name === c1.name) && !s.inP.some(q => /C/.test(q.pos || '') && ov(q) >= ov(c1) - 3)) return }   /* 12/8 eye test (Okongwu + Gueye for Josh Hart graded A+): never trade away your best big unless a big about as good comes back */   /* 12/7 eye test (Okongwu traded in his own backup center job): the starter stays */
    { const f1 = a => a.filter(e => e.p && e.p.rd === 1).length, hi = a => Math.max(0, ...a.map(ov)); if ((f1(s.pkOut) >= 2 && hi(s.inP) < 82) || (f1(s.pkIn) >= 2 && hi(s.outP) < 82)) return }   /* 12/7 eye test (two Dallas 1sts for Kris Murray, 76): two 1sts only move for an 82+ player */ /* 12/6 Jacob (twice): never trade a guy for nothing. You get a player or a pick back, even in a salary dump; cap space or cash alone doesn't count */ if (s.inP.some(q => q.out || (E.PL[b] || []).some(z => z.name === q.name && (z.out || z.dead || !(z.box && z.box.season === 2027 && z.box.gp > 0))))) return;   /* 12/6 Jacob (Gueye, 0 games): nobody who hasn't played this season */   // 12/6 nightly scan caught Traoré (out to Jan 27): the trade copy has no injury flag, so check the live roster
    // 12/6 Jacob (Trey Murphy for VanVleet): situational realism. A rebuilder takes no 29+ vet on a multi year deal, and selling its star
    // must bring back picks or young players. A partner never gives up one of its starters unless the player it gets is clearly better.
    // And the worst offers stay plausible (no worse than about 0.6 of a 1st for you)
    if (r[me].gain.total < (add.mk ? -1.3 : -0.4) || r[b].gain.total > 0.6) return;   // money jobs: you may pay about a 1st to dump salary, like real tax teams do   // 12/6 Jacob (Quickley for Wolf, Clowney, Mann): no lopsided offers either way
    { const core = (add.c = add.c || coreOf(me)); if (s.outP.some(q => q.name !== d.star && (core.has(q.name) || q.dpk || ((q.age || 30) <= 24.9 && ov(q) >= 75) || (T.stance === 'Sell' && (q.age || 30) <= 25.9)))) return }
    { const bo = Math.max(0, ...s.outP.map(ov)), bi = Math.max(0, ...s.inP.map(ov)); if (!add.mk && bo - bi >= 6 && !s.pkIn.some(e => e.p && e.p.rd === 1)) return }   // 12/6 Jacob (Murray-Boyles for Swain): no 6+ overall drop without a 1st back
      // your own core, and a rebuilder's young players, stay home
    { const yg = s.inP.filter(q => (q.age || 30) <= 24.9 && ov(q) >= 75); if (yg.length && Math.max(0, ...s.outP.map(ov)) < Math.max(...yg.map(ov)) - 2 && !s.pkOut.some(e => e.p && e.p.rd === 1)) return }   /* 12/8 eye test (Gueye, 0 games, for Brice Sensabaugh): teams don't hand you a young 75+ player for much less unless you send a 1st */
    if (T.stance === 'Sell' && s.inP.some(q => (q.age || 0) >= 29 && (q.years || 1) >= 2)) return;
    if (T.stance === 'Sell' && (d.kind === 'star' || d.kind === 'sell') && !s.pkIn.length && !s.inP.some(q => (q.age || 30) <= 24.9)) return;
    if (R13(d) && !add.mk && (T.stance === 'Buy' || (T.stance === 'Hold' && T.w >= T.l))) { const f0 = (add.f0 = add.f0 || new Set(bestFive(liveRoster(me)).st.map(p => p.name))), got0 = Math.max(0, ...s.inP.map(ov)); if (s.outP.some(p => p.name !== d.star && f0.has(p.name) && ov(p) > got0)) return }   /* 12/13 Jacob (Heat sending Davion Mitchell, 81, for Reed Sheppard, 79, and a 66): a team that's winning never sends out a starter for a worse player, whatever the contracts say. Money jobs and goal players aside */
    for (const t of st.teams) { if (t === me) continue; const so = r[t].s, five = (add.f = add.f || {})[t] || (add.f[t] = new Set(bestFive(liveRoster(t)).st.map(p => p.name))), got = Math.max(0, ...so.inP.map(ov));
      if (so.outP.some(p => five.has(p.name) && ov(p) > got - (d.kind === 'cons' && so.inP.length >= 2 ? -5 : 2))) return }   // a 2 for 1 gives them depth back, so a starter can go for a bit less   // 12/6 Jacob: every team gets something, you included; nobody out long term comes to you
    mine.push({ b, gin: !d.sv ? null : s.inP.map(q => q.name).concat(s.pkIn.map(e => 'pk' + ((e.p && e.p.id) || e.k || e.label))), pki: s.pkIn.length, p1: s.pkOut.some(e => e.p && e.p.rd === 1), ym: Math.max(0, ...s.inP.filter(q => (q.age || 30) < 24).map(ov)), im: Math.max(0, ...s.inP.map(ov)), om: Math.max(0, ...s.outP.map(ov)), v: dDown(s) ? Math.min(r[me].gain.total, -0.15) : r[me].gain.total, out: s.outP.map(q => q.name), pk: s.pkOut.map(e => (e.p && e.p.id) || e.k || e.label), nxt: Math.round((r[me].nxt || 0) * 100) / 100, yng: s.pkIn.length > 0 || s.inP.some(q => (q.age || 30) <= 24.9),
      parts: r[me].gain.parts.filter(x => Math.abs(x[1]) >= .01).map(x => [x[0], Math.round(x[1] * 100) / 100, x[2]]), xa: r[me].xa || 0, cb: [Math.round(r[me].before * 10) / 10, Math.round(r[me].after * 10) / 10, Math.round(s.out * 10) / 10, Math.round(s.inc * 10) / 10, s.outP.length], dPay: r[me].after - T.pay, ros: r[me].ros - T.roster, text: describeTrade(st, r),
      give: s.outP.map(q => `${q.name} (${ov(q)})`).concat(s.pkOut.map(e => shortPick(e.label.split(' ·')[0]))), get: s.inP.map(q => `${q.name} (${ov(q)})`).concat(s.pkIn.map(e => shortPick(e.label.split(' ·')[0]))) }) };
  add.mk = d.kind === 'tax' || d.kind === 'cut' || d.kind === 'a1' || d.kind === 'a2' || d.kind === 'over';
  const tgt = p => d.kind === 'young' ? (p.age || 30) < 24 && ov(p) >= 72 && !(p.dpk && p.dpk <= 10) : d.kind === 'picks' ? ov(p) >= d.r8 + 2 && ov(p) <= d.r8 + 10 && p.sal <= 30
    : d.kind === 'shoot' ? ((p.box || {}).tpm || 0) >= d.sh && ov(p) >= d.r8 - 1 && ov(p) <= d.r8 + 10 && p.sal <= 35 : d.kind === 'center' ? /C/.test(p.pos || '') && ov(p) >= d.tg && ov(p) <= d.tg + 8 && p.sal <= 35
    : d.kind === 'stop' ? dStop(p, d.df, d.sv) && ov(p) >= d.r8 - 1 && p.sal <= 35 : d.kind === 'roster' ? ov(p) >= d.r8 && ov(p) <= d.r8 + 8 && p.sal <= 25
    : ov(p) >= d.low + 3 && ov(p) <= d.low + 10 && p.sal <= 35;
  if (/^(up|bench|cons|depth|young|picks|shoot|center|stop|roster)$/.test(d.kind)) {   // 12/6: upgrade jobs shop FOR players 3 to 10 overall better than your weak spot, from teams that would move them
    const rnd = rngf(hashStr('wr-tg-' + me + d.kind)), tg = shuf(E.TEAMS.filter(t => t !== me).flatMap(t => (E.PL[t] || []).filter(p => !p.dead && !p.out && !(p.elig && p.elig > D.asof) && !p.ntc && !coreOf(t).has(p.name) && tgt(p))), rnd).slice(0, 22);   // 12/7 Jacob (500 situations): a deeper market
    for (const p of tg) { if (say) say(`asking about ${p.name}…`); await new Promise(r => setTimeout(r, 0)); const mine = [];
      let ds = []; try { ds = E.findDeals(me, p, true, false, 4) } catch (e) { } ds.forEach(x => add(x.st, p.team, mine)); mine.sort((a, b) => b.v - a.v); pool.push(...mine.slice(0, 4)) }
  }
  /* 12/7 (Lakers roster job: 60 offers but only 5 different players in them): skip calls about players these puzzles never trade (core, recent picks, young 75+) */
  const psx = ps.filter(q => q.name === d.star || !(coreOf(me).has(q.name) || q.dpk || ((q.age || 30) <= 24.9 && ov(q) >= 75)));
  const pick = d.kind === 'star' || d.kind === 'sell' || d.kind === 'over' ? psx.filter(p => p.name === d.star).concat(psx.filter(p => p.name !== d.star).sort((a, b) => b.sal - a.sal).slice(0, 9)) : d.kind === 'exp' ? psx.filter(p => (p.age || 0) >= 28 && (p.years || 1) >= 2).sort((a, b) => b.sal - a.sal).concat(psx.filter(p => !((p.age || 0) >= 28 && (p.years || 1) >= 2)).sort((a, b) => b.sal - a.sal)).slice(0, 10) : psx.sort((a, b) => b.sal - a.sal).slice(0, /^(up|bench|cons|depth|shoot|center|stop|roster)$/.test(d.kind) ? 7 : 10);
  { const have = new Set(pick.map(p => p.name)); psx.slice().sort((a, b) => a.sal - b.sal).filter(p => !have.has(p.name) && !coreOf(me).has(p.name)).slice(0, 6).forEach(p => pick.push(p)) }   // 12/6: small deals for your cheapest bench guys, so round 3 still has 3 real options
  for (const p of pick) {
    if (say) say(`calling around about ${p.name}…`); await new Promise(r => setTimeout(r, 0));
    const mine = [];
    if (add.mk && (d.kind !== 'over' || p.name === d.star)) for (const b of shuf(E.TEAMS.filter(t => t !== me), rngf(hashStr('wr-dm-' + (d.seed || '') + p.name))).slice(0, 14)) dumpDeals(me, p, b).forEach(st => add(st, b, mine));   // 12/6 Jacob: real salary dumps
    const tr = rngf(hashStr('wr-tm-' + (d.seed || d.id || '') + p.name));   // 12/6: 14 seeded teams per player, not all 29 (3x faster loads, more variety)
    for (const b of shuf(E.TEAMS.filter(t => t !== me), tr).slice(0, p.name === d.star ? 29 : 24)) { let ds = []; try { ds = E.findDeals(b, p, true, true) } catch (e) { } for (const x of ds) add(x.st, b, mine) }
    mine.sort((a, b) => b.v - a.v); const keep = mine.slice(0, 11); mine.slice().sort((a, b) => a.dPay - b.dPay).slice(0, 4).forEach(x => { if (!keep.includes(x)) keep.push(x) });
    pool.push(...keep);
  }
  return pool;
}
function lineScore(d, T, ix, pool) {   // a set of trades from the pool, plus minimum signings if they leave you short: null if it can't work
  let v = 0, pay = T.pay, ros = T.roster, nx = 0, pki = 0; const out = new Set();
  const tms = new Set(); for (const i of ix) { const x = pool[i]; if (x.out.some(n => out.has(n)) || (x.pk || []).some(k => out.has('pk:' + k)) || (x.gin || []).some(k => out.has('in:' + k))) return null; (x.gin || []).forEach(k => out.add('in:' + k)); /* 12/10: nor can you get the same player or pick twice (the Mavericks got Josh Hart in two trades) */ /* 12/6 Jacob (3 options every round): same partner twice is allowed, mcNode just prefers new ones */ x.out.forEach(n => out.add(n)); (x.pk || []).forEach(k => out.add('pk:' + k));   // 12/6: a pick can't be traded twice either
     tms.add(x.b); v += x.v; pay += x.dPay; ros += x.ros; nx += x.nxt || 0; pki += x.pki || 0 }
  const ros0 = ros;
  const fill = Math.max(0, 14 - ros), mx = Math.max(15, T.ros_max || 15), cut = Math.max(0, ros - mx), wc = lineScore.wc || [];
  if (ix.length > DMAX || cut > wc.length) return null; for (let i = 0; i < cut; i++) v += wc[i];   // over the max: waive the cheapest guys (their pay stays on the cap)
  pay += fill * minHit(); if (T.hard_cap && pay + xa(T) > T.hard_cap + 1e-9) return null;
  let low = null; if (d.kind === 'up' || d.kind === 'bench' || d.kind === 'hard' || d.kind === 'depth') { const k = ix.slice().sort((a, b) => a - b).join(','), C = (d._lc = d._lc || {}); if (!(k in C)) { let ps = liveRoster(d.team).slice();
      ix.forEach(i => { const x = pool[i], o = new Set(x.out); ps = ps.filter(p => !o.has(p.name)).concat(x.get.map(g => mcPl(x.b, g)).filter(Boolean)) }); const B = d.kind === 'depth' ? null : bestFive(ps), f = B && B.st; C[k] = d.kind === 'depth' ? (ps.filter(p => !p.out && !p.dead).map(ov).sort((a, b) => b - a)[7] || 0) : d.kind === 'bench' ? (B.bench[0] ? ov(B.bench[0]) : 0) : f.length === 5 ? Math.min(...f.map(ov)) : 0 } low = C[k] }
  const st = d.kind === 'up' || d.kind === 'bench' || d.kind === 'hard' || d.kind === 'depth' ? { solved: low >= d.low + (d.need || 3) } : d.kind === 'exp' ? { solved: -nx >= d.amt - 1e-6 && pki > 0 } : d.kind === 'roster' ? { solved: ros0 <= 14 && cut === 0 } : d.kind === 'next' ? { solved: -nx >= d.amt - 1e-6 } : dStatus(d, { pay, roster: ros }), solved = d.kind === 'star' ? ix.some(i => pool[i].out.includes(d.star)) : d.kind === 'sell' ? ix.some(i => pool[i].out.includes(d.star) && pool[i].yng) : d.kind === 'over' ? ix.some(i => pool[i].out.includes(d.star) && pool[i].v >= -.9) : d.kind === 'cons' ? ix.some(i => pool[i].out.length >= 2 && (pool[i].im || 0) >= d.tg && (!R13(d) || (pool[i].om ?? 0) < d.tg)) : d.kind === 'young' ? ix.some(i => (pool[i].ym || 0) >= d.tg) : d.kind === 'picks' ? ix.some(i => pool[i].p1 && (pool[i].im || 0) >= d.tg) : st.solved;
  let ok = solved, m = null, d8 = null; const tw = dTw(d);   // 12/7 Jacob: new job types and the version 4 and 5 twists
  if (tw === 'k8' || /^(shoot|center|stop|roster)$/.test(d.kind)) { m = dMet(d, ix, pool); const m0 = dMet(d, [], pool); d8 = m.t8 - m0.t8;
    if (d.kind === 'shoot') ok = m.sh > m0.sh; else if (d.kind === 'center') ok = m.c2 >= d.tg; else if (d.kind === 'stop') ok = m.st > m0.st; else if (d.kind === 'roster') ok = ros0 <= 14 && cut === 0 && d8 >= 0 }
  let npk = 0, n1 = false; for (const i of ix) { npk += (pool[i].pki || 0) - (pool[i].pk || []).length; if (pool[i].p1) n1 = true }
  if (ok && tw) ok = tw === 'k8' ? d8 >= 0 : tw === 'pk' ? npk >= 1 : tw === 'n1' ? !n1 : pay <= (d.pay0 ?? T.pay) + .05;
  return { v, solved: ok, fill, cut, pay, ros: ros + fill - cut, ros0, nx, low, pki, npk, n1, d8, sh: m && m.sh, c2: m && m.c2, st: m && m.st, score: dScore(v, ok, dProg(d, { pay, low, solved: ok, ros0, nx, pki })) };
}
function bestLine(d, T, pool) {
  let best = { score: dScore(0, false), ix: [], v: 0, solved: false, fill: 0 }; const n = pool.length;
  const tryL = ix => { const r = lineScore(d, T, ix, pool); if (r && (r.score > best.score || r.score === best.score && r.v > best.v)) best = Object.assign(r, { ix: ix.slice() }) };
  for (let i = 0; i < n; i++) { tryL([i]); for (let j = i + 1; j < n; j++) { tryL([i, j]); for (let k = j + 1; k < n; k++) tryL([i, j, k]) } }
  return best;
}
function botField(d, T, pool, rnd) {   // 400 simulated GMs: some stand pat, most try 1 to 3 offers, a few chase the best value
  const out = [], n = pool.length;
  for (let b = 0; b < 400; b++) {
    const r = rnd(); if (r < .1 || !n) { out.push([0, 0, 0]); continue }
    const want = 1 + Math.floor(rnd() * 3), sharp = r > .75, ix = [];
    const order = sharp ? pool.map((x, i) => [i, x.v + rnd() * .4]).sort((a, c) => c[1] - a[1]).map(x => x[0]) : shuf(pool.map((x, i) => i), rnd);
    for (const i of order) { if (ix.length >= want) break; const t = ix.concat([i]); if (lineScore(d, T, t, pool)) ix.push(i) }
    const s = lineScore(d, T, ix, pool); out.push(s ? [Math.round(s.v * 1000) / 1000, s.solved ? 1 : 0, sharp ? 1 : 0] : [0, 0, sharp ? 1 : 0]);
  }
  return out;
}
// 12/6 Jacob ("more situations, situationally accurate"): the owner's ask is set from what the market really offers today. A one trade
// fix has to exist, so the target is the base ask or a bit under the best single deal, whichever is smaller. Too small to matter = skip.
function dTune(d, T, pool) {
  const one0 = pool.map((x, i) => [x, lineScore(d, T, [i], pool), i]).filter(a => a[1]);
  // 12/6: two trades together count too (real GMs often fix it in two moves); pairs among the 25 singles that help most
  const top = one0.slice().sort((a, b) => dProg(d, b[1]) - dProg(d, a[1]) || b[1].v - a[1].v).slice(0, 25), two = [];
  if (/^(cut|next|exp|up|bench|depth|hard|shoot|center|stop|roster)$/.test(d.kind)) for (let a = 0; a < top.length; a++) for (let b = a + 1; b < top.length; b++) { const r = lineScore(d, T, [top[a][2], top[b][2]], pool); if (r) two.push([{ out: top[a][0].out.concat(top[b][0].out), im: Math.max(top[a][0].im || 0, top[b][0].im || 0), ym: Math.max(top[a][0].ym || 0, top[b][0].ym || 0), p1: top[a][0].p1 || top[b][0].p1 }, r]) }
  const one = /^(cut|next|exp|up|bench|depth|hard|shoot|center|stop|roster)$/.test(d.kind) ? one0.concat(two) : one0, mx = f => Math.max(-1e9, ...one.map(f));
  if (/^(shoot|center|stop|roster)$/.test(d.kind)) return one.some(([x, r]) => r.solved);   // 12/7: a one or two trade fix has to exist
  if (d.kind === 'cut') { const b = mx(([x, r]) => d.pay0 - r.pay); if (b < 3) return false; d.amt = Math.max(3, Math.min(d.amt, Math.floor(b * .9))); return true }
  if (d.kind === 'next') { const b = mx(([x, r]) => -r.nx); return b >= d.amt }   // the ask is what it takes to open real room: no discount
  if (d.kind === 'exp') { const b = mx(([x, r]) => r.pki > 0 ? -r.nx : -1); if (b < 4) return false; d.amt = Math.max(4, Math.min(d.amt, Math.floor(b * .9))); return true }
  if (d.kind === 'up' || d.kind === 'bench' || d.kind === 'depth' || d.kind === 'hard') { const g = mx(([x, r]) => (r.low || 0) - d.low); if (g < 2) return false; d.need = Math.min(d.need || 3, g); return true }
  if (d.kind === 'cons') { const b = mx(([x]) => x.out.length >= 2 && (!R13(d) || (x.om ?? 0) < (x.im || 0)) ? x.im || 0 : 0); if (b < Math.max(78, d.low + 1)) return false; d.tg = Math.min(d.tg, b); return true }
  if (d.kind === 'young') { const b = mx(([x]) => x.ym || 0); if (b < 72) return false; d.tg = Math.min(d.tg, b); return true }
  if (d.kind === 'picks') { const b = mx(([x]) => x.p1 ? x.im || 0 : 0); if (b < d.r8 + 2) return false; d.tg = Math.min(d.tg, b); return true }
  return true;
}
/* 12/7 Jacob (Evans for Conwell, worth 0.00, sat on the path to 100): a trade has to earn its spot. Each trade costs a little
   when picking the path to 100, so Stay put beats a deal that adds about nothing */
const dKeep = l => l.v - .03 * l.path.filter(i => i >= 0).length;
/* 12/7 Jacob: the path to 100 can stay put once at most. Stay put is always an option, but the right answer is never two of them */
const R13 = d => !!(d && (d.prac || d.id >= 9));   // 12/13 Jacob's three fixes start with daily #9 (and practice), so daily #8 that people already played stays the same
const R15 = d => !!(d && (d.prac || d.id >= 11));   // starts with daily #11 (Dec 16), so today's Cavs daily stays as people played it   // 12/15 Jacob (Bulls giving Caleb Wilson, the 4th pick, for Jarrett Allen; Meleek Thomas for Ryan Conwell coming back after Stay put)
const R14 = d => !!(d && (d.prac || d.id >= 9));   // 12/14 Jacob: every pathway must still be able to finish the job, every situation, today's daily (#9) included
/* doable: can the job still be finished from these picks with k more trades? (12/14 Jacob, Mavericks depth job with no payroll: every option in
   every round added payroll, so the job was impossible). Searches the pool, best leads first, and remembers answers */
function mcCand(d, T, pool, ix) { const used = new Set(ix.map(i => pool[i].b)); const C = (d._cc = d._cc || {}), key = ix.slice().sort((a, b) => a - b).join(',');
  if (C[key]) return C[key]; const cur = lineScore(d, T, ix, pool) || {}, p0 = dProg(d, cur), out = [];
  pool.forEach((x, i) => { if (ix.includes(i) || used.has(x.b) || ix.some(j => mcOverlap(pool[j], x))) return; const r = lineScore(d, T, ix.concat([i]), pool); if (r && r.cut <= 2 && r.fill <= 2) out.push({ i, r, pr: dProg(d, r) - p0, dp: r.pay - (cur.pay ?? 0) }) });
  out.sort((a, b) => (b.r.solved - a.r.solved) || (b.pr - a.pr) || (a.dp - b.dp)); return (C[key] = out) }
function mcDoable(d, T, pool, ix, k) { const D2 = (d._dd = d._dd || {}), key = ix.slice().sort((a, b) => a - b).join(',') + '|' + k; if (key in D2) return D2[key];
  const cur = lineScore(d, T, ix, pool); let ok = !!(cur && cur.solved);
  if (!ok && k === 1) { const used = new Set(ix.map(i => pool[i].b)); ok = pool.some((x, i) => { if (ix.includes(i) || used.has(x.b) || ix.some(j => mcOverlap(pool[j], x))) return false; const r = lineScore(d, T, ix.concat([i]), pool); return !!(r && r.solved && r.cut <= 2 && r.fill <= 2) }) }
  else if (!ok && k > 0) { const c = mcCand(d, T, pool, ix); ok = c.slice(0, k === 2 ? 30 : 15).some(o => mcDoable(d, T, pool, ix.concat([o.i]), k - 1)) }
  return (D2[key] = ok) }
// every round of the tree, after any picks (Stay put included), still offers a way to finish the job
function mcAllDoable(d, T, pool, tree) { return Object.keys(tree).every(k => { const path = k === '' ? [] : k.split(',').map(Number), left = DMAX - path.length, ix = mcIx(path);
  const cur = lineScore(d, T, ix, pool); if (cur && cur.solved) return true; return tree[k].some(i => mcDoable(d, T, pool, ix.concat([i]), left - 1)) }) }
const dStay2 = l => l.path.filter(i => i < 0).length > 1 ? 1 : 0;
async function pickDaily(tries, id, rnd, say, prac = PRACTICE) {   // the first situation our search can fix well; sets G and T0 to it
  for (const c of tries) {
    const T = D.teams[c.team], d = Object.assign({ id, day: localDay(), pay0: T.pay, prac, sv: prac || id >= 6 ? 1 : 0 }, c); if (c.kind === 'cut' && !d.amt) d.amt = [8, 10, 12, 15][Math.floor(rnd() * 4)];
    G = { team: c.team, began: D.asof, date: D.asof, seed: 'daily' + id, events: [], offers: [], results: {}, done: false, daily: d }; T0 = JSON.parse(JSON.stringify(T));
    say(`${NM[c.team]}: checking the market…`);
    lineScore.wc = liveRoster(c.team).map(p => moveVal({ mine: { sur: waiveInfo(p).sur, pkv: 0, mon: 0 } })).sort((a, b) => b - a);
    d.seed = prac ? 'p' + dKey(c) : 'd' + id + c.team + c.kind + (c.v || 0);   // set before the market search. Practice seeds are fixed per situation, so the nightly check tests exactly what players get
    const pool = await dailyPool(d, s => say(`${NM[c.team]}: ${s}`));
    d.wc = lineScore.wc;
    if (!dTune(d, T, pool)) { const W = (pickDaily.why = pickDaily.why || {}); W.tune = (W.tune || 0) + 1; W['t_' + c.kind] = (W['t_' + c.kind] || 0) + 1; continue }
    const { tree, leaves } = mcTree(d, T, pool), sol = leaves.filter(l => l.solved).sort((a, b) => (dStay2(a) - dStay2(b)) || dKeep(b) - dKeep(a));
    const W = (pickDaily.why = pickDaily.why || {}); if (!sol.length || dScore(sol[0].v, true) < ({ tax: 0, cut: 0, a1: 0, a2: 0, over: 0 }[c.kind] ?? 60)) {   /* salary dumps always cost something; grades are relative anyway */ W[sol.length ? 'low' : 'nosol'] = (W[sol.length ? 'low' : 'nosol'] || 0) + 1; if (!sol.length) W['ns_' + c.kind] = (W['ns_' + c.kind] || 0) + 1; continue }
    if (R14(d) && !mcAllDoable(d, T, pool, tree)) { W.dead = (W.dead || 0) + 1; continue }   // 12/14 Jacob: no dead ends
    if (dStay2(sol[0])) { W.stay2 = (W.stay2 || 0) + 1; continue }   // 12/7 Jacob: stay put is for when everything sucks, never twice on the path to 100
    if (d.sv && mcMiss(tree, sol[0].path).length) { W.order = (W.order || 0) + 1; continue }   // 12/10 Jacob: if any order of the path to 100 can't be played, use another situation
    if (Object.values(tree).some(v => v.length < MC_N)) { W.short = (W.short || 0) + 1; Object.entries(tree).forEach(([k, v]) => { if (v.length < MC_N) { const r = 'r' + (k === '' ? 1 : k.split(',').length + 1); W[r] = (W[r] || 0) + 1 } }); continue }   // 12/6 Jacob: every round shows 3 trades plus Stay put, or we pick another situation
    d.pool = pool; d.picks = []; d.mc = { tree, leaves, vb: sol[0].v, best: sol[0].path };
    d.field = mcBots(d, T, pool, tree, rngf(hashStr('wr-bots-' + id))); return d;
  }
  return null;
}
// 12/6 Jacob: the 10:30 job builds and checks every situation (prebuild.py runs this page in hidden Chrome) and ships prebuilt.json.
// Practice only picks from situations that passed today, and the daily starts with the one the check already built. Old file = ignored.
let PB = null;
let DUSED = {};   // 12/7 Jacob: "the daily should definitely never repeat". team:job pairs already used as a daily, from daily_used.json (prebuild.py keeps it)
async function pbLoad() { if (PB !== null) return PB; try { DUSED = (await (await fetch('daily_used.json', { cache: 'no-store' })).json()) || {} } catch (e) { DUSED = {} } try { const j = await (await fetch('prebuilt.json', { cache: 'no-store' })).json(); PB = j && j.asof === D.asof ? j : false } catch (e) { PB = false } return PB }
function pbCheck(d) {   // the accuracy scan for one built situation: every name real and on the right team, nobody hurt coming in, every round full, clean text
  const T = D.teams[d.team], txt = DKIND[d.kind].story(d, Object.assign({}, T, { pay: d.pay0 })) + ' ' + DKIND[d.kind].goal(d);
  if (/NaN|undefined|null|Infinity/.test(txt)) return 'bad text';
  if (Object.values(d.mc.tree).some(v => v.length < MC_N)) return 'short round';
  for (const [k, opts] of Object.entries(d.mc.tree)) { const used = new Set(mcIx(k === '' ? [] : k.split(',').map(Number)).flatMap(j => d.pool[j].out.concat((d.pool[j].pk || []).map(q => 'pk:' + q))));
    if (opts.some(i => d.pool[i].out.some(n => used.has(n)) || (d.pool[i].pk || []).some(q => used.has('pk:' + q)))) return 'same player or pick in two trades' }
  if (d.star && !liveRoster(d.team).some(p => p.name === d.star)) return 'goal player gone';
  for (const x of d.pool) {
    for (const g of x.give) if (/ \(\d+\)$/.test(g) && !liveRoster(d.team).some(q => g.startsWith(q.name + ' ('))) return 'player not on your team';
    for (const g of x.get) if (/ \(\d+\)$/.test(g)) { const p = mcPl(x.b, g); if (!p) return 'player not on their team'; if (p.out || p.dead) return 'hurt or waived player coming in' } }
  return null }
async function prebuildRun() {
  try { DUSED = (await (await fetch('daily_used.json', { cache: 'no-store' })).json()) || {} } catch (e) { DUSED = {} }   // 12/7: dailies that already went out stay fixed
  const out = { asof: D.asof, ran: new Date().toISOString(), ok: [], kinds: {}, fail: {}, errors: [] }, all = dailyCands(), [sh, nsh] = ((/[?&]shard=(\d+)-(\d+)/.exec(location.search) || [0, 0, 1]).slice(1).map(Number)), P = all.filter(c => !dIsDaily(c)).filter((c, i) => i % nsh === sh);   // 12/26: split across browsers
  out.total = all.length; out.practice = P.length; pickDaily.why = {};
  for (const c of P) { const g0 = G, t0 = T0; let d = null;
    try { d = await pickDaily([c], 0, rngf(1), () => { }, true) } catch (e) { out.errors.push(dKey(c) + ': ' + String(e.message).slice(0, 80)) } finally { G = g0; T0 = t0 }
    if (!d) continue; const bad = pbCheck(d); if (bad) { out.fail[bad] = (out.fail[bad] || 0) + 1; continue }
    out.ok.push(dKey(c)); out.kinds[c.kind] = (out.kinds[c.kind] || 0) + 1 }
  out.why = pickDaily.why;
  out.days = []; const id0 = dailyId(), nDays = 0;   // 12/26: the daily is One More now, so only practice situations are built
  for (let id = id0; id < id0 + nDays; id++) { let { tries, rnd } = dailyTries(id), dd = null, chk = 'none built';
    const used = new Set(out.days.map(x => x.key)), recent = out.days.slice(-3).map(x => x.team); const lastK = out.days.length ? out.days[out.days.length - 1].kind : null; tries = tries.filter(c => !used.has(dKey(c)) && !recent.includes(c.team) && c.kind !== lastK);   /* no repeats: a new situation and a new team each day */
    for (let a = 0; a < 6 && tries.length; a++) { const g0 = G, t0 = T0; try { dd = await pickDaily(tries, id, rnd, () => { }, false) } catch (e) { out.errors.push('daily ' + id + ': ' + e.message); dd = null } finally { G = g0; T0 = t0 }
      if (!dd) break; chk = pbCheck(dd) || 'ok'; if (chk === 'ok') break; const k = dKey(dd); tries = tries.filter(c => dKey(c) !== k); dd = null; rnd = rngf(hashStr('wr-daily-' + id + '-' + a)) }
    out.days.push(dd ? { id, key: dKey(dd), kind: dd.kind, team: dd.team, check: 'ok' } : { id, key: null, check: chk }) }
  out.daily = out.days[0] || null;
  try { await fetch('/prebuild-result', { method: 'POST', body: JSON.stringify(out) }) } catch (e) { }
  document.body.innerHTML = '<pre id="pb">' + esc(JSON.stringify(out)) + '</pre>' }
function dailyTries(id) { const rnd = rngf(hashStr('wr-daily-' + id)), all = dailyCands();
  if (!PRACTICE) {   // the daily walks a fixed shuffled order of the daily-only set, so nothing repeats until the whole set has been used
    const L = shuf(all.filter(c => dIsDaily(c) && !(DUSED[c.team + ':' + c.kind] && DUSED[c.team + ':' + c.kind] !== id)).sort((a, b) => dKey(a) < dKey(b) ? -1 : 1), rngf(hashStr('wr-rot'))), n = L.length || 1;   // never a team and job that was already a daily
    // 12/6 Jacob: every type of situation about equally often, then a team, with lots of variety. Kinds rotate in a fixed order,
    // and each kind walks its own shuffled list, so nothing repeats until that kind's list runs out
    const KS = shuf([...new Set(L.map(c => c.kind))].sort(), rngf(hashStr('wr-kindrot'))), nk = KS.length || 1;
    const pk = PB && (PB.days || [PB.daily]).find(x => x && x.id === id && x.key), fk = DUSED['key:' + id] || (pk && pk.key), pre = fk ? all.filter(c => dKey(c) === fk) : [];   // a daily that already went out stays the same situation   // today's daily, already built and checked
    return { tries: pre.concat(KS.map((_, k) => KS[(id + k) % nk]).flatMap(k => { const Lk = L.filter(c => c.kind === k); return [0, 1, 2].map(j => Lk[(Math.floor(id / nk) * 7 + j) % Lk.length]) }).filter(Boolean)).slice(0, 40), rnd } }
  let seen = []; try { seen = JSON.parse(localStorage.getItem('dsco-gm-pseen') || '[]') } catch (e) { }
  let P = all.filter(c => !dIsDaily(c)); if (PB && PB.ok && PB.ok.length >= 20) { const okS = new Set(PB.ok); P = P.filter(c => okS.has(dKey(c))) }   // only situations that passed today's check
  const fresh = P.filter(c => !seen.includes(dKey(c)));
  if (fresh.length < 3) { seen = []; try { localStorage.setItem('dsco-gm-pseen', '[]') } catch (e) { } } else P = fresh;   // seen them all: start over
  { const recent = new Set(seen.slice(-4).map(k => String(k).split(':')[1])), P2 = P.filter(c => !recent.has(c.team)); if (P2.length >= 10) P = P2 }   // 12/7 Jacob (Mavericks 3 of 4 spins): not the same team as your last 4 practices
  if (PRACTICE) { const TS = shuf([...new Set(P.map(c => c.team))], rnd);   // 12/7 Jacob (5 of 7 practices were the Mavericks): each team equally likely, then a random job for it
    return { tries: TS.flatMap(tm => shuf(P.filter(c => c.team === tm), rnd).slice(0, 2)).slice(0, 40), rnd } }
  const KS = shuf([...new Set(P.map(c => c.kind))], rnd);   // 12/6 Jacob: each type about equally likely, then a random team for it
  return { tries: KS.flatMap(k => shuf(P.filter(c => c.kind === k), rnd).slice(0, 3)).slice(0, 40), rnd } }
async function dailyLab(id) { const g0 = G, t0 = T0; try { const { tries, rnd } = dailyTries(id); return await pickDaily(tries, id, rnd, () => { }) } finally { G = g0; T0 = t0 } }   // test hook: build a situation without starting it
async function startDaily(id) {
  $('#gm').innerHTML = `<div class="gx"><section class="gx-card gx-dload"><h2>${PRACTICE ? '🎲 War Room practice' : `📅 War Room Daily #${id}`}</h2><p id="gm-dl">Setting up ${PRACTICE ? 'a random' : 'today\'s'} situation…</p></section></div>`;
  const say = s => { const e = $('#gm-dl'); if (e) e.textContent = s };
  await pbLoad(); const { tries, rnd } = dailyTries(id);
  const pickD = await pickDaily(tries, id, rnd, say);
  if (!pickD) { $('#gm').innerHTML = `<div class="gx"><section class="gx-card"><p>No daily today: nothing in the market can fix any of today's situations. Try a Deadline Run instead.</p><a class="gx-btn pri" href="play">🏀 Deadline Run</a></section></div>`; return }
  let locked = false;
  try { const txt = await (await fetch('trade_data.js', { cache: 'no-store' })).text(); localStorage.setItem(SNAP, txt.slice(txt.indexOf('=') + 1).trim().replace(/;$/, '')); locked = true } catch (e) { }
  if (PRACTICE) try { const sn = JSON.parse(localStorage.getItem('dsco-gm-pseen') || '[]'); sn.push(dKey(pickD)); localStorage.setItem('dsco-gm-pseen', JSON.stringify(sn.slice(-500))) } catch (e) { }
  G.locked = locked; save(); location.reload();
}
// ---------- 12/6 multiple choice daily (Jacob + friends: "make the daily simple"). 3 rounds, 4 options a round, one always "Stay put".
// Each round's options come from your last pick: 3 fair offers teams would really make (seeded, so everyone sees the same ones), picked to
// mix a good one, a trap and something in between, plus one that fixes the problem when you haven't yet. Grades show at the end.
const MC_N = 3;
const mcIx = path => path.filter(i => i >= 0);
function mcLine(d, path) { lineScore.wc = d.wc || []; return lineScore(d, D.teams[d.team], mcIx(path), d.pool) || { v: 0, solved: false, fill: 0, cut: 0, pay: D.teams[d.team].pay, ros: D.teams[d.team].roster, score: dScore(0, false) } }
// 12/6 Jacob (three Thiero + same picks deals on one screen): options in the same round don't share a player or pick you send,
// or the player you get back, unless nothing else is left to fill the round
const mcOverlap = (x, y) => x.out.some(n => y.out.includes(n)) || (x.pk || []).some(k => (y.pk || []).includes(k)) || x.get.some(g => / \(\d+\)$/.test(g) && y.get.includes(g));
function mcNode(d, T, pool, path, seen, prev, force) {
  const ix = mcIx(path), cur = lineScore(d, T, ix, pool) || { v: 0, solved: false }, rnd = rngf(hashStr(`wr-mc-${d.seed}-${path.join('.')}`));
  const usedB = new Set(ix.map(i => pool[i].b)), pr0 = dProg(d, cur); const all = []; pool.forEach((x, i) => { if (ix.includes(i)) return; const r = lineScore(d, T, ix.concat([i]), pool); if (r && r.cut <= 2 && r.fill <= 2) all.push({ meh: r.v - cur.v < .05 && dProg(d, r) - pr0 < .15 && !(r.solved && !cur.solved),   /* 12/6 Jacob (Shannon for Bronny to save $0.5M, 66 for 66): options that add nothing only fill a round as a last resort */ i, dv: r.v - cur.v, pr: dProg(d, r), solved: r.solved, k: x.b + '|' + x.out.join('+'), o: x.out.join('+'), dPay: x.dPay, seen: !!(seen && seen.has(i)), rep: usedB.has(x.b) }) });
  // 12/6 Jacob: a deal you passed on comes back only about 1 time in 5, but every round still offers a way to do the job while it isn't done
  // 12/6 Jacob: once the job is done, repeats get much rarer (more variety), and while it isn't, deals that move the goal player show up more
  if (R14(d) && !cur.solved && path.length <= DMAX - 2) { const keep = all.filter(o => o.solved || mcDoable(d, T, pool, ix.concat([o.i]), DMAX - path.length - 1)); all.length = 0; all.push(...keep) }   // 12/14 Jacob: no dead ends. A round 2 deal that leaves no way to finish in round 3 isn't offered
  if (R15(d)) { const sk = new Set(); (seen || new Set()).forEach(i => { const x = pool[i]; sk.add(x.b + '|' + x.give.join('+') + '|' + x.get.join('+')) }); all.forEach(o => { const x = pool[o.i]; if (sk.has(x.b + '|' + x.give.join('+') + '|' + x.get.join('+'))) o.seen = true }); }   /* 12/15 Jacob: a deal you passed on doesn't show up again (same deal from another call counts too). It only comes back when it's part of the campaign to 100 or one of the ways left to finish the job */
  const allX = R15(d) ? all.filter(o => !o.seen) : all;
  const c = all.filter(o => (!o.seen || (!R15(d) && rnd() >= (cur.solved ? .95 : .8))) && !o.rep), goalP = d.star && !cur.solved ? c.filter(o => pool[o.i].out.includes(d.star)) : [];
  const par = path[path.length - 1] === -1 && prev && prev.length ? prev[prev.length - 1] : [];   // 12/6 Jacob: after Stay put, at most 1 of the same deals comes back
  const pick = [], add = (o, loose) => { if (!o || pick.length >= MC_N || pick.some(p => p.k === o.k) || (par.includes(o.i) && pick.some(p => par.includes(p.i))) || (!loose && (pick.filter(p => p.o === o.o).length >= 2 || pick.some(p => mcOverlap(pool[p.i], pool[o.i]))))) return; pick.push(o) };
  const byV = c.slice().sort((a, b) => b.dv - a.dv), any = a => a[Math.floor(rnd() * a.length)];
  (force || []).forEach(i => add(all.find(o => o.i === i), true));   // 12/7: the path to 100 stays reachable in any order (mcTree)
  if (R14(d) && !cur.solved) { const left = DMAX - path.length, ok = o => mcDoable(d, T, pool, ix.concat([o.i]), left - 1);
    if (!pick.some(ok)) { let rt = mcCand(d, T, pool, ix).slice(0, 60).map(x => all.find(o => o.i === x.i)).filter(o => o && ok(o)); if (rt.some(o => !o.seen)) rt = rt.filter(o => !o.seen); const o = rt.length ? any(rt.slice(0, 3)) : null;
      if (o) { if (pick.length >= MC_N) pick.splice(pick.length - 1, 1); pick.push(o) } } }   // 12/14 Jacob: it might not be the best option, but every round lets you finish the job
  if (!cur.solved && (R13(d) && (path[path.length - 1] === -1 || path.length === DMAX - 1) || rnd() < (path.length ? .85 : .95))) {   /* 12/13 Jacob (stayed put twice, then no way to get an 81+): after a Stay put or in the last round, the job is always still doable */ let sol = byV.filter(o => o.solved);   /* 12/6 Jacob: the daily should be hard. A deal that does the job shows up 95% of the time in round 1, about 85% after, never guaranteed */ if (!sol.length && (path.length < 2 || rnd() < .65)) sol = all.filter(o => o.solved).sort((a, b) => b.dv - a.dv);
    if (sol.length) { const fresh = sol.filter(o => !o.seen); add(any((fresh.length ? fresh : sol).slice(0, 2))); if (sol.length > 2) add(sol[sol.length - 1]) }
    if (goalP.length > 1) add(any(goalP.filter(o => !pick.includes(o))));   // the goal player shows up in a second option too
    else { const pc = c.length ? c : all, best = pc.slice().sort((a, b) => b.pr - a.pr || b.dv - a.dv); if (best.length && best[0].pr > dProg(d, cur)) add(any(best.slice(0, 2))) } }   // 12/6: no one trade does it, so show the one that gets you furthest (two step fixes)
  const cm = c.filter(o => !o.meh), am = allX.filter(o => !o.meh), byM = byV.filter(o => !o.meh);
  add(any(byM.slice(0, 2))); add(byM[byM.length - 1]);
  for (let t = 0; t < 40 && pick.length < MC_N && cm.length; t++) add(any(cm));
  for (let t = 0; t < 40 && pick.length < MC_N && am.length; t++) add(any(am));
  for (let t = 0; t < 40 && pick.length < MC_N && pick.length < c.length; t++) add(any(c));
  for (let t = 0; t < 40 && pick.length < MC_N && pick.length < allX.length; t++) add(any(allX));
  for (let t = 0; t < 40 && pick.length < MC_N && pick.length < allX.length; t++) add(any(allX), true);   // 12/6 Jacob: always 3 trades a round   // short round: let passed on deals fill it
  // a deal that comes back never sits in the same spot it had in an earlier round
  let ord = shuf(pick.map(o => o.i), rnd); const clash = a => (prev || []).some(p => a.some((i, j) => p[j] === i));
  for (let t = 0; t < 12 && clash(ord); t++) ord = shuf(ord, rnd);
  return ord;
}
/* 12/7 Jacob (DiVincenzo first graded wrong though it was on the path to 100): menus depend on what you picked before, so taking a
   trade from the path to 100 early could make the rest of that path disappear. Now once every pick so far is on the path to 100
   (in any order), the next round always offers the path's other trades. Round 1 is left alone, so it doesn't give the answer away */
function mcTree(d, T, pool) { let force = {}, tree, leaves;
  for (let pass = 0; pass < (d.sv ? 16 : 10); pass++) { tree = {}; leaves = []; mcTree.passes = pass;
    const go = path => { if (path.length >= DMAX) { const r = lineScore(d, T, mcIx(path), pool); leaves.push({ path, v: r ? r.v : 0, solved: !!(r && r.solved), p: dProg(d, r) }); return }
      const seen = new Set(); for (let k = 0; k < path.length; k++) (tree[path.slice(0, k).join(',')] || []).forEach(i => seen.add(i)); const prev = []; for (let k = 0; k < path.length; k++) prev.push(tree[path.slice(0, k).join(',')] || []); const o = mcNode(d, T, pool, path, seen, prev, force[path.join(',')]); tree[path.join(',')] = o; o.concat([-1]).forEach(i => go(path.concat([i]))) };
    go([]);
    const best = leaves.filter(l => l.solved).sort((a, b) => (dStay2(a) - dStay2(b)) || dKeep(b) - dKeep(a))[0]; if (!best) break;
    const miss = mcMiss(tree, best.path); if (!miss.length || pass === (d.sv ? 15 : 9)) break; if (!d.sv) force = {};   /* daily 5 and older stay as they were */
    miss.forEach(([key, i]) => { const f = force[key] = force[key] || []; if (!f.includes(i)) f.unshift(i); if (f.length > MC_N) f.length = MC_N }) }   // 12/10 Jacob: keep earlier fixes too. Clearing them each pass put round 2 back while fixing round 3, so starting with the second trade lost the rest
  return { tree, leaves } }
// every round after a pick, along any order of the path to 100, that is missing one of the path's remaining trades: [node key, trade]
function mcMiss(tree, bp) { const out = [], perms = a => a.length <= 1 ? [a] : a.flatMap((x, i) => perms(a.slice(0, i).concat(a.slice(i + 1))).map(r => [x].concat(r)));
  perms(bp).forEach(ord => { for (let k = 1; k < ord.length; k++) { const key = ord.slice(0, k).join(','), m = tree[key]; if (!m) break; if (!ord.slice(0, k).some(i => i >= 0)) continue;
    ord.slice(k).forEach(i => { if (i >= 0 && !m.includes(i) && !out.some(x => x[0] === key && x[1] === i)) out.push([key, i]) }); if (ord[k] >= 0 && !m.includes(ord[k])) break } });
  return out }
function mcBots(d, T, pool, tree, rnd) {   // 400 simulated GMs: a quarter play it sharp (with some noise), the rest go with their gut
  const out = [];
  for (let b = 0; b < 400; b++) { const sharp = rnd() < .25, path = [];
    for (let r = 0; r < DMAX; r++) { const opts = tree[path.join(',')].concat([-1]);
      if (sharp) { const sc = opts.map(i => { const x = lineScore(d, T, mcIx(path.concat([i])), pool); return (x ? x.score : 0) + rnd() * (mcBots.noise ?? 60) }); path.push(opts[sc.indexOf(Math.max(...sc))]) }
      else path.push(rnd() < .15 ? -1 : opts[Math.floor(rnd() * (opts.length - 1))]) }
    const x = lineScore(d, T, mcIx(path), pool); out.push(x ? [Math.round(x.v * 1000) / 1000, x.solved ? 1 : 0, sharp ? 1 : 0, Math.round(dProg(d, x) * 100) / 100] : [0, 0, sharp ? 1 : 0, 0]) }
  return out;
}
// 12/6 Jacob: the daily needs position context ("what positions you need"). Your starting five and bench after the picks so far,
// using the same lineup rule as the Deadline Run (best players start, within one spot of their position). Weak spot = starter under 73 overall
const mcPl = (b, str) => { const n = String(str).replace(/ \([^)]*\)$/, ''); return (E.PL[b] || []).find(p => p.name === n) };
function mcRoster(d, path) { let ps = liveRoster(G.team).slice();
  mcIx(path).forEach(i => { const x = d.pool[i], out = new Set(x.out); ps = ps.filter(p => !out.has(p.name)).concat(x.get.map(g => mcPl(x.b, g)).filter(Boolean)) }); return ps }
// 12/6 Jacob (Kessler pushed to PF, Mamukelashvili at C): we have no heights, but the NBA's listed position tracks size.
// G-F, F-C and so on tell us who is bigger, so it breaks ties between two players who both log center minutes
const LPOS = { G: 1.5, 'G-F': 2.5, 'F-G': 2.75, F: 3.5, 'F-C': 4.25, 'C-F': 4.75, C: 5 };
const sizeFit = (p, slot) => { const c = LPOS[p.pos]; return c == null ? 0 : 3 * Math.max(0, Math.abs(slot - c) - .5) };
function bestFive(ps) {
  const rk = p => ov(p) + .25 * (p.mpg || 0), pool = ps.filter(p => !p.dead && !p.out).sort((a, b) => rk(b) - rk(a)).slice(0, 10);   /* 12/6 Jacob (Kispert 76 behind Anderson 72): overall first, minutes as a tiebreak */ let best = null;
  /* 12/15 speed: same five as trying all 30,240 orders (ties go to the same five too), but slot by slot over groups of players, so it's many times faster */
  const n = pool.length, W = [0, 1, 2, 3, 4].map(i => pool.map(p => { const dd = slotDist(p, i + 1); return [2 * ov(p) + .5 * (p.mpg || 0), dd <= 1 ? 2 * dd : 200 + 40 * dd, sizeFit(p, i + 1)] }));
  const lex = (a, b) => { for (let k = 0; k < a.length; k++) if (a[k] !== b[k]) return a[k] < b[k]; return false };
  let cur = new Map([[0, { sc: 0, ix: [] }]]);
  for (let i = 0; i < 5; i++) { const nx = new Map(); cur.forEach((v, m) => { for (let q = 0; q < n; q++) { if (m & (1 << q)) continue; const w = W[i][q], sc = v.sc + w[0] - w[1] - w[2], k = m | (1 << q), o = nx.get(k);
    if (!o || sc > o.sc + 1e-9) nx.set(k, { sc, ix: v.ix.concat([q]) }); else if (sc > o.sc - 1e-9) { const ix = v.ix.concat([q]); if (lex(ix, o.ix)) nx.set(k, { sc, ix }) } } }); cur = nx }
  cur.forEach(v => { if (!best || v.sc > best.sc + 1e-9 || (v.sc > best.sc - 1e-9 && lex(v.ix, best.ix))) best = v }); if (best) best = { picked: best.ix.map(q => pool[q]) };
  const st = best ? best.picked : [];
  return { st, bench: pool.filter(p => !st.includes(p)).slice(0, 5) };   // 12/6 Jacob: top 10, starters then the next 5
}
const lnm = p => esc(p.name.replace(/ (Jr\.|Sr\.|II|III|IV)$/, '').split(' ').slice(-1)[0]);
function mcLineup(d, path, title) { const { st, bench } = bestFive(mcRoster(d, path));
  const weak = st.map((p, i) => ov(p) < 73 || slotDist(p, i + 1) > 1);
  return `<div class="gx-mc-lu"><h5>${title}</h5><div class="gx-mc-five">${st.map((p, i) => `<div class="${weak[i] ? 'weak' : ''}"><small>${SLOTS[i]}</small>${badge(p)}<b>${lnm(p)}</b>${weak[i] ? '<i>weak spot</i>' : ''}</div>`).join('')}</div>
<p class="gx-mc-bench"><span>Bench</span>${bench.map(p => `${lnm(p)} <em>${primary(p)} ${ov(p)}</em>`).join(' · ') || 'nobody'}</p></div>` }
// 12/6 Jacob: current team in the left margin, tap 👀 on an option to see the team after it in the right margin (stacked on phones)
// 12/6 Jacob: a small box under the lineup with the numbers the job is judged on, now and after the trade you're looking at
function mcStats(d, path) {
  const st = mcStatus(d, path), pay = st.r && st.r.pay != null ? st.r.pay : d.pay0, T = D.teams[d.team], rows = [];
  const line = d.kind === 'hard' ? [d.cap || T.hard_cap, 'hard cap'] : d.kind === 'tax' ? [D.tax, 'tax line'] : d.kind === 'a1' ? [D.a1, '1st apron'] : d.kind === 'a2' ? [D.a2, '2nd apron'] : T.hard_cap ? [T.hard_cap, 'hard cap'] : apr(T) > D.a1 ? [D.a2, '2nd apron'] : T.pay > D.tax ? [D.a1, '1st apron'] : [D.tax, 'tax line'], ax = line[0] === D.tax ? 0 : xa(T), pX = pay + ax;   // otherwise the next line up the ladder
  rows.push([ax > .05 ? 'Payroll for the aprons' : 'Payroll', m1(pX) + (line ? ` <small class="${pX <= line[0] ? 'ok' : 'no'}">${pX <= line[0] ? m1(line[0] - pX) + ' under' : m1(pX - line[0]) + ' over'} the ${line[1]}</small>` : '')]);
  if (d.kind === 'cut') rows.push(['Cut so far', `${m1(Math.max(0, d.pay0 - pay))} of ${m1(d.amt)}`]);
  rows.push(['The job', `${st.solved ? '✅ ' : ''}${esc(st.now)}`]);
  return `<div class="gx-mcst">${rows.map(([k, v]) => `<div><span>${k}</span><b>${v}</b></div>`).join('')}</div>` }
function mcSide(d, path, i) {
  const now = bestFive(mcRoster(d, path)), aft = i == null ? null : bestFive(mcRoster(d, path.concat([i]))), T = aft || now, was = new Set([...now.st, ...now.bench].map(p => p.name));
  const got = new Set(aft ? d.pool[i].get.map(g => g.replace(/ \(.*$/, '')) : []), st0 = new Set(now.st.map(p => p.name));   // 12/6 Jacob: "new" only for players you trade for; a green arrow for guys moving up
  const tag = (p, starter) => !aft ? '' : got.has(p.name) ? '<i>new</i>' : !was.has(p.name) || (starter && !st0.has(p.name)) ? '<i class="up" title="Moves up the depth chart">▲</i>' : '';
  const row = (p, sl, weak, starter) => `<li class="${weak ? 'weak' : ''}${aft && got.has(p.name) ? ' new' : ''}"><small>${sl}</small>${badge(p)}<b>${esc(p.name)}</b>${tag(p, starter) || (weak ? '<i>weak</i>' : '')}</li>`;
  const gone = aft ? d.pool[i].out : [];
  return `<h5>${aft ? '👀 After this trade' : path.length ? 'Your team now' : 'Your team'}</h5><ol class="gx-mcs">${T.st.map((p, k) => row(p, SLOTS[k], ov(p) < 73 || slotDist(p, k + 1) > 1, true)).join('')}</ol>
<h6>Next 5</h6><ol class="gx-mcs b">${T.bench.map(p => row(p, primary(p), false)).join('')}</ol>${gone.length ? `<p class="gx-mcgone">Leaving: ${gone.map(esc).join(', ')}</p>` : ''}${mcStats(d, aft ? path.concat([i]) : path)}${aft ? '<button class="gx-btn ghost sm" type="button" data-act="mcprev" data-i="x">Close</button>' : ''}`;
}
function mcLuDiff(d, path, i) {   // what an option does to your starting five: who joins it, who leaves (traded or to the bench)
  const a = bestFive(mcRoster(d, path)).st, b = bestFive(mcRoster(d, path.concat([i]))).st, an = new Set(a.map(p => p.name)), bn = new Set(b.map(p => p.name)), gone = new Set(d.pool[i].out);
  const ins = b.map((p, k) => an.has(p.name) ? '' : `<b>${lnm(p)}</b> starts at ${SLOTS[k]} <em>${ov(p)}</em>`).filter(Boolean), outs = a.filter(p => !bn.has(p.name)).map(p => `${lnm(p)} ${gone.has(p.name) ? 'traded' : 'to the bench'} <em>${ov(p)}</em>`);
  return `<small class="gx-mcl">🏀 ${ins.length || outs.length ? ins.concat(outs).join(' · ') : 'Starting five stays the same'}</small>` }
function mcOpt(d, i, n) {   // one option card
  if (i < 0) return `<button class="gx-mco stay" type="button" data-act="mcpick" data-i="-1"><span class="gx-mcn">${n}</span><span><b>🧘 Stay put</b><small>Keep the team as it is this round.</small></span></button>`;
  const x = d.pool[i], pz = (b, a) => a.map(g => { const p = b === G.team ? liveRoster(G.team).find(q => g.startsWith(q.name + ' (')) : mcPl(b, g); return p ? g.replace(/ \((\d+)\)$/, ` (${primary(p)}, $1${(p.years || 1) <= 1 ? ', expiring' : ''}${p.out ? ', 🚑 ' + outWhen(p).toLowerCase() : ''})`) : g });
  // 12/6 Jacob: laid out like the Deadline Run trade screen, what you send on the left, what comes back on the right
  const it = (b, a) => a.map(g => { const p = b === G.team ? liveRoster(G.team).find(q => g.startsWith(q.name + ' (')) : mcPl(b, g);
    return p ? `<li>${badge(p)}<span><b>${esc(p.name)}</b><small>${primary(p)}${['young', 'sell', 'exp'].includes(d.kind) && p.age ? ' · age ' + Math.floor(p.age) : ''}${d.kind === 'shoot' && p.box ? ' · ' + (p.box.tpm || 0).toFixed(1) + ' threes a game' : ''}${d.kind === 'stop' && dStop(p, d.df, d.sv) ? ' · 🛡️ plus defender' : ''}${' · ' + mcCon(p)}${p.out ? ' · 🚑 ' + esc(outWhen(p).toLowerCase()) : ''}</small></span></li>` : `<li><i class="gx-mcpk">🎟️</i><span><b>${esc(g)}</b></span></li>` }).join('');
  return `<button class="gx-mco" type="button" data-act="mcpick" data-i="${i}"><span class="gx-mcn">${n}</span><span class="gx-mcb"><b class="gx-mcw">Trade with ${esc(NM[x.b] || city(x.b))}</b><span class="gx-mct"><span><em>You send</em><ul>${it(G.team, x.give)}</ul></span><i class="gx-mcx">⇄</i><span><em>You get</em><ul>${it(x.b, x.get) || '<li><span><b>Cap space</b></span></li>'}</ul></span></span><small class="gx-mcp">Payroll ${sm(x.dPay)}</small></span></button>`.replace(/^/, '<div class="gx-mcwrap">') + `<button class="gx-mcpv" type="button" data-act="mcprev" data-i="${i}" aria-label="See your lineup after this trade">See new lineup ▸</button></div>`;
}
// 12/6 Jacob: a Why under every pick and the path to 100. Simple words, but the real money, value and CBA effect
function mcCba(x, b0, a0) { if (!x.cb) return ''; let [bf, af, so, si, n] = x.cb; if (b0 != null && a0 != null) { bf = b0; af = a0 }   /* 12/9: use the payroll from the picks you actually made (it said over the 1st apron at $208.1M) */
  const X = x.xa || 0, m = af <= D.cap ? `Under the cap after this, so the salaries didn't have to match.`
    : af + X > D.a2 ? `Over the 2nd apron after this, so you can't take back more than you send (${m1(si)} in for ${m1(so)} out)${n > 1 ? ' and you can\'t combine contracts' : ''}.`
    : af + X > D.a1 ? `Over the 1st apron after this, so you can take back at most what you send: ${m1(si)} in for ${m1(so)} out.`
    : `Over the cap, so the salary coming back has to stay close to what goes out: ${m1(si)} in for ${m1(so)} out.`;
  const lines = [[D.tax, 'tax'], [D.a1, '1st apron'], [D.a2, '2nd apron']].filter(([l]) => { const k = l === D.tax ? 0 : X; return (bf + k > l) !== (af + k > l) }).map(([, w]) => af < bf ? `gets you under the ${w}` : `puts you over the ${w}`);
  return m + (lines.length ? ` It ${lines.join(' and ')}.` : '') }
function mcBetter(d, pre, i, bi) {   // one plain sentence on what the best option did that yours didn't
  const a = mcLine(d, pre.concat([i])), b = mcLine(d, pre.concat([bi])), pa = dProg(d, a), pb = dProg(d, b), va = i < 0 ? 0 : d.pool[i].v, vb2 = bi < 0 ? 0 : d.pool[bi].v, out = [];
  if (pb > pa + .01) out.push(pb >= 1 ? 'it finished the job' : `it got you ${Math.round(100 * (pb - pa))}% more of the way on the job`);
  if (vb2 > va + .02) out.push(`it was worth ${vm(vb2 - va)} more to you`);
  if (!out.length && bi < 0 && i >= 0 && pb >= pa - .01 && va < .03 + .005) return `Standing pat was the better call. A trade has to add real value to be worth making, and this one added only ${vm(va)}, so it wasn't worth the roster shuffle.`;   /* 12/9 Jacob didn't get why Kolek for Matkovic lost to Stay put: say the 12/7 earn-its-spot rule out loud */
  if (!out.length) out.push('it set up better trades in the later rounds');
  return out.join(', and ').replace(/^./, c => c.toUpperCase()) + '.' }
function mcWhy(d, pre, i, extra) {
  const L0 = mcLine(d, pre), L1 = mcLine(d, pre.concat([i])), K = DKIND[d.kind], p0 = dProg(d, L0), p1 = dProg(d, L1), li = [];
  if (i < 0) li.push(`<li><b>Stayed put.</b> No value gained or lost, and no progress on the job.</li>`);
  else { const x = d.pool[i], pt = (x.parts || []).map(([k, v, t]) => `${k.replace(/ \(.*\)/, '')} ${t}`).join(' · ');
    li.push(`<li><b>Value for you: ${vm(x.v)}</b>${pt ? `<small>${esc(pt)}</small>` : ''}</li>`);
    // 12/6 Jacob: show each contract's future, not just the payroll totals. We know this season, next season and when the deal ends
    // 12/6 Jacob: only what the cards show. Future salaries aren't on the cards, so the Why only names expiring deals
    const pl = (b, a, w) => a.map(g => { const p = b === G.team ? liveRoster(G.team).find(q => g.startsWith(q.name + ' (')) : mcPl(b, g); return p && (p.years || 1) <= 1 ? `${w} ${esc(p.name)}: ${m1(p.sal)}, expiring (off the books after this season)` : '' }).filter(Boolean);
    const cl = pl(G.team, x.give, 'Out:').concat(pl(x.b, x.get, 'In:'));
    li.push(`<li><b>Money:</b> payroll ${m1(L0.pay)} → ${m1(L1.pay)}${x.nxt && (d.kind === 'exp' || d.kind === 'next') ? `, next season ${x.nxt < 0 ? '−' : '+'}${m1(Math.abs(x.nxt))}` : ''}${cl.length ? `<small>${cl.join('<br>')}</small>` : ''}</li>`);
    const c = mcCba(x, L0.pay, L1.pay); if (c) li.push(`<li><b>CBA:</b> ${esc(c)}</li>`) }
  li.push(`<li><b>The job:</b> ${p1 >= 1 && p0 < 1 ? 'this finishes it ✅' : p1 > p0 ? `gets you ${Math.round(100 * (p1 - p0))}% closer` : p1 >= 1 ? 'already done' : 'no progress'} (${esc(K.goal(d))})</li>`);
  return `<details class="gx-whyd gx-mcwhy"><summary>Why</summary><ul>${li.join('')}${extra || ''}</ul></details>` }
// 12/7 Jacob (Marshall for Portis on the path to 100 made no sense without seeing the deals): salary and years on every option
const mcCon = p => { const y = p.years || 1, s = '$' + Math.max(1, Math.round(p.sal || 0)) + 'M'; return s + ' · ' + (y <= 1 ? 'expiring' : y + ' yrs') };   // 12/7 Jacob: keep it super simple
function mcPicked(d, i) { if (i < 0) return '🧘 Stayed put'; const x = d.pool[i]; return `Traded ${x.give.join(' + ')} to ${city(x.b)} for ${x.get.join(' + ') || 'cap space'}` }
function mcStatus(d, path) { const s = mcStatus0(d, path), tw = dTw(d), r = s.r; if (!tw) return s;   // 12/7: the twist shows in the job line
  const t = tw === 'k8' ? (r.d8 == null || r.d8 >= 0 ? 'top 8 as good ✓' : 'top 8 worse') : tw === 'pk' ? `picks ${(r.npk || 0) > 0 ? '+' : ''}${r.npk || 0}` : tw === 'n1' ? (r.n1 ? 'a 1st went out' : 'no 1st traded ✓') : (r.pay - d.pay0 > .05 ? `payroll up ${m1(r.pay - d.pay0)}` : 'payroll not up ✓');
  return { solved: !!r.solved, now: s.now + ' · ' + t, r } }
function mcStatus0(d, path) { const r = mcLine(d, path);
  if (d.kind === 'shoot') return { solved: r.solved, now: `top 8 players making ${d.sh}+ threes: ${r.sh ?? d.n}`, r };
  if (d.kind === 'center') return { solved: r.solved, now: `2nd best center: ${(r.c2 ?? d.c2) || 'none'}`, r };
  if (d.kind === 'stop') return { solved: r.solved, now: `top 8 wings with plus defense: ${r.st ?? 0}`, r };
  if (d.kind === 'star') return { solved: r.solved, now: r.solved ? 'traded' : 'still on your roster', r };
  if (d.kind === 'sell') return { solved: r.solved, now: r.solved ? 'sold for future pieces' : 'still on your roster', r };
  if (d.kind === 'over') return { solved: r.solved, now: r.solved ? 'moved for better value' : 'still on your books', r };
  if (d.kind === 'cons') return { solved: r.solved, now: r.solved ? 'done' : 'not yet', r };
  if (d.kind === 'young' || d.kind === 'picks') return { solved: r.solved, now: r.solved ? 'done' : 'not yet', r };
  if (d.kind === 'depth') return { solved: r.solved, now: `8th best player: ${r.low ?? d.low}`, r };
  if (d.kind === 'exp') return { solved: r.solved, now: `${m1(Math.max(0, -(r.nx || 0)))} of ${m1(d.amt)} cleared · ${r.pki ? r.pki + ' pick' + (r.pki > 1 ? 's' : '') + ' in' : 'no pick yet'}`, r };
  if (d.kind === 'up') return { solved: r.solved, now: `lowest starter: ${r.low ?? d.low}`, r };
  if (d.kind === 'bench') return { solved: r.solved, now: `best bench player: ${r.low ?? d.low}`, r };
  if (d.kind === 'hard') return { solved: r.solved, now: `lowest starter: ${r.low ?? d.low} · payroll ${m1(r.pay + xa(D.teams[d.team]))} of ${m1(d.cap)}`, r };
  if (d.kind === 'roster') return { solved: r.solved, now: `${r.ros0 ?? D.teams[d.team].roster} players${r.cut ? `, ${r.cut} waived` : ''}`, r };
  if (d.kind === 'next') return { solved: r.solved, now: `${m1(Math.max(0, -(r.nx || 0)))} of ${m1(d.amt)} cleared`, r };
  const st = dStatus(d, { pay: r.pay, roster: r.ros }); return { solved: st.solved, now: st.now, r } }
/* 12/21 Chris Bubernak's idea, Jacob approved the mockup: plan all 3 rounds before you commit, or play it blind. Plans live in d.plans and never touch
   d.picks until you submit, so scoring, menus and the campaign to 100 don't change. Dailies from #17 on, so nobody's puzzle changed partway through a day */
const PLAN_FROM = 17, PLANS_MAX = 3;
const canPlan = d => !!d.prac || d.id >= PLAN_FROM;
const planning = d => d.mode === 'plan' && !G.done;
const planNow = d => (d.plans = d.plans && d.plans.length ? d.plans : [[]])[d.pcur = Math.min(d.pcur || 0, d.plans.length - 1)];
const planAt = d => Math.max(0, Math.min(d.pat || 0, planNow(d).length, DMAX));   // the round you're looking at; 3 = the full plan
const mcPath = d => planning(d) ? planNow(d).slice(0, planAt(d)) : d.picks;
const MODE = { plan: '📋 Planned', blind: '🙈 Played blind' };
const doPlan = t => t.replace(/^Traded /, 'Trade ').replace('Stayed put', 'Stay put');
/* planners are compared with planners: 400 simulated GMs who saw the whole board. A quarter are sharp (with the same noise as the blind ones),
   the rest sketch 3 plans on gut feel and take one that does the job if they found one */
function planField(d) { const rnd = rngf(hashStr('wr-plan-' + (d.seed || d.id))), L = d.mc.leaves, by = {}, out = []; L.forEach(l => by[l.path.join(',')] = l);
  const sc = l => dRel(l.v, l.solved, d.mc.vb, l.p);
  for (let b = 0; b < 400; b++) { let pick = null;
    if (rnd() < .25) { let hi = -1; L.forEach(l => { const x = sc(l) + rnd() * 60; if (x > hi) { hi = x; pick = l } }) }
    else { const three = [0, 1, 2].map(() => { const q = []; for (let r = 0; r < DMAX; r++) { const o = d.mc.tree[q.join(',')]; q.push(rnd() < .15 ? -1 : o[Math.floor(rnd() * o.length)]) } return by[q.join(',')] }).filter(Boolean); pick = three.find(l => l.solved) || three[0] || L[0] }
    out.push(sc(pick)) }
  return out }
function planStrip(d) { const p = planNow(d), at = planAt(d);
  const slot = k => { const has = k < p.length, open = k <= p.length, i = p[k], x = has && i >= 0 ? d.pool[i] : null;
    return `<button class="gx-pls${has ? ' has' : ''}${k === at ? ' on' : ''}" type="button" data-act="plslot" data-i="${k}"${open ? '' : ' disabled'}><small>Round ${k + 1}</small><b>${has ? (x ? '<em>Get </em>' + esc(x.get.join(' + ') || 'cap space') : 'Stay put') : open ? 'Pick a move' : `Pick round ${k} first`}</b><i>${x ? 'from ' + esc(city(x.b)) : has ? 'no move' : '&nbsp;'}</i></button>` };
  return `<div class="gx-plan" style="--hh:${(document.querySelector('header.top') || {}).offsetHeight || 70}px"><div class="gx-plt">${d.plans.map((q, i) => { const full = q.length === DMAX, ok = full && mcStatus(d, q).solved; return `<button type="button" class="${i === d.pcur ? 'on' : ''}" data-act="pltab" data-i="${i}" aria-pressed="${i === d.pcur}"${full ? ` title="${ok ? 'Finishes the job' : 'Does not finish the job'}"` : ''}>Plan ${'ABC'[i]}${full ? (ok ? ' ✅' : ' ❌') : ''}</button>` }).join('')}${d.plans.length < PLANS_MAX && p.length ? '<button type="button" class="add" data-act="plnew">+ Try another plan</button>' : ''}</div>
<div class="gx-plss">${[0, 1, 2].map(slot).join('<span aria-hidden="true">→</span>')}</div></div>${d.pnote ? `<p class="gx-pln" role="status">${esc(d.pnote)}</p>` : ''}` }
function planCards(d) { const p = planNow(d), k = planAt(d), pre = p.slice(0, k), opts = d.mc.tree[pre.join(',')].concat([-1]);
  return `<div class="gx-mc-r"><b>Round ${k + 1} of ${DMAX}</b><small>Nothing is final yet. Change any round, any time.</small></div>
<div class="gx-mobl">${mcLineup(d, pre, k ? `Your lineup going into round ${k + 1}` : 'Your lineup')}</div>
<div class="gx-mc-os">${opts.map((i, n) => { const nx = k < DMAX - 1 ? d.mc.tree[pre.concat([i]).join(',')] : null, op = d.popen === i;
    return `<div class="gx-plo${p[k] === i ? ' sel' : ''}">${mcOpt(d, i, 'ABCD'[n])}${p[k] === i ? '<span class="gx-pli">✓ In this plan</span>' : ''}${nx ? `<div class="gx-pld"><button type="button" data-act="plopen" data-i="${i}" aria-expanded="${op}">${op ? '▾' : '▸'} What this opens up in round ${k + 2}</button>${op ? `<ul>${nx.map(q => `<li>${esc(doPlan(mcPicked(d, q)))}</li>`).join('')}</ul>` : ''}</div>` : ''}</div>` }).join('')}</div>` }
function planReview(d) { const p = planNow(d), st = mcStatus(d, p), idle = p.every(i => i < 0);
  return `<div class="gx-plr"><h4>${esc(`Plan ${'ABC'[d.pcur]} is ready`)}</h4><ol>${p.map(i => `<li>${esc(doPlan(mcPicked(d, i)))}${i >= 0 ? `<small>${esc(city(d.pool[i].b))} is in ✓</small>` : ''}</li>`).join('')}</ol>
<div class="gx-pll">${mcLineup(d, p, 'Your lineup after this plan')}</div><p>Payroll ${m1(d.pay0)} → ${m1(st.r.pay)} · The job: ${st.solved ? 'done ✅' : 'not done ❌'}</p>
<button class="gx-btn pri gx-plgo" type="button" data-act="plgo">${idle ? 'Stay put all 3 rounds' : 'Make these moves'}</button><small class="gx-plf">This part is final. Your grade shows next. To change a move, tap its round above.</small></div>` }
function modePick() { return `<div class="gx-plm"><h4>How do you want to play it?</h4><div>
<button type="button" data-act="plmode" data-m="plan"><b>📋&ensp;Plan it</b><span>See what each move opens up, try different plans, then make all 3 moves at once.</span></button>
<button type="button" data-act="plmode" data-m="blind"><b>🙈&ensp;Play it blind</b><span>One round at a time. Every pick is final, and you don't know what comes next.</span><i>Harder</i></button></div>
<small>Your result shows which way you played. Grades stay hidden until the end either way.</small></div>` }
function mcScreen() {
  if (!G.daily || !G.daily.picks || !G.daily.mc) return;   // still being built
  teamTheme(G.team); const d = G.daily, K = DKIND[d.kind], T = D.teams[G.team], pl = planning(d), ask = canPlan(d) && !d.mode && !d.picks.length, path = mcPath(d), full = pl ? planNow(d) : path, rd = path.length, st = mcStatus(d, full), col = TCOL[G.team] ? tLift(G.team) : '#ff8a3d';
  const opts = (d.mc.tree[path.join(',')] || []).concat([-1]);   /* the job line follows the whole plan, the cards follow the round you're on */
  $('#gm').innerHTML = `<div class="gx"><div class="gx-mcg" style="--tc:${col}"><aside class="gx-mcl1">${mcSide(d, path)}</aside>${ask || (pl && rd >= DMAX) ? '' : '<aside class="gx-mcr1" id="gx-mcprev"><p class="gx-sub">Tap “See new lineup” on a trade to see your team after it.</p></aside>'}<div class="gx-mc">
<div class="gx-hook">🎯 Can you hit 100?<small>One campaign of moves scores a perfect 100. Find it in 3 rounds.</small></div>   <!-- 12/7 Jacob: make the campaign to 100 the hook -->
<div class="gx-mc-h"><span class="gx-logo">${G.team}</span><div><b>${esc(NM[G.team])}</b><small>${d.prac ? '<i class="gx-pracc">🎲 PRACTICE</i>' : dLab(d)} · ${K.ic} ${K.t}</small></div>${STAGE[T.stance] ? `<div class="gx-stg ${T.stance}"><b>${STAGE[T.stance][1]}</b><ul>${STAGE[T.stance][2].map(v => `<li>${v}</li>`).join('')}</ul></div>` : ''}</div>
<details class="gx-ctx"><summary>📖 The story</summary><p class="gx-mc-story">${esc(K.story(d, Object.assign({}, T, { pay: d.pay0 })) + (dWhy(d) ? ' ' + dWhy(d) : ''))}</p></details>   <!-- 12/7 Jacob: the story goes in the dropdown; the twist line is gone (the job already says it) -->
<div class="gx-mc-goal${st.solved ? ' ok' : ''}">${STAGE[T.stance] ? `<em class="gx-tag ${T.stance} gx-stage">${STAGE[T.stance][0]}</em>` : ''}<span>🎯 Your job</span><b>${st.solved ? '✅ ' : ''}${esc(K.goal(d))}${ti({ tax: 'tax', a2: 'a2', cut: 'match', star: 'req', over: 'dead', sell: 'stepien', up: 'match', bench: 'agg', cons: 'agg', depth: 'roster', exp: 'room', young: 'elig', picks: 'stepien', a1: 'a1', hard: 'hard', roster: 'roster', next: 'room', shoot: 'tpe', center: 'match', stop: 'elig' }[d.kind])}</b><i>${pl && full.length ? 'With this plan: ' : ''}${esc(st.now)}</i></div>
<div class="gx-rulechip">📜 Today's rule: <b>${esc(DLESSON[d.kind][0])}</b><small>Full lesson after round ${DMAX}</small></div>
${ask ? modePick() : pl ? planStrip(d) + (rd >= DMAX ? planReview(d) : planCards(d)) : `<div class="gx-mc-r"><b>Round ${rd + 1} of ${DMAX}</b><span class="gx-dmv">${Array.from({ length: DMAX }, (_, i) => `<i class="${i < rd ? 'on' : ''}"></i>`).join('')}</span><small>${d.mode === 'blind' ? 'Every pick is final. Grades show at the end.' : 'Pick one. Grades show at the end.'}</small></div>
<div class="gx-mobl">${mcLineup(d, path, rd ? 'Your lineup now' : 'Your lineup')}</div>
<div class="gx-mc-os">${opts.map((i, n) => mcOpt(d, i, 'ABCD'[n])).join('')}</div>
${rd ? `<div class="gx-mc-so"><h5>So far</h5><ol>${path.map(i => `<li>${esc(mcPicked(d, i))}</li>`).join('')}</ol><small>Payroll ${m1(d.pay0)} → ${m1(st.r.pay)}</small></div>` : ''}`}
<p class="gx-sub" style="text-align:center;margin-top:14px">${d.prac ? `<a href="daily?practice" data-act="newprac">🎲 New practice situation</a> · <a href="daily">📅 Today's daily</a>` : `Want more? <a href="daily?practice" data-act="newprac">🎲 Practice on a random situation</a>. Today's daily stays saved.`}</p>
</div></div></div>`;
}
/* 12/7 Jacob: daily streak, like Wordle. Lives in this browser only (dsco-gm-streak) */
function dStreak(id) { let s = { last: 0, cur: 0, best: 0, n: 0 }; try { s = Object.assign(s, JSON.parse(localStorage.getItem('dsco-gm-streak') || '{}')) } catch (e) { }
  if (id && s.last !== id) { s.cur = s.last === id - 1 ? s.cur + 1 : 1; s.last = id; s.n++; s.best = Math.max(s.best, s.cur); try { localStorage.setItem('dsco-gm-streak', JSON.stringify(s)) } catch (e) { } }
  return s }
function mcResult() {
  teamTheme(G.team); const d = G.daily, K = DKIND[d.kind], path = d.picks, st = mcStatus(d, path), r = st.r, vb = d.mc.vb;
  const same = (a, b) => { const k = x => x.filter(i => i >= 0).sort((p, q) => p - q).join(','); return k(a) === k(b) },   /* 12/7: the same moves in any order count */ lS = l => { const x = dRel(l.v, l.solved, vb, l.p); return x === 100 && !same(l.path, d.mc.best) ? 99 : x };
  const score = (x => x === 100 && !same(path, d.mc.best) ? 99 : x)(dRel(r.v, st.solved, vb, dProg(d, r))), L = scoreLetter(score), f = d.mode === 'plan' ? planField(d) : (d.field || []).map(x => dRel(x[0], !!x[1], vb, x[3])), col = TCOL[G.team] ? tLift(G.team) : '#ff8a3d';
  const pct = f.length ? Math.round(100 * (f.filter(x => x < score).length + .5 * f.filter(x => x === score).length) / f.length) : null;
  const leafBest = pre => Math.max(...d.mc.leaves.filter(l => pre.every((x, j) => l.path[j] === x)).map(lS));
  const rows = path.map((i, k) => { const pre = path.slice(0, k), L1 = mcLine(d, pre.concat([i])), L0 = mcLine(d, pre), dv = L1.v - L0.v + .35 * (dProg(d, L1) - dProg(d, L0)),   // 12/6 Jacob (Sabonis, Monk for the Kings were Fs): a move is graded on its value AND how much of the job it does
      opts = d.mc.tree[pre.join(',')].concat([-1]);
    const sc = opts.map(o => leafBest(pre.concat([o]))), top = Math.max(...sc), bi = opts[sc.indexOf(top)], mine = leafBest(pre.concat([i])), mineBest = mine >= top;
    // 12/6 Jacob (best pick here graded a D): the round grade is how much your pick cost you versus the best option that round.
    // Best pick = A+, and each point of the best reachable score you gave up takes a point off
    const rs = Math.max(0, Math.min(100, 100 - (top - mine) * 1.3)), rl = scoreLetter(rs);
    const rank = sc.filter(x => x > mine + 1e-9).length;   /* 12/6 Jacob: Wordle blocks, green = best option that round, yellow = 2nd best, red = 3rd or worse */
    return { i, pre, dv, bi, mineBest, mine, top, rl, tie: sc.filter(x => x >= top - 1e-9).length, sq: rank === 0 ? '🟩' : rank === 1 ? '🟨' : '🟥' } });
  const sk = d.prac ? null : dStreak(d.id), blocks = rows.map(x => x.sq).join(''), share = `War Room Daily ${dDate(d)} 🏀\n${blocks} ${score}/100 (${L})${sk && sk.cur > 1 ? ` 🔥${sk.cur}` : ''}${MODE[d.mode] ? '\n' + MODE[d.mode] : ''}\n${K.ic} ${K.t}: ${NM[G.team]} ${st.solved ? '✅' : '❌'}${pct != null ? `\nBetter than ${pct}% of GMs` : ''}\nwarroomhoops.com/daily`;
  const les = DLESSON[d.kind], bp = (() => {   /* 12/6 Jacob: when several routes reach the top score, the path to 100 follows your picks as far as they stayed on one */
    const sc0 = lS, top0 = Math.max(...d.mc.leaves.map(sc0)), pre = l => { let k = 0; while (k < path.length && l.path[k] === path[k]) k++; return k };
    const hit = l => l.path.filter(i => i >= 0 && path.includes(i)).length;   /* 12/10: your order first */
    const c = d.mc.leaves.filter(l => sc0(l) >= top0 - 1e-9).sort((a, b) => pre(b) - pre(a) || hit(b) - hit(a) || b.v - a.v)[0]; return c ? c.path : d.mc.best })();
  $('#gm').innerHTML = `<div class="gx"><div class="gx-dres" style="--tc:${col}">
<div class="gx-dres-h"><span class="gx-logo">${G.team}</span><div><b>War Room ${d.prac ? 'practice' : `Daily ${dDate(d)}`}</b><small>${K.ic} ${K.t} · ${esc(NM[G.team])}</small></div></div>
${d.prac ? '<p class="gx-pracb">🎲 PRACTICE RUN · random situation, just for you · not today\'s daily, so there\'s nothing to share</p>' : ''}<div class="gx-dres-s"><b>${score}</b><i>/100</i><span class="gx-letter g-${L[0]}">${L}</span></div>${MODE[d.mode] ? `<p class="gx-plk ${d.mode}"><span>${MODE[d.mode]}</span></p>` : ''}${d.prac ? '' : `<div class="gx-blocks" title="Each round: 🟩 best option, 🟨 2nd best, 🟥 3rd or worse">${blocks}</div>${sk ? `<p class="gx-streak" title="Days in a row you've played the daily">🔥 <b>${sk.cur}</b></p>` : ''}<div class="gx-row gx-shr"><button class="gx-btn pri" type="button" data-act="share" data-s="${esc(share)}">📋 Copy</button>${navigator.share ? `<button class="gx-btn" type="button" data-act="dshare" data-s="${esc(share)}">📤 Share</button>` : ''}</div>`}
<div class="gx-lesson big"><span>📜 Today's rule</span><b>${esc(les[0])}${ti({ 'Luxury tax': 'tax', '2nd apron': 'a2', '1st apron': 'a1', 'Hard cap': 'hard', 'Aggregation': 'agg', 'Roster limits': 'roster' }[les[0]] || '')}</b><p>${esc(les[1])}</p><a href="how#cba">More in the CBA guide ▸</a></div>
${pct != null ? `<p class="gx-dres-p">Better than <b>${pct}%</b> of 400 simulated GMs who got the same job${d.mode === 'plan' ? ' and planned it too' : d.mode === 'blind' ? ' and played it blind too' : ''}</p>${curveSvg(f, score, 100, col)}` : ''}
<div class="gx-mc-goal${st.solved ? ' ok' : ''}"><span>🎯 The job</span><b>${st.solved ? '✅' : '❌'} ${esc(K.goal(d))}</b><i>${esc(st.now)}${st.solved ? '' : ' · not fixed, so the score stays under 60'}</i></div>
${mcLineup(d, path, 'Your lineup after')}
<h4 class="gx-h4">Your picks</h4><div class="gx-feed">${rows.map((x, k) => `<div class="gx-fi"><span>Round ${k + 1}</span><div class="gx-fib"><div class="gx-fih"><span class="gx-mg g-${x.rl[0]}" title="Round grade: your pick versus the best option this round">${x.rl}</span><b class="gx-fitt">${esc(mcPicked(d, x.i))}</b></div>${x.mineBest ? (x.tie > 1 ? `<small>✅ Tied for the best option: ${x.tie} picks this round could still reach 100, so the order you do things in can differ from the campaign to 100</small>` : '<small>✅ You picked the best available option</small>') : ''}${x.mineBest ? '' : `<details class="gx-whyd gx-mcwhy gx-mcbest"><summary>Best available option: ${esc(mcPicked(d, x.bi))}</summary><p class="gx-sub">${esc(mcBetter(d, x.pre, x.i, x.bi))}</p>${mcWhy(d, x.pre, x.bi).replace('<details class="gx-whyd gx-mcwhy"><summary>Why</summary>', '<div>').replace(/<\/details>$/, '</div>')}</details>`}${mcWhy(d, x.pre, x.i, `<li><b>Grade:</b> ${x.mineBest ? `the best option this round. From here you could still reach ${x.top}.` : `the best option this round could still reach ${x.top}. After yours, the best you could reach was ${x.mine}.`}</li>`)}</div></div>`).join('')}</div>
${score < 100 ? `<details class="gx-best"><summary>🏆 The campaign to 100</summary><div class="gx-feed gx-bpf">${bp.map((i, k) => `<div class="gx-fi"><span>Round ${k + 1}${(i >= 0 ? path.includes(i) : path[k] === i) ? '<span class="gx-bpok" title="You made this move">✅</span>' : ''}</span><div class="gx-fib"><div class="gx-fih"><b class="gx-fitt">${esc(mcPicked(d, i))}</b></div>${mcWhy(d, bp.slice(0, k), i)}</div></div>`).join('')}</div></details>` : ''}
${r.fill || r.cut ? `<p class="gx-sub">Roster cleanup was done for you: ${r.fill ? `${r.fill} minimum signing${r.fill > 1 ? 's' : ''}` : ''}${r.fill && r.cut ? ' and ' : ''}${r.cut ? `${r.cut} waiver${r.cut > 1 ? 's' : ''} (their pay still counts)` : ''}, to land at 14 to 15 players.</p>` : ''}
<div class="gx-row" style="justify-content:center;gap:10px;margin-top:14px"><button class="gx-btn" type="button" data-act="newprac">🎲 ${d.prac ? 'Another' : 'Practice a'} random situation</button><a class="gx-btn" href="play">🏀 Deadline Run ▸</a></div>
<p class="gx-sub" style="text-align:center">${d.prac ? 'Practice runs are random and only for you. The daily is the one everyone gets.' : `A new situation every day. Come back tomorrow, or practice on random ones.`}</p></div></div>`;
}
function dailyBar() {
  teamTheme(G.team);
  const t = G.team, T = D.teams[t], d = G.daily, K = DKIND[d.kind], st = dStatus(), used = dMoves();
  return `<div class="gx-top gx-dtop"><div class="gx-id"><span class="gx-logo">${t}</span><div><b>${esc(NM[t])}</b><span>${d.prac ? '<i class="gx-pracc">🎲 PRACTICE</i>' : dLab(d)} · ${K.ic} ${K.t}</span></div></div>
<div class="gx-clock"><b class="${st.solved ? 'pos' : ''}">${st.solved ? '✅ ' : ''}${esc(K.goal(d))}</b><span>${esc(st.now)}</span></div>
<div class="gx-dmv" aria-label="${used} of ${DMAX} moves used">${Array.from({ length: DMAX }, (_, i) => `<i class="${i < used ? 'on' : ''}"></i>`).join('')}<span>${dLeft()} move${dLeft() === 1 ? '' : 's'} left</span></div>
<div class="gx-acts"><button class="gx-btn pri${used ? ' gx-blink' : ''}" type="button" data-act="finish">🏁 Lock in and grade</button></div></div>
<nav class="gx-tabs" role="tablist">${TABS.filter(x => DTABS.includes(x[0])).map(([k, l]) => `<button type="button" role="tab" aria-selected="${tab === k}" class="${tab === k ? 'on' : ''}" data-tab="${k}">${l}</button>`).join('')}</nav><div class="gx-status" id="gm-clock" aria-live="polite"></div>`;
}
const DTABS = ['home', 'roster', 'trade', 'fa', 'cap'];
const vChip = v => `<span class="gx-vc ${v >= .15 ? 'g' : v >= -.05 ? 'y' : 'r'}" title="${v >= 0 ? '+' : '−'}${Math.abs(v).toFixed(2)} of a 1st">${vm(v)}</span>`;
const vBoth = v => `${vm(v)} <small>(${v >= 0 ? '+' : '−'}${Math.abs(v).toFixed(2)} of a 1st)</small>`;
function dailyHome(sc) {
  const d = G.daily, K = DKIND[d.kind], T = D.teams[G.team], st = dStatus(), mv = G.events.filter(e => !e.ai && MOVE_K.includes(e.kind)), v = mv.reduce((a, e) => a + moveVal(e), 0);
  const line = d.kind === 'tax' ? D.tax : d.kind === 'a2' ? D.a2 : null;
  const help = line && !st.solved ? capHelp(line) : d.kind === 'star' && !st.solved ? `<div class="gx-row"><button class="gx-btn pri" type="button" data-act="dshop" data-n="${esc(d.star)}">🔎 Shop ${esc(d.star)}</button></div>` : '';
  const rmx = Math.max(15, T.ros_max || 15), rfix = T.roster > rmx ? T.roster - rmx : T.roster < 14 ? 14 - T.roster : 0;
  const rwarn = rfix ? `<p class="gx-dwarn">⚠️ Roster is at ${T.roster}: ${T.roster > rmx ? `waive ${rfix}` : `sign ${rfix} (the minimum is fine)`} before you lock in. That doesn't use a move, but ${T.roster > rmx ? 'the dead money and the value you give up still count' : 'it still counts toward your value'}.</p>` : '';
  const plan = { Buy: ['🏆 Win now', 'Title odds and this season\'s wins count most. Picks and future money only count as the price you pay.'], Hold: ['⚖️ Stay flexible', 'This season and the future count about the same. Don\'t overpay either way.'], Sell: ['🌱 Build for later', 'Picks, young players on good contracts and saving money count most. This season\'s wins don\'t count.'] }[T0.stance] || ['', ''];
  return `<div class="gx-dhero"><span class="gx-dk">${K.ic}</span><div><h2>${K.t}</h2><p>${esc(K.story(d, Object.assign({}, T, { pay: d.pay0 })))}</p></div></div>
<div class="gx-drules">
<div class="${st.solved ? 'ok' : ''}"><span>1 · Your job</span><b>${st.solved ? '✅ ' : ''}${esc(K.goal(d))}</b><i>${esc(st.now)}</i><small>Not fixed? Your score can't go above 55.</small></div>
<div class="${dLeft() ? '' : 'ok'}"><span>2 · Moves</span><b>${dMoves()} of ${DMAX} used</b><i>${dLeft() ? `${dLeft()} left: ` : 'all used: '}trades, buyouts, signings above the minimum</i><small>Waivers and minimum signings are free, so you can always fix your roster.</small></div>
<div><span>3 · Graded on</span><b>${plan[0]}</b><i>your team's plan</i><small>${plan[1]}</small></div>
<div><span>4 · Before you lock in</span><b>${14}–${rmx} players</b><i>now ${T.roster}</i><small>No games get played. Fix it, then get as much value as you can: you're graded against the best line we found today. Within ${vm(DTOL).replace('+', '')} of it is 100.</small></div>
</div>
<div class="gx-two"><div>${card('The job', `<div class="gx-goal${st.solved ? ' ok' : ''}"><div class="gx-gh"><span>${st.solved ? '✅' : K.ic}</span><b>${esc(K.goal(d))}</b><i>${esc(st.now)}</i></div></div>${rwarn}${help}`)}</div>
<div>${card('Your moves', mv.length ? `<div class="gx-feed">${mv.map(e => `<div class="gx-fi"><span>${vChip(moveVal(e))}</span><p>${gPill(e)}${esc(e.text)}</p></div>`).join('')}</div><div class="gx-kv"><span>Value so far</span><b class="${v > .005 ? 'pos' : v < -.005 ? 'neg' : ''}">${vBoth(v)}</b></div>` : '<p class="gx-sub">No moves yet. Value is what your side comes out ahead, by your plan, in dollars ($20M is about one 1st).</p>', `<span class="gx-sub">${dMoves()} of ${DMAX}</span>`)}
${card('Your team', `<div class="gx-kv"><span>Payroll</span><b>${m1(d.pay0)} → ${m1(T.pay)}</b><span>Status</span><b>${E.status(T.pay, xa(T))}</b><span>Roster</span><b>${T.roster} of ${Math.max(15, T.ros_max || 15)}</b><span>Title odds</span><b>${pc(sims().all.title1)}</b></div>`)}</div></div>
<p class="gx-sub" style="text-align:center;margin-top:14px">${d.prac ? `<a href="daily?practice" data-act="newprac">🎲 New practice situation</a> · <a href="daily">📅 Back to today's daily</a>` : `Want more? <a href="daily?practice" data-act="newprac">🎲 Practice on a random situation</a> any time. Today's daily stays saved.`}</p>`;
}
function curveSvg(field, me, best, col) {
  const W = 320, H = 92, bw = 4, xs = Array.from({ length: 101 }, (_, i) => i), dens = xs.map(x => field.reduce((a, s) => a + Math.exp(-.5 * ((x - s) / bw) ** 2), 0));
  const mx = Math.max(...dens) || 1, X = x => 10 + x / 100 * (W - 20), Y = y => H - 18 - y / mx * (H - 30);
  const path = xs.map((x, i) => `${i ? 'L' : 'M'}${X(x).toFixed(1)},${Y(dens[i]).toFixed(1)}`).join(''), fill = path + `L${X(100)},${H - 18}L${X(0)},${H - 18}Z`;
  const mk = (s, lab, c, dy) => `<line x1="${X(s)}" x2="${X(s)}" y1="10" y2="${H - 18}" stroke="${c}" stroke-width="2"${lab === 'Best' ? ' stroke-dasharray="3 3"' : ''}/><text x="${X(s) + (s >= 88 ? -4 : s <= 12 ? 4 : 0)}" y="${dy}" text-anchor="${s >= 88 ? 'end' : s <= 12 ? 'start' : 'middle'}" font-size="10" font-weight="700" fill="${c}">${lab} ${s}</text>`;
  return `<svg class="gx-curve" viewBox="0 0 ${W} ${H}" role="img" aria-label="Score spread of 400 simulated GMs, you scored ${me}"><path d="${fill}" fill="${col}" opacity=".18"/><path d="${path}" fill="none" stroke="${col}" stroke-width="2"/>${[0, 25, 50, 75, 100].map(x => `<text x="${X(x)}" y="${H - 4}" text-anchor="middle" font-size="9" fill="currentColor" opacity=".55">${x}</text>`).join('')}${best != null && best !== me ? mk(best, 'Best', 'currentColor', 9) : ''}${mk(me, 'You', col, best != null && Math.abs(best - me) < 12 ? 20 : 9)}</svg>`;
}
function dailyScreen() {
  teamTheme(G.team); const ob = $('#gx-deal'); if (ob) ob.className = '';
  const d = G.daily, K = DKIND[d.kind], T = D.teams[G.team], st = dStatus(), mv = G.events.filter(e => !e.ai && MOVE_K.includes(e.kind));
  const vb = d.best ? d.best.v : null, v = mv.reduce((a, e) => a + moveVal(e), 0), score = dRel(v, st.solved, vb), L = scoreLetter(score), f = (d.field || []).map(x => Array.isArray(x) ? dRel(x[0], !!x[1], vb) : x), col = TCOL[G.team] ? tLift(G.team) : '#ff8a3d';
  const pct = f.length ? Math.round(100 * (f.filter(x => x < score).length + .5 * f.filter(x => x === score).length) / f.length) : null, bs = d.best ? 100 : null;
  const fr = mv.filter(e => !isMove(e)).length, sq = (mv.filter(isMove).map(e => { const x = moveVal(e); return x >= .15 ? '🟩' : x >= -.05 ? '🟨' : '🟥' }).join('') || '⬜') + (fr ? ` ✂️${fr}` : '');
  const share = `War Room ${d.prac ? 'practice' : `Daily ${dDate(d)}`} 🏀\n${K.ic} ${K.t}: ${NM[G.team]}\n${score}/100 (${L}) ${st.solved ? '✅ fixed' : '❌ not fixed'} in ${dMoves()} move${dMoves() === 1 ? '' : 's'}\n${sq}${pct != null ? `\nBetter than ${pct}% of simulated GMs` : ''}\nwarroomhoops.com/daily`;
  $('#gm').innerHTML = `<div class="gx"><div class="gx-dres" style="--tc:${col}">
<div class="gx-dres-h"><span class="gx-logo">${G.team}</span><div><b>War Room ${d.prac ? 'practice' : `Daily ${dDate(d)}`}</b><small>${K.ic} ${K.t} · ${esc(NM[G.team])}</small></div></div>
${d.prac ? '<p class="gx-pracb">🎲 PRACTICE RUN · random situation, just for you · not today\'s daily, so there\'s nothing to share</p>' : ''}<div class="gx-dres-s"><b>${score}</b><i>/100</i><span class="gx-letter g-${L[0]}">${L}</span></div>
${pct != null ? `<p class="gx-dres-p">Better than <b>${pct}%</b> of 400 simulated GMs who got the same job</p>${curveSvg(f, score, bs, col)}` : ''}
<div class="gx-dres-k"><span>The job</span><b class="${st.solved ? 'pos' : 'neg'}">${st.solved ? '✅' : '❌'} ${esc(K.goal(d))} · ${esc(st.now)}</b><span>Value added</span><b class="${v > .005 ? 'pos' : v < -.005 ? 'neg' : ''}">${vBoth(v)}</b>${vb != null ? `<span>Best line</span><b>${vBoth(vb)}${st.solved ? (vb - v <= DTOL ? ' · you matched it' : ` · ${vm(vb - v).replace('+', '')} short`) : ''}</b>` : ''}<span>How it's scored</span><b>${st.solved ? `fixed: 100 if you're within ${vm(DTOL).replace('+', '')} of the best line, less the further behind` : 'not fixed: capped at 55'}</b><span>Payroll</span><b>${m1(d.pay0)} → ${m1(T.pay)}</b></div>
<h4 class="gx-h4">Your moves</h4>${mv.length ? `<div class="gx-feed">${mv.map(e => `<div class="gx-fi"><span>${vChip(moveVal(e))}</span><p>${gPill(e)}${esc(e.text)}</p></div>`).join('')}</div>` : '<p class="gx-sub">You stood pat.</p>'}
${d.best ? `<details class="gx-best"${score < bs ? '' : ' open'}><summary>🏆 The best line we found: <b>${bs}</b>${score >= 100 ? ' · you matched it' : ''}</summary><div class="gx-feed">${d.best.moves.map(m => `<div class="gx-fi"><span>${vChip(m.v)}</span><p>${gTag(m.v)}${esc(m.text)}</p></div>`).join('')}${d.best.fill ? `<div class="gx-fi"><span>➕</span><p>Sign ${d.best.fill} free agent${d.best.fill > 1 ? 's' : ''} to the minimum to get back to 14.</p></div>` : ''}${d.best.cut ? `<div class="gx-fi"><span>✂️</span><p>Waive your ${d.best.cut} cheapest player${d.best.cut > 1 ? 's' : ''} to get back under the roster max.</p></div>` : ''}</div><p class="gx-sub">Our search tried every combo of up to ${DMAX} fair offers teams would make for your players today. Your own trades can beat it: it doesn't build deals for other teams' players.</p></details>` : ''}
<div class="gx-row" style="justify-content:center;gap:10px;margin-top:14px">${d.prac ? '' : `<button class="gx-btn pri" type="button" data-act="share" data-s="${esc(share)}">📋 Copy result</button>`}<button class="gx-btn" type="button" data-act="newprac">🎲 ${d.prac ? 'Another' : 'Practice a'} random situation</button><a class="gx-btn" href="play">🏀 Deadline Run ▸</a></div>
<p class="gx-sub" style="text-align:center">${d.prac ? 'Practice runs are random and only for you. The daily is the one everyone gets.' : `A new situation every day. Come back tomorrow, or practice on random ones.`}</p></div></div>`;
}

// ---------- one set of listeners for the whole page (so redraws never lose them) ----------
function onClick(ev) {
  const tq = ev.target.closest('[data-act="term"]'); if (tq) { ev.preventDefault(); ev.stopPropagation(); termPop(tq); return }
  if (!ev.target.closest('#gx-term')) { const o = $('#gx-term'); if (o) o.classList.remove('on') }
  const tb = ev.target.closest('[data-tab]'); if (tb && !busy) { setTab(tb.dataset.tab); return }
  const a = ev.target.closest('[data-act]'); if (!a || busy) return;
  const act = a.dataset.act, me = G && G.team;
  if (act === 'take') { a.disabled = true; start(a.dataset.t); return }
  if (act === 'new') { newRun(); return }
  if (act === 'newprac') { try { ['dsco-gm-prac-v1', 'dsco-gm-psnap-v1'].forEach(k => localStorage.removeItem(k)); sessionStorage.removeItem('gx-tab') } catch (e) { } location.href = 'daily?practice'; return }
  if (act === 'tabl') { G.done = false; tab = 'league'; render(); G.done = true; return }
  if (act === 'askok' || act === 'askno') { const o = $('#gx-ask'); if (o) o.className = ''; const f = window.__ask; window.__ask = null; if (act === 'askok' && f) f(); return }
  if (act === 'quit') { askBox(PRACTICE ? 'Drop this one and get a new random situation?' : DAILY ? 'Start today\'s challenge over? Your moves will be undone.' : 'Quit this run? It will be lost.', PRACTICE ? 'New one' : DAILY ? 'Start over' : 'Quit', newRun); return }
  if (act === 'rotp' || act === 'rotm') { const o = rotCur(), n = a.dataset.n; if (act === 'rotp') { if (rotTotal(o) >= 240) { toast('Already at 240. Take a minute from someone first.'); return } if (o[n] >= 48) return; o[n]++ } else { if (!o[n]) return; o[n]-- } G.rot = o; simCache = {}; save(); render(true); return }
  if (act === 'rotreset') { G.rot = {}; G.start = {}; save(); render(true); return }
  if (act === 'dbx') { const o = $('#gx-deal'); if (o) o.className = ''; if (a.dataset.go) setTab(a.dataset.go); return }
  if (act === 'goalsq') { goalsQ = !goalsQ; render(true); return }
  if (act === 'goalshome') { goalsQ = false; setTab('home'); setTimeout(() => { const g = [...document.querySelectorAll('.gx-card h3')].find(h => h.textContent === 'Owner goals'); if (g) g.scrollIntoView({ block: 'start', behavior: 'smooth' }) }, 50); return }
  if (act === 'allin') { askAllIn(); return }
  if (act === 'dumpfind') { const n = a.dataset.n; desk = null; finderMode = 'away'; finderName = n; setTab('trade'); findAway(n); return }
  if (act === 'week') { advance('week'); return }
  if (act === 'game') { advance('game'); return }
  if (act === 'box') { boxOpen = boxOpen === a.dataset.k ? '' : a.dataset.k; render(true); return }
  if (act === 'sim') { askBox('Sim to the deadline? The games get played and the league keeps dealing. You make no more moves.', 'Sim it', () => advance('deadline')); return }
  if (act === 'tipskip') { tipsEnd(); return }
  if (act === 'tipnext') { tipI = (tipI || 0) + 1; if (tipI >= TIPS.length) tipsEnd(); else tips(); return }
  if (act === 'simple') { SIMPLE = !SIMPLE; try { localStorage.setItem('dsco-gm-simple', SIMPLE ? '1' : '0') } catch (e) { } toast(SIMPLE ? 'Simple view on: the deep dive tabs and numbers are tucked away.' : 'Simple view off: every tab and number is back.', 'good'); render(true); return }
  if (act === 'mcprev' && DAILY && G.daily && G.daily.mc) { const d = G.daily, box = $('#gx-mcprev'), raw = a.dataset.i, wide = window.innerWidth >= 1180;
    document.querySelectorAll('.gx-mcwrap .gx-mcin').forEach(e => e.remove()); document.querySelectorAll('.gx-mcpv.on').forEach(e => e.classList.remove('on'));
    if (raw === 'x' || a.classList.contains('was')) { box.innerHTML = '<p class="gx-sub">Tap “See new lineup” on a trade to see your team after it.</p>'; document.querySelectorAll('.gx-mcpv.was').forEach(e => e.classList.remove('was')); return }
    document.querySelectorAll('.gx-mcpv.was').forEach(e => e.classList.remove('was')); a.classList.add('on', 'was'); const h = mcSide(d, mcPath(d), +raw);
    if (wide) box.innerHTML = h; else { const el = document.createElement('div'); el.className = 'gx-mcin'; el.innerHTML = h; a.parentNode.appendChild(el) } return }
  if (DAILY && G.daily && G.daily.mc && !G.done && /^pl(mode|slot|tab|new|open|go)$/.test(act)) { const d = G.daily, i = +a.dataset.i; d.pnote = '';
    if (act === 'plmode') { if (d.mode || d.picks.length || !canPlan(d)) return; d.mode = a.dataset.m === 'plan' ? 'plan' : 'blind'; if (d.mode === 'plan') { d.plans = [[]]; d.pcur = 0; d.pat = 0 } save(); render(true); return }
    if (!planning(d)) return; const p = planNow(d);
    if (act === 'plopen') d.popen = d.popen === i ? null : i;
    else { d.popen = null;
      if (act === 'plslot' && i <= p.length) d.pat = i;
      if (act === 'pltab' && d.plans[i]) { d.pcur = i; d.pat = d.plans[i].length }
      if (act === 'plnew' && d.plans.length < PLANS_MAX) { d.plans.push([]); d.pcur = d.plans.length - 1; d.pat = 0 }
      if (act === 'plgo') { if (p.length !== DMAX || planAt(d) !== DMAX) return; d.picks = p.slice(); G.done = true; save(); render(true); window.scrollTo(0, 0); return } }
    save(); render(true); return }
  if (act === 'mcpick' && DAILY && G.daily && G.daily.mc && !G.done && planning(G.daily)) { const d = G.daily, i = +a.dataset.i, p = planNow(d), k = planAt(d), pre = p.slice(0, k); if (k >= DMAX || (i >= 0 && !(d.mc.tree[pre.join(',')] || []).includes(i))) return;
    d.popen = null; d.pnote = ''; if (p[k] !== i) { if (p.length > k + 1) d.pnote = `You changed round ${k + 1}, so ${p.length > k + 2 ? 'the later rounds' : `round ${k + 2}`} cleared. Those offers depended on it.`; d.plans[d.pcur] = pre.concat([i]) }
    d.pat = k + 1; save(); render(true); return }
  if (act === 'mcpick' && DAILY && G.daily && G.daily.mc && !G.done) { const d = G.daily, i = +a.dataset.i; if (canPlan(d) && !d.mode && !d.picks.length) return; if (i >= 0 && !(d.mc.tree[d.picks.join(',')] || []).includes(i)) return; d.picks.push(i); const fin = d.picks.length >= DMAX; if (fin) G.done = true; save(); render(true); if (fin) window.scrollTo(0, 0); return }   // 12/6 Jacob: the report opens at the top (grade, bell curve)
  if (act === 'finish' && DAILY) { const T = D.teams[me], rmx = Math.max(15, T.ros_max || 15); if (T.roster < 14 || T.roster > rmx) { toast(`Roster is at ${T.roster}. End at 14 to ${rmx}: ${T.roster < 14 ? 'sign a free agent' : 'waive someone'} first.`, 'bad'); return }
    askBox(dStatus().solved ? 'Lock in your moves and see your score?' : `The job isn't done (${dStatus().now}), so your score is capped at 55. Lock in anyway?`, 'Lock in', () => { G.done = true; save(); render(); window.scrollTo(0, 0) }); return }
  if (act === 'dshop') { const n = a.dataset.n; rosterOpen = n; setTab('roster'); shopHim(n); return }
  if (act === 'finish') {
    const ros = D.teams[me].roster, open = days(G.date, DEADLINE) > 0;
    const rmx = Math.max(15, D.teams[G.team].ros_max || 15);   // hardship / 10 day spots count as legal
    if (ros < 14 || ros > rmx) { toast(`Roster is at ${ros}. Teams carry 14 to ${rmx}: ${ros < 14 ? 'sign a free agent' : 'waive someone'} first.`, 'bad'); return }
    askBox(open ? 'Finish now? The rest of the games get played and the league keeps dealing until the deadline. Then your grade is revealed.' : 'Reveal your final grade?', open ? 'Finish' : 'Reveal', () => { (async () => { if (open) await advance(true); G.done = true; save(); render() })() }); return;
  }
  if (act === 'oa') { const o = G.offers[+a.dataset.i]; G.offers.splice(+a.dataset.i, 1); commitTrade(o.st, `Accepted ${o.from}'s offer.`); toast('Deal done.', 'good'); return }
  if (act === 'ocshow') { const o = G.offers[+a.dataset.i]; o.showC = !o.showC; o._opts = null; render(true); return }
  if (act === 'oc') { doCounter(+a.dataset.i, +a.dataset.j); return }
  if (act === 'dir') { if (dirLocked() || G.dir) return; G.dir = a.dataset.d; save(); location.reload(); return }
  if (act === 'cc') { if (G.callO) counterOn(G.callO, +a.dataset.j, () => { }); return }
  if (act === 'ca') { const o = G.callO; if (!o) return; G.callO = null; G.answer = ''; commitTrade(o.st, `Accepted ${o.from}'s offer.`); toast('Deal done.', 'good'); return }
  if (act === 'cdec') { G.callO = null; G.answer = ''; desk = null; save(); render(); toast('Offer declined.'); return }
  if (act === 'answer' || act === 'ignore') { const r = $('#gx-ring'); if (r) r.className = ''; if (act === 'answer') { const o = (G.offers || [])[0]; if (o) { desk = Object.assign(blankSt(G.team, o.from), E.clone(o.st)); desk.cashTo = desk.cashTo || {}; desk.theirs = Object.keys(o.st.sel).sort().join('|'); G.offers.splice(0, 1); G.callO = o; o._opts = null; G.answer = callHtml(o); save() } setTab('trade') } return }
  if (act === 'rcard') { reportCard(); return }
  if (act === 'rccopy' || act === 'rcshare') { const t = window.__rcText || ''; if (act === 'rcshare' && navigator.share) { navigator.share({ title: 'War Room report card', text: t }).catch(() => { }); return } (navigator.clipboard ? navigator.clipboard.writeText(t) : Promise.reject()).then(() => toast('Report card copied.', 'good'), () => toast('Copy failed: select the text and copy it.', 'bad')); return }
  if (act === 'dshare') { navigator.share({ text: a.dataset.s }).catch(() => { }); return }
  if (act === 'share') { const t = a.dataset.s; (navigator.clipboard ? navigator.clipboard.writeText(t) : Promise.reject()).then(() => toast('Copied. Send it to your friends.', 'good'), () => { const ta = document.createElement('textarea'); ta.value = t; document.body.appendChild(ta); ta.select(); try { document.execCommand('copy'); toast('Copied. Send it to your friends.', 'good') } catch (e) { } ta.remove() }); return }
  if (act === 'od') { G.offers.splice(+a.dataset.i, 1); save(); render(true); return }
  if (act === 'ownc') { const b = document.querySelector('.gx-board'); if (b) { b.scrollIntoView({ behavior: 'smooth', block: 'start' }); b.classList.remove('gx-flash'); void b.offsetWidth; b.classList.add('gx-flash') } toast('Change the trade on the board, then press Propose.', 'good'); return }
  if (act === 'oopen') { const o = G.offers[+a.dataset.i]; desk = Object.assign(blankSt(me, o.from), E.clone(o.st)); desk.cashTo = desk.cashTo || {}; desk.theirs = Object.keys(o.st.sel).sort().join('|'); G.answer = ''; setTab('trade'); return }
  if (act === 'ropen') { const n = a.dataset.n; rosterOpen = rosterOpen === n ? null : n; shopOut = ''; render(true); return }
  if (act === 'shop') { ev.stopPropagation(); shopHim(a.dataset.n); return }
  if (act === 'block') { ev.stopPropagation(); const n = a.dataset.n, add = !onBlock(n); G.block = (G.block || []).filter(x => x !== n); if (add) G.block.push(n); save(); render(true); toast(add ? `🏷️ ${n} is on the trade block. Expect more calls about him.` : `${n} is off the trade block.`, add ? 'good' : ''); return }
  if (act === 'shopload') { const o = window.__shop[+a.dataset.i]; desk = Object.assign(blankSt(me, o.b), E.clone(o.st)); desk.cashTo = desk.cashTo || {}; if (DAILY) desk.theirs = Object.keys(o.st.sel).sort().join('|'); G.answer = ''; shopOut = ''; finderOut = ''; setTab('trade'); return }
  if (act === 'buyout') {
    ev.stopPropagation(); if (dGuard()) return; const p = E.findP(me, a.dataset.n), pre = p.sal, b = applyBuyout(me, p.name);
    G.events.push({ kind: 'buyout', name: p.name, date: G.date, text: `Bought out ${p.name}: he gave back ${m1(b.gb)}, ${m1(p.sal)} stays on the cap.`, note: `${f1(b.dNet)} per 100 on paper. Value ${sm(b.sur)}.`, mine: { sur: b.sur, pkv: 0, mon: 0 } });
    rosterOpen = null; save(); render(true); buyoutBox(p, b, pre); return;
  }
  if (act === 'waive') {
    ev.stopPropagation(); const p = E.findP(me, a.dataset.n), w = waiveInfo(p);
    applyWaive(me, p.name);
    G.events.push({ kind: 'waive', name: p.name, date: G.date, text: `Waived ${p.name} (${m1(p.sal)} stays on the cap).`, note: `${f1(w.dNet)} per 100 on paper. Value ${sm(w.sur)}: you still pay him and get nothing back.`, mine: { sur: w.sur, pkv: 0, mon: 0 } });
    rosterOpen = null; save(); render(true); waiveBox(p); return;
  }
  if (act === 'partner') { desk = blankSt(me, a.dataset.t); G.answer = ''; render(); window.scrollTo(0, 0); return }
  if (act === 'bid') { desk = blankSt(me, a.dataset.t); desk.sel[E.key('p', a.dataset.t + '~' + a.dataset.n)] = 1; G.answer = ''; setTab('trade'); return }
  if (act === 'close') { desk = null; G.answer = ''; G.callO = null; render(); return }
  if (act === 'clear') { desk = blankSt(desk.teams[0], desk.teams[1]); G.answer = ''; render(true); return }
  if (act === 'rsort') { const k = a.dataset.s; if (RS.k === k) RS.d = -RS.d; else { RS.k = k; RS.d = k === 'name' ? 1 : -1 } render(true); return }
  if (act === 'asort') { aSort = a.dataset.s; render(true); return }
  if (act === 'stview') { stView = a.dataset.s; render(true); return }
  if (act === 'stsort') { stSort[stView] = a.dataset.s; render(true); return }
  if (act === 'fix') { const f = (window.__fix || [])[+a.dataset.i]; if (f) { desk = f.st; desk.cashTo = desk.cashTo || {}; G.answer = ''; render(true) } return }
  if (act === 'tdeals') { teamDeals = { t: a.dataset.t, list: null }; render(true); setTimeout(() => { teamDeals.list = findTeamDeals(a.dataset.t); render(true) }, 20); return }
  if (act === 'tdload') { const d = (teamDeals && teamDeals.list || [])[+a.dataset.i]; if (d) { desk = Object.assign(blankSt(G.team, teamDeals.t), E.clone(d.st)); desk.cashTo = desk.cashTo || {}; G.answer = ''; render(true) } return }
  if (act === 'atab') { G.atab = G.atab || {}; G.atab[a.dataset.t] = a.dataset.v; render(true); return }
  if (act === 'side') { G.side = a.dataset.t; render(true); return }
  if (act === 'tog') { const k = a.dataset.k; if (desk.sel[k]) { delete desk.sel[k]; delete desk.prot[k]; delete desk.swap[k]; delete desk.dest[k] } else desk.sel[k] = 1; G.answer = ''; render(true); return }
  if (act === 'drop3') { const t = desk.teams.pop(); Object.keys(desk.sel).forEach(k => { if (k.startsWith('p:' + t + '~') || (k[0] === 'k' && E.PK[k.slice(2)].owner === t)) delete desk.sel[k] }); desk.dest = {}; desk.cashTo = {}; delete desk.cash[t]; render(true); return }
  if (act === 'propose') { offer(desk); return }
  if (act === 'acc') { const c = window.__counter, no = c.st.teams.filter(t => t !== me); commitTrade(c.st, `${no.join(' and ')} countered (${c.add[0].toLowerCase() + c.add.slice(1)}) and you accepted.`); toast('Deal done.', 'good'); return }
  if (act === 'dec') { G.answer = ''; render(true); return }
  if (act === 'find') { findPackages(); return }
  if (act === 'fmode') { finderMode = a.dataset.s; finderOut = ''; render(true); return }
  if (act === 'findaway') { findAway($('#gm-away').value); return }
  if (act === 'fasort') { const k = a.dataset.s; if (FS.k === k) FS.d = -FS.d; else { FS.k = k; FS.d = (k === 'name' || k === 'age' || k === 'ask') ? 1 : -1 } render(true); return }
  if (act === 'sopen') { const f = D.fa.find(x => x.name === a.dataset.n), ways = signWays(me, f), how = f.ask > f.full + .01 ? (ways.find(w => w[0] !== 'min') || ways[0])[0] : 'min'; signing = { name: f.name, how, salary: how === 'min' ? f.full : f.ask, years: 1 }; render(true); const b = $('#gm-signbox'); if (b) b.scrollIntoView({ behavior: 'smooth', block: 'center' }); return }
  if (act === 'sx') { signing = null; render(true); return }
  if (act === 'sgo') { doSign(); return }
}
function onChange(ev) {
  const e = ev.target, me = G && G.team; if (!G) return;
  if (e.dataset.rot) { const o = rotCur(); o[e.dataset.rot] = Math.max(0, Math.min(48, +e.value || 0)); const t = rotTotal(o); if (t > 240) o[e.dataset.rot] -= t - 240; G.rot = o; simCache = {}; save(); render(true); return }
  if (e.dataset.start) { G.start = Object.assign({}, starters()); const n = e.value, sl = e.dataset.start, prev = G.start[sl], other = SLOTS.find(x => x !== sl && G.start[x] === n); if (other) G.start[other] = prev; G.start[sl] = n; save(); render(true); return }
  if (e.dataset.act === 'fasigned') { faShowSigned = e.checked; render(true); return }
  if (e.id === 'gm-stteam') { stTeam = e.value; render(true); return }
  if (e.id === 'gm-add3' && e.value) { desk.teams.push(e.value); render(true); return }
  if (e.dataset.dest) { desk.dest[e.dataset.dest] = e.value; render(true); return }
  if (e.dataset.prot) { const v = +e.value; if (v) desk.prot[e.dataset.prot] = v; else delete desk.prot[e.dataset.prot]; render(true); return }
  if (e.dataset.swap) { if (e.value) desk.swap[e.dataset.swap] = e.value; else delete desk.swap[e.dataset.swap]; render(true); return }
  if (e.dataset.cash) { const v = Math.max(0, +e.value || 0); if (v) desk.cash[e.dataset.cash] = v; else delete desk.cash[e.dataset.cash]; G.moreOpen = true; render(true); return }
  if (e.dataset.cto) { if (e.value) desk.cashTo[e.dataset.cto] = e.value; else delete desk.cashTo[e.dataset.cto]; render(true); return }
  if (e.id === 'gm-tpe') { const v = +e.value; if (v < 0) delete desk.tpe[me]; else desk.tpe[me] = v; render(true); return }
  if (e.id === 'gm-how') { const f = D.fa.find(x => x.name === signing.name); signing.how = e.value; if (signing.how === 'min') { signing.salary = f.full; signing.years = Math.min(signing.years, 2) } else if (signing.salary < f.ask) signing.salary = f.ask; if (signing.how === 'bae') signing.years = Math.min(signing.years, 2); render(true); return }
  if (e.id === 'gm-sal') { signing.salary = Math.max(0, +e.value || 0); render(true); return }
  if (e.id === 'gm-yrs') { signing.years = +e.value; render(true); return }
}
function onToggle(ev) { const d = ev.target; if (d.classList && d.classList.contains('gx-more')) G.moreOpen = d.open; if (d.classList && d.classList.contains('gx-whyd') && !d.closest('.me')) G.whyOpen = d.open }
function findPackages() {
  const me = G.team, m = ($('#gm-q').value || '').match(/^(.*) \(([A-Z]{3})\)$/), out = $('#gm-shopout'), tgt = m && E.findP(m[2], m[1]), firsts = $('#gm-f').checked;
  if (!tgt) { out.innerHTML = '<p class="gx-sub">Pick a player from the list.</p>'; return }
  out.innerHTML = '<p class="gx-sub">Building packages…</p>';
  setTimeout(() => {
    const ds = E.findDeals(me, tgt, firsts).filter(d => d.st.date <= G.date && legalAll(d.st, d.r) && !userBlock(d.st, d.r));
    if (!ds.length) { out.innerHTML = `<div class="gx-none"><b>No trades found</b></div><p class="gx-sub">No legal package gets ${tgt.team} to a yes${firsts ? '' : ' without your firsts (try allowing them)'}. ${tgt.elig && tgt.elig > G.date ? `He can't be traded until ${fmtD(tgt.elig)}. ` : ''}You can still build one by hand: pick ${esc(NM[tgt.team])} below.</p>`; return }
    window.__pk = ds;
    out.innerHTML = '<div class="gx-offers">' + ds.map((d, i) => { const s = d.r[me].s; const send = s.outP.map(p => `${p.name} (${ov(p)})`).concat(s.pkOut.map(e => shortPick(e.label))).join(' + ') || 'nothing (into your trade exception)';
      return `<div class="gx-offer"><span class="gx-logo sm">${tgt.team}</span><span><b>You send ${esc(send)}</b><small>${tgt.team} would say yes · ${dealWord(d.r[me].gain.total)} for you${winShort(d.r[me])}</small></span><button class="gx-btn" type="button" data-pk="${i}">Put on the table</button></div>` }).join('') + '</div>';
    out.querySelectorAll('[data-pk]').forEach(b => b.onclick = () => { desk = Object.assign(blankSt(me, tgt.team), E.clone(window.__pk[+b.dataset.pk].st)); desk.cashTo = desk.cashTo || {}; G.answer = ''; render(); window.scrollTo(0, 0) });
  }, 20);
}
function doSign() {
  if (signing && signing.how !== 'min' && dGuard()) return;
  const me = G.team, T = D.teams[me], f = D.fa.find(x => x.name === signing.name), msg = $('#gm-smsg');
  if (signing.how !== 'min' && signing.salary < f.ask - 1e-9) { msg.innerHTML = `<p class="neg">${esc(f.name)} turns it down: he wants ${m1(f.ask)} a year.</p>`; return }
  if (signing.how === 'min' && f.ask > f.full + .01) { msg.innerHTML = `<p class="neg">${esc(f.name)} turns down the minimum: he wants ${m1(f.ask)} a year.</p>`; return }
  const payB = T.pay, taxB = E.tax(T.pay - D.tax, !!T.rep), ev = { kind: 'sign', name: f.name, how: signing.how, salary: signing.salary, years: signing.years, date: G.date };
  const mleType = (T.mle || {}).type, { p, c, dn } = applySign(me, ev), taxA = E.tax(T.pay - D.tax, !!T.rep);
  const via = { min: 'a minimum deal', mle: `the ${mleType}`, bae: 'the bi-annual exception', room: 'cap room' }[signing.how];
  ev.text = `Signed ${f.name} with ${via}: ${m1(signing.salary)} a year, ${signing.years} year${signing.years > 1 ? 's' : ''} (${m1(c.hit)} on this season's cap).`;
  ev.note = `${f1(dn)} per 100 on paper${taxA > taxB ? `, adds ${m1(taxA - taxB)} of luxury tax` : ''}${p.surplus < -0.05 ? `, paid ${sm(-p.surplus)} more than he asked` : ''}${c.hard && T.hard_cap === c.hard ? `. Hard capped at ${m1(c.hard)}` : ''}.`;
  ev.mine = { sur: p.surplus, pkv: 0, mon: taxB - taxA };
  G.events.push(ev); signing = null; save(); render(true); signBox(ev, p, c, payB, taxB, taxA, via);
}
let signing = null;

// ---------- boot: replay the run on the locked data ----------
document.addEventListener('input', ev => { const e = ev.target; if (!e.dataset || !e.dataset.rot) return;
  const all = [...document.querySelectorAll('input[data-rot]')], others = all.filter(x => x !== e).reduce((a, x) => a + (+x.value), 0);
  if (+e.value + others > 240) e.value = 240 - others;
  const m = document.querySelector(`[data-rm="${CSS.escape(e.dataset.rot)}"]`); if (m) m.textContent = e.value;
  const tot = others + (+e.value), box = $('#gm-rtot'); if (box) { box.className = 'gx-rtot ' + (tot === 240 ? 'ok' : 'off'); box.querySelector('b').textContent = `${tot} of 240 minutes`; box.querySelector('span').textContent = tot === 240 ? '✓ Adds up' : `${240 - tot} left to hand out. Until it's exactly 240 your games use the suggested minutes.`; box.querySelector('i').style.setProperty('--w', Math.min(100, tot / 2.4) + '%') } });
// drag to swap in the rotation (Jacob 12/4: drag instead of dropdowns). Pointer events, so it works with a mouse or a finger
function rotSwap(a, b) {
  if (!a || !b || a === b) return; const st = Object.assign({}, starters()), sa = SLOTS.find(x => st[x] === a), sb = SLOTS.find(x => st[x] === b);
  if (!sa && !sb) { toast('Drag onto a starter to put him in the starting five.'); return }
  if (sa) st[sa] = b; if (sb) st[sb] = a; G.start = st; save(); render(true);
}
(function () { let drag = null;
  document.addEventListener('pointerdown', ev => { const h = ev.target.closest && ev.target.closest('[data-drag]'); if (!h || busy) return; ev.preventDefault();
    const g = document.createElement('div'); g.className = 'gx-ghost'; g.textContent = h.dataset.drag; document.body.appendChild(g);
    drag = { n: h.dataset.drag, g, row: h.closest('[data-row]') }; drag.row.classList.add('gx-dragging'); move(ev) });
  const over = ev => { const el = document.elementFromPoint(ev.clientX, ev.clientY); return el && el.closest('#gm [data-row]') };
  function move(ev) { if (!drag) return; drag.g.style.left = ev.clientX + 12 + 'px'; drag.g.style.top = ev.clientY + 8 + 'px'; document.querySelectorAll('.gx-dropon').forEach(x => x.classList.remove('gx-dropon')); const r = over(ev); if (r && r !== drag.row) r.classList.add('gx-dropon') }
  document.addEventListener('pointermove', move);
  document.addEventListener('pointerup', ev => { if (!drag) return; const r = over(ev), n = drag.n; drag.g.remove(); drag.row.classList.remove('gx-dragging'); document.querySelectorAll('.gx-dropon').forEach(x => x.classList.remove('gx-dropon')); drag = null; if (r) rotSwap(n, r.dataset.row) });
})();
// One More (mockup, 12/26). Runs inside gm.js, on the live trade engine: same yes or no math, same cap rules.
let omBase = {};   // each team's strength and direction before the first trade
const OM0 = JSON.stringify([D.teams, D.players, D.picks]);
function omReset(t, seed) { const [a, b, c] = JSON.parse(OM0); D.teams = a; D.players = b; D.picks = c; E.reindex(); omBase = {}; DA = {}; DI = {}; simCache = {};
  G = { team: t, seed: seed + t, date: D.asof, began: D.asof, events: [], offers: [], results: {}, done: false }; T0 = JSON.parse(JSON.stringify(D.teams[t])) }
const omFirst = e => e.p && e.p.rd === 1, omBad = p => (G && G.sent && G.sent[p.name]) || p.dead || p.out || p.ntc || (p.elig && p.elig > D.asof) || !(p.sal >= 1);
// your score (Jacob 12/28): what the trade is worth to THIS team today, in the engine's own units (1 = an average 1st, shown as 2.0, so one decimal is enough (Jacob 12/28)).
// Same math the other teams answer with, without their haggling (stay put, core player, wants extra). Wins now count more the closer you are to contending,
// and a team trying to win minds the tax and the aprons less. The three weights in omWt are design choices, not tested ones
const omWt = t => { const s = D.teams[t].stance; return { mon: s === 'Buy' ? .6 : s === 'Sell' ? 1.15 : .9, room: s === 'Buy' ? .6 : 1 } };
const OMY = { 'Players': 'Talent', 'Contracts (role players)': 'Contracts', 'Draft picks': 'Picks', 'Money (tax saved + cash)': 'Money', 'Room under the tax and aprons': 'Cap Lines', 'Roster spots': 'Roster Spots', 'No minutes at his spot': 'Playing Time', 'Skill fit': 'Skill Fit' };
// 12/28, checked on 366 real trades (Research/trade_value/winweight.py, downgrade.py): an extra bonus for wins made it worse at telling real trades from fake ones,
// since a contender's talent value already leans on this season. So wins are shown but not added. A 2nd fits best at .20 to .25 of a 1st.
// Jacob's calls on top, not shown by the data: 2nds count 30% less, a worse player back costs .07 a point (up to 5), and a young team trying to win pays less for 30+ and more for its own 1sts
const omYoung = t => { const L = liveRoster(t).slice().sort((a, b) => ov(b) - ov(a)); return E.nowOf(t) >= .5 && (E.coreAge(t) < 26.5 || L.slice(0, 2).some(p => (p.age || 27) <= 24.5 && ov(p) >= 86)) };
function omVal(r, me) { const W = omWt(me), n = winsOf(r[me], me), y = [], z = r[me].s || r.s || {}, w = E.nowOf(me), pm = 1.2 - .4 * w, yg = omYoung(me), top = a => Math.max(0, ...(a || []).map(ov)), sum = (a, f) => (a || []).reduce((q, x) => q + f(x), 0), rd = e => (e.p && e.p.rd) || 1;
  const adj = { 'Draft picks': -.3 * pm * (sum(z.pkIn, e => rd(e) === 2 ? e.v : 0) - sum(z.pkOut, e => rd(e) === 2 ? e.v : 0)) - .1 * (1 - w) * (sum(z.pkIn, e => rd(e) === 1 ? e.v : 0) - sum(z.pkOut, e => rd(e) === 1 ? e.v : 0)) - (yg ? .25 * pm * sum(z.pkOut, e => rd(e) === 1 ? e.v : 0) : 0),
    'Players': ((z.inP || []).length && (z.outP || []).length && (z.pkIn || []).length ? -.07 * Math.max(0, Math.min(5, top(z.outP) - top(z.inP))) : 0) - (yg ? sum(z.inP, p => (p.age || 27) >= 30 ? .2 * Math.max(0, E.playParts(p, w).v) : 0) : 0) };
  r[me].gain.parts.forEach(([k, v]) => { if (OMY[k]) y.push([OMY[k], (v + (adj[k] || 0)) * (k[0] === 'M' ? W.mon : k[0] === 'R' && k[1] === 'o' && k[2] === 'o' ? W.room : 1)]) }); return { v: y.reduce((a, x) => a + x[1], 0), n, y } }
// does it fit what this team is doing? A rebuild doesn't pay for players near 30, and a team trying to win doesn't get worse for a pick (Jacob 12/28)
const omFit = (me, d) => { const s = D.teams[me].stance, ins = [d.p, d.p2].filter(Boolean), q = ins.slice().sort((a, b) => ov(b) - ov(a))[0], out = Math.max(0, ...d.x.map(p => p.age || 27));
  if (s === 'Sell') { if (q && !d.l2 && d.x.length && Math.min(...d.x.map(p => p.age || 27)) <= 23.9 && (q.age || 27) > 26.5) return false; if (q && (q.age || 27) >= (ov(q) >= 84 ? 27.5 : 25) && d.l.some(k => k.rd === 1)) return false; if (q && (q.age || 27) >= 29.5 && !d.l2 && (q.age || 27) > out - 2) return false; return true }
  return s === 'Buy' ? d.n >= -.25 : d.n >= -1.3 };
// what each turn is made of: Y = they say yes, N = they say no, K = a cap rule blocks it. Every turn is a random draw, no matter how far in you are (Jacob 12/30: you play all 10 anyway, so it doesn't get harder as you go).
// How many yeses there are, how close the nos are to a yes, and how big the trades are all vary. There's always at least one yes when any team has one
function omPlan(rnd) { const k = rnd(), h = rnd(), c = rnd(), [nLo, nHi] = h < .34 ? [-1.1, -.3] : h < .67 ? [-.8, -.15] : [-.5, -.04];
  return { mix: k < .32 ? 'YYN' : k < .4 ? 'YYK' : k < .62 ? 'YNK' : 'YNN', yLo: 0, nLo, nHi, cap: c < .25 ? .5 : c < .5 ? .75 : c < .75 ? 1.05 : 99 } }
let sixC = {}; const omSix = b => sixC[b] || (sixC[b] = liveRoster(b).map(ov).sort((m, n) => n - m)[5] || 80);
const omNever = (me, b, x, ins, l) => { const p = ins[0], q = x.slice().sort((m, n) => ov(n) - ov(m))[0], best = q ? ov(q) : 0;
  // Jacob 12/26 (Bane for Durant): you don't give a prime starter for a 36+ year old unless he's a lot better, and a team trying to win doesn't give up its star for someone worse
  if (q && (p.age || 27) >= 36 && best >= 82 && (q.age || 27) <= 31 && ov(p) < best + 5) return true;
  if (q && (q.age || 27) >= 36 && ov(p) >= 82 && (p.age || 27) <= 31 && best < ov(p) + 5) return true;
  if (D.teams[b].stance === 'Buy' && ov(p) >= 86 && best < ov(p)) return true;
  // a star in his prime goes for a star close to his level, or a rebuild takes two 1sts. An all time great in his last years stays put. Good young players aren't throw ins
  if (ov(p) >= 86 && (p.age || 27) <= 27.9 && best < ov(p) - 2 && !(D.teams[b].stance === 'Sell' && l.filter(q => q.rd === 1).length >= 2)) return true;
  // Jacob 12/26 (Pritchard, Queta): a team trying to win keeps its top six unless it gets someone as good back, and its bargains unless he's clearly better. Picks don't fix that
  if (D.teams[b].stance === 'Buy') { const six = omSix(b); for (const z of ins) { const cheap = ov(z) >= 80 && z.sal <= (ov(z) - 76) * 3; if (cheap ? best < ov(z) + 2 : ov(z) >= Math.max(79, six) && best < ov(z)) return true } }
  if (ov(p) >= 90 && (p.age || 27) >= 36) return true;
  if (ov(p) >= 88 && (p.age || 27) <= 31 && best < ov(p) - 3 && !(D.teams[b].stance === 'Sell' && l.filter(q => q.rd === 1).length >= 2)) return true;
  // a good player who's still 24 or younger only moves for another good young one, or two 1sts
  if (ins.some(z => ov(z) >= 80 && (z.age || 27) <= 24.9 && !x.some(o => (o.age || 27) <= 25.9 && ov(o) >= ov(z) - 4)) && l.filter(q => q.rd === 1).length < 2) return true;
  if (ov(p) >= 84 && best < ov(p) - 8 && l.filter(q => q.rd === 1).length < 2) return true;
  if (ins[1] && (ins[1].age || 27) <= 23.9 && ov(ins[1]) >= 76) return true;
  return false };
// how much this team wants picks today: the engine's price for one, over its plain value. About .7 (Houston) to 1.6 (Clippers)
function omPickLove(t) { const o = E.TEAMS.find(x => x !== t && (D.picks[x] || []).some(q => q.rd === 1 && !q.frozen && !q.stub)), q = (D.picks[o] || []).filter(q => q.rd === 1 && !q.frozen && !q.stub).sort((a, b) => b.value - a.value)[0]; if (!q) return 1; const st = blankSt(t, o); st.sel[E.key('k', q.id)] = 1; try { return E.evaluate(st)[t].gain.total / q.value } catch (e) { return 1 } }
const omTag = R => { const b = R.filter(r => r.kind === 'bad'); return ['agg60', 'pick7', 'agg', 'stepien', 'hard', 'match'].map(t => b.find(r => r.tag === t)).find(Boolean) || b[0] };
// a 1st has to buy a real step up: 2 or more overall, or someone as good and 5 or more years younger
const omFirstOk = (x, p, l) => { if (!l.some(q => q.rd === 1) || !x.length) return true; const q = x.slice().sort((m, n) => ov(n) - ov(m))[0], d = ov(p) - ov(q); return d >= 2 || (d >= 0 && (q.age || 27) - (p.age || 27) >= 5) };
function omDeals(me, rnd, nT, nC, loose) {   // every sensible upgrade offer from this roster today
  const mine = liveRoster(me), all = mine.slice().sort((a, b) => ov(b) - ov(a)), eighth = ov(all[loose ? 9 : 7] || all[all.length - 1]), out = [], T = D.teams[me];
  const give = mine.filter(p => !omBad(p) && p.name !== all[0].name), pk = (D.picks[me] || []).filter(q => !q.frozen && !q.stub).sort((a, b) => a.value - b.value), s2 = pk.filter(q => q.rd === 2), s1 = pk.filter(q => q.rd === 1), gp = pk.filter(q => G.gained && G.gained[q.id]).sort((a, b) => b.value - a.value);
  const cm = coreOf(me), keep = (q, p) => ((q.age || 30) <= 27.9 && ov(q) >= 83 && ((p.age || 30) >= 31 || ov(p) < ov(q) + 2)) || (cm.has(q.name) && ov(p) < ov(q) + (loose ? 1 : 3)) || ((q.age || 30) <= 23.9 && ov(q) >= 75 && ov(p) < ov(q) + 5) || (q.dpk && q.dpk <= 14 && (q.exp || 0) <= 2 && ov(p) < 84);   // what no front office gives away for a small upgrade
  const lad = [[], s2.slice(0, 1), s2.slice(0, 2), s1.slice(0, 1), s1.slice(0, 1).concat(s2.slice(0, 1)), s1.slice(-1), s1.slice(0, 2)].filter((x, i) => i === 0 || (x.length && (i !== 6 || x.length === 2))).concat(gp.length ? [gp.slice(0, 1)].concat(gp.length > 1 ? [gp.slice(0, 2)] : []) : []).concat(s1.slice(1, -1).map(q => [q]));
  const tg = shuf(E.TEAMS.filter(t => t !== me).flatMap(t => { const core = coreOf(t); return liveRoster(t).filter(p => !omBad(p) && ov(p) > eighth && p.box && p.box.season === 2027 && p.box.gp > 4 && (!core.has(p.name) || rnd() < .25)).map(p => [t, p]) }), rnd).slice(0, nT || 70);
  for (const [b, p] of tg) { const lift = E.rotDelta(me, [p], []) * D.wpp * gamesLeft(me); if (lift < (nC ? .12 : .25)) continue;
    let c = []; give.forEach((q, i) => { c.push([q]); give.slice(i + 1).forEach(z => c.push([q, z])) });
    c = c.filter(x => { const o = x.reduce((a, q) => a + q.sal, 0), hi = Math.max(...x.map(ov)); return hi < ov(p) + 1 && !x.some(q => keep(q, p)) && (x.length < 2 || Math.min(...x.map(q => q.sal)) > 1.2 || o < p.sal * 1.1) && o <= p.sal * 1.5 + 3 && p.sal <= o * 2.1 + 9 });
    c = shuf(c, rnd).slice(0, nC || 7);
    const F2 = [{ rd: 1 }, { rd: 1 }]; for (const x of c) { let last = null; if (rnd() < .85 && omNever(me, b, x, [p], F2)) continue; for (const l of lad) { if (l.filter(q => q.rd === 1).length === 2 && ov(p) < 84) continue; if (l.some(q => q.rd === 1) && ov(p) < 80) continue; if (!omFirstOk(x, p, l)) continue; if (x.length + l.length > 4) continue;
      const st = blankSt(me, b); x.forEach(q => { st.sel[E.key('p', me + '~' + q.name)] = 1 }); st.sel[E.key('p', b + '~' + p.name)] = 1; l.forEach(q => { st.sel[E.key('k', q.id)] = 1 });
      let r; try { r = E.evaluate(st) } catch (e) { continue }
      const Z = omVal(r, me), w = Z.v; if (!(w >= .04) || Z.n < .05) break; const g = r[b].gain.total; if (g > (loose ? .65 : .5)) break; if (r[me].ros > Math.max(15, T.roster) || r[me].ros < 12) break;
      const legal = legalAll(st, r), blk = userBlock(st, r), yes = g >= 0 && !blk; if (yes && omNever(me, b, x, [p], l)) continue; if (blk && /too many|flagged/.test(blk)) continue;
      // nobody gives up a clearly better, younger player for two picks and filler, and you never bury a real asset
      const o1 = Math.max(...x.map(ov)); if (yes && ov(p) - o1 > (l.some(q => q.rd === 1) ? 12 : 8)) continue; if (r[me].gain.total < (loose ? -1.1 : -.75)) continue;
      out.push({ st, b, p, x, l, w, n: Z.n, y: Z.y, g, legal, yes, blk, why: legal ? '' : (omTag(r[me].R) ? [me, omTag(r[me].R)] : omTag(r[b].R) ? [b, omTag(r[b].R)] : null) }); last = 1; if (yes && (legal || !/stepien|pick7/.test((omTag(r[me].R) || {}).tag || ''))) break } } }
  return out }
// tools real teams use when they have no picks or room: trade exceptions, cash, pick swaps, and turning one contract into two players
function omMore(me, rnd) { const T = D.teams[me], out = [], cm = coreOf(me), mine = liveRoster(me), top = mine.slice().sort((a, b) => ov(b) - ov(a)), eighth = ov(top[9] || top[top.length - 1]), P = apr(T), over = P > D.a1, buy = T.stance === 'Buy', k1 = D.wpp * gamesLeft(me);
  const pk = (D.picks[me] || []).filter(q => !q.frozen && !q.stub).sort((a, b) => a.value - b.value), s2 = pk.filter(q => q.rd === 2), s1 = pk.filter(q => q.rd === 1), sw = s1.filter(q => q.clean && q.orig === me).slice(0, 2);
  // who stays unless it's a real step up. A team trying to win will move a young bench player for a better one; it won't move its core
  const keep = (q, p) => q.name === top[0].name || ((q.age || 30) <= 27.9 && ov(q) >= 83) || (cm.has(q.name) && (q.age || 30) < 31) || ((q.age || 30) <= 23.9 && ov(q) >= (buy ? 78 : 75)) || ((q.age || 30) <= 23.9 && ov(q) >= 75 && ov(p) < ov(q) + 3) || (q.dpk && q.dpk <= 14 && (q.exp || 0) <= 2);
  const give = mine.filter(p => !omBad(p)), cash = Math.min(5, D.cash_limit - (T.cash_out || 0)), canCash = cash >= 2 && P <= D.a2, xs = give.map(p => [p]); if (P <= D.a2) give.forEach((p, i) => give.slice(i + 1).forEach(z => xs.push([p, z])));
  const lad = [{ l: [] }].concat(s2.length ? [{ l: s2.slice(0, 1) }] : [], s2.length > 1 ? [{ l: s2.slice(0, 2) }] : [], s2.length > 2 ? [{ l: s2.slice(0, 3) }] : [], canCash ? [{ l: [], cash }] : [], canCash && s2.length ? [{ l: s2.slice(0, 1), cash }] : [], sw.map(q => ({ l: [q], swap: q })), s1.map(q => ({ l: [q] })));
  const run = (b, x, ins, tpe) => { const top1 = x.length ? Math.max(...x.map(ov)) : 0, down = top1 > ov(ins[0]);   // Jacob 12/26 (Reed and Martin for Smart and Bogdanović): if you send the best player, it's him alone for two, with nothing added
    if (down && x.length > 1) return; for (const o of lad) { if ((down && (o.l.length || o.cash)) || (!o.swap && !omFirstOk(x, ins[0], o.l))) continue; if (o.l.some(q => q.rd === 1) && !o.swap && ov(ins[0]) < 80) continue; if (x.length + o.l.length > 4 || (!x.length && !o.l.length && !o.cash)) continue;
      const st = blankSt(me, b); x.forEach(q => { st.sel[E.key('p', me + '~' + q.name)] = 1 }); ins.forEach(q => { st.sel[E.key('p', b + '~' + q.name)] = 1 });
      o.l.forEach(q => { st.sel[E.key('k', q.id)] = 1 }); if (o.swap) st.swap[E.key('k', o.swap.id)] = 'best'; if (o.cash) st.cash[me] = o.cash; if (tpe != null) st.tpe[me] = tpe;
      let r; try { r = E.evaluate(st) } catch (e) { continue } if (o.swap && !r[me].s.pkOut.some(e => e.kind === 'swap')) continue;
      const Z = omVal(r, me), w = Z.v, g = r[b].gain.total; if (!(w >= .04) || g > .55 || g < -1.5 || r[me].ros > Math.max(15, T.roster) || r[me].ros < 12) return; if (r[me].gain.total < -.95) continue;
      const legal = legalAll(st, r), blk = userBlock(st, r), yes = g >= 0 && !blk; if ((blk && /too many|flagged/.test(blk)) || (yes && omNever(me, b, x, ins, o.l))) continue;
      const tg = legal ? null : omTag(r[me].R) ? [me, omTag(r[me].R)] : omTag(r[b].R) ? [b, omTag(r[b].R)] : null; if (!legal && !tg) continue;
      out.push({ st, b, p: ins[0], p2: ins[1], x, l: o.l, w, n: Z.n, y: Z.y, g, legal, yes, blk, why: tg || '', swap: o.swap ? 1 : 0, cash: o.cash || 0, tpe: tpe != null ? T.tpe[tpe].amount : 0 }); if (yes && (legal || !/stepien|pick7/.test((omTag(r[me].R) || {}).tag || ''))) return } };
  for (const b of shuf(E.TEAMS.filter(t => t !== me), rnd)) { const bc = coreOf(b), pool = liveRoster(b).filter(q => !omBad(q) && !bc.has(q.name) && q.box && q.box.season === 2027 && q.box.gp > 4 && ov(q) >= 74).sort((x, y) => ov(y) - ov(x)).slice(0, 10), gs = pool.filter(q => ov(q) >= eighth - 1).map(q => [q]);
    pool.forEach((p, i) => pool.slice(i + 1).forEach(q => { if (ov(p) >= eighth && ov(q) >= eighth - 4) gs.push([p, q]) }));
    // a player straight into a trade exception
    (T.tpe || []).slice(0, 2).forEach((e, i) => { if (T.roster < Math.max(15, T.ros_max || 15)) pool.filter(q => q.sal <= e.amount && ov(q) > eighth).slice(0, 2).forEach(q => run(b, [], [q], i)); give.filter(z => z.sal < 5 && ov(z) <= 77).slice(0, 2).forEach(z => { const q = pool.find(q => q.sal <= e.amount && ov(q) > Math.max(eighth, ov(z) + 2)); if (q && !keep(z, q)) run(b, [z], [q], i) }) });
    // every other one or two for one or two that fits under the money rules
    for (const x of xs) { const so = x.reduce((a, q) => a + q.sal, 0), hi = Math.max(...x.map(ov)); for (const g of gs) { const si = g.reduce((a, q) => a + q.sal, 0); if (si > (over ? so : so * 1.25 + .2) || si < so * .4 || ov(g[0]) < hi - (g[1] ? 2 : 0) || x.some(q => keep(q, g[0]))) continue;
      if (E.rotDelta(me, g, x) * k1 < .12 || omNever(me, b, x, g, [])) continue; run(b, x, g) } } }
  return out }
// make room: trade a contract down on purpose. It costs wins now and opens trades later. They've already said yes, so the only question is whether it's worth it
function omRoom(me, rnd, stuck, wide) { const T = D.teams[me], cm = coreOf(me), out = [], pk = (D.picks[me] || []).filter(q => !q.frozen && !q.stub).sort((a, b) => a.value - b.value), s2 = pk.filter(q => q.rd === 2), s1 = pk.filter(q => q.rd === 1).slice(0, 1);
  const star = (liveRoster(me).slice().sort((a, b) => ov(b) - ov(a))[0] || {}).name, ps = liveRoster(me).filter(p => !omBad(p) && (wide === 'any' ? p.sal > 2 : wide ? p.sal > 2 && p.name !== star && !(ov(p) >= 83 && (p.age || 30) <= 27.5) && !((p.age || 30) <= 24 && ov(p) >= 78) : p.sal > 4 && !(cm.has(p.name) && (p.age || 30) < 31) && !(ov(p) >= 80 && (p.age || 30) <= 27.5) && !((p.age || 30) <= 24 && ov(p) >= 74))), small = liveRoster(me).filter(p => !omBad(p) && p.sal > 2 && p.sal <= 12 && !cm.has(p.name) && ov(p) <= 78 && !((p.age || 30) <= 24 && ov(p) >= 74));
  const outs = ps.map(p => [p]); if (stuck) ps.forEach(p => small.forEach(q => { if (q.name !== p.name && q.sal < p.sal) outs.push([p, q]) }));
  const lad = [[], s2.slice(0, 1), s2.slice(0, 2)].concat(stuck && s1.length ? [s1] : []).filter((x, k) => !k || x.length);
  for (const b of shuf(E.TEAMS.filter(t => t !== me), rnd)) { const bc = coreOf(b), pool = liveRoster(b).filter(q => !omBad(q) && (wide === 'any' || !bc.has(q.name)) && ov(q) >= 68).sort((x, y) => ov(y) - ov(x));
    for (const x of outs) { const sal = x.reduce((a, q) => a + q.sal, 0), hi = Math.max(...x.map(ov)); for (const q of pool.filter(q => q.sal < sal - (wide ? .5 : 3) && q.sal > sal * (wide ? .15 : .3) && ov(q) >= hi - (wide ? 14 : 9)).slice(0, wide ? 12 : 4)) for (const l of lad) { const st = blankSt(me, b); x.forEach(z => { st.sel[E.key('p', me + '~' + z.name)] = 1 }); st.sel[E.key('p', b + '~' + q.name)] = 1; l.forEach(k => { st.sel[E.key('k', k.id)] = 1 });
      let r; try { r = E.evaluate(st) } catch (e) { continue } const Z = omVal(r, me), w = Z.n, g = r[b].gain.total; if (g > (wide === 'any' ? 3 : wide ? 1.2 : .55) || r[me].ros < 12) break; if (w < (wide === 'any' ? -5 : wide ? -2.5 : -1.6) || r[me].gain.total < (wide === 'any' ? -5 : wide ? -2 : stuck ? -1.1 : -.7)) continue; if (g < .15 || !legalAll(st, r) || userBlock(st, r) || omNever(me, b, x, [q], l)) continue;
      out.push({ st, b, p: q, x, l, w: Z.v, n: Z.n, y: Z.y, g, legal: true, yes: true, blk: '', why: '', k: 'R', room: +(r[me].before - r[me].after).toFixed(1) }); break } } }
  // three different ways to do it: the cheapest, the one that clears the most, and the best mix
  // a dump never makes you better. It costs at least 1 point of value and never adds wins, and the team helping you out has to come out ahead (Jacob 12/26, twice)
  const L = out.filter(d => d.w <= -.1 && d.n <= .04 && d.g >= .15), pick = [], add = f => { const d = L.filter(d => !pick.some(z => z.x[0].name === d.x[0].name && Math.abs(z.room - d.room) < 3 || z.p.name === d.p.name)).sort(f)[0]; if (d) pick.push(d) };
  add((a, b) => (b.w * 3 + Math.min(b.room, 6) / 6) - (a.w * 3 + Math.min(a.room, 6) / 6)); add((a, b) => (b.room / 5 + b.w) - (a.room / 5 + a.w)); add((a, b) => (b.room / 8 + 2 * b.w) - (a.room / 8 + 2 * a.w)); add((a, b) => (b.room / 6 + 1.5 * b.w) - (a.room / 6 + 1.5 * a.w)); add((a, b) => b.w - a.w);
  // a money move only ever clears payroll (Jacob 12/28). Trading a player for picks is a normal offer now (omBack)
  const mix = pick.slice(); if (!stuck) return shuf(pick.slice(0, 3), rnd);
  L.slice().sort((a, b) => (b.room / 6 + 1.5 * b.w) - (a.room / 6 + 1.5 * a.w)).forEach(d => { if (mix.length < 14 && !mix.some(z => z.p.name === d.p.name || (z.x.length === d.x.length && z.x.every((q, i) => q.name === d.x[i].name)))) mix.push(d) });
  return mix }
// they pay you in picks (Jacob 12/27: good trades that bring picks back). Either the player helps you more right now and they add 2nds, or you step back a little for a 1st. The other team adds picks
// because it likes your guy better, or because you're taking a bigger contract. Picks you get can go out in a later trade
function omBack(me, rnd) { const T = D.teams[me], cm = coreOf(me), mine = liveRoster(me), star = (mine.slice().sort((a, b) => ov(b) - ov(a))[0] || {}).name, k1 = D.wpp * gamesLeft(me), out = [], cnt = { y: 0, n: 0, f: 0, p: 0 };
  const cand = mine.filter(p => !omBad(p) && p.name !== star && ov(p) >= 70 && ov(p) <= 86 && !((p.age || 30) <= 27.9 && ov(p) >= 83) && !(cm.has(p.name) && (p.age || 30) < 31) && !((p.age || 30) <= 24.9 && ov(p) >= 75) && !(p.dpk && p.dpk <= 14 && (p.exp || 0) <= 2));
  for (const b of shuf(E.TEAMS.filter(t => t !== me), rnd)) { if (cnt.y >= 10 && cnt.n >= 10 && cnt.f >= 3) break; const bc = coreOf(b), bp = (D.picks[b] || []).filter(q => !q.frozen && !q.stub), f = bp.filter(q => q.rd === 1).sort((x, y) => x.value - y.value), s3 = bp.filter(q => q.rd === 2).sort((x, y) => y.value - x.value);
    const pool = liveRoster(b).filter(q => !omBad(q) && !bc.has(q.name) && ov(q) >= 72 && q.box && q.box.season === 2027 && q.box.gp > 4); let ny = 0, nn = 0;
    for (const x of shuf(cand, rnd)) for (const q of pool) { if (ov(q) < ov(x) - 6 || q.sal > x.sal * 2 + 7 || q.sal < x.sal * .3 || E.rotDelta(me, [q], [x]) * k1 < -1.3 || omNever(me, b, [x], [q], [])) continue;
      const one = D.teams[b].stance !== 'Sell' && f.length && (ov(x) - ov(q) >= 2 || q.sal - x.sal >= 8), packs = (one ? [f.slice(0, 1)] : []).concat(s3.length > 1 ? [s3.slice(0, 2)] : [], s3.length ? [s3.slice(-1)] : []); let no = null;
      for (const l of packs) { const st = blankSt(me, b); st.sel[E.key('p', me + '~' + x.name)] = 1; st.sel[E.key('p', b + '~' + q.name)] = 1; l.forEach(k => { st.sel[E.key('k', k.id)] = 1 }); let r; try { r = E.evaluate(st) } catch (e) { continue }
        const Z = omVal(r, me), w = Z.v, g = r[b].gain.total; if (Z.n < -1.6 || g > .55 || g < -1.5) break; if (w < .04) continue; if (!legalAll(st, r) || r[me].ros > Math.max(15, T.roster)) continue; const blk = userBlock(st, r); if (blk && /too many|flagged/.test(blk)) break;
        const d = { st, b, p: q, x: [x], l: [], l2: l, w, n: Z.n, y: Z.y, g, legal: true, yes: g >= 0 && !blk, blk, why: '', back: 1 }; if (d.yes) { out.push(d); cnt.y++; ny++; if (l[0].rd === 1) cnt.f++; break } no = no || d }
      if (no && nn < 2) { out.push(no); cnt.n++; nn++ } if (ny >= 2 && nn >= 2) break }
    // players for picks and nothing else, or a player and a 2nd for a 1st (Jacob 12/28: any mix is fine if it's legal and fits both teams). They need the room to take him in
    if (cnt.p < 5) { const my2 = (D.picks[me] || []).filter(q => !q.frozen && !q.stub && q.rd === 2).sort((x, y) => x.value - y.value), xs = shuf(cand, rnd).slice(0, 5), pr = xs.slice(0, 2).map((x, i) => [x, xs[i + 2]]).filter(z => z[1]);
      const pk2 = [[s3.slice(-1), []], [s3.slice(0, 2), []], [f.slice(0, 1), my2.slice(0, 1)], [f.slice(0, 1), []], [f.slice(0, 1).concat(s3.slice(-1)), []]].filter(z => z[0].length && (z[0].some(q => q.rd === 1) || s3.length)); let np = 0;
      for (const x of xs.map(x => [x]).concat(pr)) { let last = null; for (const [l, mineL] of pk2) { const st = blankSt(me, b); x.forEach(q => { st.sel[E.key('p', me + '~' + q.name)] = 1 }); l.concat(mineL).forEach(k => { st.sel[E.key('k', k.id)] = 1 }); let r; try { r = E.evaluate(st) } catch (e) { continue }
        if (!legalAll(st, r) || r[me].ros < 12) break; const Z = omVal(r, me), w = Z.v, g = r[b].gain.total; if (Z.n < -1.6 || Z.n > .04) break; if (g > .55 || w < .04) continue; if (g < -1.5) break; const blk = userBlock(st, r); if (blk && /too many|flagged/.test(blk)) break;
        const d = { st, b, p: null, x, l: mineL, l2: l, w, n: Z.n, y: Z.y, g, legal: true, yes: g >= 0 && !blk, blk, why: '', back: 1 }; if (d.yes) last = d; else { last = last || d; break } }
        if (last) { out.push(last); cnt.p++; if (++np >= 2) break } } } }
  return out }
// trades that are good for what this team is trying to do, even when they don't add wins today: a vet to a contender for a younger player, a better contract, a pick on either side (Jacob 12/28)
function omSwap(me, rnd, max) { const cm = coreOf(me), mine = liveRoster(me), top = mine.slice().sort((a, b) => ov(b) - ov(a)), star = (top[0] || {}).name, out = [], wm = E.nowOf(me), k1 = D.wpp * gamesLeft(me), T = D.teams[me], cnt = { Y: 0, N: 0, K: 0 }; let ev = 0;
  const V = (p, t) => { const c = omVC[t] || (omVC[t] = { w: E.nowOf(t), m: new Map() }); let v = c.m.get(p); if (v == null) { v = E.playParts(p, c.w).tot; c.m.set(p, v) } return v }; omVC = {};
  const sell = T.stance === 'Sell', cand = mine.filter(p => !omBad(p) && p.name !== star && ov(p) >= 69 && !((p.age || 30) <= 27.9 && ov(p) >= 83) && !(cm.has(p.name) && (p.age || 30) < 31) && !((p.age || 30) <= 23.9 && ov(p) >= 75) && !(p.dpk && p.dpk <= 14 && (p.exp || 0) <= 2));
  const xs = shuf(cand.map(p => [p]).concat(cand.flatMap((p, i) => cand.slice(i + 1).filter(z => Math.min(p.sal, z.sal) < 9).map(z => [p, z]))), rnd).sort((a, b) => a.length - b.length).slice(0, 26), pk = (D.picks[me] || []).filter(q => !q.frozen && !q.stub), m2 = pk.filter(q => q.rd === 2).sort((a, b) => a.value - b.value), m1st = pk.filter(q => q.rd === 1).sort((a, b) => a.value - b.value), nm = E.pickNeed(me);
  for (const b of shuf(E.TEAMS.filter(t => t !== me), rnd)) { if (ev > max || (cnt.Y >= 22 && cnt.N >= 14)) break; const bc = coreOf(b), bp = (D.picks[b] || []).filter(q => !q.frozen && !q.stub), b1 = bp.filter(q => q.rd === 1).sort((x, y) => x.value - y.value), b2 = bp.filter(q => q.rd === 2).sort((x, y) => x.value - y.value), c = [];
    const pool = liveRoster(b).filter(q => !omBad(q) && !bc.has(q.name) && ov(q) >= ((q.age || 30) <= 24.5 ? 68 : 73) && (!sell || (q.age || 30) <= 29.5));
    const lad = [[[], []], [[], b2.slice(0, 1)], [[], b2.slice(-2)], [[], b1.slice(0, 1)], [m2.slice(0, 1), []], [m2.slice(0, 2), []], [m1st.slice(0, 1), []]].filter((z, i) => !i || z[0].length + z[1].length);
    for (const x of xs) { const so = x.reduce((a, p) => a + p.sal, 0), hi = Math.max(...x.map(ov)); for (const q of pool) { if (q.sal > so * 2 + 7 || q.sal < so * .35 - 1 || ov(q) < hi - 9 || (ov(q) >= hi && x.length === 1 && Math.abs((q.age || 27) - (x[0].age || 27)) < 1 && ov(q) === hi)) continue;
      const a0 = V(q, me) - x.reduce((a, p) => a + V(p, me), 0), g0 = x.reduce((a, p) => a + V(p, b), 0) - V(q, b); if (a0 < -1.3 || g0 < -1.4 || g0 > 1.4) continue;
      for (const [o, i] of lad) { const po = o.reduce((a, z) => a + z.value, 0), pi = i.reduce((a, z) => a + z.value, 0), a = a0 + pi * (.8 + .4 * (1 - wm)) - po * (.8 + .4 * (1 - wm)), g = g0 + po - pi; if (a < -.15 || g < -.9 || g > .5 || (i.length && i[0].rd === 1 && D.teams[b].stance === 'Sell')) continue; c.push([x, q, o, i, a]) } } }
    let nb = 0; for (const [x, q, o, i] of shuf(c, rnd).slice(0, 26)) { if (nb >= 3) break; if (!omFirstOk(x, q, o) || omNever(me, b, x, [q], o)) continue; const st = blankSt(me, b); x.forEach(z => { st.sel[E.key('p', me + '~' + z.name)] = 1 }); st.sel[E.key('p', b + '~' + q.name)] = 1; o.concat(i).forEach(z => { st.sel[E.key('k', z.id)] = 1 });
      let r; ev++; try { r = E.evaluate(st) } catch (e) { continue } const Z = omVal(r, me), g = r[b].gain.total; if (Z.v < .04 || Z.n < -1.6 || g > .55 || g < -1.5 || r[me].ros > Math.max(15, T.roster) || r[me].ros < 12) continue;
      const legal = legalAll(st, r), blk = userBlock(st, r), yes = g >= 0 && !blk; if (blk && /too many|flagged/.test(blk)) continue; const why = legal ? '' : omTag(r[me].R) ? [me, omTag(r[me].R)] : omTag(r[b].R) ? [b, omTag(r[b].R)] : null; if (!legal && (!yes || !why || cnt.K >= 8)) continue;
      const d = { st, b, p: q, x, l: o, w: Z.v, n: Z.n, y: Z.y, g, legal, yes, blk, why }; if (i.length) { d.l2 = i; d.back = 1 } out.push(d); nb++; cnt[!legal ? 'K' : yes ? 'Y' : 'N']++ } }
  return out }
let omVC = {};
// a no deals a new screen (Jacob 12/30). Everything on the screen you just left is gone from the next one and can come back after that. The exact offer they turned down never comes back
let omBan = { now: new Set(), no: new Set() }; const omSig = s => s.slice().sort().join('|'), omWho = s => { const p = s.filter(k => k[0] === 'p'); return omSig(p.length ? p : s) }, omFree = d => { if (!omBan.now.size && !omBan.no.size) return true; const s = Object.keys(d.st.sel); return !omBan.no.has(omSig(s)) && !omBan.now.has(omWho(s)) };
// Jacob 12/30: every once in a while a big gain should get a yes: 2 or 3 a day, not always for everyone, but almost every path should meet one.
// Each day has three turns for it, one early, one in the middle, one late. One of them is there on every path. The other two each show up on about 7 in 10 paths, depending on the choices that got you there.
// On that turn, one of the biggest offers the other team would really take is on the screen. The nos can be just as big, so a big number is still a guess
const omBig = (me, path, seed) => { const q = rngf(hashStr(seed + '|big|' + me)), T = [3 + Math.floor(q() * 2), 5 + Math.floor(q() * 3), 8 + Math.floor(q() * 3)], sure = Math.floor(q() * 2), i = T.indexOf(path.length + 1);
  return i >= 0 && (i === sure || rngf(hashStr(seed + '|big|' + me + '|' + path.join('.')))() < .7) };
// nobody gives up two solid players who are each as good as the best one coming back, unless a 1st comes with it (Grayson Allen and Naz Reid for Mikal Bridges)
const omSteal = d => { if (!d.p || !d.p2 || !d.x.length || d.l.some(q => q.rd === 1)) return false; const o = Math.max(...d.x.map(ov)); return Math.min(ov(d.p), ov(d.p2)) >= Math.max(o, 78) };
// Jacob 12/30 (a 2nd and cash for Ighodaro, a player a few overalls worse straight up): no offer should be insulting, even one that gets a no.
// How many overalls better their best player can be than your best one going out: 2, plus what makes up for it. About 5 for a 1st, 1 for a 2nd, up to 3 for getting younger, 1 or 2 for getting off a big contract,
// a little for a good second player. Less when their guy is young and cheap, or when they're the ones adding picks. Sending no player counts as sending a 71. These sizes are design choices, set on his examples
function omRoomFor(d) { const by = a => a.slice().sort((m, n) => ov(n) - ov(m)), I = by([d.p, d.p2].filter(Boolean)), O = by(d.x), p = I[0], q = O[0], rd = (l, r) => (l || []).filter(k => k.rd === r).length, buy = D.teams[d.b].stance === 'Buy', ap = p.age || 27, sum = a => a.reduce((t, z) => t + z.sal, 0), save = sum(I) - sum(O);
  let a = 2 + 5 * rd(d.l, 1) * (d.swap ? .3 : 1) + rd(d.l, 2) + (d.cash || 0) / 10 - 4 * rd(d.l2, 1) - rd(d.l2, 2);
  if (q) a += Math.min(3, Math.max(0, ap - (q.age || 27)) / 3) * (buy ? .5 : 1); else if (ap >= 29) a += 1;
  if (ap >= 34) a += 1.5; if (save >= 5 && p.sal >= 12) a += save >= 12 ? 2 : 1; if (ap <= 25.9 && ov(p) >= 74 && p.sal <= 6) a -= 1;
  if (O[1]) a += Math.min(2, Math.max(0, ov(O[1]) - 70) / 4); if (I[1]) a -= Math.min(2.5, Math.max(0, ov(I[1]) - 71) / 3);
  // without a 1st, nobody gives up someone more than 5 better, or more than 4 better straight up
  if (!rd(d.l, 1) || d.swap) a = Math.min(a, d.l.length || O[1] ? 5 : 4);
  return a - (ov(p) - (q ? ov(q) : 71)) }
const omFair = (d, loose) => !d.p || omRoomFor(d) >= -(loose || 0) - 1e-9;
// and a no has to be a near miss: short by no more than about 40% of what they'd be giving up
const omNear = (d, tl) => { if (d.yes || !d.legal) return true; const w = E.nowOf(d.b), v = [d.p, d.p2].filter(Boolean).reduce((a, p) => a + Math.max(0, E.playParts(p, w).tot), 0) + (d.l2 || []).reduce((a, k) => a + k.value, 0); return d.g >= -Math.max(.15, (.4 + .2 * tl) * v) };
function omCards(me, path, seed) { sixC = {};   // three cards for this turn. Same team + same choices = same cards for everyone
  const rnd = rngf(hashStr(seed + '|' + me + '|' + path.join('.'))), pl = omPlan(rnd), L0 = omDeals(me, rnd).concat(omSwap(me, rnd, 170)), fit = d => omFit(me, d) && omFair(d, d.yes ? 0 : 1.5), nY = l => l.filter(d => d.legal && d.yes && omFair(d)).length; let L = nY(L0) >= 6 ? L0 : omDeals(me, rnd, 400, 26); if (nY(L) < 3) L = omDeals(me, rnd, 400, 80, true); if (nY(L) < 12) L = L.concat(omMore(me, rnd)); let fitL = L.filter(fit); if (nY(fitL) < 5) fitL = fitL.concat(omSwap(me, rnd, 300).filter(fit)); if (nY(fitL) >= 1) L = fitL;
 
  // a big yes turn looks at every team when the first search has nothing big (Jacob 12/30)
  const big0 = omBig(me, path, seed); if (big0 && L.filter(d => d.legal && d.yes && !omSteal(d) && omFair(d) && d.w >= .45).length < 4) L = L.concat(omDeals(me, rnd, 400, 26).filter(fit));
  L = L.filter(d => omFree(d) && !(d.yes && omSteal(d))); let ys = L.filter(d => d.legal && d.yes), yl = [0, 1, 2].find(z => ys.some(d => omFair(d, z))) ?? 2; const Y = shuf(ys.filter(d => omFair(d, yl)), rnd), N = shuf(L.filter(d => d.legal && !d.yes && d.g >= -1.6), rnd), K = shuf(L.filter(d => !d.legal && d.yes && d.why && d.w <= 1.1), rnd);
  if (D.teams[me].stance === 'Sell') { const fv = new Map(Y.map(d => [d, (d.l2 || (d.p.age || 27) <= 25.4 ? 1 : 0) + rnd()])); Y.sort((a, b) => fv.get(b) - fv.get(a)) }   // a rebuild sees young players and picks first
  // picks coming back: about half the screens, more when your team is rebuilding. Sometimes they say no to it, so it's never a free answer
  const bk = omBack(me, rnd).filter(d => omFit(me, d) && omFree(d)), wantB = rnd() < ({ Sell: .75, Hold: .6 }[D.teams[me].stance] || .5), f1 = rnd() < .5, BY = shuf(bk.filter(d => d.yes && omFair(d)), rnd).sort((a, b) => f1 ? (b.l2[0].rd === 1) - (a.l2[0].rd === 1) : 0), BN = shuf(bk.filter(d => !d.yes && d.g >= -1.6), rnd); if (!Y.length) Y.push(...BY); let slot = !wantB ? '' : rnd() < .6 ? 'Y' : 'N';
  // every offer sends out someone different when it can, so three cards are three real choices (Jacob 12/27)
  let perTeam = 1, perOut = 1; const used = new Set(), ub = {}, uo = {}, gs = new Set(), ls = new Set(), top1 = L => L.slice().sort((a, b) => ov(b) - ov(a))[0], sk1 = p => { const z = p && E.goodAt(p)[0]; return z ? z[0] : -1 }, gS = d => sk1(top1([d.p].concat(d.p2 || []).filter(Boolean))), lS = d => sk1(top1(d.x)); let dif = 0;
  // dif 2: this offer brings a skill the others don't and costs a skill the others don't (Jacob 12/27: options on which skills you gain or lose). 1: just the one it brings
  // even a no has to be a call a GM would really make (Jacob 12/28: Wiseman for Queta, Anunoby and Bamba for Mobley). Looser only if a screen can't be filled
  let tl = 0; const real = d => { if (!omFair(d, d.yes && d.legal ? yl : tl * 1.5) || !omNear(d, tl)) return false; if (d.yes || !d.p || !d.x.length) return true; if (tl > 1) return Math.max(ov(d.p), d.p2 ? ov(d.p2) : 0) - Math.max(...d.x.map(ov)) <= 9; const p = [d.p, d.p2].filter(Boolean).sort((a, b) => ov(b) - ov(a))[0], f = d.l.filter(q => q.rd === 1).length, gap = ov(p) - Math.max(...d.x.map(ov)), z = tl ? 2 : 0; return d.g >= (tl ? -1.6 : -1) && gap <= (f > 1 ? 10 : f ? 7 : 5) + z && !(ov(p) >= 86 && gap > (f > 1 ? 6 : f ? 3 : 1) + z) };
  const C = [], ok = d => omFree(d) && real(d) && (dif < 1 || gS(d) < 0 || !gs.has(gS(d))) && (dif < 2 || lS(d) < 0 || !ls.has(lS(d))) && !(d.p && used.has(d.p.name)) && !(d.p2 && used.has(d.p2.name)) && (ub[d.b] || 0) < perTeam && d.x.every(q => (uo[q.name] || 0) < perOut), wide = f => { for (const [o, s] of [[1, 2], [1, 1], [1, 0], [2, 0], [3, 0]]) { perOut = o; dif = s; const d = f(); if (d) { perOut = 1; dif = 0; return d } } perOut = 1; dif = 0 }, take = (d, k) => { gs.add(gS(d)); ls.add(lS(d)); d.x.forEach(q => { uo[q.name] = (uo[q.name] || 0) + 1 }); if (d.p) used.add(d.p.name); if (d.p2) used.add(d.p2.name); ub[d.b] = (ub[d.b] || 0) + 1; C.push(Object.assign(d, { k })) };
  const rn = path.filter(x => String(x)[0] === 'r').length, after = String(path.filter(x => String(x)[0] !== 'n').pop() || '')[0] === 'r';
  const cap = pl.cap;
  const usedG = d => d.l.some(q => G.gained && G.gained[q.id]) || (G.madeRoom && inSal(d) > d.x.reduce((a, q) => a + q.sal, 0) + 1), inSal = d => (d.p ? d.p.sal : 0) + (d.p2 ? d.p2.sal : 0);
  let swing = after && rnd() < .75, big = big0;
  const pickY = () => { if (big) { const v = dif; dif = 0; let a = Y.filter(ok).sort((x, y) => y.w - x.w).slice(0, 5); dif = v; a = a.filter(d => d.w >= a[0].w * .7); const d = a[Math.floor(rnd() * a.length)]; if (d) { big = false; return d } } if (swing) { swing = false; const a = Y.filter(d => ok(d) && usedG(d)).sort((x, y) => y.w - x.w), d = a[Math.floor(rnd() * Math.min(4, a.length))]; if (d) return d } const a = Y.filter(ok), z = 0; return a.find(d => d.w <= cap && d.g >= pl.yLo) || a.find(d => d.w <= cap) || (dif ? null : a.slice().sort((x, y) => x.w - y.w)[0]) };
  const kinds = {}; K.forEach(d => { (kinds[(d.tpe ? 'x' : '') + d.why[1].tag] = kinds[(d.tpe ? 'x' : '') + d.why[1].tag] || []).push(d) });
  const pickK = () => { const ks = shuf(Object.keys(kinds), rnd); for (const k of ks) { const d = kinds[k].find(ok); if (d) return d } };
  const pickN = () => { const yw = C.filter(c => c.k === 'Y').map(c => c.w), hi = Math.max(.25, ...yw) * 1.9, lo = Math.min(...yw.concat(.3)) * .7, a = N.filter(ok), inW = d => d.w <= hi && d.w >= lo; return a.find(d => inW(d) && d.g <= pl.nHi && d.g >= pl.nLo) || a.find(d => d.g <= pl.nHi + .1 && inW(d)) || a.find(inW) || a[0] };
  const pickB = () => { const y = slot === 'Y', hi = Math.max(.5, ...C.filter(c => c.k === 'Y').map(c => c.w)) * 1.9, A = y ? BY : BN; return A.find(d => ok(d) && d.w <= (y ? cap : hi) && (y ? d.g >= pl.yLo : d.g <= pl.nHi && d.g >= pl.nLo)) || A.find(d => ok(d) && d.w <= (y ? cap : hi)) }, back = k => { if (slot !== k) return null; const d = wide(pickB); slot = ''; return d };
  if (Y.length) { for (const k of pl.mix) { const d = k === 'Y' ? (big ? null : back('Y')) || wide(pickY) || wide(pickN) : k === 'K' ? wide(pickK) || wide(pickN) : back('N') || wide(pickN); if (d) take(d, d.legal ? (d.yes ? 'Y' : 'N') : 'K') } }
  else while (C.length < 3) { const d = wide(pickK); if (!d) break; take(d, 'K') }
  // always three trades (Jacob 12/26). If the first search runs dry, look wider, then let a team show up twice. A locked trade can fill in: the rule blocks it either way
  const fill = () => { const f = [...new Set(L)]; while (C.length < 3) { for (perOut = 1; perOut < 3 && !f.some(ok); perOut++); const n = C.filter(c => c.k === 'N').length, k = f.filter(d => !d.legal && d.why && ok(d)), a = Y.length && n < (tl > 1 ? 3 : 2) ? f.filter(d => d.legal && !d.yes && d.g >= -1.6 && ok(d)) : [], d = a[0] || k[0] || (Y.length ? f.find(d => d.legal && d.yes && ok(d)) : null); if (!d) return; take(d, d.legal ? (d.yes ? 'Y' : 'N') : 'K') } };
  if (C.length < 3) { fill(); if (C.length < 3) { const m0 = shuf(omDeals(me, rnd, 400, 80, true).concat(omMore(me, rnd)), rnd), m1f = m0.filter(d => omFit(me, d)), more = m1f.length > 8 ? m1f : m0; if (Y.length) L = L.concat(more); else L = L.concat(more.filter(d => !d.legal)); fill() } if (C.length < 3) { perTeam = 3; fill() } for (tl = 1; tl < 3 && C.length < 3; tl++) fill(); if (C.length < 3) { L = L.concat(shuf(omDeals(me, rnd, 400, 80, true).concat(omSwap(me, rnd, 300)), rnd).filter(d => Y.length || !d.legal)); fill() } tl = 0 }
  // the bonus card: one on every screen, no more and no less (Jacob 12/26). Always a yes, always costs you now. Skipping it when you need it is a trap, and so is using it when you don't
  const stuck = !Y.length; const all0 = [], fr = L => { all0.push(...L); return L.filter(omFree) }; let rooms = fr(omRoom(me, rnd, stuck)); if (!rooms.length && !stuck) rooms = fr(omRoom(me, rnd, true)); if (!rooms.length) rooms = fr(omRoom(me, rnd, true, true)); if (!rooms.length) rooms = fr(omRoom(me, rnd, true, 'any')); if (!rooms.length) rooms = all0.slice(0, 1);   // last resort, about 1 screen in 5,000
  return { stuck, rn, rooms, cards: shuf(C, rnd), n: { y: Y.length, n: N.length, k: K.length } } }
// teams change direction when their roster does (Jacob 12/26: adaptivity in everything). Measured in points per 100 against where they started the day
const omStr = t => E.rotStr((E.PL[t] || []).filter(p => !p.dead));
function omDir(t) { const b = omBase[t], T = D.teams[t], d = omStr(t) - b.s, was = T.stance, s = b.st === 'Buy' ? (d <= -5 ? 'Sell' : d <= -2.5 ? 'Hold' : 'Buy') : b.st === 'Sell' ? (d >= 8 ? 'Buy' : d >= 4 ? 'Hold' : 'Sell') : d >= 2.5 ? 'Buy' : d <= -3 ? 'Sell' : 'Hold';
  if (s === was) return null; T.stance = s; T.buy_level = s === 'Buy' ? 'cheap' : null; if (s === 'Buy') { T.d_title = Math.max(T.d_title || 0, .02); T.d_top6 = Math.max(T.d_top6 || 0, .1) } return [t, was, s] }
function omApply(d) { d.st.teams.forEach(t => { omBase[t] = omBase[t] || { s: omStr(t), st: D.teams[t].stance } }); const me = G.team, p0 = apr(D.teams[me]), had = new Set((D.picks[me] || []).map(q => q.id)); applyTrade(d.st, false); G.gained = G.gained || {}; G.sent = G.sent || {}; Object.keys(d.st.sel).forEach(k => { if (k.startsWith('p:' + me + '~')) G.sent[k.slice(3 + me.length)] = 1 }); (D.picks[me] || []).forEach(q => { if (!had.has(q.id) && !q.stub) G.gained[q.id] = 1 }); G.madeRoom = p0 - apr(D.teams[me]) >= 2; const T = D.teams[me]; let add = 0; while (T.roster < Math.min(14, T0.roster)) { T.roster++; T.pay += minHit(); add++ } G.shift = d.st.teams.map(omDir).filter(Boolean); return add }

// one full screen, worked out from the choices so far. The page and the nightly run both use this, so they always agree
const OM_SEED = 'd1';
const omSer = c=>({k:c.k,e:(c.swap||c.cash||c.tpe)?{swap:c.st.swap,cash:c.st.cash,tpe:c.st.tpe}:0,sw:c.swap||0,ca:c.cash||0,tp:c.tpe||0,g2:c.p2?[c.p2.name,ov(c.p2),+(c.p2.age||0).toFixed(0),c.p2.sal]:0,s:Object.keys(c.st.sel),why:c.why?[c.why[0],c.why[1].txt,c.why[1].tag]:0,blk:c.blk?c.blk.replace(/<button.*?<\/button>/g,'').replace(/<[^>]+>/g,'|'):0,w:+((c.w||0)*2).toFixed(1)||0,n:+(c.n||0).toFixed(2),y:(c.y||[]).map(x=>[x[0],+(x[1]*2).toFixed(1)]).filter(x=>x[1]).sort((a,b)=>Math.abs(b[1])-Math.abs(a[1])).slice(0,4),g:+c.g.toFixed(2),b:c.b,st:D.teams[c.b].stance,get:c.p?[c.p.name,ov(c.p),+(c.p.age||0).toFixed(0),c.p.sal]:0,give:c.x.map(p=>[p.name,ov(p),p.sal]),pk:c.l.map(q=>shortPick(q.label)),pg:c.l2?c.l2.map(q=>shortPick(q.label)):0,rm:c.room||0,tk:c.take||0,tag:c.why?c.why[0]+':'+c.why[1].tag:c.blk?'block':''});
const omSlim = c => { const o = omSer(c), z = {}; ['k', 's', 'why', 'blk', 'w', 'n', 'y', 'rm', 'b', 'get', 'give', 'pk', 'e', 'sw', 'ca', 'tp', 'g2', 'pg', 'tk'].forEach(x => { if ((o[x] !== 0 && o[x] !== '' && o[x] != null) || x === 'w') z[x] = o[x] }); return z };
function omReplay(t, cards) { omReset(t, OM_SEED); let w = 0; for (const c of cards) { const st = blankSt(t, c.b); c.s.forEach(z => { st.sel[z] = 1 }); if (c.e) Object.assign(st, JSON.parse(JSON.stringify(c.e))); w += winsOf(E.evaluate(st)[t], t); omApply({ st }) } return w }
// no = { now: the cards on the screen that just said no, no: every offer turned down so far }
function omScreen(t, path, cards, no) { omBan = { now: new Set(((no && no.now) || []).map(c => omWho(c.s))), no: new Set(((no && no.no) || []).map(c => omSig(c.s))) }; const w = omReplay(t, cards), o = omCards(t, path, OM_SEED), nd = { w: +w.toFixed(2), n: o.n, c: o.cards.map(omSlim) }, R = o.rooms.map(omSlim); let pick = 0, moved = 0;
  // everything's locked: show the first money move that opens a trade, if any do
  if (o.stuck && path.length < 9) for (let i = 0; i < Math.min(R.length, 8); i++) { moved = 1; omBan.now = new Set(); omReplay(t, cards.concat(R[i])); if (!omCards(t, path.concat('r0'), OM_SEED).stuck) { pick = i; break } }
  if (R.length) nd.r = [R[pick]]; if (moved) omReplay(t, cards); return nd }

// one team a day, the same for everyone. All 30 come up before any repeats
const omTeam = id => { const L = E.TEAMS.slice().sort().map((t, i) => [(i * 7919 + 13) % 31, t]).sort((a, b) => a[0] - b[0] || (a[1] < b[1] ? -1 : 1)).map(x => x[1]); return L[(((id - 21) % L.length) + L.length) % L.length] };

const OM_V = 'fc3656b9cb4f';
(async function () {
// ---------- the page ----------
// REPLAY = an old day's puzzle on its own page (make_replay.py), for creators. As many tries as they want. The best path only shows after "Reveal Best Path", which ends their run for good (Jacob 12/28). It never touches the real daily
const REPLAY = window.OM_REPLAY || 0, TEAMS_OM = E.TEAMS.slice(), DAY = REPLAY || dailyId(), DAYTEAM = omTeam(DAY), root = document.getElementById('om'), MAXT = 10, TOOLS = !REPLAY && (!!window.OM_TOOLS || (() => { try { const m = /[?&]testing=(on|off)\b/.exec(location.search); if (m) { m[1] === 'on' ? localStorage.setItem('dsco-gm-om-tools', '1') : localStorage.removeItem('dsco-gm-om-tools'); history.replaceState(null, '', location.pathname) } return localStorage.getItem('dsco-gm-om-tools') === '1' } catch (e) { return false } })());   // Jacob's testing buttons: always in the test copy, on the real site only in a browser that opened daily?testing=on. Testing runs save apart and never touch the streak
document.body.classList.add('om-on');
// the best path is worked out the morning before (one_more/bake.py). If it's missing or for other data, the page just leaves that part out
// Jacob's own code opens the replay as the owner (12/28: "god mode"). as = which view he picked at the top of the page (replay_shell.js): all (everything unlocked) or creator. Nothing he does there is final. Player View runs today's real game, not this
const OWNER = !!REPLAY && !!window.OM_OWNER; const as = OWNER && window.OM_AS !== 'creator' ? 'all' : 'creator'; let showBest = false;
let SUM = null, rev = false, askRev = false; const RK = 'dsco-gm-om-replay-' + REPLAY + '-seen'; try { rev = !!REPLAY && !OWNER && localStorage.getItem(RK) === '1' } catch (e) { }
const SUMS = []; if (REPLAY && window.OM_BEST && window.OM_BEST.v === OM_V) SUMS.push(window.OM_BEST); else for (const f of REPLAY ? [] : window.OM_TOOLS ? ['om_best_day.json', 'om_best_test.json'] : ['om_best_day.json']) try { const x = await (await fetch(f, { cache: 'no-cache' })).json(); if (x && x.asof === D.asof && x.v === OM_V) SUMS.push(x) } catch (e) { }   // the test copy also has one for the day in progress
SUM = SUMS.find(x => x.t === DAYTEAM) || SUMS[0] || null;
let tm = DAYTEAM, path = [], score = 0, hist = [], view = 'pick', last = null, seen = new Set(), openTeam = false;   // a no uses up one of your 10 trades and deals a new screen, so what you passed on is gone (12/30 Jacob). It goes in the path as n + the card
const w1 = v => (v <= -.05 ? '−' : v < .05 ? '' : '+') + Math.abs(v).toFixed(1), wn1 = v => { v = v || 0; const t = Math.abs(v).toFixed(1); return `${v < -.049 ? '−' : v < .05 ? '' : '+'}${t} ${t === '1.0' ? 'win' : 'wins'}` }, keyOf = () => path.join('.'), LV0 = {}, node = () => { const k = keyOf(), L = LV0[tm] = LV0[tm] || {}; return L[k] || (L[k] = path.length >= MAXT ? null : omScreen(tm, path, hist.filter(h => isY(h.c)).map(h => h.c), { now: hist.length && !isY(hist[hist.length - 1].c) ? hist[hist.length - 1].was : [], no: hist.filter(h => !isY(h.c)).map(h => h.c) })) }, baked = () => !!SUM && SUM.t === tm && (!REPLAY || (test ? showBest : rev)), redo = () => test || (!!REPLAY && !rev);
const open1 = n => !!n && n.c.some(c => c.k !== 'K'), left = () => MAXT - hist.length;
const pickOf = (n, i) => String(i)[0] === 'r' ? (n.r || [])[+String(i).slice(1)] : n.c[i], isY = c => c.k === 'Y' || c.k === 'R';
let peek = false, test = as === 'all' || (!REPLAY && !!window.OM_TOOLS && !/[?&]player\b/.test(location.search));   // test = Jacob's testing tools. Players never see them
const undoBtn = () => redo() && hist.length ? `<button class="btn g sm" data-om="undo">Take it back</button>` : '';
const mkSt = c => { const st = blankSt(tm, c.b); c.s.forEach(k => { st.sel[k] = 1 }); if (c.e) Object.assign(st, JSON.parse(JSON.stringify(c.e))); return st };
const inOf = c => (c.get ? [c.get] : []).concat(c.g2 ? [c.g2] : []), inNames = c => inOf(c).map(g => g[0]).concat((c.pg || []).map(x => 'a ' + x.split(' · ')[0])), outNames = c => c.give.map(g => g[0]).concat(c.pk.map(x => x.split(' · ')[0] + (c.sw ? ' swap' : '')), c.ca ? [`${m1(c.ca)} in cash`] : []);
const col = t => tLift(t) || '#ff8a3d', tcs = t => { const c = col(t), m = /^#(..)(..)(..)/.exec(c) || (/(\d+)[, ]+(\d+)[, ]+(\d+)/.exec(c) || []).map((x, i) => i ? (+x).toString(16) : x), l = m[1] ? (parseInt(m[1], 16) * .3 + parseInt(m[2], 16) * .59 + parseInt(m[3], 16) * .11) / 255 : 0; return `--tc:${c}${l > .62 ? ';--tt:#10151f;--ts:none' : ''}` }, stage = t => STAGE[D.teams[t].stance] || STAGE.Hold;
const WANTS = { Buy: 'Trying to win this season', Hold: 'Wants fair value', Sell: 'Wants young players and picks' };
const thruY = p => p.years > 1 ? `thru ${2026 + p.years}` : 'expiring';
const SK = () => REPLAY ? 'dsco-gm-om-replay2-' + REPLAY + (test ? '-all-' + tm : '') : test ? 'dsco-gm-omt2-' + tm : 'dsco-gm-om-v2';
let noSave = false; function saveOm(done) { if (noSave) return; try { localStorage.setItem(SK(), JSON.stringify({ id: DAY, asof: D.asof, v: REPLAY ? OM_V : undefined, hist: hist.map(h => h.i), t: tm, done, stop: !!(last && last.stop), s: +score.toFixed(3) })) } catch (e) { } if (done) logDay() }
// one run a day: the finished score goes in the log once and never changes
const DAYS = 'dsco-gm-om-days', days2 = () => { try { return JSON.parse(localStorage.getItem(DAYS) || '{}') } catch (e) { return {} } };
function logDay() { if (REPLAY || test || noSave) return; dStreak(DAY); const d = days2(); if (d[DAY] && d[DAY].tr !== undefined) return; d[DAY] = { t: tm, u: 'v', s: +score.toFixed(2), tr: trop(), p: baked() && bestOf() > 0 ? Math.max(0, Math.round(score / bestOf() * 100)) : null }; Object.keys(d).map(Number).sort((a, b) => b - a).slice(400).forEach(k => delete d[k]); try { localStorage.setItem(DAYS, JSON.stringify(d)) } catch (e) { } }
const LA = d => { const p = {}; new Intl.DateTimeFormat('en-US', { timeZone: 'America/Los_Angeles', hourCycle: 'h23', hour: 'numeric', minute: 'numeric', second: 'numeric' }).formatToParts(d).forEach(x => { p[x.type] = +x.value }); return p };
const leftTx = () => { const p = LA(new Date()), s = (27 * 3600 - p.hour * 3600 - p.minute * 60 - p.second) % 86400, z = v => String(v).padStart(2, '0'); return `${z(Math.floor(s / 3600))}:${z(Math.floor(s / 60) % 60)}:${z(s % 60)}` };
const nextHtml = () => { if (REPLAY) return `<div class="nx"><small>This is a replay of an old daily, so it doesn't count.</small><span class="wt"><a href="daily">Play today's daily</a></span></div>`; const k = dStreak(), v = Object.values(days2()).filter(x => x.u === 'v'), ts = v.map(x => x.tr).filter(x => x != null); return `<div class="nx"><small>That's your one run today. New team in</small><b id="cd">${leftTx()}</b>${ts.length ? `<div class="st"><span><b>${k.cur}</b> day streak</span><span><b>${k.best}</b> best streak</span><span><b>${(ts.reduce((a, x) => a + x, 0) / ts.length).toFixed(1)}</b> average trophies</span></div>` : ''}<span class="wt">Want more now? <a href="play">Play a Deadline Run</a></span></div>` };
setInterval(() => { const x = document.getElementById('cd'); if (!x) return; if (dailyId() !== DAY) location.reload(); else x.textContent = leftTx() }, 1000);
function begin(t, keep) { tm = t; SUM = SUMS.find(x => x.t === t) || SUM; path = []; score = 0; hist = []; view = 'pick'; last = null; seen = new Set(); omReset(tm, OM_SEED);
  let s = null; try { s = keep && JSON.parse(localStorage.getItem(SK()) || 'null') } catch (e) { }
  if (s && (s.asof !== D.asof || s.t !== tm || (!test && s.id !== DAY) || (REPLAY && s.v !== OM_V))) s = null; if (s && s.hist) for (const i of s.hist) { const n = node(); if (!n || !pickOf(n, i)) break; answer(i, true); if (view === 'end') break; view = 'pick' }
  if (view !== 'end') check(); if (s && s.stop && view !== 'end') { last = { stop: true, locked: view === 'locked' }; view = 'end' } else if (s && s.done && view === 'locked') { last = { locked: true }; view = 'end' } if (rev && view !== 'end') { last = { stop: true, rev: true }; view = 'end' } if (view === 'end' && s && !s.done && hist.length >= MAXT) saveOm(true); draw() }
function check() { const n = node(); if (hist.length >= MAXT) { view = 'end'; last = { max: true, no: last && last.no, c: last && last.c, why: last && last.why, n: last && last.n } } else if (!open1(n)) { if (!n || !(n.c.length + (n.r || []).length)) { view = 'end'; last = { dry: true } } else view = 'locked' } }
// why they said yes or no, in plain words
const WHYNO = { 'Players': 'They\'d be giving up more talent than they get back.', 'Contracts': 'They don\'t like the contracts coming back.', 'Draft picks': 'They\'d be giving up picks for this.', 'Helps them': 'It makes them worse this season.', 'Money': 'It costs them too much money.', 'Room under': 'It pushes them over a tax or apron line.', 'Roster': 'They don\'t have the roster spots.', 'Plan clash': 'They\'re rebuilding. They won\'t trade a young player for an older one.', 'Prospect': 'They won\'t trade a prospect for a veteran.', 'Core player': 'He\'s one of their core players. It takes a clear overpay.', 'Giving up the best': 'They\'d be giving up the best player in the deal, so they want extra.', 'Needs him': 'They\'re trying to win and nobody coming back can replace him.', 'Keeps its young': 'They want to keep their young players. It takes a big upgrade.', 'Wants a real': 'They want a 1st or a real prospect, not filler.', 'Would rather': 'The players are too close, so they\'d rather stay put.', 'No minutes': 'They already have players at his spot. He wouldn\'t get the minutes.', 'Their read': 'They just don\'t rate these players the way you do.' };
const WHYYES = { 'Players': 'They like the player coming back.', 'Contracts': 'They get off a contract they don\'t love.', 'Draft picks': 'The picks got it done.', 'Helps them': 'It helps them win this season.', 'Money': 'It saves them real money.', 'Room under': 'It gets them under a tax or apron line.', 'Ready to move on': 'They were ready to move on from him.', 'Their read': 'They like your guy more than most teams do.', 'Similar': 'It\'s close, but they\'ll do it.' };
// what they need, when it moved the answer (12/27). A tiebreaker, so it's a second sentence, never the main reason
const fitTx = (c, r) => { const f = r[c.b].fitp; return !f || !f.skill || !f.big || c.blk || Math.abs(f.v) < .05 ? '' : isY(c) && f.v > 0 ? ` They needed ${f.skill}, too.` : !isY(c) && f.v < 0 ? ` They're already short on ${f.skill}.` : '' };
const whyOf = (c, r) => whyRaw(c, r).replace(/^They already has /, 'They already have ').replace(/^They has /, 'They have ') + fitTx(c, r);
const whyRaw = (c, r) => { if (c.blk) { const a = c.blk.split('|').map(x => x.trim()).filter(Boolean); return a.slice(-1)[0].replace(/ by about half a 1st.*$/, '.').replace(/: you'd have to beat their price\.$/, '.') } const ps = r[c.b].gain.parts.slice().sort((a, b) => c.k === 'N' ? a[1] - b[1] : b[1] - a[1]), M = c.k === 'N' ? WHYNO : WHYYES;
  for (const p of ps) { if (c.k === 'N' ? p[1] >= 0 : p[1] <= 0) break; const k = Object.keys(M).find(k => p[0].startsWith(k)); if (k) return M[k] } return c.k === 'N' ? 'It\'s not quite enough for them.' : 'It works for both sides.' };
function answer(i, quiet) { const n9 = node(), c = pickOf(n9, i), st = mkSt(c), r = E.evaluate(st), before = apr(D.teams[tm]); hist.push({ i, c, was: n9.c.concat(n9.r || []) }); if (!quiet) saveOm(false);   // replaying a saved run must not write over it (12/26: it dropped the stop)
 
  if (isY(c) !== (legalAll(st, r) && r[c.b].gain.total >= 0 && !userBlock(st, r))) console.error('One More: answer changed', tm, keyOf(), i);
  const why = whyOf(c, r);
  if (!isY(c)) { path.push('n' + i); last = { c, why, no: true, n: n9 }; view = 'no'; if (hist.length >= MAXT) last.max = true; return }
  const rules = tradeRules(r[tm], st).filter(x => x[3] !== 'roster'), fresh = rules.filter(x => !seen.has(x[1])); fresh.slice(0, 2).forEach(x => seen.add(x[1]));
  const n0 = omApply({ st }); score = +(score + V(c.w)).toFixed(1); path.push(i);  last = { c, why, rules: (fresh.length ? fresh : rules).slice(0, 2), before, after: apr(D.teams[tm]), min: n0, shift: G.shift || [] }; view = 'yes' }
const field = () => SUM.dist, bestOf = () => SUM.best, bestPath = () => ({ w: SUM.best, p: SUM.path, ways: SUM.ways });
// trophies (Jacob 12/29): the best run possible is always 5.0 and everything else scales to it. Only a run that ties the best shows 5.0.
// every value in the run is on that scale too (Jacob 12/30), so the running total is the trophy score. k comes from bake.py, picked so the rounded numbers add up exactly. Without a solved day the plain values show
const kOf = () => SUM && SUM.t === tm && SUM.k || 0, V = w => { const k = kOf() || [1, .5]; return Math.floor(w * k[0] * 10 + k[1] + 1e-9) / 10 }, now5 = () => `${w1(Math.min(score, kOf() ? 5 : 99))}`.replace('+', '');
const trop = () => kOf() ? score >= SUM.best - .001 ? 5 : Math.max(0, Math.min(4.9, +score.toFixed(1))) : null;
const cups = v => `<div class="cups" role="img" aria-label="${v.toFixed(1)} out of 5 trophies">${[0, 1, 2, 3, 4].map(i => { const f = Math.max(0, Math.min(1, v - i)); return `<i><u>🏆</u>${f ? `<em style="width:${+(f * 100).toFixed(0)}%">🏆</em>` : ''}</i>` }).join('')}</div>`;
const badge = v => `<i class="ov ${v >= 88 ? 'o5' : v >= 83 ? 'o4' : v >= 78 ? 'o3' : v >= 73 ? 'o2' : 'o1'}">${v}</i>`;
const row = (n, o, sub) => `<div class="pl">${badge(o)}<span><b>${esc(n)}</b><small>${sub}</small></span></div>`;
const skTx = L => { const N = i => E.SKN[i], two = L.slice(0, 2); return (two.includes(6) && two.includes(7) ? ['Rebounding'].concat(L.slice(2, 3).map(N)) : two.map(N)).join(', ') };   // good at both kinds of rebounding = just rebounding
const good2 = p => skTx(E.goodAt(p).map(x => x[0])), cap1 = s => s && s[0].toUpperCase() + s.slice(1);
const pinfo = (t, n) => { const p = E.findP(t, n); return p ? `${p.pp || p.pos} · ${Math.floor(p.age)} · ${m1(p.sal)} ${thruY(p)}${good2(p) ? `</small><small class="gd">${cap1(good2(p))}` : ''}` : '' };
// what this team lacks right now, bottom ten in the league. Rebuilders barely care, so theirs isn't shown
const needTx = t => skTx(E.needsOf(t).filter(x => x[1] >= 21).map(x => x[0]));
const plainLock = (c, me, who, k, txt) => { const has = me ? 'You' : who, are = me ? 'You\'re' : `${who} is`, out = m1(c.give.reduce((a, g) => a + g[2], 0)), inc = m1(inOf(c).reduce((a, g) => a + g[3], 0)), snd = me ? out : inc, tk = me ? inc : out; let m;
  if (k === 'agg60') { m = txt.replace(/<[^>]+>/g, '').match(/^(.*?) was acquired/); const u = txt.match(/until (\d{4}-\d\d-\d\d)/); return m && `${has} just traded for ${m[1].replace(/\.$/, '')}. He can be moved by himself, but not packaged with another player until ${u ? fmtD(u[1]) : 'later'}.` }
  if (k === 'stepien') { m = txt.match(/both (\d+) and (\d+)/); return m && `This would leave ${me ? 'you' : who} with no 1st in ${m[1]} or ${m[2]}. ${me ? 'You' : 'They'} need at least one of them.` }
  if (k === 'hard') { m = txt.match(/Hard capped at (\$[\d.]+M).*would be (\$[\d.]+M)/); return m && `${are} hard capped at ${m[1]}. This trade would put ${me ? 'your' : 'their'} payroll at ${m[2]}.` }
  if (k === 'agg') return `${are} over the 2nd apron, so ${me ? 'you' : 'they'} can't combine two salaries to get one bigger one.`;
  if (k === 'match') { m = txt.match(/limit (\$[\d.]+M)/); return /2nd apron|1st apron after/.test(txt) ? `${has} would be over the ${/2nd apron/.test(txt) ? '2nd' : '1st'} apron, where you can't take back more than you send. That's ${tk} coming in for ${snd} going out.` : m ? `${has} can only take back ${m[1]} for the ${snd} going out. This brings in ${tk}.` : '' }
  return '' };
const lockT = c => { const [t, txt, tag] = c.why, L = { agg60: 'Just traded', pick7: 'Frozen pick', agg: 'Can\'t combine salaries', stepien: 'Stepien rule', hard: 'Hard cap', match: 'Salary matching' }, G2 = { agg60: 'agg60', pick7: 'a2', agg: 'agg', stepien: 'stepien', hard: 'hard', match: 'match' };
  const me = t === tm, T = me ? 'You' : city(t), k = String(tag).split(':')[0], tx = txt.replace(/<[^>]+>/g, '').replace(/ \(CBA Art[^)]*\)/, '').replace(/ \(Spotrac:[^)]*\)/, '');
  return { t: L[k] || 'Cap rule', who: me ? 'Your side' : `${city(t)}'s side`, tx: plainLock(c, me, city(t), k, txt) || tx, gl: G2[k] && GL[G2[k]] ? GL[G2[k]][1]() : '' } };
const payOf = c => { const x = E.evaluate(mkSt(c))[tm]; return +(x.after - x.before).toFixed(1) };
const loveCache = {}; const love = t => { const k = tm + keyOf() + t; return loveCache[k] === undefined ? loveCache[k] = omPickLove(t) : loveCache[k] };
const loveTx = t => { const v = love(t); return v >= 1.35 ? 'Pays extra for picks' : v <= .92 ? 'Doesn\'t care much about picks' : '' };
const setT = c => `Clear ${m1(c.rm)} of payroll`;
// minutes open for each player coming in, on the roster you'd have after the trade
// only when he really wouldn't play, and never when you send out as many players from his spots as you get back (Jacob 12/28: two centers for one)
const crowdOf = c => { const x = new Set(c.give.map(g => g[0])), L = liveRoster(tm), inn = inOf(c).map(g => E.findP(c.b, g[0])).filter(Boolean), M = E.rotMin(L.filter(p => !x.has(p.name)).concat(inn)), grp = p => (p.omsp & 16 || p.pp === 'C') ? 'C' : 'O'; return inn.map(p => { const z = M.find(m => m[0] === p), n = grp(p); return z && z[2] >= 14 && z[1] < 6 && L.filter(q => x.has(q.name) && grp(q) === n).length < inn.filter(q => grp(q) === n).length ? `${p.name.replace(/^\S+ /, '')} would barely play. You already have enough ${n === 'C' ? 'big men' : 'players at his spot'}.` : '' }).filter(Boolean) };
// passing and shot creation change with who's already here (12/27)
const mixTx = c => { const inn = inOf(c).map(g => E.findP(c.b, g[0])).filter(Boolean), out = c.give.map(g => E.findP(tm, g[0])).filter(Boolean), m = E.mixDelta(tm, inn, out), k = D.wpp * gamesLeft(tm), a = m.create * k, b = m.pass * k; 
  // said only when it's a big deal (Jacob 12/27): half a win or more, and the team really is loaded or really is short
  const big = Math.max(Math.abs(a), Math.abs(b)) >= .5; return !big ? null : Math.abs(a) >= Math.abs(b) ? (a < 0 ? (m.now.create <= -.8 ? [0, 'You\'d have too many players who need the ball, so this adds fewer wins.'] : null) : m.was.create <= -.8 ? [1, 'You have too many players who need the ball, so this helps.'] : null) : b > 0 ? (m.was.pass <= -.35 ? [1, 'You\'re short on Passing, so this adds extra wins.'] : null) : m.now.pass <= -.35 ? [0, 'This leaves you short on Passing, so it costs you wins.'] : null };
// where the value comes from: the biggest parts, plus what it does to this season's wins
const whyV = c => { const L = (c.y || []).filter(x => x[0] !== 'Wins Now' && Math.abs(x[1]) >= .15).slice(0, 2); return `<div class="yv"><span>${wn1(c.n)} this season</span>${L.map(x => `<span class="${x[1] > 0 ? 'up' : 'dn'}">${x[0]} ${w1(V(x[1]))}</span>`).join('')}</div>` };
const MYV = { Buy: 'Winning now adds the most value for you', Hold: 'Wins, picks and young talent all add value for you', Sell: 'Picks and young talent add the most value for you' };
function card(c, i, state) { const pc = payOf(c), lv = loveTx(c.b), R = c.k === 'R', nd = !state && !R && D.teams[c.b].stance !== 'Sell' ? needTx(c.b) : '', mx = state || c.k === 'K' ? null : mixTx(c); const t = c.b, lk = c.k === 'K', L = lk ? lockT(c) : null, pr = (x, own, sw) => `<div class="pl pk"><i class="ov op">${/1st/.test(x) ? '1st' : '2nd'}</i><span><b>${esc(x.split(' · ')[0])}${sw ? ' swap' : ''}</b><small>${sw ? 'they get the better of the two picks, yours or theirs' : esc(x.split(' · ')[1] || own)}</small></span></div>`,
    pk = c.pk.map(x => pr(x, 'your own', c.sw)).join('') + (c.ca ? `<div class="pl pk"><i class="ov op">$</i><span><b>${m1(c.ca)} in cash</b><small>doesn't count on your payroll</small></span></div>` : '') + (c.tp ? `<div class="pl pk"><i class="ov op">TE</i><span><b>Your ${m1(c.tp)} trade exception</b><small>lets you take him in without matching salary</small></span></div>` : ''), pg = (c.pg || []).map(x => pr(x, 'their own')).join('');
  return `<article class="cd${lk ? ' lk' : ''}${R ? ' bn' : ''}${state ? ' ' + state : ''}" style="${tcs(t)}">${R ? `<div class="rib"><b>⚡ Money move</b><span>${setT(c)}</span></div>` : ''}<header><span class="tg">${t}</span><div><b>${esc(NM[t])}</b><small>${stage(t)[0]} · ${WANTS[D.teams[t].stance] || WANTS.Hold}</small>${lv ? `<small class="lv">${lv}</small>` : ''}${nd ? `<small class="nd">Needs ${nd}</small>` : ''}</div></header>
  <div class="wn ${c.w < 0 ? 'dn' : ''}"><b>${w1(V(c.w))}</b><span>value</span><em class="${pc > .04 ? 'mo' : pc < -.04 ? 'le' : ''}"><small>Payroll</small>${Math.abs(pc) < .05 ? 'no change' : (pc > 0 ? '+' : '−') + m1(Math.abs(pc))}</em></div>${whyV(c)}
  <h5>You get</h5>${inOf(c).map(g => row(g[0], g[1], pinfo(t, g[0]))).join('')}${pg}${state ? '' : crowdOf(c).map(x => `<p class="crw">${esc(x)}</p>`).join('')}${mx ? `<p class="crw${mx[0] ? ' ok' : ''}">${mx[1]}</p>` : ''}<h5>You give</h5>${c.give.map(g => row(g[0], g[1], pinfo(tm, g[0]))).join('')}${pk}
  ${peek && !lk && !state && c.k !== 'R' ? `<p class="pk1">Answer: <b>${c.k === 'Y' ? 'yes' : 'no'}</b></p>` : ''}${lk ? `<div class="lock"><b>🔒 ${L.t} <small>${L.who}</small></b><p>${esc(L.tx)}</p>${L.gl ? `<details><summary>What's the rule?</summary><p>${esc(L.gl)}</p></details>` : ''}</div>` : state ? '' : `<button class="btn" data-om="offer" data-i="${i}">${c.k === 'R' ? 'Make this trade' : 'Offer it'}</button>`}</article>` }
function bar() { const T = D.teams[tm], p = apr(T), lo = D.cap, hi = D.a2 + 13, x = v => Math.max(1, Math.min(99, (v - lo) / (hi - lo) * 100)), hc = T.hard_cap, line = hc || (p > D.a2 ? D.a2 : p > D.a1 ? D.a1 : 0);
  const txt = hc ? `Hard capped: you can add <b>${m1(Math.max(0, hc - p))}</b> more` : p > D.a2 ? 'Over the 2nd apron: you can\'t combine salaries or take back more than you send' : p > D.a1 ? 'Over the 1st apron: you can\'t take back more salary than you send' : p > D.tax ? `${m1(D.a1 - p)} below the 1st apron` : `${m1(D.tax - p)} below the tax`;
  return `<div class="pay"><div class="pt"><span>Payroll <b>${m1(p)}</b></span><span>${txt}</span></div><div class="pb"><i style="width:${x(p)}%"></i>${[['Tax', D.tax, 0], ['1st Apron', D.a1, 0], ['2nd Apron', D.a2, 0]].map(([n, v]) => `<u style="left:${x(v)}%" class="${hc && Math.abs(hc - v) < .1 ? 'hc' : ''}"><em>${n}${hc && Math.abs(hc - v) < .1 ? ' 🔒' : ''}</em></u>`).join('')}</div></div>` }
// picks sit to the right of the players: by year, 1sts before 2nds (Jacob 12/28)
function roster() { const ps = liveRoster(tm).slice().sort((a, b) => ov(b) - ov(a)), pk = (D.picks[tm] || []).filter(q => !q.stub).sort((a, b) => a.year - b.year || a.rd - b.rd), f = pk.filter(q => q.rd === 1).length, mn = Math.max(0, D.teams[tm].roster - ps.length);
  return `<details class="ros"${openTeam ? ' open' : ''}><summary>Roster and picks <small>${ps.length + mn} players · ${f} 1sts · ${pk.length - f} 2nds</small></summary>${needTx(tm) ? `<p class="rn">Your weak spots: <b>${needTx(tm)}</b></p>` : ''}<div class="rgp"><div class="rg">${ps.map(p => row(p.name, ov(p), `${p.pp || p.pos} · ${Math.floor(p.age)} · ${m1(p.sal)}${p.agg && p.agg > D.asof ? ' · just traded' : ''}`)).join('')}${mn ? `<div class="pl"><i class="ov op">+${mn}</i><span><b>Minimum signing${mn > 1 ? 's' : ''}</b><small>to fill out the roster</small></span></div>` : ''}</div><div class="pks"><b class="pkh">Your Picks</b>${pk.map(q => `<div class="pkr${q.rd === 1 ? ' f' : ''}">${esc(shortPick(q.label))}</div>`).join('') || '<small>None left</small>'}</div></div></details>` }
const cardsOf = n => n.c.map((c, i) => card(c, i)).join('');
const dots = () => { let h = ''; for (let i = 0; i < MAXT; i++) { const x = hist[i]; h += `<i class="${x ? (x.c.k === 'Y' ? 'y' : x.c.k === 'R' ? 'r' : 'n') : i === hist.length && view === 'pick' ? 'c' : ''}"></i>` } return `<div class="dots" aria-label="${hist.length} of ${MAXT} trades used">${h}</div>` };
function head() { const T = D.teams[tm], n = hist.length + 1;
  return `<section class="hd" style="${tcs(tm)}"><div class="id"><span class="tg big">${tm}</span><div><b>${esc(NM[tm])}</b><small>${T.w}-${T.l} · ${stage(tm)[0]}</small></div></div><div class="sc">${kOf() ? `<b class="${score < 0 ? 'dn' : ''}">${now5()}<i> / 5</i></b>${cups(trop())}` : `<b class="${score < 0 ? 'dn' : ''}">${w1(score)}</b><small>value added</small>`}</div><p class="myv">${MYV[T.stance] || MYV.Hold}</p>${dots()}${bar()}</section>` }
const sq = () => hist.map(h => h.c.k === 'Y' ? '🟩' : h.c.k === 'R' ? '🟥' : '⬛').join('') + (last && last.locked ? '🔒' : '');   // up, down, a no
const share = () => { const old = REPLAY && !(test && tm === DAYTEAM), v = trop(), k = dStreak(); return `War Room ${old ? 'Replay' : 'Daily ' + dDate({ id: DAY })} ${v == null ? '🏀' : `🏆 ${v.toFixed(1)}/5`}\n${NM[tm]}${v == null ? `: ${w1(score)} value` : ''}\n${sq()}${!old && !test && k.cur > 1 ? ` 🔥${k.cur}` : ''}\nwarroomhoops.com/daily` };
const beat = F => F.reduce((a, [w, p]) => a + (w < score - .005 ? p : Math.abs(w - score) <= .005 ? p / 2 : 0), 0);
function endHtml() { const n = last && last.no ? last.n : null, F = baked() ? field() : [], below = beat(F), v = trop(), nos = hist.filter(h => !isY(h.c)).length, mv = path.length - nos;
  const [h, p] = v === 5 ? score > SUM.best + .001 ? ['Better Than Perfect', 'You turned a no into something better than the best run without one.'] : ['Perfect Run', 'You matched the best run there is.'] : last.no ? ['That Was Your Last Trade', `${NM[last.c.b]} said no. ${last.why}`] : last.rev ? ['You Revealed The Best Path', 'Your run ended where it was.'] : last.stop ? ['You Stopped Here', 'You kept your score instead of using the rest of your trades.'] : last.max ? ['All 10 Trades Used', ''] : last.locked ? ['Every Option Is Locked', 'There\'s no trade left that would open things up.'] : ['No Upgrades Left', 'Nobody in the league can make this roster better.'];
  return `<section class="end">${v == null ? '' : `${cups(v)}<div class="outof"><b>${v.toFixed(1)}</b> / 5</div>`}<h2>${h}</h2>${p ? `<p class="why">${esc(p)}</p>` : ''}
  <div class="cmp">${v == null ? `<div><b class="${score < 0 ? 'dn' : ''}">${w1(score)}</b><span>value added</span></div>` : ''}<div><b>${mv}</b><span>trade${mv === 1 ? '' : 's'} made${nos ? `, ${nos} no${nos === 1 ? '' : 's'}` : ''}</span></div>${baked() ? `<div><b>${Math.round(below * 100)}%</b><span>of simulated GMs beaten</span></div>` : ''}</div>
  <div class="row"><button class="btn" data-om="share">Copy my result</button>${redo() ? `<button class="btn g" data-om="again">Play again</button>${undoBtn().replace(' sm', '')}` : ''}</div>${test ? '' : nextHtml()}</section>
  ${n && test ? `<h4>What the other calls would have said <small>Only you see this</small></h4><div class="cds rv">${n.c.map((c, i) => `<div class="rvw"><span class="ans ${c.k}">${i === hist[hist.length - 1].i ? 'Your offer: ' : ''}${c.k === 'Y' ? 'They\'d say yes' : c.k === 'N' ? 'They\'d say no' : 'Locked'}</span>${card(c, i, 'dim')}</div>`).join('')}</div>` : view === 'end' && last.locked ? `<h4>What locked you out</h4><div class="cds">${cardsOf(node())}</div>` : ''}
  ${hist.length ? `<h4>Your trades</h4>${logOf(hist.map(h => h.c))}` : ''}
  ${bestHtml()}` }
// 12/28 Jacob: a table. What you traded, what you received, value added. The shorter side sits in the middle of its box
const logOf = L => { const box = (t, items) => `<td><div class="bx"><span class="tg" style="${tcs(t)}">${t}</span><ul>${items.map(x => `<li${x[1] ? ' class="pk"' : ''}>${esc(x[0])}</li>`).join('')}</ul></div></td>`, pks = (a, sw) => (a || []).map(x => [x.split(' · ')[0] + (sw ? ' swap' : ''), 1]);
  return `<table class="log"><thead><tr><th>Traded</th><th>Received</th><th>Value Added</th></tr></thead><tbody>${L.map(c => { const no = !isY(c), v = no ? 'No' : w1(V(c.w)), out = c.give.map(g => [g[0]]).concat(pks(c.pk, c.sw), c.ca ? [[`${m1(c.ca)} in cash`, 1]] : []); return `<tr${no ? ' class="nt"' : ''}>${box(tm, out.length ? out : [['A trade exception', 1]])}${box(c.b, inOf(c).map(g => [g[0]]).concat(pks(c.pg)))}<td class="wa ${v[0] === '+' ? 'up' : v[0] === '−' ? 'dn' : ''}"><b>${v}</b>${c.k === 'R' ? '<small>Money Move</small>' : ''}</td></tr>` }).join('')}</tbody></table>` };
const bestHtml = () => { if (!baked()) return test && (!REPLAY || showBest) ? `<section class="bp"><p>The best path is only worked out for the daily team${SUMS.some(x => x.t === DAYTEAM) ? ', ' + esc(NM[DAYTEAM]) : ''}.</p></section>` : ''; const b = bestPath(), st = b.p.filter(c => c.k === 'R').length; return `<section class="bp"><h4>The best path${REPLAY ? '' : ' today'}: 5.0 / 5</h4><p>There were <b>${b.ways.toLocaleString()}</b> ways to play this team${REPLAY ? '' : ' today'}. ${score > b.w + .001 ? 'You beat it.' : trop() === 5 ? 'You matched the best one.' : 'That\'s the one worth 5 trophies.'} ${st ? `It took ${st === 1 ? 'a step back' : st + ' steps back'} to get there.` : 'It never took a step back.'}</p>${logOf(b.p)}</section>` };
// the creator replay's best path: a button, what it costs, then a second screen to make sure
const revHtml = () => !REPLAY || rev || test || !SUM || SUM.t !== tm ? '' : `<section class="rvb"><button class="btn g" data-om="reveal">Reveal best path</button><p>Once you see it, you can't go back or play again.</p></section>`;
const sureHtml = () => `<section class="end rvq"><h2>Are you sure?</h2><p class="why">You'll see the best path, but you'll lose the ability to go back or play this team again.</p><div class="row"><button class="btn" data-om="revno">Not yet</button><button class="btn g" data-om="revyes">Yes, show me</button></div></section>`;
const bonus = n => (n.r || []).map((c, i) => card(c, 'r' + i)).join(''), cols = n => (n.r || []).length === 1 ? ' four' : '';
const HOW = () => [['🏆', 'You get 10 trades', 'The closer you get to the best run possible, the more trophies you win.'], ['✅', 'If they say yes', 'The trade is real, and you get new offers.'], ['❌', 'If they say no', 'You wasted one of your 10, and you get new offers.'], ['⚡', 'Money move', 'Always a yes. It costs value now, but it can open up better trades.']];
// top = a new screen, so start at the top of the page (12/27 Jacob). Anything that stays on the same screen keeps your place
function draw(top) { const n = node(); let h = (REPLAY && !test ? `<p class="rpl"><b>Replay</b> The ${dDate({ id: DAY })} daily. ${rev ? 'You revealed the best path, so this one is finished.' : 'Play it as many times as you want.'}</p>` : '') + head();
  if (redo() && view !== 'call' && view !== 'end' && hist.length) h += `<div class="tt">${undoBtn()}<button class="btn g sm" data-om="again">Play again</button></div>`;
  if (view === 'pick') h += `${hist.length ? '' : `<ul class="how">${HOW().map(([ic, t, x]) => `<li><i>${ic}</i><div><b>${t}</b><span>${x}</span></div></li>`).join('')}</ul>`}<div class="tnr"><h4 class="tn">Trade ${hist.length + 1} of ${MAXT}</h4></div><div class="cds${cols(n)}" id="cds">${cardsOf(n)}${bonus(n)}</div>${hist.length ? `<div class="stp"><button class="btn stop" data-om="stop"><span>Stop here with ${now5()}</span></button></div>` : ''}`;
  else if (view === 'call') h += `<section class="call"><div class="ph">📞</div><h2>Calling ${esc(city(last.c.b))}…</h2></section>`;
  else if (view === 'no') h += `<section class="ys"><div class="stamp no">NO</div><h2>${esc(NM[last.c.b])} said no.</h2><p class="why">“${esc(last.why)}”</p><p class="got">${left() ? `That used up a trade, and the other offers are off the table for now. You have <b>${left()}</b> left.` : 'That was your last trade.'}</p><button class="btn big" data-om="next">${left() ? 'See new offers' : 'See my result'} →</button></section>`;
  else if (view === 'yes') { const c = last.c, R = c.k === 'R'; h += `<section class="ys"><div class="stamp ${R ? 'rm' : 'ok'}">${R ? (c.pg ? '+ PICKS' : '+' + m1(c.rm)) : 'YES'}</div><h2>${R ? (c.pg ? 'You got picks to trade.' : 'You made room.') : `${esc(NM[c.b])} said yes.`}</h2><p class="why">“${esc(last.why)}”</p><p class="got">You get <b>${esc(inNames(c).join(' and '))}</b> · <b class="${c.w < 0 ? 'dn' : 'up'}">${w1(V(c.w))} value</b> · ${wn1(c.n)} this season · payroll ${m1(last.before)} → ${m1(last.after)}</p>${last.min ? `<p class="mn">You were a player short, so you signed ${last.min === 1 ? 'a minimum player' : last.min + ' minimum players'}.</p>` : ''}
    ${(last.shift || []).map(([t, a, z]) => `<p class="shf">${t === tm ? 'Your team is' : esc(city(t)) + ' is'} now <b>${stage(t)[0]}</b>. ${t === tm ? 'You gained enough talent to change what you are, and' : 'That trade changed their direction, and'} the next offers will reflect it.</p>`).join('').replace('You gained enough talent to change what you are, and', 'Your roster changed enough that')}
    ${last.rules.length ? `<div class="rl"><h5>📜 The rule this trade used</h5>${last.rules.map(([ic, t, x]) => `<div><span>${ic}</span><p><b>${t}</b> ${x}</p></div>`).join('')}</div>` : ''}<button class="btn big" data-om="next">${left() ? 'Next trade' : 'See my result'} →</button></section>` }
  else if (view === 'locked') { const can = (n.r || []).length; h += `<div class="tnr"><h4 class="tn">Trade ${hist.length + 1} of ${MAXT} <small>All locked</small></h4></div><p class="lkp">${n.c.length ? `${n.c.length === 3 ? 'All three trades break' : n.c.length === 2 ? 'Both trades break' : 'The only trade breaks'} a cap rule.` : 'Nobody has a trade for you right now.'}${can ? ' Make the money move to try to open something up (it uses one of your 10 trades), or stop here.' : ' Nobody has a deal that would open things up either, so your run ends here.'}</p><div class="cds${cols(n)}" id="cds">${cardsOf(n)}${bonus(n)}</div><div class="stp"><button class="btn${can ? ' stop' : ''}" data-om="${can ? 'stop' : 'lockend'}">${can ? `<span>Stop here and keep ${now5()}</span>` : 'See my result'}</button></div>` }
  else h += endHtml();
  if (askRev) h = head() + sureHtml(); else if (view === 'end') h += revHtml();   // only once the run is over (Jacob 12/28)
  if (test && showBest && view !== 'end') h += bestHtml();
  if (test && REPLAY) h += `<section class="mk"><b>Owner Tools</b><label>Try any team <select id="omt">${TEAMS_OM.slice().sort((a, b) => NM[a] < NM[b] ? -1 : 1).map(t => `<option value="${t}"${t === tm ? ' selected' : ''}>${NM[t]}</option>`).join('')}</select></label><div class="tl">${undoBtn()}<button class="btn g sm" data-om="peek" aria-pressed="${peek}">${peek ? 'Hide' : 'Show'} answers</button><button class="btn g sm" data-om="showbest" aria-pressed="${showBest}">${showBest ? 'Hide' : 'Show'} best path</button><button class="btn g sm" data-om="again">Play again</button></div></section>`;
  h += roster() + (!TOOLS ? '' : !test ? `<section class="mk"><b>Player view</b><span>This is what players get: one run, no redo. Only you see this box.</span><button class="btn g sm" data-om="test">Testing mode</button></section>` : `<section class="mk"><b>Testing mode</b><label>Try any team <select id="omt">${TEAMS_OM.slice().sort((a, b) => NM[a] < NM[b] ? -1 : 1).map(t => `<option value="${t}"${t === tm ? ' selected' : ''}>${NM[t]}</option>`).join('')}</select></label><div class="tl">${undoBtn()}<button class="btn g sm" data-om="peek" aria-pressed="${peek}">${peek ? 'Hide' : 'Show'} answers</button><button class="btn g sm" data-om="again">Play again</button><button class="btn g sm" data-om="test">See it like a player</button></div></section>`);
  const y = top ? 0 : scrollY; root.style.minHeight = Math.max(0, y + innerHeight - root.offsetTop) + 'px'; root.innerHTML = h; if (scrollY !== y) scrollTo({ top: y, behavior: 'instant' }) }
document.addEventListener('toggle', e => { if (e.target.classList && e.target.classList.contains('ros')) openTeam = e.target.open }, true);
document.addEventListener('change', e => { if (test && e.target.id === 'omt') begin(e.target.value, true) });
document.addEventListener('click', async e => { const b = e.target.closest('[data-om]'); if (!b) return; const a = b.dataset.om;
  if (a === 'offer' && (view === 'pick' || view === 'locked')) { const i = b.dataset.i, c = pickOf(node(), i); if (c.k !== 'R') { last = { c }; view = 'call'; draw(true); await new Promise(r => setTimeout(r, window.OM_FAST ? 0 : 1100)) } answer(i[0] === 'r' ? i : +i); draw(true); if (view === 'yes' || view === 'no') setTimeout(() => { if (view === 'yes' || view === 'no') node() }, 60) }
  else if (a === 'stop') { if (view === 'pick' && !b.dataset.sure) { b.dataset.sure = 1; b.firstElementChild.textContent = test || REPLAY ? 'Sure? This ends your run' : 'Sure? This ends your day'; return } last = { stop: true, locked: view === 'locked' }; view = 'end'; saveOm(true); draw(true) }
  else if (a === 'next') { view = 'pick'; check(); if (view === 'end') saveOm(true); draw(true) }
  else if (a === 'lockend') { last = { locked: true }; view = 'end'; saveOm(true); draw(true) }
  else if (a === 'showbest') { if (test && REPLAY) { showBest = !showBest; draw() } }
  else if (a === 'test') { if (!TOOLS) return; test = !test; peek = false; begin(DAYTEAM, true) }
  else if (!test && !(redo() && a !== 'peek') && ['undo', 'peek', 'again'].includes(a)) return;
  else if (a === 'reveal' && REPLAY && !rev && view === 'end') { askRev = true; draw(true) }
  else if (a === 'revno') { askRev = false; draw(true) }
  else if (a === 'revyes' && askRev) { askRev = false; rev = true; if (!OWNER) try { localStorage.setItem(RK, '1') } catch (x) { } if (view !== 'end') { last = { stop: true, rev: true }; view = 'end' } draw(true) }
  else if (a === 'undo') undo();
  else if (a === 'peek') { peek = !peek; draw() }
  else if (a === 'again') { try { localStorage.removeItem(SK()) } catch (x) { } begin(tm); scrollTo({ top: 0, behavior: 'instant' }) }
  else if (a === 'share') { try { await navigator.clipboard.writeText(share()); b.textContent = 'Copied' } catch (x) { b.textContent = 'Couldn\'t copy' } } });
// testing only: put back the last trade, and see the answers before you pick
function undo() { const stop = last && (last.stop || (last.locked && !last.max)) && view === 'end', h = hist.map(x => x.i); if (!stop) h.pop(); path = []; score = 0; hist = []; seen = new Set(); last = null; view = 'pick'; omReset(tm, OM_SEED); for (const i of h) { answer(i, true); view = 'pick' } last = null; check(); saveOm(false); draw(true) }
begin(DAYTEAM, true);
window.__om = { leftTx, get node() { return node }, get sum() { return SUM } };

})();
})();
