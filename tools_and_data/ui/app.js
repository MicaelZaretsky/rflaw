const BOOT = window.__BOOTSTRAP__ || {};
const PRESETS = BOOT.presets || {};
const SHIELD_CASES = BOOT.shield_cases || {};
const ORV_CORPORA = BOOT.orv_corpora || {};
const MATH_CATALOG = BOOT.math_catalog || null;
const SNAPSHOT = BOOT.snapshot || null;
const IS_DEMO = Boolean(BOOT.is_demo);

let tamperVisible = false;
let lastCurveCtx = null;
let lastDepCtx = null;
let socChartMode = 'income';
let mathTab = 'theorems';
let mathSection = 'ALL';
let mathQuery = '';
const timers = {};

function fmt(x) { return Math.round(x).toLocaleString('ru-RU') + ' ₽'; }
function fmtK(x) {
  const n = Math.round(x);
  if (n === 0) return '0 ₽';
  if (Math.abs(n) >= 1000) return Math.round(n / 1000) + ' тыс.';
  return n + ' ₽';
}
function esc(s) {
  return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

function goView(name) {
  document.querySelectorAll('.view').forEach(v => v.classList.remove('active'));
  document.querySelectorAll('.nav-item').forEach(b => b.classList.toggle('active', b.dataset.view === name));
  const el = document.getElementById('view-' + name);
  if (el) el.classList.add('active');
}

function setSocMode(mode, skipRun) {
  socChartMode = mode === 'deposit' ? 'deposit' : 'income';
  const bInc = document.getElementById('tabSocInc');
  const bDep = document.getElementById('tabSocDep');
  const gInc = document.getElementById('socIncGroup');
  const gDep = document.getElementById('socDepGroup');
  if (bInc) bInc.classList.toggle('active', socChartMode === 'income');
  if (bDep) bDep.classList.toggle('active', socChartMode === 'deposit');
  if (gInc) gInc.classList.toggle('hidden', socChartMode !== 'income');
  if (gDep) gDep.classList.toggle('hidden', socChartMode !== 'deposit');
  if (!skipRun) runSocial();
}

function openStory(storyKey) {
  if (storyKey === 'trap') {
    goView('social');
    document.getElementById('socRegion').value = 'rf_avg';
    applyRegion();
    document.getElementById('socAdults').value = 2;
    document.getElementById('socKids').value = 2;
    document.getElementById('socInc').value = 75856;
    document.getElementById('socDep').value = 0;
    syncSocSlider();
    syncDepSlider();
    updateSocSummary();
    setSocMode('income', false);
  } else if (storyKey === 'deposit') {
    goView('social');
    document.getElementById('socRegion').value = 'rf_avg';
    applyRegion();
    document.getElementById('socAdults').value = 2;
    document.getElementById('socKids').value = 2;
    document.getElementById('socInc').value = 75756;
    document.getElementById('socDep').value = 19039;
    syncSocSlider();
    syncDepSlider();
    updateSocSummary();
    setSocMode('deposit', false);
  } else if (storyKey === 'usn20m') {
    goView('biz');
    document.getElementById('bizRev').value = 20000001;
    syncBizSlider();
    setBizMode('USN');
  } else if (storyKey === 'orv5') {
    goView('orv');
    presetOrv('nkrf_usn_nds_draft.rflaw', '2026-02-15');
  }
}

function toggleTheme() {
  const root = document.documentElement;
  const next = root.dataset.theme === 'dark' ? 'light' : 'dark';
  root.dataset.theme = next;
  const btn = document.getElementById('themeBtn');
  if (btn) btn.textContent = next === 'dark' ? 'Светлая' : 'Тёмная';
  try { localStorage.setItem('rflaw_theme', next); } catch (_) {}
}

(function initTheme() {
  try {
    const saved = localStorage.getItem('rflaw_theme');
    if (saved === 'dark' || saved === 'light') {
      document.documentElement.dataset.theme = saved;
      const btn = document.getElementById('themeBtn');
      if (btn) btn.textContent = saved === 'dark' ? 'Светлая' : 'Тёмная';
    }
  } catch (_) {}
})();

function applyProState(enabled) {
  const root = document.documentElement;
  root.dataset.pro = enabled ? 'true' : 'false';
  const lbl = document.getElementById('proBtnLbl');
  if (lbl) lbl.textContent = enabled ? 'Pro · ВКЛ' : 'Режим Pro';
  if (!enabled) {
    const mathEl = document.getElementById('view-math');
    if (mathEl && mathEl.classList.contains('active')) goView('overview');
  }
}

function togglePro() {
  const cur = document.documentElement.dataset.pro === 'true';
  const next = !cur;
  applyProState(next);
  try { localStorage.setItem('rflaw_pro', next ? '1' : '0'); } catch (_) {}
}

(function initPro() {
  try {
    applyProState(localStorage.getItem('rflaw_pro') === '1');
  } catch (_) {
    applyProState(false);
  }
})();

function setTaperQuick(bps) {
  const el = document.getElementById('socTaper');
  if (el) {
    el.value = bps;
    syncTaperLbl();
    runSocial();
  }
}

function setRegionQuick(key) {
  const sr = document.getElementById('socRegion');
  if (sr && PRESETS[key]) {
    sr.value = key;
    applyRegion();
    runSocial();
  }
}

function openMathModule(secFilter, qStr) {
  applyProState(true);
  try { localStorage.setItem('rflaw_pro', '1'); } catch (_) {}
  mathTab = 'theorems';
  mathSection = secFilter || 'ALL';
  mathQuery = qStr || '';
  goView('math');
  renderMathView();
  if (qStr) {
    const bodyEl = document.getElementById('mathBody');
    if (bodyEl && bodyEl.scrollIntoView) {
      setTimeout(() => bodyEl.scrollIntoView({ behavior: 'smooth', block: 'start' }), 40);
    }
  }
}

function setLatency(ms) {
  const el = document.getElementById('latencyLbl');
  if (el && typeof ms === 'number') el.textContent = ' · ' + ms.toFixed(1) + ' мс';
}

function stepInput(id, delta, minV, maxV) {
  const el = document.getElementById(id);
  if (!el) return;
  const cur = parseInt(el.value || '0', 10);
  el.value = Math.min(maxV, Math.max(minV, cur + delta));
}

function nudgeIncome(delta) {
  const el = document.getElementById('socInc');
  if (!el) return;
  el.value = Math.max(0, (parseInt(el.value || '0', 10)) + delta);
  syncSocSlider();
  runSocial();
}

function setIncomeTo(val) {
  const el = document.getElementById('socInc');
  if (!el) return;
  el.value = Math.max(0, Math.round(val));
  syncSocSlider();
  runSocial();
}

function setIncomeQuick(kind) {
  const pmFam = currentPmFamily();
  if (kind === 'ok') setIncomeTo(pmFam);
  else setIncomeTo(pmFam + 100);
}

function setDepositTo(val) {
  const el = document.getElementById('socDep');
  if (!el) return;
  el.value = Math.max(0, Math.round(val));
  syncDepSlider();
  runSocial();
}

function setDepositQuick(kind) {
  const pm = +document.getElementById('socPm').value || 18939;
  if (kind === 'zero') setDepositTo(0);
  else if (kind === 'ok') setDepositTo(pm);
  else setDepositTo(pm + 100);
}

function currentPmFamily() {
  const a = +document.getElementById('socAdults').value || 2;
  const k = +document.getElementById('socKids').value || 2;
  const pm = +document.getElementById('socPm').value || 18939;
  return (a + k) * pm;
}

function updateDepQuickLabels() {
  const pm = +document.getElementById('socPm').value || 18939;
  const okLbl = document.getElementById('depQuickOkLbl');
  const overLbl = document.getElementById('depQuickOverLbl');
  const note = document.getElementById('depLimitNote');
  const incOk = document.getElementById('incQuickOkLbl');
  if (okLbl) okLbl.textContent = fmt(pm);
  if (overLbl) overLbl.textContent = fmt(pm + 100);
  if (note) note.textContent = 'Лимит 1 ПМ на человека: ' + fmt(pm) + '/год';
  if (incOk) incOk.textContent = fmt(currentPmFamily());
}

function updateSocSummary() {
  const a = +document.getElementById('socAdults').value || 2;
  const k = +document.getElementById('socKids').value || 2;
  const regEl = document.getElementById('socRegion');
  const regKey = regEl ? regEl.value : 'rf_avg';
  const shortReg = { rf_avg: 'РФ', moscow: 'Москва', tatarstan: 'Татарстан', sverdlovsk: 'Свердловская обл.', krasnodar: 'Краснодарский край' };
  const lbl = document.getElementById('socSummaryLbl');
  if (lbl) lbl.textContent = a + ' взр., ' + k + ' дет. · ' + (shortReg[regKey] || 'РФ');
  updateDepQuickLabels();
}

function sched(key, fn) {
  clearTimeout(timers[key]);
  timers[key] = setTimeout(fn, 170);
}
function schedSocial() { sched('soc', runSocial); }
function schedBiz() { sched('biz', runBiz); }

function fillSelects() {
  const sr = document.getElementById('socRegion');
  Object.entries(PRESETS).forEach(([k, v]) => {
    const o = document.createElement('option');
    o.value = k; o.textContent = v.label;
    sr.appendChild(o);
  });
  const sc = document.getElementById('shCase');
  Object.entries(SHIELD_CASES).forEach(([k, lbl]) => {
    const o = document.createElement('option');
    o.value = k; o.textContent = lbl;
    sc.appendChild(o);
  });
  const oc = document.getElementById('orvCorpus');
  Object.entries(ORV_CORPORA).forEach(([k, v]) => {
    const o = document.createElement('option');
    o.value = k; o.textContent = v.label;
    oc.appendChild(o);
  });
}

function applyRegion() {
  const p = PRESETS[document.getElementById('socRegion').value];
  if (p) {
    document.getElementById('socPm').value = p.pm_per_capita;
    document.getElementById('socPmC').value = p.pm_child;
    updateSocSummary();
  }
}

function syncSocLbl() {
  const v = +document.getElementById('socInc').value || 0;
  document.getElementById('socIncLbl').textContent = fmt(v);
}
function syncSocSlider() {
  const v = +document.getElementById('socInc').value || 0;
  document.getElementById('socIncRange').value = Math.min(140000, Math.max(25000, v));
  syncSocLbl();
}
function syncDepLbl() {
  const v = +document.getElementById('socDep').value || 0;
  document.getElementById('socDepLbl').textContent = fmt(v);
}
function syncDepSlider() {
  const v = +document.getElementById('socDep').value || 0;
  const rng = document.getElementById('socDepRange');
  if (rng) rng.value = Math.min(35000, Math.max(0, v));
  syncDepLbl();
}
function syncTaperLbl() {
  const bps = +document.getElementById('socTaper').value || 0;
  const kop = Math.round(bps / 100);
  document.getElementById('socTaperLbl').textContent = kop + ' коп./₽ (' + kop + '%)';
  const pb = document.getElementById('proTaperBadge');
  if (pb) pb.textContent = kop + '%';
}
function syncBizLbl() {
  const v = +document.getElementById('bizRev').value || 0;
  document.getElementById('bizRevLbl').textContent = fmt(v);
}
function syncBizSlider() {
  const v = +document.getElementById('bizRev').value || 0;
  document.getElementById('bizRevRange').value = Math.min(520000000, Math.max(10000000, v));
  syncBizLbl();
}
function setBizMode(mode) {
  document.getElementById('bizMode').value = mode;
  document.getElementById('segUsn').classList.toggle('active', mode === 'USN');
  document.getElementById('segNpd').classList.toggle('active', mode === 'NPD');
  document.getElementById('usnFields').classList.toggle('hidden', mode !== 'USN');
  document.getElementById('npdFields').classList.toggle('hidden', mode !== 'NPD');
  runBiz();
}
function setBizRevQuick(rev) {
  document.getElementById('bizRev').value = rev;
  syncBizSlider();
  setBizMode('USN');
}
function syncOrvDate() {
  const cname = document.getElementById('orvCorpus').value;
  if (ORV_CORPORA[cname]) document.getElementById('orvDate').value = ORV_CORPORA[cname].date;
}
function presetOrv(cname, dt) {
  document.getElementById('orvCorpus').value = cname;
  document.getElementById('orvDate').value = dt;
  runOrv();
}

function copyText(btn) {
  const el = document.getElementById(btn.dataset.target);
  if (!el) return;
  navigator.clipboard && navigator.clipboard.writeText(el.textContent);
  const prev = btn.textContent;
  btn.textContent = 'Скопировано';
  setTimeout(() => { btn.textContent = prev; }, 1200);
}

function drawDepositSvg(d) {
  const pts = d.deposit_curve || [];
  const pm = d.pm_per_capita_rub || 18939;
  const depNow = d.annual_deposit_interest_rub != null ? d.annual_deposit_interest_rub : (+document.getElementById('socDep').value || 0);
  const okAnn = d.benefit_if_deposit_ok_annual_rub || 220452;
  const curAnn = d.current.annual_benefit_rub || 0;

  if (!pts.length) {
    return '<div class="chart-stage"><div class="chart-notice">Нет точек для графика вклада.</div></div>';
  }

  const W = 640, H = 225, pl = 64, pr = 24, pt = 20, pb = 38;
  const xs = pts.map(p => p.annual_deposit_interest_rub).concat([depNow, pm]);
  const minX = 0, maxX = Math.max(30000, ...xs);
  const maxY = Math.max(240000, Math.ceil(okAnn * 1.15));
  const sx = x => pl + ((x - minX) / Math.max(1, maxX - minX)) * (W - pl - pr);
  const sy = y => pt + (H - pt - pb) - (y / Math.max(1, maxY)) * (H - pt - pb);

  lastDepCtx = { pts, pm, okAnn, W, H, pl, pr, pt, pb, minX, maxX };

  const xPm = sx(pm).toFixed(1);
  const yOk = sy(okAnn).toFixed(1);
  const yZero = sy(0).toFixed(1);
  const xStart = sx(0).toFixed(1);
  const xEnd = sx(maxX).toFixed(1);
  const cx = sx(depNow).toFixed(1);
  const cy = sy(curAnn).toFixed(1);

  let grid = '';
  [0, Math.round(okAnn / 2), okAnn].forEach(yv => {
    const yy = sy(yv).toFixed(1);
    grid += '<line x1="' + pl + '" y1="' + yy + '" x2="' + (W - pr) + '" y2="' + yy + '" stroke="var(--border)"/>';
    grid += '<text x="' + (pl - 7) + '" y="' + (+yy + 4) + '" text-anchor="end" fill="var(--muted)" font-size="10.5">' + fmtK(yv) + '</text>';
  });

  const xTicks = [0, Math.round(pm * 0.5), pm, maxX];
  let xAxisSvg = '';
  xTicks.forEach(xv => {
    const xx = sx(xv).toFixed(1);
    const isPm = xv === pm;
    xAxisSvg += '<text x="' + xx + '" y="' + (H - pb + 16) + '" text-anchor="middle" fill="' + (isPm ? 'var(--bad)' : 'var(--muted)') + '" font-weight="' + (isPm ? '700' : '400') + '" font-size="10.5">' + (isPm ? (fmt(pm) + ' (порог)') : fmtK(xv)) + '</text>';
  });

  const stepPoints = xStart + ',' + yOk + ' ' + xPm + ',' + yOk + ' ' + xPm + ',' + yZero + ' ' + xEnd + ',' + yZero;
  const nowAnchor = (depNow > maxX * 0.68) ? 'end' : 'start';
  const nowDx = (depNow > maxX * 0.68) ? -10 : 10;
  const nowLabelY = Math.max(pt + 13, +cy - 10);

  return '<div class="chart-stage">'
    + '<div class="chart-top"><span class="chart-title">Годовое пособие семьи в зависимости от процентов по вкладу</span>'
    + '<div class="chart-legend">'
    + '<span class="leg-item"><span class="leg-swatch" style="background:#e11d48"></span>Выплата по ПП № 2330</span>'
    + '<span class="leg-item"><span class="leg-dot" style="background:#2563eb"></span>Вы сейчас (' + fmt(depNow) + ')</span>'
    + '</div></div>'
    + '<svg id="depSvg" viewBox="0 0 ' + W + ' ' + H + '" width="100%" height="' + H + '">'
    + '<rect x="' + xStart + '" y="' + pt + '" width="' + Math.max(0, +xPm - +xStart).toFixed(1) + '" height="' + (H - pt - pb) + '" fill="#059669" fill-opacity="0.06"/>'
    + '<rect x="' + xPm + '" y="' + pt + '" width="' + Math.max(0, +xEnd - +xPm).toFixed(1) + '" height="' + (H - pt - pb) + '" fill="#e11d48" fill-opacity="0.06"/>'
    + grid + xAxisSvg
    + '<line x1="' + xPm + '" y1="' + pt + '" x2="' + xPm + '" y2="' + (H - pb) + '" stroke="#e11d48" stroke-width="1.3" stroke-dasharray="4,3"/>'
    + '<polyline fill="none" stroke="#e11d48" stroke-width="2.8" points="' + stepPoints + '"/>'
    + '<circle cx="' + cx + '" cy="' + cy + '" r="5.5" fill="#2563eb" stroke="#fff" stroke-width="2"/>'
    + '<text x="' + (+cx + nowDx) + '" y="' + nowLabelY + '" text-anchor="' + nowAnchor + '" fill="var(--accent)" font-weight="700" font-size="11">Вы: ' + fmt(depNow) + ' → ' + fmt(curAnn) + '</text>'
    + '<line id="depHoverLine" x1="0" y1="' + pt + '" x2="0" y2="' + (H - pb) + '" stroke="var(--accent)" stroke-dasharray="2,2" class="hidden"/>'
    + '<text x="' + (W / 2) + '" y="' + (H - 3) + '" text-anchor="middle" fill="var(--muted)" font-size="10.5">Проценты по вкладам и счетам за год (₽/год)</text>'
    + '</svg><div id="depTip" class="chart-tip hidden"></div></div>';
}

function attachDepositHover() {
  const svg = document.getElementById('depSvg');
  const tip = document.getElementById('depTip');
  const hline = document.getElementById('depHoverLine');
  if (!svg || !tip || !lastDepCtx) return;
  svg.addEventListener('mousemove', (ev) => {
    const rect = svg.getBoundingClientRect();
    const { pm, okAnn, W, pl, pr, minX, maxX } = lastDepCtx;
    const svgX = ((ev.clientX - rect.left) / rect.width) * W;
    const frac = Math.min(1, Math.max(0, (svgX - pl) / Math.max(1, W - pl - pr)));
    const hoveredDep = Math.round((minX + frac * (maxX - minX)) / 50) * 50;
    const snapX = pl + ((hoveredDep - minX) / Math.max(1, maxX - minX)) * (W - pl - pr);
    if (hline) { hline.setAttribute('x1', snapX.toFixed(1)); hline.setAttribute('x2', snapX.toFixed(1)); hline.classList.remove('hidden'); }
    const ok = hoveredDep <= pm;
    tip.innerHTML = '<b>Проценты: ' + fmt(hoveredDep) + '/год</b><br/>'
      + (ok ? ('Пособие платят: <b>' + fmt(okAnn) + '/год</b>') : ('Превышение +' + fmt(hoveredDep - pm) + ' → <b>0 ₽/год</b>'));
    tip.style.left = Math.min(rect.width - 190, Math.max(10, ev.clientX - rect.left + 12)) + 'px';
    tip.style.top = '18px';
    tip.classList.remove('hidden');
  });
  svg.addEventListener('mouseleave', () => {
    tip.classList.add('hidden');
    if (hline) hline.classList.add('hidden');
  });
}

function drawSocialSvg(d) {
  const curve = d.curve;
  const pmFam = d.pm_family_rub;
  const curInc = d.current.monthly_income_rub;
  const curTotal = d.current.total_current_monthly_rub;
  const dep = d.annual_deposit_interest_rub != null ? d.annual_deposit_interest_rub : (+document.getElementById('socDep').value || 0);
  const pm = d.pm_per_capita_rub || 18939;

  const W = 640, H = 225, pl = 58, pr = 20, pt = 18, pb = 38;
  const xs = curve.map(c => c.monthly_income_rub).concat([curInc]);
  const ys = curve.flatMap(c => [c.total_current_monthly_rub, c.total_seamless_monthly_rub]).concat([curTotal]);
  const minX = Math.min(...xs), maxX = Math.max(...xs);
  const minY = Math.floor(Math.min(...ys) * 0.92), maxY = Math.ceil(Math.max(...ys) * 1.05);
  const sx = x => pl + ((x - minX) / Math.max(1, maxX - minX)) * (W - pl - pr);
  const sy = y => pt + (H - pt - pb) - ((y - minY) / Math.max(1, maxY - minY)) * (H - pt - pb);

  lastCurveCtx = { curve, W, H, pl, pr, pt, pb, minX, maxX };
  const pCur = curve.map(c => sx(c.monthly_income_rub).toFixed(1) + ',' + sy(c.total_current_monthly_rub).toFixed(1)).join(' ');
  const pSeam = curve.map(c => sx(c.monthly_income_rub).toFixed(1) + ',' + sy(c.total_seamless_monthly_rub).toFixed(1)).join(' ');
  const xPm = sx(pmFam).toFixed(1);

  let grid = '';
  for (let i = 0; i <= 3; i++) {
    const yVal = minY + ((maxY - minY) * i) / 3;
    const yy = sy(yVal).toFixed(1);
    grid += '<line x1="' + pl + '" y1="' + yy + '" x2="' + (W - pr) + '" y2="' + yy + '" stroke="var(--border)"/>';
    grid += '<text x="' + (pl - 6) + '" y="' + (+yy + 4) + '" text-anchor="end" fill="var(--muted)" font-size="10.5">' + fmtK(yVal) + '</text>';
  }
  const cx = sx(curInc).toFixed(1), cy = sy(curTotal).toFixed(1);

  const depNotice = dep > pm
    ? '<div class="chart-notice">Вклад (' + fmt(dep) + ') выше порога ' + fmt(pm) + ' — пособие обнулено при любой зарплате. Переключите режим слева на «Порог вклада».</div>'
    : '';

  return '<div class="chart-stage">'
    + '<div class="chart-top"><span class="chart-title">Итоговый бюджет семьи в месяц (зарплата + пособие)</span>'
    + '<div class="chart-legend">'
    + '<span class="leg-item"><span class="leg-swatch" style="background:#e11d48"></span>ПП № 2330 (обрыв)</span>'
    + '<span class="leg-item"><span class="leg-swatch" style="background:#059669"></span>Бесшовная шкала</span>'
    + '<span class="leg-item"><span class="leg-dot" style="background:#2563eb"></span>Вы сейчас</span>'
    + '</div></div>'
    + depNotice
    + '<svg id="socSvg" viewBox="0 0 ' + W + ' ' + H + '" width="100%" height="' + H + '">'
    + grid
    + '<line x1="' + xPm + '" y1="' + pt + '" x2="' + xPm + '" y2="' + (H - pb) + '" stroke="var(--muted)" stroke-dasharray="4,3"/>'
    + '<polyline fill="none" stroke="#e11d48" stroke-width="2.6" points="' + pCur + '"/>'
    + '<polyline fill="none" stroke="#059669" stroke-width="2.6" points="' + pSeam + '"/>'
    + '<circle cx="' + cx + '" cy="' + cy + '" r="5.5" fill="#2563eb" stroke="#fff" stroke-width="2"/>'
    + '<line id="socHoverLine" x1="0" y1="' + pt + '" x2="0" y2="' + (H - pb) + '" stroke="var(--accent)" stroke-dasharray="2,2" class="hidden"/>'
    + '<text x="' + sx(minX).toFixed(1) + '" y="' + (H - pb + 15) + '" text-anchor="start" fill="var(--muted)" font-size="10.5">' + fmtK(minX) + '</text>'
    + '<text x="' + xPm + '" y="' + (H - pb + 15) + '" text-anchor="middle" fill="var(--text-soft)" font-weight="700" font-size="10.5">Порог 1 ПМ (' + fmt(pmFam) + ')</text>'
    + '<text x="' + sx(maxX).toFixed(1) + '" y="' + (H - pb + 15) + '" text-anchor="end" fill="var(--muted)" font-size="10.5">' + fmtK(maxX) + '</text>'
    + '<text x="' + (W / 2) + '" y="' + (H - 3) + '" text-anchor="middle" fill="var(--muted)" font-size="10.5">Зарплата семьи в месяц (₽/мес)</text>'
    + '</svg><div id="socTip" class="chart-tip hidden"></div></div>';
}

function attachSocialHover() {
  const svg = document.getElementById('socSvg');
  const tip = document.getElementById('socTip');
  const hline = document.getElementById('socHoverLine');
  if (!svg || !tip || !lastCurveCtx) return;
  svg.addEventListener('mousemove', (ev) => {
    const rect = svg.getBoundingClientRect();
    const { curve, W, pl, pr, minX, maxX } = lastCurveCtx;
    const svgX = ((ev.clientX - rect.left) / rect.width) * W;
    const frac = Math.min(1, Math.max(0, (svgX - pl) / Math.max(1, W - pl - pr)));
    const targetX = minX + frac * (maxX - minX);
    let best = curve[0];
    let bestD = Infinity;
    curve.forEach(pt => { const d = Math.abs(pt.monthly_income_rub - targetX); if (d < bestD) { bestD = d; best = pt; } });
    const snapX = pl + ((best.monthly_income_rub - minX) / Math.max(1, maxX - minX)) * (W - pl - pr);
    if (hline) { hline.setAttribute('x1', snapX.toFixed(1)); hline.setAttribute('x2', snapX.toFixed(1)); hline.classList.remove('hidden'); }
    tip.innerHTML = '<b>Зарплата: ' + fmt(best.monthly_income_rub) + '</b><br/>ПП № 2330: ' + fmt(best.total_current_monthly_rub)
      + '<br/>Бесшовный: ' + fmt(best.total_seamless_monthly_rub);
    tip.style.left = Math.min(rect.width - 175, Math.max(10, ev.clientX - rect.left + 12)) + 'px';
    tip.style.top = '16px';
    tip.classList.remove('hidden');
  });
  svg.addEventListener('mouseleave', () => {
    tip.classList.add('hidden');
    if (hline) hline.classList.add('hidden');
  });
}

function renderSocial(d) {
  setLatency(d.elapsed_ms);
  const c = d.current;
  const pm = d.pm_per_capita_rub || 18939;
  const pmFam = d.pm_family_rub;
  const dep = d.annual_deposit_interest_rub != null ? d.annual_deposit_interest_rub : (+document.getElementById('socDep').value || 0);
  const okAnn = d.benefit_if_deposit_ok_annual_rub || 220452;
  const okMon = d.benefit_if_deposit_ok_monthly_rub || 18371;
  const isDepDenial = c.denial_code === 'DEPOSIT_ABOVE_PM';

  let stCls = 'ok', stLbl = 'Пособие сохранено', figTxt = fmt(c.monthly_benefit_rub) + '/мес', figCls = 'good', subFig = fmt(c.annual_benefit_rub) + '/год';
  let explain = '', actBtn = '', kpis = '', chartHtml = '';

  if (socChartMode === 'deposit') {
    const isOver = dep > pm;
    if (isDepDenial || isOver) {
      stCls = 'bad'; stLbl = 'Обрыв по вкладу (ПП № 2330)';
      figTxt = '0 ₽/год'; figCls = 'bad'; subFig = 'вместо ' + fmt(okAnn) + '/год';
      explain = 'Годовые проценты (' + fmt(dep) + ') превысили порог ' + fmt(pm) + ' на ' + fmt(dep - pm) + ' — выплата отменена целиком.';
      actBtn = '<button class="btn-action" type="button" onclick="setDepositTo(' + pm + ')">Снизить вклад до ' + fmt(pm) + '</button>';
    } else {
      stCls = 'ok'; stLbl = 'Вклад в лимите';
      figTxt = fmt(c.annual_benefit_rub) + '/год'; figCls = 'good'; subFig = fmt(c.monthly_benefit_rub) + '/мес · ставка ' + c.rate_pct + '%';
      explain = 'Проценты (' + fmt(dep) + ') не превышают 1 ПМ (' + fmt(pm) + '/год) — пособие сохраняется.';
      actBtn = '<button class="btn-action ghost" type="button" onclick="setDepositTo(' + (pm + 100) + ')">Проверить обрыв (+100 ₽)</button>';
    }
    const depMargin = pm - dep;
    kpis = '<div class="kpi-strip">'
      + '<div class="kpi-cell"><div class="kpi-lbl">Лимит процентов (1 ПМ)</div><div class="kpi-val">' + fmt(pm) + '/год</div><div class="kpi-sub">Ежегодный порог вкладов</div></div>'
      + '<div class="kpi-cell"><div class="kpi-lbl">Ваш вклад сейчас</div><div class="kpi-val ' + (depMargin < 0 ? 'bad' : 'good') + '">' + fmt(dep) + '/год</div><div class="kpi-sub">' + (depMargin < 0 ? ('Превышение +' + fmt(-depMargin)) : ('Запас ' + fmt(depMargin))) + '</div></div>'
      + '<div class="kpi-cell"><div class="kpi-lbl">Потеря на обрыве</div><div class="kpi-val ' + (isDepDenial ? 'bad' : 'good') + '">' + (isDepDenial ? ('−' + fmt(okAnn) + '/год') : '0 ₽') + '</div><div class="kpi-sub">' + (isDepDenial ? ('Или −' + fmt(okMon) + '/мес') : 'Право защищено') + '</div></div>'
      + '</div>';
    chartHtml = drawDepositSvg(d);
  } else {
    if (isDepDenial) {
      stCls = 'bad'; stLbl = 'Отказ по вкладу';
      figTxt = '0 ₽/мес'; figCls = 'bad'; subFig = '−' + fmt(okAnn) + '/год';
      explain = 'Порог вклада превышен (' + fmt(dep) + ' > ' + fmt(pm) + '). Переключитесь на «Порог вклада», чтобы увидеть обрыв.';
      actBtn = '<button class="btn-action" type="button" onclick="setSocMode(\'deposit\')">Открыть порог вклада</button>';
    } else if (!c.eligible) {
      stCls = 'bad'; stLbl = 'Ловушка бедности';
      figTxt = '0 ₽/мес'; figCls = 'bad'; subFig = 'итог семьи ' + fmt(c.total_current_monthly_rub) + '/мес';
      explain = c.denial_ru + '. При бесшовной шкале выплата составила бы ' + fmt(c.seamless_monthly_rub) + '/мес.';
      actBtn = '<button class="btn-action" type="button" onclick="setIncomeTo(' + pmFam + ')">Вернуть к порогу ' + fmt(pmFam) + '</button>';
    } else if (d.plus_1k_current_delta_rub < 0) {
      stCls = 'warn'; stLbl = 'У кромки обрыва 1 ПМ';
      figTxt = fmt(c.monthly_benefit_rub) + '/мес'; figCls = 'good'; subFig = fmt(c.annual_benefit_rub) + '/год · запас ' + fmt(c.margin_to_cliff_rub);
      explain = 'Премия +100 ₽ или +1 000 ₽ обнулит выплату и уменьшит бюджет семьи на ' + fmt(Math.abs(d.plus_1k_current_delta_rub)) + '/мес.';
      actBtn = '<button class="btn-action" type="button" onclick="setIncomeTo(' + (pmFam + 100) + ')">Добавить +100 ₽ (тест обрыва)</button>';
    } else {
      stCls = 'ok'; stLbl = 'Пособие назначено';
      figTxt = fmt(c.monthly_benefit_rub) + '/мес'; figCls = 'good'; subFig = fmt(c.annual_benefit_rub) + '/год · ставка ' + c.rate_pct + '%';
      explain = 'До порога семьи (' + fmt(pmFam) + '/мес) остаётся запас ' + fmt(c.margin_to_cliff_rub) + '.';
      actBtn = '<button class="btn-action ghost" type="button" onclick="setIncomeTo(' + pmFam + ')">Показать у края 1 ПМ</button>';
    }
    const trapCls = d.plus_1k_current_delta_rub < 0 ? 'bad' : 'good';
    kpis = '<div class="kpi-strip">'
      + '<div class="kpi-cell"><div class="kpi-lbl">Порог семьи (1 ПМ)</div><div class="kpi-val">' + fmt(pmFam) + '/мес</div><div class="kpi-sub">Запас: ' + fmt(c.margin_to_cliff_rub) + '</div></div>'
      + '<div class="kpi-cell"><div class="kpi-lbl">Премия +1 000 ₽ (ПП № 2330)</div><div class="kpi-val ' + trapCls + '">' + (d.plus_1k_current_delta_rub >= 0 ? '+' : '') + fmt(d.plus_1k_current_delta_rub) + '</div><div class="kpi-sub">Изменение бюджета семьи</div></div>'
      + '<div class="kpi-cell"><div class="kpi-lbl">Бесшовный (+1 000 ₽)</div><div class="kpi-val good">+' + fmt(d.plus_1k_seamless_delta_rub) + '</div><div class="kpi-sub">Выплата: ' + fmt(c.seamless_monthly_rub) + '/мес</div></div>'
      + '</div>';
    chartHtml = drawSocialSvg(d);
  }

  const taperBps = +document.getElementById('socTaper').value || 5000;
  const emtrCurPct = Math.round(((1000 - d.plus_1k_current_delta_rub) / 1000) * 100);
  const emtrSeamPct = Math.round(((1000 - d.plus_1k_seamless_delta_rub) / 1000) * 100);
  const proHtml =
    '<div class="pro-panel pro-only">'
    + '<div class="pro-panel-head"><span>PRO · ФОРМАЛЬНЫЙ АНАЛИЗ LEAN 4 (SOCIAL.UNIVERSALBENEFIT)</span>'
    + '<button class="pro-link" type="button" onclick="openMathModule(\'Social.UniversalBenefit\',\'\')">Все теоремы модуля →</button></div>'
    + '<div class="formula-box">b_seam(y) = b_base − ⌊max(0, y − y_PM) · taper / 10000⌋ | b_base = ' + fmt(okMon) + ', y_PM = ' + fmt(pmFam) + ', taper = ' + taperBps + ' bps</div>'
    + '<div class="pro-metrics">'
    + '<span><b>EMTR (+1 000 ₽ по ПП № 2330):</b> ' + emtrCurPct + '%</span>'
    + '<span><b>EMTR (бесшовный):</b> ' + emtrSeamPct + '%</span>'
    + '<span><b>Условие монотонности:</b> taperBps ≤ 10000 (' + (taperBps <= 10000 ? 'выполнено' : 'нарушено') + ')</span>'
    + '</div>'
    + '<div class="thm-chips">'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Social.UniversalBenefit\',\'universalBenefit_povertyTrap\')">universalBenefit_povertyTrap</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Social.UniversalBenefit\',\'universalBenefit_depositCliff\')">universalBenefit_depositCliff</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Social.UniversalBenefit\',\'universalBenefit_violates_familyMonotone\')">violates_familyMonotone</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Social.UniversalBenefit\',\'seamlessBenefit_familyMonotone\')">seamlessBenefit_familyMonotone</button>'
    + '</div></div>';

  document.getElementById('socOut').innerHTML =
    '<div class="hero-bar">'
    + '<div class="hero-left">'
    + '<span class="status-pill ' + stCls + '">' + esc(stLbl) + '</span>'
    + '<div class="hero-figure-row"><span class="hero-figure ' + figCls + '">' + esc(figTxt) + '</span><span class="hero-subfig">' + esc(subFig) + '</span></div>'
    + '<div class="hero-explain">' + esc(explain) + '</div>'
    + '</div>'
    + actBtn
    + '</div>'
    + chartHtml
    + kpis
    + '<div class="quiet-footer">'
    + '<details class="doc-drawer"><summary>Официальный протокол Lean 4 (ПП РФ № 2330)</summary>'
    + '<div class="doc-sheet"><div class="doc-head"><span>ПРОТОКОЛ РАСЧЁТА · LEAN 4.24.0</span><span>ПП РФ № 2330</span></div>'
    + '<pre class="doc-body" id="socNote">' + esc(d.document_note) + '</pre></div></details>'
    + '<div class="quiet-actions"><button class="btn-sec" data-target="socNote" onclick="copyText(this)">Копировать</button><button class="btn-sec" onclick="window.print()">Печать / PDF</button></div>'
    + '</div>'
    + proHtml;

  if (socChartMode === 'deposit') attachDepositHover();
  else attachSocialHover();
}

const SHIELD_META = {
  obshchepit: {
    kind: 'ФЗ', regime: 'НАЛОГ_ГОД', pub: '2025-11-28', decl: '2026-01-01', miny: 'NONE',
    who: 'Владельцы кафе, столовых и пекарен на УСН (оборот 20–272 млн ₽)',
    action: 'Приложить к возражению на требование ФНС или жалобе в УФНС',
    headline: 'Платить 5% НДС не нужно — действует льгота 0%',
    explain: 'Специальная льгота для общепита сильнее общего правила 5% НДС. Инспекция не вправе требовать с вас 5%.',
    letterTitle: 'Готовое возражение в налоговую инспекцию',
    letterBody: 'В ИФНС России (возражение на требование об уплате 5% НДС).\n\nНаша организация применяет УСН, работает в сфере общественного питания и отвечает критериям отраслевой льготы по НДС (ставка 0%). По правилам коллизионного приоритета (lex specialis) специальная льгота для общепита имеет приоритет перед общей ставкой 5% НДС при выручке свыше 20 млн ₽.\n\nТребование о доначислении 5% НДС неправомерно и подлежит отмене. Корректность вывода формально проверена в ядре Lean 4 (без противоречий и скрытых исключений).'
  },
  foiv_ecp: {
    kind: 'ФОИВ', regime: 'ОБЩИЙ_5ФЗ', pub: '2026-02-01', decl: '2026-02-05', miny: 'NONE',
    who: 'Граждане и ИП, которым отказали по письму или новому приказу ведомства',
    action: 'Подать жалобу на отмену отказа — приказ без Минюста не имеет силы',
    headline: 'Отказ незаконен — приказ не вступил в силу',
    explain: 'Приказ ведомства не зарегистрирован в Минюсте и не прошло 10 дней после публикации — применять его нельзя.',
    letterTitle: 'Готовая жалоба на незаконный отказ',
    letterBody: 'В вышестоящий орган / прокуратуру (жалоба на отказ со ссылкой на ведомственный приказ).\n\nОтказ основан на нормативном акте ФОИВ, не прошедшем обязательную государственную регистрацию в Минюсте России и применённом ранее истечения 10-дневного срока после официального опубликования.\n\nСогласно конституционному требованию опубликования и порядку вступления актов ФОИВ такой документ не порождает правовых последствий и не может использоваться для отказа гражданину или предпринимателю.'
  },
  gk333_hart: {
    kind: 'ФЗ', regime: 'ОБЩИЙ_5ФЗ', pub: '1994-12-08', decl: '1995-01-01', miny: 'NONE',
    who: 'Заёмщики, подрядчики и жильцы, кому выставили непомерный штраф',
    action: 'Подать ходатайство в суд — здесь нужна оценка живого судьи',
    headline: 'Машина не решает за судью — нужна оценка суда',
    explain: 'Критерий «явная несоразмерность неустойки» (ст. 333 ГК) зависит от жизненных обстоятельств. Система честно останавливается.',
    letterTitle: 'Пояснение для ходатайства в суд по ст. 333 ГК РФ',
    letterBody: 'В суд (к ходатайству о снижении неустойки по ст. 333 ГК РФ).\n\nВопрос о «явной несоразмерности» штрафа последствиям нарушения обязательства относится к оценочным категориям (барьер Харта) и не может разрешаться шаблонным алгоритмом ведомства или банка в одностороннем порядке.\n\nПрошу суд оценить фактический размер ущерба, ставку рефинансирования и имущественное положение стороны и снизить начисленную неустойку в порядке ст. 333 ГК РФ.'
  },
  art73: {
    kind: 'ФЗ', regime: 'ОБЩИЙ_5ФЗ', pub: '2024-05-05', decl: '2024-05-15', miny: 'NONE',
    who: 'Жители и компании регионов при споре о региональной льготе',
    action: 'Сослаться на приоритет закона субъекта РФ (ст. 73 Конституции)',
    headline: 'Действует закон вашего региона (ст. 73)',
    explain: 'По вопросам ведения субъекта РФ региональный закон сильнее противоречащего федерального акта.',
    letterTitle: 'Готовая правовая позиция по региональной льготе',
    letterBody: 'Правовая позиция по применению региональной льготы (ст. 73 Конституции РФ).\n\nОтказ в применении региональной меры поддержки со ссылкой на общий федеральный акт нарушает разграничение полномочий: вне пределов исключительного ведения РФ и совместного ведения субъект РФ обладает всей полнотой государственной власти, а его закон обладает приоритетом в случае коллизии.'
  }
};

function selectShieldCase(caseKey, skipRun) {
  tamperVisible = false;
  const meta = SHIELD_META[caseKey] || SHIELD_META.obshchepit;
  const sc = document.getElementById('shCase');
  if (sc) sc.value = caseKey;
  document.querySelectorAll('.case-item[data-case]').forEach(btn => {
    btn.classList.toggle('active', btn.dataset.case === caseKey);
  });
  const kindEl = document.getElementById('shKind');
  const regEl = document.getElementById('shRegime');
  const pubEl = document.getElementById('shPub');
  const declEl = document.getElementById('shDecl');
  const minyEl = document.getElementById('shMiny');
  if (kindEl) kindEl.value = meta.kind;
  if (regEl) regEl.value = meta.regime;
  if (pubEl) pubEl.value = meta.pub;
  if (declEl) declEl.value = meta.decl;
  if (minyEl) minyEl.value = meta.miny;
  if (!skipRun) runShield();
}

function toggleTamper() {
  tamperVisible = !tamperVisible;
  const el = document.getElementById('tamperStamp');
  const box = document.getElementById('tamperDetail');
  if (el) el.classList.toggle('hidden', !tamperVisible);
  if (box) box.classList.toggle('hidden', !tamperVisible);
}

function renderShield(d) {
  setLatency(d.elapsed_ms);
  const c = d.certificate, e = d.entry_check, t = d.tamper_check;
  const caseKey = (document.getElementById('shCase') && document.getElementById('shCase').value) || 'obshchepit';
  const meta = SHIELD_META[caseKey] || SHIELD_META.obshchepit;

  let stCls = 'ok', stLbl = 'Право подтверждено', figTxt = meta.headline, explain = meta.explain;
  if (e.violates_entry_floor) {
    stCls = 'bad';
    stLbl = 'Акт не имеет силы';
    figTxt = caseKey === 'foiv_ecp' ? meta.headline : 'Отказ незаконен — акт не вступил в силу';
    explain = caseKey === 'foiv_ecp'
      ? meta.explain
      : ('Минимальная законная дата вступления акта: ' + e.min_legal_date + ' (проверьте дату применения или регистрацию Минюста).');
  } else if (c.status === 'CERT_HART_ESCALATION') {
    stCls = 'warn';
    stLbl = 'Нужна оценка суда';
  }

  const leanWhy = c.status === 'CERT_HART_ESCALATION'
    ? 'Честная остановка: автомат не подменяет живого судью'
    : ('Проверено ' + c.proof_steps + ' шагов · подмена даты или факта ломает подпись SHA-256');

  const pipe =
    '<div class="pipe">'
    + '<div class="pipe-node ' + (e.violates_entry_floor ? 'bad' : '') + '"><b>1. Сила акта</b>' + (e.violates_entry_floor ? 'Нарушена' : 'С ' + esc(e.effective_from)) + '</div>'
    + '<div class="pipe-node"><b>2. Гипотеза</b>' + (c.proof_steps > 0 ? 'Доказана' : 'Харт') + '</div>'
    + '<div class="pipe-node"><b>3. Исключения</b>Опровергнуты</div>'
    + '<div class="pipe-node"><b>4. Контр-нормы</b>Отсеяны</div>'
    + '<div class="pipe-node"><b>5. Отпечаток</b><code>' + esc(c.sha256_short) + '</code></div>'
    + '</div>';
  const tamBtn = t ? '<button class="btn-sec btn-danger" onclick="toggleTamper()">Проверить защиту от подделки</button>' : '';
  const tamStamp = t ? ('<div id="tamperStamp" class="tamper-stamp ' + (tamperVisible ? '' : 'hidden') + '">ПОДДЕЛКА ОТВЕРГНУТА ЯДРОМ</div>') : '';
  const tamDetail = t ? ('<div id="tamperDetail" class="chart-notice ' + (tamperVisible ? '' : 'hidden') + '"><b>Если кто-то подделает дату или факт</b> (' + esc(t.orig_date) + ' → ' + esc(t.tampered_date) + '): оригинал проходит (<code>ok=' + t.orig_ok + '</code>), подделка мгновенно отвергается ядром Lean 4 (<code>ok=' + t.tampered_ok + '</code>).</div>') : '';

  const humanFull = meta.letterBody + '\n\n[Проверено ядром Lean 4 (RFLaw v5) · Норма: ' + c.winner_id + ' · SHA-256: ' + c.sha256_short + ']';

  const proShieldHtml =
    '<div class="pro-panel pro-only">'
    + '<div class="pro-panel-head"><span>PRO · СЕРТИФИКАТ КАРРИ–ХОВАРДА (VERIFYCERT)</span>'
    + '<button class="pro-link" type="button" onclick="openMathModule(\'ProofCarrying.Certificate\',\'\')">Теоремы верификатора →</button></div>'
    + '<div style="margin-top:8px">' + pipe + '</div>'
    + '<div class="formula-box">' + esc(c.motivation || c.effect) + '</div>'
    + '<div class="pro-metrics">'
    + '<span><b>Статус ядра:</b> <code>' + esc(c.status) + '</code></span>'
    + '<span><b>Шагов вывода:</b> ' + c.proof_steps + '</span>'
    + (t ? ('<span><b>Защита от подделки (' + esc(t.kind) + '):</b> orig=' + t.orig_ok + ', tampered=' + t.tampered_ok + '</span>') : '')
    + '</div>'
    + '<div class="thm-chips">'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'ProofCarrying.Certificate\',\'verifyCert_sound\')">verifyCert_sound</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'ProofCarrying.Certificate\',\'tampered_date_rejected\')">tampered_date_rejected</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Core.Temporal\',\'foivWithoutMinyustVoid\')">foivWithoutMinyustVoid</button>'
    + '</div></div>';

  document.getElementById('shOut').innerHTML =
    '<div class="hero-bar">'
    + '<div class="hero-left"><span class="status-pill ' + stCls + '">' + esc(stLbl) + '</span>'
    + '<div class="hero-figure-row"><span class="hero-figure" style="font-size:25px">' + esc(figTxt) + '</span></div>'
    + '<div class="hero-explain">' + esc(explain) + '</div></div>'
    + '<button class="btn-action" type="button" data-target="shHumanLetter" onclick="copyText(this)">Скопировать возражение</button>'
    + '</div>'
    + '<div class="kpi-strip">'
    + '<div class="kpi-cell"><div class="kpi-lbl">Кому это пригодится</div><div class="kpi-text">' + esc(meta.who) + '</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Что делать дальше</div><div class="kpi-text">' + esc(meta.action) + '</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Зачем тут Lean 4</div><div class="kpi-text">' + esc(leanWhy) + '</div></div>'
    + '</div>'
    + tamDetail
    + '<div class="letter-box">' + tamStamp
    + '<div class="letter-head"><span>' + esc(meta.letterTitle) + '</span><span>Для вставки в жалобу / заявление</span></div>'
    + '<pre class="letter-text" id="shHumanLetter">' + esc(humanFull) + '</pre>'
    + '<div class="letter-seal"><span>Криптографическая печать Lean 4 · <code>' + esc(c.winner_id) + '</code></span><span>SHA-256: <code>' + esc(c.sha256_short) + '</code></span></div>'
    + '</div>'
    + '<div class="quiet-footer">'
    + '<details class="doc-drawer"><summary>Технический сертификат Lean 4 (формулы, 5 этапов проверки)</summary>'
    + pipe
    + '<div class="doc-sheet"><div class="doc-head"><span>ТЕХНИЧЕСКИЙ ВЫВОД · ' + esc(c.status) + '</span><span>Шагов: ' + c.proof_steps + '</span></div>'
    + '<pre class="doc-body" id="shNote">' + esc(d.objection_text) + '</pre></div></details>'
    + '<div class="quiet-actions">' + tamBtn + '<button class="btn-sec" onclick="window.print()">Печать / PDF</button></div>'
    + '</div>'
    + proShieldHtml;
}

function drawBizSvg(cliffVal, seamVal, arbCliff, arbSeam) {
  const W = 580, H = 148, maxV = Math.max(cliffVal, seamVal, arbCliff, arbSeam, 100000);
  const wBar = v => Math.max(4, (Math.max(0, v) / maxV) * 285);
  return '<div class="chart-stage">'
    + '<div class="chart-top"><span class="chart-title">Сравнение налоговой нагрузки: пороги 425-ФЗ против бесшовной шкалы</span></div>'
    + '<svg viewBox="0 0 ' + W + ' ' + H + '" width="100%" height="' + H + '">'
    + '<text x="0" y="24" fill="var(--muted)" font-size="11.5">НДС 425-ФЗ (скачок):</text>'
    + '<rect x="188" y="12" width="' + wBar(cliffVal).toFixed(1) + '" height="16" rx="4" fill="#e11d48"/>'
    + '<text x="' + (196 + wBar(cliffVal)).toFixed(1) + '" y="24" fill="var(--text)" font-weight="700" font-size="11">' + fmt(cliffVal) + '</text>'
    + '<text x="0" y="54" fill="var(--muted)" font-size="11.5">Бесшовный НДС:</text>'
    + '<rect x="188" y="42" width="' + wBar(seamVal).toFixed(1) + '" height="16" rx="4" fill="#059669"/>'
    + '<text x="' + (196 + wBar(seamVal)).toFixed(1) + '" y="54" fill="var(--text)" font-weight="700" font-size="11">' + fmt(seamVal) + '</text>'
    + '<text x="0" y="94" fill="var(--muted)" font-size="11.5">Выгода дробления (425):</text>'
    + '<rect x="188" y="82" width="' + wBar(arbCliff).toFixed(1) + '" height="16" rx="4" fill="#fb7185"/>'
    + '<text x="' + (196 + wBar(arbCliff)).toFixed(1) + '" y="94" fill="var(--text)" font-weight="700" font-size="11">' + fmt(arbCliff) + '</text>'
    + '<text x="0" y="124" fill="var(--muted)" font-size="11.5">Дробление (бесшовный):</text>'
    + '<rect x="188" y="112" width="' + wBar(arbSeam).toFixed(1) + '" height="16" rx="4" fill="#2563eb"/>'
    + '<text x="' + (196 + wBar(arbSeam)).toFixed(1) + '" y="124" fill="var(--text)" font-weight="700" font-size="11">' + fmt(arbSeam) + '</text>'
    + '</svg></div>';
}

function renderBiz(d) {
  setLatency(d.elapsed_ms);
  if (d.mode === 'NPD') {
    const pct = Math.min(100, (d.annual_income_rub / 2400000) * 100);
    const stCls = d.over_limit_2400k ? 'bad' : (pct > 85 ? 'warn' : 'ok');
    const stLbl = d.over_limit_2400k ? 'Лимит 2.4 млн превышен' : 'В рамках НПД';
    document.getElementById('bizOut').innerHTML =
      '<div class="hero-bar"><div class="hero-left"><span class="status-pill ' + stCls + '">' + stLbl + '</span>'
      + '<div class="hero-figure-row"><span class="hero-figure">' + fmt(d.total_tax_rub) + '</span><span class="hero-subfig">налог за год</span></div>'
      + '<div class="hero-explain">' + (d.over_limit_2400k ? 'Избыток сверх 2.4 млн ₽ обложен НДФЛ 13%.' : ('Запас до лимита 2.4 млн ₽: ' + fmt(d.margin_to_2400k_rub))) + '</div>'
      + '</div></div>'
      + '<div class="ruler-wrap"><div class="ruler-bar"><div class="ruler-fill" style="width:' + pct.toFixed(1) + '%;background:' + (d.over_limit_2400k ? '#e11d48' : '#059669') + '"></div></div></div>'
      + '<div class="kpi-strip">'
      + '<div class="kpi-cell"><div class="kpi-lbl">Годовой доход</div><div class="kpi-val">' + fmt(d.annual_income_rub) + '</div></div>'
      + '<div class="kpi-cell"><div class="kpi-lbl">Налог НПД</div><div class="kpi-val">' + fmt(d.npd_tax_rub) + '</div></div>'
      + '<div class="kpi-cell"><div class="kpi-lbl">Доплата НДФЛ (13%)</div><div class="kpi-val ' + (d.ndfl_tax_rub > 0 ? 'bad' : 'good') + '">' + fmt(d.ndfl_tax_rub) + '</div></div>'
      + '</div>';
    return;
  }

  const pct = d.next_cliff_rub > 0 ? Math.min(100, (d.annual_rev_rub / d.next_cliff_rub) * 100) : 100;
  let stCls = !d.kept_usn ? 'bad' : (d.vat_bps > 0 && d.annual_rev_rub <= 20500000 ? 'bad' : (d.margin_to_next_cliff_rub < 3000000 ? 'warn' : 'ok'));
  let stLbl = d.kept_usn ? ('УСН · НДС ' + (d.vat_bps / 100) + '%') : 'Срыв с УСН на ОСНО';
  let figTxt = fmt(d.cliff_vat_rub);
  let figCls = d.cliff_vat_rub > 0 && d.annual_rev_rub === 20000001 ? 'bad' : '';
  let subFig = 'НДС по 425-ФЗ (бесшовный: ' + fmt(d.seamless_vat_rub) + ')';
  let explain = d.annual_rev_rub === 20000001
    ? 'Лишний 1 ₽ выручки сверх 20 млн ₽ включил 5% НДС на весь оборот сразу.'
    : (d.next_cliff_rub > 0 ? ('До следующего порога (' + fmt(d.next_cliff_rub) + ') осталось ' + fmt(d.margin_to_next_cliff_rub) + '.') : 'Оборот выше лимита УСН 490.5 млн ₽.');
  let actBtn = '';
  if (d.annual_rev_rub === 20000001) {
    actBtn = '<button class="btn-action" type="button" onclick="setBizRevQuick(20000000)">Снизить на 1 ₽ (0% НДС)</button>';
  } else if (d.annual_rev_rub === 20000000) {
    actBtn = '<button class="btn-action ghost" type="button" onclick="setBizRevQuick(20000001)">Прибавить +1 ₽ (тест скачка)</button>';
  }

  const splitBoundRub = 6450000.02;
  const proBizHtml =
    '<div class="pro-panel pro-only">'
    + '<div class="pro-panel-head"><span>PRO · ТРИЛЕММА НАЛОГОВОГО МЕХАНИЗМА (TAXTRILEMMA)</span>'
    + '<button class="pro-link" type="button" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'\')">Теоремы трилеммы →</button></div>'
    + '<div class="formula-box">seamlessVat(x) = ((x − 20M)₊·500 + (x − 272.5M)₊·200) / 10000 | x = ' + fmt(d.annual_rev_rub) + '</div>'
    + '<div class="pro-metrics">'
    + '<span><b>Доказанный потолок дробления (seamlessVat2026_splitBound):</b> ≤ ' + fmt(splitBoundRub) + '</span>'
    + '<span><b>Фактическая выгода дробления (бесшовный k=2):</b> ' + fmt(d.split_k2_seamless_net_saving_rub) + '</span>'
    + '<span><b>425-ФЗ (k=2):</b> ' + fmt(d.split_k2_cliff_net_saving_rub) + ' (НДС) / ' + fmt(d.split_k2_full_biz_net_saving_rub) + ' (всего)</span>'
    + '</div>'
    + '<div class="thm-chips">'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'tax_trilemma_impossibility\')">tax_trilemma_impossibility</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'cliffVat_violates_netMonotone\')">cliffVat_violates_netMonotone</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'marginalScale_netMonotone\')">marginalScale_netMonotone</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'seamlessVat2026_splitBound\')">seamlessVat2026_splitBound</button>'
    + '</div></div>';

  document.getElementById('bizOut').innerHTML =
    '<div class="hero-bar"><div class="hero-left">'
    + '<span class="status-pill ' + stCls + '">' + esc(stLbl) + '</span>'
    + '<div class="hero-figure-row"><span class="hero-figure ' + figCls + '">' + esc(figTxt) + '</span><span class="hero-subfig">' + esc(subFig) + '</span></div>'
    + '<div class="hero-explain">' + esc(explain) + '</div>'
    + '</div>' + actBtn + '</div>'
    + '<div class="ruler-wrap"><div class="ruler-bar"><div class="ruler-fill" style="width:' + pct.toFixed(1) + '%;background:' + (d.kept_usn ? '#2563eb' : '#e11d48') + '"></div></div></div>'
    + drawBizSvg(d.cliff_vat_rub, d.seamless_vat_rub, d.split_k2_full_biz_net_saving_rub, d.split_k2_seamless_net_saving_rub)
    + '<div class="kpi-strip">'
    + '<div class="kpi-cell"><div class="kpi-lbl">Нагрузка (1 юрлицо)</div><div class="kpi-val">' + fmt(d.total_biz_burden_rub) + '</div><div class="kpi-sub">Все налоги за год</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Бесшовный НДС</div><div class="kpi-val good">' + fmt(d.seamless_vat_rub) + '</div><div class="kpi-sub">Без скачка у 20 млн</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Арбитраж k=2 (425-ФЗ)</div><div class="kpi-val bad">' + fmt(d.split_k2_full_biz_net_saving_rub) + '</div><div class="kpi-sub">Выгода дробления</div></div>'
    + '</div>'
    + proBizHtml;
}

function renderDiffBlock(diffRes) {
  if (!diffRes || !diffRes.diff_lines || !diffRes.diff_lines.length) {
    return '<div class="diff-view"><div class="diff-head"><span>Дифф поправок (.rflaw)</span><span>Пакет чист</span></div></div>';
  }
  const linesHtml = diffRes.diff_lines.map(ln => {
    let cls = 'diff-line';
    if (ln.startsWith('+') && !ln.startsWith('+++')) cls += ' diff-add';
    else if (ln.startsWith('-') && !ln.startsWith('---')) cls += ' diff-del';
    else if (ln.startsWith('@@')) cls += ' diff-hunk';
    return '<div class="' + cls + '">' + esc(ln) + '</div>';
  }).join('');
  return '<div class="diff-view"><div class="diff-head"><span>Дифф авторемонта BillRepair (.rflaw)</span><span>+' + diffRes.added_count + ' / −' + diffRes.removed_count + '</span></div><div class="diff-scroll">' + linesHtml + '</div></div>';
}

function renderOrv(d, diffRes) {
  setLatency(d.elapsed_ms);
  const okAll = d.consistent && d.broken_blankets_count === 0 && d.dead_norms_count === 0;
  const stCls = okAll ? 'ok' : 'bad';
  const stLbl = okAll ? 'Законопроект чист' : ('Найдены дефекты (' + d.repair_steps + ' правки)');
  const actBtn = d.corpus_name === 'nkrf_usn_nds_draft.rflaw'
    ? '<button class="btn-action" type="button" onclick="presetOrv(\'nkrf_repaired_bill.rflaw\',\'2026-03-10\')">Открыть отремонтированный</button>'
    : '<button class="btn-action ghost" type="button" onclick="presetOrv(\'nkrf_usn_nds_draft.rflaw\',\'2026-02-15\')">Проверить черновик (5 дефектов)</button>';

  const patches = (d.repair_actions || []).map((a, i) => '<div class="patch-row">' + (i + 1) + '. ' + esc(a) + '</div>').join('');
  const totalDefects = d.broken_blankets_count + d.dead_norms_count + (d.consistent ? 0 : 1);

  const conflictBox = d.conflict
    ? '<div class="formula-box">Свидетель коллизии CompleteProver: пара <b>' + esc(d.conflict.pair) + '</b> | булевы: ' + esc(d.conflict.bools) + ' | числа: ' + esc(d.conflict.ints) + '</div>'
    : '<div class="formula-box">CompleteProver доказал непротиворечивость на всём клеточном разбиении окружения фактов.</div>';
  const proOrvHtml =
    '<div class="pro-panel pro-only">'
    + '<div class="pro-panel-head"><span>PRO · COMPLETEPROVER И СИНТЕЗАТОР BILLREPAIR</span>'
    + '<button class="pro-link" type="button" onclick="openMathModule(\'NormLogic.CompleteProver\',\'\')">Теоремы решателя →</button></div>'
    + conflictBox
    + (patches ? ('<div class="patch-grid">' + patches + '</div>') : '')
    + '<div class="thm-chips">'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'NormLogic.CompleteProver\',\'proveCorpusConsistent_sound\')">proveCorpusConsistent_sound</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'NormLogic.CompleteProver\',\'isNormDeadDec_sound\')">isNormDeadDec_sound</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'NormLogic.BillRepair\',\'synthesizeRepairPlan_sound\')">synthesizeRepairPlan_sound</button>'
    + '<button class="thm-chip" type="button" onclick="openMathModule(\'VerifiedBills\',\'nkrfRepaired2026_kernelConsistent\')">nkrfRepaired2026_kernelConsistent</button>'
    + '</div></div>';

  document.getElementById('orvOut').innerHTML =
    '<div class="hero-bar"><div class="hero-left">'
    + '<span class="status-pill ' + stCls + '">' + esc(stLbl) + '</span>'
    + '<div class="hero-figure-row"><span class="hero-figure ' + (okAll ? 'good' : 'bad') + '">' + esc(okAll ? 'ПРИНЯТЬ' : 'ОТКЛОНИТЬ') + '</span>'
    + '<span class="hero-subfig">' + esc(d.corpus_name) + ' · ' + esc(d.date) + '</span></div>'
    + '<div class="hero-explain">' + esc(okAll ? 'Коллизий, сломанных бланкетов и мёртвых норм не обнаружено.' : 'CompleteProver обнаружил противоречия; ниже показан точный дифф автоправок.') + '</div>'
    + '</div>' + actBtn + '</div>'
    + '<div class="kpi-strip">'
    + '<div class="kpi-cell"><div class="kpi-lbl">Проверено норм</div><div class="kpi-val">' + d.norms_count + '</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Дефекты (бланкеты / мёртвые)</div><div class="kpi-val ' + (totalDefects ? 'bad' : 'good') + '">' + d.broken_blankets_count + ' / ' + d.dead_norms_count + '</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Поправки BillRepair</div><div class="kpi-val">' + d.repair_steps + '</div></div>'
    + '</div>'
    + renderDiffBlock(diffRes)
    + '<div class="quiet-footer">'
    + '<details class="doc-drawer"><summary>Патчи и заключение ОРВ Lean 4 CompleteProver</summary>'
    + (patches ? ('<div class="patch-grid">' + patches + '</div>') : '')
    + '<div class="doc-sheet"><div class="doc-head"><span>ЗАКЛЮЧЕНИЕ ОРВ · LEAN 4 COMPLETEPROVER</span><span>' + esc(d.corpus_name) + '</span></div>'
    + '<pre class="doc-body" id="orvNote">' + esc(d.orv_text) + '</pre></div></details>'
    + '<div class="quiet-actions"><button class="btn-sec" data-target="orvNote" onclick="copyText(this)">Копировать</button><button class="btn-sec" onclick="window.print()">Печать / PDF</button></div>'
    + '</div>'
    + proOrvHtml;
}

function setMathTab(tab) {
  mathTab = tab;
  renderMathView();
}
function setMathSec(sec) {
  mathSection = sec;
  mathQuery = '';
  renderMathView();
}
function onMathSearch(val) {
  mathQuery = val;
  if (val.trim()) {
    mathSection = 'ALL';
    document.querySelectorAll('.mod-chip[data-sec]').forEach(ch => {
      ch.classList.toggle('active', ch.dataset.sec === 'ALL');
    });
  }
  renderMathBody();
}

function renderMathBody() {
  const cat = MATH_CATALOG;
  const host = document.getElementById('mathBody');
  if (!cat || !host) return;
  if (mathTab === 'mutations') {
    const items = (cat.mutations && cat.mutations.items) || [];
    host.innerHTML = '<div class="thm-list">' + items.map(m =>
      '<div class="mut-card">'
      + '<div class="thm-head"><span class="thm-name">' + esc(m.id) + '</span>'
      + '<span class="ax-pill pure">' + esc(m.killed_by) + '</span></div>'
      + '<div class="thm-doc">' + esc(m.desc) + '</div>'
      + '<div class="mut-meta"><span>Файл: <code>' + esc(m.file) + '</code></span><span>Время: ' + m.elapsed_sec + ' с</span></div>'
      + '<pre class="lean-sig">' + esc(m.detail) + '</pre>'
      + '</div>'
    ).join('') + '</div>';
    return;
  }

  const q = (mathQuery || '').trim().toLowerCase();
  const filtered = (cat.theorems || []).filter(t => {
    if (mathSection !== 'ALL' && t.section !== mathSection) return false;
    if (!q) return true;
    return (t.full_name + ' ' + t.doc + ' ' + t.signature + ' ' + t.file).toLowerCase().includes(q);
  });

  if (!filtered.length) {
    host.innerHTML = '<div class="card" style="display:flex;justify-content:space-between;align-items:center;gap:12px">'
      + '<span>По запросу «' + esc(mathQuery) + '» в разделе <code>' + esc(mathSection) + '</code> теорем не найдено.</span>'
      + '<button class="btn-sec" type="button" onclick="setMathSec(\'ALL\')">Показать все ' + cat.total_theorems + ' теорем</button>'
      + '</div>';
    return;
  }

  const resetBtn = q
    ? '<button class="btn-sec" type="button" onclick="setMathSec(mathSection)">Сбросить поиск</button>'
    : '';

  host.innerHTML = '<div style="display:flex;justify-content:space-between;align-items:center;font-size:12px;color:var(--muted);margin-bottom:8px">'
    + '<span>Показано теорем: <b>' + filtered.length + '</b> из ' + cat.total_theorems + '</span>' + resetBtn + '</div>'
    + '<div class="thm-list">' + filtered.map(t => {
      const axText = t.is_pure ? '0 аксиом (конструктивно)' : t.axioms.join(', ');
      const loc = t.file ? (t.file + ':' + t.line) : t.section;
      return '<div class="thm-card">'
        + '<div class="thm-head">'
        + '<span class="thm-name">#' + t.index + ' · ' + esc(t.full_name) + '</span>'
        + '<span class="ax-pill ' + (t.is_pure ? 'pure' : '') + '">' + esc(axText) + '</span>'
        + '</div>'
        + (t.doc ? ('<div class="thm-doc">' + esc(t.doc) + '</div>') : '')
        + '<div class="thm-loc" style="margin-bottom:6px">Модуль: <code>' + esc(t.section) + '</code> · Источник: <code>' + esc(loc) + '</code></div>'
        + '<pre class="lean-sig">' + esc(t.signature) + '</pre>'
        + '</div>';
    }).join('') + '</div>';
}

function renderMathView() {
  const cat = MATH_CATALOG;
  const root = document.getElementById('mathRoot');
  if (!root) return;
  if (!cat) {
    root.innerHTML = '<div class="card">Каталог теорем не загружен.</div>';
    return;
  }
  const mut = cat.mutations || {};
  const featuredHtml =
    '<div class="math-featured">'
    + '<div class="math-feat-card" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'tax_trilemma_impossibility\')">'
    + '<div class="math-feat-tag">Теорема невозможности · Mechanism</div>'
    + '<div class="math-feat-title">Трилемма налогового механизма</div>'
    + '<div class="math-feat-formula">¬ (StrictlyProgressive T ∧ SplitProof T)</div>'
    + '<div class="math-feat-desc">Ни одна строго прогрессивная шкала не может одновременно иметь нулевой выигрыш от дробления.</div></div>'
    + '<div class="math-feat-card" onclick="openMathModule(\'Mechanism.TaxTrilemma\',\'marginalScale_netMonotone\')">'
    + '<div class="math-feat-tag">Конструктивная реформа · Mechanism</div>'
    + '<div class="math-feat-title">Теорема бесшовной шкалы НДС/налогов</div>'
    + '<div class="math-feat-formula">sumDeltaBps bs ≤ 10000 → NetMonotone (marginalScaleKop bs)</div>'
    + '<div class="math-feat-desc">При маржинальной сумме ≤ 100% чистый доход монотонен и дробление ограничено константой.</div></div>'
    + '<div class="math-feat-card" onclick="openMathModule(\'Social.UniversalBenefit\',\'seamlessBenefit_familyMonotone\')">'
    + '<div class="math-feat-tag">Социальная защита · ПП № 2330</div>'
    + '<div class="math-feat-formula">taperBps ≤ 10000 → FamilyIncomeMonotone (totalSeamlessMonthlyKop ...)</div>'
    + '<div class="math-feat-desc">Устраняет ловушку бедности −219 252 ₽/год: каждый заработанный рубль увеличивает доход семьи.</div></div>'
    + '<div class="math-feat-card" onclick="openMathModule(\'ProofCarrying.Certificate\',\'verifyCert_sound\')">'
    + '<div class="math-feat-tag">Карри–Ховард и ОРВ · Ядро без Z3</div>'
    + '<div class="math-feat-formula">verifyCert corpus cert = true → winner ∈ winningNorms corpus</div>'
    + '<div class="math-feat-desc">Сертификат математически гарантирует применимость нормы и отвергает подмену дат/фактов.</div></div>'
    + '</div>';

  const secChips = '<button type="button" class="mod-chip ' + (mathSection === 'ALL' ? 'active' : '') + '" data-sec="ALL" onclick="setMathSec(\'ALL\')">Все (' + cat.total_theorems + ')</button>'
    + (cat.sections || []).map(s =>
      '<button type="button" class="mod-chip ' + (mathSection === s.id ? 'active' : '') + '" data-sec="' + esc(s.id) + '" onclick="setMathSec(\'' + esc(s.id) + '\')">' + esc(s.short) + ' (' + s.count + ')</button>'
    ).join('');

  root.innerHTML =
    '<div class="card stage-card" style="margin-bottom:14px">'
    + '<div class="kpi-strip" style="border-top:0;padding-top:0;margin-bottom:0">'
    + '<div class="kpi-cell"><div class="kpi-lbl">Доказано теорем (Audit.lean)</div><div class="kpi-val good">' + cat.total_theorems + '</div><div class="kpi-sub">Lean ' + esc(cat.lean_version) + ' · 0 sorryAx · 0 ofReduceBool</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Формальных модулей</div><div class="kpi-val">' + (cat.sections || []).length + '</div><div class="kpi-sub">Даты, темпоральность, НК РФ, ПП № 2330, ОРВ</div></div>'
    + '<div class="kpi-cell"><div class="kpi-lbl">Мутационная стойкость</div><div class="kpi-val good">' + (mut.killed_count || 0) + ' / ' + (mut.total_mutations || 0) + ' (' + (mut.mutation_score_pct || 0) + '%)</div><div class="kpi-sub">Реальные инъекции багов в исходники</div></div>'
    + '</div>'
    + featuredHtml
    + '<details class="quiet-drawer" style="margin:0 0 12px;border-top:0;padding-top:0;background:var(--surface2);padding:8px 12px;border-radius:10px;border:1px solid var(--border)">'
    + '<summary style="color:var(--text-soft)">Шпаргалка: как читать запись теорем Lean 4 (theorem, ConflictNorm, ValidDate...)</summary>'
    + '<div style="font-size:12px;color:var(--text-soft);line-height:1.5;display:grid;gap:4px">'
    + '<div><code>theorem имя (a b : ConflictNorm) : ...</code> — строгое утверждение, доказанное сразу для <b>любых</b> двух норм права <code>a</code> и <code>b</code> (а не для 2–3 примеров).</div>'
    + '<div><code>ValidDate</code> — календарно корректная дата (тип исключает «30 февраля»).</div>'
    + '<div><code>NetMonotone T</code> — рост выручки не уменьшает чистый остаток после налога; <code>FamilyIncomeMonotone</code> — рост зарплаты всегда повышает бюджет семьи.</div>'
    + '<div><code>[propext, Quot.sound]</code> — стандартные аксиомы Lean 4; главное, что среди аксиом <b>нет</b> <code>sorryAx</code> (дыр) и <code>ofReduceBool</code> (подмены вычислением).</div>'
    + '</div></details>'
    + '<div class="math-toolbar">'
    + '<input id="mathSearch" type="search" value="' + esc(mathQuery) + '" placeholder="Поиск по имени теоремы, формуле, файлу или описанию..." oninput="onMathSearch(this.value)"/>'
    + '<div class="seg" style="margin-bottom:0;width:290px">'
    + '<button type="button" class="' + (mathTab === 'theorems' ? 'active' : '') + '" onclick="setMathTab(\'theorems\')">Теоремы (' + cat.total_theorems + ')</button>'
    + '<button type="button" class="' + (mathTab === 'mutations' ? 'active' : '') + '" onclick="setMathTab(\'mutations\')">Мутации (' + (mut.killed_count || 0) + ')</button>'
    + '</div></div>'
    + (mathTab === 'theorems' ? ('<div class="mod-strip">' + secChips + '</div>') : '')
    + '<div id="mathBody"></div>'
    + '</div>';
  renderMathBody();
}

async function postApi(url, body, renderer, snapKey, outId) {
  if (IS_DEMO && SNAPSHOT && SNAPSHOT[snapKey]) {
    renderer(SNAPSHOT[snapKey], snapKey === 'orv_draft' ? SNAPSHOT.orv_diff : null);
    return;
  }
  try {
    const r = await fetch(url, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) });
    const data = await r.json();
    if (!r.ok || data.error) throw new Error(data.error || ('HTTP ' + r.status));
    renderer(data);
  } catch (err) {
    if (outId) document.getElementById(outId).innerHTML = '<pre class="doc-body">Ошибка запроса: ' + esc(err.message) + '</pre>';
  }
}

function runSocial() {
  const adults = +document.getElementById('socAdults').value;
  const children = +document.getElementById('socKids').value;
  const inc = +document.getElementById('socInc').value;
  const dep = +document.getElementById('socDep').value;
  const pm = +document.getElementById('socPm').value;
  const pmFam = (adults + children) * pm;
  let snapKey = 'social';
  if (dep > pm) snapKey = 'social_deposit_trap';
  else if (inc > pmFam && SNAPSHOT && SNAPSHOT.social_trap) snapKey = 'social_trap';

  postApi('/api/social', {
    adults,
    children,
    monthly_income_rub: inc,
    annual_deposit_interest_rub: dep,
    pm_per_capita_rub: pm,
    pm_child_rub: +document.getElementById('socPmC').value,
    taper_bps: +document.getElementById('socTaper').value,
  }, renderSocial, snapKey, 'socOut');
}

function runShield() {
  postApi('/api/shield', {
    case_key: document.getElementById('shCase').value,
    act_kind: document.getElementById('shKind').value,
    act_regime: document.getElementById('shRegime').value,
    pub_date: document.getElementById('shPub').value,
    decl_date: document.getElementById('shDecl').value,
    minyust: document.getElementById('shMiny').value,
  }, renderShield, 'shield', 'shOut');
}

function runBiz() {
  const mode = document.getElementById('bizMode').value;
  const rev = +document.getElementById('bizRev').value;
  let snapKey = 'biz_usn';
  if (mode === 'NPD' && SNAPSHOT && SNAPSHOT.biz_npd) snapKey = 'biz_npd';
  else if (rev === 20000001 && SNAPSHOT && SNAPSHOT.biz_usn_20m) snapKey = 'biz_usn_20m';

  postApi('/api/biz', {
    mode,
    usn_annual_rev_rub: rev,
    npd_ind_monthly_rub: +document.getElementById('npdInd').value,
    npd_leg_monthly_rub: +document.getElementById('npdLeg').value,
  }, renderBiz, snapKey, 'bizOut');
}

async function runOrv() {
  const payload = {
    corpus_name: document.getElementById('orvCorpus').value,
    date: document.getElementById('orvDate').value,
  };
  if (IS_DEMO && SNAPSHOT && SNAPSHOT.orv_draft) {
    renderOrv(SNAPSHOT.orv_draft, SNAPSHOT.orv_diff);
    return;
  }
  try {
    const [r1, r2] = await Promise.all([
      fetch('/api/orv', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(payload) }),
      fetch('/api/orv_diff', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(payload) }),
    ]);
    const [d1, d2] = await Promise.all([r1.json(), r2.json()]);
    if (!r1.ok || d1.error) throw new Error(d1.error || ('HTTP ' + r1.status));
    renderOrv(d1, d2);
  } catch (err) {
    document.getElementById('orvOut').innerHTML = '<pre class="doc-body">Ошибка ОРВ: ' + esc(err.message) + '</pre>';
  }
}

fillSelects();
selectShieldCase('obshchepit', true);
updateSocSummary();
syncSocLbl();
syncDepLbl();
syncTaperLbl();
syncBizLbl();
if (SNAPSHOT) {
  renderSocial(SNAPSHOT.social);
  renderShield(SNAPSHOT.shield);
  renderBiz(SNAPSHOT.biz_usn);
  renderOrv(SNAPSHOT.orv_draft, SNAPSHOT.orv_diff);
} else {
  runSocial();
  runShield();
  runBiz();
  runOrv();
}
