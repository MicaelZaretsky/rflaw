/-
  RFLaw.NormLogic.TemporalAmendmentImpact — Вечный битемпоральный семантический дифф
  поправок на всю бесконечную будущую ось времени `∀ d ≥ d₀` (`0 sorry`, без `Z3`).

  Доказывает конечную редукцию «Время × Клетки» (`snapDate` × `snapEnvFor`):
  любой будущий законопроект с отложенным вступлением в силу или сроком утраты
  силы (sunset clause / «бомба замедленного действия») проверяется в конечном наборе
  критических дат `collectCriticalDates`, гарантируя свойство для ВСЕХ будущих дат.
-/

import RFLaw.NormLogic.AmendmentImpact

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.NormLogic
open RFLaw.VerifiedBills

/-- Шаг поиска максимальной критической даты `≤ d`. -/
def snapDateStep (d best p : ValidDate) : ValidDate :=
  if p.toYMD ≤ d.toYMD && best.toYMD < p.toYMD then p else best

def snapDateAux (pts : List ValidDate) (d best : ValidDate) : ValidDate :=
  pts.foldl (snapDateStep d) best

/-- Канонический представитель временной зоны `d` среди критических дат `pts ∪ {d₀}`:
    возвращает наибольшую критическую дату `≤ d`. -/
def snapDate (pts : List ValidDate) (d0 d : ValidDate) : ValidDate :=
  snapDateAux pts d d0

/-- Все критические даты корпуса `all` начиная с контрольной даты `d₀`:
    `d₀`, все даты вступления в силу `effectiveFrom? ≥ d₀` и все даты утраты силы `repealedDate ≥ d₀`. -/
def collectCriticalDates (all : List LegalNorm) (d0 : ValidDate) : List ValidDate :=
  d0 :: all.flatMap (fun n =>
    let effL := match effectiveFrom? n.actMeta with
      | some eff => if d0.toYMD ≤ eff.toYMD then [eff] else []
      | none => []
    let repL := match n.actMeta.repealedDate with
      | some rep => if d0.toYMD ≤ rep.toYMD then [rep] else []
      | none => []
    effL ++ repL)

private theorem snapDateAux_mem (pts : List ValidDate) (d best : ValidDate) :
    snapDateAux pts d best ∈ best :: pts := by
  induction pts generalizing best with
  | nil => simp [snapDateAux]
  | cons hd tl ih =>
      have hRec : snapDateAux (hd :: tl) d best = snapDateAux tl d (snapDateStep d best hd) := rfl
      rw [hRec]
      have hSub := ih (snapDateStep d best hd)
      rw [List.mem_cons] at hSub ⊢
      by_cases hC : (hd.toYMD ≤ d.toYMD && best.toYMD < hd.toYMD) = true
      · have hEq : snapDateStep d best hd = hd := by unfold snapDateStep; simp [hC]
        rw [hEq] at hSub ⊢
        rcases hSub with hHead | hInTl
        · right; rw [hHead]; exact List.mem_cons_self
        · right; exact List.mem_cons_of_mem hd hInTl
      · have hCf : (hd.toYMD ≤ d.toYMD && best.toYMD < hd.toYMD) = false := Bool.eq_false_iff.mpr hC
        have hEq : snapDateStep d best hd = best := by unfold snapDateStep; simp [hCf]
        rw [hEq] at hSub ⊢
        rcases hSub with hHead | hInTl
        · left; exact hHead
        · right; exact List.mem_cons_of_mem hd hInTl

private theorem snapDateAux_le_d (pts : List ValidDate) (d best : ValidDate)
    (hBest : best.toYMD ≤ d.toYMD) :
    (snapDateAux pts d best).toYMD ≤ d.toYMD := by
  induction pts generalizing best with
  | nil => simpa [snapDateAux] using hBest
  | cons hd tl ih =>
      have hRec : snapDateAux (hd :: tl) d best = snapDateAux tl d (snapDateStep d best hd) := rfl
      rw [hRec]
      apply ih
      unfold snapDateStep
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact hCond.1
      · exact hBest

private theorem snapDateAux_mono (pts : List ValidDate) (d best : ValidDate) :
    best.toYMD ≤ (snapDateAux pts d best).toYMD := by
  induction pts generalizing best with
  | nil => simp [snapDateAux]
  | cons hd tl ih =>
      have hRec : snapDateAux (hd :: tl) d best = snapDateAux tl d (snapDateStep d best hd) := rfl
      rw [hRec]
      have hStep : best.toYMD ≤ (snapDateStep d best hd).toYMD := by
        unfold snapDateStep
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          exact Nat.le_of_lt hCond.2
        · exact Nat.le_refl _
      exact Nat.le_trans hStep (ih _)

private theorem snapDateAux_ge_all (pts : List ValidDate) (d best : ValidDate) :
    ∀ c ∈ pts, c.toYMD ≤ d.toYMD → c.toYMD ≤ (snapDateAux pts d best).toYMD := by
  induction pts generalizing best with
  | nil => intro c hc; contradiction
  | cons hd tl ih =>
      intro c hc hcd
      have hRec : snapDateAux (hd :: tl) d best = snapDateAux tl d (snapDateStep d best hd) := rfl
      rw [hRec]
      rw [List.mem_cons] at hc
      rcases hc with rfl | hTl
      · have hStepHd : c.toYMD ≤ (snapDateStep d best c).toYMD := by
          unfold snapDateStep
          by_cases hLt : best.toYMD < c.toYMD
          · have hCond : (c.toYMD ≤ d.toYMD && best.toYMD < c.toYMD) = true := by
              simp [hcd, hLt]
            simp [hCond]
          · have hCond : (c.toYMD ≤ d.toYMD && best.toYMD < c.toYMD) = false := by
              simp [hLt]
            simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            omega
        exact Nat.le_trans hStepHd (snapDateAux_mono tl d _)
      · exact ih _ c hTl hcd

/-- Теорема 1 (свойства канонической даты `snapDate`): выбранная критическая дата `s`
    принадлежит множеству `d₀ :: pts`, зажата в интервале `d₀ ≤ s ≤ d` и доминирует
    все критические даты `≤ d`. -/
theorem snapDate_props (pts : List ValidDate) (d0 d : ValidDate)
    (hd0 : d0.toYMD ≤ d.toYMD) :
    snapDate pts d0 d ∈ d0 :: pts ∧
    d0.toYMD ≤ (snapDate pts d0 d).toYMD ∧
    (snapDate pts d0 d).toYMD ≤ d.toYMD ∧
    (∀ c ∈ d0 :: pts, c.toYMD ≤ d.toYMD → c.toYMD ≤ (snapDate pts d0 d).toYMD) := by
  refine ⟨snapDateAux_mem pts d d0, snapDateAux_mono pts d d0, snapDateAux_le_d pts d d0 hd0, ?_⟩
  intro c hc hcd
  rw [List.mem_cons] at hc
  rcases hc with rfl | hPts
  · exact snapDateAux_mono pts d _
  · exact snapDateAux_ge_all pts d d0 c hPts hcd

private theorem collectCriticalDates_mem_eff (all : List LegalNorm) (n : LegalNorm) (hn : n ∈ all)
    (d0 eff : ValidDate) (hEff : effectiveFrom? n.actMeta = some eff) (hGe : d0.toYMD ≤ eff.toYMD) :
    eff ∈ collectCriticalDates all d0 := by
  unfold collectCriticalDates
  apply List.mem_cons_of_mem
  rw [List.mem_flatMap]
  refine ⟨n, hn, ?_⟩
  rw [List.mem_append]
  left
  simp [hEff, hGe]

private theorem collectCriticalDates_mem_rep (all : List LegalNorm) (n : LegalNorm) (hn : n ∈ all)
    (d0 rep : ValidDate) (hRep : n.actMeta.repealedDate = some rep) (hGe : d0.toYMD ≤ rep.toYMD) :
    rep ∈ collectCriticalDates all d0 := by
  unfold collectCriticalDates
  apply List.mem_cons_of_mem
  rw [List.mem_flatMap]
  refine ⟨n, hn, ?_⟩
  rw [List.mem_append]
  right
  simp [hRep, hGe]

/-- Теорема 2 (темпоральная редукция действия акта): для любой нормы `n ∈ all` и любой
    будущей даты `d ≥ d₀` статус действия `isActEffectiveOn n.actMeta d` тождественно равен
    статусу на конечной редуцированной дате `snapDate (collectCriticalDates all d0) d0 d`. -/
theorem isActEffectiveOn_snapDate (all : List LegalNorm) (n : LegalNorm) (hn : n ∈ all)
    (d0 d : ValidDate) (hd0 : d0.toYMD ≤ d.toYMD) :
    isActEffectiveOn n.actMeta d =
      isActEffectiveOn n.actMeta (snapDate (collectCriticalDates all d0) d0 d) := by
  have hProps := snapDate_props (collectCriticalDates all d0) d0 d hd0
  have hd0s : d0.toYMD ≤ (snapDate (collectCriticalDates all d0) d0 d).toYMD := hProps.2.1
  have hsd : (snapDate (collectCriticalDates all d0) d0 d).toYMD ≤ d.toYMD := hProps.2.2.1
  have hMax := hProps.2.2.2
  unfold isActEffectiveOn
  cases hEff : effectiveFrom? n.actMeta with
  | none => rfl
  | some eff =>
      have hDecEff : decide (eff.toYMD ≤ d.toYMD) =
          decide (eff.toYMD ≤ (snapDate (collectCriticalDates all d0) d0 d).toYMD) := by
        by_cases hLeft : eff.toYMD ≤ d.toYMD
        · have hRight : eff.toYMD ≤ (snapDate (collectCriticalDates all d0) d0 d).toYMD := by
            by_cases hd0Eff : d0.toYMD ≤ eff.toYMD
            · have hIn := collectCriticalDates_mem_eff all n hn d0 eff hEff hd0Eff
              exact hMax eff (List.mem_cons_of_mem d0 hIn) hLeft
            · omega
          simp [hLeft, hRight]
        · have hNotRight : ¬ (eff.toYMD ≤ (snapDate (collectCriticalDates all d0) d0 d).toYMD) := by omega
          simp [hLeft, hNotRight]
      cases hRep : n.actMeta.repealedDate with
      | none => simp [hDecEff]
      | some rep =>
          have hDecRep : decide (d.toYMD < rep.toYMD) =
              decide ((snapDate (collectCriticalDates all d0) d0 d).toYMD < rep.toYMD) := by
            by_cases hDlt : d.toYMD < rep.toYMD
            · have hSlt : (snapDate (collectCriticalDates all d0) d0 d).toYMD < rep.toYMD := by omega
              simp [hDlt, hSlt]
            · have hNotSlt : ¬ ((snapDate (collectCriticalDates all d0) d0 d).toYMD < rep.toYMD) := by
                have hRepLeD : rep.toYMD ≤ d.toYMD := by omega
                by_cases hd0Rep : d0.toYMD ≤ rep.toYMD
                · have hIn := collectCriticalDates_mem_rep all n hn d0 rep hRep hd0Rep
                  have hRepLeS := hMax rep (List.mem_cons_of_mem d0 hIn) hRepLeD
                  omega
                · omega
              simp [hDlt, hNotSlt]
          simp [hDecEff, hDecRep]

private theorem isDefeatedBy_snapDate (all : List LegalNorm) (d0 d : ValidDate) (hd0 : d0.toYMD ≤ d.toYMD)
    (n other : LegalNorm) (hn : n ∈ all) (ho : other ∈ all) :
    isDefeatedBy d n other = isDefeatedBy (snapDate (collectCriticalDates all d0) d0 d) n other := by
  have h1 := isActEffectiveOn_snapDate all other ho d0 d hd0
  have h2 := isActEffectiveOn_snapDate all n hn d0 d hd0
  unfold isDefeatedBy resolveConflictOnDate LegalNorm.toConflictNorm
  dsimp only
  rw [h1, h2]

private theorem list_any_congr_eq {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.any_cons, h hd List.mem_cons_self]
      exact congrArg (q hd || ·) (ih (fun x hx => h x (List.mem_cons_of_mem hd hx)))

private theorem list_filter_congr_eq2 {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter, h a List.mem_cons_self]
      cases hq : q a with
      | true => exact congrArg (a :: ·) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
      | false => exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Теорема 3 (инвариантность победителей подкорпуса во времени): при любом окружении `env`
    множество победивших норм подкорпуса `sub ⊆ all` на произвольной будущей дате `d ≥ d₀`
    полностью совпадает со своим значением на канонической дате `snapDate`. -/
theorem winningNorms_snapDate_sub (sub all : List LegalNorm)
    (hSub : ∀ n ∈ sub, n ∈ all) (d0 d : ValidDate) (hd0 : d0.toYMD ≤ d.toYMD) (env : FactEnv) :
    winningNorms sub d env = winningNorms sub (snapDate (collectCriticalDates all d0) d0 d) env := by
  have hTrig : triggeredNorms sub d env =
      triggeredNorms sub (snapDate (collectCriticalDates all d0) d0 d) env := by
    unfold triggeredNorms
    apply list_filter_congr_eq2
    intro a ha
    have hAct := isActEffectiveOn_snapDate all a (hSub a ha) d0 d hd0
    unfold isTriggered evalNorm
    rw [hAct]
  have hTrigIn : ∀ x ∈ triggeredNorms sub (snapDate (collectCriticalDates all d0) d0 d) env, x ∈ all := by
    intro x hx
    unfold triggeredNorms at hx
    rw [List.mem_filter] at hx
    exact hSub x hx.1
  unfold winningNorms
  rw [hTrig]
  apply list_filter_congr_eq2
  intro n hn
  apply congrArg (!·)
  apply list_any_congr_eq
  intro other ho
  exact isDefeatedBy_snapDate all d0 d hd0 n other (hTrigIn n hn) (hTrigIn other ho)

/-- Вечное неухудшение (ст. 55 ч. 2 Конституции / п. 2 ст. 5 НК РФ) сразу для ВСЕХ
    будущих календарных дат `∀ d ≥ d₀` и всех фактических сред `∀ env : FactEnv`. -/
def NonWorseningForever (cOld cNew : List LegalNorm) (d0 : ValidDate) : Prop :=
  ∀ d : ValidDate, d0.toYMD ≤ d.toYMD → NonWorseningOn cOld cNew d

/-- Вечная эквивалентность двух редакций закона для ВСЕХ дат `∀ d ≥ d₀` и всех `env`. -/
def CorpusEquivForever (c1 c2 : List LegalNorm) (d0 : ValidDate) : Prop :=
  ∀ d : ValidDate, d0.toYMD ≤ d.toYMD → CorpusEquivOn c1 c2 d

inductive ForeverNonWorseningResult where
  | nonWorseningForever
  | worseningAt (date : ValidDate) (witness : PartialEnv)
  deriving Repr

inductive ForeverEquivResult where
  | equivForever
  | divergesAt (date : ValidDate) (witness : PartialEnv)
  deriving Repr

private def checkDatesNonWorsening (cOld cNew : List LegalNorm) :
    List ValidDate → ForeverNonWorseningResult
  | [] => .nonWorseningForever
  | dt :: rest =>
      match proveNonWorsening cOld cNew dt with
      | .worsening wit => .worseningAt dt wit
      | .nonWorsening => checkDatesNonWorsening cOld cNew rest

private def checkDatesEquiv (c1 c2 : List LegalNorm) :
    List ValidDate → ForeverEquivResult
  | [] => .equivForever
  | dt :: rest =>
      match proveCorpusEquiv c1 c2 dt with
      | .diverges wit => .divergesAt dt wit
      | .equivalent => checkDatesEquiv c1 c2 rest

/-- Полный вечный решатель неухудшения поправок на бесконечной оси `d ≥ d₀`. -/
def proveForeverNonWorsening (cOld cNew : List LegalNorm) (d0 : ValidDate) :
    ForeverNonWorseningResult :=
  checkDatesNonWorsening cOld cNew (collectCriticalDates (cOld ++ cNew) d0)

/-- Полный вечный решатель эквивалентности редакций на бесконечной оси `d ≥ d₀`. -/
def proveForeverEquiv (c1 c2 : List LegalNorm) (d0 : ValidDate) :
    ForeverEquivResult :=
  checkDatesEquiv c1 c2 (collectCriticalDates (c1 ++ c2) d0)

private theorem collectCriticalDates_ge_d0 (all : List LegalNorm) (d0 : ValidDate) :
    ∀ dt ∈ collectCriticalDates all d0, d0.toYMD ≤ dt.toYMD := by
  intro dt hMem
  unfold collectCriticalDates at hMem
  rw [List.mem_cons] at hMem
  rcases hMem with hEq | hFlat
  · subst hEq; exact Nat.le_refl _
  · rw [List.mem_flatMap] at hFlat
    rcases hFlat with ⟨n, _, hSub⟩
    rw [List.mem_append] at hSub
    rcases hSub with hEff | hRep
    · cases hE : effectiveFrom? n.actMeta with
      | none => simp [hE] at hEff
      | some eff =>
          simp only [hE] at hEff
          split at hEff
          · simp only [List.mem_singleton] at hEff; subst hEff; assumption
          · simp at hEff
    · cases hR : n.actMeta.repealedDate with
      | none => simp [hR] at hRep
      | some rep =>
          simp only [hR] at hRep
          split at hRep
          · simp only [List.mem_singleton] at hRep; subst hRep; assumption
          · simp at hRep

private theorem checkDatesNonWorsening_none (cOld cNew : List LegalNorm) (dts : List ValidDate)
    (hOk : checkDatesNonWorsening cOld cNew dts = .nonWorseningForever) :
    ∀ dt ∈ dts, NonWorseningOn cOld cNew dt := by
  induction dts with
  | nil => intro dt h; contradiction
  | cons hd tl ih =>
      intro dt hMem
      unfold checkDatesNonWorsening at hOk
      cases hP : proveNonWorsening cOld cNew hd with
      | worsening _ => simp [hP] at hOk
      | nonWorsening =>
          simp only [hP] at hOk
          rw [List.mem_cons] at hMem
          rcases hMem with hEq | hTl
          · subst hEq; exact proveNonWorsening_sound cOld cNew dt hP
          · exact ih hOk dt hTl

private theorem checkDatesNonWorsening_some (cOld cNew : List LegalNorm) (dts : List ValidDate)
    (dt : ValidDate) (wit : PartialEnv)
    (hHit : checkDatesNonWorsening cOld cNew dts = .worseningAt dt wit) :
    dt ∈ dts ∧
    worsensOutcome (winningNorms cOld dt wit.toFactEnv) (winningNorms cNew dt wit.toFactEnv) = true := by
  induction dts with
  | nil => simp [checkDatesNonWorsening] at hHit
  | cons hd tl ih =>
      unfold checkDatesNonWorsening at hHit
      cases hP : proveNonWorsening cOld cNew hd with
      | worsening w =>
          simp only [hP, ForeverNonWorseningResult.worseningAt.injEq] at hHit
          rcases hHit with ⟨hEq1, hEq2⟩
          subst hEq1; subst hEq2
          exact ⟨List.mem_cons_self, proveNonWorsening_witness_refutes cOld cNew hd w hP⟩
      | nonWorsening =>
          simp only [hP] at hHit
          have hSub := ih hHit
          exact ⟨List.mem_cons_of_mem hd hSub.1, hSub.2⟩

private theorem checkDatesEquiv_none (c1 c2 : List LegalNorm) (dts : List ValidDate)
    (hOk : checkDatesEquiv c1 c2 dts = .equivForever) :
    ∀ dt ∈ dts, CorpusEquivOn c1 c2 dt := by
  induction dts with
  | nil => intro dt h; contradiction
  | cons hd tl ih =>
      intro dt hMem
      unfold checkDatesEquiv at hOk
      cases hP : proveCorpusEquiv c1 c2 hd with
      | diverges _ => simp [hP] at hOk
      | equivalent =>
          simp only [hP] at hOk
          rw [List.mem_cons] at hMem
          rcases hMem with hEq | hTl
          · subst hEq; exact proveCorpusEquiv_sound c1 c2 dt hP
          · exact ih hOk dt hTl

/-- Теорема 4 (Звучность вечного диффа «Время × Клетки»):
    если `proveForeverNonWorsening cOld cNew d0 = .nonWorseningForever`,
    то ни при каком будущем календарном дне `∀ d ≥ d₀` и ни при какой комбинации фактов
    `∀ env : FactEnv` положение гражданина не будет ухудшено. -/
theorem proveForeverNonWorsening_sound (cOld cNew : List LegalNorm) (d0 : ValidDate)
    (hOk : proveForeverNonWorsening cOld cNew d0 = .nonWorseningForever) :
    NonWorseningForever cOld cNew d0 := by
  intro d hd0 env
  let all := cOld ++ cNew
  let pts := collectCriticalDates all d0
  let s := snapDate pts d0 d
  have hAllDt := checkDatesNonWorsening_none cOld cNew pts hOk
  have hsMem : s ∈ d0 :: pts := (snapDate_props pts d0 d hd0).1
  have hsPts : s ∈ pts := by
    rcases List.mem_cons.mp hsMem with hEq | hIn
    · rw [hEq]
      unfold pts collectCriticalDates
      exact List.mem_cons_self
    · exact hIn
  have hNW := hAllDt s hsPts env
  have hW1 := winningNorms_snapDate_sub cOld all (fun n hn => List.mem_append_left cNew hn) d0 d hd0 env
  have hW2 := winningNorms_snapDate_sub cNew all (fun n hn => List.mem_append_right cOld hn) d0 d hd0 env
  simpa [pts, s, hW1, hW2] using hNW

/-- Теорема 5 (конструктивный временной свидетель ухудшения в будущем):
    при нахождении `.worseningAt dt wit` предъявляется конкретная будущая дата `dt ≥ d₀`
    и конкретная ситуация гражданина `wit`, в которой поправка наносит вред. -/
theorem proveForeverNonWorsening_witness_refutes (cOld cNew : List LegalNorm) (d0 dt : ValidDate)
    (wit : PartialEnv)
    (hHit : proveForeverNonWorsening cOld cNew d0 = .worseningAt dt wit) :
    d0.toYMD ≤ dt.toYMD ∧
    worsensOutcome (winningNorms cOld dt wit.toFactEnv) (winningNorms cNew dt wit.toFactEnv) = true := by
  unfold proveForeverNonWorsening at hHit
  have hSub := checkDatesNonWorsening_some cOld cNew _ dt wit hHit
  exact ⟨collectCriticalDates_ge_d0 (cOld ++ cNew) d0 dt hSub.1, hSub.2⟩

/-- Теорема 6 (вечный верифицированный правовой рефакторинг `∀ d ≥ d₀`):
    эквивалентность двух редакций закона доказана для всего будущего горизонта. -/
theorem proveForeverEquiv_sound (c1 c2 : List LegalNorm) (d0 : ValidDate)
    (hOk : proveForeverEquiv c1 c2 d0 = .equivForever) :
    CorpusEquivForever c1 c2 d0 := by
  intro d hd0 env
  let all := c1 ++ c2
  let pts := collectCriticalDates all d0
  let s := snapDate pts d0 d
  have hAllDt := checkDatesEquiv_none c1 c2 pts hOk
  have hsMem : s ∈ d0 :: pts := (snapDate_props pts d0 d hd0).1
  have hsPts : s ∈ pts := by
    rcases List.mem_cons.mp hsMem with hEq | hIn
    · rw [hEq]
      unfold pts collectCriticalDates
      exact List.mem_cons_self
    · exact hIn
  have hEq := hAllDt s hsPts env
  have hW1 := winningNorms_snapDate_sub c1 all (fun n hn => List.mem_append_left c2 hn) d0 d hd0 env
  have hW2 := winningNorms_snapDate_sub c2 all (fun n hn => List.mem_append_right c1 hn) d0 d hd0 env
  simpa [pts, s, hW1, hW2] using hEq

/-- Законопроект-«бомба замедленного действия»: весь 2026 год совпадает с базой 425-ФЗ,
    но 01.01.2027 срабатывает оговорка утраты силы на пороге 20 млн ₽ и вступает в силу
    сниженный порог НДС 15 млн ₽. Однодневный дифф 15.02.2026 её НЕ видит. -/
def nkrfTimeBomb2027 : List LegalNorm :=
  let act2026 : ActMetadata :=
    { actId := "425-ФЗ", kind := .fzOrCode, regime := .taxWorseningArt5 .quarter,
      adoptedDate := ValidDate.mk! 2025 11 28,
      publishedDate := some (ValidDate.mk! 2025 11 28),
      declaredEffective := some (ValidDate.mk! 2026 1 1),
      repealedDate := some (ValidDate.mk! 2027 1 1),
      eoOrder := 17 }
  let act2026Perm : ActMetadata :=
    { actId := "425-ФЗ", kind := .fzOrCode, regime := .taxWorseningArt5 .quarter,
      adoptedDate := ValidDate.mk! 2025 11 28,
      publishedDate := some (ValidDate.mk! 2025 11 28),
      declaredEffective := some (ValidDate.mk! 2026 1 1),
      eoOrder := 17 }
  let act2026Year : ActMetadata :=
    { actId := "425-ФЗ", kind := .fzOrCode, regime := .taxWorseningArt5 .year,
      adoptedDate := ValidDate.mk! 2025 11 28,
      publishedDate := some (ValidDate.mk! 2025 11 28),
      declaredEffective := some (ValidDate.mk! 2026 1 1),
      eoOrder := 17 }
  let actBomb : ActMetadata :=
    { actId := "Бомба-НДС-2027", kind := .fzOrCode, regime := .taxWorseningArt5 .quarter,
      adoptedDate := ValidDate.mk! 2026 2 1,
      publishedDate := some (ValidDate.mk! 2026 2 1),
      declaredEffective := some (ValidDate.mk! 2027 1 1),
      eoOrder := 25 }
  [ { normId := "НК-145-освоб-2026-врем", actMeta := act2026, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН")
        (.and (.intCmp "доходПредГод" .le 2_000_000_000) (.intCmp "доходТекГод" .le 2_000_000_000)),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 0 },
    { normId := "НК-164-ставка5-2026-врем", actMeta := act2026, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "выбранПонижНДС")
        (.and (.or (.intCmp "доходПредГод" .gt 2_000_000_000) (.intCmp "доходТекГод" .gt 2_000_000_000))
              (.and (.intCmp "доходПредГод" .le 27_250_000_000) (.intCmp "доходТекГод" .le 27_250_000_000)))),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 500 },
    { normId := "НК-164-п8-ставка7-2026", actMeta := act2026Perm, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "выбранПонижНДС")
        (.and (.or (.intCmp "доходПредГод" .gt 27_250_000_000) (.intCmp "доходТекГод" .gt 27_250_000_000))
              (.intCmp "доходТекГод" .le 49_050_000_000))),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 700 },
    { normId := "НК-346.13-лимит-УСН", actMeta := act2026Year, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.26.2_НК_РФ",
      premise := .and (.bVar "режимУСН") (.intCmp "доходТекГод" .gt 49_050_000_000),
      effect := .forbidden "НалогоплательщикУСН" "ПрименятьУСН" },
    { normId := "НК-145-бомба-освоб-15M", actMeta := actBomb, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН")
        (.and (.intCmp "доходПредГод" .le 1_500_000_000) (.intCmp "доходТекГод" .le 1_500_000_000)),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 0 },
    { normId := "НК-164-бомба-5-с15M", actMeta := actBomb, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "выбранПонижНДС")
        (.and (.or (.intCmp "доходПредГод" .gt 1_500_000_000) (.intCmp "доходТекГод" .gt 1_500_000_000))
              (.and (.intCmp "доходПредГод" .le 27_250_000_000) (.intCmp "доходТекГод" .le 27_250_000_000)))),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 500 } ]

private def isEquivFlag (r : CorpusEquivResult) : Bool :=
  match r with
  | .equivalent => true
  | .diverges _ => false

/-- Теорема 7 (разоблачение «бомбы замедленного действия»): на дату принятия `2026-02-15`
    проект выглядит полностью эквивалентным базе (`proveCorpusEquiv = .equivalent`),
    но по вечному битемпоральному квантору `NonWorseningForever` он опровергается
    с датой `2027-01-01` и выручкой `18 млн ₽`. -/
theorem timeBomb_amendment_caught_forever :
    CorpusEquivOn nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15) ∧
    ¬ NonWorseningForever nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15) := by
  constructor
  · have hFlg : isEquivFlag (proveCorpusEquiv nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15)) = true := by
      decide
    cases hEq : proveCorpusEquiv nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15) with
    | equivalent => exact proveCorpusEquiv_sound nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15) hEq
    | diverges _ => simp [hEq, isEquivFlag] at hFlg
  · intro hFor
    have hAt := hFor (ValidDate.mk! 2027 1 1) (by decide)
    let env : FactEnv :=
      { bools := fun k => k == "режимУСН" || k == "выбранПонижНДС"
        ints  := fun _ => 1_800_000_000 }
    have hEx := hAt env
    revert hEx
    decide

end RFLaw.NormLogic
