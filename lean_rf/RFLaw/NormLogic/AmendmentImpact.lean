import RFLaw.NormLogic.BillRepair
import RFLaw.VerifiedBills

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.NormLogic
open RFLaw.VerifiedBills

/-!
# Полный семантический дифф поправок и верифицированный рефакторинг законов
(Ст. 55 ч. 2 Конституции РФ, п. 2 ст. 5 НК РФ)

Решение второй открытой проблемы формального права:
синтаксический `git diff` строк текста не отвечает на главный вопрос —
«ухудшает ли поправка права хотя бы одного гражданина?» или «эквивалентна ли новая
редакция закона старой?».

Поверх клеточного разбиения `CompleteProver` доказываются 6 универсальных теорем (`0 sorry`, без `Z3`):
1. `winningNorms_snapEnvFor_sub`: полная инвариантность победителей любого подкорпуса
   при клеточной проекции `snapEnvFor all env`.
2. `proveNonWorsening_sound`: гарантия отсутствия ухудшения положения граждан сразу для
   ВСЕХ бесконечно многих фактических сред `∀ env : FactEnv`.
3. `proveNonWorsening_witness_refutes`: конструктивный контрпример (свидетель-гражданин),
   чьё положение ухудшено новой редакцией.
4. `proveCorpusEquiv_sound`: **верифицированный рефакторинг** — доказательство семантической
   эквивалентности двух редакций закона для всех `env : FactEnv`.
5. `proveCorpusEquiv_witness_refutes`: конструктивный свидетель расхождения редакций.
6. `nkrf_hike_proven_worsening`: ядровое доказательство ухудшения (повышение ставки НДС
   `0% → 5%`) с предъявлением конкретного налогоплательщика-свидетеля.
-/

def effectPresent (e : DeonticEffect) (wins : List LegalNorm) : Bool :=
  wins.any (fun n => n.effect == e)

/-- Две редакции закона порождают эквивалентный набор правовых последствий. -/
def sameOutcomes (wins1 wins2 : List LegalNorm) : Bool :=
  wins1.all (fun n => effectPresent n.effect wins2) &&
  wins2.all (fun n => effectPresent n.effect wins1)

/-- Критерий ухудшения правового положения гражданина (ст. 55 Конституции РФ, п. 2 ст. 5 НК РФ):
    1) выросла налоговая ставка (`r1 < r2`) по тому же объекту;
    2) появился новый положительный налог по объекту, где ранее ставки не было;
    3) исчезло гарантированное право гражданина (`citizenRight`);
    4) появился новый запрет (`forbidden`) или новая обязанность (`obligatory`).
    Самосравнение (`sameOutcomes = true`) рефлексивно возвращает `false`. -/
def worsensOutcome (winsBefore winsAfter : List LegalNorm) : Bool :=
  if sameOutcomes winsBefore winsAfter then false
  else
    let taxHike := winsBefore.any (fun nb =>
      match nb.effect with
      | .taxRate obj r1 =>
          winsAfter.any (fun na =>
            match na.effect with
            | .taxRate obj2 r2 => obj == obj2 && r1 < r2
            | _ => false)
      | _ => false)
    let newTax := winsAfter.any (fun na =>
      match na.effect with
      | .taxRate obj r2 =>
          r2 > 0 && !(winsBefore.any (fun nb =>
            match nb.effect with
            | .taxRate obj2 _ => obj == obj2
            | _ => false))
      | _ => false)
    let lostRight := winsBefore.any (fun nb =>
      match nb.effect with
      | .citizenRight _ _ => !(effectPresent nb.effect winsAfter)
      | _ => false)
    let newBan := winsAfter.any (fun na =>
      match na.effect with
      | .forbidden _ _ => !(effectPresent na.effect winsBefore)
      | _ => false)
    let newOblig := winsAfter.any (fun na =>
      match na.effect with
      | .obligatory _ _ _ => !(effectPresent na.effect winsBefore)
      | _ => false)
    taxHike || newTax || lostRight || newBan || newOblig

def NonWorseningOn (oldCorpus newCorpus : List LegalNorm) (d : ValidDate) : Prop :=
  ∀ env : FactEnv, worsensOutcome (winningNorms oldCorpus d env) (winningNorms newCorpus d env) = false

def CorpusEquivOn (c1 c2 : List LegalNorm) (d : ValidDate) : Prop :=
  ∀ env : FactEnv, sameOutcomes (winningNorms c1 d env) (winningNorms c2 d env) = true

private theorem evalDisj_agree_local (es : List Formula) (env1 env2 : FactEnv)
    (hB : ∀ e ∈ es, ∀ b ∈ formulaBoolVars e, env1.bools b = env2.bools b)
    (hI : ∀ e ∈ es, ∀ v ∈ formulaIntVars e, env1.ints v = env2.ints v) :
    evalDisj env1 es = evalDisj env2 es := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      have hHd := evalFormula_agree_on_vars hd env1 env2
        (hB hd List.mem_cons_self) (hI hd List.mem_cons_self)
      have hTl := ih
        (fun e he => hB e (List.mem_cons_of_mem hd he))
        (fun e he => hI e (List.mem_cons_of_mem hd he))
      simp only [evalDisj, hHd, hTl]

private theorem evalNorm_agree_local (n : LegalNorm) (d : ValidDate) (env1 env2 : FactEnv)
    (hB : ∀ b ∈ normBoolVars n, env1.bools b = env2.bools b)
    (hI : ∀ v ∈ normIntVars n, env1.ints v = env2.ints v) :
    evalNorm n d env1 = evalNorm n d env2 := by
  unfold evalNorm
  have hP := evalFormula_agree_on_vars n.premise env1 env2
    (fun b hb => hB b (List.mem_append.mpr (Or.inl hb)))
    (fun v hv => hI v (List.mem_append.mpr (Or.inl hv)))
  have hE := evalDisj_agree_local n.exceptions env1 env2
    (fun e he b hb => hB b (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hb⟩))))
    (fun e he v hv => hI v (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hv⟩))))
  simp only [hP, hE]

private theorem pe_agree_local (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (n : LegalNorm)
    (hBCov : ∀ b ∈ normBoolVars n, (pe.lookupBool b).isSome = true)
    (hICov : ∀ v ∈ normIntVars n, (pe.lookupInt v).isSome = true)
    (d : ValidDate) :
    evalNorm n d pe.toFactEnv = evalNorm n d env := by
  apply evalNorm_agree_local
  · intro b hb
    have hSome := hBCov b hb
    rw [Option.isSome_iff_exists] at hSome
    rcases hSome with ⟨bv, hbv⟩
    have hEnv := hExt.1 b bv hbv
    simp [PartialEnv.toFactEnv, hbv, hEnv]
  · intro v hv
    have hSome := hICov v hv
    rw [Option.isSome_iff_exists] at hSome
    rcases hSome with ⟨iv, hiv⟩
    have hEnv := hExt.2 v iv hiv
    simp [PartialEnv.toFactEnv, hiv, hEnv]

private theorem list_filter_congr_eq {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter, h a List.mem_cons_self]
      cases hPa : q a with
      | true =>
          simp only []
          exact congrArg (a :: ·) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
      | false =>
          simp only []
          exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem winningNorms_congr (sub : List LegalNorm) (d : ValidDate) (e1 e2 : FactEnv)
    (hEv : ∀ n ∈ sub, evalNorm n d e1 = evalNorm n d e2) :
    winningNorms sub d e1 = winningNorms sub d e2 := by
  have hTrig : triggeredNorms sub d e1 = triggeredNorms sub d e2 := by
    unfold triggeredNorms
    apply list_filter_congr_eq
    intro n hn
    simp only [isTriggered, hEv n hn]
  unfold winningNorms
  rw [hTrig]

/-- Теорема 1: клеточная проекция `snapEnvFor all env` сохраняет победителей каждого из подкорпусов. -/
theorem winningNorms_snapEnvFor_sub (sub all : List LegalNorm)
    (hSub : ∀ n ∈ sub, n ∈ all) (d : ValidDate) (env : FactEnv) :
    winningNorms sub d (snapEnvFor all env) = winningNorms sub d env := by
  apply winningNorms_congr
  intro n hn
  exact evalNorm_snapEnvFor all n (hSub n hn) d env

private def tryIntsPred (v : String) (pe : PartialEnv) (go : PartialEnv → Option PartialEnv) :
    List Int → Option PartialEnv
  | [] => none
  | r :: rs =>
      match go { pe with iVals := (v, r) :: pe.iVals } with
      | some wit => some wit
      | none     => tryIntsPred v pe go rs

private theorem tryIntsPred_none (v : String) (pe : PartialEnv)
    (go : PartialEnv → Option PartialEnv) (reps : List Int)
    (hNone : tryIntsPred v pe go reps = none) :
    ∀ r ∈ reps, go { pe with iVals := (v, r) :: pe.iVals } = none := by
  induction reps with
  | nil => intro r hr; contradiction
  | cons hd tl ih =>
      intro r hr
      unfold tryIntsPred at hNone
      cases hGo : go { pe with iVals := (v, hd) :: pe.iVals } with
      | some _ => simp [hGo] at hNone
      | none =>
          simp only [hGo] at hNone
          rw [List.mem_cons] at hr
          rcases hr with rfl | hTl
          · exact hGo
          · exact ih hNone r hTl

private theorem tryIntsPred_some (v : String) (pe : PartialEnv)
    (go : PartialEnv → Option PartialEnv) (reps : List Int) (wit : PartialEnv)
    (hSome : tryIntsPred v pe go reps = some wit) :
    ∃ r ∈ reps, go { pe with iVals := (v, r) :: pe.iVals } = some wit := by
  induction reps with
  | nil => simp [tryIntsPred] at hSome
  | cons hd tl ih =>
      unfold tryIntsPred at hSome
      cases hGo : go { pe with iVals := (v, hd) :: pe.iVals } with
      | some w =>
          simp [hGo] at hSome
          subst hSome
          exact ⟨hd, List.mem_cons_self, hGo⟩
      | none =>
          simp only [hGo] at hSome
          rcases ih hSome with ⟨r, hr, hGr⟩
          exact ⟨r, List.mem_cons_of_mem hd hr, hGr⟩

private def findIntsMatching (pred : FactEnv → Bool) (pe : PartialEnv) :
    List (String × List Int) → Option PartialEnv
  | [] => if pred pe.toFactEnv then some pe else none
  | (v, reps) :: rest => tryIntsPred v pe (fun pe' => findIntsMatching pred pe' rest) reps

private def findEnvMatching (pred : FactEnv → Bool) (pe : PartialEnv)
    (bs : List String) (ivs : List (String × List Int)) : Option PartialEnv :=
  match bs with
  | [] => findIntsMatching pred pe ivs
  | b :: rest =>
      match findEnvMatching pred { pe with bVals := (b, false) :: pe.bVals } rest ivs with
      | some wit => some wit
      | none     => findEnvMatching pred { pe with bVals := (b, true) :: pe.bVals } rest ivs

private theorem lookupBool_self (pe : PartialEnv) (k : String) (b : Bool) :
    ({ pe with bVals := (k, b) :: pe.bVals }).lookupBool k = some b := by
  simp [PartialEnv.lookupBool, List.find?]

private theorem lookupBool_isSome (pe : PartialEnv) (k k' : String) (b : Bool)
    (h : (pe.lookupBool k').isSome = true) :
    (({ pe with bVals := (k, b) :: pe.bVals }).lookupBool k').isSome = true := by
  unfold PartialEnv.lookupBool at h ⊢
  simp only [List.find?]
  by_cases hkk : (k == k') = true
  · simp [hkk]
  · have hFalse : (k == k') = false := Bool.eq_false_iff.mpr hkk
    simp [hFalse, h]

private theorem lookupInt_self (pe : PartialEnv) (v : String) (r : Int) :
    ({ pe with iVals := (v, r) :: pe.iVals }).lookupInt v = some r := by
  simp [PartialEnv.lookupInt, List.find?]

private theorem lookupInt_isSome (pe : PartialEnv) (v v' : String) (r : Int)
    (h : (pe.lookupInt v').isSome = true) :
    (({ pe with iVals := (v, r) :: pe.iVals }).lookupInt v').isSome = true := by
  unfold PartialEnv.lookupInt at h ⊢
  simp only [List.find?]
  by_cases hvv : (v == v') = true
  · simp [hvv]
  · have hFalse : (v == v') = false := Bool.eq_false_iff.mpr hvv
    simp [hFalse, h]

private theorem findIntsMatching_none_sound
    (pred : FactEnv → Bool) (norms : List LegalNorm) (d : ValidDate)
    (hPredAgree : ∀ e1 e2, (∀ n ∈ norms, evalNorm n d e1 = evalNorm n d e2) → pred e1 = pred e2)
    (pe : PartialEnv) (ivs : List (String × List Int))
    (hNone : findIntsMatching pred pe ivs = none)
    (env : FactEnv) (hExt : pe.Extends env)
    (hBCov : ∀ m ∈ norms, ∀ b ∈ normBoolVars m, (pe.lookupBool b).isSome = true)
    (hICov : ∀ m ∈ norms, ∀ v ∈ normIntVars m, (∃ reps, (v, reps) ∈ ivs) ∨ (pe.lookupInt v).isSome = true)
    (hDom : ∀ v reps, (v, reps) ∈ ivs → env.ints v ∈ reps) :
    pred env = false := by
  induction ivs generalizing pe with
  | nil =>
      unfold findIntsMatching at hNone
      have hIExact : ∀ m ∈ norms, ∀ v ∈ normIntVars m, (pe.lookupInt v).isSome = true := by
        intro m hm v hv
        rcases hICov m hm v hv with ⟨_, hAbs⟩ | hSome
        · contradiction
        · exact hSome
      have hEvEq : ∀ m ∈ norms, evalNorm m d pe.toFactEnv = evalNorm m d env :=
        fun m hm => pe_agree_local pe env hExt m (hBCov m hm) (hIExact m hm) d
      have hEq : pred pe.toFactEnv = pred env := hPredAgree pe.toFactEnv env hEvEq
      by_cases hP : pred pe.toFactEnv = true
      · simp [hP] at hNone
      · have hFalse : pred pe.toFactEnv = false := Bool.eq_false_iff.mpr hP
        simpa [hEq] using hFalse
  | cons hd tl ih =>
      rcases hd with ⟨v, reps⟩
      unfold findIntsMatching at hNone
      have hIn := hDom v reps List.mem_cons_self
      have hStep := tryIntsPred_none v pe (fun pe' => findIntsMatching pred pe' tl) reps hNone (env.ints v) hIn
      let pe' : PartialEnv := { pe with iVals := (v, env.ints v) :: pe.iVals }
      have hExt' := extends_consInt pe env v (env.ints v) hExt rfl
      have hICov' : ∀ m ∈ norms, ∀ w ∈ normIntVars m,
          (∃ rs, (w, rs) ∈ tl) ∨ (pe'.lookupInt w).isSome = true := by
        intro m hm w hw
        rcases hICov m hm w hw with ⟨rs, hrs⟩ | hSome
        · rw [List.mem_cons] at hrs
          rcases hrs with hEqP | hTl
          · have hWv : w = v := (Prod.ext_iff.mp hEqP).1
            subst hWv
            exact Or.inr (by simp [pe', lookupInt_self])
          · exact Or.inl ⟨rs, hTl⟩
        · exact Or.inr (lookupInt_isSome pe v w (env.ints v) hSome)
      exact ih pe' hStep hExt' (fun m hm b hb => hBCov m hm b hb) hICov'
        (fun w rs hrs => hDom w rs (List.mem_cons_of_mem (v, reps) hrs))

private theorem findEnvMatching_none_sound
    (pred : FactEnv → Bool) (norms : List LegalNorm) (d : ValidDate)
    (hPredAgree : ∀ e1 e2, (∀ n ∈ norms, evalNorm n d e1 = evalNorm n d e2) → pred e1 = pred e2)
    (pe : PartialEnv) (bs : List String) (ivs : List (String × List Int))
    (hNone : findEnvMatching pred pe bs ivs = none)
    (env : FactEnv) (hExt : pe.Extends env)
    (hBCov : ∀ m ∈ norms, ∀ b ∈ normBoolVars m, b ∈ bs ∨ (pe.lookupBool b).isSome = true)
    (hICov : ∀ m ∈ norms, ∀ v ∈ normIntVars m, (∃ reps, (v, reps) ∈ ivs) ∨ (pe.lookupInt v).isSome = true)
    (hDom : ∀ v reps, (v, reps) ∈ ivs → env.ints v ∈ reps) :
    pred env = false := by
  induction bs generalizing pe with
  | nil =>
      unfold findEnvMatching at hNone
      have hBExact : ∀ m ∈ norms, ∀ b ∈ normBoolVars m, (pe.lookupBool b).isSome = true := by
        intro m hm b hb
        rcases hBCov m hm b hb with hAbs | hSome
        · contradiction
        · exact hSome
      exact findIntsMatching_none_sound pred norms d hPredAgree pe ivs hNone env hExt hBExact hICov hDom
  | cons b bsRest ih =>
      unfold findEnvMatching at hNone
      cases hF : findEnvMatching pred { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
      | some _ => simp [hF] at hNone
      | none =>
          simp only [hF] at hNone
          cases hEnvB : env.bools b with
          | false =>
              let pe' : PartialEnv := { pe with bVals := (b, false) :: pe.bVals }
              have hExt' := extends_consBool pe env b false hExt hEnvB
              have hBCov' : ∀ m ∈ norms, ∀ b' ∈ normBoolVars m, b' ∈ bsRest ∨ (pe'.lookupBool b').isSome = true := by
                intro m hm b' hb'
                rcases hBCov m hm b' hb' with hIn | hSome
                · rw [List.mem_cons] at hIn
                  rcases hIn with rfl | hTl
                  · exact Or.inr (by simp [pe', lookupBool_self])
                  · exact Or.inl hTl
                · exact Or.inr (lookupBool_isSome pe b b' false hSome)
              exact ih pe' hF hExt' hBCov' hICov
          | true =>
              let pe' : PartialEnv := { pe with bVals := (b, true) :: pe.bVals }
              have hExt' := extends_consBool pe env b true hExt hEnvB
              have hBCov' : ∀ m ∈ norms, ∀ b' ∈ normBoolVars m, b' ∈ bsRest ∨ (pe'.lookupBool b').isSome = true := by
                intro m hm b' hb'
                rcases hBCov m hm b' hb' with hIn | hSome
                · rw [List.mem_cons] at hIn
                  rcases hIn with rfl | hTl
                  · exact Or.inr (by simp [pe', lookupBool_self])
                  · exact Or.inl hTl
                · exact Or.inr (lookupBool_isSome pe b b' true hSome)
              exact ih pe' hNone hExt' hBCov' hICov

private theorem findIntsMatching_some_sound
    (pred : FactEnv → Bool) (pe wit : PartialEnv) (ivs : List (String × List Int))
    (hSome : findIntsMatching pred pe ivs = some wit) :
    pred wit.toFactEnv = true := by
  induction ivs generalizing pe with
  | nil =>
      unfold findIntsMatching at hSome
      by_cases hP : pred pe.toFactEnv = true
      · simp only [hP, ↓reduceIte, Option.some.injEq] at hSome
        subst hSome; exact hP
      · simp [hP] at hSome
  | cons hd tl ih =>
      rcases hd with ⟨v, reps⟩
      unfold findIntsMatching at hSome
      rcases tryIntsPred_some v pe (fun pe' => findIntsMatching pred pe' tl) reps wit hSome with ⟨r, _, hNext⟩
      exact ih { pe with iVals := (v, r) :: pe.iVals } hNext

private theorem findEnvMatching_some_sound
    (pred : FactEnv → Bool) (pe wit : PartialEnv) (bs : List String) (ivs : List (String × List Int))
    (hSome : findEnvMatching pred pe bs ivs = some wit) :
    pred wit.toFactEnv = true := by
  induction bs generalizing pe with
  | nil => exact findIntsMatching_some_sound pred pe wit ivs hSome
  | cons b bsRest ih =>
      unfold findEnvMatching at hSome
      cases hF : findEnvMatching pred { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
      | some w =>
          simp only [hF, Option.some.injEq] at hSome
          subst hSome
          exact ih _ hF
      | none =>
          simp only [hF] at hSome
          exact ih _ hSome

private def searchCorporaPredicate (c1 c2 : List LegalNorm) (pred : FactEnv → Bool) : Option PartialEnv :=
  let all := c1 ++ c2
  let bVars := dedupStr (all.flatMap normBoolVars)
  let iVars := (dedupStr (all.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh all v)))
  findEnvMatching pred {} bVars iVars

private theorem searchCorporaPredicate_none_sound
    (c1 c2 : List LegalNorm) (d : ValidDate) (pred : FactEnv → Bool)
    (hAgree : ∀ e1 e2, (∀ n ∈ c1 ++ c2, evalNorm n d e1 = evalNorm n d e2) → pred e1 = pred e2)
    (hNone : searchCorporaPredicate c1 c2 pred = none) (env : FactEnv) :
    pred env = false := by
  let all := c1 ++ c2
  let sEnv := snapEnvFor all env
  have hSnap : pred sEnv = false := by
    apply findEnvMatching_none_sound pred all d hAgree {}
      (dedupStr (all.flatMap normBoolVars))
      ((dedupStr (all.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh all v))))
      hNone sEnv (extends_empty sEnv)
    · intro m hm b hb
      exact Or.inl ((mem_dedupStr b _).mpr (List.mem_flatMap.mpr ⟨m, hm, hb⟩))
    · intro m hm v hv
      exact Or.inl ⟨cellReps (normsThresh all v),
        List.mem_map.mpr ⟨v, (mem_dedupStr v _).mpr (List.mem_flatMap.mpr ⟨m, hm, hv⟩), rfl⟩⟩
    · intro v reps hMem
      rcases List.mem_map.mp hMem with ⟨v', _, hEq⟩
      injection hEq with hV hR
      subst hV; subst hR
      exact snapInt_mem_cellReps (normsThresh all v') (env.ints v') (isStrictlySorted_sortUnique _)
  have hEv : ∀ n ∈ all, evalNorm n d sEnv = evalNorm n d env :=
    fun n hn => evalNorm_snapEnvFor all n hn d env
  have hEq : pred sEnv = pred env := hAgree sEnv env hEv
  simpa [hEq] using hSnap

inductive NonWorseningResult where
  | nonWorsening
  | worsening (witness : PartialEnv)
  deriving Repr

/-- Полный решатель проверки не-ухудшения прав граждан поправкой (ст. 55 Конституции / п. 2 ст. 5 НК). -/
def proveNonWorsening (oldCorpus newCorpus : List LegalNorm) (d : ValidDate) : NonWorseningResult :=
  let pred := fun env => worsensOutcome (winningNorms oldCorpus d env) (winningNorms newCorpus d env)
  match searchCorporaPredicate oldCorpus newCorpus pred with
  | none     => .nonWorsening
  | some wit => .worsening wit

/-- Теорема 2 (гарантия не-ухудшения для ВСЕХ граждан `∀ env : FactEnv`). -/
theorem proveNonWorsening_sound (oldCorpus newCorpus : List LegalNorm) (d : ValidDate)
    (hOk : proveNonWorsening oldCorpus newCorpus d = .nonWorsening) :
    NonWorseningOn oldCorpus newCorpus d := by
  intro env
  unfold proveNonWorsening at hOk
  dsimp only at hOk
  cases hS : searchCorporaPredicate oldCorpus newCorpus
      (fun e => worsensOutcome (winningNorms oldCorpus d e) (winningNorms newCorpus d e)) with
  | some _ => simp [hS] at hOk
  | none =>
      apply searchCorporaPredicate_none_sound oldCorpus newCorpus d _ _ hS env
      intro e1 e2 hEv
      have hW1 := winningNorms_congr oldCorpus d e1 e2 (fun n hn => hEv n (List.mem_append_left newCorpus hn))
      have hW2 := winningNorms_congr newCorpus d e1 e2 (fun n hn => hEv n (List.mem_append_right oldCorpus hn))
      simp only [hW1, hW2]

/-- Теорема 3 (конструктивный свидетель ухудшения прав поправкой). -/
theorem proveNonWorsening_witness_refutes (oldCorpus newCorpus : List LegalNorm) (d : ValidDate)
    (wit : PartialEnv)
    (hWit : proveNonWorsening oldCorpus newCorpus d = .worsening wit) :
    worsensOutcome (winningNorms oldCorpus d wit.toFactEnv) (winningNorms newCorpus d wit.toFactEnv) = true := by
  unfold proveNonWorsening at hWit
  dsimp only at hWit
  cases hS : searchCorporaPredicate oldCorpus newCorpus
      (fun e => worsensOutcome (winningNorms oldCorpus d e) (winningNorms newCorpus d e)) with
  | none => simp [hS] at hWit
  | some w =>
      simp only [hS] at hWit
      injection hWit with hEq
      subst hEq
      exact findEnvMatching_some_sound _ {} w _ _ hS

inductive CorpusEquivResult where
  | equivalent
  | diverges (witness : PartialEnv)
  deriving Repr

/-- Полный решатель семантической эквивалентности двух редакций закона (верифицированный рефакторинг). -/
def proveCorpusEquiv (c1 c2 : List LegalNorm) (d : ValidDate) : CorpusEquivResult :=
  let pred := fun env => !(sameOutcomes (winningNorms c1 d env) (winningNorms c2 d env))
  match searchCorporaPredicate c1 c2 pred with
  | none     => .equivalent
  | some wit => .diverges wit

/-- Теорема 4 (гарантия эквивалентности двух редакций закона для всех граждан). -/
theorem proveCorpusEquiv_sound (c1 c2 : List LegalNorm) (d : ValidDate)
    (hOk : proveCorpusEquiv c1 c2 d = .equivalent) :
    CorpusEquivOn c1 c2 d := by
  intro env
  unfold proveCorpusEquiv at hOk
  dsimp only at hOk
  cases hS : searchCorporaPredicate c1 c2
      (fun e => !(sameOutcomes (winningNorms c1 d e) (winningNorms c2 d e))) with
  | some _ => simp [hS] at hOk
  | none =>
      have hFalse := searchCorporaPredicate_none_sound c1 c2 d _ (by
        intro e1 e2 hEv
        have hW1 := winningNorms_congr c1 d e1 e2 (fun n hn => hEv n (List.mem_append_left c2 hn))
        have hW2 := winningNorms_congr c2 d e1 e2 (fun n hn => hEv n (List.mem_append_right c1 hn))
        simp only [hW1, hW2]) hS env
      simp only [Bool.not_eq_false'] at hFalse
      exact hFalse

/-- Теорема 5 (конструктивный свидетель расхождения редакций). -/
theorem proveCorpusEquiv_witness_refutes (c1 c2 : List LegalNorm) (d : ValidDate)
    (wit : PartialEnv) (hWit : proveCorpusEquiv c1 c2 d = .diverges wit) :
    sameOutcomes (winningNorms c1 d wit.toFactEnv) (winningNorms c2 d wit.toFactEnv) = false := by
  unfold proveCorpusEquiv at hWit
  dsimp only at hWit
  cases hS : searchCorporaPredicate c1 c2
      (fun e => !(sameOutcomes (winningNorms c1 d e) (winningNorms c2 d e))) with
  | none => simp [hS] at hWit
  | some w =>
      simp only [hS] at hWit
      injection hWit with hEq
      subst hEq
      have hT := findEnvMatching_some_sound _ {} w _ _ hS
      simpa [Bool.not_eq_true'] using hT

/-- Проект ухудшающей поправки: снижение порога освобождения от НДС до 15 млн ₽ (5% с 15 млн ₽). -/
def nkrfHikeDraft2026 : List LegalNorm :=
  let actHike : ActMetadata :=
    { actId := "Проект-Повышение-НДС-15M", kind := .fzOrCode, regime := .taxWorseningArt5 .quarter,
      adoptedDate := ValidDate.mk! 2025 11 28,
      publishedDate := some (ValidDate.mk! 2025 11 28),
      declaredEffective := some (ValidDate.mk! 2026 1 1),
      eoOrder := 18 }
  [ { normId := "НК-145-освоб-15M", actMeta := actHike, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН")
        (.and (.intCmp "доходПредГод" .le 1_500_000_000) (.intCmp "доходТекГод" .le 1_500_000_000)),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 0 },
    { normId := "НК-164-ставка5-с15M", actMeta := actHike, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "выбранПонижНДС")
        (.and (.or (.intCmp "доходПредГод" .gt 1_500_000_000) (.intCmp "доходТекГод" .gt 1_500_000_000))
              (.and (.intCmp "доходПредГод" .le 27_250_000_000) (.intCmp "доходТекГод" .le 27_250_000_000)))),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 500 } ]

/-- Рефлексивность отсутствия ухудшения: самосравнение любого набора норм никогда не
    сигнализирует об ухудшении. -/
theorem worsensOutcome_self (wins : List LegalNorm) :
    worsensOutcome wins wins = false := by
  have hSame : sameOutcomes wins wins = true := by
    unfold sameOutcomes
    have hAll : wins.all (fun n => effectPresent n.effect wins) = true := by
      rw [List.all_eq_true]
      intro x hx
      unfold effectPresent
      exact List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true x.effect⟩
    simp [hAll]
  unfold worsensOutcome
  rw [hSame]
  rfl

/-- Теорема 6 (конструктивное опровержение допустимости ухудшения, ст. 5 НК РФ):
    для поправки о снижении порога НДС 20M → 15M предъявляется конкретный
    налогоплательщик-свидетель (выручка 18 млн ₽), чья ставка выросла 0% → 5%. -/
theorem nkrf_hike_proven_worsening :
    ¬ NonWorseningOn nkrfBase2026 nkrfHikeDraft2026 (ValidDate.mk! 2026 2 15) := by
  intro hNW
  let env : FactEnv :=
    { bools := fun k => k == "режимУСН" || k == "выбранПонижНДС"
      ints  := fun _ => 1_800_000_000 }
  have hEx := hNW env
  revert hEx
  decide

end RFLaw.NormLogic
