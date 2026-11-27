/-
  RFLaw.NormLogic.CompleteProver — Звучный и ПОЛНЫЙ ядровый решатель непротиворечивости `CorpusConsistentOn`:
  впервые доказывает отсутствие противоречий сразу для ВСЕХ бесконечно многих фактических сред
  `env : FactEnv` (`ℤ^m × Bool^k`) внутри ядра Lean 4 (`0 sorry`, `0 native_decide`, без доверия `Z3`):
  1. Теорема о конечном клеточном разбиении числовой оси `ℤ` по порогам норм (`snapInt_preserves_cmp`).
  2. Проекция среды `snapEnvFor` с сохранением семантики сильной 3-значной логики (`evalNorm_snapEnvFor`).
  3. Частичные среды `PartialEnv` с коротким замыканием Клини для отсечения несовместимых веток.
  4. Локализация конфликтующих пар и дефитеров с доказанной звучностью и полнотой
     (`proveCorpusConsistent_sound`, `proveCorpusConsistent_witness_refutes`, `isNormDeadDec_sound`).
-/

import RFLaw.NormLogic.Consistency

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy

/-! ### 1. Конечное клеточное разбиение порогов над `ℤ` -/

private theorem decide_iff_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hnq : ¬ Q := mt h.mpr hp
    simp [hp, hnq]

def IsStrictlySorted : List Int → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ IsStrictlySorted xs

def insertSortedUnique (a : Int) : List Int → List Int
  | [] => [a]
  | x :: xs =>
      if a < x then a :: x :: xs
      else if a = x then x :: xs
      else x :: insertSortedUnique a xs

def sortUnique : List Int → List Int
  | [] => []
  | x :: xs => insertSortedUnique x (sortUnique xs)

theorem mem_insertSortedUnique (a y : Int) (xs : List Int) :
    y ∈ insertSortedUnique a xs ↔ y = a ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSortedUnique]
  | cons x tl ih =>
      unfold insertSortedUnique
      by_cases hlt : a < x
      · simp [hlt, List.mem_cons]
      · by_cases heq : a = x
        · subst heq
          simp only [hlt, ↓reduceIte, List.mem_cons]
          constructor
          · intro h; rcases h with rfl | hTl; exact Or.inl rfl; exact Or.inr (Or.inr hTl)
          · intro h; rcases h with rfl | (rfl | hTl); exact Or.inl rfl; exact Or.inl rfl; exact Or.inr hTl
        · simp only [hlt, heq, ↓reduceIte, List.mem_cons, ih]
          constructor
          · intro h
            rcases h with rfl | (rfl | hTl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hTl)
          · intro h
            rcases h with rfl | (rfl | hTl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hTl)

theorem isStrictlySorted_insertSortedUnique (a : Int) (xs : List Int)
    (hSort : IsStrictlySorted xs) : IsStrictlySorted (insertSortedUnique a xs) := by
  induction xs with
  | nil => simp [insertSortedUnique, IsStrictlySorted]
  | cons x tl ih =>
      rcases hSort with ⟨hxLt, hTlSort⟩
      unfold insertSortedUnique
      by_cases hlt : a < x
      · simp only [hlt, ↓reduceIte, IsStrictlySorted]
        refine ⟨?_, hxLt, hTlSort⟩
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hyTl
        · exact hlt
        · exact Int.lt_trans hlt (hxLt y hyTl)
      · by_cases heq : a = x
        · simp [heq, IsStrictlySorted, hTlSort]
          exact hxLt
        · have hxLtA : x < a := by omega
          simp only [hlt, heq, ↓reduceIte, IsStrictlySorted]
          refine ⟨?_, ih hTlSort⟩
          intro y hy
          rw [mem_insertSortedUnique] at hy
          rcases hy with rfl | hyTl
          · exact hxLtA
          · exact hxLt y hyTl

theorem mem_sortUnique (y : Int) (xs : List Int) :
    y ∈ sortUnique xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortUnique]
  | cons x tl ih =>
      unfold sortUnique
      rw [mem_insertSortedUnique, ih, List.mem_cons]

theorem isStrictlySorted_sortUnique (xs : List Int) :
    IsStrictlySorted (sortUnique xs) := by
  induction xs with
  | nil => simp [sortUnique, IsStrictlySorted]
  | cons x tl ih => exact isStrictlySorted_insertSortedUnique x _ ih

/-- Конечный список представителей интервалов и точек `ts` справа от `prev`. -/
def cellRepsAfter (prev : Int) : List Int → List Int
  | [] => [prev + 1]
  | t :: ts =>
      if prev + 1 < t then (prev + 1) :: t :: cellRepsAfter t ts
      else t :: cellRepsAfter t ts

/-- Конечный список представителей всех областей `ℤ`, задаваемых порогами `ts`. -/
def cellReps : List Int → List Int
  | [] => [0]
  | t :: ts => (t - 1) :: t :: cellRepsAfter t ts

def snapAfter (prev : Int) : List Int → Int → Int
  | [], _ => prev + 1
  | t :: ts, x =>
      if x < t then prev + 1
      else if x = t then t
      else snapAfter t ts x

def snapInt : List Int → Int → Int
  | [], _ => 0
  | t :: ts, x =>
      if x < t then t - 1
      else if x = t then t
      else snapAfter t ts x

private theorem lt_snapAfter (prev : Int) (ts : List Int) (x : Int)
    (hPrevLt : ∀ y ∈ ts, prev < y) (hSort : IsStrictlySorted ts) :
    prev < snapAfter prev ts x := by
  induction ts generalizing prev with
  | nil =>
      unfold snapAfter
      omega
  | cons t rest ih =>
      rcases hSort with ⟨hTLt, hRestSort⟩
      have hPt : prev < t := hPrevLt t List.mem_cons_self
      unfold snapAfter
      by_cases hxLt : x < t
      · simp only [hxLt, ↓reduceIte]; omega
      · by_cases hxEq : x = t
        · simp only [hxEq, Int.lt_irrefl, ↓reduceIte]; exact hPt
        · simp only [hxLt, hxEq, ↓reduceIte]
          have hIh : t < snapAfter t rest x := ih t hTLt hRestSort
          exact Int.lt_trans hPt hIh

theorem snapAfter_mem_cellRepsAfter (prev : Int) (ts : List Int) (x : Int)
    (hPrevLt : ∀ y ∈ ts, prev < y) (hSort : IsStrictlySorted ts) :
    snapAfter prev ts x ∈ cellRepsAfter prev ts := by
  induction ts generalizing prev with
  | nil =>
      simp [snapAfter, cellRepsAfter]
  | cons t rest ih =>
      rcases hSort with ⟨hTLt, hRestSort⟩
      have hPt : prev < t := hPrevLt t List.mem_cons_self
      unfold snapAfter cellRepsAfter
      by_cases hxLt : x < t
      · simp only [hxLt, ↓reduceIte]
        by_cases hGap : prev + 1 < t
        · simp [hGap]
        · have hEq : prev + 1 = t := by omega
          simp [hEq]
      · by_cases hxEq : x = t
        · simp only [hxEq, Int.lt_irrefl, ↓reduceIte]
          split <;> simp
        · simp only [hxLt, hxEq, ↓reduceIte]
          have hIn := ih t hTLt hRestSort
          split <;> simp [hIn]

theorem snapInt_mem_cellReps (ts : List Int) (x : Int) (hSort : IsStrictlySorted ts) :
    snapInt ts x ∈ cellReps ts := by
  cases ts with
  | nil => simp [snapInt, cellReps]
  | cons t rest =>
      rcases hSort with ⟨hTLt, hRestSort⟩
      unfold snapInt cellReps
      by_cases hxLt : x < t
      · simp [hxLt]
      · by_cases hxEq : x = t
        · simp [hxEq, Int.lt_irrefl]
        · simp [hxLt, hxEq, snapAfter_mem_cellRepsAfter t rest x hTLt hRestSort]

private theorem snapAfter_preserves_rel (prev : Int) (ts : List Int) (x : Int)
    (hPrevLt : ∀ y ∈ ts, prev < y) (hSort : IsStrictlySorted ts)
    (hPx : prev < x) :
    ∀ c ∈ ts, (snapAfter prev ts x < c ↔ x < c) ∧ (snapAfter prev ts x = c ↔ x = c) := by
  induction ts generalizing prev with
  | nil => intro c hc; contradiction
  | cons t rest ih =>
      rcases hSort with ⟨hTLt, hRestSort⟩
      intro c hc
      rw [List.mem_cons] at hc
      unfold snapAfter
      by_cases hxLt : x < t
      · simp only [hxLt, ↓reduceIte]
        rcases hc with rfl | hcRest
        · constructor <;> constructor <;> intro _ <;> omega
        · have hTc := hTLt c hcRest
          constructor <;> constructor <;> intro _ <;> omega
      · by_cases hxEq : x = t
        · simp [hxEq]
        · have hTx : t < x := by omega
          simp only [hxLt, hxEq, ↓reduceIte]
          rcases hc with rfl | hcRest
          · have hLtS := lt_snapAfter _ rest x hTLt hRestSort
            constructor <;> constructor <;> intro _ <;> omega
          · exact ih t hTLt hRestSort hTx c hcRest

private theorem snapInt_preserves_rel (ts : List Int) (x : Int) (hSort : IsStrictlySorted ts) :
    ∀ c ∈ ts, (snapInt ts x < c ↔ x < c) ∧ (snapInt ts x = c ↔ x = c) := by
  cases ts with
  | nil => intro c hc; contradiction
  | cons t rest =>
      rcases hSort with ⟨hTLt, hRestSort⟩
      intro c hc
      rw [List.mem_cons] at hc
      unfold snapInt
      by_cases hxLt : x < t
      · simp only [hxLt, ↓reduceIte]
        rcases hc with rfl | hcRest
        · constructor <;> constructor <;> intro _ <;> omega
        · have hTc := hTLt c hcRest
          constructor <;> constructor <;> intro _ <;> omega
      · by_cases hxEq : x = t
        · simp [hxEq]
        · have hTx : t < x := by omega
          simp only [hxLt, hxEq, ↓reduceIte]
          rcases hc with rfl | hcRest
          · have hLtS := lt_snapAfter _ rest x hTLt hRestSort
            constructor <;> constructor <;> intro _ <;> omega
          · exact snapAfter_preserves_rel t rest x hTLt hRestSort hTx c hcRest

theorem snapInt_preserves_cmp (ts : List Int) (x : Int) (hSort : IsStrictlySorted ts)
    (c : Int) (hc : c ∈ ts) (op : CmpOp) :
    evalCmp (snapInt ts x) op c = evalCmp x op c := by
  have ⟨hLt, hEq⟩ := snapInt_preserves_rel ts x hSort c hc
  cases op <;> unfold evalCmp
  · exact decide_iff_congr hLt
  · exact decide_iff_congr (by omega)
  · exact decide_iff_congr (by omega)
  · exact decide_iff_congr (by omega)
  · exact decide_iff_congr hEq
  · exact decide_iff_congr (by omega)

/-! ### 2. Сбор переменных, порогов и проекция среды `snapEnvFor` -/

def dedupStr : List String → List String
  | [] => []
  | x :: xs =>
      let rest := dedupStr xs
      if x ∈ rest then rest else x :: rest

theorem mem_dedupStr (s : String) (xs : List String) :
    s ∈ dedupStr xs ↔ s ∈ xs := by
  induction xs with
  | nil => simp [dedupStr]
  | cons x tl ih =>
      unfold dedupStr
      dsimp only
      split
      · rename_i hIn
        rw [ih, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; rcases h with rfl | hTl; exact ih.mp hIn; exact hTl
      · simp [ih]

def formulaBoolVars : Formula → List String
  | .bVar n     => [n]
  | .not f      => formulaBoolVars f
  | .and f g    => formulaBoolVars f ++ formulaBoolVars g
  | .or f g     => formulaBoolVars f ++ formulaBoolVars g
  | _           => []

def formulaIntVars : Formula → List String
  | .intCmp v _ _ => [v]
  | .not f        => formulaIntVars f
  | .and f g      => formulaIntVars f ++ formulaIntVars g
  | .or f g       => formulaIntVars f ++ formulaIntVars g
  | _             => []

def formulaIntConsts (v : String) : Formula → List Int
  | .intCmp w _ rhs => if w == v then [rhs] else []
  | .not f          => formulaIntConsts v f
  | .and f g        => formulaIntConsts v f ++ formulaIntConsts v g
  | .or f g         => formulaIntConsts v f ++ formulaIntConsts v g
  | _               => []

def normBoolVars (n : LegalNorm) : List String :=
  formulaBoolVars n.premise ++ n.exceptions.flatMap formulaBoolVars

def normIntVars (n : LegalNorm) : List String :=
  formulaIntVars n.premise ++ n.exceptions.flatMap formulaIntVars

def normIntConsts (v : String) (n : LegalNorm) : List Int :=
  formulaIntConsts v n.premise ++ n.exceptions.flatMap (formulaIntConsts v)

def normsThresh (norms : List LegalNorm) (v : String) : List Int :=
  sortUnique (norms.flatMap (normIntConsts v))

def snapEnvFor (norms : List LegalNorm) (env : FactEnv) : FactEnv where
  bools k := env.bools k
  ints v  := snapInt (normsThresh norms v) (env.ints v)

theorem evalFormula_snapEnv
    (f : Formula) (tsMap : String → List Int)
    (hSort : ∀ v, IsStrictlySorted (tsMap v))
    (hConsts : ∀ v c, c ∈ formulaIntConsts v f → c ∈ tsMap v)
    (env : FactEnv) :
    evalFormula { bools := env.bools, ints := fun v => snapInt (tsMap v) (env.ints v) } f =
    evalFormula env f := by
  induction f with
  | tt | ff | bVar _ | hart _ _ => rfl
  | intCmp v op rhs =>
      have hMem : rhs ∈ tsMap v := hConsts v rhs (by simp [formulaIntConsts])
      simp only [evalFormula, snapInt_preserves_cmp (tsMap v) (env.ints v) (hSort v) rhs hMem op]
  | not f ih =>
      have hSub : ∀ v c, c ∈ formulaIntConsts v f → c ∈ tsMap v := fun v c hc => hConsts v c hc
      simp only [evalFormula, ih hSub]
  | and f g ihf ihg =>
      have hSubF : ∀ v c, c ∈ formulaIntConsts v f → c ∈ tsMap v :=
        fun v c hc => hConsts v c (List.mem_append.mpr (Or.inl hc))
      have hSubG : ∀ v c, c ∈ formulaIntConsts v g → c ∈ tsMap v :=
        fun v c hc => hConsts v c (List.mem_append.mpr (Or.inr hc))
      simp only [evalFormula, ihf hSubF, ihg hSubG]
  | or f g ihf ihg =>
      have hSubF : ∀ v c, c ∈ formulaIntConsts v f → c ∈ tsMap v :=
        fun v c hc => hConsts v c (List.mem_append.mpr (Or.inl hc))
      have hSubG : ∀ v c, c ∈ formulaIntConsts v g → c ∈ tsMap v :=
        fun v c hc => hConsts v c (List.mem_append.mpr (Or.inr hc))
      simp only [evalFormula, ihf hSubF, ihg hSubG]

private theorem evalDisj_snapEnv
    (es : List Formula) (tsMap : String → List Int)
    (hSort : ∀ v, IsStrictlySorted (tsMap v))
    (hConsts : ∀ e ∈ es, ∀ v c, c ∈ formulaIntConsts v e → c ∈ tsMap v)
    (env : FactEnv) :
    evalDisj { bools := env.bools, ints := fun v => snapInt (tsMap v) (env.ints v) } es =
    evalDisj env es := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      have hHd := evalFormula_snapEnv hd tsMap hSort (hConsts hd List.mem_cons_self) env
      have hTl := ih (fun e he => hConsts e (List.mem_cons_of_mem hd he))
      simp only [evalDisj, hHd, hTl]

theorem evalNorm_snapEnvFor (norms : List LegalNorm) (n : LegalNorm) (hn : n ∈ norms)
    (d : ValidDate) (env : FactEnv) :
    evalNorm n d (snapEnvFor norms env) = evalNorm n d env := by
  unfold evalNorm snapEnvFor
  have hSort : ∀ v, IsStrictlySorted (normsThresh norms v) := fun v => isStrictlySorted_sortUnique _
  have hPrem : ∀ v c, c ∈ formulaIntConsts v n.premise → c ∈ normsThresh norms v := by
    intro v c hc
    rw [normsThresh, mem_sortUnique, List.mem_flatMap]
    exact ⟨n, hn, List.mem_append.mpr (Or.inl hc)⟩
  have hExcs : ∀ e ∈ n.exceptions, ∀ v c, c ∈ formulaIntConsts v e → c ∈ normsThresh norms v := by
    intro e he v c hc
    rw [normsThresh, mem_sortUnique, List.mem_flatMap]
    exact ⟨n, hn, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hc⟩))⟩
  have hP := evalFormula_snapEnv n.premise (normsThresh norms) hSort hPrem env
  have hE := evalDisj_snapEnv n.exceptions (normsThresh norms) hSort hExcs env
  simp only [hP, hE]

theorem evalFormula_agree_on_vars (f : Formula) (env1 env2 : FactEnv)
    (hB : ∀ b ∈ formulaBoolVars f, env1.bools b = env2.bools b)
    (hI : ∀ v ∈ formulaIntVars f, env1.ints v = env2.ints v) :
    evalFormula env1 f = evalFormula env2 f := by
  induction f with
  | tt | ff | hart _ _ => rfl
  | bVar name =>
      have hb : env1.bools name = env2.bools name := hB name (by simp [formulaBoolVars])
      simp [evalFormula, hb]
  | intCmp v op rhs =>
      have hi : env1.ints v = env2.ints v := hI v (by simp [formulaIntVars])
      simp [evalFormula, hi]
  | not f ih =>
      simp only [evalFormula, ih hB hI]
  | and f g ihf ihg =>
      have hBf : ∀ b ∈ formulaBoolVars f, env1.bools b = env2.bools b :=
        fun b hb => hB b (List.mem_append.mpr (Or.inl hb))
      have hBg : ∀ b ∈ formulaBoolVars g, env1.bools b = env2.bools b :=
        fun b hb => hB b (List.mem_append.mpr (Or.inr hb))
      have hIf : ∀ v ∈ formulaIntVars f, env1.ints v = env2.ints v :=
        fun v hv => hI v (List.mem_append.mpr (Or.inl hv))
      have hIg : ∀ v ∈ formulaIntVars g, env1.ints v = env2.ints v :=
        fun v hv => hI v (List.mem_append.mpr (Or.inr hv))
      simp only [evalFormula, ihf hBf hIf, ihg hBg hIg]
  | or f g ihf ihg =>
      have hBf : ∀ b ∈ formulaBoolVars f, env1.bools b = env2.bools b :=
        fun b hb => hB b (List.mem_append.mpr (Or.inl hb))
      have hBg : ∀ b ∈ formulaBoolVars g, env1.bools b = env2.bools b :=
        fun b hb => hB b (List.mem_append.mpr (Or.inr hb))
      have hIf : ∀ v ∈ formulaIntVars f, env1.ints v = env2.ints v :=
        fun v hv => hI v (List.mem_append.mpr (Or.inl hv))
      have hIg : ∀ v ∈ formulaIntVars g, env1.ints v = env2.ints v :=
        fun v hv => hI v (List.mem_append.mpr (Or.inr hv))
      simp only [evalFormula, ihf hBf hIf, ihg hBg hIg]

private theorem evalDisj_agree_on_vars (es : List Formula) (env1 env2 : FactEnv)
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

private theorem evalNorm_agree_on_vars (n : LegalNorm) (d : ValidDate) (env1 env2 : FactEnv)
    (hB : ∀ b ∈ normBoolVars n, env1.bools b = env2.bools b)
    (hI : ∀ v ∈ normIntVars n, env1.ints v = env2.ints v) :
    evalNorm n d env1 = evalNorm n d env2 := by
  unfold evalNorm
  have hP := evalFormula_agree_on_vars n.premise env1 env2
    (fun b hb => hB b (List.mem_append.mpr (Or.inl hb)))
    (fun v hv => hI v (List.mem_append.mpr (Or.inl hv)))
  have hE := evalDisj_agree_on_vars n.exceptions env1 env2
    (fun e he b hb => hB b (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hb⟩))))
    (fun e he v hv => hI v (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hv⟩))))
  simp only [hP, hE]

/-! ### 3. Частичные среды `PartialEnv` и верифицированное отсечение Клини -/

structure PartialEnv where
  bVals : List (String × Bool) := []
  iVals : List (String × Int) := []
  deriving Repr, DecidableEq

def PartialEnv.lookupBool (pe : PartialEnv) (k : String) : Option Bool :=
  (pe.bVals.find? (fun p => p.1 == k)).map (·.2)

def PartialEnv.lookupInt (pe : PartialEnv) (k : String) : Option Int :=
  (pe.iVals.find? (fun p => p.1 == k)).map (·.2)

def PartialEnv.toFactEnv (pe : PartialEnv) : FactEnv where
  bools k := (pe.lookupBool k).getD false
  ints v  := (pe.lookupInt v).getD 0

def PartialEnv.Extends (pe : PartialEnv) (env : FactEnv) : Prop :=
  (∀ k b, pe.lookupBool k = some b → env.bools k = b) ∧
  (∀ v x, pe.lookupInt v = some x → env.ints v = x)

theorem extends_empty (env : FactEnv) : PartialEnv.Extends {} env := by
  constructor <;> intro _ _ h <;> simp [PartialEnv.lookupBool, PartialEnv.lookupInt] at h

theorem extends_consBool (pe : PartialEnv) (env : FactEnv) (k : String) (b : Bool)
    (hExt : pe.Extends env) (hEq : env.bools k = b) :
    PartialEnv.Extends { pe with bVals := (k, b) :: pe.bVals } env := by
  refine ⟨?_, hExt.2⟩
  intro k' b' hLook
  unfold PartialEnv.lookupBool at hLook
  simp only [List.find?] at hLook
  by_cases hkk : (k == k') = true
  · have hEqK : k = k' := beq_iff_eq.mp hkk
    simp only [hkk, Option.map_some] at hLook
    injection hLook with hB
    rw [← hEqK, hEq, hB]
  · have hFalse : (k == k') = false := Bool.eq_false_iff.mpr hkk
    simp only [hFalse] at hLook
    exact hExt.1 k' b' hLook

theorem extends_consInt (pe : PartialEnv) (env : FactEnv) (v : String) (x : Int)
    (hExt : pe.Extends env) (hEq : env.ints v = x) :
    PartialEnv.Extends { pe with iVals := (v, x) :: pe.iVals } env := by
  refine ⟨hExt.1, ?_⟩
  intro v' x' hLook
  unfold PartialEnv.lookupInt at hLook
  simp only [List.find?] at hLook
  by_cases hvv : (v == v') = true
  · have hEqV : v = v' := beq_iff_eq.mp hvv
    simp only [hvv, Option.map_some] at hLook
    injection hLook with hX
    rw [← hEqV, hEq, hX]
  · have hFalse : (v == v') = false := Bool.eq_false_iff.mpr hvv
    simp only [hFalse] at hLook
    exact hExt.2 v' x' hLook

def evalFormulaPartial (pe : PartialEnv) : Formula → Option TriVal
  | .tt => some .isTrue
  | .ff => some .isFalse
  | .bVar name => (pe.lookupBool name).map (fun b => if b then .isTrue else .isFalse)
  | .intCmp v op rhs =>
      (pe.lookupInt v).map (fun iv => if evalCmp iv op rhs then .isTrue else .isFalse)
  | .hart crit _ => some (.openHart [crit])
  | .not f => (evalFormulaPartial pe f).map TriVal.not
  | .and f g =>
      match evalFormulaPartial pe f, evalFormulaPartial pe g with
      | some .isFalse, _ => some .isFalse
      | _, some .isFalse => some .isFalse
      | some vf, some vg => some (vf.and vg)
      | _, _             => none
  | .or f g =>
      match evalFormulaPartial pe f, evalFormulaPartial pe g with
      | some .isTrue, _ => some .isTrue
      | _, some .isTrue => some .isTrue
      | some vf, some vg => some (vf.or vg)
      | _, _             => none

def evalDisjPartial (pe : PartialEnv) : List Formula → Option TriVal
  | [] => some .isFalse
  | e :: es =>
      match evalFormulaPartial pe e with
      | some .isTrue => some .isTrue
      | some ve =>
          match evalDisjPartial pe es with
          | some .isTrue => some .isTrue
          | some ves     => some (ve.or ves)
          | none         => none
      | none =>
          match evalDisjPartial pe es with
          | some .isTrue => some .isTrue
          | _            => none

def evalNormPartial (pe : PartialEnv) (n : LegalNorm) (d : ValidDate) : Option NormEvalOutcome :=
  if !isActEffectiveOn n.actMeta d then
    some .notEffective
  else
    match evalFormulaPartial pe n.premise with
    | none => none
    | some .isFalse => some .premiseNotTriggered
    | some (.openHart cs) => some (.hartBoundary cs)
    | some .isTrue =>
        match evalDisjPartial pe n.exceptions with
        | none => none
        | some .isTrue => some .blockedByException
        | some (.openHart cs) => some (.hartBoundary cs)
        | some .isFalse => some (.triggered n.effect)

theorem evalFormulaPartial_sound (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (f : Formula) (tv : TriVal) (hEv : evalFormulaPartial pe f = some tv) :
    evalFormula env f = tv := by
  induction f generalizing tv with
  | tt =>
      simp [evalFormulaPartial] at hEv; subst hEv; rfl
  | ff =>
      simp [evalFormulaPartial] at hEv; subst hEv; rfl
  | hart _ _ =>
      simp [evalFormulaPartial] at hEv; subst hEv; rfl
  | bVar name =>
      unfold evalFormulaPartial at hEv
      cases hL : pe.lookupBool name with
      | none => simp [hL] at hEv
      | some b =>
          simp [hL] at hEv
          have hb := hExt.1 name b hL
          subst hEv
          simp [evalFormula, hb]
  | intCmp v op rhs =>
      unfold evalFormulaPartial at hEv
      cases hL : pe.lookupInt v with
      | none => simp [hL] at hEv
      | some iv =>
          simp [hL] at hEv
          have hi := hExt.2 v iv hL
          subst hEv
          simp [evalFormula, hi]
  | not f ih =>
      unfold evalFormulaPartial at hEv
      cases hf : evalFormulaPartial pe f with
      | none => simp [hf] at hEv
      | some vf =>
          simp [hf] at hEv
          subst hEv
          simp [evalFormula, ih vf hf]
  | and f g ihf ihg =>
      unfold evalFormulaPartial at hEv
      cases hf : evalFormulaPartial pe f <;> cases hg : evalFormulaPartial pe g <;>
        simp [hf, hg] at hEv
      · rename_i vg
        cases vg <;> simp at hEv
        subst hEv
        have hEg := ihg .isFalse hg
        simp [evalFormula, hEg]; cases evalFormula env f <;> rfl
      · rename_i vf
        cases vf <;> simp at hEv
        subst hEv
        have hEf := ihf .isFalse hf
        simp [evalFormula, hEf]; cases evalFormula env g <;> rfl
      · rename_i vf vg
        have hEf := ihf vf hf
        have hEg := ihg vg hg
        simp only [evalFormula, hEf, hEg]
        cases vf <;> cases vg <;> simp at hEv <;> subst hEv <;> rfl
  | or f g ihf ihg =>
      unfold evalFormulaPartial at hEv
      cases hf : evalFormulaPartial pe f <;> cases hg : evalFormulaPartial pe g <;>
        simp [hf, hg] at hEv
      · rename_i vg
        cases vg <;> simp at hEv
        subst hEv
        have hEg := ihg .isTrue hg
        simp [evalFormula, hEg]; cases evalFormula env f <;> rfl
      · rename_i vf
        cases vf <;> simp at hEv
        subst hEv
        have hEf := ihf .isTrue hf
        simp [evalFormula, hEf]; cases evalFormula env g <;> rfl
      · rename_i vf vg
        have hEf := ihf vf hf
        have hEg := ihg vg hg
        simp only [evalFormula, hEf, hEg]
        cases vf <;> cases vg <;> simp at hEv <;> subst hEv <;> rfl

theorem evalDisjPartial_sound (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (es : List Formula) (tv : TriVal) (hEv : evalDisjPartial pe es = some tv) :
    evalDisj env es = tv := by
  induction es generalizing tv with
  | nil => simp [evalDisjPartial] at hEv; subst hEv; rfl
  | cons hd tl ih =>
      unfold evalDisjPartial at hEv
      cases hHd : evalFormulaPartial pe hd with
      | none =>
          simp only [hHd] at hEv
          cases hTl : evalDisjPartial pe tl with
          | none => simp [hTl] at hEv
          | some vt =>
              cases vt <;> simp [hTl] at hEv
              subst hEv
              have hEt := ih .isTrue hTl
              simp [evalDisj, hEt]; cases evalFormula env hd <;> rfl
      | some vh =>
          have hEh := evalFormulaPartial_sound pe env hExt hd vh hHd
          cases vh with
          | isTrue =>
              simp [hHd] at hEv
              subst hEv
              simp [evalDisj, hEh]; cases evalDisj env tl <;> rfl
          | isFalse | openHart _ =>
              simp only [hHd] at hEv
              cases hTl : evalDisjPartial pe tl with
              | none => simp [hTl] at hEv
              | some vt =>
                  have hEt := ih vt hTl
                  cases vt <;> simp [hTl] at hEv <;> subst hEv <;> simp [evalDisj, hEh, hEt] <;> rfl

theorem evalNormPartial_sound (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (n : LegalNorm) (d : ValidDate) (out : NormEvalOutcome)
    (hEv : evalNormPartial pe n d = some out) :
    evalNorm n d env = out := by
  unfold evalNormPartial at hEv
  unfold evalNorm
  by_cases hEff : isActEffectiveOn n.actMeta d = true
  · simp only [hEff] at hEv ⊢
    cases hP : evalFormulaPartial pe n.premise with
    | none => simp [hP] at hEv
    | some vp =>
        have hEp := evalFormulaPartial_sound pe env hExt n.premise vp hP
        simp only [hP] at hEv
        simp only [hEp]
        cases vp with
        | isFalse => simp at hEv; subst hEv; rfl
        | openHart cs => simp at hEv; subst hEv; rfl
        | isTrue =>
            cases hD : evalDisjPartial pe n.exceptions with
            | none => simp [hD] at hEv
            | some vd =>
                have hEd := evalDisjPartial_sound pe env hExt n.exceptions vd hD
                simp only [hD] at hEv
                simp only [hEd]
                cases vd <;> simp at hEv <;> subst hEv <;> rfl
  · have hOff : isActEffectiveOn n.actMeta d = false := Bool.eq_false_iff.mpr hEff
    simp [hOff] at hEv ⊢
    subst hEv; rfl

/-! ### 4. Поиск с отсечением, локализация пар и полная проверка непротиворечивости -/

private def canPruneOne (d : ValidDate) (n : LegalNorm) (pe : PartialEnv) : Bool :=
  match evalNormPartial pe n d with
  | some (.triggered _) => false
  | some _              => true
  | none                => false

private def canPrune (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (pe : PartialEnv) : Bool :=
  canPruneOne d n1 pe || canPruneOne d n2 pe ||
  defeaters.any (fun m => match evalNormPartial pe m d with | some (.triggered _) => true | _ => false)

private theorem canPruneOne_sound (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (d : ValidDate) (n : LegalNorm) (hPrune : canPruneOne d n pe = true) :
    isTriggered n d env = false := by
  unfold canPruneOne at hPrune
  cases hEv : evalNormPartial pe n d with
  | none => simp [hEv] at hPrune
  | some out =>
      have hNorm := evalNormPartial_sound pe env hExt n d out hEv
      cases out with
      | triggered _ => simp [hEv] at hPrune
      | notEffective | premiseNotTriggered | blockedByException | hartBoundary _ =>
          simp [isTriggered, hNorm]

private theorem canPrune_sound (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (hPrune : canPrune d n1 n2 defeaters pe = true) :
    (isTriggered n1 d env && isTriggered n2 d env &&
      !(defeaters.any (fun m => isTriggered m d env))) = false := by
  unfold canPrune at hPrune
  simp only [Bool.or_eq_true] at hPrune
  rcases hPrune with (h1 | h2) | h3
  · rw [canPruneOne_sound pe env hExt d n1 h1]; simp
  · rw [canPruneOne_sound pe env hExt d n2 h2]; simp
  · rw [List.any_eq_true] at h3
    rcases h3 with ⟨m, hmIn, hmEv⟩
    cases hEv : evalNormPartial pe m d with
    | none => simp [hEv] at hmEv
    | some out =>
        cases out with
        | triggered ef =>
            have hNorm := evalNormPartial_sound pe env hExt m d (.triggered ef) hEv
            have hTrigM : isTriggered m d env = true := by simp [isTriggered, hNorm]
            have hAny : defeaters.any (fun k => isTriggered k d env) = true :=
              List.any_eq_true.mpr ⟨m, hmIn, hTrigM⟩
            simp [hAny]
        | notEffective | premiseNotTriggered | blockedByException | hartBoundary _ =>
            simp [hEv] at hmEv

private def searchLeaf (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (pe : PartialEnv) : Option PartialEnv :=
  let env := pe.toFactEnv
  if isTriggered n1 d env && isTriggered n2 d env && !(defeaters.any (fun m => isTriggered m d env)) then
    some pe
  else
    none

private theorem pe_agree_toFactEnv (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (n : LegalNorm)
    (hBCov : ∀ b ∈ normBoolVars n, (pe.lookupBool b).isSome = true)
    (hICov : ∀ v ∈ normIntVars n, (pe.lookupInt v).isSome = true)
    (d : ValidDate) :
    evalNorm n d pe.toFactEnv = evalNorm n d env := by
  apply evalNorm_agree_on_vars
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

private theorem list_any_congr_eq {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private def tryInts (v : String) (pe : PartialEnv) (go : PartialEnv → Option PartialEnv) :
    List Int → Option PartialEnv
  | [] => none
  | r :: rs =>
      match go { pe with iVals := (v, r) :: pe.iVals } with
      | some wit => some wit
      | none     => tryInts v pe go rs

private theorem tryInts_none (v : String) (pe : PartialEnv)
    (go : PartialEnv → Option PartialEnv) (reps : List Int)
    (hNone : tryInts v pe go reps = none) :
    ∀ r ∈ reps, go { pe with iVals := (v, r) :: pe.iVals } = none := by
  induction reps with
  | nil => intro r hr; contradiction
  | cons hd tl ih =>
      intro r hr
      unfold tryInts at hNone
      cases hGo : go { pe with iVals := (v, hd) :: pe.iVals } with
      | some wit => simp [hGo] at hNone
      | none =>
          simp only [hGo] at hNone
          rw [List.mem_cons] at hr
          rcases hr with rfl | hTl
          · exact hGo
          · exact ih hNone r hTl

private theorem tryInts_some (v : String) (pe : PartialEnv)
    (go : PartialEnv → Option PartialEnv) (reps : List Int) (wit : PartialEnv)
    (hSome : tryInts v pe go reps = some wit) :
    ∃ r ∈ reps, go { pe with iVals := (v, r) :: pe.iVals } = some wit := by
  induction reps with
  | nil => simp [tryInts] at hSome
  | cons hd tl ih =>
      unfold tryInts at hSome
      cases hGo : go { pe with iVals := (v, hd) :: pe.iVals } with
      | some w =>
          simp [hGo] at hSome
          subst hSome
          exact ⟨hd, List.mem_cons_self, hGo⟩
      | none =>
          simp only [hGo] at hSome
          rcases ih hSome with ⟨r, hr, hGr⟩
          exact ⟨r, List.mem_cons_of_mem hd hr, hGr⟩

def searchInts (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (pe : PartialEnv) : List (String × List Int) → Option PartialEnv
  | [] =>
      if canPrune d n1 n2 defeaters pe then none
      else searchLeaf d n1 n2 defeaters pe
  | (v, reps) :: rest =>
      if canPrune d n1 n2 defeaters pe then none
      else tryInts v pe (fun pe' => searchInts d n1 n2 defeaters pe' rest) reps

def searchPair (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (pe : PartialEnv) (bs : List String) (ivs : List (String × List Int)) : Option PartialEnv :=
  match bs with
  | [] => searchInts d n1 n2 defeaters pe ivs
  | b :: bsRest =>
      if canPrune d n1 n2 defeaters pe then none
      else
        match searchPair d n1 n2 defeaters { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
        | some wit => some wit
        | none     => searchPair d n1 n2 defeaters { pe with bVals := (b, true) :: pe.bVals } bsRest ivs

private theorem lookupBool_cons_self (pe : PartialEnv) (k : String) (b : Bool) :
    ({ pe with bVals := (k, b) :: pe.bVals }).lookupBool k = some b := by
  simp [PartialEnv.lookupBool, List.find?]

private theorem lookupBool_cons_isSome (pe : PartialEnv) (k k' : String) (b : Bool)
    (h : (pe.lookupBool k').isSome = true) :
    (({ pe with bVals := (k, b) :: pe.bVals }).lookupBool k').isSome = true := by
  unfold PartialEnv.lookupBool at h ⊢
  simp only [List.find?]
  by_cases hkk : (k == k') = true
  · simp [hkk]
  · have hFalse : (k == k') = false := Bool.eq_false_iff.mpr hkk
    simp [hFalse, h]

private theorem lookupInt_cons_self (pe : PartialEnv) (v : String) (r : Int) :
    ({ pe with iVals := (v, r) :: pe.iVals }).lookupInt v = some r := by
  simp [PartialEnv.lookupInt, List.find?]

private theorem lookupInt_cons_isSome (pe : PartialEnv) (v v' : String) (r : Int)
    (h : (pe.lookupInt v').isSome = true) :
    (({ pe with iVals := (v, r) :: pe.iVals }).lookupInt v').isSome = true := by
  unfold PartialEnv.lookupInt at h ⊢
  simp only [List.find?]
  by_cases hvv : (v == v') = true
  · simp [hvv]
  · have hFalse : (v == v') = false := Bool.eq_false_iff.mpr hvv
    simp [hFalse, h]

private theorem searchInts_none_sound
    (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (rel : List LegalNorm)
    (hn1Rel : n1 ∈ rel) (hn2Rel : n2 ∈ rel) (hDefRel : ∀ m ∈ defeaters, m ∈ rel)
    (pe : PartialEnv) (ivs : List (String × List Int))
    (hNone : searchInts d n1 n2 defeaters pe ivs = none)
    (env : FactEnv) (hExt : pe.Extends env)
    (hBCov : ∀ m ∈ rel, ∀ b ∈ normBoolVars m, (pe.lookupBool b).isSome = true)
    (hICov : ∀ m ∈ rel, ∀ v ∈ normIntVars m,
        (∃ reps, (v, reps) ∈ ivs) ∨ (pe.lookupInt v).isSome = true)
    (hDom : ∀ v reps, (v, reps) ∈ ivs → env.ints v ∈ reps) :
    (isTriggered n1 d env && isTriggered n2 d env &&
      !(defeaters.any (fun m => isTriggered m d env))) = false := by
  induction ivs generalizing pe with
  | nil =>
      unfold searchInts at hNone
      by_cases hP : canPrune d n1 n2 defeaters pe = true
      · exact canPrune_sound pe env hExt d n1 n2 defeaters hP
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hNone
        unfold searchLeaf at hNone
        have hIExact : ∀ m ∈ rel, ∀ v ∈ normIntVars m, (pe.lookupInt v).isSome = true := by
          intro m hm v hv
          rcases hICov m hm v hv with ⟨reps, hAbsurd⟩ | hSome
          · contradiction
          · exact hSome
        have hEq1 : evalNorm n1 d pe.toFactEnv = evalNorm n1 d env :=
          pe_agree_toFactEnv pe env hExt n1 (hBCov n1 hn1Rel) (hIExact n1 hn1Rel) d
        have hEq2 : evalNorm n2 d pe.toFactEnv = evalNorm n2 d env :=
          pe_agree_toFactEnv pe env hExt n2 (hBCov n2 hn2Rel) (hIExact n2 hn2Rel) d
        have hEqDef : defeaters.any (fun m => isTriggered m d pe.toFactEnv) =
            defeaters.any (fun m => isTriggered m d env) := by
          apply list_any_congr_eq
          intro m hm
          have hEm := pe_agree_toFactEnv pe env hExt m (hBCov m (hDefRel m hm)) (hIExact m (hDefRel m hm)) d
          simp [isTriggered, hEm]
        have hT1 : isTriggered n1 d pe.toFactEnv = isTriggered n1 d env := by simp [isTriggered, hEq1]
        have hT2 : isTriggered n2 d pe.toFactEnv = isTriggered n2 d env := by simp [isTriggered, hEq2]
        by_cases hAll : (isTriggered n1 d pe.toFactEnv && isTriggered n2 d pe.toFactEnv &&
            !(defeaters.any (fun m => isTriggered m d pe.toFactEnv))) = true
        · simp [hAll] at hNone
        · have hAllFalse : (isTriggered n1 d pe.toFactEnv && isTriggered n2 d pe.toFactEnv &&
              !(defeaters.any (fun m => isTriggered m d pe.toFactEnv))) = false :=
            Bool.eq_false_iff.mpr hAll
          simpa [hT1, hT2, hEqDef] using hAllFalse
  | cons hd tl ih =>
      rcases hd with ⟨v, reps⟩
      unfold searchInts at hNone
      by_cases hP : canPrune d n1 n2 defeaters pe = true
      · exact canPrune_sound pe env hExt d n1 n2 defeaters hP
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hNone
        have hValIn : env.ints v ∈ reps := hDom v reps List.mem_cons_self
        have hStepNone := tryInts_none v pe (fun pe' => searchInts d n1 n2 defeaters pe' tl) reps hNone (env.ints v) hValIn
        let pe' : PartialEnv := { pe with iVals := (v, env.ints v) :: pe.iVals }
        have hExt' : pe'.Extends env := extends_consInt pe env v (env.ints v) hExt rfl
        have hBCov' : ∀ m ∈ rel, ∀ b ∈ normBoolVars m, (pe'.lookupBool b).isSome = true :=
          fun m hm b hb => hBCov m hm b hb
        have hICov' : ∀ m ∈ rel, ∀ w ∈ normIntVars m,
            (∃ rs, (w, rs) ∈ tl) ∨ (pe'.lookupInt w).isSome = true := by
          intro m hm w hw
          rcases hICov m hm w hw with ⟨rs, hrs⟩ | hSome
          · rw [List.mem_cons] at hrs
            rcases hrs with hEqPair | hInTl
            · have hWv : w = v := (Prod.ext_iff.mp hEqPair).1
              subst hWv
              exact Or.inr (by simp [pe', lookupInt_cons_self])
            · exact Or.inl ⟨rs, hInTl⟩
          · exact Or.inr (lookupInt_cons_isSome pe v w (env.ints v) hSome)
        have hDom' : ∀ w rs, (w, rs) ∈ tl → env.ints w ∈ rs :=
          fun w rs hrs => hDom w rs (List.mem_cons_of_mem (v, reps) hrs)
        exact ih pe' hStepNone hExt' hBCov' hICov' hDom'

private theorem searchPair_none_sound
    (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (rel : List LegalNorm)
    (hn1Rel : n1 ∈ rel) (hn2Rel : n2 ∈ rel) (hDefRel : ∀ m ∈ defeaters, m ∈ rel)
    (pe : PartialEnv) (bs : List String) (ivs : List (String × List Int))
    (hNone : searchPair d n1 n2 defeaters pe bs ivs = none)
    (env : FactEnv) (hExt : pe.Extends env)
    (hBCov : ∀ m ∈ rel, ∀ b ∈ normBoolVars m, b ∈ bs ∨ (pe.lookupBool b).isSome = true)
    (hICov : ∀ m ∈ rel, ∀ v ∈ normIntVars m,
        (∃ reps, (v, reps) ∈ ivs) ∨ (pe.lookupInt v).isSome = true)
    (hDom : ∀ v reps, (v, reps) ∈ ivs → env.ints v ∈ reps) :
    (isTriggered n1 d env && isTriggered n2 d env &&
      !(defeaters.any (fun m => isTriggered m d env))) = false := by
  induction bs generalizing pe with
  | nil =>
      unfold searchPair at hNone
      have hBExact : ∀ m ∈ rel, ∀ b ∈ normBoolVars m, (pe.lookupBool b).isSome = true := by
        intro m hm b hb
        rcases hBCov m hm b hb with hAbsurd | hSome
        · contradiction
        · exact hSome
      exact searchInts_none_sound d n1 n2 defeaters rel hn1Rel hn2Rel hDefRel pe ivs hNone env hExt hBExact hICov hDom
  | cons b bsRest ih =>
      unfold searchPair at hNone
      by_cases hP : canPrune d n1 n2 defeaters pe = true
      · exact canPrune_sound pe env hExt d n1 n2 defeaters hP
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hNone
        cases hF : searchPair d n1 n2 defeaters { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
        | some wit => simp [hF] at hNone
        | none =>
            simp only [hF] at hNone
            cases hEnvB : env.bools b with
            | false =>
                let pe' : PartialEnv := { pe with bVals := (b, false) :: pe.bVals }
                have hExt' : pe'.Extends env := extends_consBool pe env b false hExt hEnvB
                have hBCov' : ∀ m ∈ rel, ∀ b' ∈ normBoolVars m,
                    b' ∈ bsRest ∨ (pe'.lookupBool b').isSome = true := by
                  intro m hm b' hb'
                  rcases hBCov m hm b' hb' with hInBs | hSome
                  · rw [List.mem_cons] at hInBs
                    rcases hInBs with rfl | hInRest
                    · exact Or.inr (by simp [pe', lookupBool_cons_self])
                    · exact Or.inl hInRest
                  · exact Or.inr (lookupBool_cons_isSome pe b b' false hSome)
                exact ih pe' hF hExt' hBCov' hICov
            | true =>
                let pe' : PartialEnv := { pe with bVals := (b, true) :: pe.bVals }
                have hExt' : pe'.Extends env := extends_consBool pe env b true hExt hEnvB
                have hBCov' : ∀ m ∈ rel, ∀ b' ∈ normBoolVars m,
                    b' ∈ bsRest ∨ (pe'.lookupBool b').isSome = true := by
                  intro m hm b' hb'
                  rcases hBCov m hm b' hb' with hInBs | hSome
                  · rw [List.mem_cons] at hInBs
                    rcases hInBs with rfl | hInRest
                    · exact Or.inr (by simp [pe', lookupBool_cons_self])
                    · exact Or.inl hInRest
                  · exact Or.inr (lookupBool_cons_isSome pe b b' true hSome)
                exact ih pe' hNone hExt' hBCov' hICov

private theorem searchInts_some_sound
    (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (pe wit : PartialEnv) (ivs : List (String × List Int))
    (hSome : searchInts d n1 n2 defeaters pe ivs = some wit) :
    isTriggered n1 d wit.toFactEnv = true ∧
    isTriggered n2 d wit.toFactEnv = true ∧
    defeaters.any (fun m => isTriggered m d wit.toFactEnv) = false := by
  induction ivs generalizing pe with
  | nil =>
      unfold searchInts at hSome
      by_cases hP : canPrune d n1 n2 defeaters pe = true
      · simp [hP] at hSome
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, searchLeaf] at hSome
        by_cases hOk : (isTriggered n1 d pe.toFactEnv && isTriggered n2 d pe.toFactEnv &&
            !(defeaters.any (fun m => isTriggered m d pe.toFactEnv))) = true
        · simp only [hOk, ↓reduceIte, Option.some.injEq] at hSome
          subst hSome
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
          exact ⟨hOk.1.1, hOk.1.2, hOk.2⟩
        · simp [hOk] at hSome
  | cons hd tl ih =>
      rcases hd with ⟨v, reps⟩
      unfold searchInts at hSome
      by_cases hP : canPrune d n1 n2 defeaters pe = true
      · simp [hP] at hSome
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hSome
        rcases tryInts_some v pe (fun pe' => searchInts d n1 n2 defeaters pe' tl) reps wit hSome with
          ⟨r, _, hNext⟩
        exact ih { pe with iVals := (v, r) :: pe.iVals } hNext

private theorem searchPair_some_sound
    (d : ValidDate) (n1 n2 : LegalNorm) (defeaters : List LegalNorm)
    (pe wit : PartialEnv) (bs : List String) (ivs : List (String × List Int))
    (hSome : searchPair d n1 n2 defeaters pe bs ivs = some wit) :
    isTriggered n1 d wit.toFactEnv = true ∧
    isTriggered n2 d wit.toFactEnv = true ∧
    defeaters.any (fun m => isTriggered m d wit.toFactEnv) = false := by
  induction bs generalizing pe with
  | nil =>
      unfold searchPair at hSome
      exact searchInts_some_sound d n1 n2 defeaters pe wit ivs hSome
  | cons b bsRest ih =>
      unfold searchPair at hSome
      by_cases hP : canPrune d n1 n2 defeaters pe = true
      · simp [hP] at hSome
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hSome
        cases hF : searchPair d n1 n2 defeaters { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
        | some w =>
            simp only [hF, Option.some.injEq] at hSome
            subst hSome
            exact ih _ hF
        | none =>
            simp only [hF] at hSome
            exact ih _ hSome

def checkPairWithDefeaters (eff : List LegalNorm) (d : ValidDate) (n1 n2 : LegalNorm) :
    Option (PartialEnv × VerifiedConflict) :=
  if decide (n1.normId < n2.normId) || (n1.normId == n2.normId) then
    match effectsConflict n1.effect n2.effect with
    | none => none
    | some k =>
        if isDefeatedBy d n1 n2 || isDefeatedBy d n2 n1 then
          none
        else
          let defeaters := eff.filter (fun m => isDefeatedBy d n1 m || isDefeatedBy d n2 m)
          let rel := n1 :: n2 :: defeaters
          let bVars := dedupStr (rel.flatMap normBoolVars)
          let iVars := (dedupStr (rel.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh rel v)))
          match searchPair d n1 n2 defeaters {} bVars iVars with
          | none => none
          | some wit => some (wit, ⟨n1.normId, n2.normId, k, conflictDetail k⟩)
  else none

/-- Один шаг отслаивания норм, побеждаемых хотя бы одним текущим кандидатом (sink elimination). -/
def defeatStep (d : ValidDate) (xs : List LegalNorm) : List LegalNorm :=
  xs.filter (fun n => xs.any (fun o => isDefeatedBy d n o))

/-- Итеративное ядро потенциальных циклов приоритетов: если после `|xs|` шагов пусто,
    циклов среди `xs` не существует ни при какой среде фактов. -/
def defeatCore (d : ValidDate) : Nat → List LegalNorm → List LegalNorm
  | 0, xs => xs
  | k + 1, xs => defeatCore d k (defeatStep d xs)

def searchCycleInts (eff : List LegalNorm) (d : ValidDate) (pe : PartialEnv) :
    List (String × List Int) → Option PartialEnv
  | [] =>
      let env := pe.toFactEnv
      if !(triggeredNorms eff d env).isEmpty && (winningNorms eff d env).isEmpty then
        some pe
      else none
  | (v, reps) :: rest =>
      tryInts v pe (fun pe' => searchCycleInts eff d pe' rest) reps

def searchCycle (eff : List LegalNorm) (d : ValidDate) (pe : PartialEnv) :
    List String → List (String × List Int) → Option PartialEnv
  | [], ivs => searchCycleInts eff d pe ivs
  | b :: bsRest, ivs =>
      match searchCycle eff d { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
      | some wit => some wit
      | none => searchCycle eff d { pe with bVals := (b, true) :: pe.bVals } bsRest ivs

def checkCycleDefeat (eff : List LegalNorm) (d : ValidDate) :
    Option (PartialEnv × VerifiedConflict) :=
  let core := defeatCore d eff.length eff
  if core.isEmpty then none
  else
    let bVars := dedupStr (eff.flatMap normBoolVars)
    let iVars := (dedupStr (eff.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh eff v)))
    match searchCycle eff d {} bVars iVars with
    | none => none
    | some wit =>
        let nid := match (triggeredNorms eff d wit.toFactEnv).head? with
          | some n => n.normId
          | none => ""
        some (wit, ⟨nid, nid, .priorityCycle, conflictDetail .priorityCycle⟩)

inductive CompleteAuditResult where
  | consistent
  | conflict (witness : PartialEnv) (conflict : VerifiedConflict)
  deriving Repr, DecidableEq

def proveCorpusConsistent (corpus : List LegalNorm) (d : ValidDate) : CompleteAuditResult :=
  let eff := corpus.filter (fun n => isActEffectiveOn n.actMeta d)
  match eff.findSome? (fun n1 => eff.findSome? (fun n2 => checkPairWithDefeaters eff d n1 n2)) with
  | some (wit, c) => .conflict wit c
  | none =>
      match checkCycleDefeat eff d with
      | some (wit, c) => .conflict wit c
      | none => .consistent

def isCorpusConsistentDec (corpus : List LegalNorm) (d : ValidDate) : Bool :=
  match proveCorpusConsistent corpus d with
  | .consistent => true
  | .conflict _ _ => false

/-- Полная ядровая проверка недостижимости («мёртвости») отдельной нормы на дату `d`. -/
def isNormDeadDec (n : LegalNorm) (d : ValidDate) : Bool :=
  if !isActEffectiveOn n.actMeta d then
    true
  else
    let rel := [n]
    let bVars := dedupStr (normBoolVars n)
    let iVars := (dedupStr (normIntVars n)).map (fun v => (v, cellReps (normsThresh rel v)))
    (searchPair d n n [] {} bVars iVars).isNone

private theorem findSome_none_of_mem {α β : Type} (xs : List α) (f : α → Option β)
    (hNone : xs.findSome? f = none) : ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => intro x hx; contradiction
  | cons a tl ih =>
      intro x hx
      simp only [List.findSome?] at hNone
      cases hFa : f a with
      | some b => simp [hFa] at hNone
      | none =>
          simp only [hFa] at hNone
          rw [List.mem_cons] at hx
          rcases hx with rfl | hTl
          · exact hFa
          · exact ih hNone x hTl

private theorem findSome_some_exists {α β : Type} (xs : List α) (f : α → Option β) (y : β)
    (hSome : xs.findSome? f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [List.findSome?] at hSome
  | cons a tl ih =>
      simp only [List.findSome?] at hSome
      cases hFa : f a with
      | some b =>
          simp only [hFa, Option.some.injEq] at hSome
          subst hSome
          exact ⟨a, List.mem_cons_self, hFa⟩
      | none =>
          simp only [hFa] at hSome
          rcases ih hSome with ⟨x, hx, hFx⟩
          exact ⟨x, List.mem_cons_of_mem a hx, hFx⟩

theorem isNormDeadDec_sound (n : LegalNorm) (d : ValidDate)
    (hDead : isNormDeadDec n d = true) :
    ∀ env : FactEnv, isTriggered n d env = false := by
  intro env0
  unfold isNormDeadDec at hDead
  by_cases hEff : isActEffectiveOn n.actMeta d = true
  · have hNot : (!isActEffectiveOn n.actMeta d) = false := by simp [hEff]
    simp only [hNot, Bool.false_eq_true, ↓reduceIte, Option.isNone_iff_eq_none] at hDead
    let rel : List LegalNorm := [n]
    let bVars := dedupStr (normBoolVars n)
    let iVars := (dedupStr (normIntVars n)).map (fun v => (v, cellReps (normsThresh rel v)))
    let env := snapEnvFor rel env0
    have hBCov : ∀ m ∈ rel, ∀ b ∈ normBoolVars m,
        b ∈ bVars ∨ (({} : PartialEnv).lookupBool b).isSome = true := by
      intro m hm b hb
      have hmEq : m = n := by simpa [rel] using hm
      subst hmEq
      exact Or.inl ((mem_dedupStr b _).mpr hb)
    have hICov : ∀ m ∈ rel, ∀ v ∈ normIntVars m,
        (∃ reps, (v, reps) ∈ iVars) ∨ (({} : PartialEnv).lookupInt v).isSome = true := by
      intro m hm v hv
      have hmEq : m = n := by simpa [rel] using hm
      subst hmEq
      refine Or.inl ⟨cellReps (normsThresh rel v), List.mem_map.mpr ⟨v, (mem_dedupStr v _).mpr hv, rfl⟩⟩
    have hDom : ∀ v reps, (v, reps) ∈ iVars → env.ints v ∈ reps := by
      intro v reps hMem
      rcases List.mem_map.mp hMem with ⟨v', _, hEq⟩
      injection hEq with hVeq hReq
      subst hVeq; subst hReq
      exact snapInt_mem_cellReps (normsThresh rel v') (env0.ints v') (isStrictlySorted_sortUnique _)
    have hRes := searchPair_none_sound d n n [] rel List.mem_cons_self List.mem_cons_self
      (fun _ hAbs => False.elim (List.not_mem_nil hAbs)) {} bVars iVars hDead
      env (extends_empty env) hBCov hICov hDom
    have hSnap := evalNorm_snapEnvFor rel n List.mem_cons_self d env0
    have hTrigEq : isTriggered n d env = isTriggered n d env0 := by
      simp [isTriggered, env, hSnap]
    simp only [List.any_nil, Bool.not_false, Bool.and_true, Bool.and_self] at hRes
    rw [← hTrigEq]
    exact hRes
  · have hOff : isActEffectiveOn n.actMeta d = false := Bool.eq_false_iff.mpr hEff
    have hEval := evalNorm_inactive_notEffective n d env0 hOff
    simp [isTriggered, hEval]

private theorem triggeredNorms_eff_eq (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) :
    triggeredNorms (corpus.filter (fun n => isActEffectiveOn n.actMeta d)) d env =
    triggeredNorms corpus d env := by
  induction corpus with
  | nil => rfl
  | cons n tl ih =>
      unfold triggeredNorms at ih ⊢
      by_cases hEff : isActEffectiveOn n.actMeta d = true
      · simp only [List.filter_cons, hEff, ↓reduceIte]
        by_cases hTrig : isTriggered n d env = true
        · simp only [hTrig, ↓reduceIte, ih]
        · have hTf : isTriggered n d env = false := Bool.eq_false_iff.mpr hTrig
          simp only [hTf, Bool.false_eq_true, ↓reduceIte, ih]
      · have hOff : isActEffectiveOn n.actMeta d = false := Bool.eq_false_iff.mpr hEff
        have hEv := evalNorm_inactive_notEffective n d env hOff
        have hTf : isTriggered n d env = false := by simp [isTriggered, hEv]
        simp only [List.filter_cons, hOff, hTf, Bool.false_eq_true, ↓reduceIte, ih]

private theorem winningNorms_eff_eq (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) :
    winningNorms (corpus.filter (fun n => isActEffectiveOn n.actMeta d)) d env =
    winningNorms corpus d env := by
  unfold winningNorms
  rw [triggeredNorms_eff_eq]

private theorem defeatStep_mono (d : ValidDate) {xs ys : List LegalNorm}
    (hSub : ∀ a ∈ xs, a ∈ ys) :
    ∀ a ∈ defeatStep d xs, a ∈ defeatStep d ys := by
  intro a ha
  unfold defeatStep at ha ⊢
  rw [List.mem_filter] at ha ⊢
  rcases ha with ⟨haX, hAny⟩
  refine ⟨hSub a haX, ?_⟩
  rw [List.any_eq_true] at hAny ⊢
  rcases hAny with ⟨o, hoX, hDef⟩
  exact ⟨o, hSub o hoX, hDef⟩

private theorem mem_defeatCore_of_wins_nil_aux
    (eff : List LegalNorm) (d : ValidDate) (env : FactEnv)
    (hWinsNil : winningNorms eff d env = []) :
    ∀ k xs, (∀ t ∈ triggeredNorms eff d env, t ∈ xs) →
      ∀ x ∈ triggeredNorms eff d env, x ∈ defeatCore d k xs := by
  intro k
  induction k with
  | zero =>
      intro xs hSub x hx
      exact hSub x hx
  | succ k ih =>
      intro xs hSub x hx
      unfold defeatCore
      apply ih (defeatStep d xs)
      · intro t ht
        unfold defeatStep
        refine List.mem_filter.mpr ⟨hSub t ht, ?_⟩
        by_cases hAny : (triggeredNorms eff d env).any (fun o => isDefeatedBy d t o) = true
        · rw [List.any_eq_true] at hAny ⊢
          rcases hAny with ⟨o, hoTrig, hoDef⟩
          exact ⟨o, hSub o hoTrig, hoDef⟩
        · have hFalse : (triggeredNorms eff d env).any (fun o => isDefeatedBy d t o) = false :=
            Bool.eq_false_iff.mpr hAny
          have hInWins : t ∈ winningNorms eff d env := by
            unfold winningNorms
            exact List.mem_filter.mpr ⟨ht, by simp [hFalse]⟩
          rw [hWinsNil] at hInWins
          contradiction
      · exact hx

private theorem mem_defeatCore_of_wins_nil
    (eff : List LegalNorm) (d : ValidDate) (env : FactEnv)
    (hWinsNil : winningNorms eff d env = []) :
    ∀ k, ∀ x ∈ triggeredNorms eff d env, x ∈ defeatCore d k eff := by
  intro k x hx
  exact mem_defeatCore_of_wins_nil_aux eff d env hWinsNil k eff
    (fun t ht => by unfold triggeredNorms at ht; exact (List.mem_filter.mp ht).1) x hx

private theorem evalDisj_agree_cov (es : List Formula) (env1 env2 : FactEnv)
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

private theorem evalNorm_partial_extends_agree (pe : PartialEnv) (env : FactEnv) (hExt : pe.Extends env)
    (n : LegalNorm) (d : ValidDate)
    (hB : ∀ b ∈ normBoolVars n, (pe.lookupBool b).isSome = true)
    (hI : ∀ v ∈ normIntVars n, (pe.lookupInt v).isSome = true) :
    evalNorm n d pe.toFactEnv = evalNorm n d env := by
  have hBEnv : ∀ b ∈ normBoolVars n, pe.toFactEnv.bools b = env.bools b := by
    intro b hb
    have hS := hB b hb
    rw [Option.isSome_iff_exists] at hS
    rcases hS with ⟨bv, hbv⟩
    have he := hExt.1 b bv hbv
    simp [PartialEnv.toFactEnv, hbv, he]
  have hIEnv : ∀ v ∈ normIntVars n, pe.toFactEnv.ints v = env.ints v := by
    intro v hv
    have hS := hI v hv
    rw [Option.isSome_iff_exists] at hS
    rcases hS with ⟨iv, hiv⟩
    have he := hExt.2 v iv hiv
    simp [PartialEnv.toFactEnv, hiv, he]
  unfold evalNorm
  have hP := evalFormula_agree_on_vars n.premise pe.toFactEnv env
    (fun b hb => hBEnv b (List.mem_append.mpr (Or.inl hb)))
    (fun v hv => hIEnv v (List.mem_append.mpr (Or.inl hv)))
  have hE := evalDisj_agree_cov n.exceptions pe.toFactEnv env
    (fun e he b hb => hBEnv b (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hb⟩))))
    (fun e he v hv => hIEnv v (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, he, hv⟩))))
  simp only [hP, hE]

private theorem searchCycleInts_none_sound
    (eff : List LegalNorm) (d : ValidDate) (pe : PartialEnv)
    (ivs : List (String × List Int))
    (hNone : searchCycleInts eff d pe ivs = none)
    (env : FactEnv) (hExt : pe.Extends env)
    (hBCov : ∀ m ∈ eff, ∀ b ∈ normBoolVars m, (pe.lookupBool b).isSome = true)
    (hICov : ∀ m ∈ eff, ∀ v ∈ normIntVars m,
        (∃ reps, (v, reps) ∈ ivs) ∨ (pe.lookupInt v).isSome = true)
    (hDom : ∀ v reps, (v, reps) ∈ ivs → env.ints v ∈ reps) :
    (triggeredNorms eff d env).isEmpty || !(winningNorms eff d env).isEmpty = true := by
  induction ivs generalizing pe with
  | nil =>
      unfold searchCycleInts at hNone
      have hTrig : triggeredNorms eff d pe.toFactEnv = triggeredNorms eff d env := by
        unfold triggeredNorms
        refine List.filter_congr (fun m hm => ?_)
        have hAgree := evalNorm_partial_extends_agree pe env hExt m d (hBCov m hm) (fun v hv => by
          rcases hICov m hm v hv with ⟨_, hAbs⟩ | hSome
          · contradiction
          · exact hSome)
        simp [isTriggered, hAgree]
      have hWin : winningNorms eff d pe.toFactEnv = winningNorms eff d env := by
        unfold winningNorms
        rw [hTrig]
      by_cases hC : (!(triggeredNorms eff d pe.toFactEnv).isEmpty && (winningNorms eff d pe.toFactEnv).isEmpty) = true
      · simp [hC] at hNone
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
        by_cases hE : (triggeredNorms eff d env).isEmpty = true
        · simp [hE]
        · have hEf : (triggeredNorms eff d pe.toFactEnv).isEmpty = false := by
            rw [hTrig]; exact Bool.eq_false_iff.mpr hE
          by_cases hW : (winningNorms eff d env).isEmpty = true
          · rw [← hWin] at hW
            exfalso; exact hC ⟨by simp [hEf], hW⟩
          · have hWf : (winningNorms eff d env).isEmpty = false := Bool.eq_false_iff.mpr hW
            simp [hWf]
  | cons hd tl ih =>
      rcases hd with ⟨v, reps⟩
      unfold searchCycleInts at hNone
      have hValIn : env.ints v ∈ reps := hDom v reps List.mem_cons_self
      have hStepNone := tryInts_none v pe (fun pe' => searchCycleInts eff d pe' tl) reps hNone (env.ints v) hValIn
      let pe' : PartialEnv := { pe with iVals := (v, env.ints v) :: pe.iVals }
      have hExt' : pe'.Extends env := extends_consInt pe env v (env.ints v) hExt rfl
      have hICov' : ∀ m ∈ eff, ∀ w ∈ normIntVars m,
          (∃ rs, (w, rs) ∈ tl) ∨ (pe'.lookupInt w).isSome = true := by
        intro m hm w hw
        rcases hICov m hm w hw with ⟨rs, hrs⟩ | hSome
        · rw [List.mem_cons] at hrs
          rcases hrs with hEqPair | hInTl
          · have hWv : w = v := (Prod.ext_iff.mp hEqPair).1
            subst hWv
            exact Or.inr (by simp [pe', lookupInt_cons_self])
          · exact Or.inl ⟨rs, hInTl⟩
        · exact Or.inr (lookupInt_cons_isSome pe v w (env.ints v) hSome)
      exact ih pe' hStepNone hExt' hBCov hICov' (fun w rs hrs => hDom w rs (List.mem_cons_of_mem (v, reps) hrs))

private theorem searchCycle_none_sound
    (eff : List LegalNorm) (d : ValidDate) (pe : PartialEnv)
    (bs : List String) (ivs : List (String × List Int))
    (hNone : searchCycle eff d pe bs ivs = none)
    (env : FactEnv) (hExt : pe.Extends env)
    (hBCov : ∀ m ∈ eff, ∀ b ∈ normBoolVars m, b ∈ bs ∨ (pe.lookupBool b).isSome = true)
    (hICov : ∀ m ∈ eff, ∀ v ∈ normIntVars m,
        (∃ reps, (v, reps) ∈ ivs) ∨ (pe.lookupInt v).isSome = true)
    (hDom : ∀ v reps, (v, reps) ∈ ivs → env.ints v ∈ reps) :
    (triggeredNorms eff d env).isEmpty || !(winningNorms eff d env).isEmpty = true := by
  induction bs generalizing pe with
  | nil =>
      unfold searchCycle at hNone
      have hBExact : ∀ m ∈ eff, ∀ b ∈ normBoolVars m, (pe.lookupBool b).isSome = true := by
        intro m hm b hb
        rcases hBCov m hm b hb with hAbsurd | hSome
        · contradiction
        · exact hSome
      exact searchCycleInts_none_sound eff d pe ivs hNone env hExt hBExact hICov hDom
  | cons b bsRest ih =>
      unfold searchCycle at hNone
      cases hF : searchCycle eff d { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
      | some _ => simp [hF] at hNone
      | none =>
          simp only [hF] at hNone
          cases hEnvB : env.bools b with
          | false =>
              let pe' : PartialEnv := { pe with bVals := (b, false) :: pe.bVals }
              have hExt' : pe'.Extends env := extends_consBool pe env b false hExt hEnvB
              have hBCov' : ∀ m ∈ eff, ∀ b' ∈ normBoolVars m,
                  b' ∈ bsRest ∨ (pe'.lookupBool b').isSome = true := by
                intro m hm b' hb'
                rcases hBCov m hm b' hb' with hInBs | hSome
                · rw [List.mem_cons] at hInBs
                  rcases hInBs with rfl | hInRest
                  · exact Or.inr (by simp [pe', lookupBool_cons_self])
                  · exact Or.inl hInRest
                · exact Or.inr (lookupBool_cons_isSome pe b b' false hSome)
              exact ih pe' hF hExt' hBCov' hICov
          | true =>
              let pe' : PartialEnv := { pe with bVals := (b, true) :: pe.bVals }
              have hExt' : pe'.Extends env := extends_consBool pe env b true hExt hEnvB
              have hBCov' : ∀ m ∈ eff, ∀ b' ∈ normBoolVars m,
                  b' ∈ bsRest ∨ (pe'.lookupBool b').isSome = true := by
                intro m hm b' hb'
                rcases hBCov m hm b' hb' with hInBs | hSome
                · rw [List.mem_cons] at hInBs
                  rcases hInBs with rfl | hInRest
                  · exact Or.inr (by simp [pe', lookupBool_cons_self])
                  · exact Or.inl hInRest
                · exact Or.inr (lookupBool_cons_isSome pe b b' true hSome)
              exact ih pe' hNone hExt' hBCov' hICov

private theorem searchCycleInts_some_sound
    (eff : List LegalNorm) (d : ValidDate) (pe wit : PartialEnv)
    (ivs : List (String × List Int))
    (hSome : searchCycleInts eff d pe ivs = some wit) :
    (triggeredNorms eff d wit.toFactEnv).isEmpty = false ∧
    (winningNorms eff d wit.toFactEnv).isEmpty = true := by
  induction ivs generalizing pe with
  | nil =>
      unfold searchCycleInts at hSome
      by_cases hC : (!(triggeredNorms eff d pe.toFactEnv).isEmpty && (winningNorms eff d pe.toFactEnv).isEmpty) = true
      · simp only [hC, ↓reduceIte, Option.some.injEq] at hSome
        subst hSome
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
        exact hC
      · simp [hC] at hSome
  | cons hd tl ih =>
      rcases hd with ⟨v, reps⟩
      unfold searchCycleInts at hSome
      rcases tryInts_some v pe (fun pe' => searchCycleInts eff d pe' tl) reps wit hSome with ⟨r, _, hNext⟩
      exact ih { pe with iVals := (v, r) :: pe.iVals } hNext

private theorem searchCycle_some_sound
    (eff : List LegalNorm) (d : ValidDate) (pe wit : PartialEnv)
    (bs : List String) (ivs : List (String × List Int))
    (hSome : searchCycle eff d pe bs ivs = some wit) :
    (triggeredNorms eff d wit.toFactEnv).isEmpty = false ∧
    (winningNorms eff d wit.toFactEnv).isEmpty = true := by
  induction bs generalizing pe with
  | nil => exact searchCycleInts_some_sound eff d pe wit ivs hSome
  | cons b bsRest ih =>
      unfold searchCycle at hSome
      cases hF : searchCycle eff d { pe with bVals := (b, false) :: pe.bVals } bsRest ivs with
      | some w =>
          simp only [hF, Option.some.injEq] at hSome
          subst hSome
          exact ih _ hF
      | none =>
          simp only [hF] at hSome
          exact ih _ hSome

private theorem checkCycleDefeat_none_sound (corpus : List LegalNorm) (d : ValidDate)
    (hNone : checkCycleDefeat (corpus.filter (fun n => isActEffectiveOn n.actMeta d)) d = none)
    (env0 : FactEnv) :
    findPriorityCycleAt corpus d env0 = [] := by
  let eff := corpus.filter (fun n => isActEffectiveOn n.actMeta d)
  have hOkEff : (triggeredNorms eff d env0).isEmpty || !(winningNorms eff d env0).isEmpty = true := by
    unfold checkCycleDefeat at hNone
    dsimp only at hNone
    by_cases hCore : (defeatCore d eff.length eff).isEmpty = true
    · by_cases hE : (triggeredNorms eff d env0).isEmpty = true
      · simp [hE]
      · by_cases hW : (winningNorms eff d env0).isEmpty = true
        · exfalso
          cases hT : triggeredNorms eff d env0 with
          | nil => simp [hT] at hE
          | cons n _ =>
              have hInCore := mem_defeatCore_of_wins_nil eff d env0 (List.isEmpty_iff.mp hW) eff.length n (by simp [hT])
              have hEmptyCore : defeatCore d eff.length eff = [] := List.isEmpty_iff.mp hCore
              rw [hEmptyCore] at hInCore
              contradiction
        · have hWf : (winningNorms eff d env0).isEmpty = false := Bool.eq_false_iff.mpr hW
          simp [hWf]
    · have hCoreF : (defeatCore d eff.length eff).isEmpty = false := Bool.eq_false_iff.mpr hCore
      rw [hCoreF] at hNone
      simp only [Bool.false_eq_true, ↓reduceIte] at hNone
      let bVars := dedupStr (eff.flatMap normBoolVars)
      let iVars := (dedupStr (eff.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh eff v)))
      have hNone' : (match searchCycle eff d {} bVars iVars with
        | none => none
        | some wit =>
            let nid := match (triggeredNorms eff d wit.toFactEnv).head? with
              | some n => n.normId | none => ""
            some (wit, (⟨nid, nid, .priorityCycle, conflictDetail .priorityCycle⟩ : VerifiedConflict))) = none := hNone
      cases hSC : searchCycle eff d {} bVars iVars with
      | some p => rw [hSC] at hNone'; contradiction
      | none =>
          let env := snapEnvFor eff env0
          have hSnap := searchCycle_none_sound eff d {} bVars iVars hSC env (extends_empty env)
            (fun m hm b hb => Or.inl ((mem_dedupStr b _).mpr (List.mem_flatMap.mpr ⟨m, hm, hb⟩)))
            (fun m hm v hv => Or.inl ⟨cellReps (normsThresh eff v),
              List.mem_map.mpr ⟨v, (mem_dedupStr v _).mpr (List.mem_flatMap.mpr ⟨m, hm, hv⟩), rfl⟩⟩)
            (fun v reps hMem => by
              rcases List.mem_map.mp hMem with ⟨v', _, hEq⟩
              injection hEq with hV hR; subst hV; subst hR
              exact snapInt_mem_cellReps (normsThresh eff v') (env0.ints v') (isStrictlySorted_sortUnique _))
          have hTrigEq : triggeredNorms eff d env = triggeredNorms eff d env0 := by
            unfold triggeredNorms
            refine List.filter_congr (fun m hm => ?_)
            dsimp only [isTriggered]
            rw [show env = snapEnvFor eff env0 from rfl, evalNorm_snapEnvFor eff m hm d env0]
          have hWinEq : winningNorms eff d env = winningNorms eff d env0 := by
            unfold winningNorms; rw [hTrigEq]
          simpa [hTrigEq, hWinEq] using hSnap
  have hOk : (triggeredNorms corpus d env0).isEmpty || !(winningNorms corpus d env0).isEmpty = true := by
    simpa [eff, triggeredNorms_eff_eq, winningNorms_eff_eq] using hOkEff
  unfold findPriorityCycleAt
  cases hT : triggeredNorms corpus d env0 with
  | nil => rfl
  | cons _ _ =>
      cases hW : winningNorms corpus d env0 with
      | nil => simp [hT, hW] at hOk
      | cons _ _ => rfl

theorem proveCorpusConsistent_sound (corpus : List LegalNorm) (d : ValidDate)
    (hCons : isCorpusConsistentDec corpus d = true) :
    CorpusConsistentOn corpus d := by
  intro env0
  unfold isCorpusConsistentDec proveCorpusConsistent at hCons
  dsimp only at hCons
  let eff := corpus.filter (fun n => isActEffectiveOn n.actMeta d)
  cases hFind : eff.findSome? (fun n1 => eff.findSome? (fun n2 => checkPairWithDefeaters eff d n1 n2)) with
  | some res => simp [eff, hFind] at hCons
  | none =>
      cases hCyc : checkCycleDefeat eff d with
      | some res => simp [eff, hFind, hCyc] at hCons
      | none =>
          have hCycEmpty : findPriorityCycleAt corpus d env0 = [] := checkCycleDefeat_none_sound corpus d hCyc env0
          unfold findConflictsAt
          rw [hCycEmpty, List.append_nil]
          cases hConf : findPairConflictsAt corpus d env0 with
          | nil => rfl
          | cons c cs =>
              have hMemC : c ∈ findPairConflictsAt corpus d env0 := by simp [hConf]
              unfold findPairConflictsAt at hMemC
              rw [List.mem_flatMap] at hMemC
              rcases hMemC with ⟨n1, hn1Win, hc2⟩
              rw [List.mem_filterMap] at hc2
              rcases hc2 with ⟨n2, hn2Win, hCheck⟩
              unfold winningNorms at hn1Win hn2Win
              rw [List.mem_filter] at hn1Win hn2Win
              rcases hn1Win with ⟨hn1Trig, hn1NotDef⟩
              rcases hn2Win with ⟨hn2Trig, hn2NotDef⟩
              have hn1Trig' := hn1Trig
              have hn2Trig' := hn2Trig
              unfold triggeredNorms at hn1Trig hn2Trig
              rw [List.mem_filter] at hn1Trig hn2Trig
              rcases hn1Trig with ⟨hn1Corp, hTrig1⟩
              rcases hn2Trig with ⟨hn2Corp, hTrig2⟩
              have hEff1 : isActEffectiveOn n1.actMeta d = true := isTriggered_implies_effective n1 d env0 hTrig1
              have hEff2 : isActEffectiveOn n2.actMeta d = true := isTriggered_implies_effective n2 d env0 hTrig2
              have hn1Eff : n1 ∈ eff := List.mem_filter.mpr ⟨hn1Corp, hEff1⟩
              have hn2Eff : n2 ∈ eff := List.mem_filter.mpr ⟨hn2Corp, hEff2⟩
              unfold checkPairConflict at hCheck
              by_cases hOrd : (decide (n1.normId < n2.normId) || (n1.normId == n2.normId)) = true
              · simp only [hOrd, ↓reduceIte] at hCheck
                cases hEffConf : effectsConflict n1.effect n2.effect with
                | none => simp [hEffConf] at hCheck
                | some k =>
                    have hNotDef12 : isDefeatedBy d n1 n2 = false := by
                      cases hB : isDefeatedBy d n1 n2
                      · rfl
                      · have hAny : (triggeredNorms corpus d env0).any (fun other => isDefeatedBy d n1 other) = true :=
                          List.any_eq_true.mpr ⟨n2, hn2Trig', hB⟩
                        simp [hAny] at hn1NotDef
                    have hNotDef21 : isDefeatedBy d n2 n1 = false := by
                      cases hB : isDefeatedBy d n2 n1
                      · rfl
                      · have hAny : (triggeredNorms corpus d env0).any (fun other => isDefeatedBy d n2 other) = true :=
                          List.any_eq_true.mpr ⟨n1, hn1Trig', hB⟩
                        simp [hAny] at hn2NotDef
                    have hRowNone := findSome_none_of_mem eff _ hFind n1 hn1Eff
                    have hPairNone := findSome_none_of_mem eff _ hRowNone n2 hn2Eff
                    unfold checkPairWithDefeaters at hPairNone
                    simp only [hOrd, ↓reduceIte, hEffConf, hNotDef12, hNotDef21, Bool.or_self, Bool.false_eq_true] at hPairNone
                    let defeaters := eff.filter (fun m => isDefeatedBy d n1 m || isDefeatedBy d n2 m)
                    let rel := n1 :: n2 :: defeaters
                    let bVars := dedupStr (rel.flatMap normBoolVars)
                    let iVars := (dedupStr (rel.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh rel v)))
                    have hPairNone' :
                        (match searchPair d n1 n2 defeaters {} bVars iVars with
                         | none => none
                         | some wit => some (wit, VerifiedConflict.mk n1.normId n2.normId k (conflictDetail k))) = none :=
                      hPairNone
                    cases hSP : searchPair d n1 n2 defeaters {} bVars iVars with
                    | some wit => simp [hSP] at hPairNone'
                    | none =>
                        let env := snapEnvFor rel env0
                        have hn1Rel : n1 ∈ rel := List.mem_cons_self
                        have hn2Rel : n2 ∈ rel := List.mem_cons_of_mem n1 List.mem_cons_self
                        have hDefRel : ∀ m ∈ defeaters, m ∈ rel :=
                          fun m hm => List.mem_cons_of_mem n1 (List.mem_cons_of_mem n2 hm)
                        have hBCov : ∀ m ∈ rel, ∀ b ∈ normBoolVars m,
                            b ∈ bVars ∨ (({} : PartialEnv).lookupBool b).isSome = true := by
                          intro m hm b hb
                          exact Or.inl ((mem_dedupStr b _).mpr (List.mem_flatMap.mpr ⟨m, hm, hb⟩))
                        have hICov : ∀ m ∈ rel, ∀ v ∈ normIntVars m,
                            (∃ reps, (v, reps) ∈ iVars) ∨ (({} : PartialEnv).lookupInt v).isSome = true := by
                          intro m hm v hv
                          refine Or.inl ⟨cellReps (normsThresh rel v),
                            List.mem_map.mpr ⟨v, (mem_dedupStr v _).mpr (List.mem_flatMap.mpr ⟨m, hm, hv⟩), rfl⟩⟩
                        have hDom : ∀ v reps, (v, reps) ∈ iVars → env.ints v ∈ reps := by
                          intro v reps hMem
                          rcases List.mem_map.mp hMem with ⟨v', _, hEq⟩
                          injection hEq with hVeq hReq
                          subst hVeq; subst hReq
                          exact snapInt_mem_cellReps (normsThresh rel v') (env0.ints v') (isStrictlySorted_sortUnique _)
                        have hFalse := searchPair_none_sound d n1 n2 defeaters rel hn1Rel hn2Rel hDefRel
                          {} bVars iVars hSP env (extends_empty env) hBCov hICov hDom
                        have hT1 : isTriggered n1 d env = true := by
                          have hS := evalNorm_snapEnvFor rel n1 hn1Rel d env0
                          simpa [isTriggered, env, hS] using hTrig1
                        have hT2 : isTriggered n2 d env = true := by
                          have hS := evalNorm_snapEnvFor rel n2 hn2Rel d env0
                          simpa [isTriggered, env, hS] using hTrig2
                        have hNoDef : defeaters.any (fun m => isTriggered m d env) = false := by
                          cases hAny : defeaters.any (fun m => isTriggered m d env) with
                          | false => rfl
                          | true =>
                              rw [List.any_eq_true] at hAny
                              rcases hAny with ⟨m, hmDef, hmTrig⟩
                              have hmRel := hDefRel m hmDef
                              have hS := evalNorm_snapEnvFor rel m hmRel d env0
                              have hmTrig0 : isTriggered m d env0 = true := by
                                simpa [isTriggered, env, hS] using hmTrig
                              rw [List.mem_filter] at hmDef
                              rcases hmDef with ⟨hmEff, hmIsDef⟩
                              have hmCorp : m ∈ corpus := (List.mem_filter.mp hmEff).1
                              have hmInT : m ∈ triggeredNorms corpus d env0 :=
                                List.mem_filter.mpr ⟨hmCorp, hmTrig0⟩
                              rw [Bool.or_eq_true] at hmIsDef
                              rcases hmIsDef with hD1 | hD2
                              · have hAny1 : (triggeredNorms corpus d env0).any (fun other => isDefeatedBy d n1 other) = true :=
                                  List.any_eq_true.mpr ⟨m, hmInT, hD1⟩
                                simp [hAny1] at hn1NotDef
                              · have hAny2 : (triggeredNorms corpus d env0).any (fun other => isDefeatedBy d n2 other) = true :=
                                  List.any_eq_true.mpr ⟨m, hmInT, hD2⟩
                                simp [hAny2] at hn2NotDef
                        simp [hT1, hT2, hNoDef] at hFalse
              · simp [hOrd] at hCheck

theorem proveCorpusConsistent_witness_refutes
    (corpus : List LegalNorm) (d : ValidDate) (wit : PartialEnv) (c : VerifiedConflict)
    (hConf : proveCorpusConsistent corpus d = .conflict wit c) :
    ¬ CorpusConsistentOn corpus d := by
  unfold proveCorpusConsistent at hConf
  dsimp only at hConf
  let eff := corpus.filter (fun n => isActEffectiveOn n.actMeta d)
  cases hFind : eff.findSome? (fun n1 => eff.findSome? (fun n2 => checkPairWithDefeaters eff d n1 n2)) with
  | none =>
      rw [hFind] at hConf
      dsimp only at hConf
      cases hCyc : checkCycleDefeat eff d with
      | none => rw [hCyc] at hConf; contradiction
      | some res =>
          rw [hCyc] at hConf
          rcases res with ⟨w', c'⟩
          injection hConf with hw hc
          subst w'; subst c'
          unfold checkCycleDefeat at hCyc
          dsimp only at hCyc
          by_cases hCore : (defeatCore d eff.length eff).isEmpty = true
          · rw [hCore] at hCyc; simp at hCyc
          · have hCoreF : (defeatCore d eff.length eff).isEmpty = false := Bool.eq_false_iff.mpr hCore
            rw [hCoreF] at hCyc
            simp only [Bool.false_eq_true, ↓reduceIte] at hCyc
            let bVars := dedupStr (eff.flatMap normBoolVars)
            let iVars := (dedupStr (eff.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh eff v)))
            have hCyc' : (match searchCycle eff d {} bVars iVars with
              | none => none
              | some wit =>
                  let nid := match (triggeredNorms eff d wit.toFactEnv).head? with
                    | some n => n.normId | none => ""
                  some (wit, (⟨nid, nid, .priorityCycle, conflictDetail .priorityCycle⟩ : VerifiedConflict))) = some (wit, c) := hCyc
            cases hSC : searchCycle eff d {} bVars iVars with
            | none => rw [hSC] at hCyc'; contradiction
            | some w2 =>
                rw [hSC] at hCyc'
                simp only [Option.some.injEq, Prod.mk.injEq] at hCyc'
                have hW2 : w2 = wit := hCyc'.1
                subst hW2
                have ⟨hTrigEff, hWinsEff⟩ := searchCycle_some_sound eff d {} w2 bVars iVars hSC
                have hTrigCorp : (triggeredNorms corpus d w2.toFactEnv).isEmpty = false := by
                  simpa [eff, triggeredNorms_eff_eq] using hTrigEff
                have hWinsCorp : winningNorms corpus d w2.toFactEnv = [] := by
                  simpa [eff, winningNorms_eff_eq] using List.isEmpty_iff.mp hWinsEff
                exact priorityCycle_refutes_consistency corpus d w2.toFactEnv hTrigCorp hWinsCorp
  | some res =>
      simp only [eff, hFind] at hConf
      rcases res with ⟨w', c'⟩
      injection hConf with hw hc
      dsimp only at hw hc
      subst w'; subst c'
      rcases findSome_some_exists eff _ (wit, c) hFind with ⟨n1, hn1Eff, hRow⟩
      rcases findSome_some_exists eff _ (wit, c) hRow with ⟨n2, hn2Eff, hPair⟩
      unfold checkPairWithDefeaters at hPair
      by_cases hOrd : (decide (n1.normId < n2.normId) || (n1.normId == n2.normId)) = true
      · simp only [hOrd, ↓reduceIte] at hPair
        cases hEffC : effectsConflict n1.effect n2.effect with
        | none => simp [hEffC] at hPair
        | some k =>
            simp only [hEffC] at hPair
            by_cases hSelfDef : (isDefeatedBy d n1 n2 || isDefeatedBy d n2 n1) = true
            · simp [hSelfDef] at hPair
            · have hSelfFalse : (isDefeatedBy d n1 n2 || isDefeatedBy d n2 n1) = false :=
                Bool.eq_false_iff.mpr hSelfDef
              simp only [hSelfFalse, Bool.false_eq_true, ↓reduceIte] at hPair
              let defeaters := eff.filter (fun m => isDefeatedBy d n1 m || isDefeatedBy d n2 m)
              let rel := n1 :: n2 :: defeaters
              let bVars := dedupStr (rel.flatMap normBoolVars)
              let iVars := (dedupStr (rel.flatMap normIntVars)).map (fun v => (v, cellReps (normsThresh rel v)))
              have hPair' :
                  (match searchPair d n1 n2 defeaters {} bVars iVars with
                   | none => none
                   | some wit => some (wit, VerifiedConflict.mk n1.normId n2.normId k (conflictDetail k))) =
                  some (wit, c) := hPair
              cases hSP : searchPair d n1 n2 defeaters {} bVars iVars with
              | none => simp [hSP] at hPair'
              | some w2 =>
                  simp only [hSP, Option.some.injEq] at hPair'
                  have hW2 : w2 = wit := (Prod.ext_iff.mp hPair').1
                  have hCeq : (⟨n1.normId, n2.normId, k, conflictDetail k⟩ : VerifiedConflict) = c :=
                    (Prod.ext_iff.mp hPair').2
                  subst w2; subst hCeq
                  have ⟨hT1, hT2, hNoDef⟩ := searchPair_some_sound d n1 n2 defeaters {} wit bVars iVars hSP
                  have hn1Corp : n1 ∈ corpus := (List.mem_filter.mp hn1Eff).1
                  have hn2Corp : n2 ∈ corpus := (List.mem_filter.mp hn2Eff).1
                  have hn1Win : n1 ∈ winningNorms corpus d wit.toFactEnv := by
                    unfold winningNorms
                    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hn1Corp, hT1⟩, ?_⟩
                    cases hAny : (triggeredNorms corpus d wit.toFactEnv).any (fun other => isDefeatedBy d n1 other) with
                    | false => rfl
                    | true =>
                        rw [List.any_eq_true] at hAny
                        rcases hAny with ⟨m, hmTrig, hDef⟩
                        have hmFilt := List.mem_filter.mp hmTrig
                        have hmEff : m ∈ eff :=
                          List.mem_filter.mpr ⟨hmFilt.1, isTriggered_implies_effective m d wit.toFactEnv hmFilt.2⟩
                        have hmDef : m ∈ defeaters :=
                          List.mem_filter.mpr ⟨hmEff, by simp [hDef]⟩
                        have hAnyDef : defeaters.any (fun k => isTriggered k d wit.toFactEnv) = true :=
                          List.any_eq_true.mpr ⟨m, hmDef, hmFilt.2⟩
                        simp [hAnyDef] at hNoDef
                  have hn2Win : n2 ∈ winningNorms corpus d wit.toFactEnv := by
                    unfold winningNorms
                    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hn2Corp, hT2⟩, ?_⟩
                    cases hAny : (triggeredNorms corpus d wit.toFactEnv).any (fun other => isDefeatedBy d n2 other) with
                    | false => rfl
                    | true =>
                        rw [List.any_eq_true] at hAny
                        rcases hAny with ⟨m, hmTrig, hDef⟩
                        have hmFilt := List.mem_filter.mp hmTrig
                        have hmEff : m ∈ eff :=
                          List.mem_filter.mpr ⟨hmFilt.1, isTriggered_implies_effective m d wit.toFactEnv hmFilt.2⟩
                        have hmDef : m ∈ defeaters :=
                          List.mem_filter.mpr ⟨hmEff, by simp [hDef]⟩
                        have hAnyDef : defeaters.any (fun k => isTriggered k d wit.toFactEnv) = true :=
                          List.any_eq_true.mpr ⟨m, hmDef, hmFilt.2⟩
                        simp [hAnyDef] at hNoDef
                  have hMemPair : VerifiedConflict.mk n1.normId n2.normId k (conflictDetail k) ∈
                      findPairConflictsAt corpus d wit.toFactEnv := by
                    unfold findPairConflictsAt
                    rw [List.mem_flatMap]
                    refine ⟨n1, hn1Win, ?_⟩
                    rw [List.mem_filterMap]
                    refine ⟨n2, hn2Win, ?_⟩
                    simp [checkPairConflict, hOrd, hEffC]
                  have hMemFind : VerifiedConflict.mk n1.normId n2.normId k (conflictDetail k) ∈
                      findConflictsAt corpus d wit.toFactEnv :=
                    List.mem_append.mpr (Or.inl hMemPair)
                  intro hCons
                  have hEmpty := hCons wit.toFactEnv
                  simp [hEmpty] at hMemFind
      · simp [hOrd] at hPair

end RFLaw.NormLogic