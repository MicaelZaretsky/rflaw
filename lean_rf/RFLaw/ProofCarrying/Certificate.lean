import RFLaw.NormLogic.Consistency
import RFLaw.NormLogic.DSL

namespace RFLaw.ProofCarrying
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.NormLogic
open RFLaw.NormLogic.DSL

/-!
# Proof-Carrying Legal Decisions (Карри–Ховард для правоприменительных решений)

Каждое юридическое решение сопровождается компактным индуктивным деревом
доказательства (`LegalProofCert`) и проверяется крошечным доверенным ядром
`verifyCert` без обращений к внешнему SMT-солверу.
-/

/-- Индуктивное дерево вывода истинности или ложности формулы предпосылки/исключения. -/
inductive FormulaProof where
  | ttTrue
  | ffFalse
  | bVarTrue (name : String)
  | bVarFalse (name : String)
  | intCmpTrue (var : String) (op : CmpOp) (rhs : Int)
  | intCmpFalse (var : String) (op : CmpOp) (rhs : Int)
  | notTrue (sub : FormulaProof)
  | notFalse (sub : FormulaProof)
  | andTrue (left right : FormulaProof)
  | andFalseLeft (left : FormulaProof)
  | andFalseRight (right : FormulaProof)
  | orTrueLeft (left : FormulaProof)
  | orTrueRight (right : FormulaProof)
  | orFalse (left right : FormulaProof)
  deriving Repr, DecidableEq

/-- Явно переданная среда фактов (различает отсутствующий факт от `false` и `0`). -/
structure ExplicitEnv where
  bools : List (String × Bool)
  ints  : List (String × Int)
  deriving Repr, DecidableEq

def ExplicitEnv.toFactEnv (e : ExplicitEnv) : FactEnv :=
  FactEnv.ofLists e.bools e.ints

def ExplicitEnv.lookupBool? (e : ExplicitEnv) (k : String) : Option Bool :=
  (e.bools.find? (fun p => p.1 == k)).map (·.2)

def ExplicitEnv.lookupInt? (e : ExplicitEnv) (k : String) : Option Int :=
  (e.ints.find? (fun p => p.1 == k)).map (·.2)

private theorem lookupBool_some_toFactEnv (e : ExplicitEnv) (k : String) (b : Bool)
    (h : e.lookupBool? k = some b) : e.toFactEnv.bools k = b := by
  unfold ExplicitEnv.lookupBool? at h
  unfold ExplicitEnv.toFactEnv FactEnv.ofLists
  cases hf : e.bools.find? (fun p => p.1 == k) with
  | none => simp [hf] at h
  | some p => simp only [hf, Option.map_some, Option.some.injEq] at h ⊢; exact h

private theorem lookupInt_some_toFactEnv (e : ExplicitEnv) (k : String) (x : Int)
    (h : e.lookupInt? k = some x) : e.toFactEnv.ints k = x := by
  unfold ExplicitEnv.lookupInt? at h
  unfold ExplicitEnv.toFactEnv FactEnv.ofLists
  cases hf : e.ints.find? (fun p => p.1 == k) with
  | none => simp [hf] at h
  | some p => simp only [hf, Option.map_some, Option.some.injEq] at h ⊢; exact h

mutual
def checkFormulaTrue (env : ExplicitEnv) (f : Formula) (p : FormulaProof) : Bool :=
  match f, p with
  | .tt, .ttTrue => true
  | .bVar n, .bVarTrue n' => (n == n') && (env.lookupBool? n == some true)
  | .intCmp v op rhs, .intCmpTrue v' op' rhs' =>
      match env.lookupInt? v with
      | some x => (v == v') && (op == op') && (rhs == rhs') && evalCmp x op rhs
      | none   => false
  | .not subF, .notTrue subP => checkFormulaFalse env subF subP
  | .and f1 f2, .andTrue p1 p2 => checkFormulaTrue env f1 p1 && checkFormulaTrue env f2 p2
  | .or f1 _, .orTrueLeft p1 => checkFormulaTrue env f1 p1
  | .or _ f2, .orTrueRight p2 => checkFormulaTrue env f2 p2
  | _, _ => false

def checkFormulaFalse (env : ExplicitEnv) (f : Formula) (p : FormulaProof) : Bool :=
  match f, p with
  | .ff, .ffFalse => true
  | .bVar n, .bVarFalse n' => (n == n') && (env.lookupBool? n == some false)
  | .intCmp v op rhs, .intCmpFalse v' op' rhs' =>
      match env.lookupInt? v with
      | some x => (v == v') && (op == op') && (rhs == rhs') && !(evalCmp x op rhs)
      | none   => false
  | .not subF, .notFalse subP => checkFormulaTrue env subF subP
  | .and f1 _, .andFalseLeft p1 => checkFormulaFalse env f1 p1
  | .and _ f2, .andFalseRight p2 => checkFormulaFalse env f2 p2
  | .or f1 f2, .orFalse p1 p2 => checkFormulaFalse env f1 p1 && checkFormulaFalse env f2 p2
  | _, _ => false
end

theorem checkFormula_sound (p : FormulaProof) :
    (∀ env f, checkFormulaTrue env f p = true → evalFormula env.toFactEnv f = .isTrue) ∧
    (∀ env f, checkFormulaFalse env f p = true → evalFormula env.toFactEnv f = .isFalse) := by
  induction p with
  | ttTrue =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> first | contradiction | rfl
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | ffFalse =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> first | contradiction | rfl
  | bVarTrue n' =>
      constructor
      · intro env f h
        cases f with
        | bVar n =>
            simp only [checkFormulaTrue, Bool.and_eq_true, beq_iff_eq] at h
            have hb := lookupBool_some_toFactEnv env n true h.2
            simp [evalFormula, hb]
        | _ => simp only [checkFormulaTrue] at h; contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | bVarFalse n' =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f with
        | bVar n =>
            simp only [checkFormulaFalse, Bool.and_eq_true, beq_iff_eq] at h
            have hb := lookupBool_some_toFactEnv env n false h.2
            simp [evalFormula, hb]
        | _ => simp only [checkFormulaFalse] at h; contradiction
  | intCmpTrue v' op' rhs' =>
      constructor
      · intro env f h
        cases f with
        | intCmp v op rhs =>
            simp only [checkFormulaTrue] at h
            cases hL : env.lookupInt? v with
            | none => simp [hL] at h
            | some x =>
                simp only [hL, Bool.and_eq_true] at h
                have hx := lookupInt_some_toFactEnv env v x hL
                simp [evalFormula, hx, h.2]
        | _ => simp only [checkFormulaTrue] at h; contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | intCmpFalse v' op' rhs' =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f with
        | intCmp v op rhs =>
            simp only [checkFormulaFalse] at h
            cases hL : env.lookupInt? v with
            | none => simp [hL] at h
            | some x =>
                simp only [hL, Bool.and_eq_true, Bool.not_eq_true'] at h
                have hx := lookupInt_some_toFactEnv env v x hL
                simp [evalFormula, hx, h.2]
        | _ => simp only [checkFormulaFalse] at h; contradiction
  | notTrue sub ih =>
      constructor
      · intro env f h
        cases f with
        | not subF =>
            simp only [checkFormulaTrue] at h
            have hF := ih.2 env subF h
            simp [evalFormula, hF, TriVal.not]
        | _ => simp only [checkFormulaTrue] at h; contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | notFalse sub ih =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f with
        | not subF =>
            simp only [checkFormulaFalse] at h
            have hT := ih.1 env subF h
            simp [evalFormula, hT, TriVal.not]
        | _ => simp only [checkFormulaFalse] at h; contradiction
  | andTrue l r ihl ihr =>
      constructor
      · intro env f h
        cases f with
        | and f1 f2 =>
            simp only [checkFormulaTrue, Bool.and_eq_true] at h
            have h1 := ihl.1 env f1 h.1
            have h2 := ihr.1 env f2 h.2
            simp [evalFormula, h1, h2, TriVal.and]
        | _ => simp only [checkFormulaTrue] at h; contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | andFalseLeft l ihl =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f with
        | and f1 f2 =>
            simp only [checkFormulaFalse] at h
            have h1 := ihl.2 env f1 h
            simp only [evalFormula, h1]
            cases evalFormula env.toFactEnv f2 <;> rfl
        | _ => simp only [checkFormulaFalse] at h; contradiction
  | andFalseRight r ihr =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f with
        | and f1 f2 =>
            simp only [checkFormulaFalse] at h
            have h2 := ihr.2 env f2 h
            simp only [evalFormula, h2]
            cases evalFormula env.toFactEnv f1 <;> rfl
        | _ => simp only [checkFormulaFalse] at h; contradiction
  | orTrueLeft l ihl =>
      constructor
      · intro env f h
        cases f with
        | or f1 f2 =>
            simp only [checkFormulaTrue] at h
            have h1 := ihl.1 env f1 h
            simp only [evalFormula, h1]
            cases evalFormula env.toFactEnv f2 <;> rfl
        | _ => simp only [checkFormulaTrue] at h; contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | orTrueRight r ihr =>
      constructor
      · intro env f h
        cases f with
        | or f1 f2 =>
            simp only [checkFormulaTrue] at h
            have h2 := ihr.1 env f2 h
            simp only [evalFormula, h2]
            cases evalFormula env.toFactEnv f1 <;> rfl
        | _ => simp only [checkFormulaTrue] at h; contradiction
      · intro env f h
        cases f <;> simp only [checkFormulaFalse] at h <;> contradiction
  | orFalse l r ihl ihr =>
      constructor
      · intro env f h
        cases f <;> simp only [checkFormulaTrue] at h <;> contradiction
      · intro env f h
        cases f with
        | or f1 f2 =>
            simp only [checkFormulaFalse, Bool.and_eq_true] at h
            have h1 := ihl.2 env f1 h.1
            have h2 := ihr.2 env f2 h.2
            simp [evalFormula, h1, h2, TriVal.or]
        | _ => simp only [checkFormulaFalse] at h; contradiction

/-- Звучность проверки истинности формулы (требует явного присутствия фактов). -/
theorem checkFormulaTrue_sound (env : ExplicitEnv) (f : Formula) (p : FormulaProof)
    (h : checkFormulaTrue env f p = true) :
    evalFormula env.toFactEnv f = .isTrue :=
  (checkFormula_sound p).1 env f h

/-- Звучность проверки ложности формулы (требует явного присутствия фактов). -/
theorem checkFormulaFalse_sound (env : ExplicitEnv) (f : Formula) (p : FormulaProof)
    (h : checkFormulaFalse env f p = true) :
    evalFormula env.toFactEnv f = .isFalse :=
  (checkFormula_sound p).2 env f h

/-- Проверка списка опровержений для всех исключений нормы. -/
def checkAllExcsFalse (env : ExplicitEnv) : List Formula → List FormulaProof → Bool
  | [], [] => true
  | e :: es, p :: ps => checkFormulaFalse env e p && checkAllExcsFalse env es ps
  | _, _ => false

theorem checkAllExcsFalse_sound (env : ExplicitEnv) (es : List Formula) (ps : List FormulaProof)
    (h : checkAllExcsFalse env es ps = true) :
    evalDisj env.toFactEnv es = .isFalse := by
  induction es generalizing ps with
  | nil => rfl
  | cons e rest ih =>
      cases ps with
      | nil => simp [checkAllExcsFalse] at h
      | cons p prest =>
          simp only [checkAllExcsFalse, Bool.and_eq_true] at h
          have he := checkFormulaFalse_sound env e p h.1
          have hrest := ih prest h.2
          simp [evalDisj, he, hrest, TriVal.or]

/-- Основание, по которому любая другая норма корпуса не конфликтует с победителем
    и не отменяет его: не конкурирует по эффекту, строго преодолена победителем,
    не действует на дату либо опровергнута явными фактами. -/
inductive DefeaterReason where
  | notCompeting
  | defeatedByWinner
  | notEffective
  | premiseFalse (proof : FormulaProof)
  | exceptionHolds (excIdx : Nat) (proof : FormulaProof)
  deriving Repr, DecidableEq

structure DefeaterRefutation where
  otherId : String
  reason  : DefeaterReason
  deriving Repr, DecidableEq

def checkDefeaterReason (d : ValidDate) (env : ExplicitEnv) (winner other : LegalNorm) :
    DefeaterReason → Bool
  | .notCompeting => (effectsConflict winner.effect other.effect).isNone
  | .defeatedByWinner => isDefeatedBy d other winner && !(isDefeatedBy d winner other)
  | .notEffective => !(isActEffectiveOn other.actMeta d)
  | .premiseFalse pf => checkFormulaFalse env other.premise pf
  | .exceptionHolds idx pf =>
      match other.exceptions[idx]? with
      | some e => checkFormulaTrue env e pf
      | none   => false

private theorem mem_of_getElem_some {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → x ∈ xs := by
  intro xs
  induction xs with
  | nil => intro i x h; simp at h
  | cons hd tl ih =>
      intro i x h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact List.mem_cons_self
      | succ k =>
          simp only [List.getElem?_cons_succ] at h
          exact List.mem_cons_of_mem hd (ih k x h)

theorem checkDefeaterReason_sound (d : ValidDate) (env : ExplicitEnv) (winner other : LegalNorm)
    (r : DefeaterReason) (h : checkDefeaterReason d env winner other r = true) :
    isTriggered other d env.toFactEnv = false ∨ isDefeatedBy d winner other = false := by
  cases r with
  | notCompeting =>
      right
      simp only [checkDefeaterReason] at h
      unfold isDefeatedBy
      cases hc : effectsConflict winner.effect other.effect <;> simp [hc] at h ⊢
  | defeatedByWinner =>
      right
      simp only [checkDefeaterReason, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.2
  | notEffective =>
      left
      simp only [checkDefeaterReason, Bool.not_eq_true'] at h
      have hEv := evalNorm_inactive_notEffective other d env.toFactEnv h
      simp [isTriggered, hEv]
  | premiseFalse pf =>
      left
      simp only [checkDefeaterReason] at h
      have hF := checkFormulaFalse_sound env other.premise pf h
      by_cases hEff : isActEffectiveOn other.actMeta d = true
      · have hEv := evalNorm_falsePremise_notTriggered other d env.toFactEnv hEff hF
        simp [isTriggered, hEv]
      · have hOff : isActEffectiveOn other.actMeta d = false := Bool.eq_false_iff.mpr hEff
        have hEv := evalNorm_inactive_notEffective other d env.toFactEnv hOff
        simp [isTriggered, hEv]
  | exceptionHolds idx pf =>
      left
      simp only [checkDefeaterReason] at h
      cases hGet : other.exceptions[idx]? with
      | none => simp [hGet] at h
      | some e =>
          simp only [hGet] at h
          have heMem := mem_of_getElem_some other.exceptions idx e hGet
          have heTrue := checkFormulaTrue_sound env e pf h
          by_cases hEff : isActEffectiveOn other.actMeta d = true
          · cases hPrem : evalFormula env.toFactEnv other.premise with
            | isFalse =>
                have hEv := evalNorm_falsePremise_notTriggered other d env.toFactEnv hEff hPrem
                simp [isTriggered, hEv]
            | openHart cs =>
                have hEv := evalNorm_hartPremise_blocksAuto other d env.toFactEnv cs hEff hPrem
                simp [isTriggered, hEv]
            | isTrue =>
                have hEv := evalNorm_exceptionBlocks other d env.toFactEnv hEff hPrem e heMem heTrue
                simp [isTriggered, hEv]
          · have hOff : isActEffectiveOn other.actMeta d = false := Bool.eq_false_iff.mpr hEff
            have hEv := evalNorm_inactive_notEffective other d env.toFactEnv hOff
            simp [isTriggered, hEv]

private theorem checkDefeaterReason_no_conflict
    (d : ValidDate) (env : ExplicitEnv) (winner other : LegalNorm)
    (r : DefeaterReason) (h : checkDefeaterReason d env winner other r = true)
    (hTrig : isTriggered other d env.toFactEnv = true)
    (hNotDef : isDefeatedBy d other winner = false) :
    effectsConflict winner.effect other.effect = none := by
  cases r with
  | notCompeting =>
      simp only [checkDefeaterReason, Option.isNone_iff_eq_none] at h
      exact h
  | defeatedByWinner =>
      simp only [checkDefeaterReason, Bool.and_eq_true] at h
      rw [h.1] at hNotDef
      contradiction
  | notEffective =>
      have hOff : isActEffectiveOn other.actMeta d = false := by simpa [checkDefeaterReason] using h
      have hEv := evalNorm_inactive_notEffective other d env.toFactEnv hOff
      simp [isTriggered, hEv] at hTrig
  | premiseFalse pf =>
      have hF := checkFormulaFalse_sound env other.premise pf (by simpa [checkDefeaterReason] using h)
      have hEff := isTriggered_implies_effective other d env.toFactEnv hTrig
      have hEv := evalNorm_falsePremise_notTriggered other d env.toFactEnv hEff hF
      simp [isTriggered, hEv] at hTrig
  | exceptionHolds idx pf =>
      simp only [checkDefeaterReason] at h
      cases hGet : other.exceptions[idx]? with
      | none => simp [hGet] at h
      | some e =>
          simp only [hGet] at h
          have heMem := mem_of_getElem_some other.exceptions idx e hGet
          have heTrue := checkFormulaTrue_sound env e pf h
          have hEff := isTriggered_implies_effective other d env.toFactEnv hTrig
          cases hPrem : evalFormula env.toFactEnv other.premise with
          | isFalse =>
              have hEv := evalNorm_falsePremise_notTriggered other d env.toFactEnv hEff hPrem
              simp [isTriggered, hEv] at hTrig
          | openHart cs =>
              have hEv := evalNorm_hartPremise_blocksAuto other d env.toFactEnv cs hEff hPrem
              simp [isTriggered, hEv] at hTrig
          | isTrue =>
              have hEv := evalNorm_exceptionBlocks other d env.toFactEnv hEff hPrem e heMem heTrue
              simp [isTriggered, hEv] at hTrig

def checkDefeaterRefutation (d : ValidDate) (env : ExplicitEnv) (winner : LegalNorm) :
    List LegalNorm → List DefeaterRefutation → Bool
  | [], [] => true
  | other :: rest, r :: rs =>
      (other.normId == r.otherId) &&
      checkDefeaterReason d env winner other r.reason &&
      checkDefeaterRefutation d env winner rest rs
  | _, _ => false

/-- Звучность опровержения всех потенциальных контр-норм (defeaters) в корпусе. -/
theorem checkDefeaterRefutation_sound (d : ValidDate) (env : ExplicitEnv) (winner : LegalNorm)
    (corpus : List LegalNorm) (refs : List DefeaterRefutation)
    (h : checkDefeaterRefutation d env winner corpus refs = true) :
    (triggeredNorms corpus d env.toFactEnv).any (fun other => isDefeatedBy d winner other) = false := by
  induction corpus generalizing refs with
  | nil => rfl
  | cons other rest ih =>
      cases refs with
      | nil => simp [checkDefeaterRefutation] at h
      | cons r rs =>
          simp only [checkDefeaterRefutation, Bool.and_eq_true] at h
          have hReason := checkDefeaterReason_sound d env winner other r.reason h.1.2
          have hRest := ih rs h.2
          unfold triggeredNorms
          by_cases hTrig : isTriggered other d env.toFactEnv = true
          · simp only [List.filter_cons, hTrig, ↓reduceIte, List.any_cons]
            rcases hReason with hFalse | hNoDef
            · simp [hTrig] at hFalse
            · rw [hNoDef]
              simpa [triggeredNorms] using hRest
          · have hTrigF : isTriggered other d env.toFactEnv = false := Bool.eq_false_iff.mpr hTrig
            simp only [List.filter_cons, hTrigF, Bool.false_eq_true, ↓reduceIte]
            simpa [triggeredNorms] using hRest

private theorem checkDefeaterRefutation_all_no_conflict
    (d : ValidDate) (env : ExplicitEnv) (winner other : LegalNorm)
    (corpus : List LegalNorm) (refs : List DefeaterRefutation)
    (h : checkDefeaterRefutation d env winner corpus refs = true)
    (hMem : other ∈ corpus)
    (hTrig : isTriggered other d env.toFactEnv = true)
    (hNotDef : isDefeatedBy d other winner = false) :
    effectsConflict winner.effect other.effect = none := by
  induction corpus generalizing refs with
  | nil => contradiction
  | cons hd tl ih =>
      cases refs with
      | nil => simp [checkDefeaterRefutation] at h
      | cons r rs =>
          simp only [checkDefeaterRefutation, Bool.and_eq_true] at h
          rw [List.mem_cons] at hMem
          rcases hMem with rfl | hInTl
          · exact checkDefeaterReason_no_conflict d env winner other r.reason h.1.2 hTrig hNotDef
          · exact ih rs h.2 hInTl

/-- Самодостаточный доказательный сертификат правоприменительного решения. -/
structure LegalProofCert where
  winnerId       : String
  date           : ValidDate
  factBools      : List (String × Bool)
  factInts       : List (String × Int)
  winnerIdx      : Nat
  premiseProof   : FormulaProof
  excRefutes     : List FormulaProof
  defeatRefutes  : List DefeaterRefutation
  declaredEffect : DeonticEffect

/-- Крошечный доверенный чекер сертификата: проверяет индекс, темпоральное действие,
    дерево истинности гипотезы по явным фактам, ложность всех исключений и отсутствие
    равноприоритетных конфликтующих победителей. -/
def verifyCert (corpus : List LegalNorm) (cert : LegalProofCert) : Bool :=
  match corpus[cert.winnerIdx]? with
  | none => false
  | some winner =>
      let env : ExplicitEnv := ⟨cert.factBools, cert.factInts⟩
      (winner.normId == cert.winnerId) &&
      (winner.effect == cert.declaredEffect) &&
      isActEffectiveOn winner.actMeta cert.date &&
      checkFormulaTrue env winner.premise cert.premiseProof &&
      checkAllExcsFalse env winner.exceptions cert.excRefutes &&
      checkDefeaterRefutation cert.date env winner corpus cert.defeatRefutes

/-- Главная теорема Proof-Carrying Legal Decisions:
    всякий сертификат, принятый `verifyCert`, гарантирует существование реальной
    победившей нормы в `winningNorms corpus cert.date env` с тем же `normId` и `effect`. -/
theorem verifyCert_sound (corpus : List LegalNorm) (cert : LegalProofCert)
    (hOk : verifyCert corpus cert = true) :
    ∃ winner ∈ winningNorms corpus cert.date (FactEnv.ofLists cert.factBools cert.factInts),
      winner.normId = cert.winnerId ∧ winner.effect = cert.declaredEffect := by
  unfold verifyCert at hOk
  cases hGet : corpus[cert.winnerIdx]? with
  | none => simp [hGet] at hOk
  | some winner =>
      simp only [hGet, Bool.and_eq_true] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨hId, hEffEq⟩, hActive⟩, hPrem⟩, hExcs⟩, hDefs⟩
      let env : ExplicitEnv := ⟨cert.factBools, cert.factInts⟩
      have hPremTrue : evalFormula env.toFactEnv winner.premise = .isTrue :=
        checkFormulaTrue_sound env winner.premise cert.premiseProof hPrem
      have hExcsFalse : evalDisj env.toFactEnv winner.exceptions = .isFalse :=
        checkAllExcsFalse_sound env winner.exceptions cert.excRefutes hExcs
      have hEval : evalNorm winner cert.date env.toFactEnv = .triggered winner.effect := by
        simp [evalNorm, hActive, hPremTrue, hExcsFalse]
      have hTrig : isTriggered winner cert.date env.toFactEnv = true := by
        simp [isTriggered, hEval]
      have hNoDef : (triggeredNorms corpus cert.date env.toFactEnv).any
          (fun other => isDefeatedBy cert.date winner other) = false :=
        checkDefeaterRefutation_sound cert.date env winner corpus cert.defeatRefutes hDefs
      have hMemCorpus : winner ∈ corpus := mem_of_getElem_some corpus cert.winnerIdx winner hGet
      have hMemTrig : winner ∈ triggeredNorms corpus cert.date env.toFactEnv := by
        unfold triggeredNorms
        exact List.mem_filter.mpr ⟨hMemCorpus, hTrig⟩
      have hMemWin : winner ∈ winningNorms corpus cert.date env.toFactEnv := by
        unfold winningNorms
        refine List.mem_filter.mpr ⟨hMemTrig, ?_⟩
        simp [hNoDef]
      exact ⟨winner, hMemWin, beq_iff_eq.mp hId, beq_iff_eq.mp hEffEq⟩

/-- Усиленная гарантия непротиворечивости сертификата: при `verifyCert = true` ни одна
    другая норма-победитель в корпусе не конфликтует с выбранным победителем (конфликт 5% и 7%
    при равных приоритетах не может пройти `verifyCert` ни в каком порядке карточек). -/
theorem verifyCert_no_conflicting_winner (corpus : List LegalNorm) (cert : LegalProofCert)
    (hOk : verifyCert corpus cert = true) :
    ∃ winner ∈ winningNorms corpus cert.date (FactEnv.ofLists cert.factBools cert.factInts),
      winner.normId = cert.winnerId ∧ winner.effect = cert.declaredEffect ∧
      ∀ other ∈ winningNorms corpus cert.date (FactEnv.ofLists cert.factBools cert.factInts),
        effectsConflict winner.effect other.effect = none := by
  unfold verifyCert at hOk
  cases hGet : corpus[cert.winnerIdx]? with
  | none => simp [hGet] at hOk
  | some winner =>
      simp only [hGet, Bool.and_eq_true] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨hId, hEffEq⟩, hActive⟩, hPrem⟩, hExcs⟩, hDefs⟩
      let env : ExplicitEnv := ⟨cert.factBools, cert.factInts⟩
      have hPremTrue : evalFormula env.toFactEnv winner.premise = .isTrue :=
        checkFormulaTrue_sound env winner.premise cert.premiseProof hPrem
      have hExcsFalse : evalDisj env.toFactEnv winner.exceptions = .isFalse :=
        checkAllExcsFalse_sound env winner.exceptions cert.excRefutes hExcs
      have hEval : evalNorm winner cert.date env.toFactEnv = .triggered winner.effect := by
        simp [evalNorm, hActive, hPremTrue, hExcsFalse]
      have hTrig : isTriggered winner cert.date env.toFactEnv = true := by
        simp [isTriggered, hEval]
      have hNoDef : (triggeredNorms corpus cert.date env.toFactEnv).any
          (fun other => isDefeatedBy cert.date winner other) = false :=
        checkDefeaterRefutation_sound cert.date env winner corpus cert.defeatRefutes hDefs
      have hMemCorpus : winner ∈ corpus := mem_of_getElem_some corpus cert.winnerIdx winner hGet
      have hMemTrig : winner ∈ triggeredNorms corpus cert.date env.toFactEnv := by
        unfold triggeredNorms
        exact List.mem_filter.mpr ⟨hMemCorpus, hTrig⟩
      have hMemWin : winner ∈ winningNorms corpus cert.date env.toFactEnv := by
        unfold winningNorms
        refine List.mem_filter.mpr ⟨hMemTrig, ?_⟩
        simp [hNoDef]
      refine ⟨winner, hMemWin, beq_iff_eq.mp hId, beq_iff_eq.mp hEffEq, ?_⟩
      intro other hOtherWin
      unfold winningNorms at hOtherWin
      rcases List.mem_filter.mp hOtherWin with ⟨hOtherTrig, hOtherNotDef⟩
      unfold triggeredNorms at hOtherTrig
      rcases List.mem_filter.mp hOtherTrig with ⟨hOtherCorp, hOtherIsTrig⟩
      have hNotDefOtherW : isDefeatedBy cert.date other winner = false := by
        simp only [Bool.not_eq_true', List.any_eq_false] at hOtherNotDef
        exact Bool.eq_false_iff.mpr (hOtherNotDef winner hMemTrig)
      exact checkDefeaterRefutation_all_no_conflict cert.date env winner other corpus
        cert.defeatRefutes hDefs hOtherCorp hOtherIsTrig hNotDefOtherW

/-- Теорема об отклонении фальсификации: подмена даты на дату вне срока действия
    применимой нормы немедленно отвергается `verifyCert`. -/
theorem tampered_date_rejected (corpus : List LegalNorm) (cert : LegalProofCert)
    (winner : LegalNorm)
    (hLookup : corpus[cert.winnerIdx]? = some winner)
    (hInactive : isActEffectiveOn winner.actMeta cert.date = false) :
    verifyCert corpus cert = false := by
  unfold verifyCert
  rw [hLookup]
  simp [hInactive]

/-!
## Недоверенный синтезатор доказательств и генератор судебной мотивировки
-/

mutual
def proveFormulaTrue? (env : ExplicitEnv) : Formula → Option FormulaProof
  | .tt => some .ttTrue
  | .ff => none
  | .bVar n => match env.lookupBool? n with | some true => some (.bVarTrue n) | _ => none
  | .intCmp v op rhs =>
      match env.lookupInt? v with
      | some x => if evalCmp x op rhs then some (.intCmpTrue v op rhs) else none
      | none   => none
  | .hart _ _ => none
  | .not f => (proveFormulaFalse? env f).map .notTrue
  | .and f g =>
      match proveFormulaTrue? env f, proveFormulaTrue? env g with
      | some p1, some p2 => some (.andTrue p1 p2)
      | _, _ => none
  | .or f g =>
      match proveFormulaTrue? env f with
      | some p1 => some (.orTrueLeft p1)
      | none => (proveFormulaTrue? env g).map .orTrueRight

def proveFormulaFalse? (env : ExplicitEnv) : Formula → Option FormulaProof
  | .tt => none
  | .ff => some .ffFalse
  | .bVar n => match env.lookupBool? n with | some false => some (.bVarFalse n) | _ => none
  | .intCmp v op rhs =>
      match env.lookupInt? v with
      | some x => if !(evalCmp x op rhs) then some (.intCmpFalse v op rhs) else none
      | none   => none
  | .hart _ _ => none
  | .not f => (proveFormulaTrue? env f).map .notFalse
  | .and f g =>
      match proveFormulaFalse? env f with
      | some p1 => some (.andFalseLeft p1)
      | none => (proveFormulaFalse? env g).map .andFalseRight
  | .or f g =>
      match proveFormulaFalse? env f, proveFormulaFalse? env g with
      | some p1, some p2 => some (.orFalse p1 p2)
      | _, _ => none
end

private def evalFormulaExplicit (env : ExplicitEnv) : Formula → TriVal
  | .tt => .isTrue
  | .ff => .isFalse
  | .bVar n =>
      match env.lookupBool? n with
      | some true  => .isTrue
      | some false => .isFalse
      | none       => .openHart [s!"MISSING:{n}"]
  | .intCmp v op rhs =>
      match env.lookupInt? v with
      | some x => if evalCmp x op rhs then .isTrue else .isFalse
      | none   => .openHart [s!"MISSING:{v}"]
  | .hart crit _ => .openHart [s!"HART:{crit}"]
  | .not f => (evalFormulaExplicit env f).not
  | .and f g => (evalFormulaExplicit env f).and (evalFormulaExplicit env g)
  | .or f g => (evalFormulaExplicit env f).or (evalFormulaExplicit env g)

private def evalDisjExplicit (env : ExplicitEnv) : List Formula → TriVal
  | [] => .isFalse
  | e :: es => (evalFormulaExplicit env e).or (evalDisjExplicit env es)

private def evalNormExplicit (n : LegalNorm) (d : ValidDate) (env : ExplicitEnv) : NormEvalOutcome :=
  if !isActEffectiveOn n.actMeta d then
    .notEffective
  else
    match evalFormulaExplicit env n.premise with
    | .isFalse     => .premiseNotTriggered
    | .openHart cs => .hartBoundary cs
    | .isTrue =>
        match evalDisjExplicit env n.exceptions with
        | .isTrue      => .blockedByException
        | .openHart cs => .hartBoundary cs
        | .isFalse     => .triggered n.effect

private def splitIssues (cs : List String) : List String × List String :=
  let miss := cs.filterMap fun s => if s.startsWith "MISSING:" then some (s.drop 8) else none
  let harts := cs.filterMap fun s => if s.startsWith "HART:" then some (s.drop 5) else if s.startsWith "MISSING:" then none else some s
  (miss, harts)

private def firstDuplicateNormId? (seen : List String) : List LegalNorm → Option String
  | [] => none
  | n :: rest => if n.normId ∈ seen then some n.normId else firstDuplicateNormId? (n.normId :: seen) rest

private def proveAllExcsFalse? (env : ExplicitEnv) : List Formula → Option (List FormulaProof)
  | [] => some []
  | e :: es => do
      let p ← proveFormulaFalse? env e
      let ps ← proveAllExcsFalse? env es
      return p :: ps

private def proveFirstExcTrue? (env : ExplicitEnv) (idx : Nat) :
    List Formula → Option (Nat × FormulaProof)
  | [] => none
  | e :: es =>
      match proveFormulaTrue? env e with
      | some p => some (idx, p)
      | none   => proveFirstExcTrue? env (idx + 1) es

private def proveDefeaters? (d : ValidDate) (env : ExplicitEnv) (winner : LegalNorm) :
    List LegalNorm → Option (List DefeaterRefutation)
  | [] => some []
  | other :: rest => do
      let reason? : Option DefeaterReason :=
        if (effectsConflict winner.effect other.effect).isNone then
          some .notCompeting
        else if isDefeatedBy d other winner && !(isDefeatedBy d winner other) then
          some .defeatedByWinner
        else if !(isActEffectiveOn other.actMeta d) then
          some .notEffective
        else
          match proveFormulaFalse? env other.premise with
          | some pf => some (.premiseFalse pf)
          | none =>
              match proveFirstExcTrue? env 0 other.exceptions with
              | some (idx, pf) => some (.exceptionHolds idx pf)
              | none => none
      let r ← reason?
      let rs ← proveDefeaters? d env winner rest
      return { otherId := other.normId, reason := r } :: rs

inductive DecisionResult where
  | certified (cert : LegalProofCert)
  | hartEscalation (normIds : List String) (criteria : List String)
  | incompleteFacts (normIds : List String) (missingVars : List String)
  | noApplicableNorm (reason : String)
  | unresolvedConflict (normIds : List String)

private def findIndexedNorm? (corpus : List LegalNorm) (targetId : String) :
    Option (Nat × LegalNorm) :=
  let rec go (i : Nat) : List LegalNorm → Option (Nat × LegalNorm)
    | [] => none
    | n :: ns => if n.normId == targetId then some (i, n) else go (i + 1) ns
  go 0 corpus

private def buildCertFor? (corpus : List LegalNorm) (d : ValidDate)
    (factBools : List (String × Bool)) (factInts : List (String × Int))
    (idx : Nat) (winner : LegalNorm) : Option LegalProofCert := do
  let env : ExplicitEnv := ⟨factBools, factInts⟩
  if !(isActEffectiveOn winner.actMeta d) then none
  else
    let premP ← proveFormulaTrue? env winner.premise
    let excPs ← proveAllExcsFalse? env winner.exceptions
    let defPs ← proveDefeaters? d env winner corpus
    let cert : LegalProofCert := {
      winnerId := winner.normId
      date := d
      factBools := factBools
      factInts := factInts
      winnerIdx := idx
      premiseProof := premP
      excRefutes := excPs
      defeatRefutes := defPs
      declaredEffect := winner.effect
    }
    if verifyCert corpus cert then some cert else none

private def diagnoseCompetingFailure (corpus : List LegalNorm) (d : ValidDate)
    (env : ExplicitEnv) (winner : LegalNorm) : Option DecisionResult :=
  corpus.findSome? fun other =>
    if (effectsConflict winner.effect other.effect).isSome &&
       !(isDefeatedBy d other winner && !(isDefeatedBy d winner other)) &&
       isActEffectiveOn other.actMeta d then
      match evalNormExplicit other d env with
      | .triggered _ =>
          some (.unresolvedConflict [winner.normId, other.normId])
      | .hartBoundary cs =>
          let (miss, harts) := splitIssues cs
          if !harts.isEmpty then some (.hartEscalation [other.normId] harts)
          else if !miss.isEmpty then some (.incompleteFacts [other.normId] miss)
          else none
      | _ => none
    else none

private def tryProduceForCandidate (corpus : List LegalNorm) (d : ValidDate)
    (factBools : List (String × Bool)) (factInts : List (String × Int))
    (idx : Nat) (n : LegalNorm) : DecisionResult :=
  let env : ExplicitEnv := ⟨factBools, factInts⟩
  match evalNormExplicit n d env with
  | .hartBoundary cs =>
      let (miss, harts) := splitIssues cs
      if !harts.isEmpty then .hartEscalation [n.normId] harts
      else .incompleteFacts [n.normId] miss
  | .triggered _ =>
      match buildCertFor? corpus d factBools factInts idx n with
      | some cert => .certified cert
      | none =>
          match diagnoseCompetingFailure corpus d env n with
          | some res => res
          | none => .unresolvedConflict [n.normId]
  | .notEffective => .noApplicableNorm s!"Норма {n.normId} не действует на {d}"
  | .premiseNotTriggered => .noApplicableNorm s!"Гипотеза нормы {n.normId} ложна на заданных фактах"
  | .blockedByException => .noApplicableNorm s!"Норма {n.normId} заблокирована исключением"

def produceDecisionFor (corpus : List LegalNorm) (d : ValidDate)
    (factBools : List (String × Bool)) (factInts : List (String × Int))
    (targetNormId? : Option String := none) : DecisionResult :=
  match firstDuplicateNormId? [] corpus with
  | some dupId => .unresolvedConflict [dupId]
  | none =>
      let env : ExplicitEnv := ⟨factBools, factInts⟩
      match targetNormId? with
      | some tid =>
          match findIndexedNorm? corpus tid with
          | none => .noApplicableNorm s!"Норма {tid} не найдена в корпусе"
          | some (idx, n) => tryProduceForCandidate corpus d factBools factInts idx n
      | none =>
          let fEnv := env.toFactEnv
          let trig := triggeredNorms corpus d fEnv
          let winners := winningNorms corpus d fEnv
          if !trig.isEmpty && winners.isEmpty then
            .unresolvedConflict (trig.map (·.normId))
          else
            match winners.head? with
            | some w =>
                match findIndexedNorm? corpus w.normId with
                | some (idx, _) => tryProduceForCandidate corpus d factBools factInts idx w
                | none => .noApplicableNorm "Внутренняя ошибка индексации победителя"
            | none =>
                let issues := corpus.filterMap fun n =>
                  match evalNormExplicit n d env with
                  | .hartBoundary cs => some (n.normId, cs)
                  | _ => none
                if !issues.isEmpty then
                  let allCs := issues.foldl (fun acc p => acc ++ p.2) []
                  let (miss, harts) := splitIssues allCs
                  if !harts.isEmpty then .hartEscalation (issues.map (·.1)) harts
                  else .incompleteFacts (issues.map (·.1)) miss
                else
                  .noApplicableNorm "Ни одна норма корпуса не применима к указанным фактам и дате"

def produceDecision (corpus : List LegalNorm) (d : ValidDate)
    (factBools : List (String × Bool)) (factInts : List (String × Int)) : DecisionResult :=
  produceDecisionFor corpus d factBools factInts none

def formulaProofSize : FormulaProof → Nat
  | .ttTrue | .ffFalse | .bVarTrue _ | .bVarFalse _ | .intCmpTrue _ _ _ | .intCmpFalse _ _ _ => 1
  | .notTrue p | .notFalse p | .andFalseLeft p | .andFalseRight p | .orTrueLeft p | .orTrueRight p =>
      1 + formulaProofSize p
  | .andTrue l r | .orFalse l r => 1 + formulaProofSize l + formulaProofSize r

def defeaterReasonSize : DefeaterReason → Nat
  | .notCompeting => 1
  | .defeatedByWinner => 1
  | .notEffective => 1
  | .premiseFalse p => 1 + formulaProofSize p
  | .exceptionHolds _ p => 1 + formulaProofSize p

/-- Полное число элементарных шагов вывода внутри сертификата. -/
def certProofSteps (cert : LegalProofCert) : Nat :=
  let excSum := cert.excRefutes.foldl (fun acc p => acc + formulaProofSize p) 0
  let defSum := cert.defeatRefutes.foldl (fun acc r => acc + defeaterReasonSize r.reason) 0
  1 + formulaProofSize cert.premiseProof + excSum + defSum

private def countDefeatersByKind (cert : LegalProofCert) : Nat × Nat × Nat × Nat :=
  cert.defeatRefutes.foldl
    (fun (a, b, c, d) r =>
      match r.reason with
      | .notCompeting | .defeatedByWinner => (a + 1, b, c, d)
      | .notEffective                     => (a, b + 1, c, d)
      | .premiseFalse _                   => (a, b, c + 1, d)
      | .exceptionHolds _ _               => (a, b, c, d + 1))
    (0, 0, 0, 0)

/-- Детерминированная 1-к-1 генерация русской мотивировочной части решения прямо из сертификата. -/
def renderRussianMotivation (corpus : List LegalNorm) (cert : LegalProofCert) : String :=
  match corpus[cert.winnerIdx]? with
  | none => "ОШИБКА: сертификат не соответствует корпусу"
  | some winner =>
      let verified := verifyCert corpus cert
      let steps := certProofSteps cert
      let (cNoDef, cInact, cPremF, cExcT) := countDefeatersByKind cert
      let boolStr := String.intercalate ", " (cert.factBools.map fun p => s!"{p.1}={p.2}")
      let intStr := String.intercalate ", " (cert.factInts.map fun p => s!"{p.1}={p.2}")
      let excClause :=
        if winner.exceptions.isEmpty then "исключения отсутствуют"
        else s!"все {winner.exceptions.length} исключений опровергнуты"
      String.intercalate " | " [
        s!"МОТИВИРОВКА[{if verified then "VERIFIED" else "REJECTED"}]: норма «{winner.normId}» ({winner.actMeta.actId}) применима на {cert.date}",
        s!"Гипотеза ({printFormula winner.premise}) доказана ({formulaProofSize cert.premiseProof} шагов) при фактах [{boolStr}; {intStr}]",
        s!"Исключения: {excClause}",
        s!"Контр-нормы корпуса ({cert.defeatRefutes.length} шт.): не конкурируют/проиграли={cNoDef}, не действуют={cInact}, ложная гипотеза={cPremF}, заблокированы исключением={cExcT}",
        s!"Правовое последствие: {printEffect cert.declaredEffect}",
        s!"Всего проверено шагов вывода: {steps}"
      ]

end RFLaw.ProofCarrying
