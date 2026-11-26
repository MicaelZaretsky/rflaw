/-
  RFLaw.NormLogic.Semantics — Сильная трёхзначная семантика Клини для правовых формул,
  сохраняющая смысл нормализация в NNF и упрощение, а также строгий шлюз оценки нормы
  на дату `ValidDate` с изоляцией открытой текстуры Харта.
-/

import RFLaw.NormLogic.Syntax

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal

inductive TriVal where
  | isTrue
  | isFalse
  | openHart (criteria : List String)
  deriving Repr, DecidableEq

inductive TruthTag where
  | tTrue
  | tFalse
  | tOpen
  deriving Repr, DecidableEq

def TriVal.tag : TriVal → TruthTag
  | .isTrue     => .tTrue
  | .isFalse    => .tFalse
  | .openHart _ => .tOpen

def TruthTag.neg : TruthTag → TruthTag
  | .tTrue  => .tFalse
  | .tFalse => .tTrue
  | .tOpen  => .tOpen

def TruthTag.and : TruthTag → TruthTag → TruthTag
  | .tFalse, _     => .tFalse
  | _, .tFalse     => .tFalse
  | .tTrue, .tTrue => .tTrue
  | _, _           => .tOpen

def TruthTag.or : TruthTag → TruthTag → TruthTag
  | .tTrue, _        => .tTrue
  | _, .tTrue        => .tTrue
  | .tFalse, .tFalse => .tFalse
  | _, _             => .tOpen

theorem TruthTag.neg_neg (a : TruthTag) : a.neg.neg = a := by
  cases a <;> rfl

theorem TruthTag.neg_and (a b : TruthTag) : (a.and b).neg = a.neg.or b.neg := by
  cases a <;> cases b <;> rfl

theorem TruthTag.neg_or (a b : TruthTag) : (a.or b).neg = a.neg.and b.neg := by
  cases a <;> cases b <;> rfl

def TriVal.not : TriVal → TriVal
  | .isTrue      => .isFalse
  | .isFalse     => .isTrue
  | .openHart cs => .openHart cs

def TriVal.and : TriVal → TriVal → TriVal
  | .isFalse, _              => .isFalse
  | _, .isFalse              => .isFalse
  | .isTrue, .isTrue         => .isTrue
  | .openHart c1, .openHart c2 => .openHart (c1 ++ c2)
  | .openHart c1, .isTrue    => .openHart c1
  | .isTrue, .openHart c2    => .openHart c2

def TriVal.or : TriVal → TriVal → TriVal
  | .isTrue, _               => .isTrue
  | _, .isTrue               => .isTrue
  | .isFalse, .isFalse       => .isFalse
  | .openHart c1, .openHart c2 => .openHart (c1 ++ c2)
  | .openHart c1, .isFalse   => .openHart c1
  | .isFalse, .openHart c2   => .openHart c2

theorem TriVal.tag_not (v : TriVal) : v.not.tag = v.tag.neg := by
  cases v <;> rfl

theorem TriVal.tag_and (v1 v2 : TriVal) : (v1.and v2).tag = v1.tag.and v2.tag := by
  cases v1 <;> cases v2 <;> rfl

theorem TriVal.tag_or (v1 v2 : TriVal) : (v1.or v2).tag = v1.tag.or v2.tag := by
  cases v1 <;> cases v2 <;> rfl

def evalFormula (env : FactEnv) : Formula → TriVal
  | .tt              => .isTrue
  | .ff              => .isFalse
  | .bVar name       => if env.bools name then .isTrue else .isFalse
  | .intCmp v op rhs => if evalCmp (env.ints v) op rhs then .isTrue else .isFalse
  | .hart crit _     => .openHart [crit]
  | .not f           => (evalFormula env f).not
  | .and f g         => (evalFormula env f).and (evalFormula env g)
  | .or f g          => (evalFormula env f).or (evalFormula env g)

theorem evalCmp_negate (x : Int) (op : CmpOp) (c : Int) :
    evalCmp x op.negate c = !evalCmp x op c := by
  cases op <;> unfold evalCmp CmpOp.negate
  · by_cases h : x < c
    · have hge : ¬ (x ≥ c) := by omega
      simp [h, hge]
    · have hge : x ≥ c := by omega
      simp [h, hge]
  · by_cases h : x ≤ c
    · have hgt : ¬ (x > c) := by omega
      simp [h, hgt]
    · have hgt : x > c := by omega
      simp [h, hgt]
  · by_cases h : x > c
    · have hle : ¬ (x ≤ c) := by omega
      simp [h, hle]
    · have hle : x ≤ c := by omega
      simp [h, hle]
  · by_cases h : x ≥ c
    · have hlt : ¬ (x < c) := by omega
      simp [h, hlt]
    · have hlt : x < c := by omega
      simp [h, hlt]
  · by_cases h : x = c <;> simp [h]
  · by_cases h : x = c <;> simp [h]

def toNNF (neg : Bool) : Formula → Formula
  | .tt              => if neg then .ff else .tt
  | .ff              => if neg then .tt else .ff
  | .bVar name       => if neg then .not (.bVar name) else .bVar name
  | .intCmp v op rhs => if neg then .intCmp v op.negate rhs else .intCmp v op rhs
  | .hart crit ref   => if neg then .not (.hart crit ref) else .hart crit ref
  | .not f           => toNNF (!neg) f
  | .and f g         => if neg then .or (toNNF true f) (toNNF true g) else .and (toNNF false f) (toNNF false g)
  | .or f g          => if neg then .and (toNNF true f) (toNNF true g) else .or (toNNF false f) (toNNF false g)

theorem toNNF_preserves_truth (env : FactEnv) (f : Formula) (neg : Bool) :
    (evalFormula env (toNNF neg f)).tag =
      if neg then (evalFormula env f).tag.neg else (evalFormula env f).tag := by
  induction f generalizing neg with
  | tt => cases neg <;> rfl
  | ff => cases neg <;> rfl
  | bVar name =>
      cases neg
      · rfl
      · simp only [toNNF, evalFormula, TriVal.tag_not, ↓reduceIte]
  | intCmp v op rhs =>
      cases neg
      · rfl
      · simp only [toNNF, evalFormula, evalCmp_negate, ↓reduceIte]
        cases evalCmp (env.ints v) op rhs <;> rfl
  | hart crit ref =>
      cases neg <;> rfl
  | not f ih =>
      have hRec := ih (!neg)
      simp only [toNNF, evalFormula, TriVal.tag_not]
      rw [hRec]
      cases neg
      · rfl
      · simp [TruthTag.neg_neg]
  | and f g ihf ihg =>
      cases neg
      · simp only [toNNF, evalFormula, TriVal.tag_and, Bool.false_eq_true, ↓reduceIte]
        rw [ihf false, ihg false]
        simp
      · simp only [toNNF, evalFormula, TriVal.tag_or, TriVal.tag_and, ↓reduceIte]
        rw [ihf true, ihg true, TruthTag.neg_and]
        simp
  | or f g ihf ihg =>
      cases neg
      · simp only [toNNF, evalFormula, TriVal.tag_or, Bool.false_eq_true, ↓reduceIte]
        rw [ihf false, ihg false]
        simp
      · simp only [toNNF, evalFormula, TriVal.tag_and, TriVal.tag_or, ↓reduceIte]
        rw [ihf true, ihg true, TruthTag.neg_or]
        simp

theorem toNNF_idempotent_pol (f : Formula) (b : Bool) :
    toNNF false (toNNF b f) = toNNF b f := by
  induction f generalizing b with
  | tt => cases b <;> rfl
  | ff => cases b <;> rfl
  | bVar name => cases b <;> rfl
  | intCmp v op rhs => cases b <;> rfl
  | hart crit ref => cases b <;> rfl
  | not f ih => exact ih (!b)
  | and f g ihf ihg =>
      cases b
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte]
        rw [ihf false, ihg false]
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte]
        rw [ihf true, ihg true]
  | or f g ihf ihg =>
      cases b
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte]
        rw [ihf false, ihg false]
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte]
        rw [ihf true, ihg true]

theorem toNNF_idempotent (f : Formula) :
    toNNF false (toNNF false f) = toNNF false f :=
  toNNF_idempotent_pol f false

def mkNot : Formula → Formula
  | .tt => .ff
  | .ff => .tt
  | f   => .not f

def mkAnd : Formula → Formula → Formula
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, g => g
  | f, .tt => f
  | f, g   => .and f g

def mkOr : Formula → Formula → Formula
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, g => g
  | f, .ff => f
  | f, g   => .or f g

def simplifyFormula : Formula → Formula
  | .not f   => mkNot (simplifyFormula f)
  | .and f g => mkAnd (simplifyFormula f) (simplifyFormula g)
  | .or f g  => mkOr (simplifyFormula f) (simplifyFormula g)
  | f        => f

private theorem tag_and_false_left (a : TruthTag) : TruthTag.and .tFalse a = .tFalse := by
  cases a <;> rfl
private theorem tag_and_false_right (a : TruthTag) : TruthTag.and a .tFalse = .tFalse := by
  cases a <;> rfl
private theorem tag_and_true_left (a : TruthTag) : TruthTag.and .tTrue a = a := by
  cases a <;> rfl
private theorem tag_and_true_right (a : TruthTag) : TruthTag.and a .tTrue = a := by
  cases a <;> rfl
private theorem tag_or_true_left (a : TruthTag) : TruthTag.or .tTrue a = .tTrue := by
  cases a <;> rfl
private theorem tag_or_true_right (a : TruthTag) : TruthTag.or a .tTrue = .tTrue := by
  cases a <;> rfl
private theorem tag_or_false_left (a : TruthTag) : TruthTag.or .tFalse a = a := by
  cases a <;> rfl
private theorem tag_or_false_right (a : TruthTag) : TruthTag.or a .tFalse = a := by
  cases a <;> rfl

private theorem tag_isTrue : TriVal.tag .isTrue = .tTrue := rfl
private theorem tag_isFalse : TriVal.tag .isFalse = .tFalse := rfl

private theorem tag_mkNot (env : FactEnv) (f : Formula) :
    (evalFormula env (mkNot f)).tag = (evalFormula env f).tag.neg := by
  cases f <;> simp only [mkNot, evalFormula, TriVal.tag_not] <;> rfl

private theorem tag_mkAnd (env : FactEnv) (f g : Formula) :
    (evalFormula env (mkAnd f g)).tag = (evalFormula env f).tag.and (evalFormula env g).tag := by
  cases f <;> cases g <;>
    simp only [mkAnd, evalFormula, TriVal.tag_and, tag_isTrue, tag_isFalse,
      tag_and_false_left, tag_and_false_right, tag_and_true_left, tag_and_true_right]
  all_goals rfl

private theorem tag_mkOr (env : FactEnv) (f g : Formula) :
    (evalFormula env (mkOr f g)).tag = (evalFormula env f).tag.or (evalFormula env g).tag := by
  cases f <;> cases g <;>
    simp only [mkOr, evalFormula, TriVal.tag_or, tag_isTrue, tag_isFalse,
      tag_or_true_left, tag_or_true_right, tag_or_false_left, tag_or_false_right]
  all_goals rfl

theorem simplifyFormula_preserves_truth (env : FactEnv) (f : Formula) :
    (evalFormula env (simplifyFormula f)).tag = (evalFormula env f).tag := by
  induction f with
  | tt | ff | bVar _ | intCmp _ _ _ | hart _ _ => rfl
  | not f ih =>
      simp only [simplifyFormula, tag_mkNot, ih, evalFormula, TriVal.tag_not]
  | and f g ihf ihg =>
      simp only [simplifyFormula, tag_mkAnd, ihf, ihg, evalFormula, TriVal.tag_and]
  | or f g ihf ihg =>
      simp only [simplifyFormula, tag_mkOr, ihf, ihg, evalFormula, TriVal.tag_or]

def evalDisj (env : FactEnv) : List Formula → TriVal
  | [] => .isFalse
  | e :: es => (evalFormula env e).or (evalDisj env es)

inductive NormEvalOutcome where
  | notEffective
  | premiseNotTriggered
  | blockedByException
  | hartBoundary (criteria : List String)
  | triggered (effect : DeonticEffect)
  deriving Repr, DecidableEq

def evalNorm (n : LegalNorm) (d : ValidDate) (env : FactEnv) : NormEvalOutcome :=
  if !isActEffectiveOn n.actMeta d then
    .notEffective
  else
    match evalFormula env n.premise with
    | .isFalse => .premiseNotTriggered
    | .openHart cs => .hartBoundary cs
    | .isTrue =>
        match evalDisj env n.exceptions with
        | .isTrue => .blockedByException
        | .openHart cs => .hartBoundary cs
        | .isFalse => .triggered n.effect

theorem evalNorm_inactive_notEffective (n : LegalNorm) (d : ValidDate) (env : FactEnv)
    (hOff : isActEffectiveOn n.actMeta d = false) :
    evalNorm n d env = .notEffective := by
  simp [evalNorm, hOff]

theorem evalNorm_hartPremise_blocksAuto (n : LegalNorm) (d : ValidDate) (env : FactEnv)
    (cs : List String)
    (hOn : isActEffectiveOn n.actMeta d = true)
    (hHart : evalFormula env n.premise = .openHart cs) :
    evalNorm n d env = .hartBoundary cs := by
  simp [evalNorm, hOn, hHart]

theorem evalNorm_falsePremise_notTriggered (n : LegalNorm) (d : ValidDate) (env : FactEnv)
    (hOn : isActEffectiveOn n.actMeta d = true)
    (hFalse : evalFormula env n.premise = .isFalse) :
    evalNorm n d env = .premiseNotTriggered := by
  simp [evalNorm, hOn, hFalse]

theorem evalDisj_true_of_mem (env : FactEnv) (es : List Formula) (e : Formula)
    (hMem : e ∈ es) (hTrue : evalFormula env e = .isTrue) :
    evalDisj env es = .isTrue := by
  induction es with
  | nil => contradiction
  | cons hd tl ih =>
      simp only [List.mem_cons] at hMem
      unfold evalDisj
      rcases hMem with rfl | hTl
      · rw [hTrue]; cases evalDisj env tl <;> rfl
      · rw [ih hTl]
        cases evalFormula env hd <;> rfl

theorem evalNorm_exceptionBlocks (n : LegalNorm) (d : ValidDate) (env : FactEnv)
    (hOn : isActEffectiveOn n.actMeta d = true)
    (hPrem : evalFormula env n.premise = .isTrue)
    (e : Formula) (hMem : e ∈ n.exceptions) (hExc : evalFormula env e = .isTrue) :
    evalNorm n d env = .blockedByException := by
  have hDisj := evalDisj_true_of_mem env n.exceptions e hMem hExc
  simp [evalNorm, hOn, hPrem, hDisj]

end RFLaw.NormLogic
