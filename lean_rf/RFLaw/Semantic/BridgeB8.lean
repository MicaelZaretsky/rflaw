/-
  RFLaw.Semantic.BridgeB8 — Закрытие разрыва `B8` (`LegalLean/SolverBridge.lean`):
  жёсткая связь проверяемости состава и деонтического типа последствия в праве РФ.
-/

import RFLaw.Semantic.IR
import RFLaw.Semantic.PP96

namespace RFLaw.Semantic

inductive LegalConsequenceRF where
  | citizenRightProtected (subject action : String)
  | officialDutyInTerm (body action : String) (days : Nat)
  | officialDutyNoTerm (body action : String)
  | officialDiscretionPP96 (body action : String) (factors : List PP96Factor)
  | lawfulDiscretionInTerm (body action : String) (days : Nat)
  | prohibitedAction (subject action : String)
  | premiseNotTriggered
  | hartBoundaryRequiresCourtOrBody (criteria : List String)
  deriving Repr, DecidableEq

inductive CondEvalVal where
  | isTrue
  | isFalse
  | openHart (criterion : String)
  deriving Repr, DecidableEq

def evalCond (facts : String → Bool) : CondRF → CondEvalVal
  | .fact code _ => if facts code then .isTrue else .isFalse
  | .hartBoundary name _ => .openHart name
  | .not u =>
      match evalCond facts u with
      | .isTrue => .isFalse
      | .isFalse => .isTrue
      | .openHart name => .openHart name

def hartNamesOfCond : CondRF → List String
  | .fact _ _ => []
  | .hartBoundary n _ => [n]
  | .not u => hartNamesOfCond u

def collectHartNames (xs : List CondRF) : List String :=
  xs.foldr (fun u acc => hartNamesOfCond u ++ acc) []

def evalAllConds (facts : String → Bool) (xs : List CondRF) : CondEvalVal :=
  let evaluated := xs.map (evalCond facts)
  if evaluated.any (fun z => match z with | .isFalse => true | _ => false) then .isFalse
  else
    let unresolved := evaluated.filterMap (fun z => match z with | .openHart k => some k | _ => none)
    match unresolved with
    | [] => .isTrue
    | k :: _ => .openHart k

def applyRuleWithBridgeB8 (r : RuleIR) (facts : String → Bool) : LegalConsequenceRF :=
  match evalAllConds facts r.conditions with
  | .isFalse => .premiseNotTriggered
  | .openHart _ => .hartBoundaryRequiresCourtOrBody (collectHartNames r.conditions)
  | .isTrue =>
      let excEval := r.exceptions.map (evalCond facts)
      if excEval.any (fun z => match z with | .isTrue => true | _ => false) then
        .premiseNotTriggered
      else
        let openExc := excEval.filterMap (fun z => match z with | .openHart k => some k | _ => none)
        if !openExc.isEmpty then
          .hartBoundaryRequiresCourtOrBody (collectHartNames r.exceptions)
        else
          let risks := auditPP96 r
          match r.deontic with
          | .citizenRight => .citizenRightProtected r.subject r.result
          | .prohibited => .prohibitedAction r.subject r.result
          | .officialDuty =>
              match r.termDays with
              | some d => .officialDutyInTerm r.subject r.result d
              | none => .officialDutyNoTerm r.subject r.result
          | .officialDiscretionVprave =>
              if risks.isEmpty then
                match r.termDays with
                | some d => .lawfulDiscretionInTerm r.subject r.result d
                | none => .officialDiscretionPP96 r.subject r.result risks
              else .officialDiscretionPP96 r.subject r.result risks

theorem bridgeB8_preservesDeontic (r : RuleIR) (facts : String → Bool)
    (hCond : evalAllConds facts r.conditions = .isTrue)
    (hExc : r.exceptions = [])
    (hCit : r.deontic = .citizenRight) :
    applyRuleWithBridgeB8 r facts = .citizenRightProtected r.subject r.result := by
  simp [applyRuleWithBridgeB8, hCond, hExc, hCit]

theorem bridgeB8_prohibitedPreserved (r : RuleIR) (facts : String → Bool)
    (hCond : evalAllConds facts r.conditions = .isTrue)
    (hExc : r.exceptions = [])
    (hProh : r.deontic = .prohibited) :
    applyRuleWithBridgeB8 r facts = .prohibitedAction r.subject r.result := by
  simp [applyRuleWithBridgeB8, hCond, hExc, hProh]

theorem bridgeB8_falseFactBlocks (r : RuleIR) (facts : String → Bool)
    (hFalse : evalAllConds facts r.conditions = .isFalse) :
    applyRuleWithBridgeB8 r facts = .premiseNotTriggered := by
  simp [applyRuleWithBridgeB8, hFalse]

theorem bridgeB8_openTextureBlocksAuto (r : RuleIR) (facts : String → Bool)
    (crit : String) (hOpen : evalAllConds facts r.conditions = .openHart crit) :
    applyRuleWithBridgeB8 r facts = .hartBoundaryRequiresCourtOrBody (collectHartNames r.conditions) := by
  simp [applyRuleWithBridgeB8, hOpen]

end RFLaw.Semantic
