/-
  RFLaw.Semantic.PP96 — Автоматический детектор коррупциогенных факторов
  по Методике Постановления Правительства РФ от 26.02.2010 № 96 и ФЗ № 172-ФЗ.
-/

import RFLaw.Semantic.IR

namespace RFLaw.Semantic

def auditPP96 (r : RuleIR) : List PP96Factor :=
  let fTerm : List PP96Factor :=
    match r.deontic, r.termDays with
    | .officialDiscretionVprave, none => [.wideDiscretionNoTerm]
    | .officialDuty, none => [.wideDiscretionNoTerm]
    | _, _ => []
  let fVprave : List PP96Factor :=
    match r.deontic with
    | .officialDiscretionVprave =>
        if r.conditions.isEmpty || ruleHasOpenTexture r then [.competenceByVprave] else []
    | _ => []
  let fBlanket : List PP96Factor :=
    if r.openFoivRef then [.openFoivBlanket] else []
  let fLing : List PP96Factor :=
    if ruleHasOpenTexture r then [.linguisticVagueness] else []
  fTerm ++ fVprave ++ fBlanket ++ fLing

theorem citizenRightNeverDiscretionFlag (r : RuleIR)
    (hCit : r.deontic = .citizenRight) :
    PP96Factor.competenceByVprave ∉ auditPP96 r ∧
    PP96Factor.wideDiscretionNoTerm ∉ auditPP96 r := by
  unfold auditPP96
  rw [hCit]
  simp only [List.mem_append, List.not_mem_nil, or_false, false_or]
  constructor
  · split <;> simp
  · split <;> simp

theorem officialVpraveNoTermNoCondAlwaysPP96 (r : RuleIR)
    (hOff : r.deontic = .officialDiscretionVprave)
    (hNoTerm : r.termDays = none)
    (hEmpty : r.conditions = []) :
    PP96Factor.wideDiscretionNoTerm ∈ auditPP96 r ∧
    PP96Factor.competenceByVprave ∈ auditPP96 r := by
  simp [auditPP96, hOff, hNoTerm, hEmpty]

theorem clearDutyWithTermCleanOfPP96 (r : RuleIR)
    (hDuty : r.deontic = .officialDuty)
    (n : Nat) (hTerm : r.termDays = some n)
    (hNoHart : ruleHasOpenTexture r = false)
    (hNoFoiv : r.openFoivRef = false) :
    auditPP96 r = [] := by
  simp [auditPP96, hDuty, hTerm, hNoHart, hNoFoiv]

end RFLaw.Semantic
