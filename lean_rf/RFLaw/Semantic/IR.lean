/-
  RFLaw.Semantic.IR — 8-факторное семантическое представление норм права РФ (IR),
  разделяющее субъективное право гражданина («гражданин вправе») и коррупциогенную
  дискрецию органа власти («орган вправе»), а также открытую текстуру (Харт).
-/

namespace RFLaw.Semantic

inductive LegalBranch where
  | nkRF
  | gkRF
  | skRF
  | koapRF
  | foivOrder
  deriving Repr, DecidableEq

/-- Деонтическая модальность нормы РФ. Отделяет субъективное право гражданина от дискреции органа! -/
inductive DeonticKind where
  | citizenRight
  | officialDiscretionVprave
  | officialDuty
  | prohibited
  deriving Repr, DecidableEq

/-- Условие/исключение в норме РФ с явной хартовской границей (`hartBoundary`). -/
inductive CondRF where
  | fact (code desc : String)
  | hartBoundary (name lawRef : String)
  | not (inner : CondRF)
  deriving Repr, DecidableEq

/-- Антикоррупционный фактор Методики ПП РФ от 26.02.2010 № 96 (ФЗ № 172-ФЗ). -/
inductive PP96Factor where
  | wideDiscretionNoTerm
  | competenceByVprave
  | openFoivBlanket
  | linguisticVagueness
  deriving Repr, DecidableEq

structure RuleIR where
  ruleId          : String
  branch          : LegalBranch
  definitionScope : String
  subject         : String
  deontic         : DeonticKind
  termDays        : Option Nat
  conditions      : List CondRF
  exceptions      : List CondRF := []
  result          : String
  openFoivRef     : Bool := false
  deriving Repr, DecidableEq

def ruleFactors8 (r : RuleIR) :
    LegalBranch × String × String × DeonticKind × Option Nat × List CondRF × List CondRF × String :=
  (r.branch, r.definitionScope, r.subject, r.deontic, r.termDays, r.conditions, r.exceptions, r.result)

def hasHartAtom : CondRF → Bool
  | .fact _ _ => false
  | .hartBoundary _ _ => true
  | .not u => hasHartAtom u

def ruleHasOpenTexture (r : RuleIR) : Bool :=
  r.conditions.any hasHartAtom || r.exceptions.any hasHartAtom

end RFLaw.Semantic
