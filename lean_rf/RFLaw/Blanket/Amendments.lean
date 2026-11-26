/-
  RFLaw.Blanket.Amendments — Алгебра омнибусных правок, сдвигов абзацев, конфликтов одного дня
  и «висячих» бланкетных ссылок в праве РФ (синхронизировано с `ValidDate` и `Core.Temporal`).
-/

import RFLaw.Core.Date
import RFLaw.Core.Temporal
import RFLaw.Core.Hierarchy

namespace RFLaw.Blanket.Amendments
open RFLaw.Core.Date
open RFLaw.Core.Temporal

structure NormAddr where
  actId   : String
  article : String
  deriving Repr, DecidableEq

inductive NormStatus where
  | active (version : Nat) (paragraphs : List String)
  | repealed (repealedBy : String) (date : ValidDate)
  | notInForce (reason : String)
  deriving Repr, DecidableEq

inductive AstNodeKind where
  | liveDisposition
  | repealFootnote
  | heading
  deriving Repr, DecidableEq

inductive PatchOp where
  | replaceText (newParagraphs : List String)
  | appendParagraph (newPara : String)
  | insertAt (idx : Nat) (newPara : String)
  | markRepealed (byAct : String) (date : ValidDate)
  deriving Repr, DecidableEq

structure AmendmentPatch where
  sourceAct  : String
  signedDate : ValidDate
  eoOrder    : Nat
  target     : NormAddr
  op         : PatchOp
  deriving Repr, DecidableEq

abbrev NormRegistry := NormAddr → NormStatus

def insertAtIdx (idx : Nat) (x : String) : List String → List String
  | [] => [x]
  | hd :: tl =>
      match idx with
      | 0 => x :: hd :: tl
      | n + 1 => hd :: insertAtIdx n x tl

#guard insertAtIdx 1 "НОВЫЙ" ["абз1", "абз2", "абз3"] = ["абз1", "НОВЫЙ", "абз2", "абз3"]

def applyOpToStatus (st : NormStatus) (op : PatchOp) : NormStatus :=
  match op with
  | .replaceText paras =>
      match st with
      | .active v _ => .active (v + 1) paras
      | _ => .active 1 paras
  | .appendParagraph p =>
      match st with
      | .active v paras => .active (v + 1) (paras ++ [p])
      | _ => st
  | .insertAt idx p =>
      match st with
      | .active v paras => .active (v + 1) (insertAtIdx idx p paras)
      | _ => st
  | .markRepealed byAct dt => .repealed byAct dt

def applyPatch (p : AmendmentPatch) (reg : NormRegistry) : NormRegistry :=
  fun addr => if addr == p.target then applyOpToStatus (reg addr) p.op else reg addr

def applyBatch (batch : List AmendmentPatch) (reg : NormRegistry) : NormRegistry :=
  batch.foldl (fun acc p => applyPatch p acc) reg

/-- Правки к разным целевым статьям омнибуса строго коммутируют на любом реестре РФ. -/
theorem disjointTargetPatchesCommute (p1 p2 : AmendmentPatch) (hDiff : p1.target ≠ p2.target) (reg : NormRegistry) :
    applyPatch p2 (applyPatch p1 reg) = applyPatch p1 (applyPatch p2 reg) := by
  funext addr
  unfold applyPatch
  by_cases h1 : (addr == p1.target) = true <;> by_cases h2 : (addr == p2.target) = true
  · have ha1 : addr = p1.target := beq_iff_eq.mp h1
    have ha2 : addr = p2.target := beq_iff_eq.mp h2
    exact False.elim (hDiff (ha1.symm.trans ha2))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Опровержение коммутативности внутри одной статьи при вставке/сдвиге абзацев. -/
theorem nonCommutativeSameArticle :
    ¬ (∀ (p1 p2 : AmendmentPatch) (reg : NormRegistry),
        applyPatch p2 (applyPatch p1 reg) = applyPatch p1 (applyPatch p2 reg)) := by
  intro hAll
  let tgt : NormAddr := { actId := "330-ФЗ", article := "ст. 10" }
  let d : ValidDate := ValidDate.mk! 2025 1 1
  let p1 : AmendmentPatch := {
    sourceAct := "Правка-А", signedDate := d, eoOrder := 1,
    target := tgt, op := .insertAt 0 "абз_вставка_А"
  }
  let p2 : AmendmentPatch := {
    sourceAct := "Правка-Б", signedDate := d, eoOrder := 2,
    target := tgt, op := .insertAt 0 "абз_вставка_Б"
  }
  let baseReg : NormRegistry := fun _ => .active 1 ["исходный"]
  have hEq := congrFun (hAll p1 p2 baseReg) tgt
  revert hEq
  decide

inductive ResolutionResult where
  | chosenByDate (chosen : AmendmentPatch)
  | sameDayConflict (p1 p2 : AmendmentPatch)
  | resolvedByEoOrder (chosen : AmendmentPatch)
  deriving Repr, DecidableEq

def resolveByDateOnly (p1 p2 : AmendmentPatch) : ResolutionResult :=
  if p1.signedDate.toYMD > p2.signedDate.toYMD then .chosenByDate p1
  else if p2.signedDate.toYMD > p1.signedDate.toYMD then .chosenByDate p2
  else .sameDayConflict p1 p2

def resolveWithEoOrder (p1 p2 : AmendmentPatch) : ResolutionResult :=
  if p1.signedDate.toYMD > p2.signedDate.toYMD then .chosenByDate p1
  else if p2.signedDate.toYMD > p1.signedDate.toYMD then .chosenByDate p2
  else if p1.eoOrder > p2.eoOrder then .resolvedByEoOrder p1
  else if p2.eoOrder > p1.eoOrder then .resolvedByEoOrder p2
  else .sameDayConflict p1 p2

theorem sameDateUnresolvableWithoutEo (p1 p2 : AmendmentPatch)
    (hDate : p1.signedDate = p2.signedDate) :
    resolveByDateOnly p1 p2 = .sameDayConflict p1 p2 := by
  simp [resolveByDateOnly, hDate]

theorem eoOrderResolvesSameDayConflict (p1 p2 : AmendmentPatch)
    (hDate : p1.signedDate = p2.signedDate)
    (hEo : p1.eoOrder ≠ p2.eoOrder) :
    ∃ x, resolveWithEoOrder p1 p2 = .resolvedByEoOrder x := by
  unfold resolveWithEoOrder
  simp [hDate]
  by_cases h1 : p2.eoOrder < p1.eoOrder
  · exact ⟨p1, by simp [h1]⟩
  · have h2 : p1.eoOrder < p2.eoOrder := by omega
    have hNot1 : ¬ (p1.eoOrder > p2.eoOrder) := by omega
    exact ⟨p2, by simp [hNot1, h2]⟩

structure NormLink where
  srcNorm  : NormAddr
  astKind  : AstNodeKind
  tgtNorm  : NormAddr
  fragment : String
  deriving Repr, DecidableEq

inductive BlanketVerdict where
  | validLink
  | brokenBlanket (reason : String)
  | ignoredMetaRepeal
  deriving Repr, DecidableEq

def checkBlanketLink (reg : NormRegistry) (lnk : NormLink) : BlanketVerdict :=
  match lnk.astKind with
  | .repealFootnote | .heading => .ignoredMetaRepeal
  | .liveDisposition =>
      match reg lnk.tgtNorm with
      | .active _ _ => .validLink
      | .repealed byAct _ => .brokenBlanket ("Цель утратила силу (" ++ byAct ++ ")")
      | .notInForce reason => .brokenBlanket ("Цель не действует: " ++ reason)

def rfAuditRegistry : NormRegistry := fun a =>
  if a == { actId := "206-ФЗ", article := "ст. 8" } then .repealed "170-ФЗ" (ValidDate.mk! 2021 6 11)
  else if a == { actId := "29-ФЗ", article := "ст. 10" } then .repealed "47-ФЗ" (ValidDate.mk! 2020 3 1)
  else if a == { actId := "311-ФЗ", article := "ст. 119" } then .repealed "20-ФЗ" (ValidDate.mk! 2021 2 24)
  else if a == { actId := "311-ФЗ", article := "ст. 168" } then .repealed "289-ФЗ" (ValidDate.mk! 2018 8 3)
  else .active 1 ["норма действующая"]

#guard checkBlanketLink rfAuditRegistry {
  srcNorm := { actId := "206-ФЗ", article := "п. 4 ч. 3 ст. 28" },
  astKind := .liveDisposition,
  tgtNorm := { actId := "206-ФЗ", article := "ст. 8" },
  fragment := "указанных в статье 8"
} = .brokenBlanket "Цель утратила силу (170-ФЗ)"

#guard checkBlanketLink rfAuditRegistry {
  srcNorm := { actId := "29-ФЗ", article := "ч. 2 ст. 30" },
  astKind := .liveDisposition,
  tgtNorm := { actId := "29-ФЗ", article := "ст. 10" },
  fragment := "требованиям статьи 10"
} = .brokenBlanket "Цель утратила силу (47-ФЗ)"

#guard checkBlanketLink rfAuditRegistry {
  srcNorm := { actId := "311-ФЗ", article := "ч. 4 ст. 117" },
  astKind := .liveDisposition,
  tgtNorm := { actId := "311-ФЗ", article := "ст. 119" },
  fragment := "в статье 119"
} = .brokenBlanket "Цель утратила силу (20-ФЗ)"

#guard checkBlanketLink rfAuditRegistry {
  srcNorm := { actId := "206-ФЗ", article := "ст. 8" },
  astKind := .repealFootnote,
  tgtNorm := { actId := "206-ФЗ", article := "ст. 8" },
  fragment := "(Статья утратила силу - 170-ФЗ)"
} = .ignoredMetaRepeal

theorem deadBlanketNeverValid (reg : NormRegistry) (lnk : NormLink)
    (hLive : lnk.astKind = .liveDisposition)
    (hRep : ∃ byAct dt, reg lnk.tgtNorm = .repealed byAct dt) :
    checkBlanketLink reg lnk ≠ .validLink := by
  rcases hRep with ⟨byAct, dt, h⟩
  simp [checkBlanketLink, hLive, h]

theorem repealNoteNeverBroken (reg : NormRegistry) (lnk : NormLink)
    (hNote : lnk.astKind = .repealFootnote) :
    checkBlanketLink reg lnk = .ignoredMetaRepeal := by
  simp [checkBlanketLink, hNote]

end RFLaw.Blanket.Amendments
