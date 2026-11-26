/-
  RFLaw.NormLogic.Syntax — Типизированный язык правовых норм РФ (NormIR v2):
  булева логика (∧, ∨, ¬), целочисленные пороговые сравнения, открытая текстура Харта,
  отраслевая принадлежность, классы норм (процедурные vs расчётные для ПП № 96)
  и алгебраические правовые последствия (закрытие разрыва B8).
-/

import RFLaw.Core.Date
import RFLaw.Core.Temporal
import RFLaw.Core.Hierarchy
import RFLaw.Blanket.Amendments

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket.Amendments

structure FactEnv where
  bools : String → Bool
  ints  : String → Int

def FactEnv.ofLists (bs : List (String × Bool)) (is : List (String × Int)) : FactEnv where
  bools k := match bs.find? (fun p => p.1 == k) with | some p => p.2 | none => false
  ints k  := match is.find? (fun p => p.1 == k) with | some p => p.2 | none => 0

inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving Repr, DecidableEq

def CmpOp.negate : CmpOp → CmpOp
  | .lt => .ge
  | .ge => .lt
  | .le => .gt
  | .gt => .le
  | .eq => .ne
  | .ne => .eq

def evalCmp (x : Int) (op : CmpOp) (rhs : Int) : Bool :=
  match op with
  | .lt => decide (x < rhs)
  | .le => decide (x ≤ rhs)
  | .gt => decide (x > rhs)
  | .ge => decide (x ≥ rhs)
  | .eq => decide (x = rhs)
  | .ne => decide (x ≠ rhs)

inductive Formula where
  | tt
  | ff
  | bVar (name : String)
  | intCmp (var : String) (op : CmpOp) (rhs : Int)
  | hart (criterion : String) (lawRef : String)
  | not (f : Formula)
  | and (f g : Formula)
  | or (f g : Formula)
  deriving Repr, DecidableEq

inductive LegalBranch where
  | nkRF
  | gkRF
  | skRF
  | koapRF
  | ukRF
  | fzGeneral
  | foivOrder
  deriving Repr, DecidableEq

inductive NormClass where
  | procedural
  | substantiveCalc
  | organizational
  deriving Repr, DecidableEq

inductive DealValidity where
  | valid
  | voidable (claimant : String)
  | voidAbInitio
  deriving Repr, DecidableEq

inductive DeonticEffect where
  | obligatory (actor action : String) (termDays : Option Nat)
  | forbidden (actor action : String)
  | citizenRight (actor action : String)
  | officialPower (actor action : String) (termDays : Option Nat)
  | taxRate (taxId : String) (rateBps : Nat)
  | civilSanction (deal : String) (validity : DealValidity)
  deriving Repr, DecidableEq

structure NormRef where
  targetNormId : String
  astKind      : AstNodeKind
  note         : String := ""
  deriving Repr, DecidableEq

structure LegalNorm where
  normId          : String
  actMeta         : ActMetadata
  scope           : JurisdictionScope
  specialOverIds  : List String := []
  branch          : LegalBranch
  normClass       : NormClass
  definitionScope : String
  premise         : Formula
  exceptions      : List Formula := []
  effect          : DeonticEffect
  references      : List NormRef := []
  openFoivRef     : Bool := false
  deriving Repr, DecidableEq

def LegalNorm.toConflictNorm (n : LegalNorm) : ConflictNorm :=
  { normId         := n.normId,
    actMeta        := n.actMeta,
    scope          := n.scope,
    specialOverIds := n.specialOverIds,
    labeledAsCode  := false }

def formulaHasHart : Formula → Bool
  | .tt | .ff | .bVar _ | .intCmp _ _ _ => false
  | .hart _ _ => true
  | .not f => formulaHasHart f
  | .and f g => formulaHasHart f || formulaHasHart g
  | .or f g => formulaHasHart f || formulaHasHart g

def normHasOpenTexture (n : LegalNorm) : Bool :=
  formulaHasHart n.premise || n.exceptions.any formulaHasHart

end RFLaw.NormLogic
