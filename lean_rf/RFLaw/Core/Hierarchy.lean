/-
  RFLaw.Core.Hierarchy — Строгая конституционная решётка коллизий в праве РФ.
  Исправлены все 3 бага v1:
  1. Закон субъекта вне исключительного ведения ст. 73 (`subjectLaw`) имеет ранг 35
     (между ПП РФ 40 и ФОИВ 30; ниже ФЗ, Указа Президента и ПП РФ по ст. 76, 90, 115 Конституции),
     и только при `scope = .exclusiveSubjectArt73` поднимается до 65 (выше ФЗ/Указа/ПП/ФОИВ по ч. 6 ст. 76).
  2. Добавлены акты КС РФ (`ksAct`, 95) и международные договоры (70, с фильтром ст. 79).
  3. Симметричная обработка `lex specialis` (цикл -> `.unresolved`) и лексикографический
     `lex posterior` по `(effectiveFrom?, adoptedDate, eoOrder)`.
  Доказаны полная антисимметричность `resolveConflict_antisymm` и `resolveConflictOnDate_antisymm`.
-/

import RFLaw.Core.Temporal

namespace RFLaw.Core.Hierarchy
open RFLaw.Core.Date
open RFLaw.Core.Temporal

inductive JurisdictionScope where
  | federalArt71
  | jointArt72
  | exclusiveSubjectArt73
  deriving Repr, DecidableEq

structure ConflictNorm where
  normId         : String
  actMeta        : ActMetadata
  scope          : JurisdictionScope
  specialOverIds : List String := []
  labeledAsCode  : Bool := false
  deriving Repr, DecidableEq

inductive ConflictOutcome where
  | firstWins (reason : String)
  | secondWins (reason : String)
  | unresolved (reason : String)
  deriving Repr, DecidableEq

inductive OutcomeKind where
  | kFirst
  | kSecond
  | kUnresolved
  deriving Repr, DecidableEq

def outcomeKind : ConflictOutcome → OutcomeKind
  | .firstWins _  => .kFirst
  | .secondWins _ => .kSecond
  | .unresolved _ => .kUnresolved

def flipKind : OutcomeKind → OutcomeKind
  | .kFirst      => .kSecond
  | .kSecond     => .kFirst
  | .kUnresolved => .kUnresolved

/-- Конституционный ранг акта в праве РФ (ст. 15, 71–73, 76, 79, 90, 115 Конституции РФ). -/
def effectiveRank (n : ConflictNorm) : Nat :=
  match n.actMeta.kind with
  | .constitution        => 100
  | .ksAct               => 95
  | .fkz                 => 80
  | .internationalTreaty => if n.actMeta.blockedByKsArt79 then 0 else 70
  | .subjectLaw          => if n.scope == .exclusiveSubjectArt73 then 65 else 35
  | .fzOrCode            => 60
  | .presDecree          => 50
  | .govDecree           => 40
  | .foivOrder           => 30
  | .municipalAct        => 10

def temporalKey (m : ActMetadata) : Nat × Nat × Nat :=
  let effYmd := match effectiveFrom? m with
    | some d => d.toYMD
    | none   => 0
  (effYmd, m.adoptedDate.toYMD, m.eoOrder)

def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

def cmpTriple (x y : Nat × Nat × Nat) : Ordering :=
  match cmpNat x.1 y.1 with
  | .eq =>
      match cmpNat x.2.1 y.2.1 with
      | .eq => cmpNat x.2.2 y.2.2
      | o   => o
  | o => o

private theorem cmpNat_swap (a b : Nat) :
    cmpNat b a = (cmpNat a b).swap := by
  unfold cmpNat
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2, Ordering.swap] <;> omega

private theorem cmpNat_self (a : Nat) : cmpNat a a = .eq := by
  unfold cmpNat; simp

private theorem cmpTriple_swap (x y : Nat × Nat × Nat) :
    cmpTriple y x = (cmpTriple x y).swap := by
  unfold cmpTriple
  rw [cmpNat_swap x.1 y.1]
  cases cmpNat x.1 y.1 with
  | lt => rfl
  | gt => rfl
  | eq =>
      simp only [Ordering.swap]
      rw [cmpNat_swap x.2.1 y.2.1]
      cases cmpNat x.2.1 y.2.1 with
      | lt => rfl
      | gt => rfl
      | eq =>
          simp only [Ordering.swap]
          rw [cmpNat_swap x.2.2 y.2.2]
          cases cmpNat x.2.2 y.2.2 <;> rfl

private theorem cmpTriple_self (x : Nat × Nat × Nat) : cmpTriple x x = .eq := by
  unfold cmpTriple
  simp [cmpNat_self]

def resolveConflict (a b : ConflictNorm) : ConflictOutcome :=
  let ra := effectiveRank a
  let rb := effectiveRank b
  if ra > rb then
    .firstWins "Высшая юридическая сила / предмет ведения по Конституции РФ"
  else if rb > ra then
    .secondWins "Высшая юридическая сила / предмет ведения по Конституции РФ"
  else
    let aSpec := b.normId ∈ a.specialOverIds
    let bSpec := a.normId ∈ b.specialOverIds
    if aSpec && bSpec then
      .unresolved "Циклическая коллизия lex specialis"
    else if aSpec then
      .firstWins "lex specialis (ПКС РФ № 13-П)"
    else if bSpec then
      .secondWins "lex specialis (ПКС РФ № 13-П)"
    else
      match cmpTriple (temporalKey a.actMeta) (temporalKey b.actMeta) with
      | .gt => .firstWins "lex posterior (по дате вступления и eoOrder)"
      | .lt => .secondWins "lex posterior (по дате вступления и eoOrder)"
      | .eq => .unresolved "Равные ранг, специализация, дата и eoOrder"

def resolveConflictOnDate (d : ValidDate) (a b : ConflictNorm) : ConflictOutcome :=
  let effA := isActEffectiveOn a.actMeta d
  let effB := isActEffectiveOn b.actMeta d
  if effA && !effB then
    .firstWins "Первая норма действует на указанную дату, вторая не действует"
  else if effB && !effA then
    .secondWins "Вторая норма действует на указанную дату, первая не действует"
  else if !effA && !effB then
    .unresolved "Обе нормы не действуют на указанную дату"
  else
    resolveConflict a b

/-- Полная антисимметричность разрешения коллизий для произвольных двух норм. -/
theorem resolveConflict_antisymm (a b : ConflictNorm) :
    outcomeKind (resolveConflict b a) = flipKind (outcomeKind (resolveConflict a b)) := by
  unfold resolveConflict
  dsimp only
  by_cases h1 : effectiveRank a > effectiveRank b
  · have h1' : ¬ (effectiveRank b > effectiveRank a) := by omega
    simp [h1, h1', outcomeKind, flipKind]
  · by_cases h2 : effectiveRank b > effectiveRank a
    · simp [h1, h2, outcomeKind, flipKind]
    · simp only [h1, h2, ↓reduceIte]
      by_cases ha : b.normId ∈ a.specialOverIds <;> by_cases hb : a.normId ∈ b.specialOverIds
      · simp [ha, hb, outcomeKind, flipKind]
      · simp [ha, hb, outcomeKind, flipKind]
      · simp [ha, hb, outcomeKind, flipKind]
      · simp only [ha, hb, ↓reduceIte]
        rw [cmpTriple_swap (temporalKey a.actMeta) (temporalKey b.actMeta)]
        cases cmpTriple (temporalKey a.actMeta) (temporalKey b.actMeta) <;>
          simp [Ordering.swap, outcomeKind, flipKind]

/-- Рефлексивность: любая норма сама с собой не даёт ложного победителя. -/
theorem resolveConflict_self_unresolved (a : ConflictNorm) :
    outcomeKind (resolveConflict a a) = .kUnresolved := by
  unfold resolveConflict
  dsimp only
  have hNotGt : ¬ (effectiveRank a > effectiveRank a) := Nat.lt_irrefl _
  simp only [hNotGt, ↓reduceIte]
  by_cases ha : a.normId ∈ a.specialOverIds
  · simp [ha, outcomeKind]
  · simp [ha, cmpTriple_self, outcomeKind]

/-- Антисимметричность разрешения коллизий на конкретную дату. -/
theorem resolveConflictOnDate_antisymm (d : ValidDate) (a b : ConflictNorm) :
    outcomeKind (resolveConflictOnDate d b a) = flipKind (outcomeKind (resolveConflictOnDate d a b)) := by
  unfold resolveConflictOnDate
  dsimp only
  cases isActEffectiveOn a.actMeta d <;> cases isActEffectiveOn b.actMeta d
  · simp [outcomeKind, flipKind]
  · simp [outcomeKind, flipKind]
  · simp [outcomeKind, flipKind]
  · simp only [Bool.true_and, Bool.not_true]
    exact resolveConflict_antisymm a b

theorem ks13P_specialFzBeatsCode
    (code fz : ConflictNorm)
    (hCodeKind : code.actMeta.kind = .fzOrCode)
    (hFzKind : fz.actMeta.kind = .fzOrCode)
    (hNotSpecC : fz.normId ∉ code.specialOverIds)
    (hSpecFz : code.normId ∈ fz.specialOverIds) :
    outcomeKind (resolveConflict code fz) = .kSecond := by
  unfold resolveConflict effectiveRank
  simp [hCodeKind, hFzKind, hNotSpecC, hSpecFz, outcomeKind]

theorem subjectArt73BeatsFz (sub fz : ConflictNorm)
    (hSubKind : sub.actMeta.kind = .subjectLaw)
    (hScope : sub.scope = .exclusiveSubjectArt73)
    (hFzKind : fz.actMeta.kind = .fzOrCode) :
    outcomeKind (resolveConflict sub fz) = .kFirst := by
  unfold resolveConflict effectiveRank
  simp [hSubKind, hScope, hFzKind, outcomeKind]

theorem presDecreeBeatsSubjectOutsideArt73 (dec sub : ConflictNorm)
    (hDecKind : dec.actMeta.kind = .presDecree)
    (hSubKind : sub.actMeta.kind = .subjectLaw)
    (hNot73 : sub.scope ≠ .exclusiveSubjectArt73) :
    outcomeKind (resolveConflict dec sub) = .kFirst := by
  have hBeq : (sub.scope == .exclusiveSubjectArt73) = false := beq_false_of_ne hNot73
  unfold resolveConflict effectiveRank
  simp [hDecKind, hSubKind, hBeq, outcomeKind]

theorem sameDayResolvedByEoOrder (a b : ConflictNorm)
    (hRank : effectiveRank a = effectiveRank b)
    (hNoSpecA : b.normId ∉ a.specialOverIds)
    (hNoSpecB : a.normId ∉ b.specialOverIds)
    (hEffEq : effectiveFrom? a.actMeta = effectiveFrom? b.actMeta)
    (hAdEq : a.actMeta.adoptedDate = b.actMeta.adoptedDate)
    (hEo : a.actMeta.eoOrder < b.actMeta.eoOrder) :
    outcomeKind (resolveConflict a b) = .kSecond := by
  unfold resolveConflict
  have h1 : ¬ (effectiveRank a > effectiveRank b) := by omega
  have h2 : ¬ (effectiveRank b > effectiveRank a) := by omega
  simp only [h1, h2, ↓reduceIte, hNoSpecA, hNoSpecB]
  unfold temporalKey
  rw [hEffEq, hAdEq]
  unfold cmpTriple
  rw [cmpNat_self, cmpNat_self]
  unfold cmpNat
  simp [hEo, outcomeKind]

end RFLaw.Core.Hierarchy
