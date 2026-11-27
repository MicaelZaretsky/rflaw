/-
  RFLaw.Core.Temporal — 5 темпоральных режимов права РФ на базе зависимого типа `ValidDate`.
  Исправлен баг v1 в п. 1 ст. 5 НК РФ (опубликование 05.12.2025 -> не ранее 01.01.2027),
  учтены сроки утраты силы (`repealedDate`), дефолт 5-ФЗ, фильтр Минюста ПП № 1009,
  ограничение ст. 79 Конституции и структурированное сравнение санкций по ст. 10 УК РФ.
-/

import RFLaw.Core.Date

namespace RFLaw.Core.Temporal
open RFLaw.Core.Date

private def mkMonthDay1 (y m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) : ValidDate :=
  ⟨y, m, 1, hm1, hm2, by decide, Nat.le_trans (by decide : 1 ≤ 28) (daysInMonth_ge_28 y m)⟩

def maxDate (a b : ValidDate) : ValidDate :=
  if a.toYMD ≤ b.toYMD then b else a

theorem left_le_maxDate (a b : ValidDate) : a.toYMD ≤ (maxDate a b).toYMD := by
  unfold maxDate
  split
  · assumption
  · exact Nat.le_refl _

theorem right_le_maxDate (a b : ValidDate) : b.toYMD ≤ (maxDate a b).toYMD := by
  unfold maxDate
  split
  · exact Nat.le_refl _
  · omega

def isWindow247 (d : ValidDate) : Bool :=
  d.day == 1 && (d.month == 3 || d.month == 9)

/-- Ближайшее регуляторное окно по ч. 1 ст. 3 247-ФЗ (1 марта или 1 сентября). -/
def nearestWindow247 (minDate : ValidDate) : ValidDate :=
  let w1 := mkMonthDay1 minDate.year 3 (by decide) (by decide)
  let w2 := mkMonthDay1 minDate.year 9 (by decide) (by decide)
  if minDate.toYMD ≤ w1.toYMD then w1
  else if minDate.toYMD ≤ w2.toYMD then w2
  else mkMonthDay1 (minDate.year + 1) 3 (by decide) (by decide)

theorem isWindow247_nearestWindow247 (d : ValidDate) : isWindow247 (nearestWindow247 d) = true := by
  unfold nearestWindow247
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem le_nearestWindow247 (d : ValidDate) : d.toYMD ≤ (nearestWindow247 d).toYMD := by
  have hm2 := d.hMonthHigh
  have hd2 := Nat.le_trans d.hDayHigh (daysInMonth_le_31 d.year d.month)
  unfold nearestWindow247
  dsimp only
  split
  · assumption
  · split
    · assumption
    · unfold mkMonthDay1 ValidDate.toYMD
      simp only
      omega

inductive NpaKind where
  | constitution
  | ksAct
  | fkz
  | internationalTreaty
  | fzOrCode
  | presDecree
  | govDecree
  | foivOrder
  | subjectLaw
  | municipalAct
  deriving Repr, DecidableEq

inductive EntryRegime where
  | generalFz5
  | taxWorseningArt5 (p : TaxPeriod)
  | taxImprovingRetro
  | mandatoryReq247
  | criminalMitigatingArt10
  deriving Repr, DecidableEq

/--
  Минимально допустимая дата вступления акта в силу с момента опубликования `pub`.
  Для ухудшающих налоговых норм (п. 1 ст. 5 НК РФ) требуется одновременно:
  (1) истечение 1 месяца со дня опубликования (`addOneMonth pub` уже истёк, т.е. `nextDay (addOneMonth pub)`),
  (2) 1-е число очередного налогового периода на или после этой даты (`periodStartOnOrAfter`).
-/
def minLegalEntry (pub : ValidDate) : EntryRegime → ValidDate
  | .generalFz5 => addDays pub 11
  | .taxWorseningArt5 p => periodStartOnOrAfter p (nextDay (addOneMonth pub))
  | .taxImprovingRetro => pub
  | .mandatoryReq247 => nearestWindow247 (addDays pub 90)
  | .criminalMitigatingArt10 => pub

theorem le_minLegalEntry (pub : ValidDate) (reg : EntryRegime) :
    pub.toYMD ≤ (minLegalEntry pub reg).toYMD := by
  cases reg with
  | generalFz5 => exact toYMD_le_addDays pub 11
  | taxWorseningArt5 p =>
      have h1 := toYMD_lt_addOneMonth pub
      have h2 := toYMD_lt_nextDay (addOneMonth pub)
      have h3 := le_periodStartOnOrAfter p (nextDay (addOneMonth pub))
      exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans h1 h2)) h3
  | taxImprovingRetro => exact Nat.le_refl _
  | mandatoryReq247 =>
      exact Nat.le_trans (toYMD_le_addDays pub 90) (le_nearestWindow247 (addDays pub 90))
  | criminalMitigatingArt10 => exact Nat.le_refl _

theorem taxWorsening_entryIsPeriodBoundary (pub : ValidDate) (p : TaxPeriod) :
    isPeriodStart p (minLegalEntry pub (.taxWorseningArt5 p)) = true ∧
    (addOneMonth pub).toYMD < (minLegalEntry pub (.taxWorseningArt5 p)).toYMD := by
  constructor
  · exact isPeriodStart_periodStartOnOrAfter p (nextDay (addOneMonth pub))
  · exact Nat.lt_of_lt_of_le (toYMD_lt_nextDay (addOneMonth pub))
      (le_periodStartOnOrAfter p (nextDay (addOneMonth pub)))

structure ActMetadata where
  actId             : String
  kind              : NpaKind
  regime            : EntryRegime
  adoptedDate       : ValidDate
  publishedDate     : Option ValidDate
  minyustRegNo      : Option String := none
  declaredEffective : Option ValidDate := none
  repealedDate      : Option ValidDate := none
  eoOrder           : Nat := 0
  emergencyEx247    : Bool := false
  blockedByKsArt79  : Bool := false
  deriving Repr, DecidableEq

def effectiveFromOfPub (a : ActMetadata) (pub : ValidDate) : ValidDate :=
  match a.regime with
  | .generalFz5 =>
      match a.declaredEffective with
      | none => minLegalEntry pub .generalFz5
      | some dec => maxDate pub dec
  | .taxWorseningArt5 p =>
      let floor := minLegalEntry pub (.taxWorseningArt5 p)
      match a.declaredEffective with
      | none => floor
      | some dec => maxDate floor dec
  | .taxImprovingRetro => pub
  | .mandatoryReq247 =>
      let floor := if a.emergencyEx247 then pub else minLegalEntry pub .mandatoryReq247
      match a.declaredEffective with
      | none => floor
      | some dec =>
          if a.emergencyEx247 then maxDate floor dec
          else nearestWindow247 (maxDate floor dec)
  | .criminalMitigatingArt10 =>
      match a.declaredEffective with
      | none => pub
      | some dec => maxDate pub dec

/-- Вычисление реальной даты начала действия акта с учётом конституционных и законных шлюзов. -/
def effectiveFrom? (a : ActMetadata) : Option ValidDate :=
  match a.publishedDate with
  | none => none
  | some pub =>
      if a.kind == .foivOrder && a.minyustRegNo.isNone then none
      else if a.kind == .internationalTreaty && a.blockedByKsArt79 then none
      else some (effectiveFromOfPub a pub)

theorem pub_le_effectiveFrom (a : ActMetadata) (pub eff : ValidDate)
    (hPub : a.publishedDate = some pub)
    (hEff : effectiveFrom? a = some eff) :
    pub.toYMD ≤ eff.toYMD := by
  unfold effectiveFrom? at hEff
  rw [hPub] at hEff
  dsimp only at hEff
  split at hEff
  · contradiction
  · split at hEff
    · contradiction
    · injection hEff with hEq
      subst hEq
      unfold effectiveFromOfPub
      cases hReg : a.regime with
      | generalFz5 =>
          dsimp only
          cases a.declaredEffective with
          | none => exact toYMD_le_addDays pub 11
          | some dec => exact left_le_maxDate pub dec
      | taxWorseningArt5 p =>
          dsimp only
          have hMin := le_minLegalEntry pub (.taxWorseningArt5 p)
          cases a.declaredEffective with
          | none => exact hMin
          | some dec => exact Nat.le_trans hMin (left_le_maxDate _ dec)
      | taxImprovingRetro =>
          exact Nat.le_refl _
      | mandatoryReq247 =>
          cases hEx : a.emergencyEx247 <;> cases hDec : a.declaredEffective
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_minLegalEntry pub .mandatoryReq247
          · rename_i dec
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans
              (Nat.le_trans (le_minLegalEntry pub .mandatoryReq247) (left_le_maxDate _ dec))
              (le_nearestWindow247 _)
          · simp only [↓reduceIte]
            exact Nat.le_refl _
          · rename_i dec
            simp only [↓reduceIte]
            exact left_le_maxDate pub dec
      | criminalMitigatingArt10 =>
          dsimp only
          cases a.declaredEffective with
          | none => exact Nat.le_refl _
          | some dec => exact left_le_maxDate pub dec

def isActEffectiveOn (a : ActMetadata) (d : ValidDate) : Bool :=
  match effectiveFrom? a with
  | none => false
  | some eff =>
      let notRepealed :=
        match a.repealedDate with
        | none => true
        | some rep => d.toYMD < rep.toYMD
      decide (eff.toYMD ≤ d.toYMD) && notRepealed

def violatesEntryFloor (a : ActMetadata) : Bool :=
  match a.publishedDate with
  | none => true
  | some pub =>
      if a.kind == .foivOrder && a.minyustRegNo.isNone then true
      else
        match a.regime, a.declaredEffective with
        | .generalFz5, some dec => dec.toYMD < pub.toYMD
        | .taxWorseningArt5 p, some dec => dec.toYMD < (minLegalEntry pub (.taxWorseningArt5 p)).toYMD
        | .mandatoryReq247, some dec =>
            (!a.emergencyEx247) &&
              (dec.toYMD < (minLegalEntry pub .mandatoryReq247).toYMD || !(isWindow247 dec))
        | _, _ => false

theorem notEffectiveBeforePublication (a : ActMetadata) (pub d : ValidDate)
    (hPub : a.publishedDate = some pub) (hBefore : d.toYMD < pub.toYMD) :
    isActEffectiveOn a d = false := by
  unfold isActEffectiveOn
  cases hEff : effectiveFrom? a with
  | none => rfl
  | some eff =>
      have hPubLe := pub_le_effectiveFrom a pub eff hPub hEff
      have hNot : ¬ (eff.toYMD ≤ d.toYMD) := by omega
      simp [hNot]

theorem foivWithoutMinyustVoid (a : ActMetadata)
    (hKind : a.kind = .foivOrder) (hNoReg : a.minyustRegNo = none) :
    ∀ d : ValidDate, isActEffectiveOn a d = false := by
  intro d
  unfold isActEffectiveOn effectiveFrom?
  cases a.publishedDate with
  | none => rfl
  | some pub => simp [hKind, hNoReg]

theorem notEffectiveOnOrAfterRepeal (a : ActMetadata) (rep d : ValidDate)
    (hRep : a.repealedDate = some rep) (hAfter : rep.toYMD ≤ d.toYMD) :
    isActEffectiveOn a d = false := by
  unfold isActEffectiveOn
  cases effectiveFrom? a with
  | none => rfl
  | some eff =>
      have hNot : ¬ (d.toYMD < rep.toYMD) := by omega
      simp [hRep, hNot]

theorem taxNotEffectiveBeforeArt5Floor (a : ActMetadata) (p : TaxPeriod)
    (pub d : ValidDate) (hPub : a.publishedDate = some pub)
    (hReg : a.regime = .taxWorseningArt5 p)
    (hEarly : d.toYMD < (minLegalEntry pub (.taxWorseningArt5 p)).toYMD) :
    isActEffectiveOn a d = false := by
  unfold isActEffectiveOn
  cases hEff : effectiveFrom? a with
  | none => rfl
  | some eff =>
      have hFloorLe : (minLegalEntry pub (.taxWorseningArt5 p)).toYMD ≤ eff.toYMD := by
        unfold effectiveFrom? at hEff
        rw [hPub] at hEff
        dsimp only at hEff
        split at hEff
        · contradiction
        · split at hEff
          · contradiction
          · injection hEff with hEq
            subst hEq
            simp only [effectiveFromOfPub, hReg]
            cases a.declaredEffective with
            | none => exact Nat.le_refl _
            | some dec => exact left_le_maxDate _ dec
      have hNot : ¬ (eff.toYMD ≤ d.toYMD) := by omega
      simp [hNot]

theorem mandatory247OnlyAfterWindow (a : ActMetadata) (pub d : ValidDate)
    (hPub : a.publishedDate = some pub)
    (hReg : a.regime = .mandatoryReq247)
    (hNoEx : a.emergencyEx247 = false)
    (hEarly : d.toYMD < (nearestWindow247 (addDays pub 90)).toYMD) :
    isActEffectiveOn a d = false := by
  have hEarly' : d.toYMD < (minLegalEntry pub .mandatoryReq247).toYMD := hEarly
  unfold isActEffectiveOn
  cases hEff : effectiveFrom? a with
  | none => rfl
  | some eff =>
      have hFloorLe : (minLegalEntry pub .mandatoryReq247).toYMD ≤ eff.toYMD := by
        unfold effectiveFrom? at hEff
        rw [hPub] at hEff
        dsimp only at hEff
        by_cases h1 : (a.kind == .foivOrder && a.minyustRegNo.isNone) = true
        · simp [h1] at hEff
        · by_cases h2 : (a.kind == .internationalTreaty && a.blockedByKsArt79) = true
          · simp [h1, h2] at hEff
          · simp [h1, h2] at hEff
            subst hEff
            simp only [effectiveFromOfPub, hReg, hNoEx, Bool.false_eq_true, ↓reduceIte]
            cases a.declaredEffective with
            | none => exact Nat.le_refl _
            | some dec => exact Nat.le_trans (left_le_maxDate _ dec) (le_nearestWindow247 _)
      have hNot : ¬ (eff.toYMD ≤ d.toYMD) := by omega
      simp [hNot]

/-- Ч. 1 ст. 3 № 247-ФЗ: без чрезвычайного исключения реальная дата вступления обязательных
    требований всегда попадает в регуляторное окно (1 марта или 1 сентября). -/
theorem mandatory247_effectiveIsWindow (a : ActMetadata) (eff : ValidDate)
    (hReg : a.regime = .mandatoryReq247)
    (hNoEx : a.emergencyEx247 = false)
    (hEff : effectiveFrom? a = some eff) :
    isWindow247 eff = true := by
  unfold effectiveFrom? at hEff
  cases hPub : a.publishedDate with
  | none => simp [hPub] at hEff
  | some pub =>
      rw [hPub] at hEff
      dsimp only at hEff
      by_cases h1 : (a.kind == .foivOrder && a.minyustRegNo.isNone) = true
      · simp [h1] at hEff
      · by_cases h2 : (a.kind == .internationalTreaty && a.blockedByKsArt79) = true
        · simp [h1, h2] at hEff
        · simp [h1, h2] at hEff
          subst hEff
          unfold effectiveFromOfPub
          simp only [hReg, hNoEx, Bool.false_eq_true, ↓reduceIte]
          cases a.declaredEffective with
          | none => exact isWindow247_nearestWindow247 (addDays pub 90)
          | some dec => exact isWindow247_nearestWindow247 _

/-- Структурированное сравнение санкций по ст. 10 УК РФ (обратная сила смягчающего закона). -/
inductive SanctionKind where
  | fine
  | correctionalWork
  | imprisonment
  deriving Repr, DecidableEq

structure SanctionRange where
  kind     : SanctionKind
  maxUnits : Nat
  deriving Repr, DecidableEq

inductive SanctionOrder where
  | firstLighterOrEqual
  | secondStrictlyLighter
  | incomparableRequiresCourt
  deriving Repr, DecidableEq

def compareSanctions (atAct later : SanctionRange) : SanctionOrder :=
  if atAct.kind != later.kind then .incomparableRequiresCourt
  else if later.maxUnits < atAct.maxUnits then .secondStrictlyLighter
  else .firstLighterOrEqual

inductive Art10Selection where
  | chosen (s : SanctionRange)
  | requiresCourtComparison (atAct later : SanctionRange)
  deriving Repr, DecidableEq

def selectArt10Sanction (atAct later : SanctionRange) : Art10Selection :=
  match compareSanctions atAct later with
  | .firstLighterOrEqual => .chosen atAct
  | .secondStrictlyLighter => .chosen later
  | .incomparableRequiresCourt => .requiresCourtComparison atAct later

theorem selectArt10Sanction_neverWorsens (atAct later chosen : SanctionRange)
    (h : selectArt10Sanction atAct later = .chosen chosen) :
    chosen.kind = atAct.kind ∧ chosen.maxUnits ≤ atAct.maxUnits := by
  unfold selectArt10Sanction compareSanctions at h
  by_cases hk : atAct.kind = later.kind
  · have hNe : (atAct.kind != later.kind) = false := by simp [hk]
    by_cases hlt : later.maxUnits < atAct.maxUnits
    · simp [hNe, hlt] at h
      subst h
      exact ⟨hk.symm, Nat.le_of_lt hlt⟩
    · simp [hNe, hlt] at h
      subst h
      exact ⟨rfl, Nat.le_refl _⟩
  · have hNe : (atAct.kind != later.kind) = true := bne_iff_ne.mpr hk
    simp [hNe] at h

#guard (minLegalEntry (ValidDate.mk! 2025 11 28) (.taxWorseningArt5 .year)).toYMD = 20260101
#guard (minLegalEntry (ValidDate.mk! 2025 11 30) (.taxWorseningArt5 .year)).toYMD = 20260101
#guard (minLegalEntry (ValidDate.mk! 2025 12 1) (.taxWorseningArt5 .year)).toYMD = 20270101
#guard (minLegalEntry (ValidDate.mk! 2025 12 1) (.taxWorseningArt5 .quarter)).toYMD = 20260401
#guard (minLegalEntry (ValidDate.mk! 2025 12 1) (.taxWorseningArt5 .month)).toYMD = 20260201
#guard (minLegalEntry (ValidDate.mk! 2025 12 5) (.taxWorseningArt5 .year)).toYMD = 20270101
#guard (minLegalEntry (ValidDate.mk! 2025 1 31) (.taxWorseningArt5 .month)).toYMD = 20250301

end RFLaw.Core.Temporal
