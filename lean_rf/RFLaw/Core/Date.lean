/-
  RFLaw.Core.Date — Зависимый тип валидной григорианской даты `ValidDate`,
  точная календарная арифметика (ст. 191–193 ГК РФ, ст. 6.1 НК РФ),
  границы налоговых периодов и перенос выходных/праздничных дней.
  Строго stdlib-only (без Mathlib), совместимо с Lean 4.24.0.
-/

namespace RFLaw.Core.Date

def isLeapYear (y : Nat) : Bool :=
  (y % 400 == 0) || ((y % 4 == 0) && (y % 100 != 0))

def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 then 31
  else 30

theorem daysInMonth_ge_28 (y m : Nat) : 28 ≤ daysInMonth y m := by
  unfold daysInMonth
  repeat (first | omega | split)

theorem daysInMonth_le_31 (y m : Nat) : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  repeat (first | omega | split)

structure ValidDate where
  year       : Nat
  month      : Nat
  day        : Nat
  hMonthLow  : 1 ≤ month
  hMonthHigh : month ≤ 12
  hDayLow    : 1 ≤ day
  hDayHigh   : day ≤ daysInMonth year month

namespace ValidDate

@[ext]
theorem ext {a b : ValidDate}
    (hy : a.year = b.year) (hm : a.month = b.month) (hd : a.day = b.day) : a = b := by
  cases a; cases b
  simp only at hy hm hd
  subst hy; subst hm; subst hd
  rfl

instance : DecidableEq ValidDate := fun a b =>
  if hy : a.year = b.year then
    if hm : a.month = b.month then
      if hd : a.day = b.day then
        isTrue (ValidDate.ext hy hm hd)
      else isFalse (fun h => hd (congrArg ValidDate.day h))
    else isFalse (fun h => hm (congrArg ValidDate.month h))
  else isFalse (fun h => hy (congrArg ValidDate.year h))

def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

def pad4 (n : Nat) : String :=
  if n < 10 then s!"000{n}"
  else if n < 100 then s!"00{n}"
  else if n < 1000 then s!"0{n}"
  else toString n

def toIsoString (d : ValidDate) : String :=
  s!"{pad4 d.year}-{pad2 d.month}-{pad2 d.day}"

instance : Repr ValidDate where
  reprPrec d _ := Std.Format.text (toIsoString d)

instance : ToString ValidDate where
  toString := toIsoString

def toYMD (d : ValidDate) : Nat :=
  d.year * 10000 + d.month * 100 + d.day

theorem toYMD_injective (a b : ValidDate) (h : a.toYMD = b.toYMD) : a = b := by
  have haM1 := a.hMonthLow
  have haM2 := a.hMonthHigh
  have haD1 := a.hDayLow
  have haD2 := Nat.le_trans a.hDayHigh (daysInMonth_le_31 a.year a.month)
  have hbM1 := b.hMonthLow
  have hbM2 := b.hMonthHigh
  have hbD1 := b.hDayLow
  have hbD2 := Nat.le_trans b.hDayHigh (daysInMonth_le_31 b.year b.month)
  unfold toYMD at h
  have hy : a.year = b.year := by omega
  have hm : a.month = b.month := by omega
  have hd : a.day = b.day := by omega
  exact ValidDate.ext hy hm hd

instance : LE ValidDate where
  le a b := a.toYMD ≤ b.toYMD

instance : LT ValidDate where
  lt a b := a.toYMD < b.toYMD

instance : DecidableRel (· ≤ · : ValidDate → ValidDate → Prop) :=
  fun a b => inferInstanceAs (Decidable (a.toYMD ≤ b.toYMD))

instance : DecidableRel (· < · : ValidDate → ValidDate → Prop) :=
  fun a b => inferInstanceAs (Decidable (a.toYMD < b.toYMD))

def ofYMD? (y m d : Nat) : Option ValidDate :=
  if hm1 : 1 ≤ m then
    if hm2 : m ≤ 12 then
      if hd1 : 1 ≤ d then
        if hd2 : d ≤ daysInMonth y m then
          some ⟨y, m, d, hm1, hm2, hd1, hd2⟩
        else none
      else none
    else none
  else none

def ofNat? (ymd : Nat) : Option ValidDate :=
  ofYMD? (ymd / 10000) ((ymd % 10000) / 100) (ymd % 100)

private def splitByDash (s : String) : List String :=
  s.splitOn "-"

def parseIso? (s : String) : Option ValidDate :=
  match splitByDash s.trim with
  | [ys, ms, ds] =>
      if ys.length == 4 && ms.length == 2 && ds.length == 2 then
        match ys.toNat?, ms.toNat?, ds.toNat? with
        | some y, some m, some d => ofYMD? y m d
        | _, _, _ => none
      else none
  | _ => none

def mk! (y m d : Nat)
    (hm1 : 1 ≤ m := by decide)
    (hm2 : m ≤ 12 := by decide)
    (hd1 : 1 ≤ d := by decide)
    (hd2 : d ≤ daysInMonth y m := by decide) : ValidDate :=
  ⟨y, m, d, hm1, hm2, hd1, hd2⟩

end ValidDate

open ValidDate

private theorem one_le_daysInMonth (y m : Nat) : 1 ≤ daysInMonth y m :=
  Nat.le_trans (by decide : 1 ≤ 28) (daysInMonth_ge_28 y m)

def nextDay (d : ValidDate) : ValidDate :=
  if hd : d.day < daysInMonth d.year d.month then
    ⟨d.year, d.month, d.day + 1, d.hMonthLow, d.hMonthHigh, by omega, by omega⟩
  else if hm : d.month < 12 then
    ⟨d.year, d.month + 1, 1, by omega, by omega, by decide, one_le_daysInMonth d.year (d.month + 1)⟩
  else
    ⟨d.year + 1, 1, 1, by decide, by decide, by decide, one_le_daysInMonth (d.year + 1) 1⟩

theorem toYMD_lt_nextDay (d : ValidDate) : d.toYMD < (nextDay d).toYMD := by
  have hm1 := d.hMonthLow
  have hm2 := d.hMonthHigh
  have hd1 := d.hDayLow
  have hd2 := Nat.le_trans d.hDayHigh (daysInMonth_le_31 d.year d.month)
  unfold nextDay toYMD
  split
  · simp only; omega
  · split
    · simp only; omega
    · simp only; omega

def rawValid (y m d : Nat) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

def nextDayRaw (y m d : Nat) : Nat × Nat × Nat :=
  if d < daysInMonth y m then (y, m, d + 1)
  else if m < 12 then (y, m + 1, 1)
  else (y + 1, 1, 1)

theorem nextDayRaw_valid (y m d : Nat) (h : rawValid y m d) :
    let r := nextDayRaw y m d
    rawValid r.1 r.2.1 r.2.2 := by
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  unfold nextDayRaw rawValid
  split
  · simp only; exact ⟨hm1, hm2, by omega, by omega⟩
  · split
    · simp only; exact ⟨by omega, by omega, by decide, one_le_daysInMonth y (m + 1)⟩
    · simp only; exact ⟨by decide, by decide, by decide, one_le_daysInMonth (y + 1) 1⟩

theorem nextDayRaw_lt (y m d : Nat) (h : rawValid y m d) :
    let r := nextDayRaw y m d
    y * 10000 + m * 100 + d < r.1 * 10000 + r.2.1 * 100 + r.2.2 := by
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  have hLe31 := Nat.le_trans hd2 (daysInMonth_le_31 y m)
  unfold nextDayRaw
  split
  · simp only; omega
  · split
    · simp only; omega
    · simp only; omega

def addDaysRaw (y m d : Nat) : Nat → Nat × Nat × Nat
  | 0 => (y, m, d)
  | n + 1 =>
      let r := nextDayRaw y m d
      addDaysRaw r.1 r.2.1 r.2.2 n

theorem addDaysRaw_valid (y m d n : Nat) (h : rawValid y m d) :
    let r := addDaysRaw y m d n
    rawValid r.1 r.2.1 r.2.2 := by
  induction n generalizing y m d with
  | zero => exact h
  | succ k ih => exact ih _ _ _ (nextDayRaw_valid y m d h)

theorem addDaysRaw_le (y m d n : Nat) (h : rawValid y m d) :
    let r := addDaysRaw y m d n
    y * 10000 + m * 100 + d ≤ r.1 * 10000 + r.2.1 * 100 + r.2.2 := by
  induction n generalizing y m d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      have hStep := nextDayRaw_lt y m d h
      have hV := nextDayRaw_valid y m d h
      exact Nat.le_trans (Nat.le_of_lt hStep) (ih _ _ _ hV)

def addDays (d : ValidDate) (n : Nat) : ValidDate :=
  let r := addDaysRaw d.year d.month d.day n
  have hV := addDaysRaw_valid d.year d.month d.day n ⟨d.hMonthLow, d.hMonthHigh, d.hDayLow, d.hDayHigh⟩
  ⟨r.1, r.2.1, r.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2⟩

theorem toYMD_le_addDays (d : ValidDate) (n : Nat) : d.toYMD ≤ (addDays d n).toYMD :=
  addDaysRaw_le d.year d.month d.day n ⟨d.hMonthLow, d.hMonthHigh, d.hDayLow, d.hDayHigh⟩

def addOneMonth (d : ValidDate) : ValidDate :=
  if hm : d.month < 12 then
    let y' := d.year
    let m' := d.month + 1
    let maxD := daysInMonth y' m'
    let day' := min d.day maxD
    have h1 : 1 ≤ day' := by
      have h28 := daysInMonth_ge_28 y' m'
      have hd1 := d.hDayLow
      omega
    have h2 : day' ≤ maxD := Nat.min_le_right _ _
    ⟨y', m', day', by omega, by omega, h1, h2⟩
  else
    let y' := d.year + 1
    let m' := 1
    let maxD := daysInMonth y' m'
    let day' := min d.day maxD
    have h1 : 1 ≤ day' := by
      have h28 := daysInMonth_ge_28 y' m'
      have hd1 := d.hDayLow
      omega
    have h2 : day' ≤ maxD := Nat.min_le_right _ _
    ⟨y', m', day', by decide, by decide, h1, h2⟩

theorem toYMD_lt_addOneMonth (d : ValidDate) : d.toYMD < (addOneMonth d).toYMD := by
  have hm1 := d.hMonthLow
  have hm2 := d.hMonthHigh
  have hd1 := d.hDayLow
  have hd2 := Nat.le_trans d.hDayHigh (daysInMonth_le_31 d.year d.month)
  unfold addOneMonth toYMD
  split
  · rename_i hm
    have hGe := daysInMonth_ge_28 d.year (d.month + 1)
    simp only
    omega
  · rename_i hm
    have hGe := daysInMonth_ge_28 (d.year + 1) 1
    simp only
    omega

inductive TaxPeriod where
  | month
  | quarter
  | year
  deriving Repr, DecidableEq

def isPeriodStart (p : TaxPeriod) (d : ValidDate) : Bool :=
  match p with
  | .month => d.day == 1
  | .quarter => d.day == 1 && (d.month == 1 || d.month == 4 || d.month == 7 || d.month == 10)
  | .year => d.day == 1 && d.month == 1

def periodStartOnOrAfter (p : TaxPeriod) (d : ValidDate) : ValidDate :=
  match p with
  | .month =>
      if h1 : d.day == 1 then d
      else if hm : d.month < 12 then
        ⟨d.year, d.month + 1, 1, by omega, by omega, by decide, one_le_daysInMonth d.year (d.month + 1)⟩
      else
        ⟨d.year + 1, 1, 1, by decide, by decide, by decide, one_le_daysInMonth (d.year + 1) 1⟩
  | .quarter =>
      if isPeriodStart .quarter d then d
      else if d.month ≤ 3 then
        ⟨d.year, 4, 1, by decide, by decide, by decide, one_le_daysInMonth d.year 4⟩
      else if d.month ≤ 6 then
        ⟨d.year, 7, 1, by decide, by decide, by decide, one_le_daysInMonth d.year 7⟩
      else if d.month ≤ 9 then
        ⟨d.year, 10, 1, by decide, by decide, by decide, one_le_daysInMonth d.year 10⟩
      else
        ⟨d.year + 1, 1, 1, by decide, by decide, by decide, one_le_daysInMonth (d.year + 1) 1⟩
  | .year =>
      if d.month == 1 && d.day == 1 then d
      else ⟨d.year + 1, 1, 1, by decide, by decide, by decide, one_le_daysInMonth (d.year + 1) 1⟩

theorem le_periodStartOnOrAfter (p : TaxPeriod) (d : ValidDate) :
    d.toYMD ≤ (periodStartOnOrAfter p d).toYMD := by
  have hm1 := d.hMonthLow
  have hm2 := d.hMonthHigh
  have hd1 := d.hDayLow
  have hd2 := Nat.le_trans d.hDayHigh (daysInMonth_le_31 d.year d.month)
  cases p
  · simp only [periodStartOnOrAfter]
    split
    · exact Nat.le_refl _
    · split <;> (unfold toYMD; simp only; omega)
  · simp only [periodStartOnOrAfter]
    split
    · exact Nat.le_refl _
    · split
      · unfold toYMD; simp only; omega
      · split
        · unfold toYMD; simp only; omega
        · split
          · unfold toYMD; simp only; omega
          · unfold toYMD; simp only; omega
  · simp only [periodStartOnOrAfter]
    split
    · exact Nat.le_refl _
    · unfold toYMD; simp only; omega

theorem isPeriodStart_periodStartOnOrAfter (p : TaxPeriod) (d : ValidDate) :
    isPeriodStart p (periodStartOnOrAfter p d) = true := by
  cases p
  · simp only [periodStartOnOrAfter]
    split
    · rename_i h; simpa [isPeriodStart] using h
    · split <;> simp [isPeriodStart]
  · simp only [periodStartOnOrAfter]
    split
    · rename_i h; exact h
    · split
      · simp [isPeriodStart]
      · split
        · simp [isPeriodStart]
        · split
          · simp [isPeriodStart]
          · simp [isPeriodStart]
  · simp only [periodStartOnOrAfter]
    split
    · rename_i h
      simp [isPeriodStart] at h ⊢
      exact ⟨h.2, h.1⟩
    · simp [isPeriodStart]

private def sakamotoOffset (m : Nat) : Nat :=
  match m with
  | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5
  | 5 => 0 | 6 => 3 | 7 => 5 | 8 => 1
  | 9 => 4 | 10 => 6 | 11 => 2 | _ => 4

/-- День недели по алгоритму Сакамото: 0 = Вс, 1 = Пн, ..., 5 = Пт, 6 = Сб. -/
def dayOfWeek (d : ValidDate) : Nat :=
  let y := if d.month < 3 then d.year - 1 else d.year
  (y + y / 4 - y / 100 + y / 400 + sakamotoOffset d.month + d.day) % 7

def isWeekend (d : ValidDate) : Bool :=
  let w := dayOfWeek d
  w == 0 || w == 6

/-- Перенос срока на ближайший следующий рабочий день (ст. 193 ГК РФ, п. 7 ст. 6.1 НК РФ). -/
def shiftToNextWorkingDay (holidays : List Nat) (d : ValidDate) (fuel : Nat := 31) : ValidDate :=
  match fuel with
  | 0 => d
  | k + 1 =>
      if isWeekend d || (d.toYMD ∈ holidays) then
        shiftToNextWorkingDay holidays (nextDay d) k
      else d

theorem toYMD_le_shiftToNextWorkingDay (holidays : List Nat) (d : ValidDate) (fuel : Nat) :
    d.toYMD ≤ (shiftToNextWorkingDay holidays d fuel).toYMD := by
  induction fuel generalizing d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      unfold shiftToNextWorkingDay
      split
      · exact Nat.le_trans (Nat.le_of_lt (toYMD_lt_nextDay d)) (ih (nextDay d))
      · exact Nat.le_refl _

#guard (addDays (mk! 2024 2 25) 5).toYMD = 20240301
#guard (addDays (mk! 2025 2 25) 5).toYMD = 20250302
#guard (addOneMonth (mk! 2024 1 31)).toYMD = 20240229
#guard dayOfWeek (mk! 2025 11 28) = 5  -- Пятница
#guard dayOfWeek (mk! 2026 1 1) = 4    -- Четверг
#guard dayOfWeek (mk! 2026 11 25) = 3  -- Среда
#guard (shiftToNextWorkingDay [20260101, 20260102] (mk! 2026 1 1)).toYMD = 20260105

end RFLaw.Core.Date
