namespace RFLaw.Mechanism

/-!
# Механизм-дизайн налогового законодательства (Tax Trilemma)

Доказательства фундаментальных свойств налоговых шкал (все суммы — в копейках `Nat`):
1. `tax_trilemma_impossibility`: никакая строго прогрессивная налоговая шкала не является
   устойчивой к дроблению (`SplitProof`).
2. `flatPlusFixed_splitProof`: плоская ставка плюс фиксированный барьер (`fixedKop ≥ 1`)
   обладает свойством `SplitProof`.
3. `cliffVat_violates_netMonotone` и `cliffVat_massive_splitting_gain`: действующая пороговая
   (cliff) шкала НДС на УСН 425-ФЗ нарушает монотонность чистого дохода и порождает
   арбитраж дробления.
4. `marginalScale_netMonotone` и `marginalScale_splitProofWithCost`: универсальная бесшовная
   маржинальная шкала `marginalScaleKop` (с единым целочисленным делением `/ 10000`) сохраняет
   монотонность чистого дохода (`NetMonotone`) при `sumDeltaBps bs ≤ 10000` и ограничивает
   максимальную выгоду от дробления известной конструктивной константой `capNum bs / 10000 + 2`.
-/

/-- Налог не конфискационен: сумма налога не превышает налоговую базу. -/
def NonConfiscatory (T : Nat → Nat) : Prop :=
  ∀ x : Nat, T x ≤ x

/-- Монотонность чистого дохода (отсутствие «налоговых обрывов»):
    рост валовой выручки не уменьшает чистый остаток после уплаты налога. -/
def NetMonotone (T : Nat → Nat) : Prop :=
  ∀ x y : Nat, x ≤ y → x - T x ≤ y - T y

/-- Иммунитет к дроблению (субаддитивность): разбиение базы на две компании
    не снижает совокупный налог. -/
def SplitProof (T : Nat → Nat) : Prop :=
  ∀ x y : Nat, T (x + y) ≤ T x + T y

/-- Ограниченная стимуляция дробления с фиксированным верхним порогом выгоды `cost`. -/
def SplitProofWithCost (T : Nat → Nat) (cost : Nat) : Prop :=
  ∀ x y : Nat, T (x + y) ≤ T x + T y + cost

/-- Строгая прогрессивность (рост средней налоговой ставки `T(x)/x < T(y)/y`). -/
def StrictlyProgressive (T : Nat → Nat) : Prop :=
  ∀ x y : Nat, 0 < x → x < y → T x * y < T y * x

private theorem div_add_le (a b d : Nat) (hd : 0 < d) :
    (a + b) / d ≤ a / d + b / d + 1 := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.div_add_mod b d
  have h3 := Nat.div_add_mod (a + b) d
  have hm1 := Nat.mod_lt a hd
  have hm2 := Nat.mod_lt b hd
  have hMul : d * ((a + b) / d) < d * (a / d + b / d + 2) := by
    have hDist : d * (a / d + b / d + 2) = d * (a / d) + d * (b / d) + d + d := by
      simp [Nat.mul_add]
      omega
    omega
  have hLt : (a + b) / d < a / d + b / d + 2 := Nat.lt_of_mul_lt_mul_left hMul
  omega

private theorem div_add3_le (a b c d : Nat) (hd : 0 < d) :
    (a + b + c) / d ≤ a / d + b / d + c / d + 2 := by
  have hd1 := div_add_le (a + b) c d hd
  have hd2 := div_add_le a b d hd
  omega

/-- Универсальная теорема о трилемме налогового механизма:
    невозможна шкала, одновременно строго прогрессивная по средней ставке и полностью
    нечувствительная к дроблению. -/
theorem tax_trilemma_impossibility (T : Nat → Nat) :
    ¬ (StrictlyProgressive T ∧ SplitProof T) := by
  rintro ⟨hProg, hSplit⟩
  have hLT : T 1 * 2 < T 2 * 1 := hProg 1 2 (by omega) (by omega)
  have hLe : T 2 ≤ T 1 + T 1 := by simpa using hSplit 1 1
  omega

/-- Плоская ставка в базисных пунктах с фиксированным барьером (например, минимальным
    административным порогом `fixedKop ≥ 1`). -/
def flatPlusFixed (fixedKop rateBps x : Nat) : Nat :=
  fixedKop + (x * rateBps) / 10000

/-- Плоская ставка с ненулевым фиксированным барьером устойчива к дроблению. -/
theorem flatPlusFixed_splitProof (fixedKop rateBps : Nat) (hFixed : 1 ≤ fixedKop) :
    SplitProof (flatPlusFixed fixedKop rateBps) := by
  intro x y
  unfold flatPlusFixed
  have hMul : (x + y) * rateBps = x * rateBps + y * rateBps := Nat.add_mul x y rateBps
  rw [hMul]
  have hDiv := div_add_le (x * rateBps) (y * rateBps) 10000 (by omega)
  omega

/-- Пороговая (cliff) модель НДС на УСН по 425-ФЗ (ставки 0% / 5% / 7% на весь оборот
    при переходе границ 20 млн ₽ и 272.5 млн ₽). -/
def cliffVatKop (revKop : Nat) : Nat :=
  if revKop ≤ 2_000_000_000 then 0
  else if revKop ≤ 27_250_000_000 then (revKop * 500) / 10000
  else (revKop * 700) / 10000

/-- Пороговый НДС 425-ФЗ нарушает монотонность чистого дохода при пересечении 20 млн ₽. -/
theorem cliffVat_violates_netMonotone : ¬ NetMonotone cliffVatKop := by
  intro hMono
  have hEx := hMono 2_000_000_000 2_000_000_100 (by omega)
  revert hEx
  decide

/-- Пороговый НДС 425-ФЗ создаёт выигрыш от дробления более 1 млн ₽ даже на границе 20+20 млн ₽. -/
theorem cliffVat_massive_splitting_gain :
    ∃ x y : Nat, cliffVatKop (x + y) ≥ cliffVatKop x + cliffVatKop y + 100_000_000 := by
  refine ⟨2_000_000_000, 2_000_000_000, ?_⟩
  decide

/-- Числитель универсальной маржинальной шкалы до деления на 10000:
    каждая ступень `(threshold, deltaBps)` добавляет `deltaBps` к маржинальной ставке
    сверх порога `threshold`. -/
def marginalScaleNum (bs : List (Nat × Nat)) (x : Nat) : Nat :=
  match bs with
  | [] => 0
  | (th, db) :: rest => (x - th) * db + marginalScaleNum rest x

/-- Маржинальный налог в копейках с единым целочисленным делением `/ 10000`. -/
def marginalScaleKop (bs : List (Nat × Nat)) (x : Nat) : Nat :=
  marginalScaleNum bs x / 10000

/-- Сумма маржинальных приращений ставки по всем ступеням (в базисных пунктах). -/
def sumDeltaBps (bs : List (Nat × Nat)) : Nat :=
  match bs with
  | [] => 0
  | (_, db) :: rest => db + sumDeltaBps rest

/-- Постоянная верхняя оценка выигрыша от дробления в числителе (`∑ th_i * Δbps_i`). -/
def capNum (bs : List (Nat × Nat)) : Nat :=
  match bs with
  | [] => 0
  | (th, db) :: rest => th * db + capNum rest

theorem marginalScaleNum_inc (bs : List (Nat × Nat)) {x y : Nat} (hxy : x ≤ y) :
    marginalScaleNum bs y ≤ marginalScaleNum bs x + (y - x) * sumDeltaBps bs := by
  induction bs with
  | nil => simp [marginalScaleNum]
  | cons p rest ih =>
      rcases p with ⟨th, db⟩
      simp only [marginalScaleNum, sumDeltaBps]
      have hSub : y - th ≤ (x - th) + (y - x) := by omega
      have hLayer : (y - th) * db ≤ (x - th) * db + (y - x) * db := by
        have h1 : (y - th) * db ≤ ((x - th) + (y - x)) * db := Nat.mul_le_mul_right db hSub
        have h2 : ((x - th) + (y - x)) * db = (x - th) * db + (y - x) * db :=
          Nat.add_mul (x - th) (y - x) db
        omega
      have hMulSum : (y - x) * (db + sumDeltaBps rest) =
          (y - x) * db + (y - x) * sumDeltaBps rest :=
        Nat.mul_add (y - x) db (sumDeltaBps rest)
      omega

/-- Главная теорема бесшовности: любая маржинальная шкала с суммой приращений ставки
    `sumDeltaBps bs ≤ 10000` (≤ 100%) гарантирует `NetMonotone` для всех `x ≤ y : Nat`. -/
theorem marginalScale_netMonotone (bs : List (Nat × Nat)) (hSum : sumDeltaBps bs ≤ 10000) :
    NetMonotone (marginalScaleKop bs) := by
  intro x y hxy
  unfold marginalScaleKop
  have hInc := marginalScaleNum_inc bs hxy
  have hMul : (y - x) * sumDeltaBps bs ≤ (y - x) * 10000 :=
    Nat.mul_le_mul_left (y - x) hSum
  have hBound : marginalScaleNum bs y ≤ marginalScaleNum bs x + (y - x) * 10000 := by omega
  have hDivLe : marginalScaleNum bs y / 10000 ≤
      (marginalScaleNum bs x + (y - x) * 10000) / 10000 :=
    Nat.div_le_div_right hBound
  have hDivExact : (marginalScaleNum bs x + (y - x) * 10000) / 10000 =
      marginalScaleNum bs x / 10000 + (y - x) :=
    Nat.add_mul_div_right (marginalScaleNum bs x) (y - x) (by omega)
  omega

theorem marginalScaleNum_split (bs : List (Nat × Nat)) (x y : Nat) :
    marginalScaleNum bs (x + y) ≤
      marginalScaleNum bs x + marginalScaleNum bs y + capNum bs := by
  induction bs with
  | nil => simp [marginalScaleNum, capNum]
  | cons p rest ih =>
      rcases p with ⟨th, db⟩
      simp only [marginalScaleNum, capNum]
      have hSub : x + y - th ≤ (x - th) + (y - th) + th := by omega
      have hLayer : (x + y - th) * db ≤ ((x - th) + (y - th) + th) * db :=
        Nat.mul_le_mul_right db hSub
      have hDist : ((x - th) + (y - th) + th) * db =
          (x - th) * db + (y - th) * db + th * db := by
        simp [Nat.add_mul]
      omega

/-- Главная теорема об ограниченном арбитраже: выгода от разбиения оборота при произвольной
    маржинальной шкале `bs` строго ограничена сверху константой `capNum bs / 10000 + 2`. -/
theorem marginalScale_splitProofWithCost (bs : List (Nat × Nat)) :
    SplitProofWithCost (marginalScaleKop bs) (capNum bs / 10000 + 2) := by
  intro x y
  unfold marginalScaleKop
  have h1 : marginalScaleNum bs (x + y) / 10000 ≤
      (marginalScaleNum bs x + marginalScaleNum bs y + capNum bs) / 10000 :=
    Nat.div_le_div_right (marginalScaleNum_split bs x y)
  have h2 := div_add3_le (marginalScaleNum bs x) (marginalScaleNum bs y) (capNum bs) 10000 (by omega)
  omega

/-- Бесшовная маржинальная альтернатива НДС-шкале 2026: 0% до 20 млн ₽,
    5% с превышения 20 млн ₽, +2% (= 7% маржинальных) с превышения 272.5 млн ₽. -/
def seamlessVatBrackets2026 : List (Nat × Nat) :=
  [(2_000_000_000, 500), (27_250_000_000, 200)]

def seamlessVatKop (revKop : Nat) : Nat :=
  marginalScaleKop seamlessVatBrackets2026 revKop

theorem seamlessVat2026_netMonotone : NetMonotone seamlessVatKop :=
  marginalScale_netMonotone seamlessVatBrackets2026 (by decide)

theorem seamlessVat2026_splitBound : SplitProofWithCost seamlessVatKop 645_000_002 :=
  marginalScale_splitProofWithCost seamlessVatBrackets2026

end RFLaw.Mechanism
