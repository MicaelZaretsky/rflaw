/-
  RFLaw.Semantic.FamilySec39 — Аксиоматическая теорема невозможности для п. 2 ст. 39 СК РФ
  (замена тавтологии v1 на честный конфликт 3 правовых принципов: полнота раздела,
  жилищные интересы детей и учёт вклада супруга) + корректный учёт брачного договора
  по ст. 40, 42 СК РФ и базовая позитивная презумпция равенства по п. 1 ст. 39 СК РФ.
-/

namespace RFLaw.Semantic.FamilySec39

structure ShareSplit where
  share0 : Nat
  share1 : Nat
  deriving Repr, DecidableEq

structure MarriageCase where
  totalEstate       : Nat
  contrib0          : Nat
  minorKidsWith1    : Nat
  housingNeedPerKid : Nat
  deriving Repr, DecidableEq

/-- Аксиома 1 (полнота раздела): всё общее имущество распределяется между супругами без остатка. -/
def SumToTotal (f : MarriageCase → ShareSplit) : Prop :=
  ∀ c : MarriageCase, (f c).share0 + (f c).share1 = c.totalEstate

/-- Аксиома 2 (интересы несовершеннолетних детей, п. 2 ст. 39 СК РФ):
    если общего имущества хватает на жилищный минимум детей с родителем 1, доля 1 не меньше него. -/
def ChildHousingFloor (f : MarriageCase → ShareSplit) : Prop :=
  ∀ c : MarriageCase,
    c.minorKidsWith1 * c.housingNeedPerKid ≤ c.totalEstate →
    (f c).share1 ≥ c.minorKidsWith1 * c.housingNeedPerKid

/-- Аксиома 3 (защита собственности при доминирующем вкладе, ст. 35 Конституции РФ):
    если вклад супруга 0 составляет ≥ 80% имущества, его доля не может упасть ниже половины его вклада. -/
def ContributionFloor (f : MarriageCase → ShareSplit) : Prop :=
  ∀ c : MarriageCase,
    10 * c.contrib0 ≥ 8 * c.totalEstate →
    2 * (f c).share0 ≥ c.contrib0

/--
  Главная теорема о пределе алгоритмизации оценочных балансирующих норм (п. 2 ст. 39 СК РФ):
  три естественных правовых принципа совместно невыполнимы никакой детерминированной функцией `f`.
  Судья обязан *взвешивать* конкурирующие ценности ex post, а не исполнять жёсткую формулу.
-/
theorem art39p2_axioms_inconsistent :
    ¬ ∃ f : MarriageCase → ShareSplit,
      SumToTotal f ∧ ChildHousingFloor f ∧ ContributionFloor f := by
  rintro ⟨f, hSum, hChild, hContrib⟩
  let c : MarriageCase :=
    { totalEstate := 10_000_000, contrib0 := 9_000_000,
      minorKidsWith1 := 2, housingNeedPerKid := 3_000_000 }
  have h1 := hSum c
  have h2 := hChild c (by decide)
  have h3 := hContrib c (by decide)
  dsimp only [c] at h1 h2 h3
  omega

/-- Позитивная презумпция равенства (п. 1 ст. 39 СК РФ) и приоритет брачного договора (ст. 40, 42 СК РФ). -/
def equalSplitArt39p1 (c : MarriageCase) : ShareSplit :=
  { share0 := c.totalEstate / 2, share1 := c.totalEstate - c.totalEstate / 2 }

def splitWithPrenup (c : MarriageCase) (prenup : Option ShareSplit) : ShareSplit :=
  match prenup with
  | some p => p
  | none   => equalSplitArt39p1 c

theorem art39p1_equalSplit_valid : SumToTotal equalSplitArt39p1 := by
  intro c
  simp only [equalSplitArt39p1]
  have hHalf : c.totalEstate / 2 ≤ c.totalEstate := Nat.div_le_self _ _
  omega

theorem splitWithPrenup_honorsContract (c : MarriageCase) (p : ShareSplit) :
    splitWithPrenup c (some p) = p := rfl

end RFLaw.Semantic.FamilySec39
