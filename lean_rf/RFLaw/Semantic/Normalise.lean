/-
  RFLaw.Semantic.Normalise — Идемпотентная нормализация N1–N4 списков условий в IR права РФ.
  Главная теорема: `normRule_idempotent` (0 `sorry`, без `Mathlib`).
-/

import RFLaw.Semantic.IR

namespace RFLaw.Semantic

def simplifyWithNeg (neg : Bool) : CondRF → CondRF
  | .not u => simplifyWithNeg (!neg) u
  | .fact code desc => if neg then .not (.fact code desc) else .fact code desc
  | .hartBoundary name ref => if neg then .not (.hartBoundary name ref) else .hartBoundary name ref

def simplifyCond (u : CondRF) : CondRF :=
  simplifyWithNeg false u

theorem simplifyCond_pol (u : CondRF) (b : Bool) :
    simplifyWithNeg false (simplifyWithNeg b u) = simplifyWithNeg b u := by
  induction u generalizing b with
  | fact c d => cases b <;> rfl
  | hartBoundary i n => cases b <;> rfl
  | not u ih => exact ih (!b)

theorem simplifyCond_idem (u : CondRF) :
    simplifyCond (simplifyCond u) = simplifyCond u :=
  simplifyCond_pol u false

#guard simplifyCond (.not (.not (.fact "A" "a"))) = .fact "A" "a"
#guard simplifyCond (.not (.not (.not (.fact "A" "a")))) = .not (.fact "A" "a")

def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

def cmpNatList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmpNat x y with
      | .eq => cmpNatList xs ys
      | o => o

def condToCode : CondRF → List Nat
  | .fact c d => 1 :: (c.toList.map Char.toNat ++ [0] ++ d.toList.map Char.toNat)
  | .hartBoundary n r => 2 :: (n.toList.map Char.toNat ++ [0] ++ r.toList.map Char.toNat)
  | .not u => 3 :: condToCode u

theorem cmpNat_refl (a : Nat) : cmpNat a a = .eq := by
  simp [cmpNat]

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [cmpNat, h1, h2] <;> omega

theorem cmpNat_lt_gt (a b : Nat) : cmpNat a b = .lt ↔ cmpNat b a = .gt := by
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [cmpNat, h1, h2] <;> omega

theorem cmpNatList_lt_gt (xs ys : List Nat) : cmpNatList xs ys = .lt ↔ cmpNatList ys xs = .gt := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [cmpNatList]
  | cons x xs ih =>
      cases ys with
      | nil => simp [cmpNatList]
      | cons y ys =>
          unfold cmpNatList
          cases hx : cmpNat x y with
          | lt => simp [(cmpNat_lt_gt x y).mp hx]
          | gt => simp [(cmpNat_lt_gt y x).mpr hx]
          | eq =>
              have hxy : x = y := (cmpNat_eq_iff x y).mp hx
              subst hxy
              rw [cmpNat_refl]
              exact ih ys

def strictAsc : List CondRF → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => (cmpNatList (condToCode a) (condToCode b) == .lt) && strictAsc (b :: tl)

def insertCanon (x : CondRF) : List CondRF → List CondRF
  | [] => [x]
  | hd :: tl =>
      match cmpNatList (condToCode x) (condToCode hd) with
      | .eq => hd :: tl
      | .lt => x :: hd :: tl
      | .gt => hd :: insertCanon x tl

def canonConds : List CondRF → List CondRF
  | [] => []
  | x :: xs => insertCanon x (canonConds xs)

theorem strictAsc_insertCanon (x : CondRF) (xs : List CondRF)
    (hSort : strictAsc xs = true) :
    strictAsc (insertCanon x xs) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      cases tl with
      | nil =>
          unfold insertCanon
          cases hcmp : cmpNatList (condToCode x) (condToCode hd) with
          | eq => rfl
          | lt => simp [strictAsc, hcmp]
          | gt =>
              have hBack : cmpNatList (condToCode hd) (condToCode x) = .lt :=
                (cmpNatList_lt_gt _ _).mpr hcmp
              unfold insertCanon
              simp [strictAsc, hBack]
      | cons b tl2 =>
          simp only [strictAsc, Bool.and_eq_true, beq_iff_eq] at hSort
          rcases hSort with ⟨hHdB, hTail⟩
          have ihTail := ih hTail
          unfold insertCanon
          cases hcmp : cmpNatList (condToCode x) (condToCode hd) with
          | eq => simp [strictAsc, hHdB, hTail]
          | lt => simp [strictAsc, hcmp, hHdB, hTail]
          | gt =>
              have hHdX : cmpNatList (condToCode hd) (condToCode x) = .lt :=
                (cmpNatList_lt_gt _ _).mpr hcmp
              unfold insertCanon at ihTail ⊢
              cases hcmp2 : cmpNatList (condToCode x) (condToCode b) with
              | eq =>
                  simp only [hcmp2] at ihTail ⊢
                  simp [strictAsc, hHdB, hTail]
              | lt =>
                  simp only [hcmp2] at ihTail ⊢
                  simp [strictAsc, hHdX, hcmp2, hTail]
              | gt =>
                  simp only [hcmp2] at ihTail ⊢
                  simp [strictAsc, hHdB, ihTail]

theorem canonConds_strictAsc (xs : List CondRF) :
    strictAsc (canonConds xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact strictAsc_insertCanon x (canonConds xs) ih

theorem insertCanon_of_head (hd : CondRF) (tl : List CondRF)
    (hSort : strictAsc (hd :: tl) = true) :
    insertCanon hd tl = hd :: tl := by
  cases tl with
  | nil => rfl
  | cons b tl2 =>
      simp only [strictAsc, Bool.and_eq_true, beq_iff_eq] at hSort
      unfold insertCanon
      rw [hSort.1]

theorem canonConds_of_strictAsc (xs : List CondRF) (hSort : strictAsc xs = true) :
    canonConds xs = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      have hTail : strictAsc tl = true := by
        cases tl with
        | nil => rfl
        | cons b tl2 =>
            simp only [strictAsc, Bool.and_eq_true] at hSort
            exact hSort.2
      unfold canonConds
      rw [ih hTail]
      exact insertCanon_of_head hd tl hSort

theorem canonConds_idem (xs : List CondRF) :
    canonConds (canonConds xs) = canonConds xs :=
  canonConds_of_strictAsc (canonConds xs) (canonConds_strictAsc xs)

def normCondList (xs : List CondRF) : List CondRF :=
  canonConds (xs.map simplifyCond)

def normRule (r : RuleIR) : RuleIR :=
  { r with
    conditions := normCondList r.conditions,
    exceptions := normCondList r.exceptions }

theorem simplifyCond_mem_insert (u : CondRF) (xs : List CondRF)
    (hAll : ∀ z ∈ xs, simplifyCond z = z) (hU : simplifyCond u = u) :
    ∀ z ∈ insertCanon u xs, simplifyCond z = z := by
  induction xs with
  | nil =>
      intro z hz
      simp [insertCanon] at hz
      subst hz
      exact hU
  | cons hd tl ih =>
      intro z hz
      have hHd : simplifyCond hd = hd := hAll hd (by simp)
      have hTl : ∀ w ∈ tl, simplifyCond w = w := fun w hw => hAll w (by simp [hw])
      unfold insertCanon at hz
      cases hcmp : cmpNatList (condToCode u) (condToCode hd) with
      | eq => rw [hcmp] at hz; exact hAll z hz
      | lt =>
          rw [hcmp] at hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hU
          · exact hAll z (List.mem_cons.mpr hz)
      | gt =>
          rw [hcmp] at hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hHd
          · exact ih hTl z hz

theorem canonConds_keeps_simplified (xs : List CondRF)
    (hAll : ∀ z ∈ xs, simplifyCond z = z) :
    ∀ z ∈ canonConds xs, simplifyCond z = z := by
  induction xs with
  | nil => intro z hz; simp [canonConds] at hz
  | cons hd tl ih =>
      have hHd := hAll hd (by simp)
      have hTl : ∀ w ∈ tl, simplifyCond w = w := fun w hw => hAll w (by simp [hw])
      exact simplifyCond_mem_insert hd (canonConds tl) (ih hTl) hHd

theorem map_id_of_fixed (xs : List CondRF) (hAll : ∀ z ∈ xs, simplifyCond z = z) :
    xs.map simplifyCond = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp [hAll hd (by simp), ih (fun z hz => hAll z (by simp [hz]))]

theorem normCondList_idem (xs : List CondRF) :
    normCondList (normCondList xs) = normCondList xs := by
  unfold normCondList
  have hMap : ∀ z ∈ xs.map simplifyCond, simplifyCond z = z := by
    intro z hz
    simp at hz
    rcases hz with ⟨a, _, rfl⟩
    exact simplifyCond_idem a
  have hKeep := canonConds_keeps_simplified (xs.map simplifyCond) hMap
  rw [map_id_of_fixed _ hKeep]
  exact canonConds_idem _

/-- Главная теорема: нормализация 8-факторного IR строго идемпотентна (`0 sorry`). -/
theorem normRule_idempotent (r : RuleIR) :
    normRule (normRule r) = normRule r := by
  unfold normRule
  simp [normCondList_idem]

end RFLaw.Semantic
