/-
  RFLaw.Blanket.CrossGraph — Формальный граф межотраслевых бланкетных зависимостей права РФ:
  обнаружение циклических бланкетов («матрёшек»), висячих ссылок и транзитивного
  нормативного заражения при отмене/отсутствии Минюста в подзаконном звене.
-/

import RFLaw.Blanket.Amendments

namespace RFLaw.Blanket

/-- Направленное бланкетное ребро: норма `srcNorm` отсылает к `targetNorm` (акт `targetAct`,
    отрасль `branch`), причём `isTargetActive = false` фиксирует мёртвый/недействующий адресат. -/
structure BlanketEdge where
  srcNorm        : String
  targetNorm     : String
  targetAct      : String
  branch         : String
  isTargetActive : Bool
  deriving Repr, DecidableEq

abbrev BlanketGraph := List BlanketEdge

/-- Непосредственные бланкетные адресаты нормы `u`. -/
def directAdj (g : BlanketGraph) (u : String) : List String :=
  (g.filter (fun e => e.srcNorm == u)).map (·.targetNorm)

/-- Ограниченная достижимость в графе бланкетных ссылок за не более чем `fuel` переходов. -/
def canReach : Nat → BlanketGraph → String → String → Bool
  | 0, _, u, v => u == v
  | n + 1, g, u, v =>
      if u == v then true
      else (directAdj g u).any (fun w => canReach n g w v)

/-- Обнаружение циклов взаимных или самоссылающихся бланкетных отсылок. -/
def hasCycleIn (g : BlanketGraph) : Bool :=
  g.any (fun e => canReach g.length g e.targetNorm e.srcNorm)

/-- Нормы с прямым разрывом бланкета (`isTargetActive = false`). -/
def danglingNodes (g : BlanketGraph) : List String :=
  (g.filter (fun e => !e.isTargetActive)).map (·.srcNorm)

/-- Все нормы графа, прямо или транзитивно поражённые разрывом бланкета на глубине `≤ fuel`. -/
def cascadeAffectedAt (fuel : Nat) (g : BlanketGraph) : List String :=
  let roots := danglingNodes g
  (g.map (·.srcNorm)).filter (fun u => roots.any (fun d => canReach fuel g u d))

/-- Теорема 1: рефлексивность бланкетной достижимости для произвольного `fuel`. -/
theorem canReach_refl (n : Nat) (g : BlanketGraph) (u : String) :
    canReach n g u u = true := by
  cases n with
  | zero => simp [canReach]
  | succ k => simp [canReach]

/-- Теорема 2: монотонность бланкетной достижимости по бюджету глубины поиска `fuel`. -/
theorem canReach_mono_fuel {n m : Nat} (hnm : n ≤ m) (g : BlanketGraph) (u v : String)
    (h : canReach n g u v = true) :
    canReach m g u v = true := by
  induction n generalizing m u with
  | zero =>
      unfold canReach at h
      have hEq : u = v := beq_iff_eq.mp h
      subst hEq
      exact canReach_refl m g u
  | succ k ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hkm : k ≤ m' := by omega
      unfold canReach at h ⊢
      by_cases huv : u = v
      · simp [huv]
      · have hne : (u == v) = false := beq_false_of_ne huv
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [List.any_eq_true] at h ⊢
        rcases h with ⟨w, hwMem, hwReach⟩
        exact ⟨w, hwMem, ih hkm w hwReach⟩

/-- Теорема 3: наличие ребра `u → w` удлиняет путь достижимости на 1 шаг. -/
theorem canReach_step_left (n : Nat) (g : BlanketGraph) (e : BlanketEdge) (v : String)
    (he : e ∈ g) (hSub : canReach n g e.targetNorm v = true) :
    canReach (n + 1) g e.srcNorm v = true := by
  unfold canReach
  by_cases huv : e.srcNorm = v
  · simp [huv]
  · have hne : (e.srcNorm == v) = false := beq_false_of_ne huv
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [List.any_eq_true]
    refine ⟨e.targetNorm, ?_, hSub⟩
    unfold directAdj
    rw [List.mem_map]
    refine ⟨e, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨he, beq_iff_eq.mpr rfl⟩

/-- Теорема 4: любая самоссылающаяся норма (`src = target`) немедленно фиксируется как цикл. -/
theorem selfLoop_implies_hasCycle (g : BlanketGraph) (e : BlanketEdge)
    (he : e ∈ g) (hLoop : e.targetNorm = e.srcNorm) :
    hasCycleIn g = true := by
  unfold hasCycleIn
  rw [List.any_eq_true]
  refine ⟨e, he, ?_⟩
  rw [hLoop]
  exact canReach_refl g.length g e.srcNorm

/-- Теорема 5: каждая норма с прямым обрывом бланкета попадает в каскад заражения `cascadeAffectedAt`. -/
theorem dangling_in_cascadeAffected (fuel : Nat) (g : BlanketGraph) (e : BlanketEdge)
    (he : e ∈ g) (hBroken : !e.isTargetActive) :
    e.srcNorm ∈ cascadeAffectedAt fuel g := by
  unfold cascadeAffectedAt
  rw [List.mem_filter]
  constructor
  · rw [List.mem_map]
    exact ⟨e, he, rfl⟩
  · rw [List.any_eq_true]
    refine ⟨e.srcNorm, ?_, canReach_refl fuel g e.srcNorm⟩
    unfold danglingNodes
    rw [List.mem_map]
    refine ⟨e, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨he, by simpa using hBroken⟩

/-- Теорема 6 (теорема транзитивного нормативного заражения): если норма `u` ссылается
    на норму `v`, уже поражённую каскадом на глубине `fuel`, то на глубине `fuel + 1`
    поражённой становится и норма `u`. -/
theorem cascadeAffected_closed_backward (fuel : Nat) (g : BlanketGraph) (e : BlanketEdge)
    (he : e ∈ g) (hV : e.targetNorm ∈ cascadeAffectedAt fuel g) :
    e.srcNorm ∈ cascadeAffectedAt (fuel + 1) g := by
  unfold cascadeAffectedAt at hV ⊢
  rw [List.mem_filter] at hV ⊢
  constructor
  · rw [List.mem_map]
    exact ⟨e, he, rfl⟩
  · rcases hV with ⟨_, hAny⟩
    rw [List.any_eq_true] at hAny ⊢
    rcases hAny with ⟨d, hdMem, hdReach⟩
    exact ⟨d, hdMem, canReach_step_left fuel g e d he hdReach⟩

/-- Теорема 7 (декомпозиция омнибуса): разбиение омнибусного пакета на независимые
    отраслевые подпакеты точно сохраняет множество разорванных бланкетных ссылок. -/
theorem omnibus_split_preserves_dangling (g1 g2 : BlanketGraph) :
    danglingNodes (g1 ++ g2) = danglingNodes g1 ++ danglingNodes g2 := by
  unfold danglingNodes
  rw [List.filter_append, List.map_append]

end RFLaw.Blanket
