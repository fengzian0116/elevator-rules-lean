import Std

/-! A one-press interpretation of the fiction. Scores are percentage points
printed in the story, not empirical data. Only floors with an affirmative
press clause enter the comparison. No advice about real elevators. -/
namespace Elevator

inductive Floor where
  | six | five | four | three | two | one
  deriving DecidableEq, Repr
open Floor

def nominal : Floor → Nat
  | six => 90 | five => 60 | four => 0 | three => 85 | two => 75 | one => 50

def eligible (panel : List Floor) := panel.filter (· != four)

def compatible (xs : List Floor) : Prop :=
  ∃ key : Option Floor, ∀ f ∈ xs, key = some f

theorem compatible_iff (xs : List Floor) :
    compatible xs ↔ ∀ i ∈ xs, ∀ j ∈ xs, i = j := by
  constructor
  · rintro ⟨k, hk⟩ i hi j hj
    exact Option.some.inj ((hk i hi).symm.trans (hk j hj))
  · intro h
    cases xs with
    | nil => exact ⟨none, by simp⟩
    | cons i xs => exact ⟨some i, fun j hj => congrArg some (h i (by simp) j hj)⟩

def panels : List Floor → List (List Floor)
  | [] => [[]]
  | f :: fs => panels fs ++ (panels fs).map (f :: ·)

def allPanels := panels [six, five, four, three, two, one]
def test (xs : List Floor) := xs.all fun i => xs.all fun j => i == j

theorem test_iff (xs : List Floor) : test xs = true ↔ compatible xs := by
  simp [test, List.all_eq_true, compatible_iff]

theorem census : allPanels.Nodup ∧ allPanels.length = 64 ∧
    (allPanels.filter (fun p => !test (eligible p))).length = 52 ∧
    (allPanels.filter (fun p => (eligible p).isEmpty)).length = 2 := by
  decide +kernel

/-- The best available key. The tie convention preserves the earlier key. -/
def best : List Floor → Option Floor
  | [] => none
  | i :: xs => match best xs with
    | none => some i
    | some j => if nominal j ≤ nominal i then some i else some j

def Top (xs : List Floor) (i : Floor) : Prop :=
  i ∈ xs ∧ ∀ j ∈ xs, nominal j ≤ nominal i

theorem best_spec (xs : List Floor) :
    match best xs with
    | none => xs = []
    | some i => Top xs i := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [best]
    cases e : best xs with
    | none =>
      rw [e] at ih
      change xs = [] at ih
      subst xs
      simp [Top]
    | some j =>
      rw [e] at ih
      change Top xs j at ih
      by_cases hij : nominal j ≤ nominal i
      · simp only [hij, ↓reduceIte]
        refine ⟨by simp, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | h
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih.2 k h) hij
      · simp only [hij, ↓reduceIte]
        refine ⟨List.mem_cons_of_mem _ ih.1, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | h
        · exact Nat.le_of_not_ge hij
        · exact ih.2 k h

def lo (d : Nat) (i : Floor) := nominal i - d
def hi (d : Nat) (i : Floor) := min 100 (nominal i + d)
def Possible (d : Nat) (w : Floor → Nat) : Prop := ∀ i, lo d i ≤ w i ∧ w i ≤ hi d i
def Bound (xs : List Floor) (d : Nat) (i : Floor) (b : Nat) : Prop :=
  ∀ w, Possible d w → ∀ j ∈ xs, w j ≤ w i + b

theorem nonempty (d : Nat) (i : Floor) : lo d i ≤ hi d i := by
  have : nominal i ≤ 100 := by cases i <;> decide
  unfold lo hi
  omega

/-- Independent uncertainty permits the two adverse endpoints at once.
    A competitor cannot simultaneously be the selected key and its rival. -/
theorem bound_iff (xs : List Floor) (d : Nat) (i : Floor) (b : Nat) :
    Bound xs d i b ↔ ∀ j ∈ xs, j ≠ i → hi d j ≤ lo d i + b := by
  constructor
  · intro ok j hj ne
    let w := fun k => if k = i then lo d k else hi d k
    have hw : Possible d w := by
      intro k
      simp only [w]
      split <;> exact (by have := nonempty d k; omega)
    simpa [w, ne] using ok w hw j hj
  · intro h w hw j hj
    by_cases e : j = i
    · subst j; omega
    have := h j hj e
    have := (hw i).1
    have := (hw j).2
    omega

/-- Any bound attained by a rival is also attained by a nominal maximum. -/
theorem minimax {xs : List Floor} {i : Floor} (top : Top xs i)
    (d b : Nat) (k : Floor) (hk : k ∈ xs) (ok : Bound xs d k b) :
    Bound xs d i b := by
  by_cases eq : i = k
  · rwa [eq]
  have edge := (bound_iff ..).mp ok i top.1 eq
  apply (bound_iff ..).mpr
  intro j hj _
  have := top.2 j hj
  have := top.2 k hk
  unfold hi lo at *
  omega

def regret (xs : List Floor) (d : Nat) (i : Floor) :=
  ((xs.filter (· != i)).map fun j => hi d j - lo d i).foldr max 0

private theorem max_iff (xs : List Nat) (b : Nat) :
    xs.foldr max 0 ≤ b ↔ ∀ j ∈ xs, j ≤ b := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [Nat.max_le, ih]

theorem regret_exact (xs : List Floor) (d : Nat) (i : Floor) (b : Nat) :
    regret xs d i ≤ b ↔ Bound xs d i b := by
  rw [bound_iff]
  simp [regret, max_iff]
  constructor
  · intro h j mem ne
    have := h _ j mem ne rfl
    omega
  · rintro j _ x hx ne rfl
    have := j x hx ne
    omega

theorem optimal {xs : List Floor} {i : Floor} (h : best xs = some i)
    (d : Nat) (k : Floor) (hk : k ∈ xs) : i ∈ xs ∧ regret xs d i ≤ regret xs d k := by
  have ht := best_spec xs
  rw [h] at ht
  change Top xs i at ht
  exact ⟨ht.1, (regret_exact ..).mpr (minimax ht d _ k hk
    ((regret_exact ..).mp (Nat.le_refl _)))⟩

theorem threshold (xs : List Floor) (_m : six ∈ xs) (n : three ∈ xs) (d : Nat) :
    Bound xs d six 0 ↔ d ≤ 2 := by
  rw [bound_iff]
  constructor
  · intro h
    have a := h three n (by decide)
    simp [lo, hi, nominal] at a
    omega
  · intro hd j _ ne
    cases j <;> simp [hi, lo, nominal] at * <;> omega

theorem switch :
    regret [six, three] 3 six = 1 ∧ regret [six, three] 3 three = 11 ∧
    best (eligible [four]) = none ∧ best (eligible []) = none := by decide

end Elevator
