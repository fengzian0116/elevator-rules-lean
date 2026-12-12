import Model
namespace Elevator.Route
open Floor

/- Ground or home is a terminal living exit. The model grants no exit
   certificate for a return to a boundary zone or an unspecified outcome. -/
inductive Place where
  | descending | ascending | ground | home | boundary | unresolved
  deriving Repr, DecidableEq
open Place

structure Ride where
  down : Nat
  up : Nat
  clearStairs : Bool
  otherSuccess : Bool

def elapsed (r : Ride) := r.down + r.up

/-- The two car legs are exogenous. The passenger cannot read a clock. -/
def position (r : Ride) (t : Nat) : Place :=
  if t < r.down then descending else if t < elapsed r then ascending else ground

structure Plan where
  first : Option Floor
  quiet : Bool  -- no interaction, remain occupied with memories
  stairsIfClear : Bool

def destination (p : Plan) (r : Ride) (t : Nat) : Place :=
  match p.first with
  | some six => if p.quiet then position r t else unresolved
  | some one => if r.clearStairs && p.stairsIfClear then home else unresolved
  | some two => boundary
  | some three | some five => if r.otherSuccess then home else unresolved
  | _ => unresolved

def exits (p : Plan) (r : Ride) (cap : Nat) : Prop :=
  ∃ t ≤ cap, destination p r t = ground ∨ destination p r t = home

def chooseSix : Plan := ⟨some six, true, false⟩
def chooseOne : Plan := ⟨some one, true, true⟩

theorem arrival_iff (r : Ride) (t : Nat) :
    position r t = ground ↔ elapsed r ≤ t := by
  unfold position elapsed
  split <;> simp <;> omega

theorem six_iff (r : Ride) (cap : Nat) :
    exits chooseSix r cap ↔ elapsed r ≤ cap := by
  constructor
  · rintro ⟨t, ht, h | h⟩
    · exact Nat.le_trans ((arrival_iff ..).mp h) ht
    · change position r t = home at h
      unfold position at h
      split at h
      · contradiction
      · split at h <;> contradiction
  · intro h
    exact ⟨cap, Nat.le_refl _, Or.inl ((arrival_iff ..).mpr h)⟩

theorem one_iff (r : Ride) (cap : Nat) :
    exits chooseOne r cap ↔ r.clearStairs = true := by
  cases h : r.clearStairs <;> simp [exits, destination, chooseOne, h]
  exact ⟨cap, Nat.le_refl _⟩

def Wins (panel : List Floor) (limit cap : Nat) (p : Plan) : Prop :=
  (∃ f ∈ eligible panel, p.first = some f) ∧
  ∀ r, elapsed r ≤ limit → exits p r cap

/-- The only unconditional mechanical return within the model is the
    two-leg route. In the blocking world all other branches may fail. -/
theorem certain_iff (panel : List Floor) (limit cap : Nat) :
    (∃ p, Wins panel limit cap p) ↔ six ∈ panel ∧ limit ≤ cap := by
  constructor
  · rintro ⟨⟨key, q, s⟩, ⟨f, hf, heq⟩, all⟩
    change key = some f at heq
    subst key
    let adverse : Ride := ⟨limit, 0, false, false⟩
    have h := all adverse (by simp [elapsed, adverse])
    cases f <;> try simp [exits, destination, adverse] at h
    have mem := (List.mem_filter.mp hf).1
    refine ⟨mem, ?_⟩
    obtain ⟨t, le, hit⟩ := h
    cases q <;> simp [position, elapsed] at hit
    split at hit <;> simp_all <;> omega
  · rintro ⟨has, enough⟩
    exact ⟨chooseSix, ⟨six, by simp [eligible, has], rfl⟩,
      fun r hr => (six_iff r cap).mpr (Nat.le_trans hr enough)⟩

theorem no_record_guarantee (panel : List Floor) (cap : Nat) :
    ¬ ∃ p, ∀ L, Wins panel L cap p := by
  rintro ⟨p,h⟩
  have := ((certain_iff panel (cap+1) cap).mp ⟨p,h _⟩).2
  omega

theorem best_six (xs : List Floor) (h : six ∈ xs) : best (eligible xs) = some six := by
  have mem : six ∈ eligible xs := by simp [eligible, h]
  have hs := best_spec (eligible xs)
  cases b : best (eligible xs) with
  | none => rw [b] at hs; change eligible xs = [] at hs; simp [hs] at mem
  | some i =>
    rw [b] at hs
    change Top (eligible xs) i at hs
    have e := hs.2 six mem
    cases i <;> simp [nominal] at *

end Elevator.Route
