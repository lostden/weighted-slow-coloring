module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Weighted slow coloring and the induced-star test.
This statement file is independent of the proofs in Weighted.Queries.
The score and chromatic sum are compared in excess of one charge per
vertex. Every graph and position is finite where it is played. -/
@[expose] public section
namespace Weighted
open Finset

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V : Type*}

def Free (G : Graph V) (A : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ¬G.Adj x y

def Proper (G : Graph V) (S : Finset V) (c : V → ℕ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → G.Adj x y → c x ≠ c y

def mass (w : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, w x

/-- Colors start at zero and give the excess over one mark per vertex. -/
def cost (d : V → ℝ) (S : Finset V) (c : V → ℕ) : ℝ := ∑ x ∈ S, c x • d x

def Positive (w : V → ℝ) (S : Finset V) := ∀ x ∈ S, 0 < w x

/-- The leaves D together with one spare leaf form an independent
neighborhood of v within the position S. -/
structure Fan (G : Graph V) (S : Finset V) (v : V) (D : Finset V) : Prop where
  center : v ∈ S
  sub : D ⊆ S
  free : Free G D
  adj : ∀ x ∈ D, G.Adj v x
  extra : ∃ y ∈ S, y ∉ D ∧ G.Adj v y ∧ ∀ x ∈ D, ¬G.Adj y x

def Local (G : Graph V) (w d : V → ℝ) (S : Finset V) : Prop :=
  ∀ v D, Fan G S v D → mass w D ≤ d v

def Budget (G : Graph V) (w d : V → ℝ) (S : Finset V) : Prop :=
  Positive w S ∧ (∀ x ∈ S, w x ≤ d x) ∧ Local G w d S

/-- Lister forces the lower inequality for one mark. Painter forces
the upper inequality for every mark. The charge is exactly the weight
of the marked vertices not removed in the round. -/
inductive Value {V : Type*} [DecidableEq V] (G : Graph V) (w : V → ℝ) :
    Finset V → ℝ → Prop
  | empty : Value G w ∅ 0
  | play {S : Finset V} {b : ℝ} (val : Finset V → ℝ)
      (rest : ∀ I ⊆ S, I.Nonempty → Value G w (S \ I) (val I))
      (mark : ∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
        b ≤ mass w (M \ I) + val I)
      (answer : ∀ M ⊆ S, M.Nonempty →
        ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ mass w (M \ I) + val I ≤ b) : Value G w S b

section Games
variable [DecidableEq V]

/-- Equality of the game value and the minimum coloring cost, in excess units. -/
def Agrees (G : Graph V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∃ b, Value G w S b ∧ (∃ c, Proper G S c ∧ cost w S c = b) ∧
    ∀ c, Proper G S c → b ≤ cost w S c

def Hereditary (G : Graph V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, Agrees G w T

end Games

def Apart (G : Graph V) (a b : V) := a ≠ b ∧ ¬G.Adj a b

structure Step (G : Graph V) (S : Finset V) (x y : V) : Prop where
  here : x ∈ S
  there : y ∈ S
  edge : G.Adj x y
  witness : ∃ t ∈ S, G.Adj x t ∧ Apart G y t

structure Claw (G : Graph V) (S : Finset V) (v a b c : V) : Prop where
  root : v ∈ S
  first : a ∈ S
  second : b ∈ S
  third : c ∈ S
  va : G.Adj v a
  vb : G.Adj v b
  vc : G.Adj v c
  ab : Apart G a b
  ac : Apart G a c
  bc : Apart G b c

/-- No center with three independent neighbors admits a fifth
vertex that misses the center and hits at least one of those neighbors.
According to whether it hits one, two or three, these are precisely the
chair (fork), the banner, and K_{2,3}. -/
def Clean (G : Graph V) (S : Finset V) : Prop :=
  ∀ v a b c, Claw G S v a b c → ¬Step G S a v

open scoped Classical in
noncomputable def canonical (G : Graph V) (S : Finset V) (v : V) : ℕ :=
  max 1 ((S.powerset.filter (Fan G S v)).sup Finset.card)

open scoped Classical in
/-- Independence number of the open neighborhood. -/
noncomputable def width (G : Graph V) (S : Finset V) (v : V) : ℕ :=
  (S.powerset.filter (fun A => Free G A ∧ ∀ a ∈ A, G.Adj v a)).sup Finset.card

open scoped Classical in
/-- Vertices next to v and outside the closed neighborhood of y. -/
noncomputable def region (G : Graph V) (S : Finset V) (v y : V) : Finset V :=
  S.filter (fun x => G.Adj v x ∧ Apart G y x)

def Queries (G : Graph V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ y ∈ S, G.Adj v y →
    ∃ A ⊆ region G S v y, Free G A ∧ mass w A ≤ w v ∧
      ∀ B ⊆ region G S v y, Free G B → mass w B ≤ mass w A

section
variable [DecidableEq V] {G : Graph V} {S : Finset V} {w : V → ℝ} {b e : ℝ}

/-- The max-min recurrence has a value. -/
theorem has_value (G : Graph V) (w : V → ℝ) (S : Finset V) :
    ∃ b, Value G w S b := by sorry

/-- No two different values satisfy the recurrence. -/
theorem unique_value (v : Value G w S b) (u : Value G w S e) : b = e := by sorry

end

section
variable [DecidableEq V] {G : Graph V} {S : Finset V} {w d : V → ℝ} {b : ℝ} {c : V → ℕ}

/-- Some proper coloring costs at most the optimal game excess. -/
theorem all_mark (v : Value G w S b) : ∃ c, Proper G S c ∧ cost w S c ≤ b := by sorry

/-- With the stated local budgets, any proper coloring gives an upper bound. -/
theorem weighted_bound (h : Budget G w d S) (k : Proper G S c) (v : Value G w S b) :
    b ≤ cost d S c := by sorry

end

section
variable [DecidableEq V] {G : Graph V} {S : Finset V} {w : V → ℝ}

/-- The induced-star test is necessary and sufficient. -/
theorem star_test (h : Positive w S) : Hereditary G w S ↔ Local G w w S := by sorry

end

section
variable {G : Graph V} {S : Finset V} [DecidableEq V]

/-- The three forbidden five-vertex configurations characterize feasibility. -/
theorem characterization :
    (∃ w : V → ℝ, Positive w S ∧ Hereditary G w S) ↔ Clean G S := by sorry

/-- The canonical integer weights give hereditary equality on every feasible graph. -/
theorem canonical_works (h : Clean G S) :
    Hereditary G (fun x => canonical G S x) S := by sorry

end

section
variable {G : Graph V} {S : Finset V} {v : V}

/-- The canonical weights are at most max(1,n-2). -/
theorem linear_bound (G : Graph V) (S : Finset V) (v : V) :
    canonical G S v ≤ max 1 (S.card-2) := by sorry

/-- The canonical weight is one less than the neighborhood independence number, floored at one. -/
theorem formula (G : Graph V) (m : v ∈ S) :
    canonical G S v = max 1 (width G S v - 1) := by sorry

/-- They are pointwise least among all admissible real weights at least one. -/
theorem pointwise_minimal [DecidableEq V] {w : V → ℝ}
    (unit : ∀ x ∈ S, 1 ≤ w x) (e : Hereditary G w S) (m : v ∈ S) :
    (canonical G S v : ℝ) ≤ w v := by sorry

end

section
variable {G : Graph V} {S : Finset V} [DecidableEq V]

/-- For unit weights, hereditary equality is equivalent to being claw-free. -/
theorem unit_weights :
    Hereditary G (fun _ => 1) S ↔ ∀ v a b c, ¬Claw G S v a b c := by sorry

end

section
variable [DecidableEq V] {G : Graph V} {S : Finset V} {w : V → ℝ}

/-- For fixed weights the condition reduces to one weighted independent-set test per oriented edge. -/
theorem independent_queries (p : Positive w S) : Hereditary G w S ↔ Queries G w S := by sorry

end
end Weighted
