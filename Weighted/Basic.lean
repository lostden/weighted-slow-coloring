module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! Vertex-weighted slow coloring on induced positions. -/
@[expose] public section
namespace Weighted
open Finset

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V : Type*} [DecidableEq V] {G : Graph V} {S A B M I : Finset V}
  {x y : V} {w d : V → ℝ}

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

omit [DecidableEq V] in
lemma Free.sub (f : Free G A) (s : B ⊆ A) : Free G B :=
  fun _ i _ j => f (s i) (s j)

omit [DecidableEq V] in
lemma Fan.mono (h : Fan G A x B) (s : A ⊆ S) : Fan G S x B := by
  obtain ⟨y,i,e⟩ := h.extra
  exact ⟨s h.center,h.sub.trans s,h.free,h.adj,y,s i,e⟩

omit [DecidableEq V] in
lemma Positive.sub (h : Positive w S) (s : A ⊆ S) : Positive w A :=
  fun _ i => h _ (s i)

omit [DecidableEq V] in
lemma Budget.sub (h : Budget G w d S) (s : A ⊆ S) : Budget G w d A :=
  ⟨h.1.sub s,fun _ i => h.2.1 _ (s i),fun x D e => h.2.2 x D (e.mono s)⟩

omit [DecidableEq V] in
lemma mass_pos (h : Positive w S) (s : A ⊆ S) (p : A.Nonempty) : 0 < mass w A :=
  sum_pos (fun i m => h i (s m)) p

omit [DecidableEq V] in
lemma mass_nn (h : Positive w S) (s : A ⊆ S) : 0 ≤ mass w A :=
  sum_nonneg (fun i m => (h i (s m)).le)

omit [DecidableEq V] in
lemma mass_dom (h : Budget G w d S) (s : A ⊆ S) : mass w A ≤ mass d A :=
  sum_le_sum (fun i m => h.2.1 i (s m))

lemma mass_sdiff (w : V → ℝ) (s : A ⊆ S) : mass w (S \ A) + mass w A = mass w S :=
  sum_sdiff s

lemma mass_insert (w : V → ℝ) (n : x ∉ A) : mass w (insert x A) = w x + mass w A := by
  simp [mass,n]

lemma mass_le (h : Positive w S) (a : A ⊆ S) (e : x ∈ A) : w x ≤ mass w A := by
  have g := mass_sdiff w (singleton_subset_iff.mpr e : {x} ⊆ A)
  have l := mass_nn h ((sdiff_subset : A \ {x} ⊆ A).trans a)
  rw [show mass w {x} = w x by simp [mass]] at g
  linarith

omit [DecidableEq V] in
lemma edge_ne (e : G.Adj x y) : x ≠ y := by
  rintro rfl
  exact G.loop x e

end Weighted
