module
public import Weighted.Claws

/-! Take one less than the largest independent neighborhood,
with a floor of one. A fan lists exactly the leaves that remain
after forgetting one chosen leaf of an induced star. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} {G : Graph V} {S D : Finset V} {v a b : V}

open scoped Classical in
noncomputable def canonical (G : Graph V) (S : Finset V) (v : V) : ℕ :=
  max 1 ((S.powerset.filter (Fan G S v)).sup Finset.card)

lemma canonical_one (G : Graph V) (S : Finset V) (v : V) : 1 ≤ canonical G S v :=
  le_max_left _ _

lemma Fan.bound (f : Fan G S v D) : D.card ≤ canonical G S v := by
  classical
  exact (le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr f.sub,f⟩)).trans
    (le_max_right _ _)

lemma canonical_le (n : ℕ) (p : 1 ≤ n) (h : ∀ D, Fan G S v D → D.card ≤ n) :
    canonical G S v ≤ n := by
  classical
  apply max_le p
  exact Finset.sup_le fun D k => h D (mem_filter.mp k).2

lemma canonical_large (h : 1 < canonical G S v) :
    ∃ D, Fan G S v D ∧ D.card = canonical G S v := by
  classical
  by_contra no
  have u := canonical_le (G := G) (S := S) (v := v) (canonical G S v-1) (by omega)
    (fun D f => by
      have n : D.card ≠ canonical G S v := fun t => no ⟨D,f,t⟩
      have := f.bound
      omega)
  omega

lemma Fan.size (f : Fan G S v D) : D.card+2 ≤ S.card := by
  classical
  obtain ⟨y,j,n,e,_⟩ := f.extra
  have k : v ∉ D := fun i => G.loop _ (f.adj v i)
  have b := card_le_card (insert_subset f.center (insert_subset j f.sub))
  rw [card_insert_of_notMem (by simp [edge_ne e,k]),card_insert_of_notMem n] at b
  exact b

theorem linear_bound (G : Graph V) (S : Finset V) (v : V) :
    canonical G S v ≤ max 1 (S.card-2) := by
  apply canonical_le _ (le_max_left _ _)
  intro D f
  have := f.size
  omega

lemma Fan.dominated (f : Fan G S v D) (h : Clean G S) (m : 2 ≤ D.card) (i : a ∈ D) :
    ¬Step G S a v := by
  classical
  obtain ⟨b,j,d⟩ : ∃ b ∈ D, a ≠ b := by
    by_contra! no
    have b := card_le_card (show D ⊆ {a} from fun x k => mem_singleton.mpr (no _ k).symm)
    rw [card_singleton] at b
    omega
  obtain ⟨y,k⟩ := f.claw i j d
  exact h _ _ _ _ k

theorem pointwise_minimal [DecidableEq V] {w : V → ℝ}
    (unit : ∀ x ∈ S, 1 ≤ w x) (e : Hereditary G w S) (m : v ∈ S) :
    (canonical G S v : ℝ) ≤ w v := by
  have p : Positive w S := fun x k => lt_of_lt_of_le zero_lt_one (unit _ k)
  by_cases t : 1 < canonical G S v
  · obtain ⟨D,f,k⟩ := canonical_large t
    rw [← k]
    calc
      (D.card : ℝ) = ∑ _x ∈ D, (1 : ℝ) := by simp
      _ ≤ mass w D := sum_le_sum fun x j => unit x (f.sub j)
      _ ≤ w v := (star_test p).mp e v D f
  · have t' : canonical G S v = 1 := le_antisymm (le_of_not_gt t) (canonical_one _ _ _)
    rw [t',Nat.cast_one]
    exact unit _ m

end Weighted
