module
public import Weighted.Expansion

/-! The least admissible weighting and the exact forbidden configurations. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} {G : Graph V} {S : Finset V} {v : V}

open scoped Classical in
/-- Independence number of the open neighborhood. -/
noncomputable def width (G : Graph V) (S : Finset V) (v : V) : ℕ :=
  (S.powerset.filter (fun A => Free G A ∧ ∀ a ∈ A, G.Adj v a)).sup Finset.card

/-- Intrinsic formula for the least weighting with all weights at least one. -/
theorem formula (G : Graph V) (m : v ∈ S) :
    canonical G S v = max 1 (width G S v - 1) := by
  classical
  apply le_antisymm
  · apply canonical_le _ (le_max_left _ _)
    intro D f
    obtain ⟨y,u,n,e,k⟩ := f.extra
    have a : (insert y D).card ≤ width G S v := by
      apply le_sup (f := Finset.card)
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset u f.sub),f.free.insert k,?_⟩
      intro i j
      rcases mem_insert.mp j with rfl|r
      · exact e
      · exact f.adj _ r
    rw [card_insert_of_notMem n] at a
    omega
  · apply max_le (canonical_one _ _ _)
    have u : width G S v ≤ canonical G S v + 1 := by
      apply Finset.sup_le
      intro A i
      obtain ⟨s,f,h⟩ := mem_filter.mp i
      have t := mem_powerset.mp s
      rcases A.eq_empty_or_nonempty with rfl|⟨x,l⟩
      · simp
      have fan : Fan G S v (A.erase x) :=
        ⟨m,(erase_subset _ _).trans t,f.sub (erase_subset _ _),
          fun _ j => h _ (mem_erase.mp j).2,x,t l,notMem_erase x A,h _ l,
          fun _ j => f l (mem_erase.mp j).2⟩
      have z := fan.bound
      rw [card_erase_of_mem l] at z
      omega
    omega

lemma canonical_local (h : Clean G S) :
    Local G (fun x => canonical G S x) (fun x => canonical G S x) S := by
  intro v D f
  classical
  have z (A : Finset V) : (∑ x ∈ A, (canonical G S x : ℝ)) = ↑(∑ x ∈ A, canonical G S x) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A n ih => rw [sum_insert n,sum_insert n,ih,Nat.cast_add]
  change (∑ x ∈ D, (canonical G S x : ℝ)) ≤ (canonical G S v : ℝ)
  rw [z]
  exact Nat.cast_le.mpr (canonical_budget h f)

lemma canonical_pos (G : Graph V) (S : Finset V) : Positive (fun x => canonical G S x) S :=
  fun x _ => Nat.cast_pos.mpr (canonical_one G S x)

variable [DecidableEq V]

/-- The specified weights actually give equality on every induced position. -/
theorem canonical_works (h : Clean G S) :
    Hereditary G (fun x => canonical G S x) S :=
  (star_test (canonical_pos G S)).mpr (canonical_local h)

/-- A graph admits some positive weighting exactly when it has none
of the three forbidden five-vertex configurations. -/
theorem characterization :
    (∃ w : V → ℝ, Positive w S ∧ Hereditary G w S) ↔ Clean G S := by
  constructor
  · rintro ⟨w,p,r⟩
    exact must_be_clean p ((star_test p).mp r)
  · exact fun h => ⟨_,canonical_pos G S,canonical_works h⟩

/-- Ireland's theorem in both directions. -/
theorem unit_weights :
    Hereditary G (fun _ => 1) S ↔ ∀ v a b c, ¬Claw G S v a b c := by
  have p : Positive (fun _ => 1) S := fun _ _ => zero_lt_one
  rw [star_test p]
  constructor
  · intro l v a b c f
    exact (lt_irrefl (1 : ℝ)) (f.lt p l)
  · intro no v D f
    have d : D.card ≤ 1 := by
      apply card_le_one.mpr
      intro a i b j
      by_contra n
      obtain ⟨z,k⟩ := f.claw i j n
      exact no _ _ _ _ k
    simpa [mass] using (Nat.cast_le.mpr d : (D.card : ℝ) ≤ ↑(1 : ℕ))

end Weighted
