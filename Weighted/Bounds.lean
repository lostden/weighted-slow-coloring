module
public import Weighted.Levels
public import Weighted.Value

/-! Comparison of optimal play with weighted coloring. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S T : Finset V} {w d : V → ℝ}
  {b : ℝ} {c : V → ℕ}

/-- Equality of the game value and the minimum coloring cost, in excess units. -/
def Agrees (G : Graph V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∃ b, Value G w S b ∧ (∃ c, Proper G S c ∧ cost w S c = b) ∧
    ∀ c, Proper G S c → b ≤ cost w S c

def Hereditary (G : Graph V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, Agrees G w T

lemma Value.nonneg (h : Positive w S) (v : Value G w S b) : 0 ≤ b := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact le_of_eq v.zero.symm
    obtain ⟨I,i,n,_,z,r,l⟩ := v.answer (by rfl) ne
    have e := ih _ (smaller i n) (h.sub sdiff_subset) r
    have a := mass_nn h (sdiff_subset : S \ I ⊆ S)
    linarith

/-- Always marking the whole remaining position gives the coloring lower bound. -/
theorem all_mark (v : Value G w S b) : ∃ c, Proper G S c ∧ cost w S c ≤ b := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 0,by simp [Proper],by simp [v.zero,cost]⟩
    obtain ⟨I,i,n,f,z,r,l⟩ := v.answer (by rfl) ne
    obtain ⟨c,p,u⟩ := ih _ (smaller i n) r
    refine ⟨raise (S \ I) c,raise_proper (f.sub ?_) p,?_⟩
    · intro x j
      obtain ⟨s,k⟩ := mem_sdiff.mp j
      exact Classical.byContradiction fun m => k (mem_sdiff.mpr ⟨s,m⟩)
    · rw [cost_raise w sdiff_subset]
      linarith

/-- A weighted coloring upper bound valid for arbitrary graphs. -/
theorem weighted_bound (h : Budget G w d S) (k : Proper G S c) (v : Value G w S b) :
    b ≤ cost d S c := by
  induction S using Finset.strongInductionOn generalizing b c with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [v.zero,cost]
    obtain ⟨M,m,t,p⟩ := v.mark ne
    obtain ⟨I,e⟩ := one_round h k m
    obtain ⟨z,r,a⟩ := p _ e.sub (e.pos t) e.free
    obtain ⟨c',f,l⟩ := e.paid
    have u := ih _ (smaller (e.sub.trans m) (e.pos t)) (h.sub sdiff_subset) f r
    linarith

lemma Local.suffices (h : Local G w w S) (p : Positive w S) : Hereditary G w S := by
  have k : Budget G w w S := ⟨p,fun _ _ => le_rfl,h⟩
  intro T s
  obtain ⟨b,v⟩ := has_value G w T
  obtain ⟨c,f,u⟩ := all_mark v
  have l := fun c (e : Proper G T c) => weighted_bound (k.sub s) e v
  exact ⟨b,v,⟨c,f,le_antisymm u (l _ f)⟩,l⟩

end Weighted
