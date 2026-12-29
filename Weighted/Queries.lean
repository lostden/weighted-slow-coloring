module
public import Weighted.Weights

/-! Independent-set queries for the test with prescribed weights. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S : Finset V} {w : V → ℝ}

open scoped Classical in
/-- Vertices next to v and outside the closed neighborhood of y. -/
noncomputable def region (G : Graph V) (S : Finset V) (v y : V) : Finset V :=
  S.filter (fun x => G.Adj v x ∧ Apart G y x)

def Queries (G : Graph V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ y ∈ S, G.Adj v y →
    ∃ A ⊆ region G S v y, Free G A ∧ mass w A ≤ w v ∧
      ∀ B ⊆ region G S v y, Free G B → mass w B ≤ mass w A

/-- The local test reduces to one maximum-weight independent-set query
per oriented edge. -/
theorem independent_queries (p : Positive w S) : Hereditary G w S ↔ Queries G w S := by
  classical
  rw [star_test p]
  constructor
  · intro h v i y j e
    let R := region G S v y
    let C := R.powerset.filter (Free G)
    have c : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Free]⟩⟩
    obtain ⟨A,k,maxi⟩ := exists_max_image C (mass w) c
    obtain ⟨a,f⟩ := mem_filter.mp k
    have s := mem_powerset.mp a
    refine ⟨A,s,f,h v A ?_,?_⟩
    · have sub : ∀ x ∈ A, x ∈ S ∧ G.Adj v x ∧ Apart G y x :=
        fun _ m => mem_filter.mp (s m)
      exact ⟨i,fun _ m => (sub _ m).1,f,fun _ m => (sub _ m).2.1,y,j,
        fun m => (sub _ m).2.2.1 rfl,e,fun _ m => (sub _ m).2.2.2⟩
    · exact fun B t g => maxi B (mem_filter.mpr ⟨mem_powerset.mpr t,g⟩)
  · intro h v D f
    obtain ⟨y,j,n,e,g⟩ := f.extra
    obtain ⟨A,_,_,b,m⟩ := h v f.center y j e
    apply le_trans (m D ?_ f.free) b
    intro x u
    exact mem_filter.mpr ⟨f.sub u,f.adj _ u,fun z => n (z.symm ▸ u),g x u⟩

end Weighted
