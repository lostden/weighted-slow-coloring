module
public import Weighted.Bounds

/-! The obstruction is already seen on an induced star. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S T D : Finset V}
  {x y : V} {w : V → ℝ} {b : ℝ}

lemma Value.pos (h : Positive w S) (v : Value G w S b)
    (a : x ∈ S) (l : y ∈ S) (e : G.Adj x y) : 0 < b := by
  have m : ({x,y} : Finset V) ⊆ S := insert_subset a (singleton_subset_iff.mpr l)
  obtain ⟨I,i,_,f,z,r,q⟩ := v.answer m (insert_nonempty _ _)
  have p : ({x,y} \ I : Finset V).Nonempty := by
    by_cases u : x ∈ I
    · exact ⟨y,mem_sdiff.mpr ⟨by simp,fun t => f u t e⟩⟩
    · exact ⟨x,mem_sdiff.mpr ⟨by simp,u⟩⟩
  have u := mass_pos h (sdiff_subset.trans m) p
  have t := r.nonneg (h.sub sdiff_subset)
  linarith

/-- A star can be colored by placing the center one level above its leaves. -/
lemma star_cost (a : x ∈ T) (f : Free G (T \ {x})) (s : Agrees G w T) :
    ∃ b, Value G w T b ∧ b ≤ w x := by
  obtain ⟨b,v,_,m⟩ := s
  have p : Proper G {x} (fun _ => 0) := by
    intro i l j k e
    exact (single G x l k e).elim
  have u := m _ (raise_proper f p)
  rw [cost_raise w (singleton_subset_iff.mpr a)] at u
  exact ⟨b,v,by simpa [cost,mass] using u⟩

lemma Hereditary.necessary (s : Hereditary G w S) (h : Positive w S) :
    Local G w w S := by
  intro x D a
  obtain ⟨y,l,t,e,k⟩ := a.extra
  let T := insert x (insert y D)
  have ts : T ⊆ S := insert_subset a.center (insert_subset l a.sub)
  have xt : x ∈ T := mem_insert_self _ _
  have yt : y ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have f : Free G (T \ {x}) := by
    apply (a.free.insert k).sub
    intro i j
    obtain ⟨u,v⟩ := mem_sdiff.mp j
    exact (mem_insert.mp u).resolve_left fun c => v (mem_singleton.mpr c)
  obtain ⟨b,v,m⟩ := star_cost xt f (s _ ts)
  let M := insert x D
  have ms : M ⊆ T := insert_subset xt
    (Subset.trans (subset_insert _ _) (subset_insert _ _))
  obtain ⟨I,i,_,g,z,r,q⟩ := v.answer ms (insert_nonempty _ _)
  have u := r.nonneg (h.sub (sdiff_subset.trans ts))
  have p : M \ I ⊆ S := sdiff_subset.trans (ms.trans ts)
  by_cases c : x ∈ I
  · have ds : D ⊆ M \ I := by
      intro j d
      exact mem_sdiff.mpr ⟨mem_insert_of_mem d,fun t => g c t (a.adj j d)⟩
    have y := mass_nn h (sdiff_subset.trans p : (M \ I) \ D ⊆ S)
    linarith [mass_sdiff w ds]
  · have e' : y ∉ I := by
      intro j
      exact (mem_insert.mp (i j)).elim (edge_ne e).symm t
    have l' := r.pos (h.sub (sdiff_subset.trans ts)) (mem_sdiff.mpr ⟨xt,c⟩)
      (mem_sdiff.mpr ⟨yt,e'⟩) e
    have m' := mass_le h p (mem_sdiff.mpr ⟨mem_insert_self _ _,c⟩)
    linarith

/-- The weighted slow-coloring game agrees with the weighted chromatic
sum on all induced subgraphs exactly when, at each vertex, every
independent neighborhood with one leaf omitted weighs at most the center. -/
theorem star_test (h : Positive w S) : Hereditary G w S ↔ Local G w w S :=
  ⟨fun s => s.necessary h,fun s => s.suffices h⟩

end Weighted
