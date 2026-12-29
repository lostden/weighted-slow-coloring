module
public import Weighted.Basic

/-! Move two independent sets across a color boundary. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S A B N X : Finset V}
  {x y : V} {w d : V → ℝ}

lemma Free.insert (f : Free G A) (k : ∀ i ∈ A, ¬ G.Adj x i) :
    Free G (insert x A) := by
  intro i ai j bj
  rcases mem_insert.mp ai with rfl|a <;> rcases mem_insert.mp bj with rfl|b
  · exact G.loop _
  · exact k _ b
  · exact fun e => k i a (G.symm e)
  · exact f a b

lemma Free.union (f : Free G A) (g : Free G B) (h : ∀ i ∈ A, ∀ j ∈ B, ¬G.Adj i j) :
    Free G (A ∪ B) := by
  intro i a j b
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
  · exact f a b
  · exact h _ a _ b
  · exact fun e => h _ b _ a (G.symm e)
  · exact g a b

/-- The moving part A arrives from higher levels. B is the current level,
N the marked vertices of B. Every member of A is marked. -/
structure Shift (G : Graph V) (w d : V → ℝ) (A B N X : Finset V) : Prop where
  sub : X ⊆ A ∪ N
  next : Free G X
  stay : Free G ((A ∪ B) \ X)
  pos : A.Nonempty ∨ N.Nonempty → X.Nonempty
  pay : mass w N + mass w A ≤ mass w X + mass d A

lemma exchange (h : Budget G w d S)
    (a : A ⊆ S) (b : B ⊆ S) (p : Free G A) (q : Free G B) (r : Disjoint A B)
    (k : N ⊆ B) : ∃ X, Shift G w d A B N X := by
  classical
  induction A using Finset.strongInductionOn generalizing N with
  | _ A ih =>
    by_cases bad : ∃ x ∈ A, ∃ y ∈ B, y ∉ N ∧ G.Adj x y
    · obtain ⟨x,l,y,m,t,e⟩ := bad
      let D := N.filter (G.Adj x)
      have ds : D ⊆ N := filter_subset _ _
      have fan : Fan G S x D :=
        ⟨a l,ds.trans (k.trans b),q.sub (ds.trans k),fun _ i => (mem_filter.mp i).2,
          y,b m,fun i => t (ds i),e,fun _ i => q m (k (ds i))⟩
      have lim := h.2.2 x D fan
      obtain ⟨X,u⟩ := ih (A.erase x) (erase_ssubset l) (erase_subset _ _ |>.trans a)
        (p.sub (erase_subset _ _)) (r.mono_left (erase_subset _ _))
        (N := N \ D) (sdiff_subset.trans k)
      have miss : x ∉ X := by
        intro j
        rcases mem_union.mp (u.sub j) with i|i
        · exact (mem_erase.mp i).1 rfl
        · exact disjoint_left.mp r l (k (mem_sdiff.mp i).1)
      refine ⟨insert x X,?_,u.next.insert ?_,u.stay.sub ?_,fun _ => insert_nonempty _ _,?_⟩
      · exact insert_subset (mem_union_left _ l)
          (u.sub.trans (union_subset_union (erase_subset _ _) sdiff_subset))
      · intro i j e'
        rcases mem_union.mp (u.sub j) with m|m
        · exact p l (mem_erase.mp m).2 e'
        · exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,e'⟩)
      · intro i j
        obtain ⟨m,n⟩ := mem_sdiff.mp j
        simp only [mem_insert,not_or] at n
        exact mem_sdiff.mpr ⟨mem_union.mpr ((mem_union.mp m).imp_left fun v =>
          mem_erase.mpr ⟨n.1,v⟩),n.2⟩
      · have z := u.pay
        have c := mass_sdiff w ds
        have aw : mass w A = w x + mass w (A.erase x) := by
          simpa only [insert_erase l] using mass_insert w (notMem_erase x A)
        have ad : mass d A = d x + mass d (A.erase x) := by
          simpa only [insert_erase l] using mass_insert d (notMem_erase x A)
        rw [mass_insert w miss]
        linarith
    · have dom := mass_dom h a
      by_cases ne : N.Nonempty
      · refine ⟨N,subset_union_right,q.sub k,?_,fun _ => ne,by linarith⟩
        have c : Free G (A ∪ (B \ N)) := by
          apply p.union (q.sub sdiff_subset)
          intro x l y m e
          exact bad ⟨x,l,y,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,e⟩
        apply c.sub
        intro i j
        obtain ⟨u,v⟩ := mem_sdiff.mp j
        exact mem_union.mpr ((mem_union.mp u).imp_right fun e => mem_sdiff.mpr ⟨e,v⟩)
      · have z : mass w N = 0 := by simp [mass,not_nonempty_iff_eq_empty.mp ne]
        have l := mass_nn h.1 a
        refine ⟨A,subset_union_left,p,q.sub ?_,fun u => u.resolve_right ne,by linarith⟩
        intro i j
        exact (mem_union.mp (mem_sdiff.mp j).1).resolve_left (mem_sdiff.mp j).2

end Weighted
