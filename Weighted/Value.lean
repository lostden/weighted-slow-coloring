module
public import Weighted.Basic

/-! Optimal excess, specified by the finite max-min recurrence. -/
@[expose] public section
namespace Weighted
open Finset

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

variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I : Finset V}
  {w : V → ℝ} {b e : ℝ}

lemma smaller (s : I ⊆ S) (p : I.Nonempty) : S \ I ⊂ S := by
  obtain ⟨i,l⟩ := p
  exact ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (s l))).2 l⟩

omit [DecidableEq V] in
lemma single (G : Graph V) (x : V) : Free G {x} := by
  intro i l j m
  rw [mem_singleton.mp l,mem_singleton.mp m]
  exact G.loop _

theorem has_value (G : Graph V) (w : V → ℝ) (S : Finset V) :
    ∃ b, Value G w S b := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨0,.empty⟩
    have choices : ∀ I : Finset V, ∃ z, I ⊆ S → I.Nonempty → Value G w (S \ I) z := by
      intro I
      by_cases ok : I ⊆ S ∧ I.Nonempty
      · obtain ⟨z,t⟩ := ih _ (smaller ok.1 ok.2)
        exact ⟨z,fun _ _ => t⟩
      · exact ⟨0,fun a b => (ok ⟨a,b⟩).elim⟩
    choose val hv using choices
    let answers := fun M : Finset V => M.powerset.filter (fun I => I.Nonempty ∧ Free G I)
    let price := fun M I => mass w (M \ I) + val I
    have minans : ∀ M : Finset V, ∃ r, M.Nonempty →
        (∀ I ⊆ M, I.Nonempty → Free G I → r ≤ price M I) ∧
        ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ price M I ≤ r := by
      intro M
      rcases M.eq_empty_or_nonempty with rfl|p
      · exact ⟨0,fun u => (not_nonempty_empty u).elim⟩
      obtain ⟨x,m⟩ := p
      have a : (answers M).Nonempty :=
        ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
          singleton_nonempty _,single G _⟩⟩
      obtain ⟨I,k,f⟩ := exists_min_image (answers M) (price M) a
      obtain ⟨u,l,g⟩ := mem_filter.mp k
      refine ⟨price M I,fun _ => ⟨?_,I,mem_powerset.mp u,l,g,le_rfl⟩⟩
      intro J s t y
      exact f _ (mem_filter.mpr ⟨mem_powerset.mpr s,t,y⟩)
    choose R hR using minans
    let marks := S.powerset.filter (fun A => A.Nonempty)
    have nm : marks.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (by rfl),ne⟩⟩
    obtain ⟨M,u,l⟩ := exists_max_image marks R nm
    obtain ⟨q,t⟩ := mem_filter.mp u
    have k := mem_powerset.mp q
    refine ⟨R M, .play val hv ⟨M,k,t,?_⟩ ?_⟩
    · intro I j r f
      exact (hR M t).1 _ j r f
    · intro A a z
      obtain ⟨I,s,r,f,j⟩ := (hR A z).2
      exact ⟨I,s,r,f,
        j.trans (l _ (mem_filter.mpr ⟨mem_powerset.mpr a,z⟩))⟩

lemma Value.answer (v : Value G w S b) (m : M ⊆ S) (n : M.Nonempty) :
    ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ ∃ z, Value G w (S \ I) z ∧ mass w (M \ I) + z ≤ b := by
  cases v with
  | empty => exact (not_nonempty_empty (n.mono m)).elim
  | play val rest _ ans =>
    obtain ⟨I,i,l,f,g⟩ := ans M m n
    exact ⟨I,i,l,f,val I,rest _ (i.trans m) l,g⟩

lemma Value.mark (v : Value G w S b) (n : S.Nonempty) :
    ∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ z, Value G w (S \ I) z ∧ b ≤ mass w (M \ I) + z := by
  cases v with
  | empty => exact (not_nonempty_empty n).elim
  | play val rest m _ =>
    obtain ⟨M,s,l,r⟩ := m
    refine ⟨M,s,l,?_⟩
    intro I i p f
    exact ⟨val I,rest _ (i.trans s) p,r _ i p f⟩

lemma Value.zero (v : Value G w ∅ b) : b = 0 := by
  cases v with
  | empty => rfl
  | play _ _ m _ =>
    obtain ⟨M,l,k,_⟩ := m
    exact (not_nonempty_empty (k.mono l)).elim

lemma Value.le (v : Value G w S b) (u : Value G w S e) : b ≤ e := by
  induction S using Finset.strongInductionOn generalizing b e with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact le_of_eq (v.zero.trans u.zero.symm)
    obtain ⟨M,m,t,p⟩ := v.mark ne
    obtain ⟨I,i,n,f,z,r,h⟩ := u.answer m t
    obtain ⟨y,q,l⟩ := p I i n f
    exact l.trans ((add_le_add_right (ih _ (smaller (i.trans m) n) q r) _).trans h)

theorem unique_value (v : Value G w S b) (u : Value G w S e) : b = e :=
  le_antisymm (v.le u) (u.le v)

end Weighted
