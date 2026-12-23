import Green27.WalkOrient

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def graph (z : ZMod p) :=
  w.rows.filter fun e => e.1=z ∨ w.next e.1 e.2=z
def tail (e : ZMod p × ZMod p) := w.leaf e.1 e.2
def ends (e : ZMod p × ZMod p) : Finset (ZMod p) := {e.2,w.tail e}

theorem graph_mem {z : ZMod p} {e} (h : e ∈ w.graph z) : e ∈ w.rows :=
  (mem_filter.mp h).1

theorem ends_mem {e} (h : e ∈ w.rows) : w.ends e ⊆ w.T.D := by
  obtain ⟨_,a,_,b⟩ := w.labels h
  exact insert_subset a (singleton_subset_iff.mpr b)

theorem graph_size (z : ZMod p) : (w.graph z).card ≤ 9*w.massN := by
  have a : (w.rows.filter fun e => e.1=z).card ≤ w.massN := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ h => (w.labels (mem_filter.mp h).1).2.1
    intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  have b : (w.rows.filter fun e => w.next e.1 e.2=z).card ≤ w.massN*8 := by
    apply le_trans _ (w.T.incidence_cap z)
    apply card_le_card
    intro e he
    obtain ⟨r,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,eq ▸ (w.oriented e.1 e.2).mem⟩
  unfold graph
  rw [filter_or]
  exact (card_union_le _ _).trans (by omega)

theorem global_degree (y : ZMod p) :
    (w.rows.filter fun e => y ∈ w.ends e).card ≤ 9*w.massN := by
  have a : (w.rows.filter fun e => e.2=y).card ≤ w.massN := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (w.labels (mem_filter.mp h).1).1
    intro x hx z hz e
    exact Prod.ext e ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have b : (w.rows.filter fun e => w.tail e=y).card ≤ w.massN*8 := by
    apply le_trans _ (w.T.incidence_cap y)
    apply card_le_card
    intro e he
    obtain ⟨r,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,eq ▸ (w.oriented e.1 e.2).flip.mem⟩
  have sub : (w.rows.filter fun e => y ∈ w.ends e) ⊆
      (w.rows.filter fun e => e.2=y) ∪ (w.rows.filter fun e => w.tail e=y) := by
    intro e he
    obtain ⟨r,hit⟩ := mem_filter.mp he
    rw [mem_union]
    rcases mem_insert.mp hit with k|k
    · exact Or.inl (mem_filter.mpr ⟨r,k.symm⟩)
    exact Or.inr (mem_filter.mpr ⟨r,(mem_singleton.mp k).symm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem global_pair (s : Scale A.card) (j y : ZMod p) :
    Cost A.card (w.rows.filter fun e => e.2=j ∧ w.tail e=y).card entryExp := by
  by_cases hj : j ∈ w.I
  · refine (w.entry s hj y).smaller (by positivity) (Nat.cast_le.mpr ?_)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,k⟩ h
      obtain ⟨r,e,l⟩ := mem_filter.mp h
      change k = j at e
      subst k
      exact mem_filter.mpr ⟨(Table.members r).1,l ▸ (w.oriented x j).rev.flip.mem⟩
    intro x hx z hz e
    exact Prod.ext e ((mem_filter.mp hx).2.1.trans (mem_filter.mp hz).2.1.symm)
  have e : (w.rows.filter fun e => e.2=j ∧ w.tail e=y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨r,k,_⟩ := mem_filter.mp h
    exact hj (k ▸ (Table.members r).2.1)
  rw [e,card_empty,Nat.cast_zero]
  exact ⟨le_rfl,Real.rpow_nonneg s.pos.le _⟩

theorem graph_pair (z j y : ZMod p) :
    ((w.graph z).filter fun e => e.2=j ∧ w.tail e=y).card ≤ 9 := by
  let E := (w.T.D ×ˢ w.T.D).filter fun e => w.T.row e.1 e.2 z y
  have sub : ((w.graph z).filter fun e => e.2=j ∧ w.tail e=y) ⊆ {(z,j)} ∪ E := by
    intro e h
    obtain ⟨g,a,b⟩ := mem_filter.mp h
    obtain ⟨r,c|c⟩ := mem_filter.mp g
    · exact mem_union_left _ (mem_singleton.mpr (Prod.ext c a))
    refine mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp r).1,?_⟩)
    rw [← c,← b]
    exact w.oriented _ _
  have b : E.card ≤ 8 := w.T.out_cap _ _
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))

end Tab.Residual
end
#print axioms Tab.Residual.global_pair
#print axioms Tab.Residual.graph_pair

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem cold (z y : ZMod p) :
    ((w.links z y).filter fun _ => ¬w.hot z y).card ≤ light A.card := by
  by_cases h : w.hot z y
  · simp [h]
  refine le_trans (card_filter_le _ _) (le_trans (card_le_card ?_) (le_of_not_ge h))
  intro j hj
  obtain ⟨_,a,b⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(Table.members a).2.1,b⟩

def deg (n : ℕ) := 9+2*light n

theorem degree (z y : ZMod p) :
    ((w.graph z).filter fun e => y ∈ w.ends e).card ≤ deg A.card := by
  let X := (w.T.D ×ˢ w.T.D).filter fun e => w.T.row e.1 e.2 z y
  let U := ((w.links z y).filter fun _ => ¬w.hot z y).image (fun k => (z,k))
  let V := ((w.links y z).filter fun _ => ¬w.hot y z).image (fun k => (k,y))
  have b : X.card ≤ 8 := w.T.out_cap _ _
  have u : U.card ≤ light A.card := card_image_le.trans (w.cold _ _)
  have v : V.card ≤ light A.card := card_image_le.trans (w.cold _ _)
  have sub : ((w.graph z).filter fun e => y ∈ w.ends e) ⊆ ({(z,y)} ∪ X) ∪ (U ∪ V) := by
    rintro ⟨i,j⟩ h
    obtain ⟨g,t⟩ := mem_filter.mp h
    obtain ⟨r,k⟩ := mem_filter.mp g
    change i=z ∨ w.next i j=z at k
    change y ∈ ({j,w.leaf i j} : Finset (ZMod p)) at t
    rw [mem_insert,mem_singleton] at t
    obtain ⟨a,c⟩ := w.off r
    obtain ⟨hi,hj,_⟩ := w.labels r
    rcases k with rfl|rfl <;> rcases t with rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
    · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j,?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,r,(w.oriented _ _).flip.mem⟩,a⟩
    · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,Table.pool_rev r,(w.oriented _ _).rev.mem⟩,c⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨(mem_filter.mp r).1,w.oriented _ _⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
  rw [card_singleton]
  unfold deg; omega

theorem degree_cost (s : Scale A.card) : Cost A.card (deg A.card) 0.49999991 := by
  unfold deg
  push_cast
  have l := (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (lowL s) s
  exact (s.const (by norm_num) (by norm_num)).sum l s (by norm_num [gap]) (by norm_num [gap])

end Tab.Residual
end
#print axioms Tab.Residual.degree

end Green27.Sparse
