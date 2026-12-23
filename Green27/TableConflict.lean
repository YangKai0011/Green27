import Green27.TableReach

namespace Green27.Sparse
open Finset

open scoped Classical
namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Table
variable (T : Table G)
noncomputable def hot (I : Finset G) (l : ℕ) (i u : G) := l ≤ (T.col I i u).card
noncomputable def outgoing (I : Finset G) (l : ℕ) (i : G) :=
  I.filter (fun u => T.hot I l i u)
noncomputable def incoming (I : Finset G) (l : ℕ) (u : G) :=
  I.filter (fun i => T.hot I l i u)
noncomputable def conflicts₁ (I : Finset G) (l : ℕ) (i : G) :=
  I.filter fun j => (T.f i j).1 ∈ T.outgoing I l i ∧ (T.f i j).2 ∈ T.outgoing I l i
noncomputable def conflicts₂ (I : Finset G) (l : ℕ) (u : G) :=
  I.filter fun v => ∃ i ∈ T.incoming I l u, ∃ j ∈ T.incoming I l u, T.row i j u v

theorem out_size (I : Finset G) (l : ℕ) (i : G) :
    (T.outgoing I l i).card*l ≤ I.card*2 := by
  let U := T.outgoing I l i
  have total : U.card*l ≤ ∑ u ∈ U, (T.col I i u).card := by
    have h := sum_le_sum (s:=U) (f:=fun _ => l)
      (g:=fun u => (T.col I i u).card) (fun u hu => (mem_filter.mp hu).2)
    simpa using h
  unfold col at total
  rw [Greedy.double_count U I (fun u j => T.has i j u)] at total
  apply total.trans
  apply le_trans (sum_le_card_nsmul I _ 2 _)
  · exact le_rfl
  intro j _
  have sub : U.filter (fun u => T.has i j u) ⊆ {(T.f i j).1,(T.f i j).2} := by
    intro a ha
    rw [mem_insert,mem_singleton]
    exact (mem_filter.mp ha).2.imp Eq.symm Eq.symm
  exact (card_le_card sub).trans card_le_two

theorem in_size {I : Finset G} (sub : I ⊆ T.D) (l : ℕ) (u : G) :
    (T.incoming I l u).card*l ≤ T.D.card*8 := by
  let U := T.incoming I l u
  let B := fun i => ({i} : Finset G) ×ˢ T.col I i u
  have dis : Set.PairwiseDisjoint (U : Set G) B := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun _ h k =>
      ne ((mem_singleton.mp (mem_product.mp h).1).symm.trans (mem_singleton.mp (mem_product.mp k).1))
  have incl : U.biUnion B ⊆ (T.D ×ˢ T.D).filter fun z => T.has z.1 z.2 u := by
    rintro ⟨i,j⟩ h
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
    obtain ⟨e,g⟩ := mem_product.mp h
    have eq : i=x := mem_singleton.mp e
    subst i
    obtain ⟨hj,h'⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_filter.mp hx).1,sub hj⟩,h'⟩
  have h := (card_le_card incl).trans (T.incidence_cap u)
  rw [card_biUnion dis] at h
  refine le_trans ?_ h
  have e := sum_le_sum (s:=U) (f:=fun _ => l) (g:=fun i => (B i).card) (fun i hi => by
    have p : l ≤ (T.col I i u).card := (mem_filter.mp hi).2
    simpa [B] using p)
  simpa using e

/-- The same input to the small-alphabet argument covers collisions
from either side of the table. -/
def ChartWitness (p : Frame G) (M I : Finset G) (r l b : ℕ) : Prop :=
  ∃ z : G, ∃ J ⊆ I, ∃ C : Finset G, b ≤ J.card ∧ C.card*l ≤ T.D.card*8 ∧
    ∀ j ∈ J, ∃ x ∈ C, ∃ y ∈ C, p.Cheap M (8*r) (j+z-(x+y))

theorem classify {p : Frame G} {M I : Finset G} {r : ℕ}
    (valid : Accurate T p M (8*r)) (incl : I ⊆ T.D) (l b : ℕ)
    (no : ¬ T.ChartWitness p M I r l b) (z : G) (hz : z ∈ I) :
    (T.conflicts₁ I l z).card < b ∧ (T.conflicts₂ I l z).card < b := by
  constructor
  · by_contra! many
    refine no ⟨z,T.conflicts₁ I l z,filter_subset _ _,T.outgoing I l z,many,
      (T.out_size I l z).trans (Nat.mul_le_mul (card_le_card incl) (by decide)),?_⟩
    intro j hj
    obtain ⟨jI,hx,hy⟩ := mem_filter.mp hj
    exact ⟨_,hx,_,hy,by rw [add_comm j z]; exact valid _ (incl hz) _ (incl jI)⟩
  · by_contra! many
    refine no ⟨z,T.conflicts₂ I l z,filter_subset _ _,T.incoming I l z,many,
      T.in_size incl l z,?_⟩
    intro j hj
    obtain ⟨_,x,hx,y,hy,row⟩ := mem_filter.mp hj
    have w := row.cost valid (incl (mem_filter.mp hx).1) (incl (mem_filter.mp hy).1)
    refine ⟨x,hx,y,hy,?_⟩
    rw [add_comm j z, ←neg_sub]
    exact w.neg

end Table
end Tab
#print axioms Tab.Table.classify

namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {p : Frame G} {A M I N : Finset G} {r l b L : ℕ} {T : Table G}

theorem Table.ChartWitness.supply (w : T.ChartWitness p M I r l b)
    {s d : ℕ} (sp : 0 < s) (lp : 0 < l) (pos : 1 ≤ r)
    (cap : T.D.card*8 ≤ s*d*l) :
    ∃ P J : Finset G, P.card ≤ 2*s+1 ∧ J ⊆ I ∧ b ≤ (2*d+2)^2*J.card ∧
      ∀ j ∈ J, p.Cheap (M ∪ P) (11*r) j := by
  classical
  obtain ⟨z,U,sub,C,low,bound,each⟩ := w
  have small := Nat.le_of_mul_le_mul_right (bound.trans cap) lp
  choose! x hx y hy he using each
  obtain ⟨Y,_,sy,a⟩ := popular U C x hx sp small
  let V := U.filter fun j => x j ∈ Y
  obtain ⟨W,_,sw,c⟩ := popular V C y (fun i hi => hy i (mem_filter.mp hi).1) sp small
  let J := V.filter fun j => y j ∈ W
  let P := insert z (Y ∪ W)
  have bill : P.card ≤ 2*s+1 := (card_insert_le _ _).trans
    (by have := card_union_le Y W; omega)
  refine ⟨P,J,bill,(filter_subset _ _).trans ((filter_subset _ _).trans sub),
    low.trans (a.trans ?_),?_⟩
  · rw [sq,mul_assoc]
    exact Nat.mul_le_mul_left _ c
  intro j hj
  obtain ⟨hv,hw⟩ := mem_filter.mp hj
  obtain ⟨hu,hy'⟩ := mem_filter.mp hv
  have X := p.mark (mem_union_right M (show x j ∈ P from
    mem_insert_of_mem (mem_union_left _ hy')))
  have Y' := p.mark (mem_union_right M (show y j ∈ P from
    mem_insert_of_mem (mem_union_right _ hw)))
  have Z := p.mark (mem_union_right M (show z ∈ P from mem_insert_self _ _))
  have fine := ((he j hu).incl subset_union_left le_rfl).add ((X.add Y').sub Z)
  exact (show p.Cheap (M ∪ P) (8*r+(1+1+1)) j from by
    convert fine using 1;abel).incl Subset.rfl (by omega)

structure Deal (m l b L s d a Z width : ℕ) : Prop where
  sp : 0 < s
  lp : 0 < l
  flat : m*8 ≤ s*d*l
  first : (2*d+2)^2*(2*width*(2*L)) ≤ b
  mass : (2*d+2)^2*(m*(8*(m*(width+2*L)))) < a*(Z*b)
  last : m*m < a*(Z*width)

theorem chart_reduction
    (nus : NoUniqueSums A) (st : Stage p A M T.D r) (valid : Accurate T p M (8*r))
    (sat : Saturated p M T.D N r L)
    (eq : I = T.D \ touched p M T.D N r)
    (w : T.ChartWitness p M I r l b) {s d a Z width : ℕ}
    (deal : Deal T.D.card l b L s d a Z width) :
    ∃ P C R : Finset G, P.card ≤ 2*s+1 ∧ C.card ≤ 2*a ∧
      R.card ≤ (touched p M T.D N r).card+2*Z ∧
      ∀ z ∈ A, p.Given C (M ∪ P) (20*r) z ∨ ∃ x ∈ R, p.Cheap (M ∪ P) (20*r) (z-x) := by
  subst I
  let I := T.D \ touched p M T.D N r
  have sub : I ⊆ T.D := sdiff_subset
  have ne : T.D.Nonempty := by
    obtain ⟨z,hz⟩ := nus_nonempty nus
    obtain ⟨x,hx,_⟩ := st.cover _ hz
    exact ⟨x,hx⟩
  obtain ⟨P,J,cost,ji,big,cheap⟩ := w.supply deal.sp deal.lp st.pos deal.flat
  have cap (i) (hi : i ∈ I) (u : G) : (T.col J i u).card ≤ 2*L := by
    refine le_trans (card_le_card ?_) (T.cap_col valid sat st.pos i hi u)
    exact filter_subset_filter _ ji
  have lots : 2*width*(2*L) ≤ J.card :=
    Nat.le_of_mul_le_mul_left (deal.first.trans big) (by positivity)
  have bound : T.D.card*(8*(I.card*(width+2*L))) < a*(Z*J.card) := by
    have pos : 0 < (2*d+2)^2 := by positivity
    have shrink := Nat.mul_le_mul_left T.D.card
      (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (width+2*L) (card_le_card sub)))
    have goal := (Nat.mul_le_mul_left _ shrink).trans_lt deal.mass
    have ub := Nat.mul_le_mul_left a (Nat.mul_le_mul_left Z big)
    exact Nat.lt_of_mul_lt_mul_left (goal.trans_le (ub.trans_eq (by ring)))
  obtain ⟨Y,W,sy,sw,U,_,su,all⟩ := T.catch_pairs sub ji ne cap lots bound
    ((Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt deal.last)
  refine ⟨P,Y ∪ W,touched p M T.D N r ∪ U,cost,(card_union_le Y W).trans (by omega),
    (card_union_le _ _).trans (by omega),?_⟩
  intro z hz
  obtain ⟨i,hi,offset⟩ := st.cover z hz
  by_cases bad : i ∈ touched p M T.D N r ∪ U
  · exact Or.inr ⟨i,bad,offset.incl subset_union_left (by omega)⟩
  rw [mem_union,not_or] at bad
  obtain ⟨j,hj,hY,hW⟩ := all i (mem_sdiff.mpr ⟨hi,bad.1⟩) bad.2
  have full := ((offset.incl (show M ⊆ M ∪ P from subset_union_left) le_rfl).add
    ((valid i hi j (sub (ji hj))).incl subset_union_left le_rfl)).sub (cheap j hj)
  refine Or.inl ⟨_,mem_union_left _ hY,_,mem_union_right _ hW,?_⟩
  convert full.incl Subset.rfl (show r + 8*r+11*r ≤ 20*r by omega) using 1
  abel

end Tab
#print axioms Tab.chart_reduction

end Green27.Sparse
