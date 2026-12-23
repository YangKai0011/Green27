import Green27.TableSetup

namespace Green27.Sparse
open Finset

namespace Tab
open scoped Classical
variable {G : Type*} [DecidableEq G]

/-- Grow any integer-valued score, with no division and no rounding loss. -/
theorem boost (D : Finset G) (ne : D.Nonempty) (score : Finset G → ℕ)
    (c gain : ℕ) (n : ℕ)
    (grow : ∀ Y ⊆ D, Y.card ≤ n →
      D.card*(c*score Y)+gain ≤ ∑ u ∈ D, c*score (insert u Y)) :
    ∃ Y ⊆ D, Y.card ≤ n ∧ n*gain ≤ D.card*(c*score Y) := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ n ih =>
    obtain ⟨Y,sub,sz,amount⟩ := ih (fun Z zs zc => grow Z zs (by omega))
    obtain ⟨u,hu,top⟩ := D.exists_max_image (fun u => c*score (insert u Y)) ne
    have b := (grow Y sub (by omega)).trans (sum_le_card_nsmul D _ _ top)
    rw [smul_eq_mul] at b
    exact ⟨insert u Y,insert_subset hu sub,(card_insert_le _ _).trans (by omega),
      by rw [Nat.succ_mul]; omega⟩

theorem fibre_sum {I : Type*} (U : Finset I) (D : Finset G) (W : I → Finset G)
    (incl : ∀ i ∈ U, W i ⊆ D) :
    ∑ i ∈ U, (W i).card = ∑ z ∈ D, (U.filter fun i => z ∈ W i).card := by
  rw [← Greedy.double_count U D (fun i z => z ∈ W i)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext z
  rw [mem_filter]
  exact ⟨fun h => ⟨incl i hi h,h⟩,And.right⟩

theorem popular {I : Type*} (S : Finset I) (D : Finset G) (f : I → G)
    (mem : ∀ i ∈ S, f i ∈ D) {l b : ℕ} (pos : 0 < l) (size : D.card ≤ l*b) :
    ∃ Y ⊆ D, Y.card ≤ l ∧ S.card ≤ (2*b+2)*(S.filter fun i => f i ∈ Y).card := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have has : D.Nonempty := ⟨_,mem i hi⟩
    let score := fun Y : Finset G => (S.filter fun j => f j ∈ Y).card
    by_contra! bad
    have grow (Y) (sub : Y ⊆ D) (sz : Y.card ≤ l) :
        D.card*(2*score Y)+S.card ≤ ∑ u ∈ D, 2*score (insert u Y) := by
      let U := S.filter (fun j => f j ∉ Y)
      have eq : score Y + U.card = S.card := card_filter_add_card_filter_not _
      have big : S.card ≤ 2*U.card := by
        have h : (2*b+2)*score Y < S.card := bad Y sub sz
        nlinarith
      have step (u) (_ : u ∈ D) :
          2*score Y + 2*(U.filter fun j => f j=u).card ≤ 2*score (insert u Y) := by
        have inc : (S.filter fun j => f j ∈ Y) ∪ (U.filter fun j => f j=u)
            ⊆ (S.filter fun j => f j ∈ insert u Y) := by
          intro j hj
          rcases mem_union.mp hj with h|h
          · exact mem_filter.mpr ⟨(mem_filter.mp h).1,mem_insert_of_mem (mem_filter.mp h).2⟩
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
            mem_insert.mpr (Or.inl (mem_filter.mp h).2)⟩
        have dis : Disjoint (S.filter fun j => f j ∈ Y) (U.filter fun j => f j=u) :=
          disjoint_left.mpr fun _ x y => (mem_filter.mp (mem_filter.mp y).1).2 (mem_filter.mp x).2
        have h := card_le_card inc
        rw [card_union_of_disjoint dis] at h
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ h
      have est := sum_le_sum step
      have total := card_eq_sum_card_fiberwise (s:=U) (t:=D) (f:=f)
        (fun j h => mem j (mem_filter.mp h).1)
      rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←total] at est
      omega
    obtain ⟨Y,sub,sz,h⟩ := boost D has score 2 S.card l grow
    have k : (2*b+2)*score Y < S.card := bad _ sub sz
    nlinarith only [Nat.mul_lt_mul_of_pos_left k pos,h,
      Nat.mul_le_mul_right (2*score Y) size,Nat.zero_le (l*score Y)]
  · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

end Tab
#print axioms Tab.popular

namespace Tab.Table
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Table G)

noncomputable def reach (J Y : Finset G) (i : G) :=
  (J.filter (fun j => (T.f i j).1 ∈ Y)).image fun j => (T.f i j).2

theorem increase {J Y Z : Finset G} {i} (sub : Y ⊆ Z) :
    T.reach J Y i ⊆ T.reach J Z i := by
  intro v hv
  obtain ⟨j,h,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩,rfl⟩

theorem reach_in {J : Finset G} (sub : J ⊆ T.D) (Y : Finset G)
    {i : G} (hi : i ∈ T.D) : T.reach J Y i ⊆ T.D := by
  intro v hv
  obtain ⟨j,h,rfl⟩ := mem_image.mp hv
  exact (mem_product.mp (T.output i hi _ (sub (mem_filter.mp h).1))).2

noncomputable def score (J Y : Finset G) (H : ℕ) (i : G) :=
  min H (T.reach J Y i).card

theorem gain_row {J : Finset G} (sub : J ⊆ T.D) (Y : Finset G)
    {i : G} (hi : i ∈ T.D) {L s : ℕ}
    (cap : ∀ u, (T.col J i u).card ≤ L) (lots : 2*s*L ≤ J.card)
    (sm : (T.reach J Y i).card < s) :
    T.D.card*(8*T.score J Y (s+L) i)+J.card ≤
      ∑ u ∈ T.D, 8*T.score J (insert u Y) (s+L) i := by
  let Z := T.reach J Y i
  let U := J.filter (fun j => (T.f i j).2 ∉ Z)
  have miss : J ⊆ U ∪ Z.biUnion (T.col J i) := by
    intro j hj
    by_cases e : (T.f i j).2 ∈ Z
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,e,mem_filter.mpr ⟨hj,Or.inr rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
  have bound : J.card ≤ 2*U.card := by
    have w := (card_le_card miss).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le_card_mul Z _ L (fun u _ => cap u)) _))
    have h : Z.card ≤ s := sm.le
    nlinarith [Nat.mul_le_mul_right L h]
  let hits := fun u => U.filter (fun j => (T.f i j).1=u)
  have each (u) (_ : u ∈ T.D) :
      8*T.score J Y (s+L) i + 2*(hits u).card ≤ 8*T.score J (insert u Y) (s+L) i := by
    let f := fun j => (T.f i j).2
    have enum (v) (_ : v ∈ (hits u).image f) : ((hits u).filter (fun j => f j=v)).card ≤ 4 := by
      refine le_trans ?_ (T.capacity u v)
      apply card_le_card_of_injOn (fun j => (i,j))
      · intro j h
        obtain ⟨h',e⟩ := mem_filter.mp h
        obtain ⟨hj,e'⟩ := mem_filter.mp h'
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,sub (mem_filter.mp hj).1⟩,Prod.ext e' e⟩
      exact fun _ _ _ _ h => congrArg Prod.snd h
    have cnt := card_le_mul_card_image_of_maps_to
      (fun j hj => mem_image_of_mem f (show j ∈ hits u from hj)) 4 enum
    have inc : Z ∪ (hits u).image f ⊆ T.reach J (insert u Y) i := by
      intro v hv
      rcases mem_union.mp hv with v1|v2
      · exact T.increase (subset_insert u Y) v1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp v2
      obtain ⟨hj',eq⟩ := mem_filter.mp hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj').1,mem_insert.mpr (Or.inl eq)⟩,rfl⟩
    have dis : Disjoint Z ((hits u).image f) := by
      refine disjoint_left.mpr ?_
      intro v hv hv'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
      exact (mem_filter.mp (mem_filter.mp hj).1).2 hv
    have extra := card_le_card inc
    rw [card_union_of_disjoint dis] at extra
    have low : (hits u).card ≤ L := by
      refine le_trans (card_le_card ?_) (cap u)
      intro j h
      obtain ⟨h',eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp h').1,Or.inl eq⟩
    change (T.reach J Y i).card + _ ≤ _ at extra
    unfold score
    omega
  have total : U.card = ∑ u ∈ T.D, (hits u).card :=
    card_eq_sum_card_fiberwise (s:=U) (t:=T.D) (f:=fun j => (T.f i j).1)
      (fun j h => (mem_product.mp (T.output i hi _ (sub (mem_filter.mp h).1))).1)
  have all := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,←total] at all
  omega

end Tab.Table
#print axioms Tab.Table.gain_row

namespace Tab
variable {G : Type*} [DecidableEq G]
theorem budget_gain (D I : Finset G) (ne : D.Nonempty)
    (f : Finset G → G → ℕ) (loss : Finset G → Finset G)
    {a Z b c top : ℕ}
    (within : ∀ Y, loss Y ⊆ I) (upper : ∀ Y i, f Y i ≤ top)
    (inc : ∀ Y i x, f Y i ≤ f (insert x Y) i)
    (row : ∀ Y i, i ∈ loss Y → D.card*(c*f Y i)+b ≤ ∑ x ∈ D, c*f (insert x Y) i)
    (room : D.card*(c*(I.card*top)) < a*(Z*b)) :
    ∃ Y ⊆ D, Y.card ≤ a ∧ (loss Y).card ≤ Z := by
  by_contra! bad
  let score := fun Y => ∑ i ∈ I, f Y i
  have grow (Y) (hy : Y ⊆ D) (sz : Y.card ≤ a) :
      D.card*(c*score Y)+Z*b ≤ ∑ u ∈ D, c*score (insert u Y) := by
    have each (i) (_ : i ∈ I) :
        D.card*(c*f Y i)+(if i ∈ loss Y then b else 0) ≤ ∑ x ∈ D, c*f (insert x Y) i := by
      by_cases h : i ∈ loss Y
      · rw [if_pos h]; exact row _ _ h
      rw [if_neg h,add_zero]
      have hi := sum_le_sum (s:=D) (f:=fun _ => c*f Y i) (g:=fun x => c*f (insert x Y) i)
        (fun x _ => Nat.mul_le_mul_left c (inc Y i x))
      simpa using hi
    have e := sum_le_sum each
    have incl : I.filter (fun i => i ∈ loss Y) = loss Y := by
      ext i; rw [mem_filter]
      exact ⟨And.right, fun h => ⟨within _ h,h⟩⟩
    rw [sum_add_distrib,← sum_filter,incl,sum_const,smul_eq_mul,←mul_sum,←mul_sum,sum_comm] at e
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b (bad _ hy sz).le) _).trans
      (e.trans (sum_le_sum (fun _ _ => by rw [mul_sum])))
  obtain ⟨Y,_,_,ach⟩ := boost D ne score c _ a grow
  have ub : score Y ≤ I.card*top := sum_le_card_nsmul _ _ _ (fun i _ => upper _ _)
  exact room.not_ge (ach.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ub)))

namespace Table
variable [AddCommGroup G] (T : Table G)
open scoped Classical

theorem catch_pairs {I J : Finset G} (sub : I ⊆ T.D) (ji : J ⊆ I)
    (nonempty : T.D.Nonempty) {L s a Z : ℕ}
    (cap : ∀ i ∈ I, ∀ u, (T.col J i u).card ≤ L)
    (lots : 2*s*L ≤ J.card)
    (room : T.D.card*(8*(I.card*(s+L))) < a*(Z*J.card))
    (room' : T.D.card*I.card < a*(Z*s)) :
    ∃ Y W : Finset G, Y.card ≤ a ∧ W.card ≤ a ∧
      ∃ U ⊆ I, U.card ≤ 2*Z ∧ ∀ i ∈ I, i ∉ U →
        ∃ j ∈ J, (T.f i j).1 ∈ Y ∧ (T.f i j).2 ∈ W := by
  let loss := fun Y => I.filter (fun i => (T.reach J Y i).card < s)
  obtain ⟨Y,_,sy,small⟩ := budget_gain T.D I nonempty (fun Y => T.score J Y (s+L))
    loss (fun _ => filter_subset _ _) (fun _ _ => min_le_left _ _)
    (fun Y i u => min_le_min le_rfl (card_le_card (T.increase (J:=J) (i:=i) (subset_insert u Y))))
    (fun Y i h => T.gain_row (ji.trans sub) Y (sub (mem_filter.mp h).1)
      (cap i (mem_filter.mp h).1) lots (mem_filter.mp h).2) room
  let I' := I \ loss Y
  let hit := fun (W : Finset G) (i : G) =>
    if Disjoint (T.reach J Y i) W then (0:ℕ) else 1
  let miss := fun W => I'.filter (fun i => Disjoint (T.reach J Y i) W)
  have monotone (W : Finset G) (i u : G) : hit W i ≤ hit (insert u W) i := by
    unfold hit
    split
    · exact Nat.zero_le _
    next h =>
      rw [if_neg (fun e => h (Disjoint.mono_right (subset_insert _ _) e))]
  have row (W) (i) (h : i ∈ miss W) :
      T.D.card*(1*hit W i)+s ≤ ∑ u ∈ T.D, 1*hit (insert u W) i := by
    obtain ⟨hi,dis⟩ := mem_filter.mp h
    obtain ⟨hi',rich⟩ := mem_sdiff.mp hi
    have count : s ≤ (T.reach J Y i).card :=
      le_of_not_gt (fun small => rich (mem_filter.mpr ⟨hi',small⟩))
    have incl : T.reach J Y i ⊆ T.D := T.reach_in (ji.trans sub) _ (sub hi')
    have sum := sum_le_sum (s:=T.D)
      (f:=fun u => if u ∈ T.reach J Y i then 1 else 0)
      (g:=fun u => 1*hit (insert u W) i)
      (fun u _ => by
        by_cases e : u ∈ T.reach J Y i
        · have h' : ¬Disjoint (T.reach J Y i) (insert u W) :=
            not_disjoint_iff.mpr ⟨u,e,mem_insert_self _ _⟩
          simp [e,hit,h']
        · simp [e])
    have f : T.D.filter (fun u => u ∈ T.reach J Y i) = T.reach J Y i := by
      ext u; rw [mem_filter]
      exact ⟨And.right,fun e => ⟨incl e,e⟩⟩
    rw [← Greedy.cardif,f] at sum
    simpa [hit,dis] using count.trans sum
  have b : T.D.card * (1*(I'.card*1)) < a*(Z*s) := by
    rw [one_mul,mul_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)) room'
  obtain ⟨W,_,sw,small'⟩ := budget_gain T.D I' nonempty hit miss
    (fun _ => filter_subset _ _) (fun _ _ => by unfold hit; split <;> omega)
    monotone row b
  refine ⟨Y,W,sy,sw,loss Y ∪ miss W,union_subset (filter_subset _ _)
    ((filter_subset _ _).trans sdiff_subset),(card_union_le _ _).trans (by omega),?_⟩
  intro i hi out
  rw [mem_union,not_or] at out
  have g : ¬Disjoint (T.reach J Y i) W :=
    fun e => out.2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,out.1⟩,e⟩)
  obtain ⟨v,hv,hW⟩ := not_disjoint_iff.mp g
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hW⟩
end Table
end Tab
#print axioms Tab.Table.catch_pairs

end Green27.Sparse
