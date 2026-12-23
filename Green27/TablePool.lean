import Green27.TableConflict

namespace Green27.Sparse
open Finset

namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
open scoped Classical

def OK (I : Finset G) (f : G → Finset G) (x y : G) : Prop :=
  x ∈ I ∧ y ∈ I ∧ x ≠ y ∧ y ∉ f x ∧ x ∉ f y

theorem OK.sym {I : Finset G} {f : G → Finset G} {x y : G} (h : OK I f x y) :
    OK I f y x := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

theorem loss_bound (D I : Finset G) (sub : I ⊆ D) (f : G → Finset G)
    {b : ℕ} (cap : ∀ x ∈ I, (f x).card < b) :
    ((D ×ˢ D).filter (fun z => ¬OK I f z.1 z.2)).card ≤
       2*(D.card*(D \ I).card + D.card + D.card*b) := by
  let B := ((D \ I) ×ˢ D) ∪ (D.image fun x => (x,x)) ∪
      (I.biUnion fun x => ({x}:Finset G) ×ˢ f x)
  have size : B.card ≤ D.card*(D \ I).card + D.card + D.card*b := by
    have hit : (I.biUnion fun x => ({x}:Finset G) ×ˢ f x).card ≤ D.card*b :=
      (card_biUnion_le_card_mul I _ b (fun x h => by simpa using (cap x h).le)).trans
        (Nat.mul_le_mul_right _ (card_le_card sub))
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ hit)
    exact (card_union_le _ _).trans (Nat.add_le_add
      (by rw [card_product,Nat.mul_comm]) card_image_le)
  have present (x y : G) (hx : x ∈ D) (hy : y ∈ D) (e : (x,y) ∉ B) :
      x ∈ I ∧ x ≠ y ∧ y ∉ f x := by
    have mem : x ∈ I := by
      by_contra n
      exact e (mem_union_left _ (mem_union_left _
        (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,n⟩,hy⟩)))
    refine ⟨mem,?_,?_⟩
    · rintro rfl
      exact e (mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun x => (x,x)) hx)))
    · intro c
      exact e (mem_union_right _ (mem_biUnion.mpr ⟨x,mem,mem_product.mpr
        ⟨mem_singleton_self _,c⟩⟩))
  have incl : (D ×ˢ D).filter (fun z => ¬OK I f z.1 z.2) ⊆ B ∪ B.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hd,bad⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hd
    by_cases xy : (x,y) ∈ B
    · exact mem_union_left _ xy
    by_cases yx : (y,x) ∈ B
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),yx,rfl⟩)
    obtain ⟨i,j,k⟩ := present _ _ hx hy xy
    obtain ⟨u,_,v⟩ := present _ _ hy hx yx
    exact (bad ⟨i,u,j,k,v⟩).elim
  rw [two_mul]
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add size (card_image_le.trans size)))

namespace Table
variable (T : Table G)
noncomputable def pool (I : Finset G) (l : ℕ) :=
  (T.D ×ˢ T.D).filter fun z => OK I (T.conflicts₁ I l) z.1 z.2 ∧
    OK I (T.conflicts₂ I l) (T.f z.1 z.2).1 (T.f z.1 z.2).2

theorem pool_loss {p : Frame G} {I M : Finset G} {r l b : ℕ}
    (valid : Accurate T p M (8*r)) (incl : I ⊆ T.D)
    (no : ¬T.ChartWitness p M I r l b) :
    ((T.D ×ˢ T.D) \ T.pool I l).card ≤
    10*(T.D.card*(T.D \ I).card + T.D.card + T.D.card*b) := by
  let B := (T.D ×ˢ T.D).filter (fun z => ¬OK I (T.conflicts₁ I l) z.1 z.2)
  let C := (T.D ×ˢ T.D).filter (fun z => ¬OK I (T.conflicts₂ I l) z.1 z.2)
  let g := fun z : G × G => T.f z.1 z.2
  let U := (T.D ×ˢ T.D).filter (fun z => g z ∈ C)
  have bound : U.card ≤ 4*C.card := by
    apply card_le_mul_card_image_of_maps_to (f:=g) (fun _ h => (mem_filter.mp h).2)
    intro y _
    refine le_trans (card_le_card ?_) (T.capacity y.1 y.2)
    exact filter_subset_filter _ (filter_subset _ _)
  have sub : (T.D ×ˢ T.D) \ T.pool I l ⊆ B ∪ U := by
    intro z hz
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hz
    by_cases h : OK I (T.conflicts₁ I l) z.1 z.2
    · have out : g z ∈ T.D ×ˢ T.D :=
        T.output _ (mem_product.mp mem).1 _ (mem_product.mp mem).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem,mem_filter.mpr
        ⟨out,fun e => miss (mem_filter.mpr ⟨mem,h,e⟩)⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
  have a := (card_le_card sub).trans (card_union_le _ _)
  have h := T.classify valid incl l b no
  have hb := loss_bound T.D I incl (T.conflicts₁ I l) (fun x h' => (h _ h').1)
  have hc := loss_bound T.D I incl (T.conflicts₂ I l) (fun x h' => (h _ h').2)
  unfold B C at *
  omega

variable {T : Table G} {I M N : Finset G} {p : Frame G} {r l : ℕ}
theorem members {i j : G} (h : (i,j) ∈ T.pool I l) :
    i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ (T.f i j).1 ∈ I ∧ (T.f i j).2 ∈ I ∧ (T.f i j).1 ≠ (T.f i j).2 := by
  obtain ⟨_,a,b⟩ := mem_filter.mp h
  exact ⟨a.1,a.2.1,a.2.2.1,b.1,b.2.1,b.2.2.1⟩

theorem pool_rev {i j : G} (h : (i,j) ∈ T.pool I l) : (j,i) ∈ T.pool I l := by
  obtain ⟨m,a,b⟩ := mem_filter.mp h
  have h' : OK I (T.conflicts₂ I l) (T.f j i).1 (T.f j i).2 := by rw [T.sym j i]; exact b
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp m).symm,a.sym,h'⟩

theorem no_double_out {i j u v : G} (h : (i,j) ∈ T.pool I l)
    (row : T.row i j u v) (a : T.hot I l i u) (b : T.hot I l i v) : False := by
  obtain ⟨_,hj,_,hu,hv,_⟩ := members h
  apply (mem_filter.mp h).2.1.2.2.2.1
  apply mem_filter.mpr
  refine ⟨hj,?_⟩
  change (T.f i j).1 ∈ T.outgoing I l i ∧ (T.f i j).2 ∈ T.outgoing I l i
  rcases row with e|e
  · exact ⟨mem_filter.mpr ⟨hu,by rwa [e]⟩,mem_filter.mpr ⟨hv,by rwa [e]⟩⟩
  · exact ⟨mem_filter.mpr ⟨hu,by rwa [e]⟩,mem_filter.mpr ⟨hv,by rwa [e]⟩⟩

theorem no_double_in {i j u v : G} (h : (i,j) ∈ T.pool I l)
    (row : T.row i j u v) (a : T.hot I l i u) (b : T.hot I l j u) : False := by
  obtain ⟨hi,hj,_,hu,hv,_⟩ := members h
  have ok := (mem_filter.mp h).2.2
  change OK I (T.conflicts₂ I l) (T.f i j).1 (T.f i j).2 at ok
  have ban : v ∉ T.conflicts₂ I l u := by
    rcases row with e|e <;> rw [e] at ok
    · exact ok.2.2.2.1
    · exact ok.2.2.2.2
  apply ban
  have mem : v ∈ I := by
    rcases row with e|e
    · rw [e] at hv; exact hv
    · rw [e] at hu; exact hu
  exact mem_filter.mpr ⟨mem,i,mem_filter.mpr ⟨hi,a⟩,j,mem_filter.mpr ⟨hj,b⟩,row⟩
end Table
end Tab
#print axioms Tab.Table.pool_loss
#print axioms Tab.Table.no_double_out
#print axioms Tab.Table.no_double_in

namespace Tab.Table
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable (T : Table G) (I : Finset G) (l : ℕ)

noncomputable def branch (Y W : Finset G) (j : G) :=
  (Y ×ˢ W).filter (fun p => (p.1,j) ∈ T.pool I l ∧ T.has p.1 j p.2 ∧ T.hot I l p.1 p.2)

noncomputable def pairs (Y W : Finset G) (j : G) :=
  (T.branch I l Y W j).image (fun p => ({p.1,p.2}:Finset G))

noncomputable def linkSet (i u : G) :=
  T.D.filter fun j => (i,j) ∈ T.pool I l ∧ T.has i j u

theorem branch_bound (Y W : Finset G) (j : G) :
    (T.branch I l Y W j).card ≤ 2*Y.card := by
  refine card_le_mul_card_image_of_maps_to (f:=Prod.fst)
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) _ ?_
  intro x _
  refine le_trans (card_le_card ?_) (card_le_two (a:=(x,(T.f x j).1)) (b:=(x,(T.f x j).2)))
  rintro ⟨i,u⟩ h
  obtain ⟨mem,e⟩ := mem_filter.mp h
  obtain ⟨_,_,hit,_⟩ := mem_filter.mp mem
  change i = x at e
  subst i
  change T.has x j u at hit
  rw [mem_insert,mem_singleton]
  rcases hit with h|h
  · exact Or.inl (Prod.ext rfl h.symm)
  · exact Or.inr (Prod.ext rfl h.symm)

theorem branch_thin (Y W : Finset G) (j : G) {r : ℕ}
    (thin : ¬Petal.packing (T.pairs I l Y W j) r) :
    (T.branch I l Y W j).card ≤ (r*2)*(2+l) := by
  let S := T.branch I l Y W j
  have ne : ∀ s ∈ T.pairs I l Y W j, s.Nonempty := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact insert_nonempty _ _
  have bound : ∀ s ∈ T.pairs I l Y W j, s.card ≤ 2 := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact card_le_two
  obtain ⟨D,sz,hit⟩ := Petal.transversal _ ne bound thin
  let rows := fun x => S.filter fun p => p.1=x
  let cols := fun x => S.filter fun p => p.2=x
  have hl (x) : (rows x).card ≤ 2 := by
    have sub : rows x ⊆ T.branch I l {x} W j := by
      intro p hp
      obtain ⟨a,e⟩ := mem_filter.mp hp
      obtain ⟨b,c⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton.mpr e,(mem_product.mp b).2⟩,c⟩
    simpa using (card_le_card sub).trans (T.branch_bound I l {x} W j)
  have hr (x) : (cols x).card ≤ l := by
    by_cases hot : T.hot I l j x
    · have empty : cols x = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨i,u⟩ h
        obtain ⟨a,e⟩ := mem_filter.mp h
        change u=x at e
        subst u
        obtain ⟨_,row,m,h1⟩ := mem_filter.mp a
        obtain ⟨v,rw⟩ := m.other
        exact no_double_in row rw h1 hot
      simp [empty]
    · apply le_trans _ (le_of_not_ge hot : (T.col I j x).card ≤ l)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨i,u⟩ h
        obtain ⟨a,e⟩ := mem_filter.mp h
        change u=x at e
        subst u
        obtain ⟨_,row,m,_⟩ := mem_filter.mp a
        obtain ⟨v,rw⟩ := m.other
        exact mem_filter.mpr ⟨(members row).1,rw.rev.mem⟩
      intro a ha b hb e
      exact Prod.ext e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have incl : S ⊆ D.biUnion (fun x => rows x ∪ cols x) := by
    intro p hp
    obtain ⟨x,hx,hD⟩ := hit _ (mem_image_of_mem (fun p : G × G => ({p.1,p.2} : Finset G)) hp)
    refine mem_biUnion.mpr ⟨x,hD,?_⟩
    rw [mem_insert,mem_singleton] at hx
    rcases hx with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,e.symm⟩)
  exact (card_le_card incl).trans ((card_biUnion_le_card_mul _ _ (2+l)
    (fun x _ => (card_union_le _ _).trans (Nat.add_le_add (hl x) (hr x)))).trans
    (Nat.mul_le_mul_right _ sz))

theorem cut_count (Y W : Finset G) :
    (∑ i ∈ Y, ∑ u ∈ W, (T.linkSet I l i u).card) ≤
      Y.card*W.card*l + ∑ j ∈ T.D, (T.branch I l Y W j).card := by
  let p := fun (z : G × G) (j : G) =>
    (z.1,j) ∈ T.pool I l ∧ T.has z.1 j z.2 ∧ T.hot I l z.1 z.2
  have each (z : G × G) (_ : z ∈ Y ×ˢ W) :
      (T.linkSet I l z.1 z.2).card ≤ l+(T.D.filter (p z)).card := by
    by_cases h : T.hot I l z.1 z.2
    · apply Nat.le_add_left_of_le
      exact card_le_card (fun j h' => mem_filter.mpr
        ⟨(mem_filter.mp h').1,(mem_filter.mp h').2.1,(mem_filter.mp h').2.2,h⟩)
    · apply Nat.le_add_right_of_le
      apply le_trans _ (le_of_not_ge h : (T.col I z.1 z.2).card ≤ l)
      exact card_le_card (fun j h' => mem_filter.mpr
        ⟨(members (mem_filter.mp h').2.1).2.1,(mem_filter.mp h').2.2⟩)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_product,
    Greedy.double_count (Y ×ˢ W) T.D p,sum_product] at e
  exact e

end Tab.Table
#print axioms Tab.Table.cut_count
#print axioms Tab.Table.branch_thin

namespace Tab.Table
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {T : Table G} {M N I : Finset G} {r l L : ℕ} {p : Frame G}

theorem all_distinct (valid : Accurate T p M (8*r))
    (eq : I=T.D \ touched p M T.D N r)
    {i j u v} (h : (i,j) ∈ T.pool I l) (row : T.row i j u v) :
    j ≠ v := by
  rintro rfl
  subst I
  obtain ⟨hi,hj,_⟩ := members h
  have a := (mem_sdiff.mp hi).1
  have b := (mem_sdiff.mp hj).1
  have cost := row.cost valid a b
  rw [add_sub_add_right_eq_sub] at cost
  have ne : u ≠ i := by
    rintro rfl
    have n := T.different _ a _ b
    rcases row with e|e <;> rw [e] at n
    · exact n (Or.inl ⟨rfl,rfl⟩)
    exact n (Or.inr ⟨rfl,rfl⟩)
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr
    ⟨a,u,(row.out a b).1,ne,cost.incl subset_union_left (by omega)⟩)

theorem cut [Fintype G] (valid : Accurate T p M (8*r))
    (eq : I=T.D \ touched p M T.D N r) (sat : Saturated p M T.D N r L)
    (pos : 1 ≤ r) (Y W : Finset G) {q k : ℕ} (qp : 0 < q)
    (room : (T.D.card:ℝ)*q < Real.exp ((k:ℝ)/(q:ℝ)^2)) :
    (∑ i ∈ Y, ∑ u ∈ W, (T.linkSet I l i u).card) ≤
      Y.card*W.card*l + T.D.card*((k*2)*(2+l)) +
        L*((Y.card+W.card)/q)*(2*Y.card) := by
  let F := T.pairs I l Y W
  let Z := T.D.filter fun j => Petal.packing (F j) k
  have pp : ∀ j ∈ Z, ∃ P : Finset (Finset G), P ⊆ F j ∧ k ≤ P.card ∧
      Set.PairwiseDisjoint (P : Set (Finset G)) id := fun j hj => (mem_filter.mp hj).2
  choose! P sub big dis using pp
  have checks : ∀ j ∈ Z, ∀ B ∈ P j, B.card ≤ 2 ∧ B ⊆ Y ∪ W := by
    intro j hj B hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (sub j hj hb)
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hv).1
    exact ⟨card_le_two,insert_subset (mem_union_left _ x)
      (singleton_subset_iff.mpr (mem_union_right _ y))⟩
  obtain ⟨S,_,cost,hits⟩ := Selection.hit (Y ∪ W) Z P qp big dis checks
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
      (Nat.cast_nonneg _)) room)
  have got (j) (hj : j ∈ Z) :
      ∃ i ∈ S, ∃ u ∈ S, (i,j) ∈ T.pool I l ∧ T.has i j u := by
    obtain ⟨B,hb,bs⟩ := hits j hj
    obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp (sub j hj hb)
    obtain ⟨_,m,h,_⟩ := mem_filter.mp hu
    exact ⟨i,bs (mem_insert_self _ _),u,bs (mem_insert_of_mem (mem_singleton_self _)),m,h⟩
  have fresh : Z ⊆ T.D \ touched p M T.D N r := by
    intro j hj
    obtain ⟨_,_,_,_,m,_⟩ := got j hj
    rw [← eq]
    exact (members m).2.1
  have eligible : ∀ j ∈ Z, ∃ v ∈ T.D, v ≠ j ∧ p.Cheap (M ∪ S) (10*r) (j-v) := by
    intro j hj
    obtain ⟨i,hi,u,hu,m,h⟩ := got j hj
    obtain ⟨v,row⟩ := h.other
    have incl : I ⊆ T.D := by rw [eq]; exact sdiff_subset
    obtain ⟨a,b,_⟩ := members m
    have e := row.cost valid (incl a) (incl b)
    refine ⟨v,(row.out (incl a) (incl b)).2,(all_distinct valid eq m row).symm,?_⟩
    have diff := (p.mark (mem_union_right M hu)).sub (p.mark (mem_union_right M hi))
    rw [show j-v=i+j-(u+v)+(u-i) by abel]
    exact ((e.incl subset_union_left le_rfl).add diff).incl Subset.rfl (by omega)
  have zc : Z.card ≤ L*((Y.card+W.card)/q) := by
    refine (sat.noGain fresh eligible).trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.le_div_iff_mul_le qp).mpr (by rw [mul_comm]; exact cost.trans (card_union_le _ _))
  have row (j) (hj : j ∈ T.D) : (T.branch I l Y W j).card ≤
      (k*2)*(2+l) + (if j ∈ Z then 2*Y.card else 0) := by
    by_cases hz : j ∈ Z
    · rw [if_pos hz]; exact Nat.le_add_left_of_le (T.branch_bound I l Y W j)
    rw [if_neg hz,add_zero]
    exact T.branch_thin I l Y W j (fun a => hz (mem_filter.mpr ⟨hj,a⟩))
  have total := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have h : T.D.filter (fun j => j ∈ Z) ⊆ Z := fun _ a => (mem_filter.mp a).2
  refine (T.cut_count I l Y W).trans ?_
  rw [add_assoc]
  exact Nat.add_le_add_left (total.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((card_le_card h).trans zc)) _)) _

end Tab.Table
#print axioms Tab.Table.cut

end Green27.Sparse
