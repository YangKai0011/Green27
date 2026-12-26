import Green27.LayerDiff

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def fiber (A : Finset G) (s : G) := A.offDiag.filter fun p => p.1+p.2=s

theorem fiber_pair {A : Finset G} {x y s : G} (h : (x,y) ∈ fiber A s) :
    {(x,y),(y,x)} ⊆ fiber A s := by
  have t := h
  simp only [fiber,mem_filter,mem_offDiag] at t
  have k : (y,x) ∈ fiber A s :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨t.1.2.1,t.1.1,Ne.symm t.1.2.2⟩,(add_comm y x).trans t.2⟩
  exact insert_subset h (singleton_subset_iff.mpr k)

theorem pair_card {A : Finset G} {x y s : G} (h : (x,y) ∈ fiber A s) :
    ({(x,y),(y,x)} : Finset _).card = 2 := by
  apply card_pair
  exact fun e => (mem_offDiag.mp (mem_filter.mp h).1).2.2 (congrArg Prod.fst e)

theorem fiber_cases {A : Finset G} {x y s : G} (h : (x,y) ∈ fiber A s) :
    (if repeated A x y then 4 else 2) ≤ (fiber A s).card ∧
      (¬repeated A x y → (fiber A s).card = 2) := by
  have nh := (mem_offDiag.mp (mem_filter.mp h).1).2.2
  have xy : x+y=s := (mem_filter.mp h).2
  split
  · rename_i r
    refine ⟨?_,fun n => (n r).elim⟩
    obtain ⟨_,u,hu,v,hv,ne,e,t⟩ := r
    have k : (u,v) ∈ fiber A s := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hu,hv,ne⟩,e.symm.trans xy⟩
    have dis : Disjoint ({(x,y),(y,x)} : Finset _) {(u,v),(v,u)} := by
      rw [disjoint_left]
      intro z a b
      simp only [mem_insert,mem_singleton] at a b
      rcases a with rfl|rfl <;> simp only [Prod.mk.injEq] at b <;> tauto
    have ub := card_le_card (union_subset (fiber_pair h) (fiber_pair k))
    rw [card_union_of_disjoint dis,pair_card h,pair_card k] at ub
    exact ub
  rename_i r
  have b : fiber A s ⊆ {(x,y),(y,x)} := by
    rintro ⟨u,v⟩ f
    obtain ⟨m,e⟩ := mem_filter.mp f
    obtain ⟨a,b,n⟩ := mem_offDiag.mp m
    by_contra z
    apply r
    refine ⟨nh,u,a,v,b,n,xy.trans e.symm,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp at z
  have e := Subset.antisymm b (fiber_pair h)
  rw [e,pair_card h]
  simp

theorem deficit_identity (A : Finset G) (f : ∀ s, (fiber A s).card ≤ 4)
    (k : ℕ) (partners : ∀ x ∈ A, (A.filter (repeated A x)).card = k) :
    4 * (A.card.choose 2 - (restricted A).card) = A.card*k := by
  let rep (p : G × G) := if repeated A p.1 p.2 then 1 else (0:ℕ)
  have total : ∑ p ∈ A.offDiag, rep p = A.card*k := by
    rw [← sum_fiberwise_of_maps_to (s:=A.offDiag) (t:=A) (g:=Prod.fst)
      (fun _ m => (mem_offDiag.mp m).1) rep]
    have e (x) (a : x ∈ A) : ∑ p ∈ A.offDiag with p.1=x, rep p = k := by
      rw [← partners x a]
      change (∑ p ∈ A.offDiag with p.1=x, if repeated A p.1 p.2 then 1 else 0) = _
      rw [← card_filter]
      apply card_bij (fun p _ => p.2)
      · intro p hp
        obtain ⟨t,z⟩ := mem_filter.mp hp
        obtain ⟨m,rfl⟩ := mem_filter.mp t
        exact mem_filter.mpr ⟨(mem_offDiag.mp m).2.1,z⟩
      · intro p hp q hq v
        exact Prod.ext (((mem_filter.mp (mem_filter.mp hp).1).2).trans
          (mem_filter.mp (mem_filter.mp hq).1).2.symm) v
      intro y hy
      obtain ⟨b,u⟩ := mem_filter.mp hy
      exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,u.1⟩,rfl⟩,u⟩,rfl⟩
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
  have localSum (s) (hs : s ∈ restricted A) :
      2*(fiber A s).card = 4 + ∑ p ∈ fiber A s, rep p := by
    obtain ⟨⟨x,y⟩,m,a⟩ := mem_image.mp hs
    have z := fiber_cases (show (x,y) ∈ fiber A s from mem_filter.mpr ⟨m,a⟩)
    by_cases k : (fiber A s).card = 2
    · have t (p) (hp : p ∈ fiber A s) : rep p = 0 := by
        have l := (fiber_cases (x:=p.1) (y:=p.2) hp).1
        unfold rep
        split <;> split_ifs at l <;> omega
      rw [sum_congr rfl t,sum_const_zero,k]
      norm_num
    have h (p) (hp : p ∈ fiber A s) : rep p = 1 := by
      exact if_pos (Classical.byContradiction fun r => k ((fiber_cases (x:=p.1) (y:=p.2) hp).2 r))
    have j := f s
    rw [sum_congr rfl h,sum_const,smul_eq_mul]
    have u := z.1
    have v := z.2
    split_ifs at u <;> rename_i r
    · omega
    exact (k (v r)).elim
  have M (p) (hp : p ∈ A.offDiag) : p.1+p.2 ∈ restricted A := mem_image_of_mem _ hp
  have t := sum_congr (s₁:=restricted A) rfl localSum
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold fiber at t
  have a := sum_card_fiberwise_eq_card_filter A.offDiag (restricted A) (fun p => p.1+p.2)
  rw [filter_eq_self.mpr M] at a
  rw [a,sum_fiberwise_of_maps_to M rep,total,offDiag_card] at t
  have v := Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  rw [Nat.choose_two_right]
  rw [Nat.mul_sub A.card A.card 1,Nat.mul_one] at v ⊢
  omega
end Selected

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
theorem at_most_four (h : Admissible c) (s) :
    (Selected.fiber (set c) s).card ≤ 4 := by
  rcases (Selected.fiber (set c) s).eq_empty_or_nonempty with t|⟨⟨x,y⟩,t⟩
  · simp [t]
  obtain ⟨m,rfl⟩ := mem_filter.mp t
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp m
  obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hy
  let pairset (u v : K) := ({(point c (i,u),point c (j,v)),
    (point c (j,v),point c (i,u))} : Finset _)
  let P := pairset a b
  let Q := pairset (flipX (c i) (c j) a b) (flipY (c i) (c j) a b)
  refine le_trans (card_le_card (t:=P ∪ Q) ?_)
    ((card_union_le P Q).trans (Nat.add_le_add card_le_two card_le_two))
  rintro ⟨u,v⟩ r
  obtain ⟨p,e⟩ := mem_filter.mp r
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp p
  obtain ⟨⟨k,d⟩,_,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨l,f⟩,_,rfl⟩ := mem_image.mp hv
  change point c (k,d)+point c (l,f) = point c (i,a)+point c (j,b) at e
  rcases indices (i:=i) (j:=j) (k:=k) (l:=l) (congrArg Prod.fst e.symm) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases roots h e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_insert_self _ _)
    exact mem_union_right _ (mem_insert_self _ _)
  rw [add_comm (point c (j,d))] at e
  rcases roots h e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))

theorem deficit (h : Admissible c) :
    4*((set c).card.choose 2 - (Additive.restricted (set c)).card) =
      Fintype.card I * (Fintype.card I-1)* Fintype.card K * (Fintype.card K-1) := by
  have e (a) (ha : a ∈ set c) : ((set c).filter (Additive.repeated (set c) a)).card =
      (Fintype.card I-1)*(Fintype.card K-1) := by
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
    exact partners h i x
  rw [Selected.deficit_identity _ (at_most_four h) _ e,size]
  ring

theorem prime_deficit {Q d : ℕ} [Fact Q.Prime] (big : 5 ≤ Q) (small : d ≤ (Q-1)/2) :
    let A := set (coeff Q d)
    A.card.choose 2 - (Additive.restricted A).card = d*(d-1)*Q*(Q-1)/4 := by
  intro A
  have e := deficit (coefficients big small)
  simp only [Fintype.card_fin,ZMod.card] at e
  unfold A
  omega
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Selected.fiber_cases
#print axioms Green27.Repair.Selected.deficit_identity
#print axioms Green27.Repair.Layers.at_most_four
#print axioms Green27.Repair.Layers.prime_deficit
