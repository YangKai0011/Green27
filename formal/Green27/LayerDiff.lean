import Green27.LayerBase

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
def pairs (c : I → K) (d : (I → ℤ) × K × K) :=
  (univ : Finset ((I × K) × (I × K))).filter fun p => point c p.1 - point c p.2 = d

theorem pairs_card (c : I → K) (d) :
    (pairs c d).card = (Selected.freq (set c) d).card := by
  apply card_bij (fun p _ => point c p.1)
  · intro p hp
    have e := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem _,by rw [← e,sub_sub_cancel];exact mem _⟩
  · intro a ha b hb h
    apply Prod.ext (injective c h)
    have z := ((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
    rw [h] at z
    exact injective c (by linear_combination (norm:=abel) -z)
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp a
  obtain ⟨q,_,e⟩ := mem_image.mp b
  exact ⟨(p,q),mem_filter.mpr ⟨mem_univ _,by change point c p-point c q = d;rw [e,sub_sub_cancel]⟩,rfl⟩

theorem zero_index {i j : I} (h : basis i-basis j=0) : i=j := by
  by_contra n
  have e := congrFun (sub_eq_zero.mp h) j
  simp [basis,n] at e

theorem same_difference (h : Admissible c) {i : I} {x y u v : K} (n : x ≠ y)
    (e : point c (i,x)-point c (i,y)=point c (i,u)-point c (i,v)) : x=u ∧ y=v := by
  have k : point c (i,x)+point c (i,v)=point c (i,u)+point c (i,y) := by
    linear_combination (norm:=abel) e
  rcases within h k with ⟨a,b⟩|⟨a,_⟩
  · exact ⟨congrArg Prod.snd a,congrArg Prod.snd b.symm⟩
  exact (n (congrArg Prod.snd a)).elim

theorem cross_difference (h : Admissible c) {i j : I} (ne : i ≠ j) {x y u v : K}
    (e : point c (i,x)-point c (j,y)=point c (i,u)-point c (j,v)) :
    (x=u ∧ y=v) ∨
    (u = 2*c j*(y-x)/(c i-c j)-x ∧ v = 2*c j*(y-x)/(c i-c j)-x+y-x) := by
  simp only [point,Prod.mk_sub_mk,Prod.mk.injEq] at e
  obtain ⟨_,e,t⟩ := e
  have z : (x-u)*((c i-c j)*(x+u)-2*c j*(y-x))=0 := by
    linear_combination t - c j*(y+v-x+u)*e
  rcases mul_eq_zero.mp z with a|a
  · have b := sub_eq_zero.mp a
    exact .inl ⟨b,by linear_combination b-e⟩
  have b : u = 2*c j*(y-x)/(c i-c j)-x := by
    rw [eq_sub_iff_add_eq,eq_div_iff (sub_ne_zero.mpr (h.inj.ne ne))]
    linear_combination a
  exact .inr ⟨b,by rw [← b];linear_combination e⟩
end Layers

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
theorem differences (h : Admissible c) (d : 2 ≤ Fintype.card I) :
    Additive.differences (set c) (Fintype.card I) := by
  intro z nz
  change (Selected.freq (set c) z).card ≤ _
  rw [← pairs_card]
  by_cases t : z.1 = 0
  · have k (p : (I × K) × (I × K)) (hp : p ∈ pairs c z) : p.1.1=p.2.1 :=
      zero_index ((congrArg Prod.fst (mem_filter.mp hp).2).trans t)
    rw [← card_univ]
    apply card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
    rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ a ⟨⟨l,u⟩,⟨m,v⟩⟩ b e
    obtain rfl : i=l := e
    obtain rfl : i=j := k _ a
    obtain rfl : i=m := k _ b
    have n : x ≠ y := by
      rintro rfl
      exact nz (((mem_filter.mp a).2).symm.trans (sub_self _))
    obtain ⟨rfl,rfl⟩ := same_difference h n (((mem_filter.mp a).2).trans (mem_filter.mp b).2.symm)
    rfl
  rcases (pairs c z).eq_empty_or_nonempty with e|⟨⟨⟨i,x⟩,⟨j,y⟩⟩,a⟩
  · simp [e]
  have r : point c (i,x)-point c (j,y)=z := (mem_filter.mp a).2
  have ne : i ≠ j := by
    rintro rfl
    exact t (by rw [← r];change basis i-basis i=0;abel)
  let w := 2*c j*(y-x)/(c i-c j)-x
  refine le_trans (card_le_card (t:={((i,x),(j,y)),((i,w),(j,w+y-x))}) ?_) (card_le_two.trans d)
  rintro ⟨⟨l,u⟩,⟨m,v⟩⟩ b
  have eq : point c (i,x)-point c (j,y) = point c (l,u)-point c (m,v) :=
    r.trans (mem_filter.mp b).2.symm
  have idx := index_diff (i:=i) (j:=j) (k:=l) (l:=m) (congrArg Prod.fst eq)
  obtain ⟨rfl,rfl⟩ := idx.resolve_right (fun a => ne a.1)
  rcases cross_difference h ne eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_singleton_self _)

theorem attained (h : Admissible c) (d : 2 ≤ Fintype.card I) :
    ∃ v, v ≠ 0 ∧ (Selected.freq (set c) v).card = Fintype.card I := by
  let v : (I → ℤ) × K × K := (0,1,0)
  have n : v ≠ 0 := fun e => one_ne_zero (congrArg (fun p : (I → ℤ) × K × K => p.2.1) e)
  refine ⟨v,n,le_antisymm (differences h d v n) ?_⟩
  rw [← pairs_card,← card_univ]
  let f (i : I) := ((i,(1:K)/2),(i,-((1:K)/2)))
  apply card_le_card_of_injOn f
  · intro i _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [f,point,Prod.mk_sub_mk,v,Prod.mk.injEq,sub_self,neg_sq]
    have := h.two
    exact ⟨trivial,by field_simp;ring,trivial⟩
  exact fun i _ j _ e => congrArg (fun p : (I × K) × (I × K) => p.1.1) e
end Layers

namespace Layers
variable {Q d : ℕ} [Fact Q.Prime]
def coeff (Q d : ℕ) (i : Fin d) : ZMod Q := ↑(i.val+1)
theorem coefficients (big : 5 ≤ Q) (small : d ≤ (Q-1)/2) :
    Admissible (coeff Q d) := by
  have k (n : ℕ) (p : 0 < n) (a : n < Q) : (n : ZMod Q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt p a)
  constructor
  · intro i j e
    have m := congrArg ZMod.val e
    rw [coeff,coeff,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at m
    omega
  · intro i;exact k _ (by omega) (by omega)
  · intro i j;rw [coeff,coeff,← Nat.cast_add]
    exact k _ (by omega) (by omega)
  simpa using k 2 (by omega) (by omega)

theorem prime_layers (big : 5 ≤ Q) (lo : 2 ≤ d) (hi : d ≤ (Q-1)/2) :
    let c := coeff Q d
    let A := set c
    A.card = d*Q ∧ Additive.differences A d ∧
    (∃ v, v ≠ 0 ∧ (Selected.freq A v).card = d) ∧
    (∀ a ∈ A, (A.filter (Additive.repeated A a)).card = (d-1)*(Q-1)) ∧
    (∀ a ∈ A, ∀ u ∈ A, ∀ v ∈ A, a+a=u+v → a=u ∧ a=v) := by
  intro c A
  have h : Admissible c := coefficients big hi
  have k : 2 ≤ Fintype.card (Fin d) := by simpa
  refine ⟨by simp [A,size,ZMod.card],by simpa [A] using differences h k,
    by simpa [A] using attained h k,?_,?_⟩
  · intro a ha
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
    simpa [A,ZMod.card] using partners h i x
  intro a ha u hu v hv eq
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j,y⟩,_,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨k,z⟩,_,rfl⟩ := mem_image.mp hv
  rcases within h eq with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨congrArg _ a,congrArg _ b⟩
  exact ⟨congrArg _ b,congrArg _ a⟩
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Layers.pairs_card
#print axioms Green27.Repair.Layers.same_difference
#print axioms Green27.Repair.Layers.cross_difference
#print axioms Green27.Repair.Layers.differences
#print axioms Green27.Repair.Layers.attained
#print axioms Green27.Repair.Layers.coefficients
#print axioms Green27.Repair.Layers.prime_layers
