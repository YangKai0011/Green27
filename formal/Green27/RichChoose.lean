import Green27.LayerDeficit

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
def orient (p : G × G) : G × G :=
  Classical.choose (show ∃ q, q=p ∨ q=p.swap from ⟨p,Or.inl rfl⟩)
theorem orient_cases (p : G × G) : orient p=p ∨ orient p=p.swap :=
  Classical.choose_spec (show ∃ q, q=p ∨ q=p.swap from ⟨p,Or.inl rfl⟩)
theorem orient_swap (p : G × G) : orient p.swap=orient p := by
  have h : (fun q => q=p.swap ∨ q=p.swap.swap) = (fun q => q=p ∨ q=p.swap) := by
    funext q
    simp only [Prod.swap_swap,or_comm]
  unfold orient
  congr
theorem orient_fixed (p : G × G) : orient (orient p) = orient p := by
  rcases orient_cases p with e|e
  · exact congrArg orient e
  rw [e,orient_swap,e]
def sides (A : Finset G) := A.offDiag.image orient
def output (p : G × G) := p.1+p.2
def batch (A : Finset G) (z : G) := (sides A).filter fun p => output p=z
def chosen (A : Finset G) := (sides A).filter fun p => 2 ≤ (batch A (output p)).card

theorem in_side {p : G × G} {A : Finset G} (h : p ∈ sides A) :
    p ∈ A.offDiag ∧ orient p=p := by
  obtain ⟨q,m,rfl⟩ := mem_image.mp h
  refine ⟨?_,orient_fixed _⟩
  rcases orient_cases q with e|e
  · rwa [e]
  rw [e,mem_offDiag]
  obtain ⟨a,b,c⟩ := mem_offDiag.mp m
  exact ⟨b,a,c.symm⟩

theorem sum_of_side (p : G × G) : output (orient p) = output p := by
  rcases orient_cases p with e|e
  · rw [e]
  rw [e]; exact add_comm _ _

theorem side_count (A : Finset G) : (sides A).card = A.card.choose 2 := by
  have f (p) (h : p ∈ sides A) :
      (A.offDiag.filter fun i => orient i=p).card = 2 := by
    obtain ⟨a,b⟩ := in_side h
    obtain ⟨l,r,n⟩ := mem_offDiag.mp a
    have k : A.offDiag.filter (fun i => orient i=p) = {p,p.swap} := by
      ext i
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,rfl⟩
        rcases orient_cases i with e|e
        · exact Or.inl e.symm
        exact Or.inr (by rw [e,Prod.swap_swap])
      rintro (rfl|rfl)
      · exact ⟨a,b⟩
      exact ⟨mem_offDiag.mpr ⟨r,l,n.symm⟩,(orient_swap _).trans b⟩
    rw [k,card_pair (fun e => n (congrArg Prod.fst e))]
  have z := sum_card_fiberwise_eq_card_filter A.offDiag (sides A) orient
  rw [sum_congr rfl f,sum_const,smul_eq_mul,filter_eq_self.mpr (fun i (hi : i ∈ A.offDiag) =>
    (show orient i ∈ sides A from mem_image_of_mem orient hi)),offDiag_card] at z
  rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one];omega

theorem chosen_count (A : Finset G) :
    A.card.choose 2 ≤ (chosen A).card + (restricted A).card := by
  let S := sides A
  let f p := 2 ≤ (batch A (output p)).card
  have z : (S.filter fun p => ¬f p).card ≤ (restricted A).card := by
    apply card_le_card_of_injOn output
    · intro p hp
      exact mem_image_of_mem _ (in_side (mem_filter.mp hp).1).1
    intro p hp q hq eq
    have u : (batch A (output p)).card ≤ 1 := by
      have k := (mem_filter.mp hp).2
      unfold f at k;omega
    exact card_le_one.mp u p (mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩)
      q (mem_filter.mpr ⟨(mem_filter.mp hq).1,eq.symm⟩)
  rw [← side_count,← card_filter_add_card_filter_not (s:=sides A) f]
  exact Nat.add_le_add_left z _

theorem repeated_chosen {A : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ A)
    (r : repeated A x y) : orient (x,y) ∈ chosen A := by
  obtain ⟨n,u,a,v,b,m,e,t⟩ := r
  have p : orient (x,y) ∈ sides A := mem_image_of_mem _ (mem_offDiag.mpr ⟨hx,hy,n⟩)
  have q : orient (u,v) ∈ sides A := mem_image_of_mem _ (mem_offDiag.mpr ⟨a,b,m⟩)
  refine mem_filter.mpr ⟨p,?_⟩
  by_contra! z
  have l := card_le_one.mp (show (batch A (output (orient (x,y)))).card ≤ 1 by omega)
    _ (mem_filter.mpr ⟨p,rfl⟩) _ (mem_filter.mpr ⟨q,by rw [sum_of_side,sum_of_side];exact e.symm⟩)
  apply t
  rcases orient_cases (x,y) with a|a <;> rcases orient_cases (u,v) with b|b <;>
    rw [a,b] at l <;> simp only [Prod.swap_prod_mk,Prod.mk.injEq] at l <;> tauto
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
theorem rotate_set {X : Type} (S : Finset X) (h : 2 ≤ S.card) :
    ∃ f : Equiv.Perm S, ∀ i, f i ≠ i := by
  let n := Fintype.card S
  have hn : 2 ≤ n := by simpa [n] using h
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 < n) := ⟨by omega⟩
  let e : S ≃ Fin n := Fintype.equivFin S
  refine ⟨(e.trans (Equiv.addRight 1)).trans e.symm,?_⟩
  intro i k
  have t : e i + 1 = e i := by simpa using congrArg e k
  have z : (1 : Fin n) = 0 := add_left_cancel (t.trans (add_zero _).symm)
  have b := congrArg Fin.val z
  simp [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n)] at b

theorem successors (A : Finset G) :
    ∃ f : (G × G) → (G × G), Set.InjOn f (chosen A) ∧
      ∀ p ∈ chosen A, f p ∈ sides A ∧ output (f p) = output p ∧ f p ≠ p := by
  choose F u using fun z (hz : 2 ≤ (batch A z).card) => rotate_set (batch A z) hz
  let k (p : G × G) (hp : p ∈ chosen A) : batch A (output p) :=
    ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩⟩
  let f (p : G × G) := if hp : p ∈ chosen A then
      (F (output p) (mem_filter.mp hp).2 (k p hp)).val else p
  have v (p) (hp : p ∈ chosen A) : f p ∈ sides A ∧ output (f p) = output p ∧ f p ≠ p := by
    unfold f
    rw [dif_pos hp]
    have a := mem_filter.mp (F (output p) (mem_filter.mp hp).2 (k p hp)).property
    exact ⟨a.1,a.2,fun e => u _ _ _ (Subtype.ext e)⟩
  refine ⟨f,?_,v⟩
  intro i hi j hj eq
  have e : output i = output j := by rw [← (v i hi).2.1,eq,(v j hj).2.1]
  have localInj (z : G) (h : 2 ≤ (batch A z).card) (a b : G × G)
      (ha : a ∈ batch A z) (hb : b ∈ batch A z)
      (w : (F z h ⟨a,ha⟩).val=(F z h ⟨b,hb⟩).val) : a=b :=
    congrArg Subtype.val ((F z h).injective (Subtype.ext w))
  have t (p) (hp : p ∈ chosen A) (z) (h : output p=z) (l : 2 ≤ (batch A z).card)
      (a : p ∈ batch A z) : f p = (F z l ⟨p,a⟩).val := by
    subst z
    rw [show f p = _ from dif_pos hp]
  have ij : i ∈ batch A (output j) := mem_filter.mpr
      ⟨(mem_filter.mp hi).1,e⟩
  have l := (mem_filter.mp hj).2
  exact localInj (output j) l i j ij (k j hj).property
    ((t i hi _ e l ij).symm.trans (eq.trans (t j hj _ rfl l (k j hj).property)))
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.side_count
#print axioms Green27.Repair.Selected.chosen_count
#print axioms Green27.Repair.Selected.repeated_chosen
#print axioms Green27.Repair.Selected.rotate_set
#print axioms Green27.Repair.Selected.successors
