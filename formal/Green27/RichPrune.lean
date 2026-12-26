import Green27.FineRows

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Labels index equations. Distinct labels may stand for the same equality. -/
def retained (edges : Finset E) (ends : E → Finset V) (S : Finset V) :=
  edges.filter fun e => ends e ⊆ S
def through (edges : Finset E) (ends : E → Finset V) (x : V) :=
  edges.filter fun e => x ∈ ends e

theorem delete (edges : Finset E) (ends : E → Finset V) (S : Finset V) (x : V) :
    (retained edges ends (S.erase x)).card +
      (through (retained edges ends S) ends x).card = (retained edges ends S).card := by
  have e : retained edges ends (S.erase x) =
      (retained edges ends S).filter fun i => x ∉ ends i := by
    ext i
    simp only [retained,mem_filter]
    constructor
    · rintro ⟨h,a⟩
      exact ⟨⟨h,fun j hj => (mem_erase.mp (a hj)).2⟩,fun t => (mem_erase.mp (a t)).1 rfl⟩
    rintro ⟨⟨h,a⟩,b⟩
    exact ⟨h,fun j hj => mem_erase.mpr ⟨fun e => b (e ▸ hj),a hj⟩⟩
  rw [e,add_comm]
  exact card_filter_add_card_filter_not (fun i => x ∈ ends i)

theorem prune (A : Finset V) (edges : Finset E) (ends : E → Finset V)
    (inside : ∀ e ∈ edges, ends e ⊆ A)
    (four : ∀ e ∈ edges, (ends e).card = 4)
    (linear : ∀ S ⊆ A, ∀ x ∈ S, (through (retained edges ends S) ends x).card ≤ 2*S.card)
    (δ : ℝ) (dp : 0 < δ) (small : δ ≤ 1) (ap : A.Nonempty)
    (dense : δ*A.card^2/2 ≤ (edges.card:ℝ)) :
    ∃ S ⊆ A, δ*A.card/4 ≤ (S.card:ℝ) ∧
      δ*A.card^2/4 ≤ ((retained edges ends S).card:ℝ) ∧
      ∀ x ∈ S, δ*A.card/4 ≤ ((through (retained edges ends S) ends x).card:ℝ) := by
  let t := δ*(A.card:ℝ)/4
  let cost (S : Finset V) := ((retained edges ends S).card:ℝ) - t*S.card
  obtain ⟨S,hs,maxi⟩ := exists_max_image A.powerset cost (powerset_nonempty _)
  have sub := mem_powerset.mp hs
  have n : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ap
  have tp : 0 < t := by unfold t;positivity
  have surv : δ*A.card^2/4 ≤ ((retained edges ends S).card:ℝ) := by
    have h := maxi A (mem_powerset.mpr Subset.rfl)
    have u : retained edges ends A = edges := filter_eq_self.mpr inside
    unfold cost at h
    rw [u] at h
    have c : 0 ≤ t*S.card := by positivity
    unfold t at h c
    linarith only [h,c,dense]
  have deg (x) (hx : x ∈ S) : t ≤ ((through (retained edges ends S) ends x).card:ℝ) := by
    have h := maxi (S.erase x) (mem_powerset.mpr ((erase_subset _ _).trans sub))
    have a : ((retained edges ends (S.erase x)).card:ℝ) +
        (through (retained edges ends S) ends x).card = (retained edges ends S).card := by
      exact_mod_cast delete edges ends S x
    have b : ((S.erase x).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hx
    unfold cost at h
    linarith only [h,a,congrArg (fun y : ℝ => t*y) b]
  let T := retained edges ends S
  have sum : 4*T.card ≤ S.card*(2*S.card) := by
    have e : ∑ x ∈ S, (through T ends x).card = ∑ i ∈ T, (ends i).card := by
      simp only [through,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun h => (mem_filter.mp hi).2 h)
    have k := sum_le_sum (s:=S) (fun x hx => linear S sub x hx)
    change (∑ x ∈ S, (through T ends x).card) ≤ _ at k
    have g : (∑ i ∈ T, (ends i).card) = ∑ _i ∈ T, 4 :=
      sum_congr rfl fun i hi => four i (mem_filter.mp hi).1
    rw [e,g,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm T.card] at k
    exact k
  have ss : 4*(T.card:ℝ) ≤ S.card*(2*(S.card:ℝ)) := by exact_mod_cast sum
  change δ*A.card^2/4 ≤ (T.card:ℝ) at surv
  refine ⟨S,sub,?_,surv,deg⟩
  have v : (δ*(A.card:ℝ))^2 ≤ δ*(A.card:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ δ*(A.card:ℝ)^2 by positivity)]
  by_contra! z
  nlinarith only [v,ss,surv,mul_self_lt_mul_self (Nat.cast_nonneg _ (α:=ℝ)) z]
end Selected

namespace Selected
variable {V E : Type} [DecidableEq V] [DecidableEq E]
theorem degree_bound (edges : Finset E) (ends : E → Finset V) (mate : E → V → V)
    (paired : ∀ e ∈ edges, ∀ x ∈ ends e, mate e x ∈ ends e)
    (twice : ∀ x y, ((through edges ends x).filter (fun e => mate e x = y)).card ≤ 2)
    (S : Finset V) (x : V) :
    (through (retained edges ends S) ends x).card ≤ 2*S.card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun e => mate e x)
  · intro e he
    obtain ⟨m,h⟩ := mem_filter.mp he
    obtain ⟨z,u⟩ := mem_filter.mp m
    exact u (paired e z x h)
  intro y _
  refine le_trans (card_le_card ?_) (twice x y)
  intro e he
  simp only [through,retained,mem_filter] at he ⊢
  tauto

variable {G : Type} [AddCommGroup G] [DecidableEq G]
def freq (A : Finset G) (v : G) := A.filter fun z => z-v ∈ A

theorem opposite_count (A : Finset G) (T : Finset E) (x u : G)
    (y w : E → G) (rows : ∀ e ∈ T, w e ∈ A ∧ y e ∈ A ∧ x+y e=u+w e)
    (twice : ∀ z, (T.filter fun e => y e = z).card ≤ 2) :
    T.card ≤ 2*(freq A (x-u)).card := by
  apply card_le_mul_card_image_of_maps_to (f:=w)
  · intro e he
    obtain ⟨a,b,c⟩ := rows e he
    exact mem_filter.mpr ⟨a,by rw [show w e-(x-u)=y e by linear_combination (norm:=abel) -c];exact b⟩
  intro z _
  refine le_trans (card_le_card ?_) (twice (z-(x-u)))
  intro e he
  obtain ⟨h,rfl⟩ := mem_filter.mp he
  have a := (rows e h).2.2
  exact mem_filter.mpr ⟨h,by linear_combination (norm:=abel) a⟩

theorem tail_count (A : Finset G) (bad : Finset E) (Z : Finset G)
    (x w v : E → G) (key : ∀ e ∈ bad, v e ∈ Z ∧ x e ∈ freq A (v e) ∧ w e ∈ freq A (v e))
    (two : ∀ d a b, (bad.filter fun e => v e=d ∧ x e=a ∧ w e=b).card ≤ 2) :
    bad.card ≤ 2*∑ d ∈ Z, (freq A d).card^2 := by
  have k : bad.filter (fun e => v e ∈ Z) = bad :=
    filter_eq_self.mpr (fun e he => (key e he).1)
  have t := sum_card_fiberwise_eq_card_filter bad Z v
  rw [k] at t
  rw [← t,mul_sum]
  apply sum_le_sum
  intro d _
  have a : (freq A d).card^2 = ((freq A d) ×ˢ (freq A d)).card := by rw [card_product,sq]
  rw [a]
  apply card_le_mul_card_image_of_maps_to (f:=fun e => (x e,w e))
  · intro e he
    obtain ⟨h,rfl⟩ := mem_filter.mp he
    exact mem_product.mpr (key e h).2
  rintro ⟨i,j⟩ _
  refine le_trans (card_le_card ?_) (two d i j)
  intro e he
  simp only [mem_filter,Prod.mk.injEq] at he ⊢
  tauto
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.prune
#print axioms Green27.Repair.Selected.degree_bound
#print axioms Green27.Repair.Selected.opposite_count
#print axioms Green27.Repair.Selected.tail_count
