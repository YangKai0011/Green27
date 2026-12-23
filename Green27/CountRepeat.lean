import Green27.ObserveVariance

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {X R : Type} [Fintype X] [DecidableEq R]
def batch (k : ℕ) (P : X → ℝ) (o : Fin k → X) := ∏ i, P (o i)

theorem batch_sum (k : ℕ) (P : X → ℝ) :
    ∑ o, batch k P o = (∑ x, P x)^k := by
  unfold batch
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => X) (fun _ x => P x)]
  simp

theorem batch_pos (k : ℕ) {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (o) :
    0 ≤ batch k P o := prod_nonneg fun _ _ => p _

def pen (b : ℝ) (M : X → Prop) (x : X) := if M x then b^2 else 1
def fits (S : Finset R) (b : ℝ) (M : R → X → Prop) {k} (o : Fin k → X) :=
  (∑ y ∈ S, batch k (pen b (M y)) o) < b^k

theorem pen_pos (b : ℝ) (M : X → Prop) (x : X) : 0 ≤ pen b M x := by
  unfold pen; split <;> positivity

theorem score_small {S : Finset R} {M : R → X → Prop} {b : ℝ} {k} {o : Fin k → X}
    (a : fits S b M o) {y} (hy : y ∈ S) : batch k (pen b (M y)) o < b^k := by
  apply lt_of_le_of_lt _ a
  exact single_le_sum (f:=fun i => batch k (pen b (M i)) o)
    (fun i _ => batch_pos k (pen_pos _ _) o) hy

theorem common {S : Finset R} {M N : R → X → Prop} {b : ℝ} {k} {o : Fin k → X}
    (big : 1 ≤ b) (a : fits S b M o) (c : fits S b N o)
    {y} (hy : y ∈ S) : ∃ i, ¬M y (o i) ∧ ¬N y (o i) := by
  by_contra! h
  have p : 0 < b := by linarith
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (score_small a hy).le
    (batch_pos k (pen_pos b (N y)) o)) (mul_lt_mul_of_pos_left (score_small c hy) (pow_pos p k))
  apply l.not_ge
  unfold batch
  rw [← prod_mul_distrib]
  have e : b^k*b^k = ∏ _ : Fin k, b^2 := by
    rw [prod_const,card_univ,Fintype.card_fin,sq,mul_pow]
  rw [e]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  have u := h i
  have z : 1 ≤ b^2 := one_le_pow₀ big
  unfold pen
  split_ifs <;> first | exact le_mul_of_one_le_right (sq_nonneg _) z | solve | simp | tauto

end Observe
end
#print axioms Observe.common

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {X R : Type} [Fintype X] [DecidableEq R]

theorem pen_avg {b : ℝ} {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (one : ∑ x, P x = 1)
    (M : X → Prop) (small : b^2*(∑ x, if M x then P x else 0) ≤ 1) :
    ∑ x, P x*pen b M x ≤ 2 := by
  calc
    _ ≤ ∑ x, (P x + b^2*(if M x then P x else 0)) := by
      apply sum_le_sum
      intro x _
      unfold pen
      split <;> linarith [p x]
    _ ≤ 2 := by rw [sum_add_distrib,← mul_sum,one]; linarith

theorem batch_pen {b : ℝ} {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (k : ℕ) (M : X → Prop)
    (le : ∑ x, P x*pen b M x ≤ 2) :
    ∑ o, batch k P o*batch k (pen b M) o ≤ 2^k := by
  simp only [batch,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => X) (fun _ x => P x*pen b M x),
    prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => mul_nonneg (p _) (pen_pos _ _ _))) le k

theorem reliable {b : ℝ} {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (one : ∑ x, P x = 1)
    (bp : 0 < b) (k : ℕ) (S : Finset R) (M : R → X → Prop)
    (small : ∀ y ∈ S, b^2*(∑ x, if M y x then P x else 0) ≤ 1)
    (room : 2*(S.card:ℝ)*2^k ≤ b^k) :
    (1:ℝ)/2 ≤ ∑ o, if fits S b M o then batch k P o else 0 := by
  let cost := fun o : Fin k → X => ∑ y ∈ S, batch k (pen b (M y)) o
  have total : ∑ o, batch k P o*cost o ≤ (S.card:ℝ)*2^k := by
    unfold cost
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [nsmul_eq_mul] using (sum_le_card_nsmul S
      (fun y => ∑ o, batch k P o*batch k (pen b (M y)) o) ((2:ℝ)^k)
      (fun y hy => batch_pen p k _ (pen_avg p one _ (small y hy))))
  have a : ∑ o, (batch k P o - (if fits S b M o then batch k P o else 0))*b^k ≤
        ∑ o, batch k P o * cost o := by
    apply sum_le_sum
    intro o _
    split
    · rw [sub_self,zero_mul]
      exact mul_nonneg (batch_pos k p _) (sum_nonneg (fun _ _ => batch_pos _ (pen_pos _ _) _))
    rename_i h
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (batch_pos k p _)
  rw [← sum_mul,sum_sub_distrib,batch_sum,one,one_pow] at a
  apply le_of_mul_le_mul_right _ (pow_pos bp k)
  linarith only [a,total,room]

end Observe
end
#print axioms Observe.reliable

end Green27.Sparse
