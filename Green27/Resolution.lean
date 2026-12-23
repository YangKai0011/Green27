import Mathlib.Tactic

/-!
Finite auxiliary estimates for the manuscript.
The first theorem supplies the deterministic rectangle-to-three-step
estimate, independently of any asymptotic parameter choices.
The second identity keeps the survival term in the perturbed path kernel.
-/
open Finset
namespace Green27.Resolution

variable {ι : Type*} [Fintype ι]

theorem triple_bound
    (B : ι → ι → ℝ) (x z : ι) (r d u L : ℝ) (s : ℕ)
    (hB : ∀ i j, 0 ≤ B i j) (hu : ∀ i j, B i j ≤ u)
    (hr : ∀ i, ∑ j, B i j ≤ r)
    (hc : ∀ j, ∑ i, B i j ≤ r)
    (r0 : 0 ≤ r) (d0 : 0 < d) (u0 : 0 ≤ u)
    (hs : r ≤ (s:ℝ) * d)
    (rect : ∀ X Y : Finset ι, X.card ≤ s → Y.card ≤ s →
      ∑ i ∈ X, ∑ j ∈ Y, B i j ≤ L) :
    ∑ i, ∑ j, B x i * B i j * B j z ≤ 2 * d * r^2 + u^2 * L := by
  let X := univ.filter (fun i => d < B x i)
  let Y := univ.filter (fun j => d < B j z)
  have size (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∑ i, f i ≤ r) :
      (univ.filter (fun i => d < f i)).card ≤ s := by
    let T := univ.filter (fun i => d < f i)
    have bound : (T.card:ℝ) * d ≤ (s:ℝ) * d := calc
      _ = ∑ _i ∈ T, d := by simp
      _ ≤ ∑ i ∈ T, f i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ T)
          (fun i _ _ => hf i)
      _ ≤ _ := hf'.trans hs
    have : (T.card:ℝ) ≤ (s:ℝ) := le_of_mul_le_mul_right bound d0
    exact_mod_cast this
  have sx : X.card ≤ s := size (B x) (hB x) (hr x)
  have sy : Y.card ≤ s := size (fun j => B j z) (fun j => hB j z) (hc z)
  have row : (∑ i, ∑ j, B x i * B i j) ≤ r^2 := calc
    _ = ∑ i, B x i * ∑ j, B i j := by simp only [mul_sum]
    _ ≤ ∑ i, B x i * r := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hr i) (hB x i)
    _ ≤ r^2 := by rw [← sum_mul, sq]; exact mul_le_mul_of_nonneg_right (hr x) r0
  have col : (∑ i, ∑ j, B i j * B j z) ≤ r^2 := calc
    _ = ∑ j, (∑ i, B i j) * B j z := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ j, r * B j z := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hc j) (hB j z)
    _ ≤ r^2 := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left (hc z) r0
  have cut : (∑ i, ∑ j, if d < B x i then (if d < B j z then B i j else 0)
            else 0) ≤ L := by
    have h := rect X Y sx sy
    unfold X Y at h
    simp only [sum_filter] at h
    simp only [Finset.sum_ite_irrel, sum_const_zero]
    exact h
  have pt (i j : ι) : B x i * B i j * B j z ≤
      d * (B i j * B j z) + d * (B x i * B i j) +
      u^2 * (if d < B x i then (if d < B j z then B i j else 0) else 0) := by
    have hi := hB x i
    have hj := hB j z
    have hm := hB i j
    by_cases h : d < B x i
    · by_cases h' : d < B j z
      · simp only [if_pos h, if_pos h']
        have hx := mul_le_mul_of_nonneg_right (mul_le_mul (hu x i) (hu j z) hj u0) hm
        nlinarith [mul_nonneg d0.le (mul_nonneg hm hj), mul_nonneg d0.le (mul_nonneg hi hm)]
      · simp only [if_pos h, if_neg h', mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h') (mul_nonneg hi hm),
          mul_nonneg d0.le (mul_nonneg hm hj)]
    · simp only [if_neg h, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) (mul_nonneg hm hj),
        mul_nonneg d0.le (mul_nonneg hi hm)]
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => pt i j))) ?_
  simp only [sum_add_distrib, ← mul_sum]
  simp only [← mul_sum] at row
  linarith [mul_le_mul_of_nonneg_left col d0.le, mul_le_mul_of_nonneg_left row d0.le,
    mul_le_mul_of_nonneg_left cut (sq_nonneg u)]

theorem survival_excess {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P K : Module.End ℝ V) (v g : V) (h : ℕ) :
    (K ^ h) (v + g) = (P ^ h) v + (K ^ h) g +
      ∑ i ∈ range h, (K ^ i) ((K - P) ((P ^ (h - 1 - i)) v)) := by
  induction h generalizing v g with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, map_add]
    rw [show K v = P v + (K - P) v by simp]
    rw [add_right_comm, map_add, ih (P v) (K g)]
    rw [sum_range_succ]
    have eq : (∑ i ∈ range h, (K ^ i) ((K - P) ((P ^ (h - 1 - i)) (P v)))) =
        ∑ i ∈ range h, (K ^ i) ((K - P) ((P ^ (h + 1 - 1 - i)) v)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show h + 1 - 1 - i = h - 1 - i + 1 by omega, pow_succ,
          Module.End.mul_apply]
    rw [eq]
    simp [add_assoc]

#print axioms triple_bound
#print axioms survival_excess
end Green27.Resolution
