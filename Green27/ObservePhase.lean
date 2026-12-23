import Green27.WeightApply
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
def circle (x : ℝ) : ℂ := Complex.exp (↑(2*Real.pi*x) * Complex.I)
theorem unit (x : ℝ) : ‖circle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem circle_zero : circle 0 = 1 := by simp [circle]

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  simp only [circle,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem circle_int (j : ℤ) : circle j = 1 := by
  unfold circle
  rw [← Complex.exp_int_mul_two_pi_mul_I j]
  congr 1
  push_cast
  ring

variable {p : ℕ} [Fact p.Prime]
def chi (h x : ZMod p) := circle (phase h x)
theorem norm_chi (h x : ZMod p) : ‖chi h x‖ = 1 := unit _
theorem chi_zero (h : ZMod p) : chi h 0 = 1 := by simp [chi,phase,circle_zero]
theorem chi_sym (h x : ZMod p) : chi h x = chi x h := by
  unfold chi phase
  rw [mul_comm h x]

theorem chi_add (h x y : ZMod p) : chi h (x+y) = chi h x * chi h y := by
  by_cases z : h=0
  · simp [chi,phase,z,circle_zero]
  obtain ⟨j,e⟩ := (turn h z).add x y
  change phase h (x+y)=phase h x + phase h y + ↑j at e
  rw [chi,e,circle_add,circle_int,mul_one,circle_add]
  rfl

theorem chi_neg (h x : ZMod p) : chi h (-x) = conj (chi h x) := by
  apply mul_left_cancel₀ (show chi h x ≠ 0 by have := norm_chi h x; intro e; simp [e] at this)
  rw [← chi_add,add_neg_cancel,chi_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi]
  simp

theorem chi_sum {I : Type} (h : ZMod p) (S : Finset I) (f : I → ZMod p) :
    chi h (∑ i ∈ S, f i) = ∏ i ∈ S, chi h (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

end Observe
end
#print axioms Observe.chi_add
#print axioms Observe.chi_neg

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
theorem chord (s : ℝ) : ‖circle s - 1‖ = 2*|Real.sin (Real.pi*s)| := by
  let v : ℂ := ↑(Real.pi*s)*Complex.I
  have e : circle s = Complex.exp v * Complex.exp v := by
    rw [← Complex.exp_add,circle]
    congr 1
    unfold v
    push_cast
    ring
  have k : Complex.exp v * Complex.exp (-v) = 1 := by rw [← Complex.exp_add]; simp
  have d : circle s-1 = Complex.exp v * (Complex.exp v - Complex.exp (-v)) := by
    rw [mul_sub,k,e]
  have n : ‖Complex.exp v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [d,norm_mul,n,one_mul,norm_sub_rev]
  have r := congrArg norm (Complex.ofReal_sin (Real.pi*s))
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.sin,neg_mul,norm_div,norm_mul,
    Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num] at r
  change |Real.sin (Real.pi*s)| = ‖Complex.exp (-v) - Complex.exp v‖/2 at r
  linarith

theorem chord_lower {s : ℝ} (h : |s| ≤ 1/2) : 4*|s| ≤ ‖circle s-1‖ := by
  rw [chord]
  have e : |Real.pi*s|=Real.pi*|s| := by rw [abs_mul,abs_of_pos Real.pi_pos]
  have b : |Real.pi*s| ≤ Real.pi/2 := by
    rw [e]; nlinarith [Real.pi_pos]
  have l := Real.mul_abs_le_abs_sin b
  rw [e,← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at l
  linarith

theorem chord_upper {s : ℝ} (h : |s| ≤ 1/10000) : ‖circle s-1‖ ≤ 1/256 := by
  rw [chord]
  have b : |Real.sin (Real.pi*s)| ≤ |Real.pi*s| := by
    rcases le_total 0 (Real.pi*s) with u|u
    · have e : Real.pi*s ≤ Real.pi := by nlinarith [Real.pi_pos,le_abs_self s]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi u e),abs_of_nonneg u]
      exact Real.sin_le u
    have e : -(Real.pi*s) ≤ Real.pi := by nlinarith [Real.pi_pos,neg_le_abs s]
    have d := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr u) e
    rw [Real.sin_neg] at d
    rw [abs_of_nonpos (by linarith : Real.sin (Real.pi*s) ≤ 0),abs_of_nonpos u]
    linarith [Real.le_sin u]
  rw [abs_mul,abs_of_pos Real.pi_pos] at b
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg s]

variable {p : ℕ} [Fact p.Prime]
theorem close_phase {h k : ZMod p} (ne : h ≠ k) {x}
    (e : ‖chi h x-chi k x‖ ≤ 1/8) :
    |(turn (h-k) (sub_ne_zero.mpr ne)).f x| ≤ 1/32 := by
  have b := bounded (h-k) (sub_ne_zero.mpr ne) x
  change |phase (h-k) x| ≤ 1/2 at b
  have c := chord_lower b
  have eq : (chi (h-k) x-1)*chi k x = chi h x - chi k x := by
    rw [sub_mul,one_mul,chi_sym (h-k),chi_sym k,← chi_add,sub_add_cancel,chi_sym x h]
  have u := congrArg norm eq
  rw [norm_mul,norm_chi,mul_one] at u
  change 4*|phase (h-k) x| ≤ ‖chi (h-k) x-1‖ at c
  change |phase (h-k) x| ≤ 1/32
  linarith

end Observe
end
#print axioms Observe.chord_lower
#print axioms Observe.chord_upper
#print axioms Observe.close_phase

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field
def binN := w.height * bins A.card
def fine (h : ZMod p) := ∀ u ∈ w.M, |phase h u| ≤ 1/(w.binN:ℝ)

theorem bins_ok (s : Scale A.card) : 2 ≤ w.binN :=
  (bins_pos s).trans (Nat.le_mul_of_pos_left _ w.htpos)

theorem word_phase (s : Scale A.card) {h : ZMod p} (f : w.fine h) {z}
    (e : Word w.M (slots (len A.card) 3*w.height) z) : ‖chi h z-1‖ ≤ 1/256 := by
  by_cases ne : h = 0
  · simp [chi,ne,phase,circle_zero]
  have le : slots (len A.card) 3 ≤ A.card := by
    have a := ((slot_cost s).up s (b:=1) (by norm_num [gap])).2
    rw [Real.rpow_one] at a
    exact_mod_cast a
  have b : slots (len A.card) 3*w.height*10000 ≤ w.binN := by
    unfold binN bins
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity)))
    rw [mul_comm (slots _ _),mul_assoc,mul_comm _ (10000:ℕ)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  have pos := Nat.mul_pos (slots_pos (len A.card) 3) w.htpos
  have m : (turn h ne).Small w.M (1/(slots (len A.card) 3*w.height*10000:ℕ)) := by
    intro u hu
    apply le_trans (f u hu)
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr b)
  apply chord_upper
  have t := (turn h ne).word (bounded h ne) pos (by norm_num) m e
  norm_num at t
  exact t

end Tab.Residual
end
#print axioms Tab.Residual.word_phase

end Green27.Sparse
