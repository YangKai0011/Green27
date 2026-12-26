import Green27.RectSpread

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Data
variable (d : Data)
def chosen (μ : ℝ) (p : 0 < μ) : Parameters :=
  let B := 12*d.K
  let t := min ((d.c/2-d.α)/8) (μ/4)
  have h : 3 ≤ B := by unfold B;linarith [d.kp]
  have z : 0 < Real.log (B+1) := Real.log_pos (by linarith)
  have q : 0 < t := lt_min (by linarith [d.au]) (by linarith)
  ⟨B,d.c/2,d.α,3,t/Real.log (B+1),h,by decide,d.ap,d.au,by linarith [d.cu],
    by positivity,by rw [div_mul_cancel₀ _ z.ne'];exact min_le_left _ _⟩

theorem slow (μ : ℝ) (p : 0 < μ) :
    (d.chosen μ p).rate*Real.log ((d.chosen μ p).B+1) ≤ μ/4 := by
  simp only [chosen]
  rw [div_mul_cancel₀ _ (Real.log_pos (by linarith [d.kp])).ne']
  exact min_le_right _ _
end Data

variable (a : Parameters)
def scale (m : ℝ) := m^(-a.Δ/8)
def tolerance (m : ℝ) := m^(-a.Δ/4)

theorem sizes (h : a.ready (nV V)) :
    0 < scale a (nV V) ∧ scale a (nV V) ≤ 1 ∧
    tolerance a (nV V) ≤ scale a (nV V)/(16*(tests a.r (a.L V):ℝ)) := by
  have m := h.1.pos
  have u := h.1.one
  refine ⟨Real.rpow_pos_of_pos m _,?_,?_⟩
  · simpa [scale] using Real.rpow_le_rpow_of_exponent_le u
      (by linarith [a.dp] : -a.Δ/8 ≤ 0)
  have t := tests_pos a.hr (a.L V)
  rw [Shape.plan_steps] at t
  have p : 0 < (tests a.r (a.L V):ℝ) := by unfold tests;exact_mod_cast t
  have c : (tests a.r (a.L V):ℝ) ≤ a.size V := by
    unfold tests Parameters.size
    have z : 0 < (3:ℕ)^a.r := by positivity
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2]
    exact_mod_cast (by omega : (3^a.r-1)/2 + 3^a.r*a.L V ≤ 2*(3^a.r*a.L V)+3^a.r)
  have v : 16 ≤ nV V^(4*a.inc) := by
    have b := pow_le_pow_left₀ (by norm_num) h.1.step 4
    rw [← Real.rpow_mul_natCast m.le,Nat.cast_ofNat,mul_comm a.inc] at b
    norm_num at b;exact b
  have d := mul_le_mul v (c.trans (a.sz h).2) p.le (by positivity)
  rw [← Real.rpow_add m] at d
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left d (Real.rpow_nonneg m.le (-a.Δ/4))).trans ?_
  rw [← Real.rpow_add m]
  exact Real.rpow_le_rpow_of_exponent_le u (by unfold Parameters.inc;linarith [a.dp])

theorem low_scale {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → scale a n ≤ ε := by
  obtain ⟨N,h⟩ := large_for (show 0 < a.Δ/8 by have := a.dp;positivity) (1/ε)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,d⟩ := h _ hn
  rw [scale,neg_div,Real.rpow_neg m.pos.le,← one_div,
    div_le_iff₀ (Real.rpow_pos_of_pos m.pos _)]
  rw [div_le_iff₀ ep] at d
  linarith
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.sizes
#print axioms Green27.Repair.Rectangle.low_scale

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
def missing := ∑ x : V, (nV V - number (fun e => T.src e x))
theorem total_loss (p : 0 < nV V) :
    ∑ x, T.sys.loss x = T.missing/nV V := by
  rw [missing,sum_div]
  apply sum_congr rfl
  intro i _
  change 1-(∑ e, T.prob i e*1) = _
  simp only [prob,mul_one,← sum_div,sub_div,div_self p.ne',number]
end Rows

def lossCost (a : Parameters) (K μ : ℝ) :=
  4*((a.r:ℝ)+1+a.rate/(μ/4))*a.B^(a.r+1)*K

theorem exceptional {a : Parameters} {μ K : ℝ} (p : 0 < μ) (kp : 0 < K)
    (q : a.rate*Real.log (a.B+1) ≤ μ/4)
    (T : Rows V E) (sp : T.sys.Spreading a.B a.σ a.τ a.r)
    (m : 1 ≤ nV V) (miss : T.missing ≤ K*nV V^(2-μ)) :
    ((univ \ T.sys.roots a.r (a.L V)).card:ℝ) ≤ lossCost a K μ*nV V^(1-μ/2) := by
  let L := a.L V
  let x := nV V
  let u := μ/4
  have xp : 0 < x := by unfold x;linarith
  have ap := a.pos
  have bp := a.bp
  have up : 0 < u := by unfold u;linarith
  have n : 0 ≤ Real.log x := Real.log_nonneg m
  have cap : (L:ℝ) ≤ a.rate*Real.log x+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg ap.le n)).le
  have len : (↑(a.r+L:ℕ):ℝ) ≤ ((a.r:ℝ)+1+a.rate/u)*x^u := by
    rw [Nat.cast_add]
    have z := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div xp.le up) ap.le
    rw [show a.rate*(x^u/u)=a.rate/u*x^u by ring] at z
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow m up.le)
      (show 0 ≤ (a.r:ℝ)+1 by positivity)]
  have pow : a.B^(a.r+L) ≤ a.B^(a.r+1)*x^u := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_rpow xp,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have t : a.rate*Real.log a.B ≤ u := (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith : a.B ≤ a.B+1)) ap.le).trans q
    linarith only [mul_le_mul_of_nonneg_right cap (Real.log_nonneg bp),
      mul_le_mul_of_nonneg_right t n]
  have b : ∑ i, T.sys.loss i ≤ K*x^(1-μ) := by
    rw [T.total_loss xp,div_le_iff₀ xp]
    change _ ≤ _ * x
    rw [mul_assoc,← Real.rpow_add_one xp.ne',show 1-μ+1=2-μ by ring]
    exact miss
  refine (root_estimate a T.sys sp).trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left len
    (by norm_num : (0:ℝ) ≤ 4)) pow (by positivity) (by positivity)) b
      (sum_nonneg (fun i _ => T.sys.loss_nonneg i)) (by positivity)).trans ?_
  have e : x^u*x^u*x^(1-μ)=x^(1-μ/2) := by
    rw [← Real.rpow_add xp,← Real.rpow_add xp]
    congr 1;unfold u;ring
  unfold lossCost
  change _ ≤ 4*((a.r:ℝ)+1+a.rate/u)*a.B^(a.r+1)*K*x^(1-μ/2)
  rw [← e]
  exact le_of_eq (by ring)
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.total_loss
#print axioms Green27.Repair.Rectangle.exceptional
