import Green27.WeightNorm

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def excess (T : Finset (ZMod p)) : ℕ → ZMod p → ℝ
  | 0 => spike T w.gamma
  | k+1 => fun x => w.leak T w.gamma x + w.move (excess T k) x +
    w.bump T w.gamma (excess T k) x

theorem excess_pos (T) (k : ℕ) (x) : 0 ≤ w.excess T k x := by
  induction k generalizing x with
  | zero => exact spike_pos w.gamma_pos.le _ _
  | succ k ih =>
    rw [excess]
    exact add_nonneg (add_nonneg (w.leak_pos w.gamma_pos.le _ _) (w.move_pos ih x))
      (w.bump_pos w.gamma_pos.le _ ih x)

theorem excess_total (s : Scale A.card) {T} (ok : w.SparseSet T) (k : ℕ) :
    ∑ x, w.excess T k x ≤ 10^k * (A.card:ℝ)^lExp * 2 := by
  let N := (A.card:ℝ)^lExp
  have n : 0 ≤ N := Real.rpow_nonneg s.pos.le _
  induction k with
  | zero =>
    rw [excess,pow_zero,one_mul]
    linarith only [(w.spike_total s ok).2,(w.spike_total s ok).1]
  | succ k ih =>
    simp only [excess,sum_add_distrib]
    have u := w.excess_pos T k
    have a := (sum_le_sum (s:=univ) (fun x _ => w.move_major u x)).trans (w.major_total u)
    have b := w.bump_total w.gamma_pos.le u (w.piece s ok)
    have d : rho ≤ 1/2 := by linarith [rho_lt]
    have e := mul_le_mul_of_nonneg_right d (sum_nonneg (s:=univ) (fun x _ => u x))
    have f : (A.card:ℝ)^lExp ≤ 10^k*(A.card:ℝ)^lExp :=
      le_mul_of_one_le_left n (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith only [a,b,e,ih,f,(w.leak_total s ok).2]

def smoothExp : ℝ := -0.0000000004
def slack (n : ℕ) := (n:ℝ)^smoothExp
theorem slack_pos (n : ℕ) : 0 ≤ slack n := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem slack_small {n : ℕ} (s : Scale n) : slack n ≤ 1/2 := by
  have e := ((s.npow smoothExp).prod (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) s).up s
    (b:=0) (by norm_num [smoothExp,gap])
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  simpa [slack] using e.2

theorem smooth_all (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    (le : k ≤ len A.card) :
    (A.card:ℝ)^(-0.5000000005:ℝ)*(∑ x, w.excess T k x) ≤ slack A.card := by
  have a := (ten_growth s).smaller (show 0 ≤ (10:ℝ)^k by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have b := ((a.prod (s.npow lExp) s).prod (s.const (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num)) s).smaller (sum_nonneg (s:=univ) (fun i _ => w.excess_pos T k i))
      (w.excess_total s ok k)
  exact (((s.npow (-0.5000000005)).prod b s).up s (b:=smoothExp)
    (by norm_num [smoothExp,lExp,gap,beta])).2

theorem excess_spread (s : Scale A.card) {T} (ok : w.SparseSet T) (x) :
    w.major (w.major (w.major (w.excess T (len A.card)))) x ≤ slack A.card :=
  (w.major_smooth s (w.excess_pos _ _) x).trans (w.smooth_all s ok le_rfl)

theorem excess_rec (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    {f : ZMod p → ℝ} {a : ℝ} (p : 0 ≤ a) (b : ∀ y, w.excess T k y ≤ f y + a)
    {u : ℝ} (up : 0 ≤ u) (c : ∀ y, w.excess T k y ≤ u) (x) :
    w.excess T (k+1) x ≤ w.move f x + (a + rho + rho*u) := by
  have e : w.move (w.excess T k) x ≤ w.move f x + a := by
    have r := w.draw_mono (x:=x) (f:=fun j => w.excess T k (w.next x j))
      (g:=fun j => f (w.next x j) + a) (fun j _ => b _)
    rw [draw_add] at r
    exact r.trans (add_le_add le_rfl (w.draw_le p (fun _ _ => le_rfl)))
  rw [excess]
  linarith only [w.leak_bound s ok x,e,w.bump_le s ok up c x]

end Tab.Residual
end
#print axioms Tab.Residual.excess_total
#print axioms Tab.Residual.excess_spread

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem excess_step (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    {u : ℝ} (p : 0 ≤ u) (b : ∀ y, w.excess T k y ≤ u) (x) :
    w.excess T (k+1) x ≤ 2*u+1 := by
  have m : w.move (w.excess T k) x ≤ u := w.draw_le p (fun j _ => b _)
  rw [excess]
  have q : rho ≤ 1 := by linarith [rho_lt]
  linarith only [w.leak_bound s ok x,m,w.bump_le s ok p b x,q,mul_le_mul_of_nonneg_right q p]

theorem excess_three (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    (le : k ≤ len A.card) {u : ℝ} (p : 0 ≤ u) (b : ∀ y, w.excess T k y ≤ u) (x) :
    w.excess T (k+3) x ≤ slack A.card + 7*rho*(1+u) := by
  have r := rho_pos
  have a : ∀ y, w.excess T k y ≤ w.excess T k y + 0 := fun _ => by simp
  have c := w.excess_rec s ok (by norm_num) a p b
  have d := w.excess_step s ok p b
  have e := w.excess_rec s ok (by positivity) c (by positivity) d
  have f := w.excess_step s ok (by positivity) d
  have g := w.excess_rec s ok (by positivity) e (by positivity) f x
  have z := (w.move_smooth s (w.excess_pos T k) x).trans (w.smooth_all s ok le)
  linarith only [g,z]

theorem excess_blocks (s : Scale A.card) {T} (ok : w.SparseSet T) {j : ℕ}
    (hj : 3*j ≤ len A.card) (x) :
    w.excess T (3*j) x ≤ 2+(7*rho)^j*w.gamma := by
  have r := rho_pos
  have g := w.gamma_pos
  induction j generalizing x with
  | zero =>
    rw [mul_zero,excess,pow_zero,one_mul]
    unfold spike
    split <;> linarith
  | succ j ih =>
    rw [Nat.mul_succ] at hj ⊢
    have le : 3*j ≤ len A.card := by omega
    have b := w.excess_three s ok le (by positivity) (ih le) x
    rw [pow_succ]
    linarith only [b,slack_small s,rho_lt]

theorem decay {n : ℕ} (s : Scale n) : (7*rho)^(period n)*(n:ℝ) ≤ 1 := by
  have b := (period_bound s).2.1
  have e : 7*rho ≤ Real.exp (-(3000/beta)) := by
    unfold rho
    linarith only [Real.exp_pos (-(3000/beta))]
  have c := pow_le_pow_left₀ (mul_nonneg (by norm_num) rho_pos.le) e (period n)
  refine (mul_le_mul_of_nonneg_right c s.pos.le).trans ?_
  rw [← Real.exp_nat_mul]
  conv_lhs => rhs; rw [← Real.exp_log s.pos]
  rw [← Real.exp_add,Real.exp_le_one_iff]
  norm_num [beta] at b ⊢
  linarith

theorem excess_bound (s : Scale A.card) {T} (ok : w.SparseSet T) (x) :
    w.excess T (len A.card) x ≤ 3 := by
  have h : w.gamma ≤ A.card := by
    simpa using ((w.gamma_exp s).up s (b:=1) (by norm_num)).2
  have a := w.excess_blocks s ok (j:=period A.card) le_rfl x
  have z := (mul_le_mul_of_nonneg_left h
    (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) rho_pos.le) (period A.card))).trans (decay s)
  unfold len
  linarith only [a,z]

end Tab.Residual
end
#print axioms Tab.Residual.excess_three
#print axioms Tab.Residual.excess_bound

end Green27.Sparse
