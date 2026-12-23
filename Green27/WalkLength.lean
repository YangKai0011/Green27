import Green27.WalkTree

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def period (n : ℕ) := ⌈(beta/3000)*Real.log n⌉₊
def len (n : ℕ) := 3*period n
def tExp : ℝ := 0.00000000005
def stake (n : ℕ) := (n:ℝ)^tExp
def drift (n : ℕ) := (n:ℝ)^(-0.0000000001:ℝ)

variable {n : ℕ}
theorem period_bound (s : Scale n) :
    0 < period n ∧ (beta/3000)*Real.log n ≤ period n ∧
    (period n:ℝ) ≤ (beta/3000)*Real.log n + 1 := by
  have a : 0 < (beta/3000)*Real.log n :=
    mul_pos (by norm_num [beta]) (Real.log_pos s.lt)
  exact ⟨Nat.ceil_pos.mpr a,Nat.le_ceil _,(Nat.ceil_lt_add_one a.le).le⟩

theorem len_pos (s : Scale n) : 0 < len n := Nat.mul_pos (by norm_num) (period_bound s).1

theorem len_cost (s : Scale n) : Cost n (len n) (5*gap) := by
  have a := s.log_cost
  have u := s.const (by norm_num [beta] : (0:ℝ) ≤ beta/3000) (by norm_num [beta])
  have t := (u.prod a s).sum (s.const (by norm_num : (0:ℝ)≤1) (by norm_num)) s
      (d:=4*gap) (by norm_num [gap]) (by norm_num [gap])
  have c := t.smaller (Nat.cast_nonneg _) (period_bound s).2.2
  unfold len
  push_cast
  exact ((s.const (by norm_num) (by norm_num)).prod c s).up s (by norm_num [gap])

theorem slot_cost (s : Scale n) : Cost n (slots (len n) 3) (9*gap) := by
  have h := (s.const (by norm_num : (0:ℝ)≤2) (by norm_num)).prod (len_cost s) s
  have b := h.sum (s.const (by norm_num : (0:ℝ)≤1) (by norm_num)) s (d:=7*gap)
    (by norm_num [gap]) (by norm_num [gap])
  unfold slots
  push_cast
  exact ((s.const (by norm_num) (by norm_num)).prod b s).up s (by norm_num [gap])

theorem room {a : Page (ZMod p)} (s : Scale A.card)
    (b : a.S.card ≤ slots (len A.card) 3) : Cost A.card a.S.card thinExp :=
  ((slot_cost s).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr b)).up s (by norm_num [gap,thinExp])

theorem ten_growth (s : Scale n) : Cost n ((10:ℝ)^(len n + 3)) (beta/20) := by
  refine ⟨by positivity,?_⟩
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos s.pos _)).mp
  rw [Real.log_pow,Real.log_rpow s.pos]
  have l : Real.log 10 ≤ 9 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)).trans (by norm_num)
  have d := Real.log_le_log (by norm_num : (0:ℝ)<10^20) s.huge
  rw [Real.log_pow,Real.log_rpow s.pos] at d
  have ln : 1/2 ≤ Real.log 10 := by
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(10:ℝ)⁻¹)
    rw [Real.log_inv] at b
    linarith
  have e := (period_bound s).2.2
  refine (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans ?_
  unfold len
  norm_num [beta,gap] at d e ⊢
  linarith

theorem stake_large (s : Scale n) : (8:ℝ) ≤ stake n :=
  ((s.const (by norm_num) (by norm_num)).up s (b:=tExp) (by norm_num [tExp,gap])).2

theorem drift_pay (s : Scale n) :
    stake n*(2*tiny n) + (stake n)^4*tiny n ≤ drift n := by
  have t := s.npow tExp
  have a := t.prod ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (s.npow stepExp) s) s
  have b := (t.times 4 s).prod (s.npow stepExp) s
  exact (a.sum b s (d:=-0.0000000001) (by norm_num [gap,tExp,stepExp])
    (by norm_num [gap,tExp,stepExp])).2

theorem drift_pow (s : Scale n) :
    (1+drift n)^(len n) ≤ 2 := by
  have d : 0 ≤ drift n := Real.rpow_nonneg s.pos.le _
  have p : (0:ℝ) < 1+drift n := by linarith
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_pow]
  have e := Real.log_le_sub_one_of_pos p
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at b
  have z : (len n:ℝ)*drift n*2 ≤ 1 := by
    have k := ((len_cost s).prod (s.npow (-0.0000000001)) s).prod
      (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) s
    simpa [drift] using (k.up s (b:=0) (by norm_num [gap])).2
  linarith only [z,b,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (len n) (α:=ℝ))]

end Tab.Residual
end
#print axioms Tab.Residual.ten_growth
#print axioms Tab.Residual.drift_pow

end Green27.Sparse
