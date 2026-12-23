import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Green27.Sparse
open Finset

noncomputable section
def gap : ℝ := 1 / 10000000000000000
def beta : ℝ := 1 / 1000000000000
def alpha : ℝ := 1 / 100000000000
def xi : ℝ := 1 / 1000000000000000

/-- The slack is one tenth of the smallest exponent saving in the
paper. The lower bound on n can be extremely large. -/
structure Scale (n : ℕ) : Prop where
  big : 2 ≤ n
  huge : (10:ℝ)^20 ≤ (n:ℝ)^gap

def Cost (n : ℕ) (x a : ℝ) : Prop := 0 ≤ x ∧ x ≤ (n:ℝ)^a

variable {n : ℕ} {x y a b : ℝ}

theorem Scale.huge_for (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Scale n ∧ C ≤ (n:ℝ)^gap := by
  let B := max ((10:ℝ)^20) C
  have bg : 0 < gap := by norm_num [gap]
  have bp : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ)<10^20) (le_max_left _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (B^gap⁻¹)
  refine ⟨N+2,fun n hn => ?_⟩
  have start : B^gap⁻¹ ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast (by omega : N ≤ n))
  have high := Real.rpow_le_rpow (Real.rpow_nonneg bp.le _) start bg.le
  rw [← Real.rpow_mul bp.le,inv_mul_cancel₀ bg.ne',Real.rpow_one] at high
  exact ⟨⟨by omega,(le_max_left _ _).trans high⟩,(le_max_right _ _).trans high⟩

theorem Scale.lt (s : Scale n) : (1:ℝ) < n := by exact_mod_cast (show 1 < n from s.big)
theorem Scale.pos (s : Scale n) : (0:ℝ)<n := lt_trans zero_lt_one s.lt
theorem Scale.const (s : Scale n) (hp : 0 ≤ x) (h : x ≤ 10^20) :
    Cost n x gap := ⟨hp,h.trans s.huge⟩
theorem Scale.npow (s : Scale n) (b : ℝ) : Cost n ((n:ℝ)^b) b :=
  ⟨Real.rpow_nonneg s.pos.le b,le_rfl⟩
theorem Cost.up (h : Cost n x a) (s : Scale n) (le : a ≤ b) : Cost n x b :=
  ⟨h.1,h.2.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le le)⟩
theorem Cost.prod (h : Cost n x a) (g : Cost n y b) (s : Scale n) : Cost n (x*y) (a+b) :=
  ⟨mul_nonneg h.1 g.1,by
    rw [Real.rpow_add s.pos]
    exact mul_le_mul h.2 g.2 g.1 (Real.rpow_nonneg s.pos.le _)⟩
theorem Cost.times (h : Cost n x a) (m : ℕ) (s : Scale n) : Cost n (x^m) (a*m) :=
  ⟨pow_nonneg h.1 m,by
    rw [Real.rpow_mul_natCast s.pos.le]
    exact pow_le_pow_left₀ h.1 h.2 _⟩
theorem Cost.sum (h : Cost n x a) (g : Cost n y b) (s : Scale n)
    {d : ℝ} (e₁ : a+gap ≤ d) (e₂ : b+gap ≤ d) : Cost n (x+y) d := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  have h2 := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have l := ((h.prod h2 s).up s e₁).2
  have r := ((g.prod h2 s).up s e₂).2
  linarith
theorem Cost.over {z : ℝ} (h : Cost n x a) (s : Scale n) (hz : (n:ℝ)^b ≤ z) :
    Cost n (x/z) (a-b) := by
  have hpos := Real.rpow_pos_of_pos s.pos b
  refine ⟨div_nonneg h.1 (hpos.le.trans hz),?_⟩
  rw [Real.rpow_sub s.pos]
  exact div_le_div₀ (Real.rpow_nonneg s.pos.le _) h.2 hpos hz

theorem Scale.log_cost (s : Scale n) : Cost n (Real.log (n:ℝ)) (2*gap) := by
  have hp : 0 < gap := by norm_num [gap]
  refine ⟨Real.log_nonneg s.lt.le,?_⟩
  have b := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos s.pos gap)
  rw [Real.log_rpow s.pos] at b
  have cert : Cost n (1/gap) gap := s.const (by norm_num [gap]) (by norm_num [gap])
  have h := (cert.prod (s.npow gap) s).2
  rw [two_mul]
  apply le_trans _ h
  rw [one_div, le_inv_mul_iff₀ hp]
  linarith

def up (n : ℕ) (a : ℝ) := ⌈(n:ℝ)^a⌉₊

theorem Scale.round (s : Scale n) (ha : 0 ≤ a) :
    0 < up n a ∧ (n:ℝ)^a ≤ (up n a:ℝ) ∧ Cost n (up n a) (a+gap) := by
  have low : (n:ℝ)^a ≤ (up n a:ℝ) := Nat.le_ceil _
  have pos : (0:ℝ) < up n a := lt_of_lt_of_le (Real.rpow_pos_of_pos s.pos _) low
  refine ⟨by exact_mod_cast pos,low,pos.le,?_⟩
  have le := Real.one_le_rpow s.lt.le ha
  have higher : (up n a:ℝ) < (n:ℝ)^a+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg s.pos.le _)
  have c := ((s.npow a).prod (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) s).2
  exact le_trans (by linarith) c

end
#print axioms Scale.huge_for
#print axioms Scale.log_cost

noncomputable section
variable {n : ℕ}
def rounds (n : ℕ) := up n (4*gap)
theorem rounds_cost (s : Scale n) : Cost n (rounds n) (5*gap) :=
  (s.round (a:=4*gap) (by norm_num [gap])).2.2.up s (by norm_num [gap])

theorem geom_round {h : ℕ} (hn : 0 < n) (hlog : 24*Real.log n < (h:ℝ)) :
    n*23^h < 24^h := by
  have i := Real.log_le_sub_one_of_pos (show (0:ℝ)<23/24 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at i
  have hstep : Real.log (n:ℝ) + h*Real.log 23 < (h:ℝ)*Real.log 24 := by
    linarith only [hlog, mul_le_mul_of_nonneg_left i (Nat.cast_nonneg h : (0:ℝ) ≤ _)]
  have e : (n:ℝ)*23^h < 24^h := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact hstep
  exact_mod_cast e

theorem round_drop (s : Scale n) : n*23^(rounds n) < 24^(rounds n) := by
  apply geom_round (lt_of_lt_of_le (by decide : 0 < 2) s.big)
  have e := (s.const (by norm_num : (0:ℝ)≤24) (by norm_num)).prod s.log_cost s
  apply lt_of_le_of_lt e.2
  exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt
    (show gap + 2*gap < 4*gap by norm_num [gap])) (Nat.le_ceil _)

end
#print axioms round_drop
#print axioms rounds_cost

end Green27.Sparse
