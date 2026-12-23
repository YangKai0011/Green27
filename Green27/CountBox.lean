import Green27.CountPack

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field

theorem total_cap (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    {N} (h : ¬w.simultaneous N) (k : ℕ) (hk : k=copies) :
    (p:ℝ) ≤ ((w.binN:ℝ)^w.M.card * (bins A.card:ℝ)^N.card) *
      (2*Real.exp ((16*k/eta)*Real.sqrt w.massN)) := by
  have a := count_fibers (w.labelsCode s N)
    (2*Real.exp ((16*k/eta)*Real.sqrt w.massN)) (fun t => w.box_cap s more h
      (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) k hk)
  simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_mul,Nat.cast_pow] using a

def priceK : ℝ := 3+4*Real.log 128+16*copies/eta
theorem price_ge : 3+4*Real.log 128 ≤ priceK :=
  le_add_of_nonneg_right (div_nonneg (by positivity) eta_pos.le)
theorem price_pos : 0 < priceK :=
  lt_of_lt_of_le (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)]) price_ge

theorem all_codes (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    (large : priceK*Real.sqrt A.card < Real.log p) {N} (small : N.card ≤ fee A.card) :
    w.simultaneous N := by
  by_contra no
  have ppos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have bpos : 0 < w.binN := by have := w.bins_ok s;omega
  have dpos : 0 < bins A.card := by have := bins_pos s;omega
  have a := Real.log_le_log ppos (w.total_cap s more no copies rfl)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp] at a
  have e : (w.M.card:ℝ)*Real.log w.binN+(N.card:ℝ)*Real.log (bins A.card) ≤
      2*Real.sqrt A.card := w.fee_bound s small
  have k : (16*(copies:ℝ))/eta*Real.sqrt w.massN ≤
      (16*(copies:ℝ))/eta*Real.sqrt A.card :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (w.bounds s).2))
      (div_nonneg (by positivity) eta_pos.le)
  have l : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
  have t : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt s.lt.le
  have g := mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)) (Real.sqrt_nonneg (A.card:ℝ))
  unfold priceK at large
  linarith only [large,a,e,k,l,t,g]

include w in
theorem contradiction (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    (nus : NoUniqueSums A) (large : priceK*Real.sqrt A.card < Real.log p) : False :=
  w.close s nus w.roots (w.few s) (fun _ hn => w.all_codes s more large hn)

end Tab.Residual
end
#print axioms Tab.Residual.all_codes
#print axioms Tab.Residual.contradiction

end Green27.Sparse
