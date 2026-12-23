import Green27.CountRepeat

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field
def copies : ℕ := 40000000000
def cutoff (n : ℕ) := 2*stake n
def sufficient := 8/eta + amp 3

theorem gamma_large (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap) :
    8 ≤ w.gamma := by
  have e : 8/eta ≤ (A.card:ℝ)^gap := (le_add_of_nonneg_right (amp_pos 3)).trans more
  have b := ((s.npow gap).times 2 s).up s (b:=1-2*beta) (by norm_num [gap,beta])
  have k : (A.card:ℝ)^gap ≤ Real.sqrt w.massN :=
    (Real.le_sqrt (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)).mpr
      (b.2.trans (w.bounds s).1)
  unfold gamma
  rw [mul_comm]
  exact (div_le_iff₀ eta_pos).mp (e.trans k)

theorem score_gain {n : ℕ} (s : Scale n) (more : sufficient ≤ (n:ℝ)^gap) :
    cutoff n ^ 2 * (1024*varCap n) ≤ 1 := by
  have a : Cost n (amp 3) gap :=
    ⟨amp_pos _, (le_add_of_nonneg_left (div_nonneg (by norm_num) eta_pos.le)).trans more⟩
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have v := (two.prod a s).prod (s.npow smoothExp) s
  have e := ((two.prod (s.npow tExp) s).times 2 s).prod
    ((s.const (by norm_num : (0:ℝ) ≤ 1024) (by norm_num)).prod v s) s
  simpa only [Real.rpow_zero,cutoff,stake,varCap,slack] using
    (e.up s (b:=0) (by norm_num [gap,tExp,smoothExp])).2

theorem root_bound (s : Scale A.card) : w.roots.card ≤ A.card :=
  (card_filter_le _ _).trans (w.bounds s).2

theorem repeat_room (s : Scale A.card) (k : ℕ) (hk : k=copies) :
    2*(w.roots.card:ℝ)*2^k ≤ cutoff A.card ^ k := by
  have e : stake A.card^k = (A.card:ℝ)^2 := by
    unfold stake
    rw [← Real.rpow_mul_natCast s.pos.le]
    rw [show tExp*↑k=↑(2:ℕ) by rw [hk];norm_num [tExp,copies],Real.rpow_natCast]
  rw [cutoff,mul_pow,e,mul_comm ((2:ℝ)^k)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq]
  exact mul_le_mul (by exact_mod_cast s.big) (Nat.cast_le.mpr (w.root_bound s))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def failure (h x : ZMod p) := Observe.misses (w.prob x) w.gamma (chi h x)
def fitsAll {k} (h : ZMod p) (o : Fin k → Obs (ZMod p)) :=
  fits w.roots (cutoff A.card) (w.failure h) o

theorem cutoff_ok {n : ℕ} (s : Scale n) : 1 ≤ cutoff n := by
  unfold cutoff; linarith [stake_large s]

theorem recover (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    {h} (fine : w.fine h) (k : ℕ) (hk : k=copies) :
    (1:ℝ)/2 ≤ ∑ o, if w.fitsAll h o then batch k (dist w.T.D w.gamma (chi h)) o else 0 := by
  have g := w.gamma_large s more
  apply reliable (fun o => (dist_le w.T.D g (norm_chi h) o).1)
    (dist_one _ _ _) (zero_lt_one.trans_le (cutoff_ok s)) k _ _ _ (w.repeat_room s k hk)
  intro x hx
  have u := single_fail g (norm_chi h) (w.family s hx)
    (fun a ha => w.accuracy s hx ha fine)
  exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans (score_gain s more)

end Tab.Residual
end
#print axioms Tab.Residual.score_gain
#print axioms Tab.Residual.recover

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field

theorem agree (s : Scale A.card) {k : ℕ} {o : Fin k → Obs (ZMod p)}
    {h h' : ZMod p} (ne : h ≠ h') (a : w.fitsAll h o) (b : w.fitsAll h' o) :
    (turn (h-h') (sub_ne_zero.mpr ne)).Small w.roots (1/32) := by
  intro x hx
  obtain ⟨i,good,both⟩ := common (cutoff_ok s) a b hx
  apply close_phase ne
  have y := le_of_not_gt good
  have z := le_of_not_gt both
  let t := estimate (w.prob x) (read w.gamma (o i))
  have u : ‖t-chi h x‖ ≤ 1/16 := y
  have v : ‖t-chi h' x‖ ≤ 1/16 := z
  have e := norm_sub_le (t-chi h' x) (t-chi h x)
  rw [sub_sub_sub_cancel_left] at e
  linarith

theorem env_scale (k : ℕ) :
    (∑ o, batch k (envelope w.T.D w.gamma) o) ≤
       Real.exp ((16*k/eta)*Real.sqrt w.massN) := by
  rw [batch_sum,env_total]
  have g := w.gamma_pos
  have b := Real.add_one_le_exp (16/w.gamma)
  rw [add_comm] at b
  have p := pow_le_pow_left₀ (by positivity) b w.massN
  refine (pow_le_pow_left₀ (by positivity) p k).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  have a := eta_pos
  have c : (0:ℝ) < w.massN := by exact_mod_cast w.size_pos
  have t := Real.sq_sqrt c.le
  unfold gamma
  field_simp
  nlinarith only [congrArg (fun y => y*(k:ℝ)) t]

end Tab.Residual
end
#print axioms Tab.Residual.agree
#print axioms Tab.Residual.env_scale

end Green27.Sparse
