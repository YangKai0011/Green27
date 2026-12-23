import Green27.WalkRisk

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def adj (z x : ZMod p) :=
    stake A.card * w.both z x +
    (stake A.card)^2 * w.move (w.both z) x +
    (stake A.card)^3 * w.move (w.move (w.both z)) x

theorem stake_pos (s : Scale A.card) : 0 < stake A.card :=
  Real.rpow_pos_of_pos s.pos _
theorem stake_one (s : Scale A.card) : 1 ≤ stake A.card :=
  le_trans (by norm_num) (stake_large s)
theorem drift_pos (s : Scale A.card) : 0 ≤ drift A.card :=
  Real.rpow_nonneg s.pos.le _
theorem adj_pos (s : Scale A.card) (z x : ZMod p) : 0 ≤ w.adj z x := by
  have p := stake_pos s
  unfold adj
  exact add_nonneg (add_nonneg (mul_nonneg p.le (w.both_pos _ _))
    (mul_nonneg (by positivity) (w.move_pos (w.both_pos z) x)))
    (mul_nonneg (by positivity) (w.move_pos (w.move_pos (w.both_pos z)) x))

theorem adj_cap (s : Scale A.card) (z x : ZMod p) : 1+w.adj z x ≤ (stake A.card)^4 := by
  let t := stake A.card
  have p := stake_one s
  have two (i) : w.move (w.both z) i ≤ 2 := w.draw_le (by norm_num) (fun _ _ => w.both_cap _ _)
  have two' : w.move (w.move (w.both z)) x ≤ 2 :=
    w.draw_le (by norm_num) (fun _ _ => two _)
  have l (a : ℕ) (ha : a ≤ 3) {u : ℝ} (h : u ≤ 2) :
      t^a*u ≤ t^3*2 :=
    (mul_le_mul_of_nonneg_left h (pow_nonneg (stake_pos s).le a)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p ha) (by norm_num))
  have a := l 1 (by norm_num) (w.both_cap z x)
  rw [pow_one] at a
  have b := l 2 (by norm_num) (two x)
  have c := l 3 (by norm_num) two'
  have d : 1 ≤ t^3 := one_le_pow₀ p
  have e := mul_le_mul_of_nonneg_left (stake_large s) (show 0 ≤ t^3 by linarith)
  change 1+(t*_ + t^2*_ + t^3*_) ≤ t^4
  change t^3*8 ≤ t^3*t at e
  linarith only [a,b,c,d,e]

theorem cancel_echo (s : Scale A.card) (x z : ZMod p) :
    stake A.card*(2*tiny A.card + w.both z x) + stake A.card*w.move (w.adj z) x ≤
    w.adj z x + drift A.card := by
  have c := mul_le_mul_of_nonneg_left (w.both_rare s z x)
    (pow_nonneg (stake_pos s).le 4)
  have m : w.move (w.adj z) x = stake A.card*w.move (w.both z) x +
      stake A.card^2*w.move (w.move (w.both z)) x +
      stake A.card^3*w.move (w.move (w.move (w.both z))) x := by
    change w.draw x (fun j => w.adj z (w.next x j)) = _
    simp only [adj,draw_add,draw_mul]
    rfl
  rw [m]
  unfold adj
  linarith only [c,drift_pay s]

theorem exp_step (s : Scale A.card) {a : Page (ZMod p)}
    (small : Cost A.card a.S.card thinExp) (z y x : ZMod p) :
    w.draw x (fun j => (if w.charge a.S z y x j then stake A.card else 1) *
         (1+w.adj z (w.next x j))) ≤ (1+drift A.card)*(1+w.adj z x) := by
  let t := stake A.card
  have p := stake_pos s
  have u := w.charge_cost s z y x small
  have h : w.draw x (fun j => (if w.charge a.S z y x j then t else 1) *
         (1+w.adj z (w.next x j))) ≤
      w.draw x (fun _ => 1) + t*w.draw x (fun j => if w.charge a.S z y x j then 1 else 0)
      + t*w.move (w.adj z) x := by
    unfold move
    rw [← draw_mul,← draw_mul,← draw_add,← draw_add]
    apply w.draw_mono
    intro j _
    split
    · linarith
    have k := mul_le_mul_of_nonneg_right (show 1 ≤ t from stake_one s)
      (w.adj_pos s z (w.next x j))
    linarith
  exact h.trans (by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left u p.le,w.cancel_echo s x z,w.draw_one x,
      mul_nonneg (drift_pos s) (w.adj_pos s z x)])

end Tab.Residual
end
#print axioms Tab.Residual.cancel_echo
#print axioms Tab.Residual.exp_step

end Green27.Sparse
