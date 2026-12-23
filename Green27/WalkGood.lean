import Green27.WalkMoment

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def overcharge (a : Page (ZMod p)) :=
  ∑ z ∈ w.T.D, ∑ y ∈ w.T.D, pot (stake A.card) z y a

theorem pay (s : Scale A.card) (a : Page (ZMod p)) :
    (if w.limited a then (0:ℝ) else stake A.card ^ cap) ≤ w.overcharge a := by
  have pos (z y) : 0 ≤ pot (stake A.card) z y a := pow_nonneg (stake_pos s).le _
  split
  · exact sum_nonneg fun z _ => sum_nonneg fun y _ => pos z y
  rename_i bad
  unfold limited at bad
  push Not at bad
  obtain ⟨z,hz,y,hy,fail⟩ := bad
  exact (pow_le_pow_right₀ (stake_one s) fail.le).trans
    ((single_le_sum (s:=w.T.D) (f:=fun t => pot (stake A.card) z t a) (fun _ _ => pos _ _) hy).trans
      (single_le_sum (f:=fun u => ∑ t ∈ w.T.D, pot (stake A.card) u t a)
        (fun _ _ => sum_nonneg fun _ _ => pos _ _) hz))

theorem pot_total (s : Scale A.card) {x} (hx : x ∈ w.T.D) :
    (w.tree (len A.card) 3 blank false x).E w.overcharge ≤
      (1/4)*(stake A.card)^cap := by
  let u := w.tree (len A.card) 3 blank false x
  have b (z y) : u.E (pot (stake A.card) z y) ≤ (stake A.card)^(6*3^3) := by
    simpa only [pot,blank,pow_zero,mul_one,u] using
      w.tree_moment s 3 z y w.init_valid (by simp [blank]) false hx
  have main : u.E w.overcharge ≤ (w.massN:ℝ)*((w.massN:ℝ)*stake A.card^(6*3^3)) := by
    unfold overcharge
    rw [u.sum]
    apply le_trans (sum_le_card_nsmul _ _ _ ?_)
    · simp only [nsmul_eq_mul]; exact le_rfl
    intro z _
    rw [u.sum]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul w.T.D _ _ (fun y _ => b z y)
  refine main.trans ?_
  have m : Cost A.card w.massN 1 := ⟨Nat.cast_nonneg _,by
    rw [Real.rpow_one]; exact Nat.cast_le.mpr (w.bounds s).2⟩
  have t := (s.npow tExp).times (6*3^3) s
  have d := (s.const (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).prod (m.prod (m.prod t s) s) s
  have k := (d.up s (b:=tExp*↑cap) (by norm_num [cap,tExp,gap])).2
  rw [Real.rpow_mul_natCast s.pos.le] at k
  rw [one_div,le_inv_mul_iff₀ (by norm_num : (0:ℝ)<4)]
  exact k


theorem kept_mass {X : Type} (u : Law X) (P : X → Prop) [DecidablePred P] (F : X → ℝ)
    {t : ℝ} (tp : 0 < t) (g : 3/4 ≤ u.mass)
    (few : u.E F ≤ 1/4*t) (paid : ∀ a, (if P a then 0 else t) ≤ F a) :
    1/2 ≤ (u.bind (fun a => if P a then Law.single a else Law.dead)).mass := by
  let f := fun a => if P a then (1:ℝ) else 0
  have eq : (u.bind (fun a => if P a then Law.single a else Law.dead)).mass = u.E f := by
    change u.E (fun a => (if P a then Law.single a else Law.dead).E (fun _ => 1)) = _
    congr 1
    funext a
    dsimp only [f]
    split <;> rfl
  rw [eq]
  have h : u.E (fun a => t*(1-f a)) ≤ 1/4*t := by
    refine le_trans (u.mono ?_) few
    intro a
    refine le_trans ?_ (paid a)
    unfold f
    split <;> simp
  rw [u.scale,u.sub,mul_comm (1/4:ℝ)] at h
  have bound := le_of_mul_le_mul_left h tp
  unfold Law.mass at g
  linarith only [g,bound]

theorem good_mass (s : Scale A.card) {x} (hx : x ∈ w.roots) :
    1/2 ≤ (w.sample (len A.card) x).mass :=
  kept_mass (w.tree (len A.card) 3 blank false x) w.limited w.overcharge
    (pow_pos (stake_pos s) cap) (w.raw_mass s hx) (w.pot_total s (mem_filter.mp hx).1)
    (w.pay s)

end Tab.Residual
end
#print axioms Tab.Residual.good_mass

end Green27.Sparse
