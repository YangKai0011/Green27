import Green27.WalkPotential

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def pot (t : ℝ) (z y : ZMod p) (a : Page (ZMod p)) := t^(a.count z y)

theorem path_aux (s : Scale A.card) (k : ℕ) (z y : ZMod p) {a : Page (ZMod p)}
    (small : a.S.card + (2*k+1) ≤ slots (len A.card) 3)
    (b : Bool) (x : ZMod p) :
    (w.path k a b x).E (pot (stake A.card) z y) ≤
      (1+drift A.card)^k * stake A.card * pot (stake A.card) z y a * (1+w.adj z x) := by
  let t := stake A.card
  have tp : 0 < t := stake_pos s
  have dp := drift_pos s
  induction k generalizing a x with
  | zero =>
    rw [path,pow_zero,one_mul]
    change t^(a.count z y + 1) ≤ t*t^(a.count z y) * (1+w.adj z x)
    rw [pow_succ']
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (w.adj_pos s _ _))
  | succ k ih =>
    let c := (1+drift A.card)^k*t*pot t z y a
    have cp : 0 ≤ c := by unfold c pot; positivity
    rw [path_eval]
    have e := mul_le_mul_of_nonneg_left (w.exp_step s (a:=a)
      (room s (a:=a) (by omega)) z y x) cp
    refine le_trans ?_ (e.trans (le_of_eq ?_))
    · rw [← draw_mul]
      apply w.draw_mono
      intro j _
      by_cases stop : w.clash a.S x j
      · rw [if_pos stop]
        have u := w.adj_pos s z (w.next x j)
        apply mul_nonneg cp
        exact mul_nonneg (by split; exact tp.le; norm_num) (by linarith)
      rw [if_neg stop]
      refine (ih (a:=w.ink a b x j) (by have := w.ink_card a b x j; omega)
        (w.next x j)).trans (le_of_eq ?_)
      unfold c t
      simp only [pot,ink,pow_add]
      split <;> ring
    · unfold c t
      rw [pow_succ (1+drift A.card)]
      ring

theorem path_moment (s : Scale A.card) (z y : ZMod p) {a : Page (ZMod p)}
    (small : a.S.card + (2*len A.card+1) ≤ slots (len A.card) 3)
    (b : Bool) (x : ZMod p) :
    (w.path (len A.card) a b x).E (pot (stake A.card) z y) ≤
      (stake A.card)^6 * pot (stake A.card) z y a := by
  have t := stake_pos s
  have d := drift_pos s
  have u := (drift_pow s).trans ((show (2:ℝ) ≤ 8 by norm_num).trans (stake_large s))
  refine (w.path_aux s _ z y small b x).trans ?_
  have v : 0 ≤ pot (stake A.card) z y a := pow_nonneg t.le _
  refine (mul_le_mul_of_nonneg_left (w.adj_cap s z x) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u t.le) v) (by positivity)).trans (le_of_eq ?_)
  ring

theorem tree_moment (s : Scale A.card) (d : ℕ) (z y : ZMod p)
    {a : Page (ZMod p)} (v : w.Valid a)
    (small : a.S.card + slots (len A.card) d ≤ slots (len A.card) 3)
    (b : Bool) {x} (hx : x ∈ w.T.D) :
    (w.tree (len A.card) d a b x).E (pot (stake A.card) z y) ≤
      (stake A.card)^(6*3^d) * pot (stake A.card) z y a := by
  let h := len A.card
  let f := pot (stake A.card) z y
  have tp := stake_pos s
  induction d generalizing a b x with
  | zero =>
    rw [tree,pow_zero,mul_one]
    exact w.path_moment s z y (by simpa [slots] using small) b x
  | succ d ih =>
    rw [tree]
    rw [slots_succ _ d] at small
    let C := (stake A.card)^(6*3^d)
    have cp : 0 ≤ C := by unfold C; positivity
    have fa : 0 ≤ f a := pow_nonneg tp.le _
    apply w.draw_le (by exact mul_nonneg (by positivity) fa)
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    let u := w.tree h d a b (w.next x j)
    have a₀ := w.tree_exact (len_pos s) d v b hn
    have m : u.E f ≤ C*f a := ih v (by omega) b hn
    have upper : u.E (fun c => (w.tree h d c b (w.leaf x j)).E
        (fun e => (w.tree h d e (!b) j).E f)) ≤ u.E (fun c => C*(C*f c)) := by
      apply a₀.le
      intro c hc
      have m₁ := ih hc.valid (by have := hc.size; omega) b hl
      refine le_trans ?_ (mul_le_mul_of_nonneg_left m₁ cp)
      rw [← Law.scale]
      apply (w.tree_exact (len_pos s) d hc.valid b hl).le
      intro e he
      exact ih he.valid (by have := hc.size; have := he.size; omega) (!b) hj
    refine upper.trans ?_
    rw [Law.scale,Law.scale]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m cp) cp).trans (le_of_eq ?_)
    change C*(C*(C*f a)) = (stake A.card)^(6*3^(d+1)) * f a
    rw [pow_succ,← mul_assoc 6, pow_mul]
    change C*(C*(C*f a)) = C^3*f a
    ring

end Tab.Residual
end
#print axioms Tab.Residual.tree_moment

end Green27.Sparse
