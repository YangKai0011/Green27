import Green27.WeightCost

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Law
variable {X : Type}
def plus (F : X → ℝ) (a t : X) := max (F t - F a) 0

def Within (u : Law X) (F : X → ℝ) (a : X) (b : ℝ) :=
  u.E (plus F a) ≤ b*F a

theorem Within.more {u : Law X} {F : X → ℝ} {a} {b c}
    (h : u.Within F a b) (p : 0 ≤ F a) (s : b ≤ c) :
    u.Within F a c := le_trans h (mul_le_mul_of_nonneg_right s p)

def chain (a b : ℝ) := b+(b+1)*a

theorem Within.join {u : Law X} {v : X → Law X} {F : X → ℝ} {x} {a b}
    (h : u.Within F x a) {P} (ok : u.Ensures P)
    (p : 0 ≤ F x) (q : 0 ≤ b) (k : ∀ y, P y → (v y).Within F y b) :
    (u.bind v).Within F x (chain a b) := by
  have r : (u.bind v).E (plus F x) ≤ u.E (fun y => b*F x + (b+1)*plus F x y) := by
    apply ok.le
    intro y good
    have d : 0 ≤ plus F x y := le_max_right _ _
    have c : (v y).E (plus F x) ≤ (v y).E (fun t => plus F y t + plus F x y) := by
      apply (v y).mono
      intro t
      have u₁ : F t - F y ≤ plus F y t := le_max_left _ _
      have u₂ : F y - F x ≤ plus F x y := le_max_left _ _
      exact max_le (by linarith) (add_nonneg (le_max_right _ _) d)
    rw [Law.add,Law.const] at c
    have m := mul_le_of_le_one_right d (show (v y).mass ≤ 1 from (v y).one)
    have n : F y - F x ≤ plus F x y := le_max_left _ _
    have j := mul_le_mul_of_nonneg_left n q
    have t := k y good
    unfold Within at t
    linarith only [m,c,t,j]
  rw [Law.add,Law.scale _ (b+1),Law.const] at r
  have m := mul_le_of_le_one_right (mul_nonneg q p) (show u.mass ≤ 1 from u.one)
  unfold Within at h ⊢
  unfold chain
  linarith only [r,m,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b+1)]
end Tab.Law
end

#print axioms Tab.Law.Within.join

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def payWt (T : Finset (ZMod p)) (a : Page (ZMod p)) := a.wt (weight T w.gamma)
theorem pay_ge (T : Finset (ZMod p)) (a : Page (ZMod p)) : 1 ≤ w.payWt T a :=
  one_le_prod (fun y _ => weight_ge w.gamma_pos.le T y)
theorem pay_pos (T) (a) : 0 ≤ w.payWt T a := le_trans zero_le_one (w.pay_ge T a)

theorem path_weight (T : Finset (ZMod p)) (k : ℕ) {a : Page (ZMod p)}
    (b : Bool) (x : ZMod p) (free : k=0 → x ∉ a.S) :
    (w.path k a b x).Within (w.payWt T) a (w.excess T k x) := by
  induction k generalizing a x with
  | zero =>
    rw [path,excess]
    change max (w.payWt T (stamp a b x) - w.payWt T a) 0 ≤ spike T w.gamma x * w.payWt T a
    have e : w.payWt T (stamp a b x) = (1+spike T w.gamma x)*w.payWt T a := by
      unfold payWt Page.wt
      exact prod_insert (free rfl)
    rw [e]
    exact max_le (le_of_eq (by ring)) (mul_nonneg (spike_pos w.gamma_pos.le _ _) (w.pay_pos _ _))
  | succ k ih =>
    have eq : w.excess T (k+1) x =
        w.draw x (fun j => Law.chain (w.extra T w.gamma (x,j))
          (w.excess T k (w.next x j))) := by
      rw [excess]
      unfold leak move bump
      dsimp only
      rw [← draw_add,← draw_add]
      congr 1
      funext
      unfold Law.chain
      ring
    unfold Law.Within
    rw [path_eval,eq,mul_comm _ (w.payWt T a),← draw_mul]
    apply w.draw_mono
    intro j r
    have e := w.extra_pos w.gamma_pos.le T (x,j)
    have m := w.excess_pos T k (w.next x j)
    have d := w.pay_pos T a
    split
    · unfold Law.chain; positivity
    rename_i no
    let c := w.ink a b x j
    have cost : (Law.single c).Within (w.payWt T) a (w.extra T w.gamma (x,j)) := by
      change max (w.payWt T c - w.payWt T a) 0 ≤ _
      have f : w.payWt T c = (1+w.extra T w.gamma (x,j))*w.payWt T a := by
        rw [show 1+w.extra T w.gamma (x,j) = weight T w.gamma j*
          weight T w.gamma (w.leaf x j) by unfold extra tail; simp]
        exact w.ink_weight b r no _
      rw [f]
      exact max_le (le_of_eq (by ring)) (mul_nonneg e d)
    have valid : (Law.single c).Ensures (fun y => y=c) := Law.single_aux (by rfl)
    have p := cost.join (v:=fun y => w.path k y b (w.next x j)) valid d m
      (by
        intro y hy
        subst y
        exact ih _ (fun _ => (w.clear r no).2.2))
    rw [mul_comm (w.payWt T a)]
    exact p

end Tab.Residual
end
#print axioms Tab.Residual.path_weight

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def amp : ℕ → ℝ
  | 0 => 1
  | d+1 => (amp d * (9^d*3)+1)^2 * amp d
theorem amp_pos (d) : 0 ≤ amp d := by
  induction d with
  | zero => rw [amp]; norm_num
  | succ d ih => rw [amp]; positivity

def lifted (T : Finset (ZMod p)) : ℕ → ZMod p → ℝ
  | 0 => w.excess T (len A.card)
  | d+1 => w.major (lifted T d)

theorem lifted_pos (T) (d : ℕ) (x) : 0 ≤ w.lifted T d x := by
  induction d generalizing x with
  | zero => exact w.excess_pos _ _ x
  | succ d ih => exact w.major_pos ih x

theorem lifted_cap (s : Scale A.card) {T} (ok : w.SparseSet T) (d : ℕ) (x) :
    w.lifted T d x ≤ 9^d*3 := by
  induction d generalizing x with
  | zero => simpa [lifted] using w.excess_bound s ok x
  | succ d ih =>
    refine (w.major_mono (g:=fun _ => 9^d*3) ih x).trans ?_
    unfold major
    rw [← sum_mul,pow_succ']
    refine (mul_le_mul_of_nonneg_right (w.mat_row x) (by positivity)).trans (le_of_eq ?_)
    ring

theorem chain3 {B a b c : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ c)
    (hb : b ≤ B) (hc : c ≤ B) :
    Law.chain a (Law.chain b c) ≤ (B+1)^2*(a+b+c) := by
  have x : 0 ≤ B := r.trans hc
  have e : Law.chain b c + 1 ≤ (B+1)^2 := by
    have k := mul_le_mul (add_le_add_left hc 1) (add_le_add_left hb 1)
      (by linarith) (by linarith)
    unfold Law.chain; linarith
  have f : c+1 ≤ (B+1)^2 := by nlinarith
  have g := mul_le_mul_of_nonneg_right e p
  have h := mul_le_mul_of_nonneg_right f q
  have k := mul_le_mul_of_nonneg_right (show 1 ≤ (B+1)^2 by nlinarith) r
  unfold Law.chain at *
  linarith

theorem tree_weight (s : Scale A.card) {T} (ok : w.SparseSet T)
    (d : ℕ) {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x} (hx : x ∈ w.T.D) :
    (w.tree (len A.card) d a b x).Within (w.payWt T) a (amp d*w.lifted T d x) := by
  induction d generalizing a b x with
  | zero =>
    rw [tree,lifted,amp,one_mul]
    exact w.path_weight _ _ _ _ (by have := len_pos s; omega)
  | succ d ih =>
    let L := w.lifted T d
    let D := amp d
    let B := D*(9^d*3)
    have dp : 0 ≤ D := amp_pos d
    have lp : ∀ y, 0 ≤ L y := w.lifted_pos T d
    have u (y) : 0 ≤ D*L y := mul_nonneg dp (lp _)
    have c (y) : D*L y ≤ B := mul_le_mul_of_nonneg_left (w.lifted_cap s ok d y) dp
    have p := w.pay_pos T a
    have z : amp (d+1)*w.full L x ≤ amp (d+1)*w.lifted T (d+1) x :=
      mul_le_mul_of_nonneg_left (w.full_major lp x) (amp_pos _)
    rw [tree]
    unfold Law.Within
    refine le_trans ?_ (mul_le_mul_of_nonneg_right z p)
    rw [mul_comm _ (w.payWt T a)]
    unfold full
    rw [← draw_mul,← draw_mul]
    apply w.draw_mono
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    have c₃ : 0 ≤ Law.chain (D*L (w.leaf x j)) (D*L j) :=
      add_nonneg (u _) (mul_nonneg (add_nonneg (u _) zero_le_one) (u _))
    have e := (ih v b hn).join
      (v:=fun a₁ => (w.tree (len A.card) d a₁ b (w.leaf x j)).bind
        (fun a₂ => w.tree (len A.card) d a₂ (!b) j))
      (w.tree_exact (len_pos s) d v b hn) p c₃
      (fun a₁ m => (ih m.valid b hl).join
        (w.tree_exact (len_pos s) d m.valid b hl) (w.pay_pos T _) (u j)
        (fun a₂ n => ih n.valid (!b) hj))
    rw [mul_comm (w.payWt T a)]
    apply e.more p
    have tri := chain3 (u (w.next x j)) (u (w.leaf x j)) (u j) (c _) (c _)
    refine tri.trans (le_of_eq ?_)
    rw [amp]
    unfold B D
    ring

end Tab.Residual
end
#print axioms Tab.Residual.tree_weight

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem prune_est {X : Type} (u : Law X) (P : X → Prop) [DecidablePred P]
    (F : X → ℝ) (a : X) (h : F a = 1) {b} (k : u.Within F a b) :
    (u.bind (fun y => if P y then Law.single y else Law.dead)).E (fun y => F y - 1) ≤ b := by
  unfold Law.Within at k
  rw [h,mul_one] at k
  refine le_trans ?_ k
  change u.E (fun y => (if P y then Law.single y else Law.dead).E (fun i => F i - 1)) ≤ _
  apply u.mono
  intro i
  unfold Law.plus
  rw [h]
  split
  · exact le_max_left _ _
  exact le_max_right _ _

theorem sampled_weight (s : Scale A.card) {T} (ok : w.SparseSet T) {x} (hx : x ∈ w.T.D) :
    (w.sample (len A.card) x).E (fun a => w.payWt T a - 1) ≤ amp 3 * slack A.card := by
  let u := w.tree (len A.card) 3 blank false x
  have a := w.tree_weight s ok 3 w.init_valid false hx
  have e : w.payWt T blank = 1 := by simp [payWt,Page.wt,blank]
  have b : w.lifted T 3 x ≤ slack A.card := w.excess_spread s ok x
  exact (prune_est u w.limited (w.payWt T) blank e a).trans
    (mul_le_mul_of_nonneg_left b (amp_pos 3))

theorem wt_eq (T : Finset (ZMod p)) (a : Page (ZMod p)) :
    w.payWt T a = (1+w.gamma)^(a.S ∩ T).card := by
  have e (y : ZMod p) : weight T w.gamma y = if y ∈ T then 1+w.gamma else 1 := by
    by_cases h : y ∈ T <;> simp [weight,spike,h]
  unfold payWt Page.wt
  simp_rw [e]
  rw [prod_ite_mem,prod_const]

/-- Use the original law until after taking the nonnegative excess.
No conditional independence of the surviving paths is needed. -/
theorem intersection (s : Scale A.card) {T} (ok : w.SparseSet T) {x} (hx : x ∈ w.roots) :
    (w.sample (len A.card) x).E (fun a => (1+w.gamma)^(a.S ∩ T).card - 1) /
      (w.sample (len A.card) x).mass ≤ 2*amp 3 * slack A.card := by
  have m := w.good_mass s hx
  have p := amp_pos 3
  have h := slack_pos A.card
  simp_rw [← w.wt_eq]
  rw [div_le_iff₀ (by exact lt_of_lt_of_le (by norm_num) m)]
  refine (w.sampled_weight s ok (mem_filter.mp hx).1).trans ?_
  linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg p h)]

end Tab.Residual
end
#print axioms Tab.Residual.sampled_weight
#print axioms Tab.Residual.intersection

end Green27.Sparse
