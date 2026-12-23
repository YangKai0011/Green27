import Green27.WalkLength

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def base (x : ZMod p) := w.lossAt x + if x ∈ w.T.D then tiny A.card else 0
def risk : ℕ → ZMod p → ℝ
  | 0 => fun _ => 0
  | k+1 => fun x => w.base x + w.major (risk k) x

theorem tiny_pos (n : ℕ) : 0 ≤ tiny n := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem risk_pos (k : ℕ) (x) : 0 ≤ w.risk k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [risk]
    refine add_nonneg (add_nonneg (w.loss_pos _) ?_) (w.major_pos ih x)
    split
    · exact tiny_pos _
    exact le_rfl

theorem risk_on (k : ℕ) {x} (hx : x ∈ w.T.D) :
    w.risk (k+1) x = (1-w.draw x (fun _ => 1)) + tiny A.card + w.major (w.risk k) x := by
  simp only [risk,base,lossAt,if_pos hx]

theorem base_mass (s : Scale A.card) :
    ∑ x, w.base x ≤ (A.card:ℝ)^(1-0.90*beta) := by
  unfold base
  rw [sum_add_distrib,w.loss_sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  have m : Cost A.card w.massN 1 := ⟨Nat.cast_nonneg _,by
    rw [Real.rpow_one]; exact Nat.cast_le.mpr (w.bounds s).2⟩
  exact ((w.missing_sum s).sum (m.prod (s.npow stepExp) s) s (d:=1-0.90*beta)
    (by norm_num [gap,beta]) (by norm_num [gap,beta,stepExp])).2

theorem risk_mass (s : Scale A.card) (k : ℕ) :
    ∑ x, w.risk k x ≤ 10^k * (A.card:ℝ)^(1-0.90*beta) := by
  have nn := Real.rpow_nonneg s.pos.le (1-0.90*beta)
  induction k with
  | zero => simpa [risk] using nn
  | succ k ih =>
    simp only [risk,sum_add_distrib]
    rw [pow_succ]
    have a := w.major_total (w.risk_pos k)
    have b := le_mul_of_one_le_left nn (one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 10))
    linarith only [a,b,ih,w.base_mass s]

def roots := w.T.D.filter (fun x => w.risk (len A.card+3) x ≤ 1/4)

theorem few (s : Scale A.card) : Cost A.card (w.T.D \ w.roots).card badExp := by
  let k := len A.card+3
  have a : ((w.T.D \ w.roots).card:ℝ) ≤ 4*∑ x, w.risk k x := by
    have u : ∑ _ ∈ w.T.D \ w.roots, (1:ℝ) ≤ ∑ x ∈ w.T.D \ w.roots, 4*w.risk k x := by
      apply sum_le_sum
      intro x hx
      have z : ¬w.risk k x ≤ 1/4 := fun b =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,b⟩)
      linarith
    rw [sum_const,nsmul_eq_mul,mul_one] at u
    rw [mul_sum]
    exact u.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
      mul_nonneg (by norm_num) (w.risk_pos k y)))
  have b := (ten_growth s).prod (s.npow (1-0.90*beta)) s
  have c := b.smaller (sum_nonneg (fun x _ => w.risk_pos k x)) (w.risk_mass s k)
  have d := (s.const (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).prod c s
  exact (d.smaller (Nat.cast_nonneg _) a).up s (by norm_num [badExp,gap,beta])

end Tab.Residual
end
#print axioms Tab.Residual.few

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem path_mass (s : Scale A.card) (k : ℕ) {a : Page (ZMod p)}
    (small : a.S.card + (2*k+1) ≤ slots (len A.card) 3)
    (b : Bool) {x : ZMod p} (hx : x ∈ w.T.D) :
    1-w.risk k x ≤ (w.path k a b x).mass := by
  induction k generalizing a x with
  | zero => rw [risk,path,sub_zero]; exact le_rfl
  | succ k ih =>
    rw [Law.mass,path_eval,w.risk_on k hx]
    have bad := w.collision s x (room s (a:=a) (by omega))
    have prev := w.move_major (w.risk_pos k) x
    have cmp : w.draw x (fun _ => 1) -
          w.draw x (fun j => if w.clash a.S x j then 1 else 0) - w.move (w.risk k) x ≤
        w.draw x (fun j => if w.clash a.S x j then 0 else
          (w.path k (w.ink a b x j) b (w.next x j)).E (fun _ => 1)) := by
      unfold move
      rw [← draw_sub,← draw_sub]
      apply w.draw_mono
      intro j r
      split
      · linarith [w.risk_pos k (w.next x j)]
      rw [sub_zero]
      exact ih (a:=w.ink a b x j) (by have := w.ink_card a b x j; omega) (w.labels r).2.2.1
    linarith only [cmp,bad,prev]

end Tab.Residual
end
#print axioms Tab.Residual.path_mass

theorem Tab.Law.combine_lower {X Y : Type} {u : Tab.Law X} {v : X → Tab.Law Y}
    {P : X → Prop} (good : u.Ensures P) {a b : ℝ}
    (l : 1-a ≤ u.mass) (pos : 0 ≤ b)
    (low : ∀ x, P x → 1-b ≤ (v x).mass) :
    1-(a+b) ≤ (u.bind v).mass := by
  change 1-(a+b) ≤ u.E (fun x => (v x).mass)
  refine le_trans ?_ (good.lower low)
  have cap : u.mass ≤ 1 := u.one
  linarith only [l,mul_le_mul_of_nonneg_left cap pos]

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem tree_mass (s : Scale A.card) (d : ℕ) {a : Page (ZMod p)} (v : w.Valid a)
    (small : a.S.card + slots (len A.card) d ≤ slots (len A.card) 3)
    (b : Bool) {x} (hx : x ∈ w.T.D) :
    1-w.risk (len A.card+d) x ≤ (w.tree (len A.card) d a b x).mass := by
  let h := len A.card
  induction d generalizing a b x with
  | zero =>
    rw [tree,Nat.add_zero]
    exact w.path_mass s _ (by simpa [slots] using small) b hx
  | succ d ih =>
    let k := h+d
    have prev := w.full_major (w.risk_pos k) x
    rw [← Nat.add_assoc,w.risk_on k hx,tree]
    rw [slots_succ] at small
    refine le_trans (b:=w.draw x (fun _ => 1) - w.full (w.risk k) x) ?_ ?_
    · linarith only [prev,tiny_pos A.card]
    unfold full
    rw [← draw_sub]
    apply w.draw_mono
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    rw [add_assoc]
    apply Law.combine_lower (w.tree_exact (len_pos s) d v b hn)
      (ih v (by omega) b hn) (add_nonneg (w.risk_pos _ _) (w.risk_pos _ _))
    intro c u
    apply Law.combine_lower (w.tree_exact (len_pos s) d u.valid b hl)
      (ih u.valid (by have := u.size; omega) b hl) (w.risk_pos _ _)
    intro e t
    exact ih t.valid (by have := t.size; have := u.size; omega) (!b) hj

theorem raw_mass (s : Scale A.card) {x} (hx : x ∈ w.roots) :
    3/4 ≤ (w.tree (len A.card) 3 blank false x).mass := by
  obtain ⟨hi,b⟩ := mem_filter.mp hx
  refine le_trans ?_ (w.tree_mass s 3 w.init_valid (by simp [blank]) false hi)
  linarith

end Tab.Residual
end
#print axioms Tab.Residual.raw_mass

end Green27.Sparse
