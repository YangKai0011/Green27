import Green27.CountModel

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
theorem packing {X Y : Type} [Fintype Y] (S : Finset X) (P : X → Y → ℝ) (W : Y → ℝ)
    (hit : X → Y → Prop) [∀ x y, Decidable (hit x y)]
    (success : ∀ x ∈ S, (1:ℝ)/2 ≤ ∑ y, if hit x y then P x y else 0)
    (top : ∀ y, 0 ≤ W y) (bound : ∀ x y, P x y ≤ W y)
    (apart : ∀ x ∈ S, ∀ t ∈ S, x ≠ t → ∀ y, hit x y → hit t y → False) :
    (S.card:ℝ) ≤ 2 * ∑ y, W y := by
  have a := sum_le_sum (s:=S) success
  rw [sum_const,nsmul_eq_mul,sum_comm] at a
  have c : ∑ y, ∑ x ∈ S, (if hit x y then P x y else 0) ≤ ∑ y, W y := by
    apply sum_le_sum
    intro y _
    by_cases e : ∃ x ∈ S, hit x y
    · obtain ⟨x,hx,u⟩ := e
      rw [sum_eq_single_of_mem x hx,if_pos u]
      · exact bound _ _
      intro t ht ne
      exact if_neg (fun k => apart x hx t ht ne.symm y u k)
    push Not at e
    rw [sum_eq_zero (fun t ht => if_neg (e _ ht))]
    exact top y
  linarith only [a,c]

theorem count_fibers {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (B : ℝ)
    (cap : ∀ y, ((univ.filter (fun x => f x=y)).card:ℝ) ≤ B) :
    (Fintype.card X:ℝ) ≤ (Fintype.card Y:ℝ)*B := by
  have a := sum_le_card_nsmul univ (fun y => ∑ x : X with f x=y, (1:ℝ)) B
    (fun y _ => by simpa using cap y)
  rw [sum_fiberwise univ f] at a
  simpa using a

end Observe
end
#print axioms Observe.packing
#print axioms Observe.count_fibers

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field

def labelsCode (s : Scale A.card) (N : Finset (ZMod p)) (x : ZMod p) :=
  (bin w.M w.binN (by have := w.bins_ok s; omega) x,
   bin N (bins A.card) (by have := bins_pos s; omega) x)

def simultaneous (N : Finset (ZMod p)) :=
  ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(w.binN:ℝ)) ∧
    t.Small w.roots (1/32) ∧ t.Small N (1/(bins A.card:ℝ))

theorem base_fine (s : Scale A.card) {N x y} (e : w.labelsCode s N x=w.labelsCode s N y) :
    w.fine (x-y) := by
  by_cases ne : x=y
  · intro z _
    simp only [ne,sub_self,phase,zero_mul,ZMod.valMinAbs_zero,Int.cast_zero,zero_div,abs_zero]
    positivity
  exact Field.same (w.bins_ok s) ne (congrArg Prod.fst e)

theorem disjoint_fit (s : Scale A.card) {N x y a}
    (h : ¬w.simultaneous N) (ne : x ≠ y) (e : w.labelsCode s N x=w.labelsCode s N y)
    {k} (o : Fin k → Obs (ZMod p)) (u : w.fitsAll (x-a) o) (v : w.fitsAll (y-a) o) :
    False := by
  have g := w.agree s (sub_left_inj.not.mpr ne) u v
  apply h
  refine ⟨_,bounded (x-y) (sub_ne_zero.mpr ne),
    Field.same (w.bins_ok s) ne (congrArg Prod.fst e),?_,
    Field.same (bins_pos s) ne (congrArg Prod.snd e)⟩
  intro z hz
  have h' := g z hz
  change |phase (x-a-(y-a)) z| ≤ 1/32 at h'
  rw [sub_sub_sub_cancel_right] at h'
  exact h'

theorem box_cap (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    {N} (h : ¬w.simultaneous N) {B : Finset (ZMod p)}
    (same : ∀ x ∈ B, ∀ y ∈ B, w.labelsCode s N x=w.labelsCode s N y)
    (k : ℕ) (hk : k=copies) :
    (B.card:ℝ) ≤ 2*Real.exp ((16*k/eta)*Real.sqrt w.massN) := by
  rcases B.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have g := w.gamma_large s more
  let E := envelope w.T.D w.gamma
  let P := fun x => dist w.T.D w.gamma (chi (x-a))
  let hit := fun x (o : Fin k → Obs (ZMod p)) => w.fitsAll (x-a) o
  have b (x) (o) : 0 ≤ P x o ∧ P x o ≤ E o := dist_le w.T.D g (norm_chi _) o
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.env_scale k) (by norm_num))
  apply packing B (fun x => batch k (P x)) (batch k E) hit
  · exact fun x hx => w.recover s more (w.base_fine s (same x hx a ha)) _ hk
  · exact batch_pos k (fun o => (b a o).1.trans (b a o).2)
  · exact fun x o => prod_le_prod (fun i _ => (b x (o i)).1) (fun i _ => (b x (o i)).2)
  exact fun x hx y hy ne o => w.disjoint_fit s h ne (same x hx y hy) o

end Tab.Residual
end
#print axioms Tab.Residual.disjoint_fit
#print axioms Tab.Residual.box_cap

end Green27.Sparse
