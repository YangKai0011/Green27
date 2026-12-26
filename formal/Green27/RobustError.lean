import Green27.RobustMatrix

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def flag (w : Coeff V E) (z : V → ℂ) (x : V) (j : E) : ℝ :=
  if z x = g.rhs s w z x j then 0 else 1
def sparse (w : Coeff V E) (δ : ℝ) (z : V → ℂ) :=
  UnitPhase z ∧ ∀ i, (g.draw i).E (flag g s w z i) ≤ δ
def near (t : ℝ) (z y : V → ℂ) :=
  ∃ v : V → ℝ, (∀ i, |v i| ≤ t) ∧ ∀ i, circle (v i) = z i / y i

theorem small {z y : V → ℂ} (hz : UnitPhase z) (hy : UnitPhase y)
    (n : ∀ i, ‖z i-y i‖ ≤ 1/8) : near (1/32) z y :=
  ⟨liftAt z y,fun i => near_turn (hz _) (hy _) (n _),fun i =>
    argTurn_eq (by rw [norm_div,hz i,hy i,div_one])⟩

theorem sign_circle (b : Bool) {z y : ℂ} {v : ℝ} (e : circle v=z/y) :
    circle (sn b*v) = sg b z/sg b y := by
  cases b
  · simp [sn,sg,e]
  have q : circle (-v) = conj (circle v) := by
    rw [← Complex.inv_eq_conj (unit v),show -v=0-v by ring,circle_sub,circle_zero,one_div]
  simp [sn,sg,q,e]

variable {w : Coeff V E} {z y : V → ℂ} {t δ : ℝ}
theorem row_error (v : V → ℝ) (cap : ∀ i, |v i| ≤ t) (tp : 0 ≤ t) (ts : t ≤ 1/32)
    (e : ∀ i, circle (v i)=z i/y i) (x j) :
    |v x-linearRow g s v x j| ≤ 4*t*(flag g s w z x j+flag g s w y x j) := by
  have k : |v x-linearRow g s v x j| ≤ 4*t :=
    (abs_sub _ _).trans (by linarith only [cap x,cap (g.y x j),cap (g.u x j),cap (g.v x j),row_abs g s v x j])
  unfold flag
  split_ifs with a b b
  · have u : circle (v x)=circle (linearRow g s v x j) := by
      rw [e x,a,b,linearRow,circle_add,circle_add,sign_circle _ (e _),
        sign_circle _ (e _),sign_circle _ (e _),rhs,rhs]
      simp only [← mul_div_mul_comm, mul_assoc]
      rw [mul_div_mul_left _ _ (nz (w.unit x j))]
    rw [Duality.small_congruent u (by linarith),sub_self,abs_zero]
    norm_num
  all_goals linarith

theorem residual (loss : ∀ x, g.loss x=0) (hz : sparse g s w δ z) (hy : sparse g s w δ y)
    (v : V → ℝ) (cap : ∀ i, |v i| ≤ t) (tp : 0 ≤ t) (ts : t ≤ 1/32)
    (e : ∀ i, circle (v i)=z i/y i) (x) :
    |v x-op g s v x| ≤ 8*δ*t := by
  have m : (g.draw x).mass = 1 := by have := loss x;unfold System.loss at this;linarith
  have k := (g.draw x).const (v x)
  rw [m,mul_one] at k
  change |v x-(g.draw x).E (linearRow g s v x)| ≤ _
  rw [← k,← Law.sub]
  have a := (g.draw x).mono (fun j => row_error g s (w:=w) v cap tp ts e x j)
  rw [Law.scale,Law.add] at a
  refine le_trans ?_ (a.trans ?_)
  · rw [draw_eq,draw_eq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (g.nonneg _ _)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hz.2 x) (hy.2 x)) tp]

theorem iter_error {v : V → ℝ} {B : ℝ} (p : 0 ≤ B) (h : ∀ x, |v x-op g s v x| ≤ B)
    (r : ℕ) (i : V) : |v i-((op g s)^r) v i| ≤ 4^r*B := by
  induction r generalizing i with
  | zero => simpa
  | succ r ih =>
    have a := (dominate g s 1 (v-((op g s)^r) v) i).trans
      (g.iterate_cap (by positivity : 0 ≤ 4^r*B) ih 1 i)
    rw [pow_one,map_sub,Pi.sub_apply,pow_one] at a
    rw [pow_succ',Module.End.mul_apply,pow_succ' (4:ℝ)]
    refine (abs_sub_le _ (op g s v i) _).trans ?_
    linarith [h i,mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=r)) p]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.row_error
#print axioms Green27.Repair.Robust.residual
#print axioms Green27.Repair.Robust.iter_error
