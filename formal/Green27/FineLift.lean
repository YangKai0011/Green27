import Green27.FineCover
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
def space (R : Set (V → ℤ)) : Submodule ℝ (V → ℝ) where
  carrier := {v | ∀ a ∈ R, ∑ i, (a i:ℝ)*v i = 0}
  zero_mem' := by intro a _;simp
  add_mem' := by
    intro x y hx hy a ha
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hx a ha,hy a ha,add_zero]
  smul_mem' := by
    intro c v h a ha
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (↑(a _)) c,← mul_sum,h a ha,mul_zero]

def solutions (R : Set (V → ℤ)) := {z : V → ℂ | UnitPhase z ∧
  ∀ a ∈ R, ∏ i, z i ^ a i = 1}
def short (R : Set (V → ℤ)) := ∀ a ∈ R, ∑ i, |(a i:ℝ)| ≤ 4
def argTurn (z : ℂ) := z.arg/(2*Real.pi)
def liftAt (z y : V → ℂ) (i : V) := argTurn (z i / y i)

theorem nz {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := by intro e; simp [e] at h
theorem argTurn_bound (z : ℂ) : |argTurn z| ≤ 1/2 := by
  rw [argTurn,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),div_le_iff₀ (by positivity)]
  linarith [Complex.abs_arg_le_pi z]
theorem argTurn_eq {z : ℂ} (h : ‖z‖ = 1) : circle (argTurn z) = z := by
  have t := Complex.norm_mul_exp_arg_mul_I z
  rw [h,Complex.ofReal_one,one_mul] at t
  rw [circle,argTurn,mul_div_cancel₀ _ (by positivity)]
  exact t
theorem circle_sub (x y : ℝ) : circle (x-y) = circle x / circle y := by
  apply (eq_div_iff (nz (unit y))).mpr
  rw [← circle_add,sub_add_cancel]
theorem circle_dot (v : V → ℝ) (a : V → ℤ) :
    circle (∑ i, (a i:ℝ)*v i) = ∏ i, circle (v i)^(a i) := by
  unfold circle
  rw [mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

theorem near_turn {z y : ℂ} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) (e : ‖z-y‖ ≤ 1/8) :
    |argTurn (z/y)| ≤ 1/32 := by
  have h := chord_lower (argTurn_bound (z/y))
  have u : ‖z/y‖ = 1 := by rw [norm_div,hz,hy,div_one]
  rw [argTurn_eq u,div_sub_one (nz hy),norm_div,hy,div_one] at h
  linarith

theorem lift_exact {R : Set (V → ℤ)} (p : short R)
    {z y} (hz : z ∈ solutions R) (hy : y ∈ solutions R) (e : ∀ i, ‖z i-y i‖ ≤ 1/8) :
    liftAt z y ∈ space R ∧ ‖liftAt z y‖ ≤ 1/32 := by
  have k (i) : |liftAt z y i| ≤ 1/32 := near_turn (hz.1 _) (hy.1 _) (e _)
  refine ⟨?_,(pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by rw [Real.norm_eq_abs]; exact k i)⟩
  intro a ha
  have c : |∑ i, (a i:ℝ)*liftAt z y i| ≤ 1/2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s:=univ) (fun i _ => show |(a i:ℝ)*liftAt z y i| ≤ |(a i:ℝ)| * (1/32) by
      rw [abs_mul];exact mul_le_mul_of_nonneg_left (k i) (abs_nonneg _))).trans ?_
    rw [← sum_mul]
    linarith [p a ha]
  have u (i) : circle (liftAt z y i) = z i/y i :=
    argTurn_eq (by rw [norm_div,hz.1 i,hy.1 i,div_one])
  have h := chord_lower c
  simp only [circle_dot,u,div_zpow,prod_div_distrib,hz.2 a ha,hy.2 a ha,div_one,
    sub_self,norm_zero] at h
  exact abs_nonpos_iff.mp (by linarith)
end Geometry

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
def closeOn (D : Finset V) (z y : V → ℂ) := ∀ i ∈ D, ‖z i-y i‖ ≤ 1/8
def fine (R : Set (V → ℤ)) (h : ℕ) (z y : V → ℂ) :=
  ∃ v ∈ space R, (∀ i, |v i| ≤ 1/(16*(h:ℝ))) ∧ ∀ i, circle (v i) = z i/y i

theorem refine_lifts {R : Set (V → ℤ)} (p : short R)
    {b : ℝ} (c : Cells (solutions R) b (closeOn univ))
    (h : ℕ) (hh : 1 ≤ h) :
    Cells (solutions R) (b*(1+2*(h:ℝ))^finrank ℝ (space R)) (fine R h) := by
  apply c.refine (by positivity)
  intro t ht ne H
  obtain ⟨y,hy⟩ := ne
  have l (z) (hz : z ∈ t) := lift_exact p (ht hz) (ht hy) (fun i => H z hz y hy i (mem_univ _))
  let f (z : V → ℂ) : space R := if k : z ∈ t then ⟨liftAt z y,(l z k).1⟩ else 0
  have defn (z) (hz : z ∈ t) : (f z).val = liftAt z y := by simp [f,hz]
  have bound (z) (hz : z ∈ t) : ‖f z‖ ≤ 1/32 := by
    rw [Submodule.coe_norm,defn z hz]
    exact (l z hz).2
  have arg (z) (hz : z ∈ t) (i) : circle ((f z).val i) = z i / y i := by
    rw [defn z hz]
    exact argTurn_eq (by rw [norm_div,(ht hz).1 i,(ht hy).1 i,div_one])
  have hp : 0 < (h:ℝ) := by positivity
  have small := volume_net (by positivity : 0 < 1/(64*(h:ℝ))) (by norm_num) f bound
  rw [show (1/32+1/(64*(h:ℝ)))/(1/(64*(h:ℝ))) = 1+2*h by field_simp;ring] at small
  obtain ⟨T,size,cov,sub⟩ := small
  refine ⟨T,size,cov,?_⟩
  intro s hs
  obtain ⟨st,diam⟩ := sub s hs
  refine ⟨st,?_⟩
  intro z hz u hu
  have d := diam z hz u hu
  simp only [dist_eq_norm,Submodule.coe_norm] at d
  refine ⟨(f z-f u).val,(f z-f u).property,fun i => ?_,fun i => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (f z-f u).val i).trans d).trans (by exact le_of_eq (by field_simp <;> ring))
  change circle ((f z).val i - (f u).val i) = _
  rw [circle_sub,arg z (st hz),arg u (st hu),div_div_div_cancel_right₀ (nz ((ht hy).1 i))]
end Geometry

end
end Green27.Repair
#print axioms Green27.Repair.Geometry.circle_dot
#print axioms Green27.Repair.Geometry.lift_exact
#print axioms Green27.Repair.Geometry.refine_lifts
