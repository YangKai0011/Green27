import Green27RepairAudit
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- A diagonal estimate for the orthogonal projection onto a real solution space. -/
theorem dimension_eval (W : Submodule ℝ (V → ℝ)) {A : ℝ} (p : 0 ≤ A)
    (ev : ∀ v ∈ W, ∀ x, (v x)^2 ≤ A * ∑ j, (v j)^2) :
    (finrank ℝ W : ℝ) ≤ Fintype.card V * A := by
  let e := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm
  let U : Submodule ℝ (EuclideanSpace ℝ V) := W.map e.toLinearMap
  have rank : finrank ℝ W = finrank ℝ U := (e.submoduleMap W).finrank_eq
  let L (x : V) : U →ₗ[ℝ] ℝ :=
    (LinearMap.proj x).comp (e.symm.toLinearMap.comp U.subtype)
  have norm (v : U) : ‖v‖^2 = ∑ x, (L x v)^2 :=
    EuclideanSpace.real_norm_sq_eq v.val
  have le (v : U) (x : V) : (L x v)^2 ≤ A*‖v‖^2 := by
    rw [norm]
    apply ev (e.symm v.val)
    obtain ⟨y,hy,eq⟩ := v.property
    change e y = v.val at eq
    rwa [← eq,e.symm_apply_apply]
  let b := stdOrthonormalBasis ℝ U
  have diag (x : V) : ∑ i, (L x (b i))^2 ≤ A := by
    let f i := L x (b i)
    let v := ∑ i, f i • b i
    have r : L x v = ∑ i, (f i)^2 := by
      unfold v
      rw [map_sum]; simp only [map_smul,smul_eq_mul,f,sq]
    have s : ‖v‖^2 = ∑ i, (f i)^2 := by
      rw [← b.sum_sq_inner_right v]
      exact sum_congr rfl fun i _ => by rw [show inner ℝ (b i) v = f i from
        b.orthonormal.inner_right_fintype f i]
    have c := le v x
    rw [r,s] at c
    change ∑ i, (f i)^2 ≤ A
    nlinarith
  have t (i) : ∑ x, (L x (b i))^2 = 1 := by
    rw [← norm,b.orthonormal.1 i,one_pow]
  have k := sum_le_sum (s:=univ) (fun x _ => diag x)
  rw [sum_comm] at k
  simpa only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,rank] using k

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
theorem dimension_off (W : Submodule ℝ (V → ℝ)) (D : Finset V)
    {A : ℝ} (p : 0 ≤ A)
    (ev : ∀ v ∈ W, (∀ x, x ∉ D → v x = 0) → ∀ x, (v x)^2 ≤ A * ∑ j, (v j)^2) :
    (finrank ℝ W : ℝ) ≤ ((univ \ D).card:ℝ) + Fintype.card V * A := by
  let T := univ \ D
  let L : W →ₗ[ℝ] (T → ℝ) := LinearMap.pi fun i =>
    (LinearMap.proj (i:V)).comp W.subtype
  have q := L.range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at q
  let U := L.ker.map W.subtype
  have r : finrank ℝ L.ker = finrank ℝ U :=
    (Submodule.equivMapOfInjective W.subtype W.injective_subtype L.ker).finrank_eq
  have b : (finrank ℝ U : ℝ) ≤ Fintype.card V * A := by
    apply dimension_eval U p
    rintro _ ⟨v,hv,rfl⟩
    apply ev _ v.property
    intro x hx
    exact congrFun (LinearMap.mem_ker.mp hv) (⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩ : T)
  rw [← L.finrank_range_add_finrank_ker,r,Nat.cast_add]
  exact add_le_add (by exact_mod_cast q) b

namespace System
variable (g : System V E)
def compatible (W : Submodule ℝ (V → ℝ)) :=
  ∀ f ∈ W, ∀ x j, g.p x j ≠ 0 →
    |f x| ≤ |f (g.y x j)| + |f (g.u x j)| + |f (g.v x j)|

theorem first_draw {r l : ℕ} (hr : 1 ≤ r) {x : V} (hx : x ∈ g.roots r l) :
    3/4 ≤ (g.draw x).mass := by
  have h := (mem_filter.mp hx).2
  cases r with
  | zero => omega
  | succ k =>
    rw [policy,Shape.plan,Shape.full,node_mass] at h
    refine h.trans ((g.draw x).mono (g:=fun _ => 1) fun j => ?_)
    have z (u v : Law (Tree V E)) : u.mass*v.mass ≤ 1 :=
      (mul_le_of_le_one_right u.mass_pos v.one).trans u.one
    exact (mul_le_of_le_one_right (mul_nonneg (Law.mass_pos _) (Law.mass_pos _))
      (Law.one _)).trans (z _ _)

theorem iterate_domination {f : V → ℝ} (p : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ (4/3)*g.M f i) (k : ℕ) (x) :
    f x ≤ (4/3)^k*(g.M^[k]) f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have e := g.mono ih x
    rw [g.M_scale] at e
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply']
    exact (h x).trans (mul_le_mul_of_nonneg_left e (by norm_num))

theorem projected_eval {f : V → ℝ} {r : ℕ} {d : ℝ}
    (hp : 0 ≤ d) (h : ∀ x y, g.power r x y ≤ d)
    (k : ∀ i, |f i| ≤ (4/3)*g.M (fun j => |f j|) i) (x) :
    (f x)^2 ≤ ((4/3:ℝ)^r)^2 * (d * 3^r) * ∑ j, (f j)^2 := by
  have p (y) : 0 ≤ g.power r x y :=
    g.M_iter_pos (f:=fun j => if y=j then 1 else 0) (fun _ => by split <;> norm_num) _ _
  have cap : ∑ y, (g.power r x y)^2 ≤ d*3^r := by
    refine (sum_le_sum (s:=univ) fun y _ => (show (g.power r x y)^2 ≤ d*g.power r x y by
      rw [sq]; exact mul_le_mul_of_nonneg_right (h x y) (p y))).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hp
    have z := g.iterate_cap (f:=fun _ => 1) zero_le_one (fun _ => le_rfl) r x
    simpa only [← g.power_apply,mul_one] using z
  have e := g.iterate_domination (f:=fun j => |f j|) (fun _ => abs_nonneg _) k r x
  rw [← g.power_apply] at e
  have t := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow] at t
  rw [mul_assoc _ (d * _)]
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have y := sum_mul_sq_le_sq_mul_sq univ (g.power r x) (fun j => |f j|)
  simp only [sq_abs] at y
  exact y.trans (mul_le_mul_of_nonneg_right cap (sum_nonneg fun _ _ => sq_nonneg _))
end System

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem rank_raw (W : Submodule ℝ (V → ℝ)) (w : g.compatible W)
    (D : Finset V) (p : ∀ i ∈ D, 3/4 ≤ (g.draw i).mass)
    {r : ℕ} {d : ℝ} (hp : 0 ≤ d) (h : ∀ x y, g.power r x y ≤ d) :
    (finrank ℝ W : ℝ) ≤ ((univ \ D).card:ℝ) +
      nV V * (((4/3:ℝ)^r)^2 * (d * 3^r)) := by
  apply dimension_off W D (by positivity)
  intro f hf vanish
  apply g.projected_eval hp h
  intro i
  by_cases hi : i ∈ D
  · have e : |f i| * (g.draw i).mass ≤ g.M (fun j => |f j|) i := by
      rw [← Law.const,M,draw_eq,draw_eq]
      refine sum_le_sum fun j _ => ?_
      by_cases z : g.p i j = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (w f hf i j z) (g.nonneg _ _)
    linarith only [e,mul_le_mul_of_nonneg_left (p i hi) (abs_nonneg (f i))]
  rw [vanish i hi, abs_zero]
  exact mul_nonneg (by norm_num) (g.M_pos (fun j => abs_nonneg _) i)

/-- The real-dimension inequality in Theorem 10.1, with an explicit constant. -/
theorem rank_estimate (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (m : 0 < nV V) (W : Submodule ℝ (V → ℝ)) (w : g.compatible W) :
    (finrank ℝ W : ℝ) ≤ ((univ \ g.roots a.r (a.L V)).card:ℝ) +
      (((4/3:ℝ)^a.r)^2 * 3^a.r * a.B) * nV V^(1/2-a.σ) := by
  have hb := a.hb
  refine (g.rank_raw W w (g.roots a.r (a.L V)) (fun _ h => g.first_draw a.hr h) (by positivity) sp.spread).trans ?_
  rw [show (1/2-a.σ:ℝ) = 1+(-1/2-a.σ) by ring,Real.rpow_add m,Real.rpow_one]
  exact le_of_eq (by ring)

/-- In the one-step, lossless setting the sharper entry bound gives O(R). -/
theorem rank_lossless (W : Submodule ℝ (V → ℝ)) (w : g.compatible W)
    (lossless : ∀ x, g.loss x = 0) {d : ℝ} (p : 0 ≤ d) (h : ∀ x y, g.matrix x y ≤ d) :
    (finrank ℝ W : ℝ) ≤ (16/3:ℝ) * nV V * d := by
  have v (i) (_ : i ∈ (univ : Finset V)) : 3/4 ≤ (g.draw i).mass := by
    have e := lossless i
    unfold loss at e;linarith
  refine (g.rank_raw W w _ v (r:=1) p h).trans ?_
  simp
  exact le_of_eq (by ring)
end System

end
end Green27.Repair
#print axioms Green27.Repair.dimension_eval
#print axioms Green27.Repair.dimension_off
#print axioms Green27.Repair.System.first_draw
#print axioms Green27.Repair.System.projected_eval
#print axioms Green27.Repair.System.rank_raw
#print axioms Green27.Repair.System.rank_estimate
#print axioms Green27.Repair.System.rank_lossless
