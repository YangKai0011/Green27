import Green27RepairAudit
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.PID
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxHeartbeats 1500000

/- Green27.FineRank -/
section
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
end

/- Green27.FineCover -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Module
namespace Geometry
variable {X Y : Type}

def Cells (S : Set X) (b : ℝ) (R : X → X → Prop) : Prop :=
  ∃ T : Finset (Set X), (T.card:ℝ) ≤ b ∧ (∀ x ∈ S, ∃ t ∈ T, x ∈ t) ∧
    ∀ t ∈ T, t ⊆ S ∧ ∀ x ∈ t, ∀ y ∈ t, R x y

theorem Cells.mono {S : Set X} {a b : ℝ} {R U : X → X → Prop}
    (c : Cells S a R) (h : a ≤ b) (p : ∀ x y, R x y → U x y) :
    Cells S b U := by
  obtain ⟨T,t,u,v⟩ := c
  exact ⟨T,t.trans h,u,fun i hi => ⟨(v i hi).1,
    fun x hx y hy => p _ _ ((v i hi).2 x hx y hy)⟩⟩

theorem Cells.refine {S : Set X} {a b : ℝ} {R U : X → X → Prop}
    (c : Cells S a R) (p : 0 ≤ b)
    (h : ∀ t : Set X, t ⊆ S → t.Nonempty → (∀ x ∈ t, ∀ y ∈ t, R x y) → Cells t b U) :
    Cells S (a*b) U := by
  obtain ⟨T,size,cover,cond⟩ := c
  have v (t) (ht : t ∈ T) : Cells t b U := by
    by_cases e : t.Nonempty
    · exact h t (cond t ht).1 e (cond t ht).2
    exact ⟨∅,by simpa using p,fun x hx => (e ⟨x,hx⟩).elim,by simp⟩
  unfold Cells at v
  choose! f cap cov sub using v
  refine ⟨T.biUnion f,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_biUnion_le) : ((T.biUnion f).card:ℝ) ≤
      ↑(∑ t ∈ T, (f t).card)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (s:=T) (fun t ht => cap t ht)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size p
  · intro x hx
    obtain ⟨t,ht,xt⟩ := cover x hx
    obtain ⟨u,hu,xu⟩ := cov t ht x xt
    exact ⟨u,mem_biUnion.mpr ⟨t,ht,hu⟩,xu⟩
  intro u hu
  obtain ⟨t,ht,tu⟩ := mem_biUnion.mp hu
  exact ⟨(sub t ht u tu).1.trans (cond t ht).1,(sub t ht u tu).2⟩

theorem net (S : Set X) (R : X → X → Prop) (sym : ∀ x y, R x y → R y x)
    (refl : ∀ x, R x x) {b : ℝ}
    (cap : ∀ T : Finset X, (↑T : Set X) ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ R x y) → (T.card:ℝ) ≤ b)
    {U : X → X → Prop} (tri : ∀ x y z, R x z → R y z → U x y) :
    Cells S b U := by
  let C := {n : ℕ | ∃ T : Finset X, T.card = n ∧ (↑T : Set X) ⊆ S ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ R x y}
  have ne : C.Nonempty := ⟨0,∅,by simp⟩
  have bd : BddAbove C := by
    refine ⟨⌊b⌋₊,?_⟩
    rintro _ ⟨T,rfl,h,k⟩
    exact Nat.le_floor (cap T h k)
  obtain ⟨T,eq,h,k⟩ := Nat.sSup_mem ne bd
  let f (z : X) := {x | x ∈ S ∧ R x z}
  refine ⟨T.image f,(Nat.cast_le.mpr card_image_le).trans (cap T h k),?_,?_⟩
  · intro x hx
    suffices ∃ y ∈ T, R x y by
      obtain ⟨y,hy,r⟩ := this
      exact ⟨_,mem_image_of_mem f hy,hx,r⟩
    by_contra! u
    have xx : x ∉ T := fun t => u x t (refl _)
    have g : (insert x T).card ∈ C := by
      refine ⟨_,rfl,by simp [hx,h,Set.insert_subset_iff],?_⟩
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (ij rfl).elim
      · exact u _ b
      · exact fun r => u _ a (sym _ _ r)
      exact k _ a _ b ij
    have v := le_csSup bd g
    rw [card_insert_of_notMem xx] at v
    omega
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  exact ⟨fun _ e => e.1,fun x hx y hy => tri x y z hx.2 hy.2⟩
end Geometry

open Module
namespace Geometry
variable {X Y : Type}
open MeasureTheory Metric
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem volume_pack {R r : ℝ} (p : 0 < r) (q : 0 ≤ R)
    (T : Finset X) (f : X → F) (bound : ∀ i ∈ T, ‖f i‖ ≤ R)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2*r ≤ dist (f i) (f j)) :
    (T.card:ℝ) ≤ ((R+r)/r)^finrank ℝ F := by
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  let μ := Measure.addHaar (G:=F)
  let A := μ.real (ball 0 1)
  have ap : 0 < A := ENNReal.toReal_pos (measure_ball_pos μ (0:F) (by norm_num : (0:ℝ)<1)).ne'
    measure_ball_lt_top.ne
  have vol (x : F) {t : ℝ} (pos : 0 < t) : μ.real (ball x t) = t^finrank ℝ F * A := by
    rw [measureReal_def,μ.addHaar_ball_of_pos _ pos,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have dis : (↑T : Set X).PairwiseDisjoint (fun i => ball (f i) r) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro x a b
    have a1 := mem_ball.mp a
    have b1 := mem_ball.mp b
    linarith [dist_triangle_left (f i) (f j) x,sep i hi j hj ne]
  have inc : (⋃ i ∈ T, ball (f i) r) ⊆ ball (0:F) (R+r) := by
    intro x hx
    obtain ⟨i,hi,t⟩ := Set.mem_iUnion₂.mp hx
    apply mem_ball.mpr
    have a := dist_triangle x (f i) 0
    simp only [dist_zero_right] at a ⊢
    linarith [mem_ball.mp t,bound i hi]
  have area := measureReal_mono (μ:=μ) inc measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),vol _ (by positivity)] at area
  simp only [vol _ p,sum_const,nsmul_eq_mul,← mul_assoc] at area
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right area ap

theorem volume_net {R r : ℝ} (p : 0 < r) (q : 0 ≤ R)
    {S : Set X} (f : X → F) (bound : ∀ i ∈ S, ‖f i‖ ≤ R) :
    Cells S (((R+r)/r)^finrank ℝ F) (fun x y => dist (f x) (f y) ≤ 4*r) := by
  apply net S (fun x y => dist (f x) (f y) < 2*r)
    (by intro x y; rw [dist_comm]; exact id) (fun x => by rw [dist_self];positivity)
  · intro T ht sep
    exact volume_pack p q T f (fun i h => bound _ (ht h))
      (fun x hx y hy n => le_of_not_gt (sep x hx y hy n))
  intro x y z a b
  linarith [dist_triangle_right (f x) (f y) (f z)]
end Geometry

end
end Green27.Repair
#print axioms Green27.Repair.Geometry.Cells.refine
#print axioms Green27.Repair.Geometry.net
#print axioms Green27.Repair.Geometry.volume_pack
#print axioms Green27.Repair.Geometry.volume_net
end

/- Green27.FineLift -/
section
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
end

/- Green27.FineRows -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
def pulse (i : V) (a : ℤ) (j : V) : ℤ := if i=j then a else 0
def signInt (b : Bool) : ℤ := if b then -1 else 1
def row (g : System V E) (s : Signs V E) (x : V) (e : E) :=
  pulse x 1 - pulse (g.y x e) (signInt (s.y x e)) -
  pulse (g.u x e) (signInt (s.u x e)) - pulse (g.v x e) (signInt (s.v x e))
def includes (R : Set (V → ℤ)) (g : System V E) (s : Signs V E) :=
  ∀ x e, g.p x e ≠ 0 → row g s x e ∈ R
def ones (V E : Type) : Coeff V E := ⟨fun _ _ => 1,fun _ _ => norm_one⟩

theorem row_real {g : System V E} {s : Signs V E} {R : Set (V → ℤ)}
    (inc : includes R g s) : g.compatible (space R) := by
  intro f hf x e pe
  have y := hf _ (inc x e pe)
  have p (i : V) (a : ℤ) : ∑ j, (pulse i a j:ℝ)*f j = a*f i := by
    simp [pulse,ite_mul]
  simp only [row,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib,p,Int.cast_one,one_mul] at y
  have h (b : Bool) (t : ℝ) : |(signInt b:ℝ)*t| = |t| := by cases b <;> simp [signInt]
  rw [show f x = (signInt (s.y x e):ℝ)*f (g.y x e) +
    (signInt (s.u x e):ℝ)*f (g.u x e) + (signInt (s.v x e):ℝ)*f (g.v x e) by linarith only [y]]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  simp only [h,le_refl]

theorem row_exact {g : System V E} {s : Signs V E} {R : Set (V → ℤ)}
    (inc : includes R g s) {z} (hz : z ∈ solutions R) (x e) (pe : g.p x e ≠ 0) :
    z x = g.rhs s (ones V E) z x e := by
  have h := hz.2 _ (inc x e pe)
  have p (i : V) (a : ℤ) : ∏ j, z j ^ pulse i a j = z i ^ a := by
    simp [pulse,ite_pow,pow_ite]
  have t (b : Bool) (i) : z i ^ signInt b = sg b (z i) := by
    cases b <;> simp [signInt,sg,Complex.inv_eq_conj (hz.1 i)]
  have nn (b : Bool) (i) : sg b (z i) ≠ 0 := nz ((sg_norm _ _).trans (hz.1 _))
  simp only [row,Pi.sub_apply,zpow_sub₀ (nz (hz.1 _)),prod_div_distrib,p,zpow_one,t] at h
  rw [div_eq_iff (nn _ _),div_eq_iff (nn _ _),div_eq_iff (nn _ _)] at h
  simp only [System.rhs,ones,one_mul]
  exact h.trans (by ring)
end Geometry

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
open System
theorem coarse {g : System V E} {s : Signs V E} {R : Set (V → ℤ)}
    (inc : includes R g s) {r l} {δ C : ℝ} (pk : g.Pack r l δ C)
    (small : nV V^(-δ/8) ≤ 1/16) :
    Cells (solutions R) (Real.exp (C*Real.sqrt (nV V))) (closeOn (g.roots r l)) := by
  let near (x y : V → ℂ) := ∀ i ∈ g.roots r l, ‖x i-y i‖ < 1/16
  apply net _ near (fun x y h i hi => by rw [norm_sub_rev];exact h i hi)
    (fun x i _ => by norm_num)
  · intro T ht sep
    have e (z) (hz : z ∈ T) :
        g.approximate s (ones V E) z ((1/16)/(16*(tests r l:ℝ))) := by
      refine ⟨(ht hz).1,fun x => ?_⟩
      rw [draw_eq]
      have t (j) : g.p x j * ‖z x - g.rhs s (ones V E) z x j‖ = 0 := by
        by_cases u : g.p x j = 0
        · simp [u]
        rw [← row_exact inc (ht hz) x j u,sub_self,norm_zero,mul_zero]
      simp only [t,sum_const_zero]
      positivity
    have h := pk (1/16) small (by norm_num) s (ones V E) T e (by
      intro z hz y hy ne
      have d := sep _ hz _ hy ne
      unfold near at d
      push Not at d
      exact d)
    simpa using h.2
  intro x y z a b i hi
  linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (z i) (y i),a i hi,b i hi,
    norm_sub_rev (y i) (z i)]

theorem all_near {R : Set (V → ℤ)} {D : Finset V} {b : ℝ}
    (c : Cells (solutions R) b (closeOn D)) :
    Cells (solutions R) (b*20001^(univ \ D).card) (closeOn univ) := by
  apply c.refine (by positivity)
  intro t ht _ H
  let T := univ \ D
  let f (z : V → ℂ) (i : T) := argTurn (z i)
  have cap (z) (_ : z ∈ t) : ‖f z‖ ≤ 1/2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (Real.norm_eq_abs _).le.trans
      (argTurn_bound _)
  have a := volume_net (by norm_num : (0:ℝ) < 1/40000) (by norm_num) f cap
  rw [finrank_pi,Fintype.card_coe,show ((1:ℝ)/2+1/40000)/(1/40000)=20001 by norm_num] at a
  obtain ⟨S,sz,cov,sub⟩ := a
  refine ⟨S,sz,cov,?_⟩
  intro u hu
  obtain ⟨ut,diam⟩ := sub u hu
  refine ⟨ut,?_⟩
  intro z hz y hy i _
  by_cases h : i ∈ D
  · exact H z (ut hz) y (ut hy) _ h
  let j : T := ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have a1 := diam z hz y hy
  simp only [dist_eq_norm] at a1
  have d := (norm_le_pi_norm (f z-f y) j).trans a1
  rw [Real.norm_eq_abs] at d
  have k := chord_upper (s:=argTurn (z i)-argTurn (y i)) (d.trans (by norm_num))
  rw [circle_sub,argTurn_eq ((ht (ut hz)).1 _),argTurn_eq ((ht (ut hy)).1 _),
    div_sub_one (nz ((ht (ut hy)).1 _)),norm_div,(ht (ut hy)).1 _,div_one] at k
  exact k.trans (by norm_num)
end Geometry

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
open System
theorem Cells.partition {X : Type} {S : Set X} {b : ℝ} {R : X → X → Prop}
    (c : Cells S b R) :
    ∃ n : ℕ, (n:ℝ) ≤ b ∧ ∃ f : S → Fin n, ∀ x y, f x = f y → R x.val y.val := by
  obtain ⟨T,sz,cov,sub⟩ := c
  have h (x : S) : ∃ t : T, x.val ∈ t.val := by
    obtain ⟨t,ht,a⟩ := cov _ x.property
    exact ⟨⟨t,ht⟩,a⟩
  choose u hu using h
  refine ⟨Fintype.card T,by simpa using sz,fun x => Fintype.equivFin T (u x),?_⟩
  intro x y e
  have eq := (Fintype.equivFin T).injective e
  have t := hu x
  rw [eq] at t
  exact (sub _ (u y).property).2 _ t _ (hu y)

def cost (C m : ℝ) (q d h : ℕ) := Real.exp (C*(Real.sqrt m + q)) * (C*h)^d

/-- The partition assertion of Theorem 10.1. -/
theorem fine_cover (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R →
      ∀ h : ℕ, 1 ≤ h →
      Cells (solutions R)
        (cost C (nV V) (univ \ g.roots a.r (a.L V)).card (finrank ℝ (space R)) h)
        (fine R h) := by
  obtain ⟨n,_,_,c,_,_,cp,A⟩ := repair_tree a
  obtain ⟨k,H⟩ := large_for (show 0 < a.Δ/8 by have := a.dp;positivity) 16
  let C := max 3 (max c (Real.log 20001))
  have l : 3 ≤ C := le_max_left _ _
  refine ⟨max n k,C,l,?_⟩
  intro V E _ _ _ g hn sp s R inc p h hh
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hn
  obtain ⟨big,P⟩ := H _ l₂
  have eps : nV V^(-a.Δ/8) ≤ 1/16 := by
    rw [nV,neg_div,Real.rpow_neg big.pos.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) P
  have u := coarse inc (A V E g l₁ sp).2.2.2 eps
  have t := refine_lifts p (all_near u) h hh
  apply t.mono _ (fun _ _ => id)
  unfold cost
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · let q := (univ \ g.roots a.r (a.L V)).card
    rw [show (20001:ℝ)^q = Real.exp (q * Real.log 20001) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add,mul_add]
    apply Real.exp_le_exp.mpr
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
    rw [mul_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by
    have e : (1:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith) _
end Geometry

end
end Green27.Repair
#print axioms Green27.Repair.Geometry.row_real
#print axioms Green27.Repair.Geometry.row_exact
#print axioms Green27.Repair.Geometry.coarse
#print axioms Green27.Repair.Geometry.all_near
#print axioms Green27.Repair.Geometry.Cells.partition
#print axioms Green27.Repair.Geometry.fine_cover
end

/- Green27.FineDual -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Duality
variable {G : Type} [AddCommGroup G]
abbrev RC := AddCircle (1:ℚ)
theorem representative (x : RC) : ∃ q : ℚ, (q : RC) = x :=
  QuotientAddGroup.mk'_surjective _ x
def reprQ (x : RC) := (representative x).choose
def evalQ (x : RC) := circle (reprQ x)
theorem evalQ_coe (x : ℚ) : evalQ x = circle x := by
  have t : (↑(reprQ x) : RC) = ↑x := (representative (x:RC)).choose_spec
  have h : (↑(reprQ x - x) : RC) = 0 := by rw [AddCircle.coe_sub,t,sub_self]
  obtain ⟨j,e⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,mul_one] at e
  have f : (reprQ x:ℝ) = x + (j:ℝ) := by exact_mod_cast (by linarith : reprQ x=x+j)
  rw [evalQ,f,circle_add,circle_int,mul_one]

theorem evalQ_zero : evalQ 0 = 1 := by
  simpa only [AddCircle.coe_zero,Rat.cast_zero,circle_zero] using evalQ_coe 0
theorem evalQ_add (x y : RC) : evalQ (x+y) = evalQ x * evalQ y := by
  obtain ⟨a,rfl⟩ := representative x
  obtain ⟨b,rfl⟩ := representative y
  rw [← AddCircle.coe_add,evalQ_coe,evalQ_coe,evalQ_coe,Rat.cast_add,circle_add]

theorem evalQ_ne {x : RC} (hx : x ≠ 0) : evalQ x ≠ 1 := by
  obtain ⟨a,rfl⟩ := representative x
  rw [evalQ_coe,circle]
  intro h
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp h
  apply hx
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨n,?_⟩
  rw [zsmul_eq_mul,mul_one]
  have u : (a:ℂ)=n := by
    apply mul_left_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    push_cast at e
    linear_combination e
  exact_mod_cast u.symm

structure TestChar (G : Type) [AddCommGroup G] where
  val : G → ℂ
  unit : ∀ x, ‖val x‖ = 1
  zero : val 0 = 1
  add : ∀ x y, val (x+y) = val x*val y

theorem TestChar.smul (c : TestChar G) (x : G) (n : ℕ) :
    c.val (n • x) = c.val x ^ n := by
  induction n with
  | zero => simp [c.zero]
  | succ n ih => rw [succ_nsmul,c.add,ih,pow_succ]

theorem separator {a : G} (n : a ≠ 0) :
    ∃ c : TestChar G, ∃ N : ℕ, 0 < N ∧ c.val a ≠ 1 ∧ c.val a ^ N = 1 := by
  obtain ⟨f,ne⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero n
  let F : G →+ RC := f
  let c : TestChar G := ⟨fun x => evalQ (F x),fun x => unit _,
    by rw [map_zero,evalQ_zero],fun x y => by rw [map_add,evalQ_add]⟩
  obtain ⟨q,hq⟩ := representative (F a)
  refine ⟨c,q.den,q.den_pos,evalQ_ne ne,?_⟩
  rw [← c.smul]
  change evalQ (F _) = 1
  rw [map_nsmul,← hq,← AddCircle.coe_nsmul,evalQ_coe,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
  rw [Rat.cast_def q,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne'),circle_int]

theorem orthogonal (D : Finset G) :
    ∃ (J : Type) (_ : Fintype J), Nonempty J ∧
      ∃ f : J → TestChar G, ∀ x ∈ D, x ≠ 0 → ∑ j, (f j).val x = 0 := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,⟨()⟩,fun _ => ⟨fun _ => 1,fun _ => norm_one,rfl,
      fun _ _ => (one_mul _).symm⟩,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨J,j,h,f,z⟩ := ih
    by_cases p : a = 0
    · refine ⟨J,j,h,f,?_⟩
      intro x hx n
      exact z x ((mem_insert.mp hx).resolve_left (fun e => n (e.trans p))) n
    obtain ⟨c,N,np,ne,t⟩ := separator p
    refine ⟨J × Fin N,inferInstance,⟨h.some,⟨0,np⟩⟩,fun ij =>
      ⟨fun x => (f ij.1).val x * c.val x ^ ij.2.val,
        fun x => by simp [norm_mul,norm_pow,(f ij.1).unit,c.unit],
        by simp [(f ij.1).zero,c.zero],fun x y => by rw [(f ij.1).add,c.add,mul_pow];ring⟩,?_⟩
    intro x hx n
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
    rcases mem_insert.mp hx with rfl|b
    · have e := geom_sum_mul (c.val x) N
      rw [t,sub_self] at e
      rw [Fin.sum_univ_eq_sum_range (fun i => c.val x ^ i),
        (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne),mul_zero]
    rw [z x b n,zero_mul]
end Duality

namespace Duality
variable {G : Type} [AddCommGroup G]
open Geometry
variable {J : Type} [Fintype J]
theorem TestChar.sub (c : TestChar G) (x y : G) : c.val (x-y) = c.val x / c.val y := by
  apply (eq_div_iff (nz (c.unit _))).mpr
  rw [← c.add,sub_add_cancel]

theorem energy (Y : Finset G) (f : J → TestChar G)
    (zero : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∑ j, (f j).val (x-y) = 0) (c : TestChar G) :
    ∑ j, ‖∑ x ∈ Y, (f j).val x / c.val x‖^2 = (Y.card:ℝ)*Fintype.card J := by
  have expand (j) : (↑(‖∑ x ∈ Y, (f j).val x / c.val x‖^2) : ℂ) =
      ∑ x ∈ Y, ∑ y ∈ Y, (f j).val (x-y)/c.val (x-y) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← Complex.inv_eq_conj (by rw [norm_div,(f j).unit,c.unit,div_one]),
      ← div_eq_mul_inv,(f j).sub,c.sub]
    exact div_div_div_comm _ _ _ _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [expand]
  rw [sum_comm]
  have diag (x) (hx : x ∈ Y) :
      ∑ j, ∑ y ∈ Y, (f j).val (x-y)/c.val (x-y) = (Fintype.card J:ℂ) := by
    rw [sum_comm,sum_eq_single_of_mem x hx]
    · simp [TestChar.zero]
    intro y hy n
    rw [← sum_div,zero x hx y hy n.symm,zero_div]
  rw [sum_congr rfl diag,sum_const,nsmul_eq_mul]
  push_cast
  rfl

theorem pigeon [Nonempty J] {n : ℕ} (u : J → Fin n) :
    ∃ k : J, Fintype.card J ≤ (univ.filter fun j => u j=u k).card*n := by
  let cap (i) := (univ.filter fun j => u j=i).card
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => cap (u j)) univ_nonempty
  refine ⟨k,?_⟩
  have p := card_le_mul_card_image_of_maps_to (s:=univ) (t:=univ) (f:=u)
    (fun _ _ => mem_univ _) (cap (u k)) (by
      intro b _
      by_cases e : ∃ j, u j=b
      · obtain ⟨j,rfl⟩ := e
        exact hk j (mem_univ _)
      push Not at e
      simp [e])
  simpa only [card_univ,Fintype.card_fin] using p

theorem char_bound (Y : Finset G) {n : ℕ} (label : TestChar G → Fin n)
    (close : ∀ b c, label b = label c → ∀ x ∈ Y, 1/2 ≤ (b.val x / c.val x).re) :
    (Y.card:ℝ) ≤ 4*(n:ℝ) := by
  obtain ⟨I,inst,ne,f,h⟩ := orthogonal ((Y ×ˢ Y).image fun xy => xy.1-xy.2)
  let u i := label (f i)
  obtain ⟨k,b⟩ := pigeon u
  have z (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) (n : x ≠ y) :
      ∑ j, (f j).val (x-y) = 0 :=
    h _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩) (sub_ne_zero.mpr n)
  let T := univ.filter fun j => u j=u k
  have low (j) (hj : j ∈ T) :
      ((Y.card:ℝ)/2)^2 ≤ ‖∑ x ∈ Y, (f j).val x/(f k).val x‖^2 := by
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    have p := sum_le_sum (s:=Y) (close (f j) (f k) (mem_filter.mp hj).2)
    rw [sum_const,nsmul_eq_mul] at p
    linarith only [p]
  have t := (sum_le_sum low).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => sq_nonneg _)).trans (energy Y f z (f k)).le)
  rw [sum_const,nsmul_eq_mul] at t
  have m : (Fintype.card I:ℝ) ≤ T.card*(n:ℝ) := by exact_mod_cast b
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  by_cases q : Y.card=0
  · rw [q,Nat.cast_zero];positivity
  have y : 0 < (Y.card:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos p y)
  nlinarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (Y.card:ℝ)),
    mul_le_mul_of_nonneg_right t (Nat.cast_nonneg n (α:=ℝ))]
end Duality

end
end Green27.Repair
#print axioms Green27.Repair.Duality.separator
#print axioms Green27.Repair.Duality.orthogonal
#print axioms Green27.Repair.Duality.energy
#print axioms Green27.Repair.Duality.pigeon
#print axioms Green27.Repair.Duality.char_bound
end

/- Green27.FineGrowth -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Duality
variable {G : Type} [AddCommGroup G]
open Geometry Module System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
theorem TestChar.zsmul (c : TestChar G) (x : G) (n : ℤ) :
    c.val (n • x) = c.val x ^ n := by
  cases n with
  | ofNat n => simpa using c.smul x n
  | negSucc n =>
    rw [zpow_negSucc,show Int.negSucc n • x = 0-((n+1:ℕ) • x) by simp,c.sub,c.zero,c.smul,one_div]

theorem TestChar.sum (c : TestChar G) {I : Type} (S : Finset I) (f : I → G) :
    c.val (∑ i ∈ S, f i) = ∏ i ∈ S, c.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [c.zero]
  | @insert a S h ih => rw [sum_insert h,prod_insert h,c.add,ih]

def respects (R : Set (V → ℤ)) (a : V → G) :=
  ∀ r ∈ R, ∑ i, r i • a i = 0

theorem TestChar.solution (c : TestChar G) {R : Set (V → ℤ)} {a : V → G}
    (h : respects R a) : (fun i => c.val (a i)) ∈ solutions R := by
  refine ⟨fun _ => c.unit _,fun r hr => ?_⟩
  have e := congrArg c.val (h r hr)
  simpa only [c.sum,c.zsmul,c.zero] using e

theorem turn_re {s : ℝ} (hs : |s| ≤ 1/16) : 1/2 ≤ (circle s).re := by
  have a := Complex.re_le_norm (1-circle s)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev,chord] at a
  have b := Real.abs_sin_le_abs (x:=Real.pi*s)
  rw [abs_mul,abs_of_pos Real.pi_pos] at b
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg s]

theorem ratio_sum {I : Type} [Fintype I] (c b : TestChar G) (a : I → G)
    (v : I → ℝ) (q : ∀ i, circle (v i) = c.val (a i)/b.val (a i)) (w : I → ℤ) :
    c.val (∑ i, w i • a i) / b.val (∑ i, w i • a i) = circle (∑ i, (w i:ℝ)*v i) := by
  simp only [c.sum,b.sum,c.zsmul,b.zsmul,circle_dot,q,div_zpow,prod_div_distrib]

theorem close_word [DecidableEq G] {A : Finset G} (c b : TestChar G) (h : ℕ) (hp : 1 ≤ h)
    (near : ∀ a ∈ A, ∃ v : ℝ, |v| ≤ 1/(16*(h:ℝ)) ∧ circle v = c.val a/b.val a)
    {x} (hx : Word A h x) : 1/2 ≤ (c.val x / b.val x).re := by
  obtain ⟨w,cap,rfl⟩ := hx
  choose v t s using fun a : A => near _ a.property
  rw [ratio_sum c b (fun a : A => a.val) v s w]
  apply turn_re
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have l : 0 < (h:ℝ) := by positivity
  refine (sum_le_sum (s:=univ) fun i _ => show |(w i:ℝ)*v i| ≤
    ((w i).natAbs:ℝ)*(1/(16*(h:ℝ))) by
      rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (t i) (abs_nonneg _)).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (by positivity)).trans
    (le_of_eq (by field_simp))

theorem sumset_of_cover [DecidableEq G] {a : V → G} {R : Set (V → ℤ)}
    (h : ℕ) (hp : 1 ≤ h) {Q : ℝ}
    (cover : Cells (solutions R) Q (fine R h)) (rows : respects R a) :
    let Y : Set G := {x | Word (univ.image a) h x}
    Y.Finite ∧ (Y.ncard:ℝ) ≤ 4*Q := by
  intro Y
  obtain ⟨n,b,f,t⟩ := cover.partition
  let label (c : TestChar G) := f ⟨_,c.solution rows⟩
  apply extend_bound
  intro U hU
  refine le_trans (char_bound U label ?_) (mul_le_mul_of_nonneg_left b (by norm_num))
  intro c d e x hx
  obtain ⟨v,hv,a1,a2⟩ := t ⟨_,c.solution rows⟩ ⟨_,d.solution rows⟩ e
  refine close_word c d h hp ?_ (hU hx)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact ⟨v i,a1 i,a2 i⟩
end Duality

namespace Duality
variable {G : Type} [AddCommGroup G]
open Geometry Module System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def sumCost (C m : ℝ) (q d h : ℕ) := C*(Real.sqrt m+q)+d*Real.log (C*h)

theorem log_bound {C m y : ℝ} {q d h : ℕ} (cp : 3 ≤ C) (mp : 1 ≤ m)
    (hp : 1 ≤ h) (yp : 0 ≤ y) (bound : y ≤ 4*cost C m q d h) :
    Real.log y ≤ sumCost (C+3) m q d h := by
  have u : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr mp
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  have L : 1 ≤ (C+3)*h := by nlinarith
  have np : 0 ≤ Real.log ((C+3)*h) := Real.log_nonneg L
  rcases yp.eq_or_lt with e|e
  · rw [← e,Real.log_zero];unfold sumCost;positivity
  have t := Real.log_le_log e bound
  unfold cost at t
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow] at t
  have r := Real.log_le_log (by positivity : 0 < C*h)
    (show C*h ≤ (C+3)*h by nlinarith)
  unfold sumCost
  linarith only [t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg d (α:=ℝ)),u,Nat.cast_nonneg q (α:=ℝ)]

/-- The signed sumset estimate, including infinite ambient abelian groups. -/
theorem signed_sumsets (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R →
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (b : V → G), respects R b →
      ∀ h : ℕ, 1 ≤ h →
      let Y : Set G := {x | Word (univ.image b) h x}
      Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤
        sumCost C (nV V) (univ \ g.roots a.r (a.L V)).card (finrank ℝ (space R)) h := by
  obtain ⟨N,C,p,f⟩ := fine_cover a
  refine ⟨max N 1,C+3,by linarith,?_⟩
  intro V E _ _ _ g hn sp s R i z G _ _ b r h hp Y
  obtain ⟨l,v⟩ := max_le_iff.mp hn
  have m : 1 ≤ nV V := by unfold nV; exact_mod_cast v
  obtain ⟨fin,cap⟩ := sumset_of_cover h hp (f V E g l sp s R i z h hp) r
  exact ⟨fin,log_bound p m hp (Nat.cast_nonneg _) cap⟩
end Duality

end
end Green27.Repair
#print axioms Green27.Repair.Duality.ratio_sum
#print axioms Green27.Repair.Duality.close_word
#print axioms Green27.Repair.Duality.sumset_of_cover
#print axioms Green27.Repair.Duality.log_bound
#print axioms Green27.Repair.Duality.signed_sumsets
end

/- Green27.FinePrime -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Duality
open Geometry Module System Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]
def primeChar (k : ZMod p) : TestChar (ZMod p) :=
  ⟨chi k,norm_chi k,chi_zero k,chi_add k⟩

theorem small_congruent {s t : ℝ} (e : circle s = circle t)
    (p : |s-t| ≤ 1/2) : s=t := by
  have l := chord_lower p
  rw [circle_sub,e,div_self (nz (unit _)),sub_self,norm_zero] at l
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))

theorem close_multiplier {j k x : ZMod p} {v : ℝ}
    (small : |v| ≤ 1/16) (rel : circle v = chi j x/chi k x) :
    phase (j-k) x = v := by
  have q : circle (phase (j-k) x) = circle v := by
    rw [rel]
    change chi (j-k) x = _
    rw [chi_sym (j-k),chi_sym j,chi_sym k]
    exact (primeChar x).sub _ _
  have u : |phase (j-k) x| ≤ 1/2 := by
    by_cases e : j=k
    · simp [e,phase]
    exact bounded _ (sub_ne_zero.mpr e) _
  have l := chord_lower u
  rw [q,chord] at l
  have b := Real.abs_sin_le_abs (x:=Real.pi*v)
  rw [abs_mul,abs_of_pos Real.pi_pos] at b
  apply small_congruent q
  refine (abs_sub _ _).trans ?_
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg v]

def fits (A : Finset (ZMod p)) (h : ℕ) (j : ZMod p) :=
  ∀ x ∈ A, |phase j x| ≤ 1/(16*(h:ℝ))
def multipliers (A : Finset (ZMod p)) (h : ℕ) :=
  univ.filter (fits A h)

theorem multiplier_count {a : V → ZMod p} {R : Set (V → ℤ)}
    {h : ℕ} (hp : 1 ≤ h) {Q : ℝ} (pos : 0 < Q)
    (cover : Cells (solutions R) Q (fine R h)) (rows : respects R a) :
    (p:ℝ)/Q ≤ ((multipliers (univ.image a) h).card:ℝ) := by
  obtain ⟨n,b,f,t⟩ := cover.partition
  let label (j : ZMod p) := f ⟨_,(primeChar j).solution rows⟩
  obtain ⟨k,hk⟩ := pigeon label
  let T := univ.filter fun j => label j=label k
  have e : T.card ≤ (multipliers (univ.image a) h).card := by
    apply card_le_card_of_injOn (fun j => j-k)
    · intro j hj
      obtain ⟨v,_,u,z⟩ := t ⟨_,(primeChar j).solution rows⟩ ⟨_,(primeChar k).solution rows⟩
        (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have l : (1:ℝ) ≤ h := by exact_mod_cast hp
      have p := close_multiplier (j:=j) (k:=k) (x:=a i) ((u i).trans
        (one_div_le_one_div_of_le (by norm_num) (by linarith))) (z i)
      rw [p];exact u i
    exact fun _ _ _ _ s => sub_left_injective s
  rw [ZMod.card] at hk
  rw [div_le_iff₀ pos]
  exact (show (p:ℝ) ≤ T.card*(n:ℝ) by exact_mod_cast hk).trans
    (mul_le_mul (Nat.cast_le.mpr e) b (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem phase_sum {h : ℕ} (hp : 1 ≤ h) {A : Finset (ZMod p)}
    {k : ZMod p} (s : fits A h k) (x : Fin h → A) :
    |∑ i, phase k (x i).val| ≤ 1/16 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) (fun i _ => s _ (x i).property)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have a : (0:ℝ) < h := by positivity
  exact le_of_eq (by field_simp)

theorem circle_phase_sum {h : ℕ} {A : Finset (ZMod p)}
    (k : ZMod p) (x : Fin h → A) :
    circle (∑ i, phase k (x i).val) = chi k (∑ i, (x i).val) := by
  rw [chi_sum]
  simp only [chi,circle,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem freiman {h : ℕ} (hp : 1 ≤ h) {A : Finset (ZMod p)}
    {k : ZMod p} (nz : k ≠ 0) (s : fits A h k) :
    let L := fun x : A => (k*x.val).valMinAbs
    Function.Injective L ∧ ∀ x y : Fin h → A,
      (∑ i, (x i).val = ∑ i, (y i).val) ↔ (∑ i, L (x i) = ∑ i, L (y i)) := by
  intro L
  refine ⟨?_,?_⟩
  · intro x y e
    apply Subtype.ext
    apply mul_left_cancel₀ nz
    simpa [L] using congrArg (fun i : ℤ => (i:ZMod p)) e
  intro x y
  constructor
  · intro e
    have c : circle (∑ i, phase k (x i).val) = circle (∑ i, phase k (y i).val) := by
      rw [circle_phase_sum,circle_phase_sum,e]
    have u := small_congruent c ((abs_sub _ _).trans (by
      linarith [phase_sum hp s x,phase_sum hp s y]))
    simp only [phase,← sum_div] at u
    have a := (div_left_inj' (show (p:ℝ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mp u
    unfold L
    exact_mod_cast a
  intro e
  apply mul_left_cancel₀ nz
  simpa [L,mul_sum] using congrArg (fun i : ℤ => (i:ZMod p)) e
end Duality

namespace Duality
open Geometry Module System Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]
def rectified (A : Finset (ZMod p)) (h : ℕ) :=
  ∃ k : ZMod p, k ≠ 0 ∧ fits A h k ∧
    let L := fun x : A => (k*x.val).valMinAbs
    Function.Injective L ∧ ∀ x y : Fin h → A,
      (∑ i, (x i).val = ∑ i, (y i).val) ↔ (∑ i, L (x i) = ∑ i, L (y i))

theorem prime_rectification (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R →
      ∀ (p : ℕ) [Fact p.Prime] (b : V → ZMod p), respects R b → ∀ h : ℕ, 1 ≤ h →
      let Q := cost C (nV V) (univ \ g.roots a.r (a.L V)).card (finrank ℝ (space R)) h
      let A := univ.image b
      (p:ℝ)/Q ≤ ((multipliers A h).card:ℝ) ∧ (1 < (p:ℝ)/Q → rectified A h) := by
  obtain ⟨N,C,cp,H⟩ := fine_cover a
  refine ⟨N,C,cp,?_⟩
  intro V E _ _ _ g hn sp s R inc sh p pp b hb h hh Q A
  have pos : 0 < Q := by unfold Q cost; positivity
  have z := multiplier_count hh pos (H V E g hn sp s R inc sh h hh) hb
  refine ⟨z,fun e => ?_⟩
  have t : 1 < (multipliers A h).card := by exact_mod_cast (e.trans_le z)
  by_cases k : ∃ j ∈ multipliers A h, j ≠ 0
  · obtain ⟨j,m,n⟩ := k
    have y := (mem_filter.mp m).2
    exact ⟨j,n,y,freiman hh n y⟩
  push Not at k
  exact (not_le.mpr t (card_le_one.mpr fun x hx y hy => (k _ hx).trans (k _ hy).symm)).elim
end Duality

end
end Green27.Repair
#print axioms Green27.Repair.Duality.multiplier_count
#print axioms Green27.Repair.Duality.freiman
#print axioms Green27.Repair.Duality.prime_rectification
end

/- Green27.FineGroup -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Universal
open Geometry Module Duality
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev rel (R : Set (V → ℤ)) := Submodule.span ℤ R
abbrev GroupOf (R : Set (V → ℤ)) := (V → ℤ) ⧸ rel R
def gen (R : Set (V → ℤ)) (i : V) : GroupOf R := (rel R).mkQ (pulse i 1)

theorem expand (R : Set (V → ℤ)) (w : V → ℤ) :
    ∑ i, w i • gen R i = (rel R).mkQ w := by
  simp only [gen,← map_smul,← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply,pulse,mul_ite]
theorem valid (R : Set (V → ℤ)) : respects R (gen R) := by
  intro w hw
  rw [expand,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span hw

def dot (v : V → ℝ) : (V → ℤ) →ₗ[ℤ] ℝ where
  toFun w := ∑ i, (w i:ℝ)*v i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

theorem dot_ker {R : Set (V → ℤ)} {v : V → ℝ} (h : v ∈ space R) :
    rel R ≤ (dot v).ker := Submodule.span_le.mpr (fun i hi => LinearMap.mem_ker.mpr (h i hi))

def evalGen (R : Set (V → ℤ)) : (GroupOf R →ₗ[ℤ] ℝ) →ₗ[ℝ] space R where
  toFun f := ⟨fun i => f (gen R i),by
    intro w hw
    have t := congrArg f (valid R w hw)
    simpa only [map_sum,map_zsmul,zsmul_eq_mul,map_zero] using t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bijective (R : Set (V → ℤ)) : Function.Bijective (evalGen R) := by
  constructor
  · intro f g h
    have u (i) : f (gen R i) = g (gen R i) := congrFun (congrArg Subtype.val h) i
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := (rel R).mkQ_surjective x
    rw [← expand]
    simp only [map_sum,map_zsmul,u]
  intro v
  refine ⟨(rel R).liftQ (dot v.val) (dot_ker v.property),?_⟩
  apply Subtype.ext
  funext i
  change (rel R).liftQ (dot v.val) (dot_ker v.property) ((rel R).mkQ _) = v.val i
  rw [Submodule.mkQ_apply,Submodule.liftQ_apply]
  simp [dot,pulse,ite_mul]

theorem torsion_kernel {M : Type} [AddCommGroup M] (f : M →ₗ[ℤ] ℝ) :
    Submodule.torsion ℤ M ≤ f.ker := by
  intro x h
  obtain ⟨r,e⟩ := (Submodule.mem_torsion_iff x).mp h
  rw [Submonoid.smul_def] at e
  have a := congrArg f e
  rw [map_zsmul,map_zero,zsmul_eq_mul] at a
  exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp a).resolve_left
    (by exact_mod_cast nonZeroDivisors.ne_zero r.property))
end Universal

namespace Universal
open Geometry Module Duality
variable {V : Type} [Fintype V] [DecidableEq V]
theorem real_rank (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    finrank ℝ (M →ₗ[ℤ] ℝ) = finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  letI : Module.IsTorsionFree ℤ (M ⧸ T) := Submodule.QuotientTorsion.instIsTorsionFree
  letI : Module.Finite ℤ (M ⧸ T) := Module.Finite.of_surjective _ T.mkQ_surjective
  letI : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  let L := LinearMap.lcomp ℝ ℝ T.mkQ
  have h : Function.Bijective L := by
    constructor
    · intro f g eq
      apply LinearMap.ext
      intro x
      obtain ⟨u,rfl⟩ := T.mkQ_surjective x
      exact DFunLike.congr_fun eq u
    intro f
    exact ⟨T.liftQ f (torsion_kernel f),by apply LinearMap.ext;intro x;rfl⟩
  let b := Module.finBasis ℤ (M ⧸ T)
  have e := ((b.constr (M':=ℝ) ℝ).trans (LinearEquiv.ofBijective L h)).finrank_eq
  rw [finrank_pi,Fintype.card_fin] at e
  exact e.symm.trans (finrank_quotient_eq_of_le_torsion (M':=T) le_rfl)

theorem rank_eq (R : Set (V → ℤ)) :
    finrank ℤ (GroupOf R) = finrank ℝ (space R) := by
  letI : Module.Finite ℤ (GroupOf R) := Module.Finite.of_surjective _ (rel R).mkQ_surjective
  exact (real_rank (GroupOf R)).symm.trans (LinearEquiv.ofBijective _ (bijective R)).finrank_eq

theorem torsion_constant {R : Set (V → ℤ)} {b c : TestChar (GroupOf R)}
    {v : V → ℝ} (hv : v ∈ space R)
    (eq : ∀ i, circle (v i) = b.val (gen R i) / c.val (gen R i))
    {x : GroupOf R} (hx : x ∈ Submodule.torsion ℤ (GroupOf R)) : b.val x/c.val x = 1 := by
  obtain ⟨w,rfl⟩ := (rel R).mkQ_surjective x
  let L := (rel R).liftQ (dot v) (dot_ker hv)
  have e := LinearMap.mem_ker.mp (torsion_kernel L hx)
  change ∑ i, (w i:ℝ)*v i = 0 at e
  rw [← expand,ratio_sum b c (gen R) v eq w,e,circle_zero]

theorem torsion_order {R : Set (V → ℤ)} {Q : ℝ}
    (cover : Cells (solutions R) Q (closeOn univ)) (p : short R) :
    let T := Submodule.torsion ℤ (GroupOf R)
    Finite T ∧ (Nat.card T:ℝ) ≤ 4*Q := by
  intro T
  obtain ⟨n,b,f,t⟩ := cover.partition
  let label (c : TestChar (GroupOf R)) := f ⟨_,c.solution (valid R)⟩
  have e : (T : Set (GroupOf R)).Finite ∧
      ((T : Set (GroupOf R)).ncard:ℝ) ≤ 4*Q := by
    apply extend_bound
    intro Y h
    refine le_trans (char_bound Y label ?_) (mul_le_mul_of_nonneg_left b (by norm_num))
    intro c d z x hx
    have w := t ⟨_,c.solution (valid R)⟩ ⟨_,d.solution (valid R)⟩ z
    have l := lift_exact p (c.solution (valid R)) (d.solution (valid R))
      (fun i => w _ (mem_univ i))
    rw [torsion_constant (R:=R) l.1 (fun i => argTurn_eq
      (by rw [norm_div,c.unit,d.unit,div_one])) (h hx)]
    norm_num
  exact ⟨Set.finite_coe_iff.mpr e.1,by
    change (Nat.card (↥(T : Set (GroupOf R))):ℝ) ≤ _
    rw [Nat.card_coe_set_eq];exact e.2⟩
end Universal

namespace Universal
open Geometry Module Duality
variable {V : Type} [Fintype V] [DecidableEq V]
open System
def Bound (a : Parameters) (C : ℝ) {E : Type} [Fintype E] (g : System V E) (R : Set (V → ℤ)) :=
  let q := (univ \ g.roots a.r (a.L V)).card
  let d := finrank ℝ (space R)
  let T := Submodule.torsion ℤ (GroupOf R)
  finrank ℤ (GroupOf R) = d ∧
    (d:ℝ) ≤ q+C*nV V^(1/2-a.σ) ∧ Finite T ∧
    Real.log (Nat.card T:ℝ) ≤ C*(Real.sqrt (nV V)+q) ∧
    ∀ h : ℕ, 1 ≤ h → ∃ n : ℕ, (n:ℝ) ≤ cost C (nV V) q d h ∧
      ∃ f : solutions R → Fin n, ∀ x y, f x=f y → fine R h x.val y.val

theorem fine_theorem (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (g : System V E), N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R → Bound a C g R := by
  obtain ⟨n,_,_,c,_,_,cp,A⟩ := repair_tree a
  obtain ⟨k,H⟩ := large_for (show 0 < a.Δ/8 by have := a.dp;positivity) 16
  let D := ((4/3:ℝ)^a.r)^2*3^a.r*a.B
  let C := max D (max c (Real.log 20001)) + 3
  have dc : D ≤ C := by unfold C;linarith [le_max_left D (max c (Real.log 20001))]
  have cc : c + 3 ≤ C := add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _
  have bc : Real.log 20001 ≤ C := by
    have r := (le_max_right c (Real.log 20001)).trans (le_max_right D _)
    unfold C;linarith
  have l : 3 ≤ C := by linarith
  refine ⟨max n k,C,l,?_⟩
  intro V E _ _ _ g hn sp s R inc p
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨big,P⟩ := H _ hn₂
  have m : 1 ≤ nV V := big.one
  have eps : nV V^(-a.Δ/8) ≤ 1/16 := by
    rw [nV,neg_div,Real.rpow_neg big.pos.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) P
  let q := (univ \ g.roots a.r (a.L V)).card
  have u := all_near (coarse inc (A V E g hn₁ sp).2.2.2 eps)
  have log : Real.log 4 + (c*Real.sqrt (nV V)+q*Real.log 20001) ≤
      C*(Real.sqrt (nV V)+q) := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      Real.one_le_sqrt.mpr m, mul_le_mul_of_nonneg_right cc (Real.sqrt_nonneg (nV V)),
      mul_le_mul_of_nonneg_left bc (Nat.cast_nonneg q (α:=ℝ))]
  have cap : 4*(Real.exp (c*Real.sqrt (nV V))*20001^q) ≤
      Real.exp (C*(Real.sqrt (nV V)+q)) := by
    have e := Real.exp_le_exp.mpr log
    rw [Real.exp_add,Real.exp_log (by norm_num),Real.exp_add,Real.exp_nat_mul,
      Real.exp_log (by norm_num)] at e
    exact e
  obtain ⟨ft,ord⟩ := torsion_order u p
  refine ⟨rank_eq R,(g.rank_estimate a sp big.pos _ (row_real inc)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right dc (Real.rpow_nonneg big.pos.le _))),ft,?_,?_⟩
  · apply (Real.log_le_iff_le_exp (by exact_mod_cast Nat.card_pos)).mpr
    exact ord.trans cap
  intro h hh
  apply Cells.partition
  apply (refine_lifts p u h hh).mono _ (fun _ _ => id)
  unfold cost
  refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
  · refine le_trans ?_ cap
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have he : (1:ℝ) ≤ h := by exact_mod_cast hh
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
end Universal

end
end Green27.Repair
#print axioms Green27.Repair.Universal.valid
#print axioms Green27.Repair.Universal.bijective
#print axioms Green27.Repair.Universal.torsion_kernel
#print axioms Green27.Repair.Universal.real_rank
#print axioms Green27.Repair.Universal.rank_eq
#print axioms Green27.Repair.Universal.torsion_constant
#print axioms Green27.Repair.Universal.torsion_order
#print axioms Green27.Repair.Universal.fine_theorem
end

/- Green27.RichPrune -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Labels index equations. Distinct labels may stand for the same equality. -/
def retained (edges : Finset E) (ends : E → Finset V) (S : Finset V) :=
  edges.filter fun e => ends e ⊆ S
def through (edges : Finset E) (ends : E → Finset V) (x : V) :=
  edges.filter fun e => x ∈ ends e

theorem delete (edges : Finset E) (ends : E → Finset V) (S : Finset V) (x : V) :
    (retained edges ends (S.erase x)).card +
      (through (retained edges ends S) ends x).card = (retained edges ends S).card := by
  have e : retained edges ends (S.erase x) =
      (retained edges ends S).filter fun i => x ∉ ends i := by
    ext i
    simp only [retained,mem_filter]
    constructor
    · rintro ⟨h,a⟩
      exact ⟨⟨h,fun j hj => (mem_erase.mp (a hj)).2⟩,fun t => (mem_erase.mp (a t)).1 rfl⟩
    rintro ⟨⟨h,a⟩,b⟩
    exact ⟨h,fun j hj => mem_erase.mpr ⟨fun e => b (e ▸ hj),a hj⟩⟩
  rw [e,add_comm]
  exact card_filter_add_card_filter_not (fun i => x ∈ ends i)

theorem prune (A : Finset V) (edges : Finset E) (ends : E → Finset V)
    (inside : ∀ e ∈ edges, ends e ⊆ A)
    (four : ∀ e ∈ edges, (ends e).card = 4)
    (linear : ∀ S ⊆ A, ∀ x ∈ S, (through (retained edges ends S) ends x).card ≤ 2*S.card)
    (δ : ℝ) (dp : 0 < δ) (small : δ ≤ 1) (ap : A.Nonempty)
    (dense : δ*A.card^2/2 ≤ (edges.card:ℝ)) :
    ∃ S ⊆ A, δ*A.card/4 ≤ (S.card:ℝ) ∧
      δ*A.card^2/4 ≤ ((retained edges ends S).card:ℝ) ∧
      ∀ x ∈ S, δ*A.card/4 ≤ ((through (retained edges ends S) ends x).card:ℝ) := by
  let t := δ*(A.card:ℝ)/4
  let cost (S : Finset V) := ((retained edges ends S).card:ℝ) - t*S.card
  obtain ⟨S,hs,maxi⟩ := exists_max_image A.powerset cost (powerset_nonempty _)
  have sub := mem_powerset.mp hs
  have n : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ap
  have tp : 0 < t := by unfold t;positivity
  have surv : δ*A.card^2/4 ≤ ((retained edges ends S).card:ℝ) := by
    have h := maxi A (mem_powerset.mpr Subset.rfl)
    have u : retained edges ends A = edges := filter_eq_self.mpr inside
    unfold cost at h
    rw [u] at h
    have c : 0 ≤ t*S.card := by positivity
    unfold t at h c
    linarith only [h,c,dense]
  have deg (x) (hx : x ∈ S) : t ≤ ((through (retained edges ends S) ends x).card:ℝ) := by
    have h := maxi (S.erase x) (mem_powerset.mpr ((erase_subset _ _).trans sub))
    have a : ((retained edges ends (S.erase x)).card:ℝ) +
        (through (retained edges ends S) ends x).card = (retained edges ends S).card := by
      exact_mod_cast delete edges ends S x
    have b : ((S.erase x).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hx
    unfold cost at h
    linarith only [h,a,congrArg (fun y : ℝ => t*y) b]
  let T := retained edges ends S
  have sum : 4*T.card ≤ S.card*(2*S.card) := by
    have e : ∑ x ∈ S, (through T ends x).card = ∑ i ∈ T, (ends i).card := by
      simp only [through,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun h => (mem_filter.mp hi).2 h)
    have k := sum_le_sum (s:=S) (fun x hx => linear S sub x hx)
    change (∑ x ∈ S, (through T ends x).card) ≤ _ at k
    have g : (∑ i ∈ T, (ends i).card) = ∑ _i ∈ T, 4 :=
      sum_congr rfl fun i hi => four i (mem_filter.mp hi).1
    rw [e,g,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm T.card] at k
    exact k
  have ss : 4*(T.card:ℝ) ≤ S.card*(2*(S.card:ℝ)) := by exact_mod_cast sum
  change δ*A.card^2/4 ≤ (T.card:ℝ) at surv
  refine ⟨S,sub,?_,surv,deg⟩
  have v : (δ*(A.card:ℝ))^2 ≤ δ*(A.card:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ δ*(A.card:ℝ)^2 by positivity)]
  by_contra! z
  nlinarith only [v,ss,surv,mul_self_lt_mul_self (Nat.cast_nonneg _ (α:=ℝ)) z]
end Selected

namespace Selected
variable {V E : Type} [DecidableEq V] [DecidableEq E]
theorem degree_bound (edges : Finset E) (ends : E → Finset V) (mate : E → V → V)
    (paired : ∀ e ∈ edges, ∀ x ∈ ends e, mate e x ∈ ends e)
    (twice : ∀ x y, ((through edges ends x).filter (fun e => mate e x = y)).card ≤ 2)
    (S : Finset V) (x : V) :
    (through (retained edges ends S) ends x).card ≤ 2*S.card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun e => mate e x)
  · intro e he
    obtain ⟨m,h⟩ := mem_filter.mp he
    obtain ⟨z,u⟩ := mem_filter.mp m
    exact u (paired e z x h)
  intro y _
  refine le_trans (card_le_card ?_) (twice x y)
  intro e he
  simp only [through,retained,mem_filter] at he ⊢
  tauto

variable {G : Type} [AddCommGroup G] [DecidableEq G]
def freq (A : Finset G) (v : G) := A.filter fun z => z-v ∈ A

theorem opposite_count (A : Finset G) (T : Finset E) (x u : G)
    (y w : E → G) (rows : ∀ e ∈ T, w e ∈ A ∧ y e ∈ A ∧ x+y e=u+w e)
    (twice : ∀ z, (T.filter fun e => y e = z).card ≤ 2) :
    T.card ≤ 2*(freq A (x-u)).card := by
  apply card_le_mul_card_image_of_maps_to (f:=w)
  · intro e he
    obtain ⟨a,b,c⟩ := rows e he
    exact mem_filter.mpr ⟨a,by rw [show w e-(x-u)=y e by linear_combination (norm:=abel) -c];exact b⟩
  intro z _
  refine le_trans (card_le_card ?_) (twice (z-(x-u)))
  intro e he
  obtain ⟨h,rfl⟩ := mem_filter.mp he
  have a := (rows e h).2.2
  exact mem_filter.mpr ⟨h,by linear_combination (norm:=abel) a⟩

theorem tail_count (A : Finset G) (bad : Finset E) (Z : Finset G)
    (x w v : E → G) (key : ∀ e ∈ bad, v e ∈ Z ∧ x e ∈ freq A (v e) ∧ w e ∈ freq A (v e))
    (two : ∀ d a b, (bad.filter fun e => v e=d ∧ x e=a ∧ w e=b).card ≤ 2) :
    bad.card ≤ 2*∑ d ∈ Z, (freq A d).card^2 := by
  have k : bad.filter (fun e => v e ∈ Z) = bad :=
    filter_eq_self.mpr (fun e he => (key e he).1)
  have t := sum_card_fiberwise_eq_card_filter bad Z v
  rw [k] at t
  rw [← t,mul_sum]
  apply sum_le_sum
  intro d _
  have a : (freq A d).card^2 = ((freq A d) ×ˢ (freq A d)).card := by rw [card_product,sq]
  rw [a]
  apply card_le_mul_card_image_of_maps_to (f:=fun e => (x e,w e))
  · intro e he
    obtain ⟨h,rfl⟩ := mem_filter.mp he
    exact mem_product.mpr (key e h).2
  rintro ⟨i,j⟩ _
  refine le_trans (card_le_card ?_) (two d i j)
  intro e he
  simp only [mem_filter,Prod.mk.injEq] at he ⊢
  tauto
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.prune
#print axioms Green27.Repair.Selected.degree_bound
#print axioms Green27.Repair.Selected.opposite_count
#print axioms Green27.Repair.Selected.tail_count
end

/- Green27.LayerBase -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
structure Admissible (c : I → K) : Prop where
  inj : Function.Injective c
  nonzero : ∀ i, c i ≠ 0
  sums : ∀ i j, c i + c j ≠ 0
  two : (2:K) ≠ 0

def basis (i : I) (j : I) : ℤ := if i=j then 1 else 0
def point (c : I → K) (p : I × K) : (I → ℤ) × K × K :=
  (basis p.1,p.2,c p.1*p.2^2)

theorem indices {i j k l : I} (h : basis i+basis j=basis k+basis l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have eq (u v : I) (b : basis u = basis v) : u=v := by
    by_contra n
    have t := congrFun b v
    simp [basis,n] at t
  by_cases a : i=k
  · subst k; exact .inl ⟨rfl,eq _ _ (add_left_cancel h)⟩
  by_cases b : i=l
  · subst l;rw [add_comm (basis k)] at h
    exact .inr ⟨rfl,eq _ _ (add_left_cancel h)⟩
  have t := congrFun h i
  simp [basis,Ne.symm a,Ne.symm b] at t
  split at t <;> omega

theorem index_diff {i j k l : I} (h : basis i-basis j=basis k-basis l) :
    (i=k ∧ j=l) ∨ (i=j ∧ k=l) := by
  rcases indices (show basis i+basis l=basis k+basis j by
    linear_combination (norm:=abel) h) with a|b
  · exact .inl ⟨a.1,a.2.symm⟩
  exact .inr ⟨b.1,b.2.symm⟩

theorem injective (c : I → K) : Function.Injective (point c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [point,Prod.mk.injEq] at h
  have t := congrFun h.1 i
  by_cases a : j=i
  · exact Prod.ext a.symm h.2.1
  simp [basis,a] at t

def flipX (a b x y : K) := 2*b*(x+y)/(a+b)-x
def flipY (a b x y : K) := x+y-flipX a b x y

theorem flip_sum (h : Admissible c) (i j : I) (x y : K) :
    point c (i,x)+point c (j,y) =
    point c (i,flipX (c i) (c j) x y) + point c (j,flipY (c i) (c j) x y) := by
  simp only [point,Prod.mk_add_mk,Prod.mk.injEq,flipY,flipX]
  exact ⟨trivial,by ring,by have := h.sums i j;field_simp;ring⟩

theorem flip_eq (h : Admissible c) (i j : I) (x y : K) :
    flipX (c i) (c j) x y = x ↔ c i*x = c j*y := by
  rw [flipX,sub_eq_iff_eq_add,div_eq_iff (h.sums i j)]
  constructor
  · intro t
    apply mul_left_cancel₀ h.two
    linear_combination -t
  intro t
  linear_combination -2*t

theorem roots (h : Admissible c) {i j : I} {x y u v : K}
    (eq : point c (i,x)+point c (j,y)=point c (i,u)+point c (j,v)) :
    (x=u ∧ y=v) ∨ (u=flipX (c i) (c j) x y ∧ v=flipY (c i) (c j) x y) := by
  simp only [point,Prod.mk_add_mk,Prod.mk.injEq] at eq
  obtain ⟨_,e,k⟩ := eq
  have q : (x-u)*((c i+c j)*(x+u)-2*c j*(x+y))=0 := by
    linear_combination k - c j*(y+v+x-u)*e
  rcases mul_eq_zero.mp q with t|t
  · have r := sub_eq_zero.mp t
    exact .inl ⟨r,by linear_combination e-r⟩
  have r : u=flipX (c i) (c j) x y := by
    rw [flipX,eq_sub_iff_add_eq,eq_div_iff (h.sums i j)]
    linear_combination t
  exact .inr ⟨r,by rw [flipY,← r]; linear_combination -e⟩

theorem within (h : Admissible c) {i j k : I} {x y u v : K}
    (eq : point c (i,x)+point c (i,y)=point c (j,u)+point c (k,v)) :
    ((i,x)=(j,u) ∧ (i,y)=(k,v)) ∨ ((i,x)=(k,v) ∧ (i,y)=(j,u)) := by
  have t := indices (i:=i) (j:=i) (k:=j) (l:=k) (congrArg Prod.fst eq)
  obtain ⟨rfl,rfl⟩ : i=j ∧ i=k := by tauto
  rcases roots h eq with a|⟨a,b⟩
  · simp [a.1,a.2]
  have f : flipX (c i) (c i) x y = y := by
    rw [flipX,sub_eq_iff_eq_add,div_eq_iff (h.sums i i)]
    ring
  simp [a,b,flipY,f]
end Layers

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
def set (c : I → K) := (univ : Finset (I × K)).image (point c)
theorem size (c : I → K) : (set c).card = Fintype.card I * Fintype.card K := by
  rw [set,card_image_of_injective _ (injective c),card_univ,Fintype.card_prod]
theorem mem (p : I × K) : point c p ∈ set c := mem_image_of_mem _ (mem_univ p)

theorem repeated_iff (h : Admissible c) (i j : I) (x y : K) :
    Additive.repeated (set c) (point c (i,x)) (point c (j,y)) ↔
      i ≠ j ∧ c i*x ≠ c j*y := by
  constructor
  · rintro ⟨_,a,ha,b,hb,_,eq,other⟩
    obtain ⟨⟨k,u⟩,_,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨l,v⟩,_,rfl⟩ := mem_image.mp hb
    have n : i ≠ j := by
      rintro rfl
      exact other ((within h eq).imp (fun z => ⟨congrArg _ z.1,congrArg _ z.2⟩)
        (fun z => ⟨congrArg _ z.1,congrArg _ z.2⟩))
    refine ⟨n,fun t => ?_⟩
    have f := (flip_eq h i j x y).mpr t
    have e (a b : K) (w : point c (i,x)+point c (j,y)=point c (i,a)+point c (j,b)) :
        x=a ∧ y=b := by
      rcases roots h w with z|⟨z,r⟩
      · exact z
      simp [z,r,flipY,f]
    rcases indices (i:=i) (j:=j) (k:=k) (l:=l) (congrArg Prod.fst eq) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := e _ _ eq
      exact other (.inl ⟨rfl,rfl⟩)
    rw [add_comm (point c (j,u))] at eq
    obtain ⟨rfl,rfl⟩ := e _ _ eq
    exact other (.inr ⟨rfl,rfl⟩)
  rintro ⟨n,t⟩
  have cross (a b : K) : point c (i,a) ≠ point c (j,b) :=
    fun e => n (congrArg Prod.fst (injective c e))
  refine ⟨cross x y,_,mem _,_,mem _,cross _ _,flip_sum h _ _ _ _,?_⟩
  rintro (⟨e,_⟩|⟨e,_⟩)
  · exact t ((flip_eq h _ _ _ _).mp (congrArg Prod.snd (injective c e.symm)))
  exact cross _ _ e

theorem partners (h : Admissible c) (i : I) (x : K) :
    ((set c).filter (Additive.repeated (set c) (point c (i,x)))).card =
      (Fintype.card I-1)*(Fintype.card K-1) := by
  let T := (univ : Finset (I × K)).filter fun z => i ≠ z.1 ∧ c i*x ≠ c z.1*z.2
  have m : (set c).filter (Additive.repeated (set c) (point c (i,x))) = T.image (point c) := by
    ext w
    simp only [T,set,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨j,y⟩,rfl⟩,b⟩
      exact ⟨(j,y),(repeated_iff h i j x y).mp b,rfl⟩
    rintro ⟨⟨j,y⟩,b,rfl⟩
    exact ⟨⟨(j,y),rfl⟩,(repeated_iff h i j x y).mpr b⟩
  rw [m,card_image_of_injective _ (injective c)]
  let J := (univ : Finset I).erase i
  have e (j : I) (hj : j ∈ J) :
      (T.filter fun p => p.1=j).card = Fintype.card K-1 := by
    let r := c i*x/c j
    have n := (mem_erase.mp hj).1.symm
    have u : T.filter (fun p => p.1=j) =
        ((univ : Finset K).erase r).image (fun y => (j,y)) := by
      ext ⟨k,y⟩
      by_cases z : k=j
      · subst k
        have b : y ≠ r ↔ c i*x ≠ c j*y := by
          unfold r
          rw [ne_comm (a:=y),Ne,div_eq_iff (h.nonzero j),mul_comm y]
        simp [T,n,b]
      simp [T,z,Ne.symm z]
    rw [u,card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),
      card_erase_of_mem (mem_univ _),card_univ]
  have u := sum_card_fiberwise_eq_card_filter T J Prod.fst
  rw [filter_eq_self.mpr (by
    intro z hz; exact mem_erase.mpr ⟨(mem_filter.mp hz).2.1.symm,mem_univ _⟩)] at u
  rw [← u,sum_congr rfl e,sum_const,smul_eq_mul]
  simp [J]
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Layers.injective
#print axioms Green27.Repair.Layers.flip_sum
#print axioms Green27.Repair.Layers.roots
#print axioms Green27.Repair.Layers.within
#print axioms Green27.Repair.Layers.repeated_iff
#print axioms Green27.Repair.Layers.partners
end

/- Green27.LayerDiff -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
def pairs (c : I → K) (d : (I → ℤ) × K × K) :=
  (univ : Finset ((I × K) × (I × K))).filter fun p => point c p.1 - point c p.2 = d

theorem pairs_card (c : I → K) (d) :
    (pairs c d).card = (Selected.freq (set c) d).card := by
  apply card_bij (fun p _ => point c p.1)
  · intro p hp
    have e := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem _,by rw [← e,sub_sub_cancel];exact mem _⟩
  · intro a ha b hb h
    apply Prod.ext (injective c h)
    have z := ((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
    rw [h] at z
    exact injective c (by linear_combination (norm:=abel) -z)
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp a
  obtain ⟨q,_,e⟩ := mem_image.mp b
  exact ⟨(p,q),mem_filter.mpr ⟨mem_univ _,by change point c p-point c q = d;rw [e,sub_sub_cancel]⟩,rfl⟩

theorem zero_index {i j : I} (h : basis i-basis j=0) : i=j := by
  by_contra n
  have e := congrFun (sub_eq_zero.mp h) j
  simp [basis,n] at e

theorem same_difference (h : Admissible c) {i : I} {x y u v : K} (n : x ≠ y)
    (e : point c (i,x)-point c (i,y)=point c (i,u)-point c (i,v)) : x=u ∧ y=v := by
  have k : point c (i,x)+point c (i,v)=point c (i,u)+point c (i,y) := by
    linear_combination (norm:=abel) e
  rcases within h k with ⟨a,b⟩|⟨a,_⟩
  · exact ⟨congrArg Prod.snd a,congrArg Prod.snd b.symm⟩
  exact (n (congrArg Prod.snd a)).elim

theorem cross_difference (h : Admissible c) {i j : I} (ne : i ≠ j) {x y u v : K}
    (e : point c (i,x)-point c (j,y)=point c (i,u)-point c (j,v)) :
    (x=u ∧ y=v) ∨
    (u = 2*c j*(y-x)/(c i-c j)-x ∧ v = 2*c j*(y-x)/(c i-c j)-x+y-x) := by
  simp only [point,Prod.mk_sub_mk,Prod.mk.injEq] at e
  obtain ⟨_,e,t⟩ := e
  have z : (x-u)*((c i-c j)*(x+u)-2*c j*(y-x))=0 := by
    linear_combination t - c j*(y+v-x+u)*e
  rcases mul_eq_zero.mp z with a|a
  · have b := sub_eq_zero.mp a
    exact .inl ⟨b,by linear_combination b-e⟩
  have b : u = 2*c j*(y-x)/(c i-c j)-x := by
    rw [eq_sub_iff_add_eq,eq_div_iff (sub_ne_zero.mpr (h.inj.ne ne))]
    linear_combination a
  exact .inr ⟨b,by rw [← b];linear_combination e⟩
end Layers

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
theorem differences (h : Admissible c) (d : 2 ≤ Fintype.card I) :
    Additive.differences (set c) (Fintype.card I) := by
  intro z nz
  change (Selected.freq (set c) z).card ≤ _
  rw [← pairs_card]
  by_cases t : z.1 = 0
  · have k (p : (I × K) × (I × K)) (hp : p ∈ pairs c z) : p.1.1=p.2.1 :=
      zero_index ((congrArg Prod.fst (mem_filter.mp hp).2).trans t)
    rw [← card_univ]
    apply card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
    rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ a ⟨⟨l,u⟩,⟨m,v⟩⟩ b e
    obtain rfl : i=l := e
    obtain rfl : i=j := k _ a
    obtain rfl : i=m := k _ b
    have n : x ≠ y := by
      rintro rfl
      exact nz (((mem_filter.mp a).2).symm.trans (sub_self _))
    obtain ⟨rfl,rfl⟩ := same_difference h n (((mem_filter.mp a).2).trans (mem_filter.mp b).2.symm)
    rfl
  rcases (pairs c z).eq_empty_or_nonempty with e|⟨⟨⟨i,x⟩,⟨j,y⟩⟩,a⟩
  · simp [e]
  have r : point c (i,x)-point c (j,y)=z := (mem_filter.mp a).2
  have ne : i ≠ j := by
    rintro rfl
    exact t (by rw [← r];change basis i-basis i=0;abel)
  let w := 2*c j*(y-x)/(c i-c j)-x
  refine le_trans (card_le_card (t:={((i,x),(j,y)),((i,w),(j,w+y-x))}) ?_) (card_le_two.trans d)
  rintro ⟨⟨l,u⟩,⟨m,v⟩⟩ b
  have eq : point c (i,x)-point c (j,y) = point c (l,u)-point c (m,v) :=
    r.trans (mem_filter.mp b).2.symm
  have idx := index_diff (i:=i) (j:=j) (k:=l) (l:=m) (congrArg Prod.fst eq)
  obtain ⟨rfl,rfl⟩ := idx.resolve_right (fun a => ne a.1)
  rcases cross_difference h ne eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_singleton_self _)

theorem attained (h : Admissible c) (d : 2 ≤ Fintype.card I) :
    ∃ v, v ≠ 0 ∧ (Selected.freq (set c) v).card = Fintype.card I := by
  let v : (I → ℤ) × K × K := (0,1,0)
  have n : v ≠ 0 := fun e => one_ne_zero (congrArg (fun p : (I → ℤ) × K × K => p.2.1) e)
  refine ⟨v,n,le_antisymm (differences h d v n) ?_⟩
  rw [← pairs_card,← card_univ]
  let f (i : I) := ((i,(1:K)/2),(i,-((1:K)/2)))
  apply card_le_card_of_injOn f
  · intro i _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [f,point,Prod.mk_sub_mk,v,Prod.mk.injEq,sub_self,neg_sq]
    have := h.two
    exact ⟨trivial,by field_simp;ring,trivial⟩
  exact fun i _ j _ e => congrArg (fun p : (I × K) × (I × K) => p.1.1) e
end Layers

namespace Layers
variable {Q d : ℕ} [Fact Q.Prime]
def coeff (Q d : ℕ) (i : Fin d) : ZMod Q := ↑(i.val+1)
theorem coefficients (big : 5 ≤ Q) (small : d ≤ (Q-1)/2) :
    Admissible (coeff Q d) := by
  have k (n : ℕ) (p : 0 < n) (a : n < Q) : (n : ZMod Q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt p a)
  constructor
  · intro i j e
    have m := congrArg ZMod.val e
    rw [coeff,coeff,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at m
    omega
  · intro i;exact k _ (by omega) (by omega)
  · intro i j;rw [coeff,coeff,← Nat.cast_add]
    exact k _ (by omega) (by omega)
  simpa using k 2 (by omega) (by omega)

theorem prime_layers (big : 5 ≤ Q) (lo : 2 ≤ d) (hi : d ≤ (Q-1)/2) :
    let c := coeff Q d
    let A := set c
    A.card = d*Q ∧ Additive.differences A d ∧
    (∃ v, v ≠ 0 ∧ (Selected.freq A v).card = d) ∧
    (∀ a ∈ A, (A.filter (Additive.repeated A a)).card = (d-1)*(Q-1)) ∧
    (∀ a ∈ A, ∀ u ∈ A, ∀ v ∈ A, a+a=u+v → a=u ∧ a=v) := by
  intro c A
  have h : Admissible c := coefficients big hi
  have k : 2 ≤ Fintype.card (Fin d) := by simpa
  refine ⟨by simp [A,size,ZMod.card],by simpa [A] using differences h k,
    by simpa [A] using attained h k,?_,?_⟩
  · intro a ha
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
    simpa [A,ZMod.card] using partners h i x
  intro a ha u hu v hv eq
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j,y⟩,_,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨k,z⟩,_,rfl⟩ := mem_image.mp hv
  rcases within h eq with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨congrArg _ a,congrArg _ b⟩
  exact ⟨congrArg _ b,congrArg _ a⟩
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Layers.pairs_card
#print axioms Green27.Repair.Layers.same_difference
#print axioms Green27.Repair.Layers.cross_difference
#print axioms Green27.Repair.Layers.differences
#print axioms Green27.Repair.Layers.attained
#print axioms Green27.Repair.Layers.coefficients
#print axioms Green27.Repair.Layers.prime_layers
end

/- Green27.LayerDeficit -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def fiber (A : Finset G) (s : G) := A.offDiag.filter fun p => p.1+p.2=s

theorem fiber_pair {A : Finset G} {x y s : G} (h : (x,y) ∈ fiber A s) :
    {(x,y),(y,x)} ⊆ fiber A s := by
  have t := h
  simp only [fiber,mem_filter,mem_offDiag] at t
  have k : (y,x) ∈ fiber A s :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨t.1.2.1,t.1.1,Ne.symm t.1.2.2⟩,(add_comm y x).trans t.2⟩
  exact insert_subset h (singleton_subset_iff.mpr k)

theorem pair_card {A : Finset G} {x y s : G} (h : (x,y) ∈ fiber A s) :
    ({(x,y),(y,x)} : Finset _).card = 2 := by
  apply card_pair
  exact fun e => (mem_offDiag.mp (mem_filter.mp h).1).2.2 (congrArg Prod.fst e)

theorem fiber_cases {A : Finset G} {x y s : G} (h : (x,y) ∈ fiber A s) :
    (if repeated A x y then 4 else 2) ≤ (fiber A s).card ∧
      (¬repeated A x y → (fiber A s).card = 2) := by
  have nh := (mem_offDiag.mp (mem_filter.mp h).1).2.2
  have xy : x+y=s := (mem_filter.mp h).2
  split
  · rename_i r
    refine ⟨?_,fun n => (n r).elim⟩
    obtain ⟨_,u,hu,v,hv,ne,e,t⟩ := r
    have k : (u,v) ∈ fiber A s := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hu,hv,ne⟩,e.symm.trans xy⟩
    have dis : Disjoint ({(x,y),(y,x)} : Finset _) {(u,v),(v,u)} := by
      rw [disjoint_left]
      intro z a b
      simp only [mem_insert,mem_singleton] at a b
      rcases a with rfl|rfl <;> simp only [Prod.mk.injEq] at b <;> tauto
    have ub := card_le_card (union_subset (fiber_pair h) (fiber_pair k))
    rw [card_union_of_disjoint dis,pair_card h,pair_card k] at ub
    exact ub
  rename_i r
  have b : fiber A s ⊆ {(x,y),(y,x)} := by
    rintro ⟨u,v⟩ f
    obtain ⟨m,e⟩ := mem_filter.mp f
    obtain ⟨a,b,n⟩ := mem_offDiag.mp m
    by_contra z
    apply r
    refine ⟨nh,u,a,v,b,n,xy.trans e.symm,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp at z
  have e := Subset.antisymm b (fiber_pair h)
  rw [e,pair_card h]
  simp

theorem deficit_identity (A : Finset G) (f : ∀ s, (fiber A s).card ≤ 4)
    (k : ℕ) (partners : ∀ x ∈ A, (A.filter (repeated A x)).card = k) :
    4 * (A.card.choose 2 - (restricted A).card) = A.card*k := by
  let rep (p : G × G) := if repeated A p.1 p.2 then 1 else (0:ℕ)
  have total : ∑ p ∈ A.offDiag, rep p = A.card*k := by
    rw [← sum_fiberwise_of_maps_to (s:=A.offDiag) (t:=A) (g:=Prod.fst)
      (fun _ m => (mem_offDiag.mp m).1) rep]
    have e (x) (a : x ∈ A) : ∑ p ∈ A.offDiag with p.1=x, rep p = k := by
      rw [← partners x a]
      change (∑ p ∈ A.offDiag with p.1=x, if repeated A p.1 p.2 then 1 else 0) = _
      rw [← card_filter]
      apply card_bij (fun p _ => p.2)
      · intro p hp
        obtain ⟨t,z⟩ := mem_filter.mp hp
        obtain ⟨m,rfl⟩ := mem_filter.mp t
        exact mem_filter.mpr ⟨(mem_offDiag.mp m).2.1,z⟩
      · intro p hp q hq v
        exact Prod.ext (((mem_filter.mp (mem_filter.mp hp).1).2).trans
          (mem_filter.mp (mem_filter.mp hq).1).2.symm) v
      intro y hy
      obtain ⟨b,u⟩ := mem_filter.mp hy
      exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,u.1⟩,rfl⟩,u⟩,rfl⟩
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
  have localSum (s) (hs : s ∈ restricted A) :
      2*(fiber A s).card = 4 + ∑ p ∈ fiber A s, rep p := by
    obtain ⟨⟨x,y⟩,m,a⟩ := mem_image.mp hs
    have z := fiber_cases (show (x,y) ∈ fiber A s from mem_filter.mpr ⟨m,a⟩)
    by_cases k : (fiber A s).card = 2
    · have t (p) (hp : p ∈ fiber A s) : rep p = 0 := by
        have l := (fiber_cases (x:=p.1) (y:=p.2) hp).1
        unfold rep
        split <;> split_ifs at l <;> omega
      rw [sum_congr rfl t,sum_const_zero,k]
      norm_num
    have h (p) (hp : p ∈ fiber A s) : rep p = 1 := by
      exact if_pos (Classical.byContradiction fun r => k ((fiber_cases (x:=p.1) (y:=p.2) hp).2 r))
    have j := f s
    rw [sum_congr rfl h,sum_const,smul_eq_mul]
    have u := z.1
    have v := z.2
    split_ifs at u <;> rename_i r
    · omega
    exact (k (v r)).elim
  have M (p) (hp : p ∈ A.offDiag) : p.1+p.2 ∈ restricted A := mem_image_of_mem _ hp
  have t := sum_congr (s₁:=restricted A) rfl localSum
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold fiber at t
  have a := sum_card_fiberwise_eq_card_filter A.offDiag (restricted A) (fun p => p.1+p.2)
  rw [filter_eq_self.mpr M] at a
  rw [a,sum_fiberwise_of_maps_to M rep,total,offDiag_card] at t
  have v := Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  rw [Nat.choose_two_right]
  rw [Nat.mul_sub A.card A.card 1,Nat.mul_one] at v ⊢
  omega
end Selected

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
theorem at_most_four (h : Admissible c) (s) :
    (Selected.fiber (set c) s).card ≤ 4 := by
  rcases (Selected.fiber (set c) s).eq_empty_or_nonempty with t|⟨⟨x,y⟩,t⟩
  · simp [t]
  obtain ⟨m,rfl⟩ := mem_filter.mp t
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp m
  obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hy
  let pairset (u v : K) := ({(point c (i,u),point c (j,v)),
    (point c (j,v),point c (i,u))} : Finset _)
  let P := pairset a b
  let Q := pairset (flipX (c i) (c j) a b) (flipY (c i) (c j) a b)
  refine le_trans (card_le_card (t:=P ∪ Q) ?_)
    ((card_union_le P Q).trans (Nat.add_le_add card_le_two card_le_two))
  rintro ⟨u,v⟩ r
  obtain ⟨p,e⟩ := mem_filter.mp r
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp p
  obtain ⟨⟨k,d⟩,_,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨l,f⟩,_,rfl⟩ := mem_image.mp hv
  change point c (k,d)+point c (l,f) = point c (i,a)+point c (j,b) at e
  rcases indices (i:=i) (j:=j) (k:=k) (l:=l) (congrArg Prod.fst e.symm) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases roots h e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_insert_self _ _)
    exact mem_union_right _ (mem_insert_self _ _)
  rw [add_comm (point c (j,d))] at e
  rcases roots h e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))

theorem deficit (h : Admissible c) :
    4*((set c).card.choose 2 - (Additive.restricted (set c)).card) =
      Fintype.card I * (Fintype.card I-1)* Fintype.card K * (Fintype.card K-1) := by
  have e (a) (ha : a ∈ set c) : ((set c).filter (Additive.repeated (set c) a)).card =
      (Fintype.card I-1)*(Fintype.card K-1) := by
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
    exact partners h i x
  rw [Selected.deficit_identity _ (at_most_four h) _ e,size]
  ring

theorem prime_deficit {Q d : ℕ} [Fact Q.Prime] (big : 5 ≤ Q) (small : d ≤ (Q-1)/2) :
    let A := set (coeff Q d)
    A.card.choose 2 - (Additive.restricted A).card = d*(d-1)*Q*(Q-1)/4 := by
  intro A
  have e := deficit (coefficients big small)
  simp only [Fintype.card_fin,ZMod.card] at e
  unfold A
  omega
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Selected.fiber_cases
#print axioms Green27.Repair.Selected.deficit_identity
#print axioms Green27.Repair.Layers.at_most_four
#print axioms Green27.Repair.Layers.prime_deficit
end

/- Green27.RichChoose -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
def orient (p : G × G) : G × G :=
  Classical.choose (show ∃ q, q=p ∨ q=p.swap from ⟨p,Or.inl rfl⟩)
theorem orient_cases (p : G × G) : orient p=p ∨ orient p=p.swap :=
  Classical.choose_spec (show ∃ q, q=p ∨ q=p.swap from ⟨p,Or.inl rfl⟩)
theorem orient_swap (p : G × G) : orient p.swap=orient p := by
  have h : (fun q => q=p.swap ∨ q=p.swap.swap) = (fun q => q=p ∨ q=p.swap) := by
    funext q
    simp only [Prod.swap_swap,or_comm]
  unfold orient
  congr
theorem orient_fixed (p : G × G) : orient (orient p) = orient p := by
  rcases orient_cases p with e|e
  · exact congrArg orient e
  rw [e,orient_swap,e]
def sides (A : Finset G) := A.offDiag.image orient
def output (p : G × G) := p.1+p.2
def batch (A : Finset G) (z : G) := (sides A).filter fun p => output p=z
def chosen (A : Finset G) := (sides A).filter fun p => 2 ≤ (batch A (output p)).card

theorem in_side {p : G × G} {A : Finset G} (h : p ∈ sides A) :
    p ∈ A.offDiag ∧ orient p=p := by
  obtain ⟨q,m,rfl⟩ := mem_image.mp h
  refine ⟨?_,orient_fixed _⟩
  rcases orient_cases q with e|e
  · rwa [e]
  rw [e,mem_offDiag]
  obtain ⟨a,b,c⟩ := mem_offDiag.mp m
  exact ⟨b,a,c.symm⟩

theorem sum_of_side (p : G × G) : output (orient p) = output p := by
  rcases orient_cases p with e|e
  · rw [e]
  rw [e]; exact add_comm _ _

theorem side_count (A : Finset G) : (sides A).card = A.card.choose 2 := by
  have f (p) (h : p ∈ sides A) :
      (A.offDiag.filter fun i => orient i=p).card = 2 := by
    obtain ⟨a,b⟩ := in_side h
    obtain ⟨l,r,n⟩ := mem_offDiag.mp a
    have k : A.offDiag.filter (fun i => orient i=p) = {p,p.swap} := by
      ext i
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,rfl⟩
        rcases orient_cases i with e|e
        · exact Or.inl e.symm
        exact Or.inr (by rw [e,Prod.swap_swap])
      rintro (rfl|rfl)
      · exact ⟨a,b⟩
      exact ⟨mem_offDiag.mpr ⟨r,l,n.symm⟩,(orient_swap _).trans b⟩
    rw [k,card_pair (fun e => n (congrArg Prod.fst e))]
  have z := sum_card_fiberwise_eq_card_filter A.offDiag (sides A) orient
  rw [sum_congr rfl f,sum_const,smul_eq_mul,filter_eq_self.mpr (fun i (hi : i ∈ A.offDiag) =>
    (show orient i ∈ sides A from mem_image_of_mem orient hi)),offDiag_card] at z
  rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one];omega

theorem chosen_count (A : Finset G) :
    A.card.choose 2 ≤ (chosen A).card + (restricted A).card := by
  let S := sides A
  let f p := 2 ≤ (batch A (output p)).card
  have z : (S.filter fun p => ¬f p).card ≤ (restricted A).card := by
    apply card_le_card_of_injOn output
    · intro p hp
      exact mem_image_of_mem _ (in_side (mem_filter.mp hp).1).1
    intro p hp q hq eq
    have u : (batch A (output p)).card ≤ 1 := by
      have k := (mem_filter.mp hp).2
      unfold f at k;omega
    exact card_le_one.mp u p (mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩)
      q (mem_filter.mpr ⟨(mem_filter.mp hq).1,eq.symm⟩)
  rw [← side_count,← card_filter_add_card_filter_not (s:=sides A) f]
  exact Nat.add_le_add_left z _

theorem repeated_chosen {A : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ A)
    (r : repeated A x y) : orient (x,y) ∈ chosen A := by
  obtain ⟨n,u,a,v,b,m,e,t⟩ := r
  have p : orient (x,y) ∈ sides A := mem_image_of_mem _ (mem_offDiag.mpr ⟨hx,hy,n⟩)
  have q : orient (u,v) ∈ sides A := mem_image_of_mem _ (mem_offDiag.mpr ⟨a,b,m⟩)
  refine mem_filter.mpr ⟨p,?_⟩
  by_contra! z
  have l := card_le_one.mp (show (batch A (output (orient (x,y)))).card ≤ 1 by omega)
    _ (mem_filter.mpr ⟨p,rfl⟩) _ (mem_filter.mpr ⟨q,by rw [sum_of_side,sum_of_side];exact e.symm⟩)
  apply t
  rcases orient_cases (x,y) with a|a <;> rcases orient_cases (u,v) with b|b <;>
    rw [a,b] at l <;> simp only [Prod.swap_prod_mk,Prod.mk.injEq] at l <;> tauto
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
theorem rotate_set {X : Type} (S : Finset X) (h : 2 ≤ S.card) :
    ∃ f : Equiv.Perm S, ∀ i, f i ≠ i := by
  let n := Fintype.card S
  have hn : 2 ≤ n := by simpa [n] using h
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 < n) := ⟨by omega⟩
  let e : S ≃ Fin n := Fintype.equivFin S
  refine ⟨(e.trans (Equiv.addRight 1)).trans e.symm,?_⟩
  intro i k
  have t : e i + 1 = e i := by simpa using congrArg e k
  have z : (1 : Fin n) = 0 := add_left_cancel (t.trans (add_zero _).symm)
  have b := congrArg Fin.val z
  simp [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n)] at b

theorem successors (A : Finset G) :
    ∃ f : (G × G) → (G × G), Set.InjOn f (chosen A) ∧
      ∀ p ∈ chosen A, f p ∈ sides A ∧ output (f p) = output p ∧ f p ≠ p := by
  choose F u using fun z (hz : 2 ≤ (batch A z).card) => rotate_set (batch A z) hz
  let k (p : G × G) (hp : p ∈ chosen A) : batch A (output p) :=
    ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩⟩
  let f (p : G × G) := if hp : p ∈ chosen A then
      (F (output p) (mem_filter.mp hp).2 (k p hp)).val else p
  have v (p) (hp : p ∈ chosen A) : f p ∈ sides A ∧ output (f p) = output p ∧ f p ≠ p := by
    unfold f
    rw [dif_pos hp]
    have a := mem_filter.mp (F (output p) (mem_filter.mp hp).2 (k p hp)).property
    exact ⟨a.1,a.2,fun e => u _ _ _ (Subtype.ext e)⟩
  refine ⟨f,?_,v⟩
  intro i hi j hj eq
  have e : output i = output j := by rw [← (v i hi).2.1,eq,(v j hj).2.1]
  have localInj (z : G) (h : 2 ≤ (batch A z).card) (a b : G × G)
      (ha : a ∈ batch A z) (hb : b ∈ batch A z)
      (w : (F z h ⟨a,ha⟩).val=(F z h ⟨b,hb⟩).val) : a=b :=
    congrArg Subtype.val ((F z h).injective (Subtype.ext w))
  have t (p) (hp : p ∈ chosen A) (z) (h : output p=z) (l : 2 ≤ (batch A z).card)
      (a : p ∈ batch A z) : f p = (F z l ⟨p,a⟩).val := by
    subst z
    rw [show f p = _ from dif_pos hp]
  have ij : i ∈ batch A (output j) := mem_filter.mpr
      ⟨(mem_filter.mp hi).1,e⟩
  have l := (mem_filter.mp hj).2
  exact localInj (output j) l i j ij (k j hj).property
    ((t i hi _ e l ij).symm.trans (eq.trans (t j hj _ rfl l (k j hj).property)))
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.side_count
#print axioms Green27.Repair.Selected.chosen_count
#print axioms Green27.Repair.Selected.repeated_chosen
#print axioms Green27.Repair.Selected.rotate_set
#print axioms Green27.Repair.Selected.successors
end

/- Green27.RichFrame -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
structure Frame (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  star : V → Finset E
  y : V → E → V
  u : V → E → V
  v : V → E → V
  distinct : ∀ x, ∀ e ∈ star x,
    x ≠ y x e ∧ x ≠ u x e ∧ x ≠ v x e ∧ y x e ≠ u x e ∧ y x e ≠ v x e ∧ u x e ≠ v x e
  mirror : ∀ x, ∀ e ∈ star x, e ∈ star (y x e) ∧ y (y x e) e=x ∧
    u (y x e) e = u x e ∧ v (y x e) e = v x e
  across : ∀ x, ∀ e ∈ star x, e ∈ star (u x e) ∧ y (u x e) e=v x e
  arity : ∀ e, (univ.filter fun x => e ∈ star x).card ≤ 4
  twice : ∀ x z, ((star x).filter fun e => y x e=z).card ≤ 2
end Selected
namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)

def prob (x : V) (e : E) : ℝ := if e ∈ f.star x then 1/(f.star x).card else 0
theorem sum_prob (x : V) : ∑ e, f.prob x e = if (f.star x).Nonempty then 1 else 0 := by
  simp only [prob,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  split
  · rename_i h
    exact mul_one_div_cancel (by exact_mod_cast (card_pos.mpr h).ne')
  rename_i h
  simp [not_nonempty_iff_eq_empty.mp h]

def sys : System V E where
  y := f.y
  u := f.u
  v := f.v
  p := f.prob
  nonneg := by intro x e;unfold prob;split <;> positivity
  bound := by intro x;rw [sum_prob];split <;> norm_num
  distinct := fun x e n => f.distinct x e (by by_contra k;exact n (if_neg k))

def minimum (L : ℝ) := ∀ x, L ≤ ((f.star x).card:ℝ)
def bounded (R : ℕ) := ∀ x z, ((f.star x).filter (fun e => f.u x e=z ∨ f.v x e=z)).card ≤ 2*R

theorem no_loss {L : ℝ} (p : 0 < L) (h : f.minimum L) (x) : f.sys.loss x=0 := by
  have n : (f.star x).Nonempty := card_pos.mp (by exact_mod_cast (p.trans_le (h x)))
  change 1-∑ e, f.prob x e*1=0
  simp only [mul_one,sum_prob,if_pos n,sub_self]

theorem degree_cap (x) : (f.star x).card ≤ 2*Fintype.card V := by
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f.y x) (fun _ _ => mem_univ _) 2 (fun z _ => f.twice x z)

theorem prob_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) (x e) : f.prob x e ≤ 1/L := by
  unfold prob
  split
  · exact one_div_le_one_div_of_le p (h x)
  positivity

theorem event {L : ℝ} (p : 0 < L) (h : f.minimum L)
    (x : V) (P : E → Prop) [DecidablePred P] (F : E → ℝ)
    (e : ∀ j ∈ f.star x, F j ≤ if P j then 1 else 0) :
    (f.sys.draw x).E F ≤ ((f.star x).filter P).card * (1/L) := by
  rw [draw_eq,← nsmul_eq_mul,← sum_const, sum_filter]
  change ∑ j, f.prob x j*F j ≤ _
  rw [← sum_subset (subset_univ (f.star x)) (f:=fun j => f.prob x j*F j)
    (fun j _ n => by simp [prob,n])]
  apply sum_le_sum
  intro j hj
  have t := mul_le_mul_of_nonneg_left (e j hj) (show 0 ≤ f.prob x j from f.sys.nonneg _ _)
  split_ifs at t ⊢
  · rw [mul_one] at t
    exact t.trans (f.prob_cap p h x j)
  simpa using t
end Frame
end Selected

namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)
theorem total {L : ℝ} (p : 0 < L) (h : f.minimum L)
    (T : Finset E) (F : V → E → ℝ)
    (e : ∀ x j, j ∈ f.star x → F x j ≤ if j ∈ T then 1 else 0) :
    (∑ x, (f.sys.draw x).E (F x)) ≤ 4*(T.card:ℝ)*(1/L) := by
  have q (x) := f.event p h x (fun j => j ∈ T) (F x) (fun j m => e x j m)
  refine (sum_le_sum (s:=univ) (fun x _ => q x)).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have r (x) : (f.star x).filter (fun j => j ∈ T) = T.filter (fun j => j ∈ f.star x) := by
    ext; simp [and_comm]
  simp_rw [r,card_filter]
  rw [sum_comm]
  have t := sum_le_sum (s:=T) (fun j _ => f.arity j)
  rw [sum_const,smul_eq_mul,mul_comm] at t
  simp only [card_filter] at t
  exact_mod_cast t

theorem graph_cap {L : ℝ} (p : 0 < L) (h : f.minimum L)
    (b : Bool) (x : V) (P : V → V → Prop) [DecidableRel P] :
    f.sys.graph b x (fun i j => if P i j then 1 else 0) ≤
      ((f.star x).filter fun j => P (f.u x j) (f.v x j)).card * (1/L) := by
  cases b with
  | true => exact f.event p h x _ _ (fun _ _ => le_rfl)
  | false =>
    simp only [graph,Bool.false_eq_true,if_false,draw_eq,sys]
    rw [sum_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    let F (j : E) (i : V) := f.prob i j *
      (if f.y i j = x then if P (f.u i j) (f.v i j) then (1:ℝ) else 0 else 0)
    have z (j i) (m : j ∈ f.star i) (t : f.y i j=x) :
        j ∈ f.star x ∧ f.y x j=i ∧ f.u x j=f.u i j ∧ f.v x j=f.v i j := t ▸ f.mirror i j m
    have vanish (j i) (n : j ∉ f.star x ∨ i ≠ f.y x j) : F j i=0 := by
      by_cases m : j ∈ f.star i
      · have u : f.y i j ≠ x := by
          intro t
          obtain ⟨a,r,_⟩ := z j i m t
          exact n.elim (fun l => l a) (fun l => l r.symm)
        simp [F,u]
      simp [F,prob,m]
    change (∑ j, ∑ i, F j i) ≤ _
    rw [← sum_subset (subset_univ (f.star x)) (f:=fun j => ∑ i, F j i) (fun j _ n =>
      sum_eq_zero (fun i _ => vanish j i (.inl n)))]
    apply sum_le_sum
    intro j m
    rw [sum_eq_single_of_mem (f.y x j) (mem_univ _) (fun i _ n => vanish j i (.inr n))]
    obtain ⟨_,a,r,t⟩ := f.mirror x j m
    unfold F
    rw [if_pos a,r,t]
    split
    · rw [mul_one];exact f.prob_cap p h _ _
    simp

def seenAt (x z : V) (j : E) : ℝ :=
  (if z=f.y x j then 1 else 0)+(if z=f.u x j then 1 else 0)+(if z=f.v x j then 1 else 0)
theorem seen_cap (x z : V) (j : E) (m : j ∈ f.star x) :
    f.seenAt x z j ≤ if j ∈ f.star z then 1 else 0 := by
  have a := (f.mirror x j m).1
  obtain ⟨b,h⟩ := f.across x j m
  have c := (f.mirror _ _ b).1
  rw [h] at c
  obtain ⟨_,_,_,s,t,u⟩ := f.distinct x j m
  unfold seenAt
  split_ifs <;> norm_num <;> grind

theorem columns {L : ℝ} (p : 0 < L) (h : f.minimum L) (z) :
    ∑ x, f.sys.matrix x z ≤ 8*nV V*(1/L) := by
  refine (f.total p h (f.star z) (fun x => f.seenAt x z) (fun x j => f.seen_cap x z j)).trans ?_
  have k : ((f.star z).card:ℝ) ≤ 2*nV V := by unfold nV;exact_mod_cast f.degree_cap z
  exact mul_le_mul_of_nonneg_right (by linarith only [k]) (by positivity)
end Frame
end Selected

namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)
theorem leaves_side (x z w : V) (j : E) (m : j ∈ f.star x)
    (e : f.u x j=z ∧ f.v x j=w ∨ f.u x j=w ∧ f.v x j=z) :
    j ∈ (f.star z).filter fun e => f.y z e=w := by
  obtain ⟨b,h⟩ := f.across x j m
  obtain ⟨u,v,_⟩ := f.mirror _ _ b
  rw [h] at u v
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_filter.mpr ⟨b,h⟩
  exact mem_filter.mpr ⟨u,v⟩

theorem pair_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) (z w) :
    f.sys.global z w ≤ 8*(1/L) := by
  let T := (f.star z).filter fun e => f.y z e=w
  have a (x j) (m : j ∈ f.star x) :
      pairTest z w (f.u x j) (f.v x j) ≤ if j ∈ T then 1 else 0 := by
    unfold pairTest
    split
    · rename_i e;rw [if_pos (f.leaves_side x z w j m e)]
    split <;> norm_num
  refine (f.total p h T _ a).trans ?_
  have k : (T.card:ℝ) ≤ 2 := by exact_mod_cast f.twice z w
  exact mul_le_mul_of_nonneg_right (by linarith only [k]) (by positivity)

theorem edge_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) (b x z w) :
    f.sys.graph b x (pairTest z w) ≤ 2*(1/L) := by
  refine (f.graph_cap p h b x (fun i j => i=z ∧ j=w ∨ i=w ∧ j=z)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  refine (card_le_card ?_).trans (f.twice z w)
  intro j hj
  exact f.leaves_side x z w j (mem_filter.mp hj).1 (mem_filter.mp hj).2

theorem local_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) {R} (u : f.bounded R) (b x z) :
    f.sys.degree b x z ≤ (2*(R:ℝ))*(1/L) := by
  refine (f.graph_cap p h b x (fun i j => i=z ∨ j=z)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u x z) (by positivity)

theorem entry_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) {R} (u : f.bounded R) (x z) :
    f.sys.matrix x z ≤ (2+2*(R:ℝ))*(1/L) := by
  let a := (f.star x).filter (fun e => f.y x e=z)
  let b := (f.star x).filter (fun e => f.u x e=z ∨ f.v x e=z)
  have q (j) (m : j ∈ f.star x) : f.seenAt x z j ≤ if j ∈ a ∪ b then 1 else 0 := by
    by_cases k : j ∈ a ∪ b
    · rw [if_pos k]
      exact (f.seen_cap _ _ _ m).trans (by split <;> norm_num)
    simp only [a,b,mem_union,mem_filter,m,true_and,not_or] at k
    simp [seenAt,Ne.symm k.1,Ne.symm k.2.1,Ne.symm k.2.2]
    split <;> norm_num
  refine (f.event p h x (fun j => j ∈ a ∪ b) _ q).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have t : (f.star x).filter (fun j => j ∈ a ∪ b) ⊆ a ∪ b := fun j m => (mem_filter.mp m).2
  exact_mod_cast (card_le_card t).trans ((card_union_le _ _).trans (Nat.add_le_add (f.twice x z) (u x z)))
end Frame
end Selected

namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)
theorem spread {δ σ K n : ℝ} (p : 0 < δ) (k : 1 ≤ K) (s : 0 < σ) (sp : σ ≤ 1/2)
    (m : 1 ≤ nV V) (mn : nV V ≤ n)
    (l : f.minimum (δ*n/4)) {R : ℕ} (t : f.bounded R) (up : (R:ℝ) ≤ K*n^(1/2-σ)) :
    f.sys.Spreading (32*K/δ) σ 0 1 := by
  have mp : 0 < nV V := by linarith
  have np := mp.trans_le mn
  have pp : 0 < δ*n/4 := by positivity
  have kp : 0 < K := by linarith
  let B := 32*K/δ
  have bp : 0 < B := by unfold B;positivity
  have sn : 1 ≤ K*n^(1/2-σ) := one_le_mul_of_one_le_of_one_le k
    (Real.one_le_rpow (m.trans mn) (by linarith))
  have common {u : ℝ} (v : u ≤ 8*(K*n^(1/2-σ))) :
      u*(1/(δ*n/4)) ≤ B*nV V^(-1/2-σ) := by
    refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos mp mn (show -(1:ℝ)/2-σ ≤ 0 by linarith)) bp.le)
    rw [show (1/2:ℝ)-σ=(-1/2-σ)+1 by ring,Real.rpow_add_one np.ne']
    unfold B
    exact le_of_eq (by field_simp;ring)
  have g := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m
    (show (-1/2:ℝ)-σ ≤ -1/2+0 by linarith)) bp.le
  have tight (x y) := (f.entry_cap pp l t x y).trans (common (by linarith))
  refine ⟨?_,fun x y => (tight x y).trans g,
    fun i j => ((f.pair_cap pp l i j).trans (common (by linarith))).trans g,
    fun b x y => (f.local_cap pp l t b x y).trans (common (by linarith)),?_,tight⟩
  · intro z
    refine (f.columns pp l z).trans ?_
    rw [show 8*nV V*(1/(δ*n/4)) = 32*(nV V/n)/δ by field_simp;ring]
    exact div_le_div_of_nonneg_right (by nlinarith [(div_le_one np).mpr mn]) p.le
  intro b x z w
  refine (f.edge_cap pp l b x z w).trans ?_
  rw [show 2*(1/(δ*n/4)) = (8/δ)/n by field_simp;ring]
  exact (div_le_div_of_nonneg_left (by positivity) mp mn).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) p.le) mp.le)

theorem rank {δ n : ℝ} (p : 0 < δ) (m : 0 < nV V) (mn : nV V ≤ n)
    (l : f.minimum (δ*n/4)) {R : ℕ} (r : 1 ≤ R) (t : f.bounded R)
    (W : Submodule ℝ (V → ℝ)) (w : f.sys.compatible W) :
    (Module.finrank ℝ W : ℝ) ≤ (96/δ)*(R:ℝ) := by
  have np := m.trans_le mn
  have pp : 0 < δ*n/4 := by positivity
  refine (f.sys.rank_lossless W w (f.no_loss pp l) (by positivity) (f.entry_cap pp l t)).trans ?_
  have rp : (1:ℝ) ≤ R := by exact_mod_cast r
  have z := mul_le_mul_of_nonneg_left mn (show (0:ℝ) ≤ 16/3 by norm_num)
  refine (mul_le_mul_of_nonneg_right z (by positivity)).trans ?_
  field_simp
  linarith
end Frame
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.Frame.no_loss
#print axioms Green27.Repair.Selected.Frame.event
#print axioms Green27.Repair.Selected.Frame.total
#print axioms Green27.Repair.Selected.Frame.graph_cap
#print axioms Green27.Repair.Selected.Frame.columns
#print axioms Green27.Repair.Selected.Frame.pair_cap
#print axioms Green27.Repair.Selected.Frame.edge_cap
#print axioms Green27.Repair.Selected.Frame.local_cap
#print axioms Green27.Repair.Selected.Frame.entry_cap
#print axioms Green27.Repair.Selected.Frame.spread
#print axioms Green27.Repair.Selected.Frame.rank
end

/- Green27.RichTable -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
namespace Table
variable {A : Finset G} {f : G × G → G × G}
structure Links (A : Finset G) (f : G × G → G × G) : Prop where
  inj : Set.InjOn f (chosen A)
  ok : ∀ p ∈ chosen A, f p ∈ sides A ∧ output (f p)=output p ∧ f p ≠ p

def ends (f : G × G → G × G) (p : G × G) := ({p.1,p.2,(f p).1,(f p).2} : Finset G)
def mate (f : G × G → G × G) (p : G × G) (x : G) :=
  if x=p.1 then p.2 else if x=p.2 then p.1 else if x=(f p).1 then (f p).2 else (f p).1
def lft (f : G × G → G × G) (p : G × G) (x : G) :=
  if x=p.1 ∨ x=p.2 then (f p).1 else p.1
def rgt (f : G × G → G × G) (p : G × G) (x : G) :=
  if x=p.1 ∨ x=p.2 then (f p).2 else p.2

variable (H : Links A f)
include H

theorem diff {p} (h : p ∈ chosen A) :
    p.1 ≠ p.2 ∧ p.1 ≠ (f p).1 ∧ p.1 ≠ (f p).2 ∧ p.2 ≠ (f p).1 ∧
    p.2 ≠ (f p).2 ∧ (f p).1 ≠ (f p).2 := by
  have a := in_side (mem_filter.mp h).1
  obtain ⟨b,e,n⟩ := H.ok p h
  have c := in_side b
  have z : f p ≠ p.swap := by
    intro k
    apply n
    exact c.2.symm.trans ((congrArg orient k).trans ((orient_swap p).trans a.2))
  unfold output at e
  refine ⟨(mem_offDiag.mp a.1).2.2,?_,?_,?_,?_,(mem_offDiag.mp c.1).2.2⟩
  · intro i
    exact n (Prod.ext i.symm (by linear_combination (norm:=abel) e+i))
  · intro i
    exact z (Prod.ext (by change (f p).1 = p.2;linear_combination (norm:=abel) e+i) i.symm)
  · intro i
    exact z (Prod.ext i.symm (by change (f p).2 = p.1;linear_combination (norm:=abel) e+i))
  intro i
  exact n (Prod.ext (by linear_combination (norm:=abel) e+i) i.symm)

theorem inside (p) (h : p ∈ chosen A) : ends f p ⊆ A := by
  obtain ⟨a,b,_⟩ := mem_offDiag.mp (in_side (mem_filter.mp h).1).1
  obtain ⟨c,d,_⟩ := mem_offDiag.mp (in_side (H.ok p h).1).1
  exact insert_subset a (insert_subset b (insert_subset c (singleton_subset_iff.mpr d)))
theorem four (p) (h : p ∈ chosen A) : (ends f p).card=4 := by
  obtain ⟨a,b,c,d,e,g⟩ := diff H h
  simp [ends,a,b,c,d,e,g]

structure Incidence (f : G × G → G × G) (p : G × G) (x : G) : Prop where
  distinct : x ≠ mate f p x ∧ x ≠ lft f p x ∧ x ≠ rgt f p x ∧
    mate f p x ≠ lft f p x ∧ mate f p x ≠ rgt f p x ∧ lft f p x ≠ rgt f p x
  mem : mate f p x ∈ ends f p ∧ lft f p x ∈ ends f p ∧ rgt f p x ∈ ends f p
  mirror : mate f p (mate f p x)=x ∧ lft f p (mate f p x)=lft f p x ∧
    rgt f p (mate f p x)=rgt f p x
  across : mate f p (lft f p x)=rgt f p x
  eq : x+mate f p x = lft f p x + rgt f p x
  side : orient (x,mate f p x) = p ∨ orient (x,mate f p x) = f p

theorem incident {p} (h : p ∈ chosen A) {x} (hx : x ∈ ends f p) : Incidence f p x := by
  obtain ⟨a,b,c,d,e,g⟩ := diff H h
  have o := (in_side (mem_filter.mp h).1).2
  have t := (in_side (H.ok p h).1).2
  have k := (H.ok p h).2.1
  have o' : orient (p.2,p.1)=p := (orient_swap p).trans o
  have t' : orient ((f p).2,(f p).1)=f p := (orient_swap (f p)).trans t
  unfold output at k
  simp only [ends,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> constructor <;>
    simp [mate,lft,rgt,ends,a,b,c,d,e,g,Ne.symm a,Ne.symm b,Ne.symm c,
      Ne.symm d,Ne.symm e,Ne.symm g,o,t,o',t'] <;> first | exact k | exact k.symm | (rw [add_comm];exact k) | (rw [add_comm];exact k.symm)
end Table
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
namespace Table
variable {A : Finset G} {f : G × G → G × G}
variable {S : Finset G} {T : Finset (G × G)}
theorem twice (H : Links A f) (x z : G) :
    ((through (chosen A) (ends f) x).filter fun p => mate f p x=z).card ≤ 2 := by
  let U := (chosen A).filter fun p => f p=orient (x,z)
  have c : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    exact H.inj a c (b.trans d.symm)
  refine (card_le_card (t:=insert (orient (x,z)) U) ?_).trans
    ((card_insert_le _ _).trans (by omega))
  intro p hp
  obtain ⟨m,rfl⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_filter.mp m
  rcases (incident H a b).side with t|t
  · exact mem_insert.mpr (Or.inl t.symm)
  exact mem_insert_of_mem (mem_filter.mpr ⟨a,t.symm⟩)

theorem linear (H : Links A f) (S : Finset G) (_ : S ⊆ A) (x) (_ : x ∈ S) :
    (through (retained (chosen A) (ends f) S) (ends f) x).card ≤ 2*S.card :=
  degree_bound _ _ (mate f) (fun _ a _ b => (incident H a b).mem.1) (twice H) S x

theorem degree_full (H : Links A f) (x) (hx : x ∈ A) :
    (A.filter (Additive.repeated A x)).card ≤ (through (chosen A) (ends f) x).card := by
  apply card_le_card_of_injOn (fun y => orient (x,y))
  · intro y hy
    obtain ⟨k,t⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨repeated_chosen hx k t,?_⟩
    dsimp only
    rcases orient_cases (x,y) with e|e <;> rw [e] <;> simp [ends]
  intro i _ j _ e
  dsimp only at e
  rcases orient_cases (x,i) with a|a <;> rcases orient_cases (x,j) with b|b <;>
    rw [a,b] at e <;> simp only [Prod.swap_prod_mk,Prod.mk.injEq] at e <;> grind

structure On (A S : Finset G) (f : G × G → G × G) (T : Finset (G × G)) : Prop where
  links : Links A f
  chosen_sub : T ⊆ chosen A
  inside : ∀ i ∈ T, ends f i ⊆ S

def star (f : G × G → G × G) (T : Finset (G × G)) (x : G) :=
  (univ : Finset T).filter fun e => x ∈ ends f e.val
def lift (S : Finset G) (x : S) (j : G) : S := if h : j ∈ S then ⟨j,h⟩ else x

theorem star_count (x) (P : G × G → Prop) [DecidablePred P] :
    ((star f T x).filter fun j => P j.val).card = ((through T (ends f) x).filter P).card := by
  apply card_bij (fun i _ => i.val)
  · intro i h
    obtain ⟨k,p⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨i.property,(mem_filter.mp k).2⟩,p⟩
  · exact fun _ _ _ _ a => Subtype.ext a
  intro i h
  obtain ⟨k,p⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_filter.mp k
  exact ⟨⟨i,a⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,p⟩,rfl⟩

theorem star_size (f : G × G → G × G) (T : Finset (G × G)) (x : G) :
    (star f T x).card = (through T (ends f) x).card := by
  simpa using star_count (f:=f) (T:=T) x (fun _ => True)

namespace On
variable (C : On A S f T)
include C
theorem inc (x : S) (j : T) (h : j ∈ star f T x.val) :
    Incidence f j.val x.val :=
  incident C.links (C.chosen_sub j.property) (mem_filter.mp h).2

theorem read (x : S) (j : T) (h : j ∈ star f T x.val) (z : G) (m : z ∈ ends f j.val) :
    (lift S x z).val = z := by simp [lift,C.inside _ j.property m]
end On
end Table
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
namespace Table
variable {A : Finset G} {f : G × G → G × G}
variable {S : Finset G} {T : Finset (G × G)}
namespace On
variable (C : On A S f T)
include C

def frame (C : On A S f T) : Frame S T where
  star x := star f T x.val
  y x e := lift S x (mate f e.val x.val)
  u x e := lift S x (lft f e.val x.val)
  v x e := lift S x (rgt f e.val x.val)
  distinct := by
    intro x j h
    have k := C.inc x j h
    obtain ⟨a,b,c⟩ := k.mem
    simp only [Ne,Subtype.ext_iff,C.read x j h _ a,C.read x j h _ b,C.read x j h _ c]
    exact k.distinct
  mirror := by
    intro x j h
    have k := C.inc x j h
    obtain ⟨a,b,c⟩ := k.mem
    obtain ⟨a1,b1,c1⟩ := k.mirror
    let y := lift S x (mate f j.val x.val)
    have t : y.val = mate f j.val x.val := C.read x j h _ a
    have m : j ∈ star f T y.val := by
      rw [t];exact mem_filter.mpr ⟨mem_univ _,a⟩
    have l := (C.inc y j m).mem
    refine ⟨m,?_,?_,?_⟩
    · apply Subtype.ext
      exact (C.read y j m _ l.1).trans (by rw [t,a1])
    · apply Subtype.ext
      exact (C.read y j m _ l.2.1).trans (by rw [t,b1,C.read x j h _ b])
    · apply Subtype.ext
      exact (C.read y j m _ l.2.2).trans (by rw [t,c1,C.read x j h _ c])
  across := by
    intro x j h
    have k := C.inc x j h
    obtain ⟨a,b,c⟩ := k.mem
    let u := lift S x (lft f j.val x.val)
    have t : u.val = lft f j.val x.val := C.read x j h _ b
    have m : j ∈ star f T u.val := by
      rw [t];exact mem_filter.mpr ⟨mem_univ _,b⟩
    refine ⟨m,Subtype.ext ?_⟩
    exact (C.read u j m _ (C.inc u j m).mem.1).trans (by rw [t,k.across,C.read x j h _ c])
  arity := by
    intro e
    rw [← four C.links _ (C.chosen_sub e.property)]
    apply card_le_card_of_injOn Subtype.val
    · intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).2).2
    exact fun _ _ _ _ h => Subtype.ext h
  twice := by
    intro x z
    refine (card_le_card (t:=(star f T x.val).filter fun j =>
      mate f j.val x.val = z.val) ?_).trans ?_
    · intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨m,(C.read x i m _ (C.inc x i m).mem.1).symm.trans
        (congrArg Subtype.val e)⟩
    rw [star_count (P:=fun j => mate f j x.val = z.val)]
    refine (card_le_card ?_).trans (twice C.links x.val z.val)
    intro j hj
    obtain ⟨m,r⟩ := mem_filter.mp hj
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨C.chosen_sub u,v⟩,r⟩
end On
end Table
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
namespace Table
variable {A : Finset G} {f : G × G → G × G}
variable {S : Finset G} {T : Finset (G × G)}
namespace On
variable (C : On A S f T)
include C
theorem additive (x : S) (e : T) (h : e ∈ C.frame.star x) :
    x.val+(C.frame.y x e).val = (C.frame.u x e).val + (C.frame.v x e).val := by
  have k := C.inc x e h
  obtain ⟨a,b,c⟩ := k.mem
  change x.val+(lift S x _).val = (lift S x _).val+(lift S x _).val
  rw [C.read x e h _ a,C.read x e h _ b,C.read x e h _ c]
  exact k.eq

theorem min_degree {L : ℝ} (h : ∀ x ∈ S, L ≤ ((through T (ends f) x).card:ℝ)) :
    C.frame.minimum L := by
  intro x
  change L ≤ ((star f T x.val).card:ℝ)
  rw [star_size]
  exact h _ x.property

theorem bounded_of_freq (sub : S ⊆ A) (R : ℕ)
    (cap : ∀ x z : S, ∀ j ∈ C.frame.star x,
      C.frame.u x j=z ∨ C.frame.v x j=z → (freq A (x.val-z.val)).card ≤ R) :
    C.frame.bounded R := by
  intro x z
  let U := (C.frame.star x).filter fun j => C.frame.u x j=z ∨ C.frame.v x j=z
  change U.card ≤ 2*R
  rcases U.eq_empty_or_nonempty with a|⟨e,he⟩
  · simp [a]
  obtain ⟨he,t⟩ := mem_filter.mp he
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (cap x z e he t))
  let y := fun j => (C.frame.y x j).val
  let w := fun j => x.val+y j-z.val
  apply opposite_count A U x.val z.val y w
  · intro j hj
    obtain ⟨h,a⟩ := mem_filter.mp hj
    have k := C.additive x j h
    refine ⟨?_,sub (C.frame.y x j).property,by unfold w;abel⟩
    unfold w y
    rw [k]
    rcases a with rfl|rfl
    · rw [add_sub_cancel_left]; exact sub (C.frame.v x j).property
    rw [add_sub_cancel_right];exact sub (C.frame.u x j).property
  intro a
  by_cases h : a ∈ S
  · refine (card_le_card ?_).trans (C.frame.twice x ⟨a,h⟩)
    intro j hj
    obtain ⟨k,q⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp k).1,Subtype.ext q⟩
  have e : U.filter (fun j => y j=a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact h ((mem_filter.mp hj).2 ▸ (show y j ∈ S from (C.frame.y x j).property))
  simp [e]

theorem bounded (sub : S ⊆ A) {R : ℕ} (cap : Additive.differences A R) : C.frame.bounded R := by
  apply C.bounded_of_freq sub
  intro x z j hj t
  apply cap
  apply sub_ne_zero.mpr
  intro e
  obtain ⟨_,b,c,_⟩ := C.frame.distinct x j hj
  have r := Subtype.ext e
  exact t.elim (fun k => b (r.trans k.symm)) (fun k => c (r.trans k.symm))
end On
end Table
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.Table.four
#print axioms Green27.Repair.Selected.Table.incident
#print axioms Green27.Repair.Selected.Table.degree_full
#print axioms Green27.Repair.Selected.Table.twice
#print axioms Green27.Repair.Selected.Table.star_size
#print axioms Green27.Repair.Selected.Table.On.frame
#print axioms Green27.Repair.Selected.Table.On.additive
#print axioms Green27.Repair.Selected.Table.On.bounded_of_freq
#print axioms Green27.Repair.Selected.Table.On.bounded
end

/- Green27.RichGrowth -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
def relations (S : Finset G) : Set (S → ℤ) :=
  {a | (∑ i, |(a i:ℝ)|) ≤ 4 ∧ ∑ i, a i • (i:G) = 0}
def signs (V E : Type) : Signs V E := ⟨fun _ _ => true,fun _ _ => false,fun _ _ => false⟩

theorem exact_rows {E : Type} [Fintype E] [DecidableEq E] (f : Frame S E)
    (eq : ∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) :
    includes (relations S) f.sys (signs S E) := by
  intro x e pe
  have a : e ∈ f.star x := by
    by_contra n
    exact pe (show f.prob x e=0 from if_neg n)
  let z (i : S) (d : ℤ) := pulse i d
  change (z x 1 - z (f.y x e) (-1) - z (f.u x e) 1 - z (f.v x e) 1) ∈ relations S
  constructor
  · have b (i : S) (d : ℤ) : ∑ j, |(z i d j:ℝ)| = |(d:ℝ)| := by
      simp [z,pulse,apply_ite abs]
    refine le_trans (sum_le_sum (s:=univ) (g:=fun j => |(z x 1 j:ℝ)| + |(z (f.y x e) (-1) j:ℝ)| + |(z (f.u x e) 1 j:ℝ)| + |(z (f.v x e) 1 j:ℝ)|) (fun j _ => ?_)) ?_
    · simp only [Pi.sub_apply,Int.cast_sub]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    simp only [sum_add_distrib,b]
    norm_num
  have k (i : S) (d : ℤ) : ∑ j : S, z i d j • (j:G) = d • (i:G) := by
    simp [z,pulse,ite_smul]
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,k,one_smul,neg_smul,sub_neg_eq_add]
  rw [eq x e a]
  abel

def param (δ σ K : ℝ) (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    Parameters :=
  have b : 3 ≤ 32*K/δ := (le_div_iff₀ dp).mpr (by linarith)
  have l : 0 < Real.log (32*K/δ+1) := Real.log_pos (by linarith)
  ⟨32*K/δ,σ,0,1,(σ/8)/Real.log (32*K/δ+1),b,le_rfl,le_rfl,sp,su,by positivity,
    by rw [div_mul_cancel₀ _ l.ne',sub_zero]⟩

def bigC (δ C : ℝ) := max C (96/δ*(2*C+1))

theorem absorb {m n C : ℝ} {d R h : ℕ} (cp : 3 ≤ C) (dp : 0 < δ) (mn : m ≤ n)
    (hp : 1 ≤ h) (dim : (d:ℝ) ≤ 96/δ*(R:ℝ)) :
    sumCost C m 0 d h ≤ bigC δ C*Real.sqrt n+bigC δ C*(R:ℝ)*Real.log (2*h:ℝ) := by
  have l : (1:ℝ) ≤ h := by exact_mod_cast hp
  have v : 1/2 ≤ Real.log (2*h:ℝ) := by
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at z
    exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  have e : Real.log (C*h) ≤ (2*C+1)*Real.log (2*h:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < C),
      Real.log_le_log (by linarith : (0:ℝ)<h) (show (h:ℝ) ≤ 2*h by linarith)]
  rw [sumCost,Nat.cast_zero,add_zero]
  apply add_le_add
  · exact mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt mn) (Real.sqrt_nonneg _) (by unfold bigC;positivity)
  refine (mul_le_mul dim e (Real.log_nonneg (by nlinarith)) (by positivity)).trans ?_
  rw [show 96/δ*R*((2*C+1)*Real.log (2*h:ℝ)) =
      (96/δ*(2*C+1))*R*Real.log (2*h:ℝ) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Nat.cast_nonneg _)) (by linarith)
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
/-- Uniform transfer. The bound depends on n and R, with the same S for every h. -/
def Transfer (δ σ K : ℝ) (N : ℕ) (C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (R : ℕ),
    N ≤ A.card → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
    S ⊆ A → δ*A.card/4 ≤ (S.card:ℝ) →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Frame S E),
      f.minimum (δ*A.card/4) → f.bounded R →
      (∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) →
      growth A.card R C S

theorem transfer (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ N C, 2 ≤ N ∧ 0 < C ∧ Transfer δ σ K N C := by
  let a := param δ σ K dp du sp su kp
  obtain ⟨M,c,p,u⟩ := signed_sumsets a
  let N := max 2 ⌈4*(M+1:ℝ)/δ⌉₊
  refine ⟨N,bigC δ c,le_max_left _ _,lt_of_lt_of_le (by linarith : (0:ℝ)<c)
    (le_max_left _ _),?_⟩
  intro G _ _ A S R n up sub sz E _ _ f l t eq
  have n2 := (max_le_iff.mp n).1
  have np : (0:ℝ) < A.card := by positivity
  have pp : 0 < δ*A.card/4 := by positivity
  have m1 : (M:ℝ)+1 ≤ (S.card:ℝ) := by
    have y := Nat.le_of_ceil_le (max_le_iff.mp n).2
    rw [div_le_iff₀ dp] at y
    linarith
  have m2 : M ≤ Fintype.card S := by rw [Fintype.card_coe];exact_mod_cast (by linarith : (M:ℝ) ≤ S.card)
  have sm : 1 ≤ nV S := by rw [nV,Fintype.card_coe];linarith [Nat.cast_nonneg M (α:=ℝ)]
  have mm : nV S ≤ (A.card:ℝ) := by rw [nV,Fintype.card_coe]; exact_mod_cast card_le_card sub
  have rs : 1 ≤ R := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast pp.trans_le sz)
    let y : S := ⟨x,hx⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (f.star y).card by exact_mod_cast pp.trans_le (l y))
    have k := t y (f.u y j)
    have w := card_pos.mpr (show ((f.star y).filter
      (fun e => f.u y e=f.u y j ∨ f.v y e=f.u y j)).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,Or.inl rfl⟩⟩)
    omega
  have s : f.sys.Spreading a.B a.σ a.τ a.r := f.spread dp kp sp su sm mm l t up
  have z := f.sys.all_roots (by linarith [a.hb]) s.cols a.r (a.L S) (f.no_loss pp l)
  have inc := exact_rows f eq
  have rank := f.rank dp (by linarith) mm l rs t _ (row_real inc)
  intro h hh Y
  have g := u S E f.sys m2 s (signs S E) (relations S) inc (fun _ b => b.1)
    G (fun i => i.val) (fun _ b => b.2) h hh
  simp only [univ_eq_attach S,attach_image_val] at g
  obtain ⟨fin,w⟩ := g
  have q : (univ \ f.sys.roots a.r (a.L S)).card = 0 := by rw [z];simp
  rw [← univ_eq_attach S,q] at w
  exact ⟨fin,w.trans (absorb p dp mm hh rank)⟩
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Table
theorem dense_chosen (dp : 0 < δ) {A : Finset G}
    (h : δ*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ)-(restricted A).card) :
    δ*(A.card:ℝ)^2 ≤ ((chosen A).card:ℝ) := by
  have k : ((A.card.choose 2:ℕ):ℝ) ≤ ((chosen A).card:ℝ)+(restricted A).card :=
    by exact_mod_cast chosen_count A
  linarith

theorem repeated_growth : GrowthTarget := by
  intro δ σ K dp du sp su kp
  obtain ⟨N,C,n2,cp,h⟩ := transfer dp du sp su kp
  refine ⟨N,C,cp,?_⟩
  intro G _ _ A R n hn freq up
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  have m : 2 ≤ A.card := n2.trans hn
  have ap := card_pos.mp (show 0 < A.card by omega)
  constructor
  · intro dense
    have e := dense_chosen dp dense
    obtain ⟨S,sub,sz,_,low⟩ := prune A (chosen A) (ends f) (inside H) (four H) (linear H)
      δ dp (by linarith) ap (by linarith [Nat.cast_nonneg (chosen A).card (α:=ℝ)])
    let T := retained (chosen A) (ends f) S
    have t : On A S f T := ⟨H,filter_subset _ _,fun _ ht => (mem_filter.mp ht).2⟩
    exact ⟨S,sub,sz,h G A S R hn up sub sz T t.frame (t.min_degree low)
      (t.bounded sub freq) t.additive⟩
  intro localDeg
  have t : On A A f (chosen A) := ⟨H,Subset.rfl,inside H⟩
  have low (x) (hx : x ∈ A) : δ*A.card/4 ≤ ((through (chosen A) (ends f) x).card:ℝ) := by
    have u : ((A.filter (repeated A x)).card:ℝ) ≤ (through (chosen A) (ends f) x).card :=
      Nat.cast_le.mpr (degree_full H x hx)
    have v : 0 ≤ δ*(A.card:ℝ) := by positivity
    have d : δ*A.card ≤ ((A.filter (repeated A x)).card:ℝ) := localDeg x hx
    linarith [localDeg x hx]
  have sz : δ*A.card/4 ≤ (A.card:ℝ) := by nlinarith [Nat.cast_nonneg A.card (α:=ℝ)]
  exact h G A A R hn up Subset.rfl sz (chosen A) t.frame (t.min_degree low)
    (t.bounded Subset.rfl freq) t.additive
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.exact_rows
#print axioms Green27.Repair.Selected.absorb
#print axioms Green27.Repair.Selected.transfer
#print axioms Green27.Repair.Selected.repeated_growth
end

/- Green27.RichTail -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
namespace Table
variable {A : Finset G} {f : G × G → G × G}
open Additive
def heavy (A : Finset G) (R : ℕ) :=
  ((A ×ˢ A).image fun p => p.1-p.2).filter fun d => d ≠ 0 ∧ R < (freq A d).card

def bad (A : Finset G) (R : ℕ) (f : G × G → G × G) :=
  (chosen A).filter fun p => ∃ x ∈ ends f p, ∃ z,
    (lft f p x=z ∨ rgt f p x=z) ∧ R < (freq A (x-z)).card

theorem witness (H : Links A f) {R : ℕ} (p) (h : p ∈ bad A R f) :
    ∃ (d x w : G), d ∈ heavy A R ∧ x ∈ freq A d ∧ w ∈ freq A d ∧
      x ∈ ends f p ∧ mate f p x=w-d := by
  obtain ⟨hp,x,hx,z,t,l⟩ := mem_filter.mp h
  have k := incident H hp hx
  have v := inside H p hp
  obtain ⟨m,u,b⟩ := k.mem
  have nz : x ≠ z := t.elim (fun a => a ▸ k.distinct.2.1)
    (fun a => a ▸ k.distinct.2.2.1)
  have zA : z ∈ A := t.elim (fun a => a ▸ v u) (fun a => a ▸ v b)
  let w := x+mate f p x-z
  have wa : w ∈ A := by
    unfold w
    rw [k.eq]
    rcases t with rfl|rfl
    · rw [add_sub_cancel_left];exact v b
    rw [add_sub_cancel_right];exact v u
  have e : w-(x-z)=mate f p x := by unfold w;abel
  refine ⟨x-z,x,w,mem_filter.mpr ⟨mem_image.mpr ⟨(x,z),mem_product.mpr ⟨v hx,zA⟩,rfl⟩,
    sub_ne_zero.mpr nz,l⟩,mem_filter.mpr ⟨v hx,by rwa [sub_sub_cancel]⟩,
    mem_filter.mpr ⟨wa,by rw [e];exact v m⟩,hx,e.symm⟩

theorem discard (H : Links A f) (R : ℕ) :
    (bad A R f).card ≤ 2*∑ d ∈ heavy A R, (freq A d).card^2 := by
  choose! d x w k using fun p h => witness H (R:=R) p h
  apply tail_count A _ _ x w d (fun p h => ⟨(k p h).1,(k p h).2.1,(k p h).2.2.1⟩)
  intro v a b
  refine (card_le_card ?_).trans (twice H a (b-v))
  intro p hp
  obtain ⟨h,rfl,rfl,rfl⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,(k p h).2.2.2.1⟩,(k p h).2.2.2.2⟩

theorem safe {S : Finset G} {R : ℕ} (H : Links A f) (sub : S ⊆ A) :
    let T := retained (chosen A \ bad A R f) (ends f) S
    ∃ C : On A S f T, C.frame.bounded R := by
  intro T
  have onT : On A S f T :=
    ⟨H,fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1,fun _ h => (mem_filter.mp h).2⟩
  refine ⟨onT,onT.bounded_of_freq sub _ ?_⟩
  intro x z j h t
  by_contra! n
  have k := onT.inc x j h
  obtain ⟨a,b⟩ := mem_sdiff.mp (mem_filter.mp j.property).1
  apply b
  refine mem_filter.mpr ⟨a,x.val,(mem_filter.mp h).2,z.val,?_,n⟩
  rcases t with rfl|rfl
  · exact .inl (onT.read x j h _ k.mem.2.1).symm
  exact .inr (onT.read x j h _ k.mem.2.2).symm
end Table
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Table
theorem difference_tail (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
      δ*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ)-(restricted A).card →
      δ*(A.card:ℝ)^2/4 ≤ (↑(∑ d ∈ heavy A R, (freq A d).card^2):ℝ) ∨
        ∃ S ⊆ A, δ*A.card/4 ≤ (S.card:ℝ) ∧ growth A.card R C S := by
  obtain ⟨N,C,n2,cp,h⟩ := transfer dp du sp su kp
  refine ⟨N,C,cp,?_⟩
  intro G _ _ A R hn up dense
  apply or_iff_not_imp_left.mpr
  intro tail
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  let E := chosen A \ bad A R f
  have inside' (p) (hp : p ∈ E) := inside H p (mem_sdiff.mp hp).1
  have four' (p) (hp : p ∈ E) := four H p (mem_sdiff.mp hp).1
  have lin (S) (sub : S ⊆ A) (x) (m : x ∈ S) :
      (through (retained E (ends f) S) (ends f) x).card ≤ 2*S.card := by
    refine (card_le_card ?_).trans (linear H S sub x m)
    intro p hp
    simp only [E,through,retained,mem_sdiff,mem_filter] at hp ⊢
    tauto
  have ed : δ*(A.card:ℝ)^2/2 ≤ (E.card:ℝ) := by
    have v := card_sdiff_add_card_eq_card (show bad A R f ⊆ chosen A from filter_subset _ _)
    have z : (E.card:ℝ)+(bad A R f).card = (chosen A).card := by exact_mod_cast v
    have d : ((bad A R f).card:ℝ) ≤ 2*↑(∑ d ∈ heavy A R, (freq A d).card^2) := by
      exact_mod_cast discard H R
    linarith only [z,d,tail,dense_chosen dp dense]
  obtain ⟨S,sub,sz,_,low⟩ := prune A E (ends f) inside' four' lin δ dp (by linarith)
    (card_pos.mp (by omega)) ed
  obtain ⟨t,b⟩ := safe (R:=R) H sub
  exact ⟨S,sub,sz,h G A S R hn up sub sz _ t.frame (t.min_degree low) b t.additive⟩
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.Table.discard
#print axioms Green27.Repair.Selected.Table.safe
#print axioms Green27.Repair.Selected.difference_tail
end

/- Green27.RichProfile -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
def freimanR (S : Finset G) : Set (S → ℤ) := {a | ∃ x y u v : S,
  x.val+y.val=u.val+v.val ∧ a=pulse x 1-pulse y (-1)-pulse u 1-pulse v 1}
abbrev U₂ (S : Finset G) := GroupOf (freimanR S)

theorem pulse_form {S : Finset G} {L : Type} [AddCommGroup L]
    (b : S → L) (x y u v : S) :
    (∑ i : S, (pulse x 1-pulse y (-1)-pulse u 1-pulse v 1) i • b i) =
      b x+b y-b u-b v := by
  have k (i : S) (d : ℤ) : ∑ j : S, pulse i d j • b j = d • b i := by
    simp [pulse,ite_smul]
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,k,one_smul,neg_smul,sub_neg_eq_add]

theorem freiman_iff {L : Type} [AddCommGroup L] {b : S → L} :
    respects (freimanR S) b ↔ ∀ x y u v : S, x.val+y.val=u.val+v.val → b x+b y=b u+b v := by
  constructor
  · intro e x y u v h
    have t := e _ ⟨x,y,u,v,h,rfl⟩
    rw [pulse_form] at t
    linear_combination (norm:=abel) t
  rintro h a ⟨x,y,u,v,e,rfl⟩
  rw [pulse_form,h x y u v e]
  abel

theorem freiman_short (S : Finset G) : short (freimanR S) := by
  rintro a ⟨x,y,u,v,_,rfl⟩
  have b (i : S) (d : ℤ) : ∑ j, |(pulse i d j:ℝ)| = |(d:ℝ)| := by
    simp [pulse,apply_ite abs]
  refine le_trans (sum_le_sum (s:=univ) (g:=fun j => |(pulse x 1 j:ℝ)| + |(pulse y (-1) j:ℝ)| +
    |(pulse u 1 j:ℝ)| + |(pulse v 1 j:ℝ)|) (fun j _ => ?_)) ?_
  · simp only [Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  simp only [sum_add_distrib,b]
  norm_num

theorem freiman_rows {E : Type} [Fintype E] [DecidableEq E] (f : Frame S E)
    (eq : ∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) :
    includes (freimanR S) f.sys (signs S E) := by
  intro x e pe
  have a : e ∈ f.star x := by
    by_contra n
    exact pe (show f.prob x e=0 from if_neg n)
  exact ⟨x,f.y x e,f.u x e,f.v x e,eq x e a,rfl⟩

def dissociated (D : Finset G) :=
  Set.InjOn (fun t : Finset G => ∑ x ∈ t, x) (D.powerset : Set (Finset G))

theorem subset_word {D : Finset G} (sub : D ⊆ S) (n : ℕ) (big : S.card ≤ n) :
    Word S n (∑ i ∈ D, i) := by
  refine ⟨fun x => if x.val ∈ D then 1 else 0,?_,?_⟩
  · apply le_trans _ big
    rw [← Fintype.card_coe S,← card_univ]
    convert (sum_le_sum (s:=(univ : Finset S))
      (fun x _ => show (if x.val ∈ D then (1:ℤ) else 0).natAbs ≤ 1 by split <;> simp)) using 1
    simp
  simp only [ite_smul,one_smul,zero_smul]
  rw [← sum_subtype S (fun i => Iff.rfl) (fun i => if i ∈ D then i else 0),← sum_filter]
  simp [filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem diss_bound {n R : ℕ} {C : ℝ} (p : 0 < C) (m : 1 ≤ n) (sz : S.card ≤ n)
    (h : growth n R C S) {D : Finset G} (d : D ⊆ S) (u : dissociated D) :
    D.card*Real.log 2 ≤ C*Real.sqrt n + C*R*Real.log (2*n:ℝ) := by
  let Y : Set G := {x | Word S n x}
  obtain ⟨fin,t⟩ := h n m
  let F := fun s : Finset G => ∑ x ∈ s, x
  have sub : (↑(D.powerset.image F) : Set G) ⊆ Y := by
    intro x hx
    obtain ⟨U,k,rfl⟩ := mem_image.mp hx
    exact subset_word ((mem_powerset.mp k).trans d) n sz
  have a := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset,card_image_of_injOn u,card_powerset] at a
  have b : (2:ℝ)^D.card ≤ Y.ncard := by exact_mod_cast a
  rw [← Real.log_pow]
  exact (Real.log_le_log (by positivity) b).trans t
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
def simultaneous (n R : ℕ) (C : ℝ) (S : Finset G) : Prop :=
  growth n R C S ∧
  (finrank ℤ (U₂ S):ℝ) ≤ C*R ∧
  Finite (Submodule.torsion ℤ (U₂ S)) ∧
  Real.log (Nat.card (Submodule.torsion ℤ (U₂ S)):ℝ) ≤ C*Real.sqrt n ∧
  ∀ (p : ℕ) [Fact p.Prime] (b : S → ZMod p), respects (freimanR S) b →
    ∀ h : ℕ, 1 ≤ h → C*(Real.sqrt n+R*Real.log (2*h:ℝ)) < Real.log p →
      rectified (univ.image b) h

theorem combined {n R : ℕ} {C c : ℝ} {a : Parameters}
    {E : Type} [Fintype E] [DecidableEq E] (f : Frame S E)
    (p : 3 ≤ c) (dp : 0 < δ) (sm : 1 ≤ nV S) (mn : nV S ≤ n)
    (roots : f.sys.roots a.r (a.L S) = univ)
    (dim : (finrank ℝ (space (freimanR S)):ℝ) ≤ 96/δ*R)
    (B : Bound a c f.sys (freimanR S))
    (cc : bigC δ (c+3) ≤ C) (cR : 96/δ ≤ C) :
    simultaneous n R C S := by
  have cp : c+3 ≤ C := (le_max_left _ _).trans cc
  have pc : 0 < C := by linarith
  have q : (univ \ f.sys.roots a.r (a.L S)).card = 0 := by rw [roots];simp
  unfold Bound at B
  rw [q] at B
  obtain ⟨eq,_,ft,tor,P⟩ := B
  let d := finrank ℝ (space (freimanR S))
  have cov (h : ℕ) (hh : 1 ≤ h) :
      Cells (solutions (freimanR S)) (cost c (nV S) 0 d h) (fine (freimanR S) h) := by
    obtain ⟨m,k,w,l⟩ := P h hh
    let U (i : Fin m) := {x | ∃ y : solutions (freimanR S), w y=i ∧ y.val=x}
    refine ⟨univ.image U,?_,?_,?_⟩
    · exact (Nat.cast_le.mpr (card_image_le.trans (by simp : (univ : Finset (Fin m)).card ≤ m))).trans k
    · intro x hx
      let y : solutions (freimanR S) := ⟨x,hx⟩
      exact ⟨_,mem_image_of_mem U (mem_univ (w y)),y,rfl,rfl⟩
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    constructor
    · rintro x ⟨y,_,rfl⟩;exact y.property
    rintro x ⟨u,r,rfl⟩ y ⟨v,s,rfl⟩
    exact l u v (r.trans s.symm)
  have est (h : ℕ) (hh : 1 ≤ h) (y : ℝ) (yp : 0 ≤ y) (bd : y ≤ 4*cost c (nV S) 0 d h) :
      Real.log y ≤ C*Real.sqrt n+C*R*Real.log (2*h:ℝ) := by
    have z : 0 ≤ Real.log (2*h:ℝ) := Real.log_nonneg (by
      have l : (1:ℝ) ≤ h := by exact_mod_cast hh
      linarith)
    exact (log_bound p sm hh yp bd).trans ((absorb (by linarith) dp mn hh dim).trans
      (add_le_add (mul_le_mul_of_nonneg_right cc (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg _)) z)))
  refine ⟨?_,?_,ft,?_,?_⟩
  · intro h hh
    have v : respects (freimanR S) (fun i : S => i.val) := freiman_iff.mpr (fun _ _ _ _ e => e)
    have g := sumset_of_cover h hh (cov h hh) v
    simp only [univ_eq_attach S,attach_image_val] at g
    exact ⟨g.1,est h hh _ (Nat.cast_nonneg _) g.2⟩
  · rw [eq];exact dim.trans (mul_le_mul_of_nonneg_right cR (Nat.cast_nonneg _))
  · simp only [Nat.cast_zero,add_zero] at tor
    exact tor.trans (mul_le_mul (by linarith) (Real.sqrt_le_sqrt mn) (Real.sqrt_nonneg _) pc.le)
  intro z prime b rel h hh j
  let Q := cost c (nV S) 0 d h
  have pos : 0 < Q := by unfold Q cost;positivity
  have low := multiplier_count hh pos (cov h hh) rel
  have l : Real.log Q ≤ C*Real.sqrt n+C*R*Real.log (2*h:ℝ) :=
    est h hh Q pos.le (by change Q ≤ 4*Q;linarith)
  have t : 1 < (z:ℝ)/Q := (one_lt_div pos).mpr
    ((Real.log_lt_log_iff pos (by exact_mod_cast (Fact.out : z.Prime).pos)).mp (by linarith))
  let A := univ.image b
  have e : 1 < (multipliers A h).card := by exact_mod_cast t.trans_le low
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp e
  have useK (k : ZMod z) (hk : k ∈ multipliers A h) (n : k ≠ 0) : rectified A h :=
    ⟨k,n,(mem_filter.mp hk).2,freiman hh n (mem_filter.mp hk).2⟩
  by_cases zero : x=0
  · exact useK y hy (fun r => ne (zero.trans r.symm))
  exact useK x hx zero
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
def JointTransfer (δ σ K : ℝ) (N : ℕ) (C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (R : ℕ),
    N ≤ A.card → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
    S ⊆ A → δ*A.card/4 ≤ (S.card:ℝ) →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Frame S E),
      f.minimum (δ*A.card/4) → f.bounded R →
      (∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) →
      simultaneous A.card R C S

theorem joint_transfer (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ N C, 2 ≤ N ∧ 0 < C ∧ JointTransfer δ σ K N C := by
  let a := param δ σ K dp du sp su kp
  obtain ⟨M,c,p,u⟩ := Universal.fine_theorem a
  let N := max 2 ⌈4*(M+1:ℝ)/δ⌉₊
  refine ⟨N,max (bigC δ (c+3)) (96/δ),le_max_left _ _,
    lt_of_lt_of_le (by positivity : (0:ℝ)<96/δ) (le_max_right _ _),?_⟩
  intro G _ _ A S R n up sub sz E _ _ f l t eq
  have n2 := (max_le_iff.mp n).1
  have np : (0:ℝ) < A.card := by positivity
  have pp : 0 < δ*A.card/4 := by positivity
  have m1 : (M:ℝ)+1 ≤ (S.card:ℝ) := by
    have y := Nat.le_of_ceil_le (max_le_iff.mp n).2
    rw [div_le_iff₀ dp] at y
    linarith
  have m2 : M ≤ Fintype.card S := by rw [Fintype.card_coe];exact_mod_cast (by linarith : (M:ℝ) ≤ S.card)
  have sm : 1 ≤ nV S := by rw [nV,Fintype.card_coe];linarith [Nat.cast_nonneg M (α:=ℝ)]
  have mm : nV S ≤ (A.card:ℝ) := by rw [nV,Fintype.card_coe]; exact_mod_cast card_le_card sub
  have rs : 1 ≤ R := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast pp.trans_le sz)
    let y : S := ⟨x,hx⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (f.star y).card by exact_mod_cast pp.trans_le (l y))
    have k := t y (f.u y j)
    have w := card_pos.mpr (show ((f.star y).filter
      (fun e => f.u y e=f.u y j ∨ f.v y e=f.u y j)).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,Or.inl rfl⟩⟩)
    omega
  have s : f.sys.Spreading a.B a.σ a.τ a.r := f.spread dp kp sp su sm mm l t up
  have z := f.sys.all_roots (by linarith [a.hb]) s.cols a.r (a.L S) (f.no_loss pp l)
  have inc := freiman_rows f eq
  have rank := f.rank dp (by linarith) mm l rs t _ (row_real inc)
  exact combined f p dp sm mm z rank (u S E f.sys m2 s (signs S E) _ inc (freiman_short _))
    (le_max_left _ _) (le_max_right _ _)
open Table
def JointTarget : Prop :=
  ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      let n := A.card
      N ≤ n → differences A R → (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ) →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(restricted A).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ simultaneous n R C B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (repeated A x)).card:ℝ)) → simultaneous n R C A))

theorem joint : JointTarget := by
  intro δ σ K dp du sp su kp
  obtain ⟨N,C,n2,cp,h⟩ := joint_transfer dp du sp su kp
  refine ⟨N,C,cp,?_⟩
  intro G _ _ A R n hn freq up
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  have m : 2 ≤ A.card := n2.trans hn
  have ap := card_pos.mp (show 0 < A.card by omega)
  constructor
  · intro dense
    have e := dense_chosen dp dense
    obtain ⟨S,sub,sz,_,low⟩ := prune A (chosen A) (ends f) (inside H) (four H) (linear H)
      δ dp (by linarith) ap (by linarith [Nat.cast_nonneg (chosen A).card (α:=ℝ)])
    let T := retained (chosen A) (ends f) S
    have t : On A S f T := ⟨H,filter_subset _ _,fun _ ht => (mem_filter.mp ht).2⟩
    exact ⟨S,sub,sz,h G A S R hn up sub sz T t.frame (t.min_degree low)
      (t.bounded sub freq) t.additive⟩
  intro localDeg
  have t : On A A f (chosen A) := ⟨H,Subset.rfl,inside H⟩
  have low (x) (hx : x ∈ A) : δ*A.card/4 ≤ ((through (chosen A) (ends f) x).card:ℝ) := by
    have u : ((A.filter (repeated A x)).card:ℝ) ≤ (through (chosen A) (ends f) x).card :=
      Nat.cast_le.mpr (degree_full H x hx)
    have v : 0 ≤ δ*(A.card:ℝ) := by positivity
    have d : δ*A.card ≤ ((A.filter (repeated A x)).card:ℝ) := localDeg x hx
    linarith [localDeg x hx]
  have sz : δ*A.card/4 ≤ (A.card:ℝ) := by nlinarith [Nat.cast_nonneg A.card (α:=ℝ)]
  exact h G A A R hn up Subset.rfl sz (chosen A) t.frame (t.min_degree low)
    (t.bounded Subset.rfl freq) t.additive
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.freiman_iff
#print axioms Green27.Repair.Selected.freiman_short
#print axioms Green27.Repair.Selected.freiman_rows
#print axioms Green27.Repair.Selected.diss_bound
#print axioms Green27.Repair.Selected.combined
#print axioms Green27.Repair.Selected.joint_transfer
#print axioms Green27.Repair.Selected.joint
end

/- Green27.RichBalanced -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
def total (b : S → G) : (S → ℤ) →ₗ[ℤ] G where
  toFun w := ∑ i, w i • b i
  map_add' u v := by simp [add_smul,sum_add_distrib]
  map_smul' i u := by simp [Finset.smul_sum,mul_smul]
def evaluate (S : Finset G) : U₂ S →ₗ[ℤ] G :=
  (rel (freimanR S)).liftQ (total (S:=S) Subtype.val)
    (Submodule.span_le.mpr (fun i hi => LinearMap.mem_ker.mpr
      ((freiman_iff (b:=fun x : S => x.val)).mpr (fun _ _ _ _ e => e) i hi)))
theorem eval_gen (x : S) : evaluate S (gen (freimanR S) x) = x.val := by
  change total (S:=S) Subtype.val (pulse x 1) = x.val
  simp [total,pulse,ite_smul]

def balanced (D : Finset G) := D.Nonempty ∧
  ∀ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ x+x=y+z
def minimal (D : Finset G) := balanced D ∧ ∀ L ⊆ D, balanced L → L=D
def generated (D : Finset G) := AddSubgroup.closure {x | ∃ y ∈ D, ∃ z ∈ D, x=y-z}

theorem maximum_layer {D : Finset G} (h : minimal D)
    (f : G → ℤ) (lin : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x+x=y+z → f x+f x=f y+f z)
    {x y} (hx : x ∈ D) (hy : y ∈ D) : f x=f y := by
  obtain ⟨a,ha,m⟩ := D.exists_max_image f h.1.1
  let L := D.filter fun x => f x=f a
  have b : balanced L := by
    refine ⟨⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,?_⟩
    intro w hw
    obtain ⟨k,e⟩ := mem_filter.mp hw
    obtain ⟨i,p,j,q,n,t⟩ := h.1.2 w k
    have l := lin w k i p j q t
    have u := m i p
    have v := m j q
    exact ⟨i,mem_filter.mpr ⟨p,by omega⟩,j,mem_filter.mpr ⟨q,by omega⟩,n,t⟩
  have e := h.2 L (filter_subset _ _) b
  rw [← e] at hx hy
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem torsion_diff {D : Finset G} (h : minimal D) (sub : D ⊆ S)
    {x y : S} (hx : x.val ∈ D) (hy : y.val ∈ D) :
    gen (freimanR S) x - gen (freimanR S) y ∈ Submodule.torsion ℤ (U₂ S) := by
  let T := Submodule.torsion ℤ (U₂ S)
  letI : Module.Finite ℤ (U₂ S) := Module.Finite.of_surjective _ (rel (freimanR S)).mkQ_surjective
  letI : Module.Finite ℤ (U₂ S ⧸ T) := Module.Finite.of_surjective _ T.mkQ_surjective
  letI : Module.IsTorsionFree ℤ (U₂ S ⧸ T) := Submodule.QuotientTorsion.instIsTorsionFree
  letI : Module.Free ℤ (U₂ S ⧸ T) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (U₂ S ⧸ T)
  apply (Submodule.Quotient.mk_eq_zero T).mp
  rw [← Submodule.mkQ_apply,map_sub,sub_eq_zero]
  apply b.ext_elem
  intro i
  let g := (b.coord i).comp T.mkQ
  let f : G → ℤ := fun a => if k : a ∈ S then g (gen (freimanR S) ⟨a,k⟩) else 0
  have t (a : S) : f a.val = g (gen (freimanR S) a) := by simp [f,a.property]
  have lin (a) (ha : a ∈ D) (u) (hu : u ∈ D) (v) (hv : v ∈ D) (e : a+a=u+v) :
      f a+f a=f u+f v := by
    have k := freiman_iff.mp (valid (freimanR S)) ⟨a,sub ha⟩ ⟨a,sub ha⟩ ⟨u,sub hu⟩ ⟨v,sub hv⟩ e
    simp only [f,dif_pos (sub ha),dif_pos (sub hu),dif_pos (sub hv),← map_add]
    exact congrArg g k
  exact (t x).symm.trans ((maximum_layer h f lin hx hy).trans (t y))

theorem balanced_bound {D : Finset G} (h : minimal D) (sub : D ⊆ S)
    (q : simultaneous n R C S) :
    Finite (generated D) ∧ (Nat.card (generated D):ℝ) ≤ Real.exp (C*Real.sqrt n) := by
  let T := Submodule.torsion ℤ (U₂ S)
  letI : Finite T := q.2.2.1
  let I := T.toAddSubgroup.map (evaluate S).toAddMonoidHom
  have inc : generated D ≤ I := by
    apply (AddSubgroup.closure_le I).mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let a : S := ⟨x,sub hx⟩
    let b : S := ⟨y,sub hy⟩
    exact AddSubgroup.mem_map.mpr ⟨_,torsion_diff (x:=a) (y:=b) h sub hx hy,
      by simp [map_sub,eval_gen,a,b]⟩
  have t : (T : Set (U₂ S)).Finite := Set.finite_coe_iff.mp inferInstance
  have i : (I : Set G).Finite := t.image (evaluate S).toAddMonoidHom
  have card : Nat.card (generated D) ≤ Nat.card T := by
    have s := Set.ncard_le_ncard (show (generated D : Set G) ⊆ I from inc) i
    have r := s.trans (Set.ncard_image_le t)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at r
    exact r
  exact ⟨Set.finite_coe_iff.mpr (i.subset inc), (Nat.cast_le.mpr card).trans
    ((Real.log_le_iff_le_exp (by exact_mod_cast Nat.card_pos : 0 < (Nat.card T:ℝ))).mp q.2.2.2.1)⟩
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
theorem least_prime [Finite G] (b : balanced S) (q : simultaneous n R C S) :
    Real.log ((Nat.card G).minFac:ℝ) ≤ C*Real.sqrt n := by
  let F := S.powerset.filter balanced
  have k : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,b⟩
  obtain ⟨D,hD,u⟩ := exists_min_image F Finset.card ⟨_,k⟩
  obtain ⟨t,h⟩ := mem_filter.mp hD
  have sub := mem_powerset.mp t
  have l : minimal D := ⟨h,fun A a p => eq_of_subset_of_card_le a (u A
    (mem_filter.mpr ⟨mem_powerset.mpr (a.trans sub),p⟩))⟩
  have e : (Nat.card (generated D):ℝ) ≤ Real.exp (C*Real.sqrt n) := (balanced_bound l sub q).2
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,hy,z,hz,ne,_⟩ := h.2 x hx
  let a : generated D := ⟨y-z,AddSubgroup.subset_closure ⟨y,hy,z,hz,rfl⟩⟩
  have d : a ≠ 0 := fun p => sub_ne_zero.mpr ne (congrArg Subtype.val p)
  have p : 2 ≤ Nat.card (generated D) := by
    have t := Nat.card_pos (α:=generated D)
    by_contra! g
    have s := Nat.card_eq_one_iff_unique.mp (by omega : Nat.card (generated D)=1)
    exact d (s.1.elim _ _)
  have le := Nat.minFac_le_of_dvd p (generated D).card_addSubgroup_dvd_card
  have v := Nat.minFac_pos (Nat.card G)
  exact (Real.log_le_iff_le_exp (by exact_mod_cast v)).mpr ((Nat.cast_le.mpr le).trans e)

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}

theorem rectify (q : simultaneous n R C A) {h : ℕ} (hp : 1 ≤ h)
    (l : C*(Real.sqrt n+R*Real.log (2*h:ℝ)) < Real.log p) : rectified A h := by
  have u := q.2.2.2.2 p (fun i => i.val)
    (freiman_iff.mpr (fun _ _ _ _ e => e)) h hp l
  simpa only [univ_eq_attach,attach_image_val] using u

theorem growing_order (q : simultaneous n R C A) (cp : 0 < C) (m : 1 ≤ n)
    (s : 0 < σ) (k : 1 ≤ K) (up : (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ))
    (bound : C*(1+2*K)*Real.sqrt n < Real.log p) :
    rectified A ⌊Real.exp ((n:ℝ)^σ)⌋₊ := by
  let h := ⌊Real.exp ((n:ℝ)^σ)⌋₊
  have np : 0 < (n:ℝ) := by positivity
  have one : (1:ℝ) ≤ n := by exact_mod_cast m
  have b := Real.one_le_rpow one s.le
  have hh : 1 ≤ h := Nat.le_floor (by rw [Nat.cast_one];exact Real.one_le_exp (by positivity))
  apply rectify q hh
  have t : Real.log (2*h:ℝ) ≤ 2*(n:ℝ)^σ := by
    have a := Real.log_le_log (by positivity : 0 < (h:ℝ)) (Nat.floor_le (Real.exp_pos _).le)
    rw [Real.log_exp] at a
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have y := mul_le_mul up t (Real.log_nonneg (by linarith)) (by positivity)
  rw [mul_mul_mul_comm,← Real.rpow_add np,sub_add_cancel,← Real.sqrt_eq_rpow] at y
  linarith only [mul_le_mul_of_nonneg_left y cp.le,bound]
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
theorem midpoint (b : balanced A) (q : simultaneous n R C A) :
    Real.log p ≤ C*(Real.sqrt n + R*Real.log 4) := by
  by_contra! l
  have k : C*(Real.sqrt n+R*Real.log (2*(2:ℕ):ℝ)) < Real.log p := by norm_num; exact l
  obtain ⟨j,nj,_,inj,t⟩ := rectify (h:=2) q (by omega) k
  let L (x : A) := (j*x.val).valMinAbs
  letI : Nonempty A := b.1.to_subtype
  obtain ⟨x,_,m⟩ := exists_max_image univ L univ_nonempty
  obtain ⟨y,hy,z,hz,ne,e⟩ := b.2 _ x.property
  let u : A := ⟨y,hy⟩
  let v : A := ⟨z,hz⟩
  have g := (t (fun _ => x) ![u,v]).mp (by rw [Fin.sum_univ_two,Fin.sum_univ_two];exact e)
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at g
  change L x + L x = L u + L v at g
  have h : L u = L v := by linarith [m u (mem_univ _),m v (mem_univ _)]
  exact ne (congrArg Subtype.val (inj h))
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.torsion_diff
#print axioms Green27.Repair.Selected.balanced_bound
#print axioms Green27.Repair.Selected.least_prime
#print axioms Green27.Repair.Selected.rectify
#print axioms Green27.Repair.Selected.growing_order
#print axioms Green27.Repair.Selected.midpoint
end

/- Green27.RichHom -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
variable {M : Type} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
theorem finite_dual [Finite M] : Finite (M →ₗ[ℤ] ZMod p) :=
  Finite.of_injective (fun f : M →ₗ[ℤ] ZMod p => fun x => f x)
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem dual_size [Finite M] :
    Nat.card (M →ₗ[ℤ] ZMod p) ≤ Nat.card M := by
  letI : Fintype M := Fintype.ofFinite M
  letI : Fintype (M →ₗ[ℤ] ZMod p) := @Fintype.ofFinite _ (finite_dual p)
  let j (f : M →ₗ[ℤ] ZMod p) : Multiplicative M →* ℂ :=
    (ZMod.stdAddChar.compAddMonoidHom f.toAddMonoidHom).toMonoidHom
  have inj : Function.Injective j := by
    intro f g e
    apply LinearMap.ext
    intro x
    exact ZMod.injective_stdAddChar (DFunLike.congr_fun e (Multiplicative.ofAdd x))
  have t := ((linearIndependent_monoidHom (Multiplicative M) ℂ).comp j inj).fintype_card_le_finrank
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi,Fintype.card_multiplicative] using t

theorem dual_trivial [Finite M] (e : Nat.card M < p) :
    Nat.card (M →ₗ[ℤ] ZMod p) = 1 := by
  letI : Fintype M := Fintype.ofFinite M
  have n : (Fintype.card M : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt Fintype.card_pos (by simpa using e)
  have k (f : M →ₗ[ℤ] ZMod p) (x : M) : f x=0 := by
    have u := congrArg f (card_nsmul_eq_zero (x:=x))
    rw [map_nsmul,map_zero,nsmul_eq_mul] at u
    exact (mul_eq_zero.mp u).resolve_left n
  haveI : Subsingleton (M →ₗ[ℤ] ZMod p) :=
    ⟨fun f g => LinearMap.ext (fun x => (k f x).trans (k g x).symm)⟩
  exact Nat.card_unique

theorem hom_count [Module.Finite ℤ M] (ft : Finite (Submodule.torsion ℤ M)) :
    let r := finrank ℤ M
    let t := Nat.card (Submodule.torsion ℤ M)
    let u := Nat.card (M →ₗ[ℤ] ZMod p)
    p^r ≤ u ∧ u ≤ p^r*t ∧ (t < p → u = p^r) := by
  let T := Submodule.torsion ℤ M
  letI : Module.IsTorsionFree ℤ (M ⧸ T) := Submodule.QuotientTorsion.instIsTorsionFree
  letI : Module.Finite ℤ (M ⧸ T) := Module.Finite.of_surjective _ T.mkQ_surjective
  letI : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (M ⧸ T)
  letI : Finite T := ft
  letI : Finite (T →ₗ[ℤ] ZMod p) := finite_dual p
  let D := (M ⧸ T) →ₗ[ℤ] ZMod p
  let equiv := b.constr (M':=ZMod p) ℤ
  have d : Nat.card D = p^finrank ℤ M := by
    rw [← Nat.card_congr equiv.toEquiv,Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact congrArg (fun i : ℕ => p^i) (finrank_quotient_eq_of_le_torsion (M':=T) le_rfl)
  letI : Finite D := Finite.of_surjective _ equiv.surjective
  choose w hw using fun i => T.mkQ_surjective (b i)
  let l := b.constr ℤ w
  have s : T.mkQ.comp l = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply,l,Basis.constr_basis,hw]
    rfl
  let j (f : M →ₗ[ℤ] ZMod p) : D × (T →ₗ[ℤ] ZMod p) := (f.comp l, f.comp T.subtype)
  have inj : Function.Injective j := by
    intro f g h
    apply LinearMap.ext
    intro x
    have a : f (l (T.mkQ x)) = g (l (T.mkQ x)) :=
      DFunLike.congr_fun (congrArg Prod.fst h) (T.mkQ x)
    have u : x-l (T.mkQ x) ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,
        ← LinearMap.comp_apply,s]
      exact sub_self _
    have z : f (x-l (T.mkQ x)) = g (x-l (T.mkQ x)) :=
      DFunLike.congr_fun (congrArg Prod.snd h) ⟨_,u⟩
    rw [map_sub,map_sub,a] at z
    exact sub_left_inj.mp z
  haveI : Finite (M →ₗ[ℤ] ZMod p) := Finite.of_injective _ inj
  have ub := Nat.card_le_card_of_injective j inj
  rw [Nat.card_prod,d] at ub
  have lo : p^finrank ℤ M ≤ Nat.card (M →ₗ[ℤ] ZMod p) := by
    rw [← d]
    apply Nat.card_le_card_of_injective (fun f : D => f.comp T.mkQ)
    intro f g eq
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := T.mkQ_surjective x
    exact DFunLike.congr_fun eq x
  exact ⟨lo,ub.trans (Nat.mul_le_mul_left _ (dual_size p)),fun h =>
    le_antisymm (by rwa [dual_trivial p h,Nat.mul_one] at ub) lo⟩
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
variable {L : Type} [AddCommGroup L]
def homs (S : Finset G) (L : Type) [AddCommGroup L] :=
  {b : S → L | ∀ x y u v : S, x.val+y.val=u.val+v.val → b x+b y=b u+b v}

def toMap (S : Finset G) (f : U₂ S →ₗ[ℤ] L) : homs S L :=
  ⟨fun x => f (gen (freimanR S) x),fun x y u v e => by
    rw [← map_add,← map_add,freiman_iff.mp (valid (freimanR S)) x y u v e]⟩

theorem hom_bij (S : Finset G) : Function.Bijective (toMap (L:=L) S) := by
  constructor
  · intro f g h
    have k (i) : f (gen (freimanR S) i)=g (gen (freimanR S) i) :=
      congrFun (congrArg Subtype.val h) i
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := (rel (freimanR S)).mkQ_surjective x
    rw [← expand]
    simp only [map_sum,map_zsmul,k]
  intro b
  let F : (S → ℤ) →ₗ[ℤ] L :=
    { toFun := fun w => ∑ i, w i • b.val i
      map_add' := by intro u v;simp [add_smul,sum_add_distrib]
      map_smul' := by intro c u;simp [Finset.smul_sum,mul_smul] }
  have z : rel (freimanR S) ≤ F.ker := Submodule.span_le.mpr
    (fun a ha => LinearMap.mem_ker.mpr (freiman_iff.mpr b.property a ha))
  refine ⟨(rel (freimanR S)).liftQ F z,Subtype.ext ?_⟩
  funext i
  change F (pulse i 1) = b.val i
  simp [F,pulse,ite_smul]

theorem freiman_count (q : simultaneous n R C S) (p : ℕ) [Fact p.Prime] :
    let r := finrank ℤ (U₂ S)
    let m := (homs S (ZMod p)).ncard
    p^r ≤ m ∧ (m:ℝ) ≤ (p:ℝ)^r*Real.exp (C*Real.sqrt n) ∧
      (Real.exp (C*Real.sqrt n) < p → m=p^r) := by
  letI : Module.Finite ℤ (U₂ S) := Module.Finite.of_surjective _ (rel (freimanR S)).mkQ_surjective
  let T := Submodule.torsion ℤ (U₂ S)
  letI : Finite T := q.2.2.1
  have e : (homs S (ZMod p)).ncard = Nat.card (U₂ S →ₗ[ℤ] ZMod p) := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective _ (hom_bij S))).symm
  have a : (Nat.card T:ℝ) ≤ Real.exp (C*Real.sqrt n) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast Nat.card_pos)).mp q.2.2.2.1
  obtain ⟨lo,hi,eq⟩ := hom_count (M:=U₂ S) p q.2.2.1
  dsimp only
  rw [e]
  refine ⟨lo,?_,fun t => eq (by exact_mod_cast a.trans_lt t)⟩
  exact le_trans (by exact_mod_cast hi)
    (mul_le_mul_of_nonneg_left a (show 0 ≤ (p:ℝ)^(finrank ℤ (U₂ S)) by positivity))

theorem dissociated_bound (q : simultaneous n R C S) (p : 0 < C) (m : 1 ≤ n)
    (sz : S.card ≤ n) (s : 0 < σ) (k : 1 ≤ K)
    (up : (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ)) {D : Finset G} (d : D ⊆ S) (u : dissociated D) :
    (D.card:ℝ) ≤ (C*(1+K*(1+1/σ))/Real.log 2)*Real.sqrt n := by
  have e := diss_bound p m sz q.1 d u
  have np : (0:ℝ) < n := by positivity
  have one : (1:ℝ) ≤ n := by exact_mod_cast m
  have l : Real.log (2*n:ℝ) ≤ (n:ℝ)^σ*(1+1/σ) := by
    rw [Real.log_mul (by norm_num) np.ne']
    rw [show (n:ℝ)^σ*(1+1/σ)=(n:ℝ)^σ+(n:ℝ)^σ/σ by ring]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      Real.log_le_rpow_div np.le s,Real.one_le_rpow one s.le]
  have x := mul_le_mul up l (Real.log_nonneg (by linarith)) (by positivity)
  rw [← mul_assoc _ (_^σ),mul_assoc K,← Real.rpow_add np,sub_add_cancel,
    ← Real.sqrt_eq_rpow] at x
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith only [e,mul_le_mul_of_nonneg_left x p.le]
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.dual_size
#print axioms Green27.Repair.Selected.hom_count
#print axioms Green27.Repair.Selected.hom_bij
#print axioms Green27.Repair.Selected.freiman_count
#print axioms Green27.Repair.Selected.dissociated_bound
end

/- Green27.LayerProjection -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Layers
open Selected Module Geometry
variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G] {S : Finset G}
def sumset (S : Finset G) (h : ℕ) : Finset G :=
  univ.image fun t : Sym S h => ((t : Multiset S).map Subtype.val).sum

variable {J : Finset I} {b : G →+ (I → ℤ)} {w : J → S}

theorem record (e : ∀ i : J, b (w i).val=basis i.val)
    (t : Multiset J) (j : J) :
    b ((t.map (fun i => (w i).val)).sum) j.val = (t.count j:ℤ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,Pi.add_apply,e,ih,Multiset.count_cons]
    by_cases n : j=a
    · subst a;simp [basis,add_comm]
    simp [basis,n,show a.val ≠ j.val from fun k => n (Subtype.ext k.symm)]

theorem projections (e : ∀ i : J, b (w i).val=basis i.val) (h : ℕ) :
    (J.card+h-1).choose h ≤ (sumset S h).card := by
  let f (t : Sym J h) := (((t : Multiset J).map fun i => (w i).val).sum)
  have inj : Function.Injective f := by
    intro p q eq
    apply Sym.ext
    apply Multiset.ext.mpr
    intro j
    have v : b (f p) j.val = b (f q) j.val := by rw [eq]
    unfold f at v
    rw [record e,record e] at v
    exact_mod_cast v
  have s : univ.image f ⊆ sumset S h := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨Sym.map w t,mem_univ _,by rw [Sym.coe_map,Multiset.map_map];rfl⟩
  have k := card_le_card s
  rw [card_image_of_injective _ inj,card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] at k
  exact k

theorem projection_rank (e : ∀ i : J, b (w i).val=basis i.val) :
    J.card ≤ finrank ℤ (U₂ S) := by
  let L (v : J → ℝ) (x : S) := ∑ j : J, (b x.val j.val:ℝ)*v j
  have h (v : J → ℝ) : L v ∈ space (freimanR S) := by
    rintro a ⟨x,y,u,t,m,rfl⟩
    have eq := pulse_form (L v) x y u t
    simp only [zsmul_eq_mul] at eq
    rw [eq]
    have k := congrArg b m
    rw [map_add,map_add] at k
    have p (i : J) : (b x.val i.val:ℝ)+(b y.val i.val:ℝ) =
        (b u.val i.val:ℝ)+(b t.val i.val:ℝ) := by
      exact_mod_cast (show b x.val i.val + b y.val i.val = b u.val i.val + b t.val i.val
        from congrFun k i.val)
    have r : L v x + L v y = L v u + L v t := by
      unfold L; rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul,p,add_mul]
    rw [r];abel
  let T : (J → ℝ) →ₗ[ℝ] space (freimanR S) :=
    { toFun v := ⟨L v,h v⟩
      map_add' x y := by apply Subtype.ext;funext i;simp [L,mul_add,sum_add_distrib]
      map_smul' s v := by
        apply Subtype.ext;funext i
        simp [L,mul_sum,mul_left_comm] }
  have t (v : J → ℝ) (i : J) : (T v).val (w i) = v i := by
    change L v (w i) = _
    simp [L,e,basis,← Subtype.ext_iff,ite_mul]
  have inj : Function.Injective T := by
    intro v u a
    funext i
    rw [← t v,← t u,a]
  have k := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at k
  rw [Universal.rank_eq];exact k
end Layers

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
open Selected Module
variable [Fintype I] [Fintype K]
def met (c : I → K) (S : Finset ((I → ℤ) × K × K)) :=
  univ.filter fun i => ∃ x, point c (i,x) ∈ S

theorem projection_bounds {S : Finset ((I → ℤ) × K × K)} (sub : S ⊆ set c)
    {θ : ℝ} (pos : 0 < θ) (dense : θ*(set c).card ≤ (S.card:ℝ)) :
    let s := (met c S).card
    θ*Fintype.card I ≤ (s:ℝ) ∧ s ≤ finrank ℤ (U₂ S) ∧
    ∀ h : ℕ, (s+h-1).choose h ≤ (sumset S h).card := by
  intro s
  let J := met c S
  have a : S ⊆ (J ×ˢ (univ : Finset K)).image (point c) := by
    intro z hz
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp (sub hz)
    exact mem_image.mpr ⟨(i,x),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,x,hz⟩,mem_univ _⟩,rfl⟩
  have sz := (card_le_card a).trans card_image_le
  rw [card_product,card_univ] at sz
  have k : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have sel (i : J) : ∃ z : S, z.val.1=basis i.val := by
    obtain ⟨x,m⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨_,m⟩,rfl⟩
  choose w hw using sel
  let b := AddMonoidHom.fst (I → ℤ) (K × K)
  refine ⟨?_,projection_rank (b:=b) hw,projections (b:=b) hw⟩
  apply le_of_mul_le_mul_right _ k
  rw [size,Nat.cast_mul] at dense
  rw [mul_assoc]
  exact dense.trans (by exact_mod_cast sz)

theorem many_sums {d s Q : ℕ} (s1 : 1 ≤ s) (sd : s ≤ d) :
    Q^(s-1) ≤ (s+d*Q-1).choose (d*Q) := by
  rw [Nat.choose_symm_of_eq_add (show s+d*Q-1=d*Q+(s-1) by omega)]
  have k := Nat.pow_le_choose (α:=ℝ) (s-1) (s+d*Q-1)
  rw [show s+d*Q-1+1-(s-1) = d*Q+1 by omega] at k
  have a : (s-1).factorial ≤ d^(s-1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have m : Q^(s-1)*(s-1).factorial ≤ (d*Q+1)^(s-1) := by
    refine (Nat.mul_le_mul_left _ a).trans ?_
    rw [← mul_pow,mul_comm Q]
    exact Nat.pow_le_pow_left (by omega) _
  have u : (Q:ℝ)^(s-1) ≤ ((↑(d*Q+1:ℕ):ℝ)^(s-1))/(s-1).factorial :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast m)
  exact_mod_cast u.trans k

theorem log_obstruction {S : Finset ((I → ℤ) × K × K)} (sub : S ⊆ set c)
    {θ : ℝ} (pos : 0 < θ) (dense : θ*(set c).card ≤ (S.card:ℝ))
    (d : 1 ≤ Fintype.card I) :
    (θ*Fintype.card I-1)*Real.log (Fintype.card K) ≤
      Real.log ((sumset S (Fintype.card I * Fintype.card K)).card:ℝ) := by
  obtain ⟨a,_,h⟩ := projection_bounds sub pos dense
  let s := (met c S).card
  have y : 1 ≤ s := Nat.succ_le_of_lt (by
    exact_mod_cast (show (0:ℝ) < s from lt_of_lt_of_le (by positivity) a))
  have v := (many_sums (Q:=Fintype.card K) y (card_le_univ _)).trans (h _)
  have z : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have k := Real.log_le_log (show 0 < (Fintype.card K:ℝ)^(s-1) by positivity)
    (show (Fintype.card K:ℝ)^(s-1) ≤ ((sumset S (Fintype.card I * Fintype.card K)).card:ℝ)
      by exact_mod_cast v)
  rw [Real.log_pow,Nat.cast_sub y,Nat.cast_one] at k
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub a (le_refl (1:ℝ))) (Real.log_nonneg z)) k
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Layers.projections
#print axioms Green27.Repair.Layers.projection_rank
#print axioms Green27.Repair.Layers.projection_bounds
#print axioms Green27.Repair.Layers.many_sums
#print axioms Green27.Repair.Layers.log_obstruction
end
