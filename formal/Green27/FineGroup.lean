import Green27.FineGrowth
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Algebra.Module.PID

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
