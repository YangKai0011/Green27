import Green27.RichProfile
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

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
