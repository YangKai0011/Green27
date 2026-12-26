import Green27.LiftChoice

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
def inside (B : ℤ) (x : ℤ) := 0 ≤ x ∧ x < B

theorem positional (B : ℤ) (pos : 0 < B) (π : I → G →+ ℤ) (S : Finset I) :
    ∃ F : G →+ ℤ, (∀ x, (∀ i ∈ S, inside B (π i x)) → inside (B^S.card) (F x)) ∧
      ∀ x y, (∀ i ∈ S, inside B (π i x)) → (∀ i ∈ S, inside B (π i y)) →
      F x=F y → ∀ i ∈ S, π i x=π i y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [inside],by simp⟩
  | @insert a T n ih =>
    obtain ⟨F,p,q⟩ := ih
    refine ⟨π a + B • F,?_,?_⟩
    · intro x h
      obtain ⟨k,l⟩ := p x (fun i m => h i (mem_insert_of_mem m))
      obtain ⟨r,s⟩ := h a (mem_insert_self _ _)
      rw [card_insert_of_notMem n,pow_succ']
      change inside _ (π a x+B*F x)
      have u : F x+1 ≤ B^T.card := by omega
      exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left u pos.le]⟩
    intro x y h k e
    change π a x+B*F x=π a y+B*F y at e
    obtain ⟨c,d⟩ := h a (mem_insert_self _ _)
    obtain ⟨r,s⟩ := k a (mem_insert_self _ _)
    have t : F x=F y := by
      rcases lt_trichotomy (F x) (F y) with v|v|v
      · linarith [mul_le_mul_of_nonneg_left (show F x+1 ≤ F y by omega) pos.le]
      · exact v
      linarith [mul_le_mul_of_nonneg_left (show F y+1 ≤ F x by omega) pos.le]
    intro i m
    rcases mem_insert.mp m with rfl|m
    · rw [t] at e;exact add_right_cancel e
    exact q x y (fun i m => h i (mem_insert_of_mem m)) (fun i m => k i (mem_insert_of_mem m)) t _ m

abbrev Vec (I : Type) := (I → ℤ) × ℤ × ℤ
def coord (I : Type) : Option (Option I) → Vec I →+ ℤ
  | none => (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd _ _)
  | some none => (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd _ _)
  | some (some i) => ⟨⟨fun x => x.1 i,rfl⟩,fun _ _ => rfl⟩

def box (B : ℕ) (x : Vec I) := ∀ i, inside B (coord I i x)
def faithful (B : ℕ) (f : Vec I →+ G) :=
  ∀ x y, box B x → box B y → f x=f y → x=y

theorem code (I : Type) [DecidableEq I] [Fintype I] (B : ℕ) (p : 0 < B) :
    ∃ F : Vec I →+ ℤ, faithful B F ∧
      ∀ x, box B x → inside ((B:ℤ)^(Fintype.card I+2)) (F x) := by
  obtain ⟨F,h,u⟩ := positional B (by positivity) (coord I) univ
  refine ⟨F,?_,?_⟩
  · intro x y c d e
    have t := u x y (fun i _ => c i) (fun i _ => d i) e
    exact Prod.ext (funext fun i => t (some (some i)) (mem_univ _))
      (Prod.ext (t (some none) (mem_univ _)) (t none (mem_univ _)))
  intro x m
  simpa only [card_univ,Fintype.card_option,add_assoc] using h x (fun i _ => m i)

theorem code_mod (I : Type) [DecidableEq I] [Fintype I] (B p : ℕ) (bp : 0 < B)
    (l : B^(Fintype.card I+2) < p) : ∃ F : Vec I →+ ZMod p, faithful B F := by
  obtain ⟨F,f,t⟩ := code I B bp
  refine ⟨(Int.castAddHom (ZMod p)).comp F,?_⟩
  intro x y a b e
  apply f _ _ a b
  change ((F x : ℤ) : ZMod p) = (F y : ZMod p) at e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (F x-F y) p).mp (by rw [Int.cast_sub,e,sub_self])
  have m : (B:ℤ)^(Fintype.card I+2) < p := by exact_mod_cast l
  obtain ⟨hx,hx'⟩ := t x a
  obtain ⟨hy,hy'⟩ := t y b
  have g : |F x-F y| < (p:ℤ) := by rw [abs_lt];omega
  obtain ⟨k,hk⟩ := d
  rcases lt_trichotomy k 0 with k0|k0|k0
  · nlinarith [show k ≤ -1 by omega,neg_le_abs (F x-F y)]
  · rw [k0,mul_zero] at hk;exact sub_eq_zero.mp hk
  nlinarith [show 1 ≤ k by omega,le_abs_self (F x-F y)]
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.positional
#print axioms Green27.Repair.Robust.Coding.code
#print axioms Green27.Repair.Robust.Coding.code_mod

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
open Layers RandomLift
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
variable {Q : ℕ} [Fact Q.Prime]
def radix (d Q : ℕ) := 4*(d*Q)*Q+1
structure Model (I G : Type) [DecidableEq I] [Fintype I] [AddCommGroup G] (Q : ℕ) [Fact Q.Prime] where
  c : I → ZMod Q
  adm : Admissible c
  bits : Site I Q → Bit
  enough : RandomLift.enough c bits
  encode : Vec I →+ G
  exactOn : faithful (radix (Fintype.card I) Q) encode
  layers : 2 ≤ Fintype.card I

namespace Model
variable (M : Model I G Q)
def lift (x : Site I Q) := val M.c M.bits x
def image (x : Site I Q) := M.encode (M.lift x)
def A := univ.image M.image

theorem bound (x : Site I Q) (i) : 0 ≤ coord I i (M.lift x) ∧ coord I i (M.lift x) ≤ 2*Q := by
  rcases i with _|_|i
  · exact ⟨(digit_spec _ _).1,(digit_spec _ _).2.1.le⟩
  · exact ⟨(digit_spec _ _).1,(digit_spec _ _).2.1.le⟩
  change 0 ≤ basis x.1 i ∧ basis x.1 i ≤ 2*Q
  have p := (Fact.out : Q.Prime).pos
  unfold basis;split <;> omega

theorem addbox (x y : Site I Q) : box (radix (Fintype.card I) Q) (M.lift x+M.lift y) := by
  intro i
  rw [map_add]
  have a := M.bound x i
  have b := M.bound y i
  have n : (1:ℤ) ≤ Fintype.card I * (Q:ℤ) := by
    have l : (1:ℤ) ≤ Fintype.card I := by exact_mod_cast (Nat.le_of_succ_le M.layers)
    exact one_le_mul_of_one_le_of_one_le l (by exact_mod_cast (Fact.out : Q.Prime).pos)
  unfold inside radix
  push_cast
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_right n (Nat.cast_nonneg Q (α:=ℤ))]

def back (I : Type) (Q : ℕ) : Vec I →+ (I → ℤ) × ZMod Q × ZMod Q where
  toFun x := (x.1,x.2.1,x.2.2)
  map_zero' := by simp
  map_add' := by intro x y;simp

theorem project (x : Site I Q) : back I Q (M.lift x) = point M.c x := by
  exact Prod.ext rfl (Prod.ext (digit_spec _ _).2.2 (digit_spec _ _).2.2)

theorem reflect {x y u v : Site I Q} (e : M.image x+M.image y=M.image u+M.image v) :
    point M.c x+point M.c y=point M.c u+point M.c v := by
  unfold image at e
  rw [← map_add,← map_add] at e
  have a := congrArg (back I Q) (M.exactOn _ _ (M.addbox x y) (M.addbox u v) e)
  simpa only [map_add,M.project] using a

theorem inj : Function.Injective M.image := by
  intro x y e
  exact Layers.injective M.c (add_right_cancel (M.reflect (congrArg (· + M.image x) e)))
theorem card : M.A.card = Fintype.card I*Q := by
  rw [A,card_image_of_injective _ M.inj,card_univ,Fintype.card_prod,ZMod.card]
theorem mem (x : Site I Q) : M.image x ∈ M.A := mem_image_of_mem _ (mem_univ _)

theorem diagonal (z) (hz : z ∈ M.A) (u) (hu : u ∈ M.A) (v) (hv : v ∈ M.A)
    (eq : z+z=u+v) : z=u ∧ z=v := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨k,y⟩,_,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨l,w⟩,_,rfl⟩ := mem_image.mp hv
  rcases within M.adm (M.reflect eq) with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨congrArg _ a,congrArg _ b⟩
  exact ⟨congrArg _ b,congrArg _ a⟩
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.reflect
#print axioms Green27.Repair.Robust.Coding.Model.diagonal
