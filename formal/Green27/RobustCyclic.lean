import Green27.RobustPacking

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected
variable {Q : ℕ} [NeZero Q]
def root (x : ZMod Q) := circle ((x.valMinAbs:ℝ)/Q)
theorem root_norm (x : ZMod Q) : ‖root x‖=1 := unit _
theorem root_add (x y : ZMod Q) : root (x+y)=root x*root y := by
  let d := (x+y).valMinAbs - x.valMinAbs - y.valMinAbs
  have z : (d:ZMod Q) = 0 := by unfold d;push_cast;ring
  obtain ⟨k,h⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d Q).mp z
  have r := congrArg (Int.cast : ℤ → ℝ) h
  unfold d at r;push_cast at r
  have p : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have t : ((x+y).valMinAbs:ℝ)/Q = x.valMinAbs/Q + y.valMinAbs/Q + (k:ℝ) := by
    field_simp;linarith
  unfold root;rw [t,circle_add,circle_int,mul_one,circle_add]

theorem root_apart (x y : ZMod Q) (n : x ≠ y) :
    1/(Q:ℝ) ≤ ‖root x-root y‖ := by
  let a := (x-y).valMinAbs
  have p : 0 < (Q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have l : 2*|a| ≤ (Q:ℤ) := by
    rw [← Int.natCast_natAbs]
    have h : a.natAbs ≤ Q/2 := ZMod.natAbs_valMinAbs_le _
    omega
  have u : a ≠ 0 := by
    intro e
    have m := congrArg (fun i : ℤ => (i:ZMod Q)) e
    simp [a] at m
    exact n (sub_eq_zero.mp m)
  have t : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (by have := abs_pos.mpr u;omega : (1:ℤ) ≤ |a|)
  have b : |(a:ℝ)/Q| ≤ 1/2 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [show 2*|(a:ℝ)| ≤ Q by exact_mod_cast l]
  have k := chord_lower b
  change _ ≤ ‖root (x-y)-1‖ at k
  have e : (root (x-y)-1)*root y=root x-root y := by
    rw [sub_mul,one_mul,← root_add,sub_add_cancel]
  rw [← e,norm_mul,root_norm,mul_one]
  refine le_trans ?_ k
  rw [abs_div,abs_of_pos p,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) p.le

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
def badPartners (f : A → ZMod Q) (x : A) :=
  univ.filter fun y : A => x ≠ y ∧ ∃ u v : A, u ≠ v ∧
    x.val+y.val=u.val+v.val ∧ f x+f y ≠ f u+f v
def partners (A : Finset G) (x : A) := (A.filter (Additive.repeated A x.val)).card
def maps (A : Finset G) (Q : ℕ) [NeZero Q] (c : ℝ) :=
  (univ : Finset (A → ZMod Q)).filter fun f =>
    ∀ x, ((badPartners f x).card:ℝ) ≤ c*partners A x / Real.log A.card
def encode (f : A → ZMod Q) (x : A) := root (f x)

variable [DecidableEq E] (F : Frame A E)
theorem flags (eq : ∀ x, ∀ e ∈ F.star x, x.val+(F.y x e).val=(F.u x e).val+(F.v x e).val)
    (f : A → ZMod Q) (x) (e) (h : e ∈ F.star x) :
    flag F.sys (signs A E) (ones A E) (encode f) x e ≤
      if F.y x e ∈ badPartners f x then 1 else 0 := by
  have d := F.distinct x e h
  unfold flag
  split
  · split <;> norm_num
  rename_i ne
  have t : F.y x e ∈ badPartners f x := by
    refine mem_filter.mpr ⟨mem_univ _,d.1,F.u x e,F.v x e,d.2.2.2.2.2,eq x e h,?_⟩
    intro r
    have z := congrArg root r
    rw [root_add,root_add] at z
    apply ne
    change root (f x)=1*conj (root (f (F.y x e)))*root (f (F.u x e))*root (f (F.v x e))
    rw [← Complex.inv_eq_conj (root_norm _),one_mul,mul_assoc,← z]
    have nz := nz (root_norm (f (F.y x e)))
    field_simp
  rw [if_pos t]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.root_apart
#print axioms Green27.Repair.Robust.flags

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
variable [DecidableEq E] (F : Frame A E)
theorem error_transfer {Q : ℕ} [NeZero Q]
    (eq : ∀ x, ∀ e ∈ F.star x, x.val+(F.y x e).val=(F.u x e).val+(F.v x e).val)
    {δ c : ℝ} (p : 0 < δ) (cp : 0 < c) (a : 2 ≤ A.card)
    (d : F.minimum (δ*A.card/4)) {f : A → ZMod Q} (hf : f ∈ maps A Q (c*δ/8)) :
    sparse F.sys (signs A E) (ones A E) (c/Real.log A.card) (encode f) := by
  have np : 0 < (A.card:ℝ) := by positivity
  have l := Real.log_pos (show (1:ℝ)<A.card by exact_mod_cast a)
  refine ⟨fun _ => root_norm _,fun x => ?_⟩
  let U := (F.star x).filter fun e => F.y x e ∈ badPartners f x
  have m : U.card ≤ 2*(badPartners f x).card := by
    apply card_le_mul_card_image_of_maps_to (f:=F.y x) (fun _ h => (mem_filter.mp h).2)
    intro y _
    refine le_trans (card_le_card ?_) (F.twice x y)
    intro j h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have k : (partners A x:ℝ) ≤ A.card := Nat.cast_le.mpr (card_filter_le _ _)
  have b := (mem_filter.mp hf).2 x
  have r : (U.card:ℝ) ≤ 2*(c*δ/8*A.card/Real.log A.card) :=
    le_trans (by exact_mod_cast m : (U.card:ℝ) ≤ 2*(badPartners f x).card)
      (mul_le_mul_of_nonneg_left (b.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left k (by positivity)) l.le)) (by norm_num))
  refine (F.event (by positivity) d x _ _ (flags F eq f x)).trans ?_
  refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
  exact le_of_eq (by field_simp;ring)

theorem map_separated {Q : ℕ} [NeZero Q] (B : Finset (A → ZMod Q)) :
    separated (V:=↥A) (↑(B.image encode)) (1/(Q:ℝ)) := by
  intro x hx y hy n
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  have ne : v ≠ u := fun e => n (congrArg _ e)
  obtain ⟨i,p⟩ := Function.ne_iff.mp ne
  exact ⟨i,root_apart _ _ p⟩

theorem encode_inj {Q : ℕ} [NeZero Q] :
    Function.Injective (encode (A:=A) (Q:=Q)) := by
  intro f g e
  funext i
  by_contra n
  have a := root_apart _ _ n
  change 1/(Q:ℝ) ≤ ‖encode f i-encode g i‖ at a
  rw [e,sub_self,norm_zero] at a
  have pos := Nat.pos_of_ne_zero (NeZero.ne Q)
  exact (by positivity : 0 < 1/(Q:ℝ)).not_ge a
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.error_transfer
#print axioms Green27.Repair.Robust.map_separated
