import Green27.LiftDiff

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
namespace Model
variable (M : Model I G Q)
theorem sum_box {X : Type} (w : X → Site I Q) (T : Multiset X)
    (h : T.card ≤ Fintype.card I * Q) :
    box (radix (Fintype.card I) Q) ((T.map (fun i => M.lift (w i))).sum) := by
  intro i
  rw [map_multiset_sum,Multiset.map_map]
  let a := fun x => coord I i (M.lift (w x))
  change inside _ (T.map a).sum
  unfold inside
  constructor
  · apply Multiset.sum_nonneg
    intro v hv
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hv
    exact (M.bound _ _).1
  have u : (T.map a).sum ≤ (T.map a).card • (2*(Q:ℤ)) := by
    apply Multiset.sum_le_card_nsmul
    intro v hv
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hv
    exact (M.bound _ _).2
  rw [Multiset.card_map,nsmul_eq_mul] at u
  have t : (T.card:ℤ) ≤ Fintype.card I*(Q:ℤ) := by exact_mod_cast h
  unfold radix;push_cast
  linarith only [u,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg Q (α:=ℤ)),
    show (0:ℤ) ≤ Fintype.card I*(Q:ℤ)*Q by positivity]

def support (S : Finset G) := (univ : Finset I).filter fun i => ∃ x, M.image (i,x) ∈ S

theorem hit {S : Finset G} (sub : S ⊆ M.A) (θ : ℝ)
    (dense : θ*M.A.card ≤ (S.card:ℝ)) : θ*Fintype.card I ≤ ((M.support S).card:ℝ) := by
  have h : S ⊆ ((M.support S) ×ˢ (univ : Finset (ZMod Q))).image M.image := by
    intro z hz
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp (sub hz)
    exact mem_image.mpr ⟨(i,x),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,x,hz⟩,mem_univ _⟩,rfl⟩
  have sz := (card_le_card h).trans card_image_le
  rw [card_product,card_univ,ZMod.card] at sz
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q by exact_mod_cast (Fact.out : Q.Prime).pos)
  rw [M.card,Nat.cast_mul] at dense
  rw [mul_assoc]
  exact dense.trans (by exact_mod_cast sz)

theorem many (S : Finset G) (h : ℕ) (cap : h ≤ M.A.card) :
    ((M.support S).card+h-1).choose h ≤ (sumset S h).card := by
  let J := M.support S
  have sel (i : J) : ∃ y, M.image (i.val,y) ∈ S := (mem_filter.mp i.property).2
  choose y hy using sel
  let w (i : J) := (i.val,y i)
  let u (i : J) : S := ⟨M.image (w i),hy i⟩
  let f (t : Sym J h) := ((t : Multiset J).map fun i => M.lift (w i)).sum
  let g (t : Sym J h) := M.encode (f t)
  have inj : Function.Injective g := by
    intro a b e
    have p (t : Sym J h) : box (radix (Fintype.card I) Q) (f t) :=
      M.sum_box w _ (by rw [Sym.card_coe]; rwa [M.card] at cap)
    have z := M.exactOn (f a) (f b) (p a) (p b) e
    let π := AddMonoidHom.fst (I → ℤ) (ℤ × ℤ)
    have cnt (t : Multiset J) (j : J) :
        π (t.map fun i => M.lift (w i)).sum j.val = (t.count j:ℤ) := by
      induction t using Multiset.induction_on with
      | empty => simp
      | @cons a T ih =>
        rw [Multiset.map_cons,Multiset.sum_cons,map_add,Pi.add_apply,
          show π (M.lift (w a))=basis a.val from rfl,ih,Multiset.count_cons]
        by_cases n : j=a
        · subst a;simp [basis,add_comm]
        simp [basis,n,show a.val ≠ j.val from fun k => n (Subtype.ext k.symm)]
    apply Sym.ext
    apply Multiset.ext.mpr
    intro j
    have e : π (f a) j.val = π (f b) j.val := by rw [z]
    unfold f at e
    rw [cnt,cnt] at e
    exact_mod_cast e
  have sub : univ.image g ⊆ sumset S h := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨Sym.map u t,mem_univ _,?_⟩
    unfold g f
    rw [Sym.coe_map,Multiset.map_map,map_multiset_sum,Multiset.map_map]
    rfl
  have e := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] at e
  exact e
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.hit
#print axioms Green27.Repair.Robust.Coding.Model.many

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
def specification (A : Finset G) (Q d : ℕ) :=
  A.card=d*Q ∧
  (∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+x=u+v → x=u ∧ x=v) ∧
  (∀ x ∈ A, A.card ≤ 1000*(A.filter (Additive.repeated A x)).card) ∧
  Additive.differences A d ∧
  (∃ v, v ≠ 0 ∧ d ≤ 16*(Selected.freq A v).card) ∧
  ∀ h : ℕ, 1 ≤ h → h ≤ A.card → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
      (h+⌈θ*d⌉₊-1).choose (⌈θ*d⌉₊-1) ≤ (sumset S h).card

theorem Model.spec [Nonempty I] (M : Model I G Q) (q : 5 ≤ Q) :
    specification M.A Q (Fintype.card I) := by
  refine ⟨M.card,M.diagonal,M.partners_min q,M.upper,M.lower,?_⟩
  intro h hp cap θ tp tu S sub dense
  have t := M.hit sub θ dense
  have l := Nat.ceil_le.mpr t
  have dp := M.layers
  have a : 1 ≤ ⌈θ*Fintype.card I⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [Nat.choose_symm_of_eq_add (show h+⌈θ*Fintype.card I⌉₊-1 =
    (⌈θ*Fintype.card I⌉₊-1)+h by omega)]
  exact (Nat.choose_le_choose h (by omega : h+⌈θ*Fintype.card I⌉₊-1 ≤
    (M.support S).card+h-1)).trans (M.many S h cap)

def IntegerTarget : Prop :=
  ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
    ∀ d : ℕ, 2 ≤ d → d ≤ (Q-1)/2 →
      (∃ A : Finset ℤ, specification A Q d) ∧
      ∀ (p : ℕ) [Fact p.Prime], (4*(d*Q)*Q+1)^(d+2) < p →
        ∃ A : Finset (ZMod p), specification A Q d

theorem integer_lifts : IntegerTarget := by
  obtain ⟨N,u⟩ := RandomLift.union_small
  refine ⟨max 5 N,?_⟩
  intro Q prime h d lo hi
  obtain ⟨a,b⟩ := max_le_iff.mp h
  haveI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let c := coeff Q d
  have adm : Admissible c := coefficients a hi
  have l : 2 ≤ Fintype.card (Fin d) := by simpa
  obtain ⟨s,t⟩ := RandomLift.simultaneous adm (by rw [Fintype.card_fin];omega) (u Q b)
  let B := radix (Fintype.card (Fin d)) Q
  have bp : 0 < B := by unfold B radix;omega
  constructor
  · obtain ⟨F,r,_⟩ := code (Fin d) B bp
    let M : Model (Fin d) ℤ Q := ⟨c,adm,s,t,F,r,l⟩
    exact ⟨M.A,by simpa using M.spec a⟩
  intro p pr k
  obtain ⟨F,r⟩ := code_mod (Fin d) B p bp (by simpa [B,radix] using k)
  let M : Model (Fin d) (ZMod p) Q := ⟨c,adm,s,t,F,r,l⟩
  exact ⟨M.A,by simpa using M.spec a⟩
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.spec
#print axioms Green27.Repair.Robust.Coding.integer_lifts
