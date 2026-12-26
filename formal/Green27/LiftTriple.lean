import Green27.LiftRandom

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
open Layers
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K] [DecidableEq K]
variable {c : I → K} {i j : I} {x y : K}
def Y (c : I → K) (i j : I) (x : K) := univ.erase (c i*x/c j)
def left (c : I → K) (i j : I) (x y : K) := (i,flipX (c i) (c j) x y)
def right (c : I → K) (i j : I) (x y : K) := (j,flipY (c i) (c j) x y)
def triple (c : I → K) (i j : I) (x y : K) :=
  ({(j,y),left c i j x y,right c i j x y} : Finset (I × K))
theorem nofix (h : Admissible c) (k : y ∈ Y c i j x) :
    flipX (c i) (c j) x y ≠ x ∧ flipY (c i) (c j) x y ≠ y := by
  have n : c i*x ≠ c j*y := fun a => (mem_erase.mp k).1
    ((eq_div_iff (h.nonzero j)).mpr ((mul_comm _ _).trans a.symm))
  have e := mt (flip_eq h i j x y).mp n
  exact ⟨e,fun k => e (by unfold flipY at k;linear_combination -k)⟩

theorem conflict (h : Admissible c) (n : i ≠ j) (x y : K) :
    ((Y c i j x).filter fun z => ¬ Disjoint (triple c i j x y) (triple c i j x z)).card ≤ 3 := by
  let a := flipX (c i) (c j) x
  let b := flipY (c i) (c j) x
  have fa : Function.Injective a := by
    intro u v e
    unfold a flipX at e
    have p := (div_left_inj' (h.sums i j)).mp (sub_left_inj.mp e)
    exact add_left_cancel (mul_left_cancel₀ (mul_ne_zero h.two (h.nonzero j)) p)
  have fb : Function.Injective b := by
    intro u v e
    unfold b flipY flipX at e
    have p := h.sums i j
    field_simp at e
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (c i-c j)*(u-v)=0 by linear_combination e)).resolve_left
    exact sub_ne_zero.mpr (h.inj.ne n)
  let T := (Y c i j x).filter fun z => b z=y
  have u : T.card ≤ 1 := card_le_one.mpr fun _ a _ d =>
    fb ((mem_filter.mp a).2.trans (mem_filter.mp d).2.symm)
  refine (card_le_card (t:=insert y (insert (b y) T)) ?_).trans
    ((card_insert_le _ _).trans (by have := card_insert_le (b y) T;omega))
  intro z hz
  obtain ⟨m,p⟩ := mem_filter.mp hz
  obtain ⟨w,r,t⟩ := not_disjoint_iff.mp p
  have l : w=(j,y) ∨ w=(i,a y) ∨ w=(j,b y) := by simpa [triple,a,b,left,right] using r
  have k : w=(j,z) ∨ w=(i,a z) ∨ w=(j,b z) := by simpa [triple,a,b,left,right] using t
  simp only [mem_insert,T,mem_filter,m,true_and]
  have e : a y = a z → y=z := fun q => fa q
  have f : b y = b z → y=z := fun q => fb q
  grind

theorem select (h : Admissible c) (n : i ≠ j) (x : K) :
    ∃ T ⊆ Y c i j x, (Y c i j x).card ≤ 3*T.card ∧
      ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (triple c i j x y) (triple c i j x z) :=
  disjoint_subfamily _ _ (fun y _ => conflict h n x y) (fun y _ => ⟨(j,y),mem_insert_self _ _⟩)
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.nofix
#print axioms Green27.Repair.Robust.RandomLift.select

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
open Layers
variable {Q : ℕ} [Fact Q.Prime] {I : Type} [DecidableEq I] [Fintype I]
variable {c : I → ZMod Q} {i j : I} {x y : ZMod Q}
def digit (a : ZMod Q) (b : Bool) : ℤ := a.val + if b then (Q:ℤ) else 0
theorem digit_spec (a : ZMod Q) (b : Bool) :
    0 ≤ digit a b ∧ digit a b < 2*Q ∧ (digit a b : ZMod Q)=a := by
  have t := a.val_lt
  refine ⟨?_,?_,?_⟩
  · unfold digit;split <;> omega
  · unfold digit;split <;> omega
  cases b <;> simp [digit]

theorem fix_digit {a b u v : ZMod Q} (e : a+b=u+v) (t : Bool) :
    ∃ l m n, digit a t + digit b l = digit u m + digit v n := by
  let d : ℤ := a.val + (b.val:ℤ)-u.val-v.val
  have z : (d:ZMod Q)=0 := by unfold d;push_cast;simp only [ZMod.natCast_zmod_val];rw [e];ring
  obtain ⟨r,h⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d Q).mp z
  have bnd : -(2*(Q:ℤ)) < d ∧ d < 2*(Q:ℤ) := by
    unfold d;have := a.val_lt;have := b.val_lt;have := u.val_lt;have := v.val_lt;omega
  have p : 0 < (Q:ℤ) := by exact_mod_cast (Fact.out : Q.Prime).pos
  have cap : -1 ≤ r ∧ r ≤ 1 := by
    constructor
    · by_contra! k
      nlinarith [show r ≤ -2 by omega]
    by_contra! k
    nlinarith [show 2 ≤ r by omega]
  unfold d at h
  obtain ⟨l,m⟩ := cap
  interval_cases r <;> cases t <;>
    first | (exact ⟨false,false,false,by norm_num [digit] at h ⊢;omega⟩)
          | (exact ⟨true,false,false,by norm_num [digit] at h ⊢;omega⟩)
          | (exact ⟨false,true,false,by norm_num [digit] at h ⊢;omega⟩)
          | (exact ⟨false,true,true,by norm_num [digit] at h ⊢;omega⟩)

abbrev Site (I : Type) (Q : ℕ) := I × ZMod Q
def last (c : I → ZMod Q) (p : Site I Q) := c p.1*p.2^2
def val (c : I → ZMod Q) (s : Site I Q → Bit) (p : Site I Q) : (I → ℤ) × ℤ × ℤ :=
  (basis p.1,digit p.2 (s p).1,digit (last c p) (s p).2)
def wins (c : I → ZMod Q) (i j : I) (x y : ZMod Q) (s : Site I Q → Bit) :=
  val c s (i,x)+val c s (j,y) = val c s (left c i j x y)+val c s (right c i j x y)

theorem trials (h : Admissible c) (n : i ≠ j) {T : Finset (ZMod Q)}
    (sub : T ⊆ Y c i j x) (dis : ∀ y ∈ T, ∀ z ∈ T, y ≠ z →
      Disjoint (triple c i j x y) (triple c i j x z)) :
    Trials (i,x) T (wins c i j x) (triple c i j x) := by
  refine ⟨fun y _ => (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1),
    dis,?_,?_,?_⟩
  · intro y m
    have k := (nofix h (sub m)).1
    simp [triple,left,right,n,Ne.symm k]
  · intro y _ s t a b
    have z (p) (m : p ∈ triple c i j x y) : val c s p=val c t p := by simp [val,b p m]
    unfold wins
    rw [z (j,y) (by simp [triple]),z (left c i j x y) (by simp [triple]),
      z (right c i j x y) (by simp [triple])]
    simp only [val,a]
  intro y m s
  let a := left c i j x y
  let b := right c i j x y
  have yb : (j,y) ≠ b := fun z => (nofix h (sub m)).2 (congrArg Prod.snd z.symm)
  have xa : (i,x) ≠ a := fun z => (nofix h (sub m)).1 (congrArg Prod.snd z.symm)
  have ab : a ≠ b := fun z => n (congrArg Prod.fst z)
  have xb : (i,x) ≠ b := fun z => n (congrArg Prod.fst z)
  have ya : (j,y) ≠ a := fun z => n (congrArg Prod.fst z.symm)
  have eq := flip_sum h i j x y
  obtain ⟨r,u,v,d⟩ := fix_digit (show x+y = a.2+b.2 from congrArg (fun t => t.2.1) eq) (s (i,x)).1
  obtain ⟨r',u',v',d'⟩ := fix_digit (show last c (i,x)+last c (j,y)=last c a+last c b from
    congrArg (fun t => t.2.2) eq) (s (i,x)).2
  let t := fun p => if p=(j,y) then (r,r') else if p=a then (u,u') else if p=b then (v,v') else s p
  refine ⟨t,?_,?_⟩
  · change val c t (i,x)+val c t (j,y)=val c t a + val c t b
    have r0 : t (i,x)=s (i,x) := by simp [t,xa,xb,n]
    have r1 : t (j,y)=(r,r') := by simp [t]
    have r2 : t a=(u,u') := by simp [t,Ne.symm ya]
    have r3 : t b=(v,v') := by simp [t,Ne.symm yb,Ne.symm ab]
    simp only [val,r0,r1,r2,r3,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨rfl,d,d'⟩ 
  intro p k
  simp only [triple,mem_insert,mem_singleton,not_or] at k
  simp [t,k.1,show p ≠ a from k.2.1,show p ≠ b from k.2.2]
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.digit_spec
#print axioms Green27.Repair.Robust.RandomLift.fix_digit
#print axioms Green27.Repair.Robust.RandomLift.trials
