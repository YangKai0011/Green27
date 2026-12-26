import Green27.LiftCode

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
theorem upper [Nonempty I] : Additive.differences M.A (Fintype.card I) := by
  intro v n
  let T := Selected.freq M.A v
  let g := Function.invFun M.image
  have re (x) (h : x ∈ M.A) : M.image (g x)=x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [show g (M.image i)=i from Function.leftInverse_invFun M.inj i]
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  obtain ⟨u,w⟩ := mem_filter.mp ha
  let d := point M.c (g a) - point M.c (g (a-v))
  have z : d ≠ 0 := by
    intro h
    have eq := congrArg M.image (Layers.injective M.c (sub_eq_zero.mp h))
    rw [re _ u,re _ w] at eq
    exact n (by linear_combination (norm:=abel) eq)
  refine le_trans ?_ (Layers.differences M.adm M.layers d z)
  apply card_le_card_of_injOn (fun x => point M.c (g x))
  · intro x hx
    obtain ⟨p,r⟩ := mem_filter.mp hx
    have e := M.reflect (x:=g x) (y:=g (a-v)) (u:=g (x-v)) (v:=g a)
      (by rw [re _ p,re _ w,re _ r,re _ u];abel)
    refine mem_filter.mpr ⟨Layers.mem _,?_⟩
    change point M.c (g x) - d ∈ _
    rw [show point M.c (g x) - d = point M.c (g (x-v)) by
      unfold d;linear_combination (norm:=abel) e]
    exact Layers.mem _
  intro x hx y hy e
  exact (re x (mem_filter.mp hx).1).symm.trans
    ((congrArg _ (Layers.injective M.c e)).trans (re y (mem_filter.mp hy).1))

def hi (Q : ℕ) [Fact Q.Prime] (i : I) : Site I Q := (i,1/2)
def lo (Q : ℕ) [Fact Q.Prime] (i : I) : Site I Q := (i,-(1/2))

theorem lower [Nonempty I] :
    ∃ v, v ≠ 0 ∧ Fintype.card I ≤ 16*(Selected.freq M.A v).card := by
  let f (i : I) := (M.bits (hi Q i),M.bits (lo Q i))
  obtain ⟨j,_,h⟩ := exists_max_image univ (fun i => (univ.filter fun k => f k=f i).card)
    univ_nonempty
  let T := univ.filter fun i => f i=f j
  have m : Fintype.card I ≤ 16*T.card := by
    have d := card_le_mul_card_image_of_maps_to (f:=f) (s:=univ) (t:=univ)
      (fun _ _ => mem_univ _) T.card (by
        intro b _
        by_cases e : ∃ i, f i=b
        · obtain ⟨i,rfl⟩ := e;exact h i (mem_univ _)
        push Not at e;simp [e])
    simpa [Bit,mul_comm] using d
  let v := M.image (hi Q j)-M.image (lo Q j)
  have e : v ≠ 0 := by
    intro k
    have u : (1:ZMod Q)/2 = -(1/2) := congrArg Prod.snd (M.inj (sub_eq_zero.mp k))
    have t := M.adm.two
    field_simp at u
    exact t (by linear_combination u)
  refine ⟨v,e,m.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun i => M.image (hi Q i))
  · intro i h
    have r : f i = f j := (mem_filter.mp h).2
    have a : M.bits (hi Q i)=M.bits (hi Q j) := congrArg Prod.fst r
    have b : M.bits (lo Q i)=M.bits (lo Q j) := congrArg Prod.snd r
    have w : M.lift (hi Q i)-M.lift (lo Q i)=M.lift (hi Q j)-M.lift (lo Q j) := by
      unfold lift RandomLift.val
      rw [a,b]
      simp [last,hi,lo,digit,neg_sq]
    have p : M.image (hi Q i)-M.image (lo Q i)=v := by
      simpa only [map_sub,v,image] using congrArg M.encode w
    refine mem_filter.mpr ⟨M.mem _,?_⟩
    change M.image (hi Q i)-v ∈ _
    rw [← p,sub_sub_cancel];exact M.mem _
  exact fun a _ b _ eq => congrArg Prod.fst (M.inj eq)
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.upper
#print axioms Green27.Repair.Robust.Coding.Model.lower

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
theorem partner (i j : I) (ne : i ≠ j) (x y : ZMod Q) (t : y ∈ Y M.c i j x)
    (w : wins M.c i j x y M.bits) :
    Additive.repeated M.A (M.image (i,x)) (M.image (j,y)) := by
  let a := left M.c i j x y
  let b := right M.c i j x y
  refine ⟨fun e => ne (congrArg Prod.fst (M.inj e)),M.image a,M.mem _,M.image b,M.mem _,
    fun e => ne (congrArg Prod.fst (M.inj e)),?_,?_⟩
  · unfold image;rw [← map_add,← map_add];exact congrArg M.encode w
  rintro (⟨e,_⟩|⟨e,_⟩)
  · exact (nofix M.adm t).1 (congrArg Prod.snd (M.inj e.symm))
  exact ne (congrArg Prod.fst (M.inj e))

theorem partners_min (q : 5 ≤ Q) (z : G) (hz : z ∈ M.A) :
    M.A.card ≤ 1000*(M.A.filter (Additive.repeated M.A z)).card := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hz
  let T := (univ : Finset (Site I Q)).filter (fun p =>
    Additive.repeated M.A (M.image (i,x)) (M.image p))
  let J := (univ : Finset I).erase i
  have k (j) (hj : j ∈ J) :
      Q-1 ≤ 384*(T.filter (fun p => p.1=j)).card := by
    have n := (mem_erase.mp hj).1.symm
    have m := M.enough i j n x
    rw [Y,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at m
    refine m.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun y => (j,y))
    · intro y hy
      obtain ⟨t,w⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,M.partner i j n x y t w⟩,rfl⟩
    exact fun _ _ _ _ e => congrArg Prod.snd e
  have y := sum_le_sum k
  rw [sum_const,smul_eq_mul,← mul_sum,sum_card_fiberwise_eq_card_filter] at y
  have u : J.card=Fintype.card I-1 := by simp [J]
  rw [u] at y
  have a : T.card ≤ (M.A.filter (Additive.repeated M.A (M.image (i,x)))).card := by
    apply card_le_card_of_injOn M.image
    · exact fun p hp => mem_filter.mpr ⟨M.mem _,(mem_filter.mp hp).2⟩
    exact M.inj.injOn
  have d := M.layers
  have b : Fintype.card I*Q*384 ≤ 1000*((Fintype.card I-1)*(Q-1)) := by
    have e := Nat.mul_le_mul (by omega : Fintype.card I ≤ 2*(Fintype.card I-1))
      (by omega : 4*Q ≤ 5*(Q-1))
    nlinarith
  have v := y.trans (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans a))
  rw [M.card]
  omega
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.partner
#print axioms Green27.Repair.Robust.Coding.Model.partners_min
