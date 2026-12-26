import Green27.RichFrame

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
