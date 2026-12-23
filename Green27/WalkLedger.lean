import Green27.WalkCharge

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def cap : ℕ := 100000000000
def edgeCap : ℕ := 100*cap*cap

structure Page (G : Type*) where
  S : Finset G
  neg : Finset G
  count : G → G → ℕ

def blank : Page (ZMod p) := ⟨∅,∅,fun _ _ => 0⟩
def sig (b : Bool) (x : ZMod p) : ZMod p := if b then -x else x
def signedInsert (b : Bool) (y : ZMod p) (N : Finset (ZMod p)) :=
  if b then insert y N else N

def ink (a : Page (ZMod p)) (b : Bool) (x j : ZMod p) : Page (ZMod p) :=
  ⟨a.S ∪ w.ends (x,j),
   signedInsert (!b) j (signedInsert b (w.leaf x j) a.neg),
   fun z y => a.count z y + if w.charge a.S z y x j then 1 else 0⟩

def stamp (a : Page (ZMod p)) (b : Bool) (x : ZMod p) : Page (ZMod p) :=
  ⟨insert x a.S, signedInsert b x a.neg, fun z y => a.count z y + 1⟩

def limited (a : Page (ZMod p)) := ∀ z ∈ w.T.D, ∀ y ∈ w.T.D, a.count z y ≤ cap

def tracks (a : Page (ZMod p)) :=
  ∀ z ∈ w.T.D, ∀ y ∈ w.T.D,
     (a.S ∩ w.near z y).card ≤ 2*a.count z y ∧
     w.span z a.S ≤ 100*cap*a.count z y

structure Valid (a : Page (ZMod p)) : Prop where
  sub : a.S ⊆ w.T.D
  neg : a.neg ⊆ a.S
  good : w.limited a → w.tracks a

theorem init_valid : w.Valid blank := by
  refine ⟨empty_subset _,empty_subset _,?_⟩
  intro _ z _ y _
  simp [blank,span]

theorem controlled {a : Page (ZMod p)} (v : w.Valid a) (l : w.limited a) (z : ZMod p) :
    w.span z a.S ≤ edgeCap := by
  by_cases g : z ∈ w.T.D
  · exact (v.good l z g z g).2.trans (Nat.mul_le_mul_left _ (l z g z g))
  rw [w.span_out g]
  exact Nat.zero_le _

theorem stamp_valid {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x}
    (hx : x ∈ w.T.D) : w.Valid (stamp a b x) := by
  refine ⟨insert_subset hx v.sub,?_,?_⟩
  · change signedInsert b x a.neg ⊆ insert x a.S
    unfold signedInsert
    split
    · exact insert_subset_insert x v.neg
    exact v.neg.trans (subset_insert _ _)
  intro l z hz y hy
  have prev : w.limited a := fun t ht u hu => (Nat.le_add_right _ 1).trans (l t ht u hu)
  have q := v.good prev
  obtain ⟨n,g⟩ := q z hz y hy
  have old := (q z hz x hx).1.trans (Nat.mul_le_mul_left 2 (prev z hz x hx))
  change ((insert x a.S) ∩ w.near z y).card ≤ 2*(a.count z y+1) ∧
    w.span z (insert x a.S) ≤ 100*cap*(a.count z y+1)
  constructor
  · have inc : insert x a.S ∩ w.near z y ⊆ insert x (a.S ∩ w.near z y) := by
      intro i h
      obtain ⟨u,d⟩ := mem_inter.mp h
      exact mem_insert.mpr ((mem_insert.mp u).imp_right (fun k => mem_inter.mpr ⟨k,d⟩))
    exact ((card_le_card inc).trans (card_insert_le _ _)).trans (by omega)
  refine (w.span_step z x a.S).trans ?_
  rw [Nat.mul_succ (100*cap) (a.count z y)]
  omega

theorem span_two {a : Page (ZMod p)} (v : w.Valid a) (l : w.limited a)
    {z x j} (hz : z ∈ w.T.D) (r : (x,j) ∈ w.rows) :
    w.span z (a.S ∪ w.ends (x,j)) ≤ w.span z a.S + 100*cap := by
  obtain ⟨_,hj,_,hu⟩ := w.labels r
  have z₁ := ((v.good l z hz j hj).1).trans (Nat.mul_le_mul_left _ (l z hz j hj))
  have z₂ := ((v.good l z hz _ hu).1).trans (Nat.mul_le_mul_left _ (l z hz _ hu))
  let u := w.leaf x j
  have inc : insert u a.S ∩ w.near z j ⊆ insert u (a.S ∩ w.near z j) := by
    intro i h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_insert.mpr ((mem_insert.mp a).imp_right (fun k => mem_inter.mpr ⟨k,b⟩))
  have h' := ((card_le_card inc).trans (card_insert_le _ _))
  have eq : a.S ∪ w.ends (x,j) = insert j (insert u a.S) := by
    ext i; simp only [ends,tail,u,mem_insert,mem_union,mem_singleton]; tauto
  rw [eq]
  refine (w.span_step z j (insert u a.S)).trans ?_
  have b := w.span_step z u a.S
  change (a.S ∩ w.near z u).card ≤ 2*cap at z₂
  have positive : 0 < cap := by unfold cap; norm_num
  omega

end Tab.Residual
end
#print axioms Tab.Residual.stamp_valid
#print axioms Tab.Residual.span_two

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem ink_valid {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x j}
    (r : (x,j) ∈ w.rows) : w.Valid (w.ink a b x j) := by
  refine ⟨union_subset v.sub (w.ends_mem r),?_,?_⟩
  · have j' : j ∈ a.S ∪ w.ends (x,j) := mem_union_right _ (mem_insert_self _ _)
    have u' : w.leaf x j ∈ a.S ∪ w.ends (x,j) :=
      mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    have n : a.neg ⊆ a.S ∪ w.ends (x,j) := v.neg.trans subset_union_left
    change signedInsert _ _ _ ⊆ _
    cases b
    · exact insert_subset j' n
    exact insert_subset u' n
  intro l z hz y hy
  have prev : w.limited a := fun t ht u hu =>
    (Nat.le_add_right (a.count t u) _).trans (l t ht u hu)
  obtain ⟨n,g⟩ := v.good prev z hz y hy
  change ((a.S ∪ w.ends (x,j)) ∩ w.near z y).card ≤
      2*(a.count z y + if w.charge a.S z y x j then 1 else 0) ∧
      w.span z (a.S ∪ w.ends (x,j)) ≤ 100*cap*(a.count z y +
        if w.charge a.S z y x j then 1 else 0)
  by_cases h : w.charge a.S z y x j
  · rw [if_pos h,Nat.mul_succ (100*cap)]
    constructor
    · have sub : (a.S ∪ w.ends (x,j)) ∩ w.near z y ⊆ (a.S ∩ w.near z y) ∪ w.ends (x,j) := by
        intro i hi
        obtain ⟨e,d⟩ := mem_inter.mp hi
        exact mem_union.mpr ((mem_union.mp e).imp_left (fun k => mem_inter.mpr ⟨k,d⟩))
      have k : (w.ends (x,j)).card ≤ 2 := card_le_two
      exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
    exact (w.span_two v prev hz r).trans (Nat.add_le_add_right g _)
  rw [if_neg h,add_zero]
  refine ⟨le_trans (card_le_card ?_) n,(w.unchanged h).trans g⟩
  intro i hi
  obtain ⟨e,d⟩ := mem_inter.mp hi
  rcases mem_union.mp e with e|e
  · exact mem_inter.mpr ⟨e,d⟩
  exact (h (Or.inl (not_disjoint_iff.mpr ⟨i,e,d⟩))).elim

end Tab.Residual
end
#print axioms Tab.Residual.ink_valid
#print axioms Tab.Residual.controlled

end Green27.Sparse
