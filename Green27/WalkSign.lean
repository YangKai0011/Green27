import Green27.WalkLedger

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def sumSigns (S N : Finset (ZMod p)) := ∑ y ∈ S, if y ∈ N then -y else y
def Page.val (a : Page (ZMod p)) := sumSigns a.S a.neg
def Page.wt (a : Page (ZMod p)) (f : ZMod p → ℝ) := ∏ y ∈ a.S, f y

theorem insert_val {S N : Finset (ZMod p)} (b : Bool) {x : ZMod p}
    (fresh : x ∉ S) (hn : x ∉ N) :
    sumSigns (insert x S) (signedInsert b x N) = sig b x + sumSigns S N := by
  unfold sumSigns
  rw [sum_insert fresh]
  congr 1
  · cases b <;> simp [signedInsert,sig,hn]
  apply sum_congr rfl
  intro y hy
  have ne : y ≠ x := fun e => fresh (e ▸ hy)
  cases b <;> simp [signedInsert,ne]

theorem stamp_val {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x : ZMod p}
    (f : x ∉ a.S) : (stamp a b x).val = sig b x + a.val :=
  insert_val b f (fun k => f (v.neg k))

theorem clear {a : Page (ZMod p)} {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) :
    j ∉ insert (w.leaf x j) a.S ∧ w.leaf x j ∉ a.S ∧ w.next x j ∉ (a.S ∪ w.ends (x,j)) := by
  have dis : Disjoint (w.ends (x,j)) a.S := by
    by_contra h
    exact no (Or.inl h)
  obtain ⟨n,u,v⟩ := w.distinct r
  have h := disjoint_left.mp dis
  refine ⟨fun k => (mem_insert.mp k).elim u (h (mem_insert_self _ _)),
    h (mem_insert_of_mem (mem_singleton_self _)),?_⟩
  intro k
  rcases mem_union.mp k with k|k
  · exact no (Or.inr k)
  exact (mem_insert.mp k).elim n.symm (fun e => v (mem_singleton.mp e))

theorem ink_val {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) :
    (w.ink a b x j).val = sig (!b) j + (sig b (w.leaf x j) + a.val) := by
  obtain ⟨e,f,_⟩ := w.clear r no
  have jl : j ∉ signedInsert b (w.leaf x j) a.neg := by
    intro k
    apply e
    unfold signedInsert at k
    split at k
    · exact insert_subset_insert _ v.neg k
    exact mem_insert_of_mem (v.neg k)
  simp only [Page.val,ink,ends,tail,union_insert,union_singleton]
  rw [insert_val _ e jl,insert_val _ f (fun k => f (v.neg k))]

theorem ink_weight {a : Page (ZMod p)} (b : Bool) {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) (f : ZMod p → ℝ) :
    (w.ink a b x j).wt f = f j*f (w.leaf x j)*a.wt f := by
  obtain ⟨e,k,_⟩ := w.clear r no
  simp only [Page.wt,ink,ends,tail,union_insert,union_singleton]
  rw [prod_insert e,prod_insert k,mul_assoc]

theorem signedErr (b : Bool) {x j : ZMod p} (r : (x,j) ∈ w.rows) :
    Word w.M w.height (sig b (w.err x j)) := by
  cases b
  · exact w.error r
  exact (w.error r).neg

theorem signedSub (b : Bool) (x j : ZMod p) :
    sig b x = sig b (w.next x j) + sig b (w.leaf x j) + sig (!b) j + sig b (w.err x j) := by
  cases b <;> simp only [sig,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,err] <;> abel

structure Post (a c : Page (ZMod p)) (b : Bool) (x : ZMod p) (k : ℕ) : Prop where
  valid : w.Valid c
  size : c.S.card ≤ a.S.card + k
  exactness : Word w.M (k*w.height) (a.val + sig b x - c.val)

theorem terminal {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x : ZMod p}
    (hx : x ∈ w.T.D) (no : x ∉ a.S) : w.Post a (stamp a b x) b x 1 := by
  refine ⟨w.stamp_valid v b hx,card_insert_le _ _,?_⟩
  rw [w.stamp_val v b no,add_comm,sub_self]
  exact Word.empty

end Tab.Residual
end
#print axioms Tab.Residual.ink_val
#print axioms Tab.Residual.ink_weight
#print axioms Tab.Residual.terminal

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem ink_card (a : Page (ZMod p)) (b : Bool) (x j : ZMod p) :
    (w.ink a b x j).S.card ≤ a.S.card + 2 :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_le_two _)

theorem path_step {a c : Page (ZMod p)} (v : w.Valid a) {b : Bool} {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) {k}
    (h : w.Post (w.ink a b x j) c b (w.next x j) k) : w.Post a c b x (k+2) := by
  refine ⟨h.valid,by have := h.size; have := w.ink_card a b x j; omega,?_⟩
  have e := h.exactness.add (w.signedErr b r)
  rw [w.ink_val v b r no] at e
  rw [w.signedSub b x j]
  convert e.raise (show k*w.height+w.height ≤ (k+2)*w.height by rw [add_mul]; omega) using 1
  abel

theorem tree_step {a c d e : Page (ZMod p)} {b : Bool} {x j : ZMod p}
    (r : (x,j) ∈ w.rows) {k : ℕ} (pos : 1 ≤ k)
    (u : w.Post a c b (w.next x j) k) (v : w.Post c d b (w.leaf x j) k)
    (t : w.Post d e (!b) j k) : w.Post a e b x (4*k) := by
  refine ⟨t.valid,by have := t.size; have := v.size; have := u.size; omega,?_⟩
  have z := ((u.exactness.add v.exactness).add t.exactness).add (w.signedErr b r)
  have le : k*w.height+k*w.height+k*w.height+w.height ≤ 4*k*w.height := by
    rw [mul_assoc]
    have a := Nat.le_mul_of_pos_left w.height pos
    omega
  rw [w.signedSub b x j]
  convert z.raise le using 1
  abel

def slots (h d : ℕ) := 4^d*(2*h+1)
theorem slots_succ (h d : ℕ) : slots h (d+1) = 4*slots h d := by
  unfold slots; rw [pow_succ',mul_assoc]
theorem slots_pos (h d : ℕ) : 1 ≤ slots h d := by
  change 0 < slots h d
  unfold slots; positivity

end Tab.Residual
end
#print axioms Tab.Residual.path_step
#print axioms Tab.Residual.tree_step

end Green27.Sparse
