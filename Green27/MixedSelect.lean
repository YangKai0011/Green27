import Green27.SparseGreedy
import Green27.SparseHit

namespace Green27.Sparse
open Finset

namespace Mixed
variable {V : Type*} [DecidableEq V]
open scoped Classical

def SmallSet (K C B : Finset V) : Prop :=
  B.Nonempty ∧ ((B.card ≤ 1 ∧ B ⊆ K) ∨ (B.card ≤ 2 ∧ B ⊆ C))

def Supply (K C : Finset V) (hit : Finset V → Finset V)
    (i j : V) (W : Finset V) : Prop :=
  ∃ B : Finset V, SmallSet K C B ∧ Disjoint B W ∧
    ∀ M, j ∈ M → B ⊆ M → i ∈ hit M

def Useful (K C : Finset V) (hit : Finset V → Finset V)
    (i : V) (J : Finset V) (P : Finset (Finset V)) : Prop :=
  Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
    ∀ B ∈ P, SmallSet K C B ∧ ∀ M, J ⊆ M → B ⊆ M → i ∈ hit M

theorem columns (S K C : Finset V) (hit : Finset V → Finset V)
    (ne : S.Nonempty) (l : ℕ)
    (wide : ∀ i ∈ S, ∀ W : Finset V, W.card ≤ 2*l →
      S.card ≤ 2*(S.filter fun j => Supply K C hit i j W).card) :
    ∃ (J : Finset V) (P : V → Finset (Finset V)), J.card ≤ l ∧
      (∀ i ∈ S, (P i).card ≤ l ∧ Useful K C hit i J (P i)) ∧
      S.card*l ≤ 2*∑ i ∈ S, (P i).card := by
  classical
  induction l with
  | zero =>
    exact ⟨∅,fun _ => ∅,by simp [Useful]⟩
  | succ l ih =>
    obtain ⟨J,P,cost,ok,total⟩ := ih (fun i hi W h => wide i hi W (by omega))
    let W := fun i => (P i).biUnion id
    have small (i) (hi : i ∈ S) : (W i).card ≤ 2*l := by
      apply le_trans (card_biUnion_le_card_mul _ _ 2 _)
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (ok i hi).1
      · intro B h
        exact ((ok i hi).2.2 B h).1.2.elim (fun e => e.1.trans (by decide)) (fun e => e.1)
    let avail := fun i j => Supply K C hit i j (W i)
    have many : S.card*S.card ≤ 2*∑ i ∈ S, (S.filter (avail i)).card := by
      rw [mul_sum]
      have h := sum_le_sum (s:=S) (f:=fun _ => S.card)
        (g:=fun i => 2*(S.filter (avail i)).card)
        (fun i hi => wide i hi _ ((small i hi).trans (by omega)))
      simpa using h
    obtain ⟨j,hj,col⟩ := Greedy.incidence S S avail ne many
    have step (i : V) (hi : i ∈ S) : ∃ Q : Finset (Finset V), Q.card ≤ l+1 ∧
        Useful K C hit i (insert j J) Q ∧
        (P i).card + (if avail i j then 1 else 0) ≤ Q.card := by
      have inc (B) (hB : B ∈ P i) : SmallSet K C B ∧
          ∀ M, insert j J ⊆ M → B ⊆ M → i ∈ hit M :=
        ⟨((ok i hi).2.2 B hB).1,fun M h m =>
          ((ok i hi).2.2 B hB).2 _ ((subset_insert _ _).trans h) m⟩
      by_cases av : avail i j
      · rw [if_pos av]
        obtain ⟨B,sz,dis,fire⟩ := av
        have miss : B ∉ P i := by
          intro hb
          obtain ⟨b,hb'⟩ := sz.1
          exact disjoint_left.mp dis hb' (mem_biUnion.mpr ⟨B,hb,hb'⟩)
        refine ⟨insert B (P i),(card_insert_le _ _).trans (Nat.succ_le_succ (ok i hi).1),
          ⟨?_,?_⟩,by rw [card_insert_of_notMem miss]⟩
        · rw [coe_insert,Set.pairwiseDisjoint_insert]
          exact ⟨(ok i hi).2.1,fun t ht _ => (disjoint_biUnion_right B _ id).mp dis t ht⟩
        · intro D h
          rcases mem_insert.mp h with rfl|e
          · exact ⟨sz,fun M hJ hB => fire M (hJ (mem_insert_self _ _)) hB⟩
          exact inc _ e
      · exact ⟨P i,(ok i hi).1.trans (by omega),⟨(ok i hi).2.1,inc⟩,by simp [av]⟩
    choose! Q cq u enough using step
    refine ⟨insert j J,Q,(card_insert_le _ _).trans (by omega),
      fun i hi => ⟨cq i hi,u i hi⟩,?_⟩
    have gain := sum_le_sum enough
    rw [sum_add_distrib,← Greedy.cardif] at gain
    rw [Nat.mul_succ]
    omega
end Mixed
#print axioms Mixed.columns

namespace Mixed
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped Classical

structure Budget (s k c r q t : ℕ) : Prop where
  pos : 0 < r
  pq : 0 < q
  pt : 0 < t
  simple : k ≤ q*r
  two : c ≤ t*r
  room₁ : (s:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^1)
  room₂ : (s:ℝ)*t < Real.exp ((r:ℝ)/(t:ℝ)^2)

theorem serve (S K C : Finset V) (hit : Finset V → Finset V)
    (size : 4 ≤ S.card) {r q t : ℕ} (cost : Budget S.card K.card C.card r q t)
    (act : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ W : Finset V, j ∉ hit (insert i W) →
      Supply K C hit i j W) :
    ∃ M : Finset V, M.card ≤ 17*r ∧ S.card ≤ 4*(hit M).card := by
  classical
  have rp := cost.pos
  by_contra! bad
  have wide (i) (hi : i ∈ S) (W : Finset V) (hw : W.card ≤ 2*(8*r)) :
      S.card ≤ 2*(S.filter fun j => Supply K C hit i j W).card := by
    let T := S.filter fun j => Supply K C hit i j W
    have sub : S ⊆ T ∪ insert i (hit (insert i W)) := by
      intro j hj
      by_cases e : j = i
      · exact mem_union_right _ (mem_insert.mpr (Or.inl e))
      by_cases h : j ∈ hit (insert i W)
      · exact mem_union_right _ (mem_insert_of_mem h)
      exact mem_union_left _ (mem_filter.mpr ⟨hj,act i hi j hj e W h⟩)
    have lo := (card_le_card sub).trans (card_union_le _ _)
    have h := bad (insert i W) ((card_insert_le i W).trans (by omega))
    have w := card_insert_le i (hit (insert i W))
    change S.card ≤ 2*T.card
    omega
  obtain ⟨J,P,bj,valid,total⟩ := columns S K C hit (card_pos.mp (by omega)) _ wide
  let U := fun i => (P i).filter fun B => B.card ≤ 1 ∧ B ⊆ K
  let V₂ := fun i => P i \ U i
  let I := S.filter fun i => r ≤ (U i).card
  let I' := S.filter fun i => r ≤ (V₂ i).card
  have u : ∀ i, U i ⊆ P i := fun _ => filter_subset _ _
  have v : ∀ i, V₂ i ⊆ P i := fun _ => sdiff_subset
  have dis (B : V → Finset (Finset V)) (inc : ∀ i, B i ⊆ P i)
      (i) (hi : i ∈ S) : Set.PairwiseDisjoint (↑(B i) : Set (Finset V)) id :=
    fun a ha b hb ne => (valid i hi).2.1 (inc i ha) (inc i hb) ne
  obtain ⟨Y,_,sY,hY⟩ := Selection.hit K I U cost.pq
    (fun _ h => (mem_filter.mp h).2)
    (fun i h => dis U u i (mem_filter.mp h).1)
    (b:=1) (fun _ _ _ h => (mem_filter.mp h).2)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _ :
      I.card ≤ S.card)) (Nat.cast_nonneg _)) cost.room₁)
  have two (i) (hi : i ∈ I') (B) (hb : B ∈ V₂ i) : B.card ≤ 2 ∧ B ⊆ C := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact (((valid i (mem_filter.mp hi).1).2.2 _ h).1.2).resolve_left
      (fun small => h' (mem_filter.mpr ⟨h,small⟩))
  obtain ⟨Z,_,sZ,hZ⟩ := Selection.hit C I' V₂ cost.pt
    (fun _ h => (mem_filter.mp h).2)
    (fun i h => dis V₂ v i (mem_filter.mp h).1) two
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _ :
      I'.card ≤ S.card)) (Nat.cast_nonneg _)) cost.room₂)
  have yc := Nat.le_of_mul_le_mul_left (sY.trans cost.simple) cost.pq
  have zc := Nat.le_of_mul_le_mul_left (sZ.trans cost.two) cost.pt
  let M := J ∪ (Y ∪ Z)
  have charge : M.card ≤ 17*r :=
    (card_union_le _ _).trans (by have := card_union_le Y Z; omega)
  have serves (i) (hi : i ∈ S) (h : i ∉ hit M) : (P i).card ≤ 2*r := by
    have a : (U i).card < r := by
      by_contra! fail
      obtain ⟨B,hb,sub⟩ := hY i (mem_filter.mpr ⟨hi,fail⟩)
      exact h (((valid i hi).2.2 _ (u _ hb)).2 M subset_union_left
        (sub.trans (subset_union_left.trans subset_union_right)))
    have b : (V₂ i).card < r := by
      by_contra! fail
      obtain ⟨B,hb,sub⟩ := hZ i (mem_filter.mpr ⟨hi,fail⟩)
      exact h (((valid i hi).2.2 _ (v _ hb)).2 M subset_union_left
        (sub.trans (subset_union_right.trans subset_union_right)))
    have e : (V₂ i).card + (U i).card = (P i).card := card_sdiff_add_card_eq_card (u _)
    omega
  have totalBound : (∑ i ∈ S, (P i).card) ≤ S.card*(2*r)+(hit M).card*(8*r) := by
    have a : ∀ i ∈ S, (P i).card ≤ 2*r + if i ∈ hit M then 8*r else 0 := by
      intro i hi
      by_cases e : i ∈ hit M
      · rw [if_pos e]; exact (valid i hi).1.trans (by omega)
      · rw [if_neg e,add_zero]; exact serves _ hi e
    have b := sum_le_sum a
    rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at b
    exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (card_le_card (show (S.filter (fun i => i ∈ hit M)) ⊆ hit M from
        fun _ hi => (mem_filter.mp hi).2))) _)
  nlinarith only [total,totalBound,Nat.mul_lt_mul_of_pos_right (bad M charge) rp]

end Mixed
#print axioms Mixed.serve

end Green27.Sparse
