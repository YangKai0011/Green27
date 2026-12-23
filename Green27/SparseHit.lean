import Green27.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Green27.Sparse
open Finset

namespace Selection

variable {V I : Type*} [DecidableEq V] [Fintype V] {q : ℕ}

open scoped Classical
noncomputable def misses (k : Fin q) (S : Finset (Finset V)) :
    Finset (V → Fin q) :=
  univ.filter fun f => ∀ s ∈ S, ¬ ∀ x ∈ s, f x = k

@[simp] theorem miss_iff {k : Fin q} {S : Finset (Finset V)} {f : V → Fin q} :
    f ∈ misses k S ↔ ∀ s ∈ S, ¬ ∀ x ∈ s, f x = k := by simp [misses]

theorem erase_step (k : Fin q) (S : Finset (Finset V)) (s : Finset V)
    (dis : ∀ t ∈ S, Disjoint s t) :
    (misses k S).card ≤ q^s.card*((misses k S).card - (misses k (insert s S)).card) := by
  classical
  let f (a : V → Fin q) := fun x => if x ∈ s then k else a x
  have keeps (a : V → Fin q) (ha : a ∈ misses k S) :
      f a ∈ misses k S \ misses k (insert s S) := by
    apply mem_sdiff.mpr
    constructor
    · apply miss_iff.mpr
      intro t ht wrong
      apply miss_iff.mp ha t ht
      intro x hx
      have n : x ∉ s := fun h => disjoint_left.mp (dis t ht) h hx
      simpa [f,n] using wrong x hx
    · intro h
      exact miss_iff.mp h _ (mem_insert_self _ _) (fun x hx => by simp [f,hx])
  have sub : misses k (insert s S) ⊆ misses k S := by
    intro a ha
    exact miss_iff.mpr fun t ht => miss_iff.mp ha _ (mem_insert_of_mem ht)
  rw [← card_sdiff_of_subset sub]
  apply card_le_mul_card_image_of_maps_to keeps
  intro a _
  let key (b : V → Fin q) := fun x : s => b x.val
  rw [show q^s.card = (univ : Finset (s → Fin q)).card by simp [Fintype.card_fun]]
  apply card_le_card_of_injOn key (fun _ _ => mem_univ _)
  intro b hb c hc he
  obtain ⟨_,hb'⟩ := mem_filter.mp hb
  obtain ⟨_,hc'⟩ := mem_filter.mp hc
  funext x
  by_cases hx : x ∈ s
  · exact congrFun he ⟨x,hx⟩
  · simpa [f,hx] using congrFun (hb'.trans hc'.symm) x

theorem prob_step (k : Fin q) (S : Finset (Finset V)) (s : Finset V)
    (dis : ∀ t ∈ S, Disjoint s t) {b : ℕ} (lim : s.card ≤ b) :
    ((misses k (insert s S)).card : ℝ) ≤
      Real.exp (-(1 / (q:ℝ)^b)) * (misses k S).card := by
  have hq : 0 < q := k.pos
  have sub : misses k (insert s S) ⊆ misses k S := by
    intro a ha
    exact miss_iff.mpr fun t ht => miss_iff.mp ha _ (mem_insert_of_mem ht)
  have h := (erase_step k S s dis).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq lim))
  have e : ((misses k S).card:ℝ) ≤ (q:ℝ)^b *
      ((misses k S).card - ((misses k (insert s S)).card:ℝ)) := by
    rw [← Nat.cast_sub (card_le_card sub)]
    exact_mod_cast h
  have qpos : 0 < (q:ℝ)^b := by positivity
  have dec := (div_le_iff₀ qpos).mpr (by rwa [mul_comm] at e :
    ((misses k S).card:ℝ) ≤ ((misses k S).card - ((misses k (insert s S)).card:ℝ)) * (q:ℝ)^b)
  have bnd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / (q:ℝ)^b)))
    (Nat.cast_nonneg (misses k S).card : (0:ℝ) ≤ _)
  rw [div_eq_mul_inv] at dec
  rw [one_div] at bnd ⊢
  linarith

theorem all_miss (k : Fin q) (S : Finset (Finset V))
    (dis : Set.PairwiseDisjoint (↑S : Set (Finset V)) id) {b : ℕ} (lim : ∀ s ∈ S, s.card ≤ b) :
    ((misses k S).card : ℝ) ≤
      Real.exp (-(S.card:ℝ)/(q:ℝ)^b) * (Fintype.card (V → Fin q) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [misses]
  | @insert s S hs ih =>
    have sm : ∀ t ∈ S, Disjoint s t := fun t ht =>
      dis (mem_insert_self _ _) (mem_insert_of_mem ht) (by rintro rfl; contradiction)
    have h' := ih (fun i hi j hj ne => dis (mem_insert_of_mem hi) (mem_insert_of_mem hj) ne)
      (fun t ht => lim _ (mem_insert_of_mem ht))
    refine (prob_step k S s sm (lim s (mem_insert_self _ _))).trans
      ((mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← Real.exp_add, card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by congr 2; ring)

end Selection

namespace Selection
variable {V I : Type*} [DecidableEq V] [Fintype V] {q : ℕ}

theorem small_class (C : Finset V) (f : V → Fin q) (pos : 0 < q) :
    ∃ k : Fin q, q*(C.filter (fun x => f x = k)).card ≤ C.card := by
  obtain ⟨k,_,h⟩ := (univ : Finset (Fin q)).exists_min_image
    (fun k => (C.filter (fun x => f x = k)).card) ⟨⟨0,pos⟩,mem_univ _⟩
  have tot := card_eq_sum_card_fiberwise (s:=C) (t:=(univ : Finset (Fin q))) (f:=f)
    (fun _ _ => mem_univ _)
  refine ⟨k,?_⟩
  have h1 := sum_le_sum (s:=(univ : Finset (Fin q)))
    (f:=fun _ => (C.filter (fun x => f x = k)).card)
    (g:=fun a => (C.filter (fun x => f x = a)).card) h
  simpa using h1.trans_eq tot.symm

/-- One small sample simultaneously contains a complete set from each
of the given packings. All probabilities are ratios of finite counts. -/
theorem hit (C : Finset V) (I₀ : Finset I) (P : I → Finset (Finset V))
    {r b : ℕ} (pos : 0 < q)
    (size : ∀ i ∈ I₀, r ≤ (P i).card)
    (dis : ∀ i ∈ I₀, Set.PairwiseDisjoint (↑(P i) : Set (Finset V)) id)
    (lim : ∀ i ∈ I₀, ∀ s ∈ P i, s.card ≤ b ∧ s ⊆ C)
    (room : (I₀.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^b)) :
    ∃ B : Finset V, B ⊆ C ∧ q*B.card ≤ C.card ∧ ∀ i ∈ I₀, ∃ s ∈ P i, s ⊆ B := by
  classical
  let W := I₀ ×ˢ (univ : Finset (Fin q))
  let bad := fun w : I × Fin q => misses w.2 (P w.1)
  let n := Fintype.card (V → Fin q)
  have hn : 0 < (n:ℝ) := by
    haveI : Nonempty (V → Fin q) := ⟨fun _ => ⟨0,pos⟩⟩
    exact_mod_cast Fintype.card_pos
  have bd : ∀ w ∈ W, ((bad w).card:ℝ) ≤ Real.exp (-(r:ℝ)/(q:ℝ)^b)*n := by
    intro w hw
    have hi := (mem_product.mp hw).1
    refine (all_miss w.2 (P w.1) (dis _ hi) (fun s hs => (lim _ hi _ hs).1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hn.le
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast size w.1 hi)) (by positivity)
  have rare : (W.biUnion bad).card < (univ : Finset (V → Fin q)).card := by
    have h0 : ((W.biUnion bad).card:ℝ) ≤ ∑ w ∈ W, ((bad w).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=W) (t:=bad))
    have ht := h0.trans (sum_le_sum bd)
    have hw : (W.card:ℝ) = (I₀.card:ℝ) * q := by simp [W]
    rw [sum_const,nsmul_eq_mul,hw, ← mul_assoc, neg_div, Real.exp_neg, ← div_eq_mul_inv] at ht
    have total := (div_lt_one (Real.exp_pos _)).mpr room
    have ans := ht.trans_lt (mul_lt_mul_of_pos_right total hn)
    rw [one_mul] at ans
    rw [card_univ]
    exact_mod_cast ans
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card rare
  obtain ⟨k,small⟩ := small_class C f pos
  refine ⟨_,filter_subset _ _, small,?_⟩
  intro i hi
  have hmiss : f ∉ misses k (P i) := fun h =>
    good (mem_biUnion.mpr ⟨(i,k),mem_product.mpr ⟨hi,mem_univ _⟩,h⟩)
  rw [miss_iff] at hmiss
  push Not at hmiss
  obtain ⟨s,hs,h⟩ := hmiss
  exact ⟨s,hs,fun x hx => mem_filter.mpr ⟨(lim i hi s hs).2 hx,h x hx⟩⟩

end Selection
#print axioms Selection.hit

end Green27.Sparse
