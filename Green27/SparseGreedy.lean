import Green27.Basic

namespace Green27.Sparse
open Finset

namespace Greedy
variable {V : Type*} [DecidableEq V]

open scoped Classical

theorem cardif {I : Type*} (s : Finset I) (q : I → Prop) [DecidablePred q] :
    (s.filter q).card = ∑ i ∈ s, if q i then 1 else 0 := by
  rw [← sum_filter]; simp

theorem double_count {I : Type*} (A : Finset I) (B : Finset V) (p : I → V → Prop) [∀ i j, Decidable (p i j)] :
    (∑ i ∈ A, (B.filter (p i)).card) =
      ∑ j ∈ B, (A.filter (fun i => p i j)).card := by
  simp_rw [cardif]
  rw [sum_comm]

theorem incidence {I : Type*} (A : Finset I) (B : Finset V) (p : I → V → Prop) [∀ i j, Decidable (p i j)]
    {m n : ℕ} (ne : B.Nonempty)
    (many : B.card * m ≤ n * ∑ i ∈ A, (B.filter (p i)).card) :
    ∃ j ∈ B, m ≤ n * (A.filter fun i => p i j).card := by
  rw [double_count, mul_sum] at many
  apply exists_le_of_sum_le (f:=fun _ => m) ne
  simpa using many

def entries (f : V → V → V) (J : Finset V) (i : V) := (J.erase i).image (f i)

theorem grow {f : V → V → V} {J : Finset V} {i j : V}
    (ne : j ≠ i) (fresh : f i j ∉ entries f J i) :
    (entries f (insert j J) i).card = (entries f J i).card+1 := by
  unfold entries at *
  rw [erase_insert_of_ne ne,image_insert,card_insert_of_notMem fresh]

theorem columns (A : Finset V) (f : V → V → V) (m : ℕ) (ne : A.Nonempty)
    (wide : ∀ i ∈ A, ∀ W : Finset V, W.card ≤ m →
      A.card ≤ 2*(A.filter (fun j => j ≠ i ∧ f i j ∉ W)).card) :
    ∃ J ⊆ A, J.card ≤ m ∧ A.card*m ≤ 2*∑ i ∈ A, (entries f J i).card := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ m ih =>
    obtain ⟨J,sub,hj,total⟩ := ih (fun i hi W h => wide i hi W (by omega))
    let p := fun i j => j ≠ i ∧ f i j ∉ entries f J i
    have many : A.card*A.card ≤ 2*∑ i ∈ A, (A.filter (p i)).card := by
      rw [mul_sum]
      have h := sum_le_sum (s:=A) (f:=fun _ => A.card) (g:=fun i => 2*(A.filter (p i)).card)
        (fun i hi => wide i hi _ (card_image_le.trans
          ((card_le_card (erase_subset i J)).trans (by omega))))
      simpa using h
    obtain ⟨j,hA,col⟩ := incidence A A p ne many
    have diff : (∑ i ∈ A, (entries f J i).card) +
        (A.filter fun i => p i j).card ≤ ∑ i ∈ A, (entries f (insert j J) i).card := by
      have aux : (A.filter fun i => p i j).card = ∑ i ∈ A, if p i j then 1 else 0 :=
        cardif _ _
      rw [aux,← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      by_cases h : p i j
      · rw [if_pos h, grow h.1 h.2]
      rw [if_neg h,add_zero]
      exact card_le_card (image_mono (f i) (erase_subset_erase i (subset_insert j J)))
    refine ⟨insert j J, insert_subset hA sub, (card_insert_le _ _).trans (by omega), ?_⟩
    rw [Nat.mul_succ]
    omega

end Greedy
#print axioms Greedy.columns

namespace Greedy
variable {V : Type*} [DecidableEq V]

theorem joint (S K : Finset V) (sym : V → V → V) (hit : Finset V → Finset V)
    (m : ℕ) (mp : 0 < m) (sz : 4 ≤ S.card) (cap : K.card ≤ m^2)
    (valid : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → sym i j ∈ K)
    (left : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ M, j ∈ M → sym i j ∈ M → i ∈ hit M)
    (right : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ M, i ∈ M → sym i j ∈ M → j ∈ hit M) :
    ∃ M : Finset V, M.card ≤ 5*m ∧ S.card ≤ 4*(hit M).card := by
  by_contra! bad
  have wide : ∀ i ∈ S, ∀ W : Finset V, W.card ≤ m →
      S.card ≤ 2*(S.filter fun j => j ≠ i ∧ sym i j ∉ W).card := by
    intro i hi W hw
    let A := S.filter fun j => j ≠ i ∧ sym i j ∉ W
    have h : S ⊆ A ∪ insert i (hit (insert i W)) := by
      intro j hj
      by_cases eq : j=i
      · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
      by_cases he : sym i j ∈ W
      · exact mem_union_right _ (mem_insert_of_mem
          (right i hi j hj eq _ (mem_insert_self _ _) (mem_insert_of_mem he)))
      exact mem_union_left _ (mem_filter.mpr ⟨hj,eq,he⟩)
    have b := bad (insert i W) ((card_insert_le _ _).trans (by omega))
    have le := (card_le_card h).trans (card_union_le _ _)
    have li := card_insert_le i (hit (insert i W))
    change _ ≤ 2*A.card
    omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨J,sub,sj,tot⟩ := columns S sym m ne wide
  let W := entries sym J
  have sizeW (i) : (W i).card ≤ m := card_image_le.trans ((card_le_card (erase_subset _ _)).trans sj)
  have inK (i) (hi : i ∈ S) : W i ⊆ K := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact valid i hi j (sub (mem_erase.mp hj).2) (mem_erase.mp hj).1
  have kne : K.Nonempty := by
    by_contra e
    have z (i) (hi : i ∈ S) : (W i).card=0 := by
      have hh := card_le_card (inK i hi)
      rw [not_nonempty_iff_eq_empty.mp e,card_empty] at hh
      omega
    have zz := sum_eq_zero z
    change S.card*m ≤ 2*∑ i ∈ S, (W i).card at tot
    rw [zz] at tot
    nlinarith
  let good (B : Finset V) := S.filter (fun i => ¬Disjoint (W i) B)
  have bound (B : Finset V) (hb : B.card ≤ 4*m) : 4*(good B).card < S.card := by
    have inc : good B ⊆ hit (J ∪ B) := by
      intro i hi
      obtain ⟨hiS,h⟩ := mem_filter.mp hi
      obtain ⟨u,hu,hb⟩ := not_disjoint_iff.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      obtain ⟨ne,hj'⟩ := mem_erase.mp hj
      exact left i hiS j (sub hj') ne _ (mem_union_left _ hj') (mem_union_right _ hb)
    have b := bad (J ∪ B) ((card_union_le _ _).trans (by omega))
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card inc)) b
  have step (B : Finset V) (hb : B.card ≤ 4*m) :
      ∃ v ∈ K, S.card + 4*m*(good B).card ≤ 4*m*(good (insert v B)).card := by
    let U := S \ good B
    have rem : ∑ i ∈ good B, (W i).card ≤ (good B).card*m :=
      (sum_le_sum (s:=good B) (g:=fun _ => m) (fun i _ => sizeW i)).trans_eq (by simp)
    have part : (∑ i ∈ U, (W i).card) + (∑ i ∈ good B, (W i).card) =
        ∑ i ∈ S, (W i).card := sum_sdiff (filter_subset _ _)
    have enough : S.card*m ≤ 4*∑ i ∈ U, (W i).card := by
      have h := Nat.mul_le_mul_right m (bound B hb).le
      change S.card*m ≤ 2*∑ i ∈ S, (W i).card at tot
      nlinarith
    let rel := fun i v => v ∈ W i
    have eq : (∑ i ∈ U, (K.filter (rel i)).card) = ∑ i ∈ U, (W i).card := by
      apply sum_congr rfl
      intro i hi
      have incl := inK i (mem_sdiff.mp hi).1
      have f : K.filter (rel i) = W i := by
        ext v
        rw [mem_filter]
        exact ⟨fun e => e.2,fun e => ⟨incl e,e⟩⟩
      rw [f]
    have total : K.card * S.card ≤ (4*m)*∑ i ∈ U, (K.filter (rel i)).card := by
      rw [eq]
      nlinarith [Nat.mul_le_mul_right S.card cap,Nat.mul_le_mul_left m enough]
    obtain ⟨v,hv,hits⟩ := incidence U K rel kne total
    let Z := U.filter (fun i => rel i v)
    have more : Z ∪ good B ⊆ good (insert v B) := by
      intro i hi
      rcases mem_union.mp hi with hz|hg
      · obtain ⟨h1,h2⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_sdiff.mp h1).1,
          not_disjoint_iff.mpr ⟨v,h2,mem_insert_self _ _⟩⟩
      · obtain ⟨h1,h2⟩ := mem_filter.mp hg
        obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp h2
        exact mem_filter.mpr ⟨h1,not_disjoint_iff.mpr ⟨y,hy,mem_insert_of_mem hy'⟩⟩
    have dis : Disjoint Z (good B) := disjoint_left.mpr
      (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2)
    have c := card_le_card more
    rw [card_union_of_disjoint dis] at c
    refine ⟨v,hv,?_⟩
    change S.card ≤ 4*m*Z.card at hits
    nlinarith [Nat.mul_le_mul_left (4*m) c]
  have it (n : ℕ) (le : n ≤ 4*m) :
      ∃ B : Finset V, B.card ≤ n ∧ n*S.card ≤ 4*m*(good B).card := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨B,hb,more⟩ := ih (by omega)
      obtain ⟨v,_,h⟩ := step B (hb.trans (by omega))
      exact ⟨insert v B,(card_insert_le _ _).trans (by omega),by rw [Nat.succ_mul]; omega⟩
  obtain ⟨B,hb,ach⟩ := it _ (le_refl (4*m))
  have c := Nat.le_of_mul_le_mul_left ach (by positivity)
  have d := bound B hb
  omega

end Greedy
#print axioms Greedy.joint

namespace Greedy
variable {V : Type*} [DecidableEq V]

/-- Select many simultaneous removals. A vertex with successor itself
means that it can be parked. -/
theorem remove_many [Nonempty V] (T : Finset V) (f : V → V) :
    ∃ S ⊆ T, T.card ≤ 3*S.card ∧ ∀ x ∈ S, f x = x ∨ f x ∉ S := by
  classical
  let good := fun S : Finset V => ∀ x ∈ S, f x = x ∨ f x ∉ S
  let K := T.powerset.filter good
  have e : ∅ ∈ K := by simp [K,good]
  obtain ⟨S,hS,top⟩ := K.exists_max_image card ⟨∅,e⟩
  obtain ⟨sub,g⟩ := mem_filter.mp hS
  rw [mem_powerset] at sub
  let R := T \ (S ∪ S.image f)
  have goes (x) (hx : x ∈ R) : f x ∈ S := by
    obtain ⟨hxT,n⟩ := mem_sdiff.mp hx
    rw [mem_union,not_or] at n
    by_contra no
    have yes : insert x S ∈ K := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hxT sub),?_⟩
      intro y hy
      rw [mem_insert] at hy
      rcases hy with rfl|h
      · by_cases ex : f y=y
        · exact Or.inl ex
        exact Or.inr (by simp [ex,no])
      rcases g y h with same|diff
      · exact Or.inl same
      · exact Or.inr (fun he => n.2 (mem_image.mpr ⟨y,h,(mem_insert.mp he).resolve_right diff⟩))
    have hc := top _ yes
    rw [card_insert_of_notMem n.1] at hc
    omega
  have yes : R ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
    exact fun x hx => Or.inr fun h =>
      (mem_sdiff.mp h).2 (mem_union_left _ (goes x hx))
  have ub := top _ yes
  have h1 : T ⊆ R ∪ (S ∪ S.image f) := by
    intro x hx
    by_cases e : x ∈ S ∪ S.image f
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  refine ⟨S,sub,?_,g⟩
  have b := (card_le_card h1).trans (card_union_le _ _)
  have c := (card_union_le S (S.image f)).trans (Nat.add_le_add_left card_image_le S.card)
  omega
end Greedy
#print axioms Greedy.remove_many

end Green27.Sparse
