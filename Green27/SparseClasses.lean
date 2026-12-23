import Green27.SparseSplit

namespace Green27.Sparse
open Finset

namespace Classify

open scoped Classical
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Fintype V] [DecidableEq V]

/-- The relation may identify more labels than just those explicitly
paired in a piece. This only needs membership in the given fine set. -/
def link (f : V → G) (E : Finset G) (x y : V) : Prop :=
  f x-f y ∈ E ∨ f y-f x ∈ E

variable (f : V → G) (E : Finset G)

noncomputable def comp (x : V) :=
  univ.filter (Relation.ReflTransGen (link f E) x)

@[simp] theorem mem_comp {x y : V} :
    y ∈ comp f E x ↔ Relation.ReflTransGen (link f E) x y := by simp [comp]

theorem self (x : V) : x ∈ comp f E x := (mem_comp _ _).mpr .refl

theorem comp_eq {x y : V} (h : y ∈ comp f E x) : comp f E x = comp f E y := by
  letI : Std.Symm (link f E) := ⟨fun _ _ e => Or.symm e⟩
  have hy := (mem_comp _ _).mp h
  have hx := Relation.ReflTransGen.symmetric.symm _ _ hy
  ext a
  rw [mem_comp,mem_comp]
  exact ⟨fun e => hx.trans e,fun e => hy.trans e⟩

def close (r : ℕ) (x y : V) : Prop :=
  ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ → t.Small E δ →
    |t.f (f x-f y)| ≤ r*δ

noncomputable def ball (r : ℕ) (x : V) :=
  univ.filter (close f E r x)

@[simp] theorem mem_ball {r : ℕ} {x y : V} :
    y ∈ ball f E r x ↔ close f E r x y := by simp [ball]

theorem same (r : ℕ) (x : V) : close f E r x x := by
  intro t _ δ pos _
  rw [sub_self,t.zero,abs_zero]; positivity

theorem reverse {r : ℕ} {x y : V} (a : close f E r x y) : close f E r y x := by
  intro t std δ pos sm
  rw [← neg_sub]
  exact (t.neg_le std _).trans (a t std δ pos sm)

theorem plus {s r : ℕ} {x y z : V} (a : close f E r x y) (b : close f E s y z) :
    close f E (r+s) x z := by
  intro t std δ pos sm
  rw [← sub_add_sub_cancel (f x) (f y) (f z),Nat.cast_add,add_mul]
  exact (t.tri std _ _).trans (add_le_add (a t std δ pos sm) (b t std δ pos sm))

theorem step {x y : V} (h : link f E x y) : close f E 1 x y := by
  rcases h with h|h
  · intro t _ δ _ sm; simpa using sm _ h
  · apply reverse; intro t _ δ _ sm; simpa using sm _ h

theorem mono (x : V) (r : ℕ) : ball f E r x ⊆ ball f E (r+1) x := by
  intro y hy
  exact (mem_ball _ _).mpr (plus f E ((mem_ball _ _).mp hy) (same f E 1 y))

/-- The component restriction is essential. A different component can also
have small lift difference. -/
noncomputable def B (r : ℕ) (x : V) := ball f E r x ∩ comp f E x

theorem growB (x : V) (r : ℕ) :
    comp f E x ⊆ B f E r x ∨ r < (B f E r x).card := by
  have hmono (j : ℕ) : B f E j x ⊆ B f E (j+1) x := fun _ h =>
    mem_inter.mpr ⟨mono f E x j (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  induction r with
  | zero => exact Or.inr (card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(mem_ball _ _).mpr (same _ _ _ _),self _ _ _⟩⟩)
  | succ r ih =>
    rcases ih with h|h
    · exact Or.inl (h.trans (hmono r))
    by_cases hs : B f E (r+1) x ⊆ B f E r x
    · left
      intro y hy
      have path := (mem_comp _ _).mp hy
      apply hmono
      clear h hy
      induction path with
      | refl => exact mem_inter.mpr ⟨(mem_ball _ _).mpr (same _ _ _ _),self _ _ _⟩
      | tail _ e ih =>
        apply hs
        refine mem_inter.mpr ⟨(mem_ball _ _).mpr
          (plus f E ((mem_ball _ _).mp (mem_inter.mp ih).1) (step f E e)), ?_⟩
        exact (mem_comp _ _).mpr (((mem_comp _ _).mp (mem_inter.mp ih).2).tail e)
    · exact Or.inr (Nat.lt_of_le_of_lt h (card_lt_card ⟨hmono r,hs⟩))

end Classify
#print axioms Classify.growB

namespace Classify
open scoped Classical
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Fintype V] [DecidableEq V]
variable (f : V → G) (E : Finset G)
theorem pack (q : ℕ) :
    ∃ S : Finset V, q*S.card ≤ Fintype.card V ∧ ∀ x, q < (comp f E x).card →
      ∃ y ∈ S, close f E (q+q) x y := by
  let big := univ.filter (fun x => q < (comp f E x).card)
  let cand := big.powerset.filter fun s : Finset V =>
    Set.PairwiseDisjoint (s : Set V) (B f E q)
  have ok : ∅ ∈ cand := by simp [cand]
  obtain ⟨S,hS,top⟩ := cand.exists_max_image card ⟨∅,ok⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hS
  rw [mem_powerset] at sub
  have lb (x : V) (hx : x ∈ big) : q < (B f E q x).card := by
    rcases growB f E x q with c|c
    · exact lt_of_lt_of_le (mem_filter.mp hx).2 (card_le_card c)
    · exact c
  refine ⟨S,?_,?_⟩
  · calc
      _ = ∑ _x ∈ S, q := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ S, (B f E q x).card := sum_le_sum (fun x hx => (lb x (sub hx)).le)
      _ = _ := (card_biUnion dis).symm
      _ ≤ _ := card_le_univ _
  · intro x hx
    by_cases xS : x ∈ S
    · exact ⟨x,xS,same _ _ _ _⟩
    by_contra! fail
    have ds (i : V) (hi : i ∈ S) : Disjoint (B f E q x) (B f E q i) := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      exact fail i hi (plus f E ((mem_ball _ _).mp (mem_inter.mp hw).1)
        (reverse f E ((mem_ball _ _).mp (mem_inter.mp hw').1)))
    have add : insert x S ∈ cand := by
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset (mem_filter.mpr ⟨mem_univ _,hx⟩) sub),?_⟩
      intro i hi j hj ij
      rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
      · exact (ij (a.trans b.symm)).elim
      · rw [a]; exact ds j b
      · rw [b]; exact (ds i a).symm
      · exact dis a b ij
    have c := top _ add
    rw [card_insert_of_notMem xS] at c
    omega

noncomputable def chooseOne (s : Finset V) (h : s.Nonempty) : V := Classical.choose h

noncomputable def root (x : V) : V := chooseOne (comp f E x) ⟨x,self _ _ _⟩

theorem root_mem (x : V) : root f E x ∈ comp f E x :=
  Classical.choose_spec (show (comp f E x).Nonempty from ⟨x,self _ _ _⟩)

noncomputable def tag (q : ℕ) (x : V) : G :=
  if (comp f E x).card ≤ q ∧ (∀ v ∈ comp f E x, f v ∉ E) then f (root f E x) else 0

theorem tag_eq (q : ℕ) {x y : V} (e : f x - f y ∈ E) :
    tag f E q x = tag f E q y := by
  have c := comp_eq f E ((mem_comp f E).mpr (.single (Or.inl e : link f E x y)))
  have re : root f E x = root f E y := by
    unfold root
    congr 1
  unfold tag
  simp only [re,c]

theorem killed (q : ℕ) {x : V} (e : f x ∈ E) : tag f E q x = 0 := by
  apply if_neg
  exact fun h => h.2 x (self _ _ _) e

theorem fibre (inj : Function.Injective f) (q : ℕ) {u : G} (nz : u ≠ 0) :
    (univ.filter (fun v => tag f E q v = u)).card ≤ q := by
  classical
  let Z := univ.filter (fun v => tag f E q v = u)
  have good (x : V) (hx : x ∈ Z) : (comp f E x).card ≤ q ∧ f (root f E x) = u := by
    have e : tag f E q x = u := (mem_filter.mp hx).2
    unfold tag at e
    split at e
    · exact ⟨(by assumption : (comp f E x).card ≤ q ∧
          (∀ v ∈ comp f E x, f v ∉ E)).1,e⟩
    · exact (nz e.symm).elim
  by_cases h : Z.Nonempty
  · obtain ⟨x,hx⟩ := h
    refine le_trans (card_le_card (s:=Z) (t:=comp f E x) ?_) (good _ hx).1
    intro y hy
    have eq := inj ((good _ hx).2.trans (good _ hy).2.symm)
    have ce : comp f E x = comp f E y := by
      rw [comp_eq f E (root_mem f E x),comp_eq f E (root_mem f E y),eq]
    rw [ce]
    exact self _ _ _
  · change Z.card ≤ q
    simp [not_nonempty_iff_eq_empty.mp h]

theorem tag_control (q : ℕ) :
    ∃ S : Finset V, q*S.card ≤ Fintype.card V ∧
    ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ → t.Small E δ →
      (∀ v ∈ S, |t.f (f v)| ≤ δ) → ∀ x, |t.f (f x-tag f E q x)| ≤ (2*q+1:ℝ)*δ := by
  obtain ⟨S,hS,cov⟩ := pack f E q
  refine ⟨S,hS,?_⟩
  intro t std δ pos sm hB x
  by_cases small : (comp f E x).card ≤ q
  · have sub : comp f E x ⊆ B f E q x := by
      rcases growB f E x q with e|e
      · exact e
      have inc : B f E q x ⊆ comp f E x := fun _ h => (mem_inter.mp h).2
      exact (not_lt.mpr ((card_le_card inc).trans small) e).elim
    have near (v : V) (hv : v ∈ comp f E x) :=
      (mem_ball _ _).mp (mem_inter.mp (sub hv)).1 t std δ pos sm
    by_cases ok : ∀ v ∈ comp f E x, f v ∉ E
    · rw [tag,if_pos ⟨small,ok⟩]
      nlinarith [near _ (root_mem f E x),Nat.cast_nonneg (α:=ℝ) q]
    push Not at ok
    obtain ⟨v,hv,h⟩ := ok
    rw [tag,if_neg (fun e => e.2 v hv h)]
    have b := t.tri std (f x-f v) (f v)
    rw [sub_add_cancel] at b
    rw [sub_zero]
    nlinarith [near _ hv,sm _ h,Nat.cast_nonneg (α:=ℝ) q]
  · obtain ⟨v,hv,h⟩ := cov x (lt_of_not_ge small)
    have a := h t std δ pos sm
    rw [Nat.cast_add] at a
    have b := t.tri std (f x-f v) (f v)
    rw [sub_add_cancel] at b
    rw [tag,if_neg (fun e => small e.1),sub_zero]
    nlinarith [hB _ hv]
end Classify
#print axioms Classify.tag_control
#print axioms Classify.fibre

end Green27.Sparse
