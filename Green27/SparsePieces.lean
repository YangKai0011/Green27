import Green27.SparseGraph

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Normalized classes. We use zero for discarded positions. -/
structure Chart (G : Type*) [AddCommGroup G] [DecidableEq G] extends Graph G where
  A : Finset G
  nus : NoUniqueSums A
  nozero : 0 ∉ C
  l : G → G
  r : G → G
  labels : ∀ z ∈ A, (l z = 0 ∨ l z ∈ C) ∧ (r z = 0 ∨ r z ∈ C)
  F : Finset G
  zero : 0 ∈ F
  err : ∀ z ∈ A, z-(l z+r z) ∈ F
  realize : ∀ x y, (x,y) ∈ E ↔ x ∈ C ∧ y ∈ C ∧ y ∉ toGraph.N₂ x ∧
    ∃ z ∈ A, SamePair x y (l z) (r z)

/-- Real lifts compatible with addition modulo one. -/
structure Turn (G : Type*) [AddCommGroup G] where
  f : G → ℝ
  inj : Function.Injective f
  zero : f 0 = 0
  add : ∀ x y, ∃ z : ℤ, f (x+y) = f x + f y + (z:ℝ)

namespace Turn
variable (t : Turn G)

theorem four (x y a b : G) (e : x+y=a+b) :
    ∃ z : ℤ, t.f x + t.f y - (t.f a + t.f b) = (z:ℝ) := by
  obtain ⟨i,hi⟩ := t.add x y
  obtain ⟨j,hj⟩ := t.add a b
  rw [e,hj] at hi
  exact ⟨j-i,by push_cast; linarith⟩

def neg : Turn G where
  f x := -t.f x
  inj := fun _ _ h => t.inj (neg_injective h)
  zero := by simp [t.zero]
  add := by
    intro x y
    obtain ⟨i,e⟩ := t.add x y
    exact ⟨-i,by push_cast; linarith⟩

theorem sum_lift {ι : Type*} (s : Finset ι) (u : ι → G) :
    ∃ z : ℤ, t.f (∑ i ∈ s, u i) = (∑ i ∈ s, t.f (u i)) + (z:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [t.zero]⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨j,hj⟩ := t.add (u i) (∑ i ∈ s, u i)
    refine ⟨z+j,?_⟩
    rw [sum_insert hi,sum_insert hi,hj,hz]
    push_cast
    ring

theorem piece_bound {ι : Type*} (s : Finset ι) (v : ι → G) (x y : G)
    {τ : ℝ} (err : |t.f (x+y-∑ i ∈ s, v i)| ≤ τ) :
    ∃ z : ℤ, |t.f x + t.f y - (∑ i ∈ s, t.f (v i)) - (z:ℝ)| ≤ τ := by
  obtain ⟨i,e⟩ := t.four x y (x+y-∑ j ∈ s, v j) (∑ j ∈ s, v j)
    (sub_add_cancel _ _).symm
  obtain ⟨j,h⟩ := t.sum_lift s v
  refine ⟨i+j,?_⟩
  convert err using 2
  push_cast
  linarith

end Turn

abbrev Slot := Fin 4

def mate4 (i : Slot) : Slot := ![1,0,3,2] i
theorem mate_invol : Function.Involutive mate4 := by
  intro i; fin_cases i <;> rfl
theorem mate_free (i : Slot) : mate4 i ≠ i := by fin_cases i <;> decide

def output (u v : G) (i : Slot) : G := ![u,u,v,v] i

namespace Chart
variable (d : Chart G)

def At (z x y : G) := z ∈ d.A ∧ SamePair x y (d.l z) (d.r z)
theorem At.symm {d : Chart G} {z x y : G} (h : d.At z x y) : d.At z y x := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h|h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

theorem At.error {d : Chart G} {z x y : G} (h : d.At z x y) : z-(x+y) ∈ d.F := by
  rcases h with ⟨hz,h|h⟩
  · rw [h.1,h.2]; exact d.err z hz
  · rw [h.1,h.2,add_comm (d.r z)]; exact d.err z hz

def val (u v : G) : Slot → G := ![d.l u,d.r u,d.l v,d.r v]

theorem atSlot {u v : G} (hu : u ∈ d.A) (hv : v ∈ d.A) (i : Slot) :
    d.At (output u v i) (d.val u v i) (d.val u v (mate4 i)) := by
  fin_cases i
  · exact ⟨hu, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨hu, Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨hv, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨hv, Or.inr ⟨rfl,rfl⟩⟩

theorem val_ok {u v : G} (hu : u ∈ d.A) (hv : v ∈ d.A) (i : Slot) :
    d.val u v i = 0 ∨ d.val u v i ∈ d.C := by
  fin_cases i
  · exact (d.labels u hu).1
  · exact (d.labels u hu).2
  · exact (d.labels v hv).1
  · exact (d.labels v hv).2

theorem At.edge {d : Chart G} {z x y : G} (a : d.At z x y)
    (hx : x ∈ d.C) (hy : y ∈ d.C) (sep : y ∉ d.N₂ x) : (x,y) ∈ d.E :=
  (d.realize x y).mpr ⟨hx,hy,sep,z,a⟩

theorem edgeAt {x y : G} (e : (x,y) ∈ d.E) : ∃ z, d.At z x y :=
  ((d.realize x y).mp e).2.2.2

def Paid (x : G) := ∃ u v : G, (u=0 ∨ u ∈ d.highs) ∧
  (v=0 ∨ v ∈ d.highs) ∧ x-(u+v) ∈ d.F

/-- A piece contains the sole input x and the indexed outputs. -/
structure Alone (d : Chart G) (v : Slot → G) (x : G) (s : Finset Slot) : Prop where
  ne : s.Nonempty
  link : ∀ i ∈ s, v i ∈ d.C → v i ∈ d.N x
  matchOne : ∀ i, s = {i} → v i = x
  price : x - ∑ i ∈ s, v i ∈ d.F

theorem Alone.low {d : Chart G} {v : Slot → G} {x : G} {s : Finset Slot}
    (p : d.Alone v x s) (unpaid : ¬d.Paid x)
    (valid : ∀ i, v i = 0 ∨ v i ∈ d.C) (small : s.card ≤ 2) :
    ∃ i ∈ s, v i ∈ d.C ∧ ¬d.High (v i) := by
  by_contra! h
  have each (i : Slot) (hi : i ∈ s) : v i = 0 ∨ v i ∈ d.highs := by
    rcases valid i with a | a
    · exact Or.inl a
    · exact Or.inr ((d.high_iff a).mpr (h i hi a))
  have cost := p.price
  have pos := card_pos.mpr p.ne
  apply unpaid
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with k|k
  · obtain ⟨i,hi⟩ := card_eq_one.mp k
    exact ⟨v i,0,each i (by simp [hi]),Or.inl rfl,by simpa [hi] using cost⟩
  · obtain ⟨i,j,ne,e⟩ := card_eq_two.mp k
    exact ⟨v i,v j,each i (by simp [e]),each j (by simp [e]),by simpa [e,ne] using cost⟩

end Chart

#print axioms Turn.piece_bound
#print axioms Chart.Alone.low


abbrev block (p : Slot → ℕ) (i : ℕ) := univ.filter fun j => p j = i
@[simp] theorem inblock {p : Slot → ℕ} {i : ℕ} {j : Slot} :
    j ∈ block p i ↔ p j = i := by simp [block]

theorem block_disjoint {p : Slot → ℕ} {i j : ℕ} (h : i ≠ j) :
    Disjoint (block p i) (block p j) :=
  disjoint_left.mpr fun _ x y => h ((inblock.mp x).symm.trans (inblock.mp y))

/-- Partitions of four inputs and four outputs by a common piece index.
Inputs here are live. The conditions state the consequences of identifying
opposite two-term pieces and discarding singletons. -/
structure Pieces (d : Chart G) (q v : Slot → G) where
  pin : Slot → ℕ
  pout : Slot → ℕ
  linked : ∀ i j, pin i = pin j → q j ∈ d.N (q i)
  touches : ∀ i j, pin i = pout j → v j ∈ d.C → v j ∈ d.N (q i)
  balance : ∀ k, (∑ i ∈ block pin k, q i) - (∑ i ∈ block pout k, v i) ∈ d.F
  not_single : ∀ i, block pin (pin i) = {i} → (block pout (pin i)).Nonempty
  identify : ∀ i j, block pin (pin i) = {i} → block pout (pin i) = {j} → v j = q i

namespace Pieces
variable {d : Chart G} {q v : Slot → G} (s : Pieces d q v)
abbrev part (i : Slot) := block s.pout (s.pin i)

theorem alone (i : Slot) (h : ∀ j, j ≠ i → q j ∉ d.N (q i)) :
    d.Alone v (q i) (s.part i) := by
  have hs : block s.pin (s.pin i) = {i} := by
    ext j
    rw [inblock,mem_singleton]
    exact ⟨fun e => by_contra fun ne => h j ne (s.linked i j e.symm),fun e => by rw [e]⟩
  exact ⟨s.not_single i hs,fun j hj => s.touches i j (inblock.mp hj).symm,
    fun j => s.identify i j hs,by simpa only [hs,sum_singleton] using s.balance (s.pin i)⟩

theorem disjoint {i j : Slot} (h : q j ∉ d.N (q i)) :
    Disjoint (s.part i) (s.part j) :=
  block_disjoint fun e => h (s.linked i j e)

include s in
theorem all_separate (h : ∀ i j, j ≠ i → q j ∉ d.N (q i)) :
    ∃ f : Slot → Slot, Function.Injective f ∧ ∀ i, v (f i) = q i := by
  have hex : ∀ i, ∃ w, w ∈ s.part i := fun i => (s.alone i (h i)).ne
  choose f hf using hex
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (s.disjoint (h i j (Ne.symm ne))) (hf i) (e.symm ▸ hf j)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩).2
  refine ⟨f,inj,fun i => (s.alone i (h i)).matchOne (f i) ?_⟩
  ext a
  rw [mem_singleton]
  constructor
  · intro ha
    obtain ⟨j,rfl⟩ := sur a
    by_cases e : j=i
    · rw [e]
    exact (disjoint_left.mp (s.disjoint (h i j e)) ha (hf j)).elim
  · rintro rfl
    exact hf i

end Pieces

namespace Chart
variable (d : Chart G)

/-- For each genuine repair with the indicated four live inputs,
an output partition can be selected. The order of each input pair is free. -/
def Split : Prop :=
  ∀ a b x h y k u v, (x,h) ∈ d.E → (y,k) ∈ d.E →
    d.At a x h → d.At b y k → u ∈ d.A → v ∈ d.A →
    a+b=u+v → ¬SamePair a b u v →
    Nonempty (Pieces d ![x,h,y,k] (d.val u v))

theorem out_pair {a b u v : G} (he : a+b=u+v) (hd : ¬ SamePair a b u v)
    (i j : Slot) (ne : i ≠ j) (sep : mate4 i ≠ j) :
    a+b = output u v i + output u v j ∧ ¬ SamePair a b (output u v i) (output u v j) := by
  have alt : (output u v i = u ∧ output u v j = v) ∨
      (output u v i = v ∧ output u v j = u) := by
    fin_cases i <;> fin_cases j <;>
      first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exact (ne rfl).elim | exact (sep rfl).elim
  rcases alt with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2]; exact ⟨he,hd⟩
  · rw [h1,h2,add_comm v]
    exact ⟨he,fun q => hd (samePair_trans q (Or.inr ⟨rfl,rfl⟩))⟩

theorem pair_options (f : Slot → Slot) (inj : Function.Injective f) :
    (mate4 (f 0) = f 1 ∧ mate4 (f 2) = f 3) ∨
    (mate4 (f 0) = f 2 ∧ mate4 (f 1) = f 3) ∨
    (mate4 (f 0) = f 3 ∧ mate4 (f 1) = f 2) := by
  have other (a b c : Slot) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hb : b ≠ 0) (hc : c ≠ 0) (eq : mate4 (f 0) = f a) : mate4 (f b) = f c := by
    have hcard : Fintype.card Slot = 4 := by decide
    have mne : mate4 (f 0) ≠ f c := by rw [eq]; exact inj.ne hac
    rcases MergedHigh.four_slots hcard mate4 mate_invol mate_free
        (inj.ne hc.symm) mne (f b) (inj.ne hb) (inj.ne hbc) with e|e
    · have g : f b = f a := by rw [← eq, ← e, mate_invol]
      exact (hab (inj g).symm).elim
    · exact e
  have h := mate_free (f 0)
  obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩).2 (mate4 (f 0))
  have hi' := hi.symm
  fin_cases i
  · exact (h hi').elim
  · exact Or.inl ⟨hi',other 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) hi'⟩
  · exact Or.inr (Or.inl ⟨hi',other 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) hi'⟩)
  · exact Or.inr (Or.inr ⟨hi',other 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hi'⟩)

end Chart
#print axioms Pieces.all_separate
#print axioms Chart.pair_options

end Green27.Sparse
