import Green27.MergedHigh

namespace Green27.Sparse
open Finset

variable {V : Type*} [DecidableEq V]

/-- All edges are counted with both orientations. The relation N is
the closed one-step neighbourhood in the graph of pieces. -/
structure Graph (V : Type*) [DecidableEq V] where
  C : Finset V
  N : V → Finset V
  withinC : ∀ x, N x ⊆ C
  self : ∀ x ∈ C, x ∈ N x
  sym : ∀ {x y}, y ∈ N x → x ∈ N y
  E : Finset (V × V)
  rev : ∀ {x y}, (x,y) ∈ E → (y,x) ∈ E
  vert : ∀ {x y}, (x,y) ∈ E → x ∈ C
  far : ∀ {x y}, (x,y) ∈ E → ∀ z ∈ N x, z ∉ N y

namespace Graph
variable (g : Graph V)

def N₂ (x : V) := (g.N x).biUnion g.N
def N₄ (x : V) := (g.N₂ x).biUnion g.N₂

theorem sym₂ {x y : V} (h : y ∈ g.N₂ x) : x ∈ g.N₂ y := by
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨z,g.sym hy,g.sym hz⟩

theorem sym₄ {x y : V} (h : y ∈ g.N₄ x) : x ∈ g.N₄ y := by
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨z,g.sym₂ hy,g.sym₂ hz⟩

theorem self₂ {x : V} (hx : x ∈ g.C) : x ∈ g.N₂ x :=
  mem_biUnion.mpr ⟨x,g.self x hx,g.self x hx⟩
theorem self₄ {x : V} (hx : x ∈ g.C) : x ∈ g.N₄ x :=
  mem_biUnion.mpr ⟨x,g.self₂ hx,g.self₂ hx⟩

theorem sub₂ (x : V) : g.N x ⊆ g.N₂ x := by
  intro y hy
  exact mem_biUnion.mpr ⟨y,hy,g.self y (g.withinC _ hy)⟩

theorem sub₄ (x : V) : g.N₂ x ⊆ g.N₄ x := by
  intro y hy
  obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨y,hy,g.self₂ (g.withinC _ hy')⟩

theorem far₂ {x y : V} (e : (x,y) ∈ g.E) : y ∉ g.N₂ x := by
  intro h
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp h
  exact g.far e z hz (g.sym hy)

theorem apart {x y a b : V} (h : y ∉ g.N₄ x) (ha : a ∈ g.N x)
    (hb : b ∈ g.N y) : b ∉ g.N₂ a := by
  intro h'
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp h'
  exact h (mem_biUnion.mpr ⟨t,mem_biUnion.mpr ⟨a,ha,ht⟩,
    mem_biUnion.mpr ⟨b,ht',g.sym hb⟩⟩)

theorem balls {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D) (x : V) :
    (g.N₂ x).card ≤ D^2 ∧ (g.N₄ x).card ≤ D^4 := by
  have f (y : V) : (g.N₂ y).card ≤ D^2 :=
    (card_biUnion_le_card_mul (g.N y) g.N D (fun z _ => bd z)).trans
      (by rw [sq]; exact Nat.mul_le_mul_right _ (bd y))
  exact ⟨f x,(card_biUnion_le_card_mul (g.N₂ x) g.N₂ (D^2) (fun z _ => f z)).trans
    (by rw [show D^4=D^2*D^2 by ring]; exact Nat.mul_le_mul_right _ (f x))⟩

def nb (x : V) := g.C.filter fun y => (x,y) ∈ g.E
@[simp] theorem mem_nb {x y : V} : y ∈ g.nb x ↔ (x,y) ∈ g.E :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨g.vert (g.rev h),h⟩⟩

def High (x : V) := g.E.card ≤ 8*(g.nb x).card^2
def highs := g.C.filter (fun x => g.E.card ≤ 8*(g.nb x).card^2)

def Crosses : Prop :=
  ∀ x y i j, (x,y) ∈ g.E → (i,j) ∈ g.E →
    i ∉ g.N₂ x → i ∉ g.N₂ y → j ∉ g.N₂ x → j ∉ g.N₂ y →
    ((x,i) ∈ g.E ∧ (y,j) ∈ g.E) ∨ ((x,j) ∈ g.E ∧ (y,i) ∈ g.E)

theorem degree_sum (S : Finset V) :
    ∑ x ∈ S, (g.nb x).card ≤ g.E.card := by
  let t := fun x : V => ({x} : Finset V) ×ˢ g.nb x
  have hd : Set.PairwiseDisjoint (↑S) t := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro p h1 h2
    have a : p.1 = i := mem_singleton.mp (mem_product.mp h1).1
    have b : p.1 = j := mem_singleton.mp (mem_product.mp h2).1
    exact ne (a.symm.trans b)
  have sub : S.biUnion t ⊆ g.E := by
    rintro ⟨x,y⟩ h
    obtain ⟨z,_,hp⟩ := mem_biUnion.mp h
    have e : x=z := mem_singleton.mp (mem_product.mp hp).1
    exact e.symm ▸ (g.mem_nb.mp (mem_product.mp hp).2)
  have h := card_le_card sub
  rw [card_biUnion hd] at h
  simpa [t] using h

theorem high_count (ne : 0 < g.E.card) : g.highs.card^2 ≤ 8*g.E.card := by
  by_cases h : g.highs.Nonempty
  · obtain ⟨x,hx,hmin⟩ := g.highs.exists_min_image (fun y => (g.nb y).card) h
    have hx' : g.E.card ≤ 8*(g.nb x).card^2 := (mem_filter.mp hx).2
    have h1 : g.highs.card*(g.nb x).card ≤ g.E.card := by
      have h2 := sum_le_sum (s:=g.highs) (f:=fun _ => (g.nb x).card)
        (g:=fun y => (g.nb y).card) hmin
      simpa using h2.trans (g.degree_sum g.highs)
    apply Nat.le_of_mul_le_mul_right _ ne
    calc
      _ ≤ g.highs.card^2 * (8*(g.nb x).card^2) := Nat.mul_le_mul_left _ hx'
      _ = 8 * (g.highs.card*(g.nb x).card)^2 := by ring
      _ ≤ 8 * g.E.card^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp h]

end Graph

namespace Graph
variable (g : Graph V)

/-- Count via the union of two rectangles for near edges and two for crossings. -/
theorem count_at_edge {x y : V} (e : (x,y) ∈ g.E) (cross : g.Crosses) :
    g.E.card ≤ 2*((g.N₂ x).card+(g.N₂ y).card)*g.C.card +
      2*(g.nb x).card*(g.nb y).card := by
  let D := g.N₂ x ∪ g.N₂ y
  have sub : g.E ⊆ ((D ×ˢ g.C) ∪ (g.C ×ˢ D)) ∪
        ((g.nb x ×ˢ g.nb y) ∪ (g.nb y ×ˢ g.nb x)) := by
    rintro ⟨i,j⟩ hij
    by_cases hi : i ∈ D
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hi,g.vert (g.rev hij)⟩))
    by_cases hj : j ∈ D
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨g.vert hij,hj⟩))
    rw [show D = g.N₂ x ∪ g.N₂ y from rfl, mem_union, not_or] at hi hj
    apply mem_union_right
    rcases cross x y i j e hij hi.1 hi.2 hj.1 hj.2 with ⟨a,b⟩ | ⟨a,b⟩
    · exact mem_union_left _ (mem_product.mpr ⟨g.mem_nb.mpr a,g.mem_nb.mpr b⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨g.mem_nb.mpr b,g.mem_nb.mpr a⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
  simp only [card_product]
  have h : D.card ≤ (g.N₂ x).card+(g.N₂ y).card := card_union_le _ _
  nlinarith [Nat.mul_le_mul_right g.C.card h]

theorem high_cover {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    (large : 8*D^2*g.C.card ≤ g.E.card) (cross : g.Crosses)
    {x y : V} (e : (x,y) ∈ g.E) : g.High x ∨ g.High y := by
  have est := g.count_at_edge e cross
  have hb := Nat.mul_le_mul_right g.C.card
    (Nat.add_le_add (g.balls bd x).1 (g.balls bd y).1)
  unfold High
  by_contra! h
  nlinarith [sq_nonneg (((g.nb x).card : ℤ) - (g.nb y).card)]

def incident := g.highs.filter fun h => ∃ x ∈ g.nb h, x ∉ g.highs

theorem high_iff {x : V} (hx : x ∈ g.C) : x ∈ g.highs ↔ g.High x :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hx,h⟩⟩

theorem incident_iff {h : V} :
    h ∈ g.incident ↔ g.High h ∧ ∃ x, (x,h) ∈ g.E ∧ ¬g.High x := by
  constructor
  · intro hh
    obtain ⟨a,x,hx,hL⟩ := mem_filter.mp hh
    have e := g.rev (g.mem_nb.mp hx)
    exact ⟨(mem_filter.mp a).2,x,e,fun h => hL ((g.high_iff (g.vert e)).mpr h)⟩
  · rintro ⟨a,x,e,hL⟩
    exact mem_filter.mpr ⟨(g.high_iff (g.vert (g.rev e))).mpr a,
      x,g.mem_nb.mpr (g.rev e),fun h => hL ((mem_filter.mp h).2)⟩

/-- If a low vertex is far from a fixed low/high edge, then any sufficiently
large star at that vertex also contains the fixed high endpoint. -/
theorem force_off {x y h : V} (low : ¬g.High x) (ey : (y,h) ∈ g.E)
    (lowY : ¬g.High y) (hx : x ∉ g.N₄ y ∪ g.N₄ h)
    (big : (g.N₄ y ∪ g.N₄ h).card < (g.nb x).card)
    (cross : g.Crosses) (cover : ∀ {a b}, (a,b) ∈ g.E → g.High a ∨ g.High b) :
    (x,h) ∈ g.E := by
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card big
  rw [mem_union,not_or] at hx hz'
  rcases cross y h x z ey (g.mem_nb.mp hz)
    (fun a => hx.1 (g.sub₄ _ a)) (fun a => hx.2 (g.sub₄ _ a))
    (fun a => hz'.1 (g.sub₄ _ a)) (fun a => hz'.2 (g.sub₄ _ a)) with h1|h2
  · exact ((cover h1.1).elim lowY low).elim
  · exact g.rev h2.2

end Graph

#print axioms Graph.high_cover
#print axioms Graph.force_off
#print axioms Graph.high_count

namespace Graph
variable (g : Graph V)

theorem badPairs {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    (S : Finset V) (f : V → V) :
    (S.biUnion fun x => (g.N₄ (f x)) ×ˢ ({x} : Finset V)).card ≤ S.card*D^4 ∧
    (S.biUnion fun x => ({x} : Finset V) ×ˢ (g.N₄ (f x))).card ≤ S.card*D^4 := by
  constructor <;> apply card_biUnion_le_card_mul <;> intro x _ <;>
    simpa using (g.balls bd (f x)).2

theorem two_far {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    {S : Finset V} (hs : 3*D^4 < S.card) (f : V → V) :
    ∃ x ∈ S, ∃ y ∈ S, y ∉ g.N₄ x ∧ y ∉ g.N₄ (f x) ∧ x ∉ g.N₄ (f y) := by
  let B := fun z : V => ({z} : Finset V) ×ˢ g.N₄ z
  let B' := fun z : V => ({z} : Finset V) ×ˢ g.N₄ (f z)
  let B'' := fun z : V => g.N₄ (f z) ×ˢ ({z} : Finset V)
  let T := (S.biUnion B ∪ S.biUnion B') ∪ S.biUnion B''
  have ht : T.card < (S ×ˢ S).card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
          (g.badPairs bd S id).2 (g.badPairs bd S f).2)) (g.badPairs bd S f).1)) ?_
    rw [card_product]
    nlinarith [Nat.mul_lt_mul_of_pos_left hs (show 0 < S.card by omega)]
  obtain ⟨⟨x,y⟩,hp,hout⟩ := exists_mem_notMem_of_card_lt_card ht
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  refine ⟨x,hx,y,hy,?_,?_,?_⟩
  · intro e
    exact hout (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,e⟩⟩)))
  · intro e
    exact hout (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,e⟩⟩)))
  · intro e
    exact hout (mem_union_right _ (mem_biUnion.mpr
      ⟨y,hy,mem_product.mpr ⟨e,mem_singleton_self _⟩⟩))

theorem star_subset {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    (cross : g.Crosses) (cover : ∀ {a b}, (a,b) ∈ g.E → g.High a ∨ g.High b)
    {X : Finset V} (big : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬g.High x ∧ 2*D^4 < (g.nb x).card)
    {h : V} (hh : h ∈ g.incident) :
    ∃ S : Finset V, S ⊆ X ∧ 3*D^4 < S.card ∧ ∀ x ∈ S, (x,h) ∈ g.E := by
  obtain ⟨_,y,ey,ly⟩ := g.incident_iff.mp hh
  let T := g.N₄ y ∪ g.N₄ h
  have q : T.card ≤ 2*D^4 := (card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add (g.balls bd _).2 (g.balls bd _).2)
  refine ⟨X \ T,sdiff_subset,?_,?_⟩
  · have hp := card_sdiff_add_card_inter X T
    have hi := card_le_card (show X ∩ T ⊆ T from fun _ e => (mem_inter.mp e).2)
    omega
  · intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact g.force_off (rich x a).1 ey ly b (q.trans_lt (rich x a).2) cross cover

end Graph
#print axioms Graph.two_far
#print axioms Graph.star_subset

end Green27.Sparse
