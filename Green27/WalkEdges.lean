import Green27.WalkGraph

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def near (z y : ZMod p) :=
  ((w.graph z).filter fun e => y ∈ w.ends e).biUnion w.ends

theorem near_size (z y : ZMod p) : (w.near z y).card ≤ deg A.card * 2 := by
  refine (card_biUnion_le_card_mul _ _ 2 (fun e _ => card_le_two)).trans
    (Nat.mul_le_mul_right _ (w.degree z y))

theorem neighbor {z y x : ZMod p} {e} (g : e ∈ w.graph z)
    (hy : y ∈ w.ends e) (hx : x ∈ w.ends e) : x ∈ w.near z y :=
  mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨g,hy⟩,hx⟩

def span (z : ZMod p) (S : Finset (ZMod p)) :=
  ((w.graph z).filter fun e => e.2 ∈ S ∧ w.tail e ∈ S).card

def mimic (z : ZMod p) (e : ZMod p × ZMod p) : Prop :=
  ∃ b ∈ w.graph z, e.2=b.2 ∧ w.tail e=w.tail b

theorem outside {z : ZMod p} (hz : z ∉ w.T.D) : w.graph z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  obtain ⟨r,a⟩ := mem_filter.mp h
  obtain ⟨u,_,v,_⟩ := w.labels r
  rcases a with k|k
  · exact hz (k ▸ u)
  exact hz (k ▸ v)

theorem span_out {z : ZMod p} (hz : z ∉ w.T.D) (S : Finset (ZMod p)) :
    w.span z S = 0 := by simp [span,w.outside hz]

theorem cap_touch (z : ZMod p) (Y : Finset (ZMod p)) :
    ((w.graph z).filter fun e => ¬Disjoint (w.ends e) Y).card ≤ Y.card * deg A.card := by
  let f := fun y => (w.graph z).filter (fun e => y ∈ w.ends e)
  apply le_trans _ (card_biUnion_le_card_mul Y f _ (fun y _ => w.degree _ _))
  apply card_le_card
  intro e h
  obtain ⟨g,c⟩ := mem_filter.mp h
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp c
  exact mem_biUnion.mpr ⟨y,b,mem_filter.mpr ⟨g,a⟩⟩

theorem global_touch (Y : Finset (ZMod p)) :
    (w.rows.filter fun e => ¬Disjoint (w.ends e) Y).card ≤ Y.card * (9*w.massN) := by
  let f := fun y => w.rows.filter (fun e => y ∈ w.ends e)
  apply le_trans _ (card_biUnion_le_card_mul Y f _ (fun y _ => w.global_degree _))
  apply card_le_card
  intro e h
  obtain ⟨g,c⟩ := mem_filter.mp h
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp c
  exact mem_biUnion.mpr ⟨y,b,mem_filter.mpr ⟨g,a⟩⟩

end Tab.Residual
end
#print axioms Tab.Residual.cap_touch

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem pair_sum {ι : Type*} (s : Scale A.card) (B : Finset ι)
    (a b : ι → ZMod p) {H : ZMod p × ZMod p → Prop} [DecidablePred H]
    (h : ∀ e ∈ w.rows, H e → ∃ u ∈ B, e.2=a u ∧ w.tail e=b u) :
    ((w.rows.filter H).card:ℝ) ≤ B.card*(A.card:ℝ)^entryExp := by
  let f := fun i => w.rows.filter (fun e => e.2=a i ∧ w.tail e=b i)
  have sub : w.rows.filter H ⊆ B.biUnion f := by
    intro e he
    obtain ⟨r,d⟩ := mem_filter.mp he
    obtain ⟨u,k,l⟩ := h _ r d
    exact mem_biUnion.mpr ⟨u,k,mem_filter.mpr ⟨r,l⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul B (fun u => ((f u).card : ℝ))
    ((A.card:ℝ)^entryExp) (fun u _ => (w.global_pair s (a u) (b u)).2)

theorem mimic_count (s : Scale A.card) (z : ZMod p) :
    ((w.rows.filter (w.mimic z)).card : ℝ) ≤ (9*w.massN:ℝ)*(A.card:ℝ)^entryExp := by
  refine (w.pair_sum (H:=w.mimic z) s (w.graph z) Prod.snd w.tail (fun _ _ h => h)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.graph_size z)
    (Real.rpow_nonneg s.pos.le _)

theorem global_span (s : Scale A.card) (Y : Finset (ZMod p)) :
    ((w.rows.filter fun e => e.2 ∈ Y ∧ w.tail e ∈ Y).card:ℝ) ≤
      (Y.card:ℝ)^2*(A.card:ℝ)^entryExp := by
  have k : (↑(Y ×ˢ Y).card:ℝ) = (Y.card:ℝ)^2 := by rw [card_product,Nat.cast_mul,sq]
  rw [← k]
  exact w.pair_sum s _ Prod.fst Prod.snd (fun e _ h =>
    ⟨(e.2,w.tail e),mem_product.mpr h,rfl,rfl⟩)

def users (i : ZMod p) := w.T.D.filter fun j => (i,j) ∈ w.rows

theorem user {i j : ZMod p} : j ∈ w.users i ↔ (i,j) ∈ w.rows :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(w.labels h).2.1,h⟩⟩

theorem row_touch (x : ZMod p) (Y : Finset (ZMod p)) :
    ((w.users x).filter fun j => ¬Disjoint (w.ends (x,j)) Y).card ≤ Y.card*deg A.card := by
  refine le_trans ?_ (w.cap_touch x Y)
  apply card_le_card_of_injOn (Prod.mk x)
  · intro j h
    obtain ⟨u,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨w.user.mp u,Or.inl rfl⟩,k⟩
  intro j _ k _ e
  exact congrArg Prod.snd e

end Tab.Residual
end
#print axioms Tab.Residual.mimic_count
#print axioms Tab.Residual.global_span
#print axioms Tab.Residual.row_touch

end Green27.Sparse
