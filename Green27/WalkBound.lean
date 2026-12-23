import Green27.TableBounds
import Green27.Resolution

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
variable (w : Residual A)
abbrev massN := w.T.D.card
abbrev links := w.T.linkSet w.I (light A.card)
def matN (x y : ZMod p) :=
  (if x ∈ w.T.D ∧ y ∈ w.T.D then 1 else 0) + (w.links x y).card
def mat (x y : ZMod p) : ℝ := (w.matN x y:ℝ)/w.massN

theorem size_pos : 0 < w.massN := lt_of_le_of_lt (Nat.zero_le _) w.size

theorem link_rows (x : ZMod p) : (∑ y, (w.links x y).card) ≤ w.massN*2 := by
  unfold links Table.linkSet
  rw [Greedy.double_count univ w.T.D
    (fun y j => (x,j) ∈ w.T.pool w.I (light A.card) ∧ w.T.has x j y)]
  apply le_trans (sum_le_card_nsmul _ _ 2 _)
  · exact le_rfl
  intro j _
  refine le_trans (card_le_card ?_) (card_le_two
    (a:=(w.T.f x j).1) (b:=(w.T.f x j).2))
  intro y hy
  rw [mem_insert,mem_singleton]
  exact (mem_filter.mp hy).2.2.imp Eq.symm Eq.symm

theorem link_cols (y : ZMod p) : (∑ x, (w.links x y).card) ≤ w.massN*8 := by
  let sets := fun x => ({x} : Finset (ZMod p)) ×ˢ w.links x y
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (ZMod p)) : Set (ZMod p)) sets := by
    intro x _ z _ ne
    exact disjoint_left.mpr fun _ h k => ne
      ((mem_singleton.mp (mem_product.mp h).1).symm.trans (mem_singleton.mp (mem_product.mp k).1))
  have sub : univ.biUnion sets ⊆
      (w.T.D ×ˢ w.T.D).filter fun z => w.T.has z.1 z.2 y := by
    rintro ⟨i,j⟩ h
    obtain ⟨x,_,h⟩ := mem_biUnion.mp h
    have e : i=x := mem_singleton.mp (mem_product.mp h).1
    subst i
    obtain ⟨a,b,c⟩ := mem_filter.mp (mem_product.mp h).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨w.incl (Table.members b).1,a⟩,c⟩
  have bound := (card_le_card sub).trans (w.T.incidence_cap y)
  rw [card_biUnion dis] at bound
  simpa [sets] using bound

theorem mass {g : ZMod p → ℕ} (bound : ∑ x, g x ≤ w.massN*9) :
    ∑ x, (g x:ℝ)/(w.massN:ℝ) ≤ 9 := by
  have pos := w.size_pos
  rw [← sum_div, ← Nat.cast_sum,div_le_iff₀ (by positivity)]
  exact_mod_cast (by rw [mul_comm]; exact bound : (∑ x, g x) ≤ 9*w.massN)

theorem mat_row (x : ZMod p) : (∑ y, w.mat x y) ≤ 9 := by
  apply w.mass (g:=w.matN x)
  unfold matN
  rw [sum_add_distrib,← Greedy.cardif]
  have sub : univ.filter (fun y => x ∈ w.T.D ∧ y ∈ w.T.D) ⊆ w.T.D :=
    fun _ h => (mem_filter.mp h).2.2
  have b : (univ.filter (fun y => x ∈ w.T.D ∧ y ∈ w.T.D)).card ≤ w.massN := card_le_card sub
  have h := w.link_rows x
  omega

theorem mat_col (y : ZMod p) : (∑ x, w.mat x y) ≤ 9 := by
  apply w.mass (g:=fun x => w.matN x y)
  unfold matN
  rw [sum_add_distrib,← Greedy.cardif]
  have sub : univ.filter (fun x => x ∈ w.T.D ∧ y ∈ w.T.D) ⊆ w.T.D :=
    fun _ h => (mem_filter.mp h).2.1
  have b : (univ.filter (fun x => x ∈ w.T.D ∧ y ∈ w.T.D)).card ≤ w.massN := card_le_card sub
  have h := w.link_cols y
  omega

theorem mat_pos (x y : ZMod p) : 0 ≤ w.mat x y := by unfold mat; positivity

theorem mat_entry (s : Scale A.card) (x y : ZMod p) :
    Cost A.card (w.mat x y) (-0.49999999994) := by
  have l : Cost A.card (w.links x y).card entryExp := by
    by_cases e : x ∈ w.I
    · refine (w.entry s e y).smaller (by positivity) (Nat.cast_le.mpr (card_le_card ?_))
      intro j h
      exact mem_filter.mpr ⟨(Table.members (mem_filter.mp h).2.1).2.1,(mem_filter.mp h).2.2⟩
    have b : w.links x y = ∅ := eq_empty_of_forall_notMem fun _ h =>
      e (Table.members (mem_filter.mp h).2.1).1
    rw [b,card_empty,Nat.cast_zero]
    exact ⟨le_rfl,Real.rpow_nonneg s.pos.le _⟩
  have a := (s.const (by norm_num : (0:ℝ)≤1) (by norm_num)).sum l s
    (d:=entryExp+gap) (by norm_num [gap,entryExp]) le_rfl
  have u : w.matN x y ≤ 1+(w.links x y).card := by unfold matN; split <;> omega
  have bound := a.smaller (Nat.cast_nonneg (w.matN x y) : (0:ℝ)≤_) (by exact_mod_cast u)
  exact (bound.over s (w.bounds s).1).up s (by norm_num [entryExp,gap,beta])

theorem mat_rect (s : Scale A.card) (Y W : Finset (ZMod p))
    (hy : Cost A.card Y.card cutExp) (hw : Cost A.card W.card cutExp) :
    Cost A.card (∑ i ∈ Y, ∑ u ∈ W, w.mat i u) 0.499999991 := by
  have r := w.rectangle s Y W hy hw
  have e : (∑ i ∈ Y, ∑ u ∈ W, w.matN i u) ≤
      Y.card*W.card + ∑ i ∈ Y, ∑ u ∈ W, (w.links i u).card := by
    have bound := sum_le_sum (s:=Y) (f:=fun i => ∑ u ∈ W, w.matN i u)
      (g:=fun i => ∑ u ∈ W, (1+(w.links i u).card)) (fun i _ =>
        sum_le_sum (fun u _ => by unfold matN; split <;> omega))
    simpa [sum_add_distrib] using bound
  have u := (hy.prod hw s).sum r s (d:=rectExp+gap)
    (by norm_num [gap,rectExp,cutExp]) le_rfl
  have v := u.smaller (Nat.cast_nonneg (∑ i ∈ Y, ∑ u ∈ W, w.matN i u) : (0:ℝ) ≤ _)
    (by exact_mod_cast e)
  unfold mat
  simp only [← sum_div,← Nat.cast_sum]
  exact (v.over s (w.bounds s).1).up s (by norm_num [rectExp,gap,beta])

end Tab.Residual
end
#print axioms Tab.Residual.mat_rect

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

/-- The two tails and the central rectangle all have strict slack, in n units. -/
theorem spread (s : Scale A.card) (x z : ZMod p) :
    ∑ i, ∑ j, w.mat x i * w.mat i j * w.mat j z ≤
      (A.card:ℝ)^(-0.5000000005:ℝ) := by
  let t := (A.card:ℝ)^cutExp
  have tpos : 0 < t := Real.rpow_pos_of_pos s.pos _
  have b : (2:ℝ) ≤ t := ((s.const (by norm_num) (by norm_num)).up s
    (by norm_num [gap,cutExp])).2
  have floor : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have room : (9:ℝ) ≤ (⌊t⌋₊:ℝ)*(100/t) := by
    rw [← mul_div_assoc,le_div_iff₀ tpos]
    linarith
  have ok {Y : Finset (ZMod p)} (h : Y.card ≤ ⌊t⌋₊) : Cost A.card Y.card cutExp :=
    ⟨by positivity,(Nat.cast_le.mpr h).trans (Nat.floor_le tpos.le)⟩
  refine (Green27.Resolution.triple_bound w.mat x z 9 (100/t)
    ((A.card:ℝ)^(-0.49999999994:ℝ)) ((A.card:ℝ)^(0.499999991:ℝ))
    ⌊t⌋₊ w.mat_pos (fun i j => (w.mat_entry s i j).2) w.mat_row w.mat_col
    (by norm_num) (by positivity) (Real.rpow_nonneg s.pos.le _) room
    (fun X Y h k => (w.mat_rect s X Y (ok h) (ok k)).2)).trans ?_
  have d := (s.const (by norm_num : (0:ℝ) ≤ 100) (by norm_num)).over s
    (le_refl ((A.card:ℝ)^cutExp))
  have a := ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod d s).prod
    (s.const (by norm_num : (0:ℝ) ≤ 9^2) (by norm_num)) s
  have c := ((s.npow (-0.49999999994)).times 2 s).prod (s.npow 0.499999991) s
  exact (a.sum c s (by norm_num [gap,cutExp]) (by norm_num [gap])).2

end Tab.Residual
end
#print axioms Tab.Residual.spread

end Green27.Sparse
