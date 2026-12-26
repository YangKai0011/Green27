import Green27.FineRank
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Module
namespace Geometry
variable {X Y : Type}

def Cells (S : Set X) (b : ℝ) (R : X → X → Prop) : Prop :=
  ∃ T : Finset (Set X), (T.card:ℝ) ≤ b ∧ (∀ x ∈ S, ∃ t ∈ T, x ∈ t) ∧
    ∀ t ∈ T, t ⊆ S ∧ ∀ x ∈ t, ∀ y ∈ t, R x y

theorem Cells.mono {S : Set X} {a b : ℝ} {R U : X → X → Prop}
    (c : Cells S a R) (h : a ≤ b) (p : ∀ x y, R x y → U x y) :
    Cells S b U := by
  obtain ⟨T,t,u,v⟩ := c
  exact ⟨T,t.trans h,u,fun i hi => ⟨(v i hi).1,
    fun x hx y hy => p _ _ ((v i hi).2 x hx y hy)⟩⟩

theorem Cells.refine {S : Set X} {a b : ℝ} {R U : X → X → Prop}
    (c : Cells S a R) (p : 0 ≤ b)
    (h : ∀ t : Set X, t ⊆ S → t.Nonempty → (∀ x ∈ t, ∀ y ∈ t, R x y) → Cells t b U) :
    Cells S (a*b) U := by
  obtain ⟨T,size,cover,cond⟩ := c
  have v (t) (ht : t ∈ T) : Cells t b U := by
    by_cases e : t.Nonempty
    · exact h t (cond t ht).1 e (cond t ht).2
    exact ⟨∅,by simpa using p,fun x hx => (e ⟨x,hx⟩).elim,by simp⟩
  unfold Cells at v
  choose! f cap cov sub using v
  refine ⟨T.biUnion f,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_biUnion_le) : ((T.biUnion f).card:ℝ) ≤
      ↑(∑ t ∈ T, (f t).card)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (s:=T) (fun t ht => cap t ht)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size p
  · intro x hx
    obtain ⟨t,ht,xt⟩ := cover x hx
    obtain ⟨u,hu,xu⟩ := cov t ht x xt
    exact ⟨u,mem_biUnion.mpr ⟨t,ht,hu⟩,xu⟩
  intro u hu
  obtain ⟨t,ht,tu⟩ := mem_biUnion.mp hu
  exact ⟨(sub t ht u tu).1.trans (cond t ht).1,(sub t ht u tu).2⟩

theorem net (S : Set X) (R : X → X → Prop) (sym : ∀ x y, R x y → R y x)
    (refl : ∀ x, R x x) {b : ℝ}
    (cap : ∀ T : Finset X, (↑T : Set X) ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ R x y) → (T.card:ℝ) ≤ b)
    {U : X → X → Prop} (tri : ∀ x y z, R x z → R y z → U x y) :
    Cells S b U := by
  let C := {n : ℕ | ∃ T : Finset X, T.card = n ∧ (↑T : Set X) ⊆ S ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ R x y}
  have ne : C.Nonempty := ⟨0,∅,by simp⟩
  have bd : BddAbove C := by
    refine ⟨⌊b⌋₊,?_⟩
    rintro _ ⟨T,rfl,h,k⟩
    exact Nat.le_floor (cap T h k)
  obtain ⟨T,eq,h,k⟩ := Nat.sSup_mem ne bd
  let f (z : X) := {x | x ∈ S ∧ R x z}
  refine ⟨T.image f,(Nat.cast_le.mpr card_image_le).trans (cap T h k),?_,?_⟩
  · intro x hx
    suffices ∃ y ∈ T, R x y by
      obtain ⟨y,hy,r⟩ := this
      exact ⟨_,mem_image_of_mem f hy,hx,r⟩
    by_contra! u
    have xx : x ∉ T := fun t => u x t (refl _)
    have g : (insert x T).card ∈ C := by
      refine ⟨_,rfl,by simp [hx,h,Set.insert_subset_iff],?_⟩
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (ij rfl).elim
      · exact u _ b
      · exact fun r => u _ a (sym _ _ r)
      exact k _ a _ b ij
    have v := le_csSup bd g
    rw [card_insert_of_notMem xx] at v
    omega
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  exact ⟨fun _ e => e.1,fun x hx y hy => tri x y z hx.2 hy.2⟩
end Geometry

open Module
namespace Geometry
variable {X Y : Type}
open MeasureTheory Metric
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem volume_pack {R r : ℝ} (p : 0 < r) (q : 0 ≤ R)
    (T : Finset X) (f : X → F) (bound : ∀ i ∈ T, ‖f i‖ ≤ R)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2*r ≤ dist (f i) (f j)) :
    (T.card:ℝ) ≤ ((R+r)/r)^finrank ℝ F := by
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  let μ := Measure.addHaar (G:=F)
  let A := μ.real (ball 0 1)
  have ap : 0 < A := ENNReal.toReal_pos (measure_ball_pos μ (0:F) (by norm_num : (0:ℝ)<1)).ne'
    measure_ball_lt_top.ne
  have vol (x : F) {t : ℝ} (pos : 0 < t) : μ.real (ball x t) = t^finrank ℝ F * A := by
    rw [measureReal_def,μ.addHaar_ball_of_pos _ pos,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have dis : (↑T : Set X).PairwiseDisjoint (fun i => ball (f i) r) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro x a b
    have a1 := mem_ball.mp a
    have b1 := mem_ball.mp b
    linarith [dist_triangle_left (f i) (f j) x,sep i hi j hj ne]
  have inc : (⋃ i ∈ T, ball (f i) r) ⊆ ball (0:F) (R+r) := by
    intro x hx
    obtain ⟨i,hi,t⟩ := Set.mem_iUnion₂.mp hx
    apply mem_ball.mpr
    have a := dist_triangle x (f i) 0
    simp only [dist_zero_right] at a ⊢
    linarith [mem_ball.mp t,bound i hi]
  have area := measureReal_mono (μ:=μ) inc measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),vol _ (by positivity)] at area
  simp only [vol _ p,sum_const,nsmul_eq_mul,← mul_assoc] at area
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right area ap

theorem volume_net {R r : ℝ} (p : 0 < r) (q : 0 ≤ R)
    {S : Set X} (f : X → F) (bound : ∀ i ∈ S, ‖f i‖ ≤ R) :
    Cells S (((R+r)/r)^finrank ℝ F) (fun x y => dist (f x) (f y) ≤ 4*r) := by
  apply net S (fun x y => dist (f x) (f y) < 2*r)
    (by intro x y; rw [dist_comm]; exact id) (fun x => by rw [dist_self];positivity)
  · intro T ht sep
    exact volume_pack p q T f (fun i h => bound _ (ht h))
      (fun x hx y hy n => le_of_not_gt (sep x hx y hy n))
  intro x y z a b
  linarith [dist_triangle_right (f x) (f y) (f z)]
end Geometry

end
end Green27.Repair
#print axioms Green27.Repair.Geometry.Cells.refine
#print axioms Green27.Repair.Geometry.net
#print axioms Green27.Repair.Geometry.volume_pack
#print axioms Green27.Repair.Geometry.volume_net
