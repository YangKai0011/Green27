import Green27.WalkGood

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def spike (T : Finset (ZMod p)) (g : ℝ) (y : ZMod p) := if y ∈ T then g else 0
def weight (T : Finset (ZMod p)) (g : ℝ) (y : ZMod p) := 1 + spike T g y
def extra (T : Finset (ZMod p)) (g : ℝ) (e : ZMod p × ZMod p) :=
  weight T g e.2 * weight T g (w.tail e) - 1
def bump (T : Finset (ZMod p)) (g : ℝ) (f : ZMod p → ℝ) (x : ZMod p) :=
  w.draw x (fun j => w.extra T g (x,j)*f (w.next x j))
def leak (T : Finset (ZMod p)) (g : ℝ) (x : ZMod p) :=
  w.draw x (fun j => w.extra T g (x,j))

variable {T : Finset (ZMod p)} {g : ℝ}
theorem spike_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) (y) : 0 ≤ spike T g y := by
  unfold spike; split <;> first | assumption | norm_num
theorem weight_ge (hg : 0 ≤ g) (T : Finset (ZMod p)) (y) : 1 ≤ weight T g y :=
  le_add_of_nonneg_right (spike_pos hg _ _)
theorem extra_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) (e) : 0 ≤ w.extra T g e :=
  sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (weight_ge hg _ _) (weight_ge hg _ _))
theorem leak_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) (x) : 0 ≤ w.leak T g x :=
  w.draw_pos fun _ _ => w.extra_pos hg _ _
theorem bump_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) {f : ZMod p → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x) : 0 ≤ w.bump T g f x :=
  w.draw_pos fun _ _ => mul_nonneg (w.extra_pos hg _ _) (hf _)

theorem sum_extra (hg : 0 ≤ g) (T : Finset (ZMod p)) (F : Finset (ZMod p × ZMod p)) :
    ∑ e ∈ F, w.extra T g e ≤
      2*g*((F.filter fun e => ¬Disjoint (w.ends e) T).card:ℝ) +
      g^2*((F.filter fun e => e.2 ∈ T ∧ w.tail e ∈ T).card:ℝ) := by
  have c (P : ZMod p × ZMod p → Prop) [DecidablePred P] (a : ℝ) :
      a*((F.filter P).card:ℝ) = ∑ e ∈ F, if P e then a else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [c,c,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have u : ¬Disjoint (w.ends e) T ↔ e.2 ∈ T ∨ w.tail e ∈ T := by
    simp [ends,disjoint_insert_left]
    tauto
  unfold extra weight spike
  by_cases h : e.2 ∈ T <;> by_cases k : w.tail e ∈ T <;>
    simp only [u,h,k,or_true,true_or,false_or,and_true,true_and,and_false,false_and,
      ite_true,ite_false] <;> nlinarith

theorem leak_graph (hg : 0 ≤ g) (T : Finset (ZMod p)) (x) :
    w.leak T g x ≤ (∑ e ∈ w.graph x, w.extra T g e)/w.massN := by
  let U := (w.users x).image (Prod.mk x)
  have sub : U ⊆ w.graph x := by
    intro e he
    obtain ⟨j,h,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨w.user.mp h,Or.inl rfl⟩
  have b : ∑ e ∈ U, w.extra T g e ≤ ∑ e ∈ w.graph x, w.extra T g e :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => w.extra_pos hg _ _)
  unfold U at b
  rw [sum_image (fun _ _ _ _ a => congrArg Prod.snd a)] at b
  exact div_le_div_of_nonneg_right b (by positivity)

theorem bump_total (hg : 0 ≤ g) {f : ZMod p → ℝ} (hf : ∀ y, 0 ≤ f y)
    {ρ : ℝ} (bound : ∀ y, (∑ e ∈ w.graph y, w.extra T g e)/w.massN ≤ ρ) :
    ∑ x, w.bump T g f x ≤ ρ*∑ y, f y := by
  let nextOf := fun e : ZMod p × ZMod p => w.next e.1 e.2
  unfold bump
  rw [w.row_sum (fun e => w.extra T g e*f (nextOf e)),
      ← sum_fiberwise w.rows nextOf,sum_div,mul_sum]
  apply sum_le_sum
  intro y _
  let F := w.rows.filter fun e => nextOf e=y
  have sub : F ⊆ w.graph y := by
    intro e h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,Or.inr b⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=w.extra T g) sub (fun _ _ _ => w.extra_pos hg _ _)
  have e : (∑ i ∈ F, w.extra T g i*f (nextOf i)) =
      ∑ i ∈ F, w.extra T g i*f y := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [e,← sum_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right b (by positivity)).trans
    (bound y)) (hf y)

end Tab.Residual
end
#print axioms Tab.Residual.sum_extra
#print axioms Tab.Residual.bump_total

end Green27.Sparse
