import Green27.WalkEdges

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def draw (x : ZMod p) (f : ZMod p → ℝ) := (∑ j ∈ w.users x, f j)/(w.massN:ℝ)
def move (f : ZMod p → ℝ) (x : ZMod p) := w.draw x fun j => f (w.next x j)
def full (f : ZMod p → ℝ) (x : ZMod p) :=
  w.draw x fun j => f (w.next x j) + f (w.leaf x j) + f j
def major (f : ZMod p → ℝ) (x : ZMod p) := ∑ y, w.mat x y * f y

theorem draw_mono {x : ZMod p} {f g : ZMod p → ℝ}
    (h : ∀ j, (x,j) ∈ w.rows → f j ≤ g j) :
    w.draw x f ≤ w.draw x g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun j m => h j (w.user.mp m))) (by positivity)

theorem draw_pos {x : ZMod p} {f : ZMod p → ℝ} (h : ∀ j, (x,j) ∈ w.rows → 0 ≤ f j) :
    0 ≤ w.draw x f :=
  div_nonneg (sum_nonneg (fun j m => h j (w.user.mp m))) (by positivity)

theorem draw_add (x) (f g : ZMod p → ℝ) :
    w.draw x (fun j => f j+g j) = w.draw x f + w.draw x g := by
  simp only [draw,sum_add_distrib,add_div]

theorem draw_mul (x) (c : ℝ) (f : ZMod p → ℝ) :
    w.draw x (fun j => c*f j) = c*w.draw x f := by
  simp only [draw,← mul_sum,mul_div_assoc]

theorem draw_sub (x) (f g : ZMod p → ℝ) :
    w.draw x (fun j => f j-g j) = w.draw x f - w.draw x g := by
  simp only [draw,sum_sub_distrib,sub_div]

theorem draw_const (x) (c : ℝ) :
    w.draw x (fun _ => c) = (w.users x).card/(w.massN:ℝ)*c := by
  simp only [draw,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

theorem draw_one (x) : w.draw x (fun _ => 1) ≤ 1 := by
  rw [draw_const,mul_one,div_le_iff₀ (by exact_mod_cast w.size_pos),one_mul]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem draw_le {x} {f : ZMod p → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, (x,j) ∈ w.rows → f j ≤ c) : w.draw x f ≤ c := by
  refine (w.draw_mono (g:=fun _ => c) h).trans ?_
  have a := w.draw_one x
  rw [draw_const,mul_one] at a
  rw [draw_const]
  exact mul_le_of_le_one_left hc a

theorem major_mono {f g : ZMod p → ℝ} (h : ∀ y, f y ≤ g y) (x : ZMod p) :
    w.major f x ≤ w.major g x :=
  sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (w.mat_pos x y))

theorem major_pos {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    0 ≤ w.major f x :=
  sum_nonneg (fun y _ => mul_nonneg (w.mat_pos x y) (h y))

theorem move_pos {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    0 ≤ w.move f x := w.draw_pos (fun _ _ => h _)

theorem move_full {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.move f x ≤ w.full f x := w.draw_mono fun _ _ =>
    (le_add_of_nonneg_right (h _)).trans (le_add_of_nonneg_right (h _))

theorem has_iff (x j y : ZMod p) :
    w.T.has x j y ↔ w.next x j=y ∨ w.leaf x j=y := by
  have h := w.oriented x j
  unfold Table.has
  rcases h with e|e <;> rw [e]
  exact or_comm

end Tab.Residual
end
#print axioms Tab.Residual.draw_one

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem link_sum (f : ZMod p → ℝ) (x) :
    ∑ y, ((w.links x y).card:ℝ)*f y =
    ∑ j ∈ w.users x, (f (w.next x j)+f (w.leaf x j)) := by
  have a (y) : ((w.links x y).card:ℝ)*f y =
      ∑ j ∈ w.users x, if w.next x j=y ∨ w.leaf x j=y then f y else 0 := by
    have k : ((w.users x).filter (fun j => w.next x j=y ∨ w.leaf x j=y)) = w.links x y := by
      ext j
      simp only [links,Table.linkSet,users,mem_filter,rows,w.has_iff,and_assoc]
    rw [← sum_filter,k,sum_const,nsmul_eq_mul]
  simp_rw [a]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have ne := (w.distinct (w.user.mp hj)).2.2
  have seteq : univ.filter (fun y => w.next x j=y ∨ w.leaf x j=y) =
      {w.next x j,w.leaf x j} := by ext; simp [eq_comm]
  rw [← sum_filter,seteq,sum_pair ne]

theorem full_major {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.full f x ≤ w.major f x := by
  have e : w.users x ⊆ univ.filter (fun y => x ∈ w.T.D ∧ y ∈ w.T.D) := by
    intro j hj
    have a := w.labels (w.user.mp hj)
    exact mem_filter.mpr ⟨mem_univ _,a.1,a.2.1⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=f) e (fun i _ _ => h i)
  unfold major mat matN full draw
  simp only [div_mul_eq_mul_div,← sum_div,Nat.cast_add,add_mul,sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [w.link_sum,sum_add_distrib,add_comm]
  refine add_le_add ?_ le_rfl
  simpa only [sum_filter,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero,ite_mul,
    one_mul,zero_mul] using b

theorem move_major {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.move f x ≤ w.major f x := (w.move_full h x).trans (w.full_major h x)

theorem major_smooth (s : Scale A.card) {f : ZMod p → ℝ}
    (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.major (w.major (w.major f)) x ≤ (A.card:ℝ)^(-0.5000000005:ℝ) * ∑ y, f y := by
  have e : w.major (w.major (w.major f)) x =
      ∑ y, (∑ i, ∑ j, w.mat x i*w.mat i j*w.mat j y)*f y := by
    unfold major
    simp only [mul_sum,sum_mul,mul_assoc]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [e,mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (w.spread s x y) (h y)

theorem move_smooth (s : Scale A.card) {f : ZMod p → ℝ}
    (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.move (w.move (w.move f)) x ≤ (A.card:ℝ)^(-0.5000000005:ℝ) * ∑ y, f y := by
  refine (w.move_major (w.move_pos (w.move_pos h)) x).trans ?_
  refine (w.major_mono (fun y => (w.move_major (w.move_pos h) y).trans
    (w.major_mono (w.move_major h) y)) x).trans (w.major_smooth s h x)

theorem major_total {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) :
    ∑ x, w.major f x ≤ 9 * ∑ y, f y := by
  unfold major
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (w.mat_col y) (h y)

end Tab.Residual
end
#print axioms Tab.Residual.full_major
#print axioms Tab.Residual.major_smooth
#print axioms Tab.Residual.move_smooth

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem row_sum (f : ZMod p × ZMod p → ℝ) :
    (∑ x, w.draw x fun j => f (x,j)) = (∑ e ∈ w.rows, f e)/(w.massN:ℝ) := by
  have eq : w.rows = (univ ×ˢ w.T.D).filter (fun e => e ∈ w.rows) := by
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,(w.labels h).2.1⟩,h⟩,
      fun h => (mem_filter.mp h).2⟩
  unfold draw users
  rw [← sum_div]
  congr 1
  conv_rhs => rw [eq,sum_filter,sum_product]
  simp only [sum_filter]

def lossAt (x : ZMod p) := (if x ∈ w.T.D then (1:ℝ) else 0) - w.draw x (fun _ => 1)

theorem draw_out {x : ZMod p} (hx : x ∉ w.T.D) (f : ZMod p → ℝ) : w.draw x f = 0 := by
  have e : w.users x = ∅ := eq_empty_of_forall_notMem (fun _ h => hx (w.labels (w.user.mp h)).1)
  simp [draw,e]

theorem loss_pos (x) : 0 ≤ w.lossAt x := by
  unfold lossAt
  split
  · exact sub_nonneg.mpr (w.draw_one x)
  · rename_i n
    rw [w.draw_out n,sub_zero]

theorem loss_sum : ∑ x, w.lossAt x = (w.misses:ℝ)/w.massN := by
  have incl : w.rows ⊆ w.T.D ×ˢ w.T.D := filter_subset _ _
  have a : (w.misses:ℝ) = (w.massN:ℝ)*w.massN-w.rows.card := by
    unfold misses
    rw [card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl),card_product,Nat.cast_mul]
  unfold lossAt
  rw [sum_sub_distrib,w.row_sum (fun _ => 1),sum_ite_mem]
  simp only [univ_inter,sum_const,nsmul_eq_mul,mul_one,a]
  change (w.massN:ℝ) - _ = _
  have pp := w.size_pos
  field_simp

theorem row_event (x : ZMod p) (H : ZMod p → Prop) [DecidablePred H] :
    w.draw x (fun j => if H j then 1 else 0) =
      ((w.users x).filter H).card/(w.massN:ℝ) := by
  simp [draw,← sum_filter]

end Tab.Residual
end
#print axioms Tab.Residual.loss_sum

end Green27.Sparse
