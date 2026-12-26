import Green27.ExactEnd

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
theorem missing_count :
    T.missing = (↑((univ : Finset (V × V)).filter
      (fun a => ¬ ∃ e, T.input a.1 a.2 e)).card:ℝ) := by
  let R (x z : V) := ∃ e, T.input x z e
  have e (x : V) : number (fun j => T.src j x) =
      ((univ.filter fun z => R x z).card:ℝ) := by
    rw [card_count]
    apply congrArg Nat.cast
    apply card_bij (fun j _ => T.partner x j)
    · intro j h
      exact mem_filter.mpr ⟨mem_univ _,j,(T.oriented (mem_filter.mp h).2).1⟩
    · intro i hi j hj t
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      have h := (T.four i).1
      have k := (T.four j).1
      apply T.unique
      change T.partner x i=T.partner x j at t
      unfold partner at t;unfold src at a b;grind
    intro z hz
    obtain ⟨j,a,b,n⟩ := (mem_filter.mp hz).2
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩,?_⟩
    have k := (T.four j).1
    unfold src at a b;unfold partner;grind
  have f (x : V) : nV V-number (fun j => T.src j x) =
      ∑ z, bit (¬R x z) := by
    rw [e,sub_eq_iff_eq_add]
    have h := card_filter_add_card_filter_not (s:=univ) (R x)
    rw [add_comm,card_univ] at h
    change _ = number (fun z => ¬R x z) + _
    rw [card_count,← Nat.cast_add,h];rfl
  rw [missing,sum_congr rfl (fun i _ => f i)]
  change _ = (↑((univ : Finset (V × V)).filter (fun a => ¬R a.1 a.2)).card:ℝ)
  rw [← card_count,number,Fintype.sum_prod_type]

theorem records_count (Y W : Finset V) :
    T.records Y W =
    (↑(∑ e, ((Y.filter (T.src e)).card*(W.filter (T.dst e)).card)):ℝ) := by
  have q (e) : (((Y.filter (T.src e)).card*(W.filter (T.dst e)).card:ℕ):ℝ) =
      ∑ x ∈ Y, ∑ z ∈ W, bit (T.cross x z e) := by
    rw [Nat.cast_mul,card_filter,card_filter,Nat.cast_sum,Nat.cast_sum,sum_mul_sum]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro z _
    by_cases a : T.src e x <;> by_cases b : T.dst e z <;> simp [bit,cross,a,b]
  simp only [Nat.cast_sum,q,records,number]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun x _ => sum_comm

theorem signs_valid {x e} (h : T.src e x) :
    ((T.sys.u x e=T.l e ∧ x=T.r e) ∨ (T.sys.u x e=T.r e ∧ x=T.l e)) ∧
    ((T.sys.y x e=T.u e ∧ T.sys.v x e=T.v e) ∨
     (T.sys.y x e=T.v e ∧ T.sys.v x e=T.u e)) := by
  have a := (T.oriented h).1
  have b := (T.oriented h).2.1
  simp only [sys]
  unfold input src at a
  unfold output dst at b
  grind
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.missing_count
#print axioms Green27.Repair.Rectangle.Rows.records_count
#print axioms Green27.Repair.Rectangle.Rows.signs_valid
