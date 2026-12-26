import Green27NewChapters

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
/-- A row is indexed exactly once. Left and right are just names for the two
inputs. The marking may even be made separately in each row. -/
structure Rows (V E : Type) where
  l : E → V
  r : E → V
  u : E → V
  v : E → V
  heavy : E → V → V → Prop
  four : ∀ e, l e ≠ r e ∧ l e ≠ u e ∧ l e ≠ v e ∧ r e ≠ u e ∧ r e ≠ v e ∧ u e ≠ v e
  unique : ∀ e j, ((l e=l j ∧ r e=r j) ∨ (l e=r j ∧ r e=l j)) → e=j
  matching : ∀ e, (heavy e (l e) (u e) ∨ heavy e (r e) (v e)) →
    ¬heavy e (l e) (v e) ∧ ¬heavy e (r e) (u e)

def bit (P : Prop) : ℝ := if P then 1 else 0
def number (P : E → Prop) := ∑ e, bit (P e)
theorem bit_pos (P) : 0 ≤ bit P := by unfold bit;split <;> norm_num
theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  unfold bit;split_ifs <;> first | norm_num; done | exact False.elim (by tauto)
theorem bit_or (P Q) : bit (P ∨ Q) ≤ bit P + bit Q := by
  unfold bit;split_ifs <;> norm_num <;> tauto
theorem union {P Q R : E → Prop} (h : ∀ e, P e → Q e ∨ R e) :
    number P ≤ number Q+number R := by
  rw [number,number,number,← sum_add_distrib]
  exact sum_le_sum fun i _ => (bit_mono (h i)).trans (bit_or _ _)
theorem count_mono {P Q : E → Prop} (h : ∀ e, P e → Q e) :
    number P ≤ number Q := sum_le_sum fun e _ => bit_mono (h _)
theorem card_count (P : E → Prop) [DecidablePred P] :
    number P = ((univ.filter P).card:ℝ) := by
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl;intro i _;by_cases h : P i <;> simp [bit,h]

namespace Rows
variable (T : Rows V E)
def src (e : E) (x : V) := x=T.l e ∨ x=T.r e
def dst (e : E) (x : V) := x=T.u e ∨ x=T.v e
def touches (e : E) (x : V) := T.src e x ∨ T.dst e x
def input (x z : V) (e : E) := T.src e x ∧ T.src e z ∧ x≠z
def output (x z : V) (e : E) := T.dst e x ∧ T.dst e z ∧ x≠z
def cross (x z : V) (e : E) := T.src e x ∧ T.dst e z
def light (x z : V) (e : E) := T.cross x z e ∧ ¬T.heavy e x z
def same (x z : V) (e : E) := T.input x z e ∨ T.output x z e
def meet (x z : V) (e : E) := T.same x z e ∨ T.cross x z e ∨ T.cross z x e
def mild (x z : V) (e : E) := T.same x z e ∨ T.light x z e ∨ T.light z x e
def partner (x : V) (e : E) := if x=T.l e then T.r e else T.l e

/-- Complete the heavy matching even when it is empty. The continuation
is always the matched output. The other input is always the first leaf. -/
def diag (e : E) := T.heavy e (T.l e) (T.u e) ∨ T.heavy e (T.r e) (T.v e)
def first (e : E) := if T.diag e then T.u e else T.v e
def second (e : E) := if T.diag e then T.v e else T.u e
def follow (x : V) (e : E) := if x=T.l e then T.first e else T.second e
def other (x : V) (e : E) := if x=T.l e then T.second e else T.first e

theorem paired (e) :
    T.dst e (T.first e) ∧ T.dst e (T.second e) ∧ T.first e ≠ T.second e ∧
    ¬T.heavy e (T.l e) (T.second e) ∧ ¬T.heavy e (T.r e) (T.first e) := by
  unfold first second dst
  by_cases h : T.diag e
  · rw [if_pos h,if_pos h]
    exact ⟨Or.inl rfl,Or.inr rfl,(T.four e).2.2.2.2.2,T.matching e h⟩
  rw [if_neg h,if_neg h]
  exact ⟨Or.inr rfl,Or.inl rfl,(T.four e).2.2.2.2.2.symm,not_or.mp h⟩

theorem oriented {x e} (h : T.src e x) :
    T.input x (T.partner x e) e ∧ T.output (T.follow x e) (T.other x e) e ∧
      T.light x (T.other x e) e ∧ T.light (T.partner x e) (T.follow x e) e := by
  obtain ⟨u,v,n,b,c⟩ := T.paired e
  have a := (T.four e).1
  rcases h with rfl|rfl <;>
    simp only [partner,follow,other,if_pos rfl,if_neg a.symm] 
  · exact ⟨⟨Or.inl rfl,Or.inr rfl,a⟩,⟨u,v,n⟩,⟨⟨Or.inl rfl,v⟩,b⟩,⟨⟨Or.inr rfl,u⟩,c⟩⟩
  exact ⟨⟨Or.inr rfl,Or.inl rfl,a.symm⟩,⟨v,u,n.symm⟩,⟨⟨Or.inr rfl,u⟩,c⟩,⟨⟨Or.inl rfl,v⟩,b⟩⟩

theorem separate {e x z} (a : T.src e x) (b : T.dst e z) : x ≠ z := by
  obtain ⟨_,p,q,r,s,_⟩ := T.four e
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> assumption
theorem inputs (x z) : number (T.input x z) ≤ 1 := by
  rw [card_count,Nat.cast_le_one]
  apply card_le_one.mpr
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  apply T.unique
  unfold input src at a b
  grind
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.oriented
#print axioms Green27.Repair.Rectangle.Rows.inputs

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
theorem srcSize (e) : number (T.src e) ≤ 2 := by
  rw [card_count]
  have k : univ.filter (T.src e) ⊆ {T.l e,T.r e} := by
    intro x hx
    simpa only [mem_insert,mem_singleton,src] using (mem_filter.mp hx).2
  exact_mod_cast (card_le_card k).trans card_le_two
theorem cover_src (x) : number (fun e => T.src e x) ≤ nV V := by
  have h (e) : bit (T.src e x) ≤ ∑ z, bit (T.input x z e) := by
    refine le_trans ?_ (single_le_sum (f:=fun z => bit (T.input x z e))
      (fun _ _ => bit_pos _) (mem_univ (T.partner x e)))
    exact bit_mono (fun a => (T.oriented a).1)
  refine (sum_le_sum (s:=univ) fun i _ => h i).trans ?_
  rw [sum_comm]
  simpa only [number,sum_const,card_univ,nsmul_eq_mul,mul_one,nV] using
    (sum_le_sum (s:=univ) fun z _ => T.inputs x z)

def prob (x : V) (e : E) := bit (T.src e x)/nV V
def sys : System V E where
  y := T.follow
  u := T.partner
  v := T.other
  p := T.prob
  nonneg := fun _ _ => div_nonneg (bit_pos _) (Nat.cast_nonneg _)
  bound := by
    intro x
    haveI : Nonempty V := ⟨x⟩
    have p : 0 < nV V := by unfold nV;positivity
    unfold prob
    rw [← sum_div,div_le_iff₀ p,one_mul]
    exact T.cover_src x
  distinct := by
    intro x e k
    have h : T.src e x := by by_contra n;exact k (by simp [prob,bit,n])
    obtain ⟨a,b,_,_⟩ := T.oriented h
    exact ⟨T.separate h b.1,a.2.2,T.separate h b.2.1,(T.separate a.2.1 b.1).symm,
      b.2.2,T.separate a.2.1 b.2.1⟩

theorem single {P : E → Prop} (x : V) (F : E → ℝ)
    (h : ∀ e, T.src e x → F e ≤ bit (P e)) :
    (T.sys.draw x).E F ≤ number P / nV V := by
  rw [draw_eq,number,sum_div]
  apply sum_le_sum;intro e _
  change T.prob x e * F e ≤ _
  rw [prob,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases a : T.src e x
  · simpa only [bit,if_pos a,one_mul] using h e a
  simpa only [bit,if_neg a,zero_mul] using bit_pos (P e)

theorem total {P : E → Prop} (F : V → E → ℝ)
    (h : ∀ x e, T.src e x → F x e ≤ bit (P e)) :
    (∑ x, (T.sys.draw x).E (F x)) ≤ 2*number P / nV V := by
  simp only [draw_eq]
  rw [sum_comm,number,mul_sum,sum_div]
  apply sum_le_sum;intro e _
  refine le_trans (sum_le_sum (s:=univ) fun x _ => show T.sys.p x e * F x e ≤
    T.sys.p x e * bit (P e) from ?_) ?_
  · by_cases a : T.src e x
    · exact mul_le_mul_of_nonneg_left (h _ _ a) (T.sys.nonneg _ _)
    simp [sys,prob,bit,a]
  rw [← sum_mul]
  change (∑ x, T.prob x e) * _ ≤ _
  unfold prob
  rw [← sum_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (T.srcSize _) (bit_pos _)) (Nat.cast_nonneg _)
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.sys
#print axioms Green27.Repair.Rectangle.Rows.total
