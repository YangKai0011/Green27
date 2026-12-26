import Green27NewChapters

set_option maxHeartbeats 1500000

/- RectOrientation -/
section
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
end

/- RectLocal -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
theorem ite_bit (P : Prop) [Decidable P] : (if P then (1:ℝ) else 0) = bit P := by
  by_cases h : P <;> simp [bit,h]
def three (x u v : V) (e : E) := T.same x u e ∨ T.same x v e ∨ T.same u v e

theorem graph_bound (b : Bool) (x : V) (F : V → V → ℝ) (P : E → Prop)
    (h : ∀ i e, T.src e i → (x=i ∨ x=T.follow i e) →
      F (T.partner i e) (T.other i e) ≤ bit (P e)) :
    T.sys.graph b x F ≤ 2*number P/nV V := by
  cases b
  · apply T.total (P:=P)
    intro i e a
    change (if T.follow i e=x then F (T.partner i e) (T.other i e) else 0) ≤ _
    split
    · rename_i t;exact h i e a (.inr t.symm)
    exact bit_pos _
  refine (T.single (P:=P) x _ (fun e a => h x e a (.inl rfl))).trans ?_
  have p : 0 ≤ number P := sum_nonneg fun _ _ => bit_pos _
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem deg (b x z) :
    T.sys.degree b x z ≤ 2*number (T.mild x z)/nV V := by
  apply T.graph_bound
  intro i e a q
  rw [ite_bit]
  apply bit_mono
  obtain ⟨p,r,t,u⟩ := T.oriented a
  rintro (rfl|rfl) <;> rcases q with rfl|rfl
  · exact .inl (.inl p)
  · exact .inr (.inr u)
  · exact .inr (.inl t)
  exact .inl (.inr r)

theorem edge (b x u v) :
    T.sys.graph b x (pairTest u v) ≤ 2*number (T.three x u v)/nV V := by
  apply T.graph_bound
  intro i e a q
  unfold pairTest
  rw [ite_bit]
  apply bit_mono
  obtain ⟨p,r,_,_⟩ := T.oriented a
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rcases q with rfl|rfl
  · exact .inl (.inl p)
  · exact .inr (.inl (.inr r))
  · exact .inr (.inl (.inl p))
  exact .inl (.inr r)

theorem pair (u v) : T.sys.global u v ≤ 2*number (T.meet u v)/nV V := by
  apply T.total (P:=T.meet u v)
  intro i e a
  change pairTest u v (T.partner i e) (T.other i e) ≤ _
  rw [pairTest,ite_bit]
  apply bit_mono
  obtain ⟨p,r,_,_⟩ := T.oriented a
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨p.2.1,r.2.1⟩)
  exact .inr (.inr ⟨p.2.1,r.2.1⟩)

def event (x z : V) (e : E) :=
  bit (z=T.follow x e)+bit (z=T.partner x e)+bit (z=T.other x e)
theorem event_le {x z e} (a : T.src e x) :
    T.event x z e ≤ bit (T.input x z e ∨ T.cross x z e) := by
  obtain ⟨p,r,_,_⟩ := T.oriented a
  have y := T.separate p.2.1 r.1
  have u := T.separate p.2.1 r.2.1
  have v := r.2.2
  unfold event
  by_cases k : z=T.partner x e
  · subst z;have w : T.input x (T.partner x e) e ∨ T.cross x (T.partner x e) e := Or.inl p
    simp [bit,y,u,w]
  by_cases l : z=T.follow x e
  · subst z;have w : T.cross x (T.follow x e) e := ⟨a,r.1⟩
    simp [bit,k,v,w]
  by_cases b : z=T.other x e
  · subst z;have w : T.cross x (T.other x e) e := ⟨a,r.2.1⟩
    simp [bit,k,l,w]
  simp only [bit,if_neg b,if_neg k,if_neg l,add_zero]
  split <;> norm_num

theorem entry_eq (x z) : T.sys.matrix x z = (T.sys.draw x).E (T.event x z) := by
  rw [matrix,M]
  congr 1;funext e
  simp only [sys,event,ite_bit]
theorem entry (x z) :
    T.sys.matrix x z ≤ (1+number (T.cross x z))/nV V := by
  rw [T.entry_eq]
  refine (T.single (P:=fun e => T.input x z e ∨ T.cross x z e) x
    (T.event x z) (fun _ a => T.event_le a)).trans ?_
  exact div_le_div_of_nonneg_right ((union (fun _ a => a)).trans
    (add_le_add (T.inputs x z) le_rfl)) (Nat.cast_nonneg _)
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.deg
#print axioms Green27.Repair.Rectangle.Rows.edge
#print axioms Green27.Repair.Rectangle.Rows.pair
#print axioms Green27.Repair.Rectangle.Rows.entry

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
structure Data where
  K : ℝ
  α : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  kp : 1 ≤ K
  cp : 0 < c
  cu : c < 1/8
  ap : 0 ≤ α
  au : α < c/2
  light : c/2 ≤ a
  gap : c/2 < b-2*α

namespace Rows
variable (T : Rows V E)
/-- The four records of a row are its four input-output incidences. -/
def records (Y W : Finset V) := ∑ x ∈ Y, ∑ z ∈ W, number (T.cross x z)
structure Bounds (d : Data) : Prop where
  out : ∀ x z, number (T.output x z) ≤ d.K
  cap : ∀ x z, number (T.cross x z) ≤ d.K*nV V^(1/2+d.α)
  rare : ∀ x z, number (T.light x z) ≤ d.K*nV V^(1/2-d.a)
  small : ∀ Y W : Finset V, (Y.card:ℝ) ≤ nV V^(1/2+d.c) →
    (W.card:ℝ) ≤ nV V^(1/2+d.c) → T.records Y W ≤ d.K*nV V^(3/2-d.b)

variable {d : Data}
theorem same_cap (h : T.Bounds d) (x z) : number (T.same x z) ≤ 2*d.K :=
  (union (Q:=T.input x z) (R:=T.output x z) (fun _ a => a)).trans
    (by linarith [T.inputs x z,h.out x z,d.kp])

theorem columns (h : T.Bounds d) (p : 0 < nV V) (z) : ∑ x, T.sys.matrix x z ≤ 4*d.K := by
  simp_rw [T.entry_eq]
  refine (T.total (P:=fun e => T.touches e z) (fun x => T.event x z)
    (fun x e a => (T.event_le a).trans (bit_mono (by
      rintro (k|k);exact Or.inl k.2.1;exact Or.inr k.2)))).trans ?_
  have dst_le : number (fun e => T.dst e z) ≤ nV V*d.K := by
    have t (e) : bit (T.dst e z) ≤ ∑ i, bit (T.output z i e) := by
      by_cases j : T.dst e z
      · obtain ⟨i,b,c⟩ : ∃ i, T.dst e i ∧ z≠i := by
          have w := (T.four e).2.2.2.2.2
          rcases j with rfl|rfl
          · exact ⟨_,Or.inr rfl,w⟩
          exact ⟨_,Or.inl rfl,w.symm⟩
        exact (bit_mono (fun k => (show T.output z i e from ⟨k,b,c⟩))).trans
          (single_le_sum (f:=fun i => bit (T.output z i e)) (fun _ _ => bit_pos _) (mem_univ i))
      rw [bit,if_neg j];exact sum_nonneg fun _ _ => bit_pos _
    refine (sum_le_sum (s:=univ) (fun i _ => t i)).trans ?_
    rw [sum_comm]
    simpa only [number,nV,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => h.out z i)
  have a := union (P:=fun e => T.touches e z) (Q:=fun e => T.src e z)
    (R:=fun e => T.dst e z) (fun _ a => a)
  rw [div_le_iff₀ p]
  nlinarith [T.cover_src z,d.kp]

theorem pairs (h : T.Bounds d) (m : 1 ≤ nV V) (x z) :
    T.sys.global x z ≤ 8*d.K*nV V^(-1/2+d.α) := by
  have p : 0 < nV V := by linarith
  have l := union (P:=T.meet x z) (Q:=T.same x z)
    (R:=fun e => T.cross x z e ∨ T.cross z x e) (fun _ a => a)
  have v := union (P:=fun e => T.cross x z e ∨ T.cross z x e)
    (Q:=T.cross x z) (R:=T.cross z x) (fun _ a => a)
  refine (T.pair x z).trans ?_
  rw [div_le_iff₀ p,mul_assoc,← Real.rpow_add_one p.ne',
      show (-1/2:ℝ)+d.α+1=1/2+d.α by ring]
  have t := Real.one_le_rpow m (by linarith [d.ap] : (0:ℝ) ≤ 1/2+d.α)
  linarith only [l,v,h.cap x z,h.cap z x,T.same_cap h x z,
    mul_le_mul_of_nonneg_left t (by linarith [d.kp] : 0 ≤ d.K)]

theorem degrees (h : T.Bounds d) (m : 1 ≤ nV V) (b x z) :
    T.sys.degree b x z ≤ 8*d.K*nV V^(-1/2-d.c/2) := by
  have p : 0 < nV V := by linarith
  have l := union (P:=T.mild x z) (Q:=T.same x z)
    (R:=fun e => T.light x z e ∨ T.light z x e) (fun _ a => a)
  have v := union (P:=fun e => T.light x z e ∨ T.light z x e)
    (Q:=T.light x z) (R:=T.light z x) (fun _ a => a)
  refine (T.deg b x z).trans ?_
  rw [div_le_iff₀ p,mul_assoc,← Real.rpow_add_one p.ne',
      show (-1/2:ℝ)-d.c/2+1=1/2-d.c/2 by ring]
  have t := Real.one_le_rpow m (by linarith [d.cu] : (0:ℝ) ≤ 1/2-d.c/2)
  have k : 0 ≤ d.K := by linarith [d.kp]
  have w := Real.rpow_le_rpow_of_exponent_le m (by linarith [d.light] : 1/2-d.a ≤ 1/2-d.c/2)
  linarith only [l,v,h.rare x z,h.rare z x,T.same_cap h x z,
    mul_le_mul_of_nonneg_left t k,mul_le_mul_of_nonneg_left w k]

theorem edges (h : T.Bounds d) (b x y z) :
    T.sys.graph b x (pairTest y z) ≤ 12*d.K/nV V := by
  refine (T.edge b x y z).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have l := union (P:=T.three x y z) (Q:=T.same x y)
    (R:=fun e => T.same x z e ∨ T.same y z e) (fun _ a => a)
  have v := union (P:=fun e => T.same x z e ∨ T.same y z e)
    (Q:=T.same x z) (R:=T.same y z) (fun _ a => a)
  linarith [T.same_cap h x y,T.same_cap h x z,T.same_cap h y z]
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.columns
#print axioms Green27.Repair.Rectangle.Rows.pairs
#print axioms Green27.Repair.Rectangle.Rows.degrees
#print axioms Green27.Repair.Rectangle.Rows.edges
end

/- RectSpread -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Data
variable (d : Data)
def error (m : ℝ) :=
  2*(8*d.K*m^(-1/2-d.c))*(4*d.K)^2+
    (2*d.K*m^(-1/2+d.α))^2*(m^(2*d.c)+d.K*m^(1/2-d.b))

theorem eventually_third (C x y : ℝ) (h : x < y) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C*(n:ℝ)^x ≤ (n:ℝ)^y/3 := by
  obtain ⟨N,t⟩ := large_for (sub_pos.mpr h) (3*C)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨p,q⟩ := t n hn
  rw [Real.rpow_sub p.pos,le_div_iff₀ (Real.rpow_pos_of_pos p.pos x)] at q
  linarith

theorem threshold :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → d.error n ≤ (n:ℝ)^(-1/2-d.c/2) := by
  let y := -1/2-d.c/2
  let z := -1/2+d.α
  obtain ⟨N₁,h₁⟩ := eventually_third (2*(8*d.K)*(4*d.K)^2) (-1/2-d.c) y
    (by unfold y;linarith [d.cp])
  obtain ⟨N₂,h₂⟩ := eventually_third ((2*d.K)^2) (z+z+2*d.c) y
    (by unfold z y;linarith [d.cu,d.au])
  obtain ⟨N₃,h₃⟩ := eventually_third ((2*d.K)^2*d.K) (z+z+(1/2-d.b)) y
    (by unfold z y;linarith [d.gap])
  refine ⟨1+N₁+N₂+N₃,fun n hn => ?_⟩
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have a := h₁ n (by omega)
  have b := h₂ n (by omega)
  have c := h₃ n (by omega)
  rw [Real.rpow_add p,Real.rpow_add p] at b c
  unfold y at a b c
  unfold z at b c
  unfold error
  linarith only [a,b,c]
end Data
namespace Rows
variable (T : Rows V E)
variable {d : Data}
theorem rect (h : T.Bounds d) (p : 0 < nV V) {Y W : Finset V}
    (l : (Y.card:ℝ) ≤ nV V^(1/2+d.c)) (k : (W.card:ℝ) ≤ nV V^(1/2+d.c)) :
    ∑ i ∈ Y, ∑ j ∈ W, T.sys.matrix i j ≤
      nV V^(2*d.c)+d.K*nV V^(1/2-d.b) := by
  refine (sum_le_sum (s:=Y) (fun i _ => sum_le_sum (s:=W)
    (fun j _ => T.entry i j))).trans ?_
  simp only [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_iff₀ p,add_mul,mul_assoc d.K,← Real.rpow_add_one p.ne',
    ← Real.rpow_add_one p.ne',show (1/2:ℝ)-d.b+1=3/2-d.b by ring]
  apply add_le_add _ (h.small Y W l k)
  rw [show 2*d.c+1=1/2+d.c+(1/2+d.c) by ring,Real.rpow_add p]
  exact mul_le_mul l k (Nat.cast_nonneg _) (by positivity)

theorem pow3 (g : System V E) (x z) :
    g.power 3 x z = ∑ i, ∑ j, g.matrix x i*g.matrix i j*g.matrix j z := by
  have e (i) : (∑ j, g.matrix x i*g.matrix i j*g.matrix j z) =
      g.matrix x i * g.M (fun j => g.matrix j z) i := by
    simp_rw [mul_assoc,← mul_sum,g.apply_matrix]
  simp_rw [e,g.apply_matrix]
  rfl

theorem triple (h : T.Bounds d) (m : 1 ≤ nV V) (x z : V) :
    T.sys.power 3 x z ≤ d.error (nV V) := by
  have p : 0 < nV V := by linarith
  have u := d.kp
  let r := nV V^(1/2+d.c)
  have l : 1 ≤ r := Real.one_le_rpow m (by linarith [d.cp])
  have size : 4*d.K ≤ (⌊r⌋₊:ℝ)*(8*d.K*nV V^(-1/2-d.c)) := by
    rw [show -(1:ℝ)/2-d.c=-(1/2+d.c) by ring,Real.rpow_neg p.le,← mul_assoc,← div_eq_mul_inv]
    change 4*d.K ≤ _ / r
    rw [le_div_iff₀ (by linarith)]
    have t := Nat.lt_floor_add_one r
    have v : (1:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa : ((1:ℕ):ℝ) ≤ r))
    nlinarith
  rw [pow3]
  refine Green27.Resolution.triple_bound _ x z (4*d.K) _ _ _ ⌊r⌋₊
    (fun i j => T.sys.M_pos (f:=fun y => if j=y then 1 else 0)
      (fun y => by split <;> norm_num) i)
    ?_ ?_ (T.columns h p) (by positivity) (by positivity) (by positivity) size ?_
  · intro i j
    refine (T.entry i j).trans ?_
    rw [div_le_iff₀ p,mul_assoc,← Real.rpow_add_one p.ne',
      show (-1/2:ℝ)+d.α+1=1/2+d.α by ring]
    have t := one_le_mul_of_one_le_of_one_le u
      (Real.one_le_rpow m (show (0:ℝ) ≤ 1/2+d.α by linarith [d.ap]))
    linarith only [h.cap i j,t]
  · intro i
    have a := T.sys.M_cap (f:=fun _ => 1) zero_le_one (fun _ => le_rfl) i
    rw [← T.sys.apply_matrix] at a
    simp only [mul_one] at a
    linarith
  intro Y W v w
  have e := Nat.floor_le (show 0 ≤ r by linarith)
  exact T.rect h p ((Nat.cast_le.mpr v).trans e) ((Nat.cast_le.mpr w).trans e)
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Data.threshold
#print axioms Green27.Repair.Rectangle.Rows.rect
#print axioms Green27.Repair.Rectangle.Rows.triple

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
theorem local_entry {d : Data} (h : T.Bounds d) (m : 1 ≤ nV V) (x z) :
    T.sys.matrix x z ≤ 12*d.K*nV V^(-1/2+d.α) := by
  have p : 0 < nV V := by linarith
  refine (T.entry x z).trans ?_
  rw [div_le_iff₀ p,mul_assoc,← Real.rpow_add_one p.ne',
    show (-1/2:ℝ)+d.α+1=1/2+d.α by ring]
  have t := one_le_mul_of_one_le_of_one_le d.kp
    (Real.one_le_rpow m (show (0:ℝ) ≤ 1/2+d.α by linarith [d.ap]))
  linarith only [h.cap x z,t]

/-- An exposed orientation certificate. Active rows retain the input partner
and both original outputs. The continuation is an output, and all
state-leaf cross incidences are light. -/
def Orients (g : System V E) : Prop :=
  (∀ i e, g.p i e = bit (T.src e i)/nV V) ∧
  ∀ i e, T.src e i → T.input i (g.u i e) e ∧
    T.output (g.y i e) (g.v i e) e ∧ T.light i (g.v i e) e ∧ T.light (g.u i e) (g.y i e) e

theorem orientation : T.Orients T.sys :=
  ⟨fun _ _ => rfl,fun _ _ h => T.oriented h⟩
end Rows

def Criterion : Prop :=
  ∀ d : Data, ∃ N : ℕ, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (T : Rows V E), N ≤ Fintype.card V → T.Bounds d →
      T.Orients T.sys ∧ T.sys.Spreading (12*d.K) (d.c/2) d.α 3 ∧
      ∀ i z, T.sys.power 3 i z ≤ nV V^(-1/2-d.c/2)

theorem criterion : Criterion := by
  intro d
  obtain ⟨N,p⟩ := d.threshold
  refine ⟨max N 1,?_⟩
  intro V E _ _ _ T n h
  obtain ⟨k,l⟩ := max_le_iff.mp n
  have m : 1 ≤ nV V := by unfold nV; exact_mod_cast l
  have u : 0 < nV V := by linarith
  have t := d.kp
  have b (x z) := (T.triple h m x z).trans (p _ k)
  refine ⟨T.orientation,⟨fun z => (T.columns h u z).trans (by linarith),T.local_entry h m,
    fun i j => (T.pairs h m i j).trans ?_,fun a i j => (T.degrees h m a i j).trans ?_,
    T.edges h,fun i z => (b i z).trans ?_⟩,b⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith)
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.criterion
end

/- RectBudget -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Data
variable (d : Data)
def chosen (μ : ℝ) (p : 0 < μ) : Parameters :=
  let B := 12*d.K
  let t := min ((d.c/2-d.α)/8) (μ/4)
  have h : 3 ≤ B := by unfold B;linarith [d.kp]
  have z : 0 < Real.log (B+1) := Real.log_pos (by linarith)
  have q : 0 < t := lt_min (by linarith [d.au]) (by linarith)
  ⟨B,d.c/2,d.α,3,t/Real.log (B+1),h,by decide,d.ap,d.au,by linarith [d.cu],
    by positivity,by rw [div_mul_cancel₀ _ z.ne'];exact min_le_left _ _⟩

theorem slow (μ : ℝ) (p : 0 < μ) :
    (d.chosen μ p).rate*Real.log ((d.chosen μ p).B+1) ≤ μ/4 := by
  simp only [chosen]
  rw [div_mul_cancel₀ _ (Real.log_pos (by linarith [d.kp])).ne']
  exact min_le_right _ _
end Data

variable (a : Parameters)
def scale (m : ℝ) := m^(-a.Δ/8)
def tolerance (m : ℝ) := m^(-a.Δ/4)

theorem sizes (h : a.ready (nV V)) :
    0 < scale a (nV V) ∧ scale a (nV V) ≤ 1 ∧
    tolerance a (nV V) ≤ scale a (nV V)/(16*(tests a.r (a.L V):ℝ)) := by
  have m := h.1.pos
  have u := h.1.one
  refine ⟨Real.rpow_pos_of_pos m _,?_,?_⟩
  · simpa [scale] using Real.rpow_le_rpow_of_exponent_le u
      (by linarith [a.dp] : -a.Δ/8 ≤ 0)
  have t := tests_pos a.hr (a.L V)
  rw [Shape.plan_steps] at t
  have p : 0 < (tests a.r (a.L V):ℝ) := by unfold tests;exact_mod_cast t
  have c : (tests a.r (a.L V):ℝ) ≤ a.size V := by
    unfold tests Parameters.size
    have z : 0 < (3:ℕ)^a.r := by positivity
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2]
    exact_mod_cast (by omega : (3^a.r-1)/2 + 3^a.r*a.L V ≤ 2*(3^a.r*a.L V)+3^a.r)
  have v : 16 ≤ nV V^(4*a.inc) := by
    have b := pow_le_pow_left₀ (by norm_num) h.1.step 4
    rw [← Real.rpow_mul_natCast m.le,Nat.cast_ofNat,mul_comm a.inc] at b
    norm_num at b;exact b
  have d := mul_le_mul v (c.trans (a.sz h).2) p.le (by positivity)
  rw [← Real.rpow_add m] at d
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left d (Real.rpow_nonneg m.le (-a.Δ/4))).trans ?_
  rw [← Real.rpow_add m]
  exact Real.rpow_le_rpow_of_exponent_le u (by unfold Parameters.inc;linarith [a.dp])

theorem low_scale {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → scale a n ≤ ε := by
  obtain ⟨N,h⟩ := large_for (show 0 < a.Δ/8 by have := a.dp;positivity) (1/ε)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,d⟩ := h _ hn
  rw [scale,neg_div,Real.rpow_neg m.pos.le,← one_div,
    div_le_iff₀ (Real.rpow_pos_of_pos m.pos _)]
  rw [div_le_iff₀ ep] at d
  linarith
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.sizes
#print axioms Green27.Repair.Rectangle.low_scale

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
def missing := ∑ x : V, (nV V - number (fun e => T.src e x))
theorem total_loss (p : 0 < nV V) :
    ∑ x, T.sys.loss x = T.missing/nV V := by
  rw [missing,sum_div]
  apply sum_congr rfl
  intro i _
  change 1-(∑ e, T.prob i e*1) = _
  simp only [prob,mul_one,← sum_div,sub_div,div_self p.ne',number]
end Rows

def lossCost (a : Parameters) (K μ : ℝ) :=
  4*((a.r:ℝ)+1+a.rate/(μ/4))*a.B^(a.r+1)*K

theorem exceptional {a : Parameters} {μ K : ℝ} (p : 0 < μ) (kp : 0 < K)
    (q : a.rate*Real.log (a.B+1) ≤ μ/4)
    (T : Rows V E) (sp : T.sys.Spreading a.B a.σ a.τ a.r)
    (m : 1 ≤ nV V) (miss : T.missing ≤ K*nV V^(2-μ)) :
    ((univ \ T.sys.roots a.r (a.L V)).card:ℝ) ≤ lossCost a K μ*nV V^(1-μ/2) := by
  let L := a.L V
  let x := nV V
  let u := μ/4
  have xp : 0 < x := by unfold x;linarith
  have ap := a.pos
  have bp := a.bp
  have up : 0 < u := by unfold u;linarith
  have n : 0 ≤ Real.log x := Real.log_nonneg m
  have cap : (L:ℝ) ≤ a.rate*Real.log x+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg ap.le n)).le
  have len : (↑(a.r+L:ℕ):ℝ) ≤ ((a.r:ℝ)+1+a.rate/u)*x^u := by
    rw [Nat.cast_add]
    have z := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div xp.le up) ap.le
    rw [show a.rate*(x^u/u)=a.rate/u*x^u by ring] at z
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow m up.le)
      (show 0 ≤ (a.r:ℝ)+1 by positivity)]
  have pow : a.B^(a.r+L) ≤ a.B^(a.r+1)*x^u := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_rpow xp,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have t : a.rate*Real.log a.B ≤ u := (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith : a.B ≤ a.B+1)) ap.le).trans q
    linarith only [mul_le_mul_of_nonneg_right cap (Real.log_nonneg bp),
      mul_le_mul_of_nonneg_right t n]
  have b : ∑ i, T.sys.loss i ≤ K*x^(1-μ) := by
    rw [T.total_loss xp,div_le_iff₀ xp]
    change _ ≤ _ * x
    rw [mul_assoc,← Real.rpow_add_one xp.ne',show 1-μ+1=2-μ by ring]
    exact miss
  refine (root_estimate a T.sys sp).trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left len
    (by norm_num : (0:ℝ) ≤ 4)) pow (by positivity) (by positivity)) b
      (sum_nonneg (fun i _ => T.sys.loss_nonneg i)) (by positivity)).trans ?_
  have e : x^u*x^u*x^(1-μ)=x^(1-μ/2) := by
    rw [← Real.rpow_add xp,← Real.rpow_add xp]
    congr 1;unfold u;ring
  unfold lossCost
  change _ ≤ 4*((a.r:ℝ)+1+a.rate/u)*a.B^(a.r+1)*K*x^(1-μ/2)
  rw [← e]
  exact le_of_eq (by ring)
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.total_loss
#print axioms Green27.Repair.Rectangle.exceptional
end

/- RectPacking -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
def signs (V E : Type) : Signs V E :=
  ⟨fun _ _ => false, fun _ _ => true, fun _ _ => false⟩

def fits (w : E → ℂ) (δ : ℝ) (z : V → ℂ) :=
  UnitPhase z ∧ ∀ e, ‖z (T.l e)*z (T.r e)-w e*z (T.u e)*z (T.v e)‖ ≤ δ

theorem products {z : V → ℂ} {x e} (h : T.src e x) :
    z x*z (T.partner x e) = z (T.l e)*z (T.r e) ∧
    z (T.follow x e)*z (T.other x e) = z (T.u e)*z (T.v e) := by
  obtain ⟨a,b⟩ := T.oriented h
  have n := (T.four e).1
  constructor
  · rcases h with rfl|rfl <;> simp [partner,n.symm,mul_comm]
  simp only [follow,other,first,second]
  split_ifs <;> ring

theorem fit_approx {w : E → ℂ} (unit : ∀ e, ‖w e‖=1) {δ : ℝ} (p : 0 ≤ δ)
    {z} (h : T.fits w δ z) :
    T.sys.approximate (signs V E) (⟨fun _ e => w e,fun _ e => unit e⟩) z δ := by
  refine ⟨h.1,fun i => ?_⟩
  let f := T.sys.rhs (signs V E) (⟨fun _ e => w e,fun _ e => unit e⟩) z i
  refine le_trans ?_ (const_le (T.sys.draw i) p)
  rw [draw_eq,draw_eq]
  apply sum_le_sum
  intro e _
  by_cases m : T.src e i
  · apply mul_le_mul_of_nonneg_left _ (T.sys.nonneg _ _)
    obtain ⟨a,b⟩ := T.products (z:=z) m
    have c : (z i-f e)*z (T.partner i e) =
        z (T.l e)*z (T.r e)-w e*z (T.u e)*z (T.v e) := by
      have k := Complex.mul_conj (z (T.partner i e))
      rw [Complex.normSq_eq_norm_sq,h.1,one_pow,Complex.ofReal_one] at k
      change (z i-w e*z (T.follow i e)*conj (z (T.partner i e))*z (T.other i e))*z (T.partner i e) = _
      rw [sub_mul,a,show
        w e*z (T.follow i e)*conj (z (T.partner i e))*z (T.other i e)*z (T.partner i e)=
          w e*(z (T.follow i e)*z (T.other i e))*(z (T.partner i e)*conj (z (T.partner i e))) by ring,
        k,mul_one,b,mul_assoc]
    have t := congrArg norm c
    rw [norm_mul,h.1,mul_one] at t
    exact t.le.trans (h.2 e)
  simp [sys,prob,bit,m]

def Packs (a : Parameters) (C : ℝ) :=
  ∀ w : E → ℂ, (∀ e, ‖w e‖=1) → ∀ S : Set (V → ℂ),
    (∀ z ∈ S, T.fits w (tolerance a (nV V)) z) →
    (∀ z ∈ S, ∀ y ∈ S, z≠y → ∃ i ∈ T.sys.roots a.r (a.L V), scale a (nV V) ≤ ‖z i-y i‖) →
    S.Finite ∧ (S.ncard:ℝ) ≤ Real.exp (C*Real.sqrt (nV V))

theorem from_pack (a : Parameters) {C : ℝ} (h : a.ready (nV V))
    (b : T.sys.Pack a.r (a.L V) a.Δ C) : T.Packs a C := by
  intro w u S fit sep
  obtain ⟨e,l,c⟩ := sizes a h
  refine b _ le_rfl l (signs V E) ⟨fun _ e => w e,fun _ e => u e⟩ S ?_ sep
  intro z hz
  have t := T.fit_approx u (Real.rpow_nonneg h.1.pos.le _) (fit _ hz)
  exact ⟨t.1,fun i => (t.2 i).trans c⟩
end Rows

theorem table_packing (d : Data) (μ : ℝ) (p : 0 < μ) (K : ℝ) (kp : 0 < K) :
    let a := d.chosen μ p
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (T : Rows V E), N ≤ Fintype.card V → T.Bounds d → T.missing ≤ K*nV V^(2-μ) →
      ((univ \ T.sys.roots a.r (a.L V)).card:ℝ) ≤ lossCost a K μ*nV V^(1-μ/2) ∧ T.Packs a C := by
  intro a
  obtain ⟨N,b⟩ := criterion d
  obtain ⟨n,h⟩ := a.threshold
  obtain ⟨k,_,_,C,_,_,cp,pack⟩ := repair_tree a
  refine ⟨N+n+k,C,cp,?_⟩
  intro V E _ _ _ T l u z
  have s : T.sys.Spreading a.B a.σ a.τ a.r := (b V E T (by omega) u).2.1
  have ready := h (Fintype.card V) (by omega)
  exact ⟨exceptional p kp (d.slow _ p) T s ready.1.one z,
    T.from_pack a ready (pack V E T.sys (by omega) s).2.2.2⟩
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.fit_approx
#print axioms Green27.Repair.Rectangle.table_packing
end

/- RectBoxes -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
def width (n : ℕ) (κ : ℝ) := ⌈16*(n:ℝ)^(κ+1)⌉₊
def fee (K κ : ℝ) := 2*K*(K+16+(κ+1+K)/xi)
theorem fee_pos (kp : 0 < K) (t : 0 < κ) : 0 < fee K κ := by
  unfold fee xi;positivity

theorem width_ok (np : 1 ≤ n) (t : 0 < κ) :
    2 ≤ width n κ ∧ 16*(n:ℝ)^(κ+1) ≤ width n κ ∧
      Real.log (width n κ) ≤ 16+(κ+1)*Real.log n := by
  have nl : (1:ℝ) ≤ n := by exact_mod_cast np
  have h := Real.one_le_rpow nl (by linarith : 0 ≤ κ+1)
  have s : 2 ≤ width n κ := by
    have w := Nat.le_ceil (16*(n:ℝ)^(κ+1))
    unfold width;exact_mod_cast (by linarith : (2:ℝ) ≤ ↑⌈16*(n:ℝ)^(κ+1)⌉₊)
  refine ⟨s,Nat.le_ceil _,?_⟩
  have u := Nat.ceil_lt_add_one (show 0 ≤ 16*(n:ℝ)^(κ+1) by positivity)
  have b : (width n κ:ℝ) ≤ 17*(n:ℝ)^(κ+1) := by unfold width;linarith
  have l := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by positivity)] at l
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17)]

theorem price_one (np : 1 ≤ n) {s h : ℕ} (hp : 0 < h)
    (kp : 0 < K) (t : 0 < κ) {u : ℝ} (lo : xi ≤ u)
    (cnt : (s:ℝ) ≤ K*(n:ℝ)^(1/2-u)) (ht : Real.log h ≤ K*(n:ℝ)^u+K*Real.log n) :
    s*Real.log (↑(h*width n κ:ℕ):ℝ) ≤ K*(K+16+(κ+1+K)/xi)*Real.sqrt n := by
  obtain ⟨l,_,z⟩ := width_ok np t
  have nl : (1:ℝ) ≤ n := by exact_mod_cast np
  have x : 0 < xi := by norm_num [xi]
  have y := Real.one_le_rpow nl (x.le.trans lo)
  have ln : Real.log n ≤ (n:ℝ)^u/xi := (Real.log_le_rpow_div (Nat.cast_nonneg _) x).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le nl lo) x.le)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have b : Real.log h+Real.log (width n κ) ≤ (K+16+(κ+1+K)/xi)*(n:ℝ)^u := by
    have a := mul_le_mul_of_nonneg_left ln (show 0 ≤ κ+1+K by positivity)
    rw [← mul_div_assoc,mul_comm _ ((n:ℝ)^u),mul_div_assoc] at a
    linarith only [ht,z,y,a]
  have non : 0 ≤ Real.log h+Real.log (width n κ) := add_nonneg
    (Real.log_nonneg (by exact_mod_cast hp)) (Real.log_nonneg (by exact_mod_cast
      (by omega : 1 ≤ width n κ)))
  refine (mul_le_mul cnt b non (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),sub_add_cancel,Real.sqrt_eq_rpow]

structure Marks (p : ℕ) [Fact p.Prime] where
  S : Finset (ZMod p)
  U : Finset (ZMod p)
  h : ℕ
  k : ℕ
namespace Marks
variable (L : Marks p)
def allowed (n : ℕ) (K : ℝ) := FineBounds n L.S.card L.U.card L.h L.k K
def contains (f : ZMod p) := ∃ a b, Word L.S L.h a ∧ Word L.U L.k b ∧ f=a+b
def A (n : ℕ) (κ : ℝ) := max L.h 1*width n κ
def B (n : ℕ) (κ : ℝ) := max L.k 1*width n κ
theorem price (m : 2 ≤ n) (kp : 0 < K) (t : 0 < κ) (h : L.allowed n K) :
    let I := (L.S → Fin (L.A n κ)) × (L.U → Fin (L.B n κ))
    Real.log (Fintype.card I) ≤ fee (max K 1) κ * Real.sqrt n := by
  have w := (width_ok (show 1 ≤ n by omega) t).1
  have d := standard_bounds kp m h
  have f := d.pos₀
  have g := d.pos₁
  have nl : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have a := price_one (by omega : 1 ≤ n) f (show 0 < max K 1 by positivity)
    t (s:=L.S.card) (u:=alpha-beta) (by norm_num [alpha,beta,xi]) (by
      rw [show (1/2:ℝ)-(alpha-beta)=1/2-alpha+beta by ring]
      exact d.marks₀)
    (by
      have e := Real.rpow_le_rpow_of_exponent_le nl
        (by norm_num [beta,alpha] : beta ≤ alpha-beta)
      exact (d.log₀.trans (mul_le_mul_of_nonneg_left e (by positivity))).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg nl))))
  have b := price_one (by omega : 1 ≤ n) g (show 0 < max K 1 by positivity)
    t le_rfl d.marks₁ (d.log₁.trans (le_add_of_nonneg_left (by positivity)))
  dsimp only
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_fin,A,B]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast at a b
  unfold fee
  linarith only [a,b]
end Marks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.width_ok
#print axioms Green27.Repair.Rectangle.Marks.price

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
theorem boxes (L : Marks p) (m : 2 ≤ n) (kp : 0 < K) (t : 0 < κ)
    (h : L.allowed n K) :
    ∃ (I : Type) (_ : Fintype I) (f : ZMod p → I),
      Real.log (Fintype.card I) ≤ fee (max K 1) κ * Real.sqrt n ∧
      ∀ x y, f x=f y → ∀ z, L.contains z → |phase (x-y) z| ≤ 2/(width n κ:ℝ) := by
  have v := (width_ok (by omega : 1 ≤ n) t).1
  have a : 2 ≤ L.A n κ := v.trans (le_mul_of_one_le_left (Nat.zero_le _) (le_max_right _ _))
  have b : 2 ≤ L.B n κ := v.trans (le_mul_of_one_le_left (Nat.zero_le _) (le_max_right _ _))
  let f (x : ZMod p) := (bin L.S (L.A n κ) (by omega) x, bin L.U (L.B n κ) (by omega) x)
  refine ⟨_,inferInstance,f,L.price m kp t h,?_⟩
  intro x y e z r
  by_cases q : x=y
  · simp [q,phase];positivity
  obtain ⟨i,j,hi,hj,rfl⟩ := r
  have k := bounded _ (sub_ne_zero.mpr q)
  have s := (turn _ (sub_ne_zero.mpr q)).word k (show 0 < max L.h 1 by omega)
    (show 0 < width n κ by omega) (Field.same a q (congrArg Prod.fst e)) (hi.raise (le_max_left _ _))
  have u := (turn _ (sub_ne_zero.mpr q)).word k (show 0 < max L.k 1 by omega)
    (show 0 < width n κ by omega) (Field.same b q (congrArg Prod.snd e)) (hj.raise (le_max_left _ _))
  exact ((turn _ _).tri k i j).trans ((add_le_add s u).trans (le_of_eq (by ring)))

theorem width_small (m : 2 ≤ n) (t : 0 < κ) :
    2/(width n κ:ℝ) ≤ (n:ℝ)^(-κ) ∧ 8*(2/(width n κ:ℝ)) ≤ 1/(n:ℝ) := by
  have np : 0 < (n:ℝ) := by positivity
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨h,k,_⟩ := width_ok (by omega : 1 ≤ n) t
  rw [Real.rpow_add_one np.ne'] at k
  rw [Real.rpow_neg np.le,← one_div,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ (n:ℝ)^κ by positivity)]
  rw [div_le_div_iff₀ (by positivity) np]
  nlinarith [Real.one_le_rpow l t.le]

theorem largest {I : Type} [Fintype I] (f : ZMod p → I) :
    ∃ b : ZMod p, (p:ℝ) ≤ ((univ.filter fun x => f x=f b).card:ℝ)*Fintype.card I := by
  obtain ⟨b,h⟩ := Duality.pigeon (fun x => Fintype.equivFin I (f x))
  simp only [ZMod.card,EmbeddingLike.apply_eq_iff_eq] at h
  exact ⟨b,by exact_mod_cast h⟩
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.boxes
#print axioms Green27.Repair.Rectangle.width_small
#print axioms Green27.Repair.Rectangle.largest
end

/- RectRecovery -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
theorem chord_eq (x y z : ZMod p) :
    ‖chi x z-chi y z‖ = ‖circle (phase (x-y) z)-1‖ := by
  have t : (chi (x-y) z-1)*chi y z = chi x z-chi y z := by
    rw [sub_mul,one_mul,chi_sym (x-y),chi_sym y,← chi_add,sub_add_cancel,chi_sym z x]
  rw [← t,norm_mul,norm_chi,mul_one]
  rfl

theorem chord_small (x y z : ZMod p) :
    ‖chi x z-chi y z‖ ≤ 8*|phase (x-y) z| := by
  rw [chord_eq,chord]
  have t := Real.abs_sin_le_abs (x:=Real.pi*phase (x-y) z)
  rw [abs_mul,abs_of_pos Real.pi_pos] at t
  nlinarith [Real.pi_lt_four,abs_nonneg (phase (x-y) z)]

theorem phase_small (x y z : ZMod p) (ne : x ≠ y) :
    4*|phase (x-y) z| ≤ ‖chi x z-chi y z‖ := by
  rw [chord_eq]
  exact chord_lower (bounded _ (sub_ne_zero.mpr ne) z)

theorem tolerance_n (a : Parameters) (l : 1 ≤ nV V) (u : nV V ≤ (n:ℝ)) :
    1/(n:ℝ) ≤ tolerance a (nV V) := by
  have p : 0 < nV V := by linarith
  have e := one_div_le_one_div_of_le p u
  refine e.trans ?_
  have q : (-1:ℝ) ≤ -a.Δ/4 := by linarith [a.ds,a.hs]
  simpa only [Real.rpow_neg_one,one_div,tolerance] using Real.rpow_le_rpow_of_exponent_le l q

namespace Rows
variable (T : Rows V E)
def Accurate (r : V → ZMod p) (F : E → ZMod p) (L : Marks p) :=
  ∀ e, L.contains (F e) ∧ r (T.l e)+r (T.r e)=r (T.u e)+r (T.v e)+F e

theorem family {r : V → ZMod p} {F : E → ZMod p} {L : Marks p}
    (h : T.Accurate r F L) (a : Parameters) (l : 1 ≤ nV V) (u : nV V ≤ (n:ℝ))
    {x y : ZMod p} (small : ∀ z, L.contains z → 8*|phase (x-y) z| ≤ 1/(n:ℝ)) :
    T.fits (fun e => chi y (F e)) (tolerance a (nV V)) (fun i => chi x (r i)) := by
  refine ⟨fun _ => norm_chi _ _,?_⟩
  intro e
  obtain ⟨m,t⟩ := h e
  rw [← chi_add,t,chi_add,chi_add]
  have q := (chord_small x y (F e)).trans ((small _ m).trans (tolerance_n a l u))
  rw [show chi x (r (T.u e))*chi x (r (T.v e))*chi x (F e) -
       chi y (F e)*chi x (r (T.u e))*chi x (r (T.v e)) =
       (chi x (F e)-chi y (F e))*chi x (r (T.u e))*chi x (r (T.v e)) by ring,
       norm_mul,norm_mul,norm_chi,norm_chi,mul_one,mul_one]
  exact q

def Simultaneous (D : Finset V) (r : V → ZMod p) (M : Marks p) (n : ℕ) (ε κ : ℝ) :=
  ∃ t : ZMod p, t≠0 ∧ (∀ i ∈ D, |phase t (r i)| ≤ ε) ∧
    ∀ z, M.contains z → |phase t z| ≤ (n:ℝ)^(-κ)

theorem recover {r : V → ZMod p} {F : E → ZMod p} {L M : Marks p}
    (h : T.Accurate r F L) (a : Parameters) (l : 1 ≤ nV V) (u : nV V ≤ (n:ℝ))
    {ε C : ℝ} (small : scale a (nV V) ≤ ε) (pack : T.Packs a C)
    {B : Finset (ZMod p)} (y : ZMod p) (hy : y ∈ B)
    (first : ∀ x ∈ B, ∀ z, L.contains z → 8*|phase (x-y) z| ≤ 1/(n:ℝ))
    (other : ∀ x ∈ B, ∀ w ∈ B, ∀ z, M.contains z → |phase (x-w) z| ≤ (n:ℝ)^(-κ))
    (no : ¬Simultaneous (T.sys.roots a.r (a.L V)) r M n ε κ) :
    (B.card:ℝ) ≤ Real.exp (C*Real.sqrt (nV V)) := by
  let map (x : ZMod p) (i : V) := chi x (r i)
  have e (x) (hx : x ∈ B) (w) (hw : w ∈ B) (ne : x≠w) :
      ∃ i ∈ T.sys.roots a.r (a.L V), scale a (nV V) ≤ ‖map x i-map w i‖ := by
    by_contra! b
    apply no
    refine ⟨x-w,sub_ne_zero.mpr ne,?_,other _ hx _ hw⟩
    intro i hi
    have k := b i hi
    unfold map at k
    linarith [phase_small x w (r i) ne,abs_nonneg (phase (x-w) (r i))]
  have inj : Set.InjOn map B := by
    intro x hx w hw eq
    by_contra ne
    obtain ⟨i,_,k⟩ := e _ hx _ hw ne
    rw [eq,sub_self,norm_zero] at k
    exact (Real.rpow_pos_of_pos (by linarith : 0 < nV V) (-a.Δ/8)).not_ge k
  have t := pack (fun j => chi y (F j)) (fun _ => norm_chi _ _) (↑(B.image map))
    (by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact T.family h a l u (first x hx))
    (by
      intro v hv z hz ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact e _ hx _ hw (fun g => ne (congrArg _ g)))
  simpa only [Set.ncard_coe_finset,card_image_of_injOn inj] using t.2
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.recover

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
open Rows
def Approximation : Prop :=
  ∀ (d : Data) (μ : ℝ) (mp : 0 < μ) (K ε κ : ℝ), 0 < K → 0 < ε → 0 < κ →
  let a := d.chosen μ mp
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (n p : ℕ) [Fact p.Prime] (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (T : Rows V E), N ≤ Fintype.card V → Fintype.card V ≤ n →
      T.Bounds d → T.missing ≤ K*nV V^(2-μ) →
      ∀ (r : V → ZMod p) (F : E → ZMod p) (L M : Marks p),
        L.allowed n K → M.allowed n K → T.Accurate r F L →
        let D := T.sys.roots a.r (a.L V)
        ((univ \ D).card:ℝ) ≤ C*nV V^(1-μ/2) ∧
          (Real.log p ≤ C*Real.sqrt n ∨ Simultaneous D r M n ε κ)

theorem pick {I : Type} [Fintype I] [DecidableEq I] (f : ZMod p → I) :
    ∃ b : ZMod p, (p:ℝ) ≤ ((univ.filter fun x => f x=f b).card:ℝ)*Fintype.card I := by
  obtain ⟨b,h⟩ := Duality.pigeon (fun x => Fintype.equivFin I (f x))
  simp only [ZMod.card,EmbeddingLike.apply_eq_iff_eq] at h
  exact ⟨b,by exact_mod_cast h⟩

theorem simultaneous : Approximation := by
  intro d μ mp K ε κ kp ep t a
  obtain ⟨N,B,b,h⟩ := table_packing d μ mp K kp
  obtain ⟨j,v⟩ := low_scale a ep
  let A := fee (max K 1) κ
  have ap : 0 < A := fee_pos (by positivity) t
  let C := max (lossCost a K μ) (B+2*A)
  have lim : B+2*A ≤ C := le_max_right _ _
  refine ⟨2+N+j,C,by linarith,?_⟩
  intro n p hp V E _ _ _ T m u w z r F L M l k eq D
  obtain ⟨cap,pack⟩ := h V E T (by omega) w z
  have y : 1 ≤ nV V := by unfold nV;exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have x : nV V ≤ (n:ℝ) := Nat.cast_le.mpr u
  have n2 : 2 ≤ n := by omega
  refine ⟨cap.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  apply or_iff_not_imp_right.mpr
  intro no
  obtain ⟨I,i,f,c₁,h₁⟩ := boxes L n2 kp t l
  obtain ⟨J,g,q,c₂,h₂⟩ := boxes M n2 kp t k
  let key (t : ZMod p) := (f t,q t)
  obtain ⟨a₀,e⟩ := pick key
  let U := univ.filter fun j => key j=key a₀
  have z₀ : a₀ ∈ U := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have j₁ (i) (hi : i ∈ U) : f i = f a₀ := congrArg Prod.fst (mem_filter.mp hi).2
  have j₂ (i) (hi : i ∈ U) : q i = q a₀ := congrArg Prod.snd (mem_filter.mp hi).2
  obtain ⟨r₁,r₂⟩ := width_small n2 t
  have s := T.recover (M:=M) eq a y x (v _ (by omega)) pack a₀ z₀
    (fun _ ht z hz => (mul_le_mul_of_nonneg_left (h₁ _ _ (j₁ _ ht) z hz)
      (by norm_num : (0:ℝ) ≤ 8)).trans r₂)
    (fun _ ht _ hu z hz => (h₂ _ _ ((j₂ _ ht).trans (j₂ _ hu).symm) z hz).trans r₁) no
  haveI : Nonempty I := ⟨f a₀⟩
  haveI : Nonempty J := ⟨q a₀⟩
  have b₀ : (p:ℝ) ≤ Real.exp (B*Real.sqrt (nV V)) *
      ((Fintype.card I:ℝ)*Fintype.card J) := by
    rw [Fintype.card_prod,Nat.cast_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right s (by positivity))
  have j₀ := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hp.out.pos) b₀
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at j₀
  rw [Real.log_mul (by positivity) (by positivity)] at j₀
  unfold A at lim
  linarith only [j₀,c₁,c₂,mul_le_mul_of_nonneg_right lim (Real.sqrt_nonneg n),
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt x) b.le]
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.simultaneous
end

/- RectSample -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Sampling
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
def marks (P : I → Finset J) (f : I → J → K) (T : Finset J) (i : I) :=
  ((P i) ∩ T).image (f i)

theorem columns (S : Finset I) (U : Finset J) (ne : U.Nonempty)
    (P : I → Finset J) (f : I → J → K) (m : ℕ) (c : ℝ) (p : 0 ≤ c)
    (wide : ∀ i ∈ S, ∀ W : Finset K, W.card ≤ m →
      c*U.card ≤ ((U.filter (fun j => j ∈ P i ∧ f i j ∉ W)).card:ℝ)) :
    ∃ T ⊆ U, T.card ≤ m ∧ (m:ℝ)*S.card*c ≤ ∑ i ∈ S, ((marks P f T i).card:ℝ) := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp [marks]⟩
  | succ m ih =>
    obtain ⟨T,b,t,h⟩ := ih (fun i a W w => wide i a W (by omega))
    let hit (i : I) (j : J) := j ∈ P i ∧ f i j ∉ marks P f T i
    have a (i) (hi : i ∈ S) : c*U.card ≤ ((U.filter (hit i)).card:ℝ) :=
      wide i hi _ (card_image_le.trans ((card_le_card inter_subset_right).trans (by omega)))
    let F (j : J) := S.filter (fun i => hit i j)
    have sum := sum_le_sum a
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,Greedy.double_count S U hit,Nat.cast_sum] at sum
    obtain ⟨j,hj,v⟩ := exists_le_of_sum_le (s:=U) (f:=fun _ => S.card*c)
      (g:=fun j => ((F j).card:ℝ)) ne (by
        rw [sum_const,nsmul_eq_mul]
        unfold F;linarith only [sum])
    refine ⟨insert j T,insert_subset hj b,(card_insert_le _ _).trans (by omega),?_⟩
    have grow (i : I) : ((marks P f T i).card:ℝ) + bit (hit i j) ≤ (marks P f (insert j T) i).card := by
      by_cases e : hit i j
      · obtain ⟨g,l⟩ := e
        have y : marks P f (insert j T) i = insert (f i j) (marks P f T i) := by
          unfold marks
          rw [show P i ∩ insert j T = insert j (P i ∩ T) by ext; simp;grind,image_insert]
        rw [y,card_insert_of_notMem l,Nat.cast_add,Nat.cast_one,bit,if_pos (show hit i j from ⟨g,l⟩)]
      rw [bit,if_neg e,add_zero]
      exact Nat.cast_le.mpr (card_le_card (image_mono (f i) (fun v h => mem_inter.mpr ⟨(mem_inter.mp h).1,mem_insert_of_mem (mem_inter.mp h).2⟩)))
    have k : (∑ i ∈ S, bit (hit i j)) = ((F j).card:ℝ) := by
      unfold F;rw [card_filter,Nat.cast_sum]
      apply sum_congr rfl;intro i _;by_cases n : hit i j <;> simp [bit,n]
    have u := sum_le_sum (s:=S) fun i _ => grow i
    rw [sum_add_distrib,k] at u
    rw [Nat.cast_succ]
    linarith only [h,v,u]

def served (S : Finset I) (W : I → Finset K) (B : Finset K) :=
  S.filter fun i => ¬Disjoint (W i) B

theorem stage (S : Finset I) (P : Finset K) (W : I → Finset K) (m : ℕ) (r : ℕ)
    (inc : ∀ i ∈ S, W i ⊆ P) (sz : ∀ i ∈ S, (W i).card ≤ m)
    (room : P.card ≤ r*m) (mp : 0 < m) :
    ∃ B ⊆ P, B.card ≤ r ∧ ∑ i ∈ S, (W i).card ≤ 2*m*(served S W B).card := by
  let total := ∑ i ∈ S, (W i).card
  by_cases empty : P=∅
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    have z (i) (h : i ∈ S) : (W i).card=0 := by
      have := card_le_card (inc _ h);simpa [empty] using this
    rw [sum_eq_zero z];omega
  by_contra! bad
  have step (B) (sub : B ⊆ P) (le : B.card ≤ r) :
      ∃ z ∈ P, total + 2*P.card*(served S W B).card ≤
        2*P.card*(served S W (insert z B)).card := by
    let T := served S W B
    have b := bad B sub le
    have a : total = ∑ i ∈ S \ T, (W i).card + ∑ i ∈ T, (W i).card :=
      (sum_sdiff (show T ⊆ S from filter_subset _ _)).symm
    have l := sum_le_card_nsmul T (fun i => (W i).card) m (fun i hi => sz i (mem_filter.mp hi).1)
    rw [smul_eq_mul] at l
    have u : total ≤ 2*∑ i ∈ S \ T, (P.filter (fun z => z ∈ W i)).card := by
      have k (i) (hi : i ∈ S \ T) : (P.filter (fun z => z ∈ W i)).card = (W i).card := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (inc i (mem_sdiff.mp hi).1)]
      rw [sum_congr rfl k]
      change 2*m*T.card < total at b
      nlinarith
    obtain ⟨z,hz,e⟩ := Greedy.incidence (S \ T) P (fun i z => z ∈ W i) (m:=total)
      (n:=2*P.card) (nonempty_iff_ne_empty.mpr empty) (by linarith [Nat.mul_le_mul_left P.card u])
    let Y := (S \ T).filter fun i => z ∈ W i
    have k : Y ∪ T ⊆ served S W (insert z B) := by
      intro i hi
      rcases mem_union.mp hi with w|w
      · obtain ⟨b,a⟩ := mem_filter.mp w
        exact mem_filter.mpr ⟨(mem_sdiff.mp b).1,not_disjoint_iff.mpr ⟨z,a,mem_insert_self _ _⟩⟩
      obtain ⟨b,a⟩ := mem_filter.mp w
      obtain ⟨z',t',h'⟩ := not_disjoint_iff.mp a
      exact mem_filter.mpr ⟨b,not_disjoint_iff.mpr ⟨z',t',mem_insert_of_mem h'⟩⟩
    have g := card_le_card k
    rw [card_union_of_disjoint (show Disjoint Y T from disjoint_left.mpr
      fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2)] at g
    refine ⟨z,hz,?_⟩
    exact (Nat.add_le_add_right e _).trans ((Nat.mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ g))
  have it (j) (hj : j ≤ r) :
      ∃ B ⊆ P, B.card ≤ j ∧ j*total ≤ 2*P.card*(served S W B).card := by
    induction j with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨B,k,b,l⟩ := ih (by omega)
      obtain ⟨z,h,e⟩ := step B k (by omega)
      exact ⟨insert z B,insert_subset h k,(card_insert_le _ _).trans (by omega),by rw [Nat.succ_mul];omega⟩
  obtain ⟨B,k,b,l⟩ := it r le_rfl
  have t := bad B k b
  have rp : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at room
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    omega
  change 2*m*_ < total at t
  linarith only [l,Nat.mul_lt_mul_of_pos_left t rp,Nat.mul_le_mul_right (2*(served S W B).card) room]
end Sampling
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Sampling.columns
#print axioms Green27.Repair.Rectangle.Sampling.stage

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Sampling
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem two_sided (S : Finset I) (U : Finset J) (A : Finset K)
    (P : I → Finset J) (f : I → J → K)
    (c₁ c₂ : ℝ) (p : 0 < c₁) (q : 0 < c₂) (ne : U.Nonempty)
    (many : c₁*U.card ≤ (S.card:ℝ)) (valid : ∀ i ∈ S, P i ⊆ U)
    (rich : ∀ i ∈ S, c₂*U.card ≤ ((P i).card:ℝ))
    (pool : ∀ i ∈ S, ∀ j ∈ P i, f i j ∈ A) :
    (∃ i ∈ S, ∃ W ⊆ A, (W.card:ℝ) ≤ Real.sqrt U.card ∧
      c₂*U.card/2 ≤ ((P i).filter (fun j => f i j ∈ W)).card) ∨
    ∃ T ⊆ U, ∃ W ⊆ A, (T.card:ℝ)+W.card ≤ 2*(U.card+(A.card:ℝ))/Real.sqrt U.card ∧
      c₁*c₂*U.card/4 ≤ ((served S (marks P f T) W).card:ℝ) := by
  let s := (U.card:ℝ)
  let m := ⌊Real.sqrt s⌋₊
  have n : (1:ℝ) ≤ s := by unfold s;exact_mod_cast card_pos.mpr ne
  have t := Real.one_le_sqrt.mpr n
  have ml : (m:ℝ) ≤ Real.sqrt s := Nat.floor_le (Real.sqrt_nonneg _)
  have mp : 0 < m := Nat.le_floor (by simpa using t)
  have m' : 0 < (m:ℝ) := by positivity
  have sqrt : Real.sqrt s ≤ 2*m := by
    have a : (1:ℝ) ≤ m := by exact_mod_cast mp
    unfold m at *;linarith [Nat.lt_floor_add_one (Real.sqrt s)]
  by_cases e : ∃ i ∈ S, ∃ W ⊆ A, (W.card:ℝ) ≤ Real.sqrt U.card ∧
      c₂*U.card/2 ≤ ((P i).filter (fun j => f i j ∈ W)).card
  · exact Or.inl e
  push Not at e
  have wide (i) (hi : i ∈ S) (W : Finset K) (w : W.card ≤ m) :
      c₂/2*U.card ≤ ((U.filter (fun j => j ∈ P i ∧ f i j ∉ W)).card:ℝ) := by
    have l := e i hi (A ∩ W) inter_subset_left
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ((Nat.cast_le.mpr w).trans ml))
    have k : (P i).filter (fun j => f i j ∈ A ∩ W) = (P i).filter (fun j => f i j ∈ W) :=
      filter_congr (fun j hj => by simp [pool i hi j hj])
    rw [k] at l
    have b : (P i).filter (fun j => f i j ∉ W) ⊆ U.filter (fun j => j ∈ P i ∧ f i j ∉ W) :=
      fun j hj => mem_filter.mpr ⟨valid i hi (mem_filter.mp hj).1,mem_filter.mp hj⟩
    have a := card_filter_add_card_filter_not (s:=P i) (fun j => f i j ∈ W)
    have g := congrArg (Nat.cast : ℕ → ℝ) a
    rw [Nat.cast_add] at g
    exact le_trans (by linarith only [g,l,rich i hi]) (Nat.cast_le.mpr (card_le_card b))
  obtain ⟨T,sub,hT,val⟩ := columns S U ne P f m _ (by linarith) wide
  let r := ⌈(A.card:ℝ)/m⌉₊
  have rm : A.card ≤ r*m := by exact_mod_cast ((div_le_iff₀ m').mp (Nat.le_ceil ((A.card:ℝ)/m)))
  have cap (i) (_ : i ∈ S) := (card_image_le (f:=f i) (s:=P i ∩ T)).trans
    ((card_le_card inter_subset_right).trans hT)
  have inc (i) (hi : i ∈ S) : marks P f T i ⊆ A := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact pool i hi j (mem_inter.mp hj).1
  obtain ⟨W,sW,w,score⟩ := stage S A _ m r inc cap rm mp
  refine Or.inr ⟨T,sub,W,sW,?_,?_⟩
  · have rp : ((W.card:ℝ)-1)*m ≤ A.card := by
      rw [← le_div_iff₀ m']
      have v := (Nat.cast_le (α:=ℝ)).mpr w
      unfold r at v
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (A.card:ℝ)/m by positivity)]
    have a := (Nat.cast_le.mpr hT).trans ml
    change (T.card:ℝ)+W.card ≤ 2*(s+A.card)/Real.sqrt s
    rw [le_div_iff₀ (by linarith)]
    have z : Real.sqrt s ≤ s := by nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith)]
    by_cases e : W.card=0
    · rw [e,Nat.cast_zero];nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith),Nat.cast_nonneg A.card (α:=ℝ)]
    have v : (1:ℝ) ≤ W.card := by exact_mod_cast (by omega : 1 ≤ W.card)
    nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith)]
  have sc := (Nat.cast_le (α:=ℝ)).mpr score
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at sc
  apply le_of_mul_le_mul_left _ m'
  linarith only [val,sc,mul_le_mul_of_nonneg_left many (show 0 ≤ (m:ℝ)*c₂ by positivity)]
end Sampling
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Sampling.two_sided
end

/- RectAbsorb -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Blocks
variable {X : Type} [DecidableEq X]
def reach (R : X → X → Prop) (x y : X) := R x y ∨ ∃ z, R x z ∧ R z y

/-- T is the set of touched nonroots. Everything outside T is retained. -/
theorem absorption (P T : Finset X) (sub : T ⊆ P) (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x)
    (active : ∀ x ∈ T, ∃ y ∈ P, x≠y ∧ R x y) :
    ∃ L ⊆ T, T.card ≤ 2*L.card ∧ ∀ x ∈ L, ∃ y ∈ P \ L, reach R x y := by
  let B (x) := insert x (P.filter (R x))
  let good := fun S : Finset X => (∀ x ∈ S, B x ⊆ T) ∧ (S : Set X).PairwiseDisjoint B
  let all := T.powerset.filter good
  have empty : ∅ ∈ all := by simp [all,good]
  obtain ⟨S,h,m⟩ := all.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨s,b,d⟩ := mem_filter.mp h
  have ss := mem_powerset.mp s
  have ub : 2*S.card ≤ T.card := by
    have v : S.biUnion B ⊆ T := by
      intro x hx
      obtain ⟨i,k,l⟩ := mem_biUnion.mp hx
      exact b _ k l
    have le := card_le_card v
    rw [card_biUnion d] at le
    have u (x) (hx : x ∈ S) : 2 ≤ (B x).card := by
      obtain ⟨y,k,n,a⟩ := active x (ss hx)
      exact one_lt_card.mpr ⟨x,mem_insert_self _ _,y,mem_insert_of_mem (mem_filter.mpr ⟨k,a⟩),n⟩
    simpa only [sum_const,smul_eq_mul,mul_comm] using (sum_le_sum u).trans le
  refine ⟨T \ S,sdiff_subset,by have := card_sdiff_add_card_eq_card ss;omega,?_⟩
  intro x hx
  obtain ⟨xt,n⟩ := mem_sdiff.mp hx
  by_cases k : B x ⊆ T
  · have e : ∃ y ∈ S, ¬ Disjoint (B x) (B y) := by
      by_contra! v
      have g : insert x S ∈ all := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xt ss),?_,?_⟩
        · exact fun y hy => (mem_insert.mp hy).elim (by rintro rfl;exact k) (b y)
        intro i hi j hj ne
        rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|z
        · exact (ne rfl).elim
        · exact v _ z
        · exact (v _ a).symm
        exact d a z ne
      have := m _ g
      rw [card_insert_of_notMem n] at this;omega
    obtain ⟨y,hy,link⟩ := e
    obtain ⟨z,l,r⟩ := not_disjoint_iff.mp link
    refine ⟨y,mem_sdiff.mpr ⟨sub (ss hy),fun t => (mem_sdiff.mp t).2 hy⟩,?_⟩
    rcases mem_insert.mp l with rfl|a <;> rcases mem_insert.mp r with rfl|w
    · contradiction
    · exact Or.inl (sym _ _ (mem_filter.mp w).2)
    · exact Or.inl (mem_filter.mp a).2
    exact Or.inr ⟨z,(mem_filter.mp a).2,sym _ _ (mem_filter.mp w).2⟩
  obtain ⟨y,hy,t⟩ := not_subset.mp k
  have z := mem_filter.mp ((mem_insert.mp hy).resolve_left (fun e => t (e.symm ▸ xt)))
  exact ⟨y,mem_sdiff.mpr ⟨z.1,fun a => t (mem_sdiff.mp a).1⟩,Or.inl z.2⟩
end Blocks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Blocks.absorption

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Blocks
variable {X : Type} [AddCommGroup X] [DecidableEq X]
def shifted (F M : Finset X) (e : X) :=
  e ∈ F ∨ ∃ z ∈ F, ∃ a ∈ M, ∃ b ∈ M, e=a-b+z
def edge (F M : Finset X) (x y : X) :=
  x ≠ y ∧ (shifted F M (x-y) ∨ shifted F M (y-x))
def touch (S P F M : Finset X) :=
  S.filter fun x => ∃ y ∈ P, edge F M x y
def eligible (P F : Finset X) (x y : X) :=
  x≠y ∧ ∃ u ∈ P, ∃ v ∈ P, ∃ e ∈ F, x+y=u+v+e ∧
    ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))

theorem row_choice {S P F : Finset X} (sub : S ⊆ P) {x y : X}
    (a : x ∈ S) (b : y ∈ S) (h : eligible P F x y) :
    ∃ u ∈ P, ∀ M : Finset X, u ∈ M →
      (x ∈ M → y ∈ touch S P F M) ∧ (y ∈ M → x ∈ touch S P F M) := by
  obtain ⟨n,u,hu,v,hv,e,t,k⟩ := h
  have good (i j : X) (oi : i ∈ P) (oj : j ∈ P) (z : x+y=i+j+e)
      (nx : x ≠ j) (ny : y ≠ j) :
      ∃ u ∈ P, ∀ M : Finset X, u ∈ M →
        (x ∈ M → y ∈ touch S P F M) ∧ (y ∈ M → x ∈ touch S P F M) := by
    refine ⟨i,oi,fun M m => ⟨fun l => mem_filter.mpr ⟨b,j,oj,ny,.inl (.inr ?_)⟩,
      fun l => mem_filter.mpr ⟨a,j,oj,nx,.inl (.inr ?_)⟩⟩⟩
    · exact ⟨e,t,i,m,x,l,by linear_combination (norm:=abel) z⟩
    exact ⟨e,t,i,m,y,l,by linear_combination (norm:=abel) z⟩
  by_cases c : x≠v ∧ y≠v
  · exact good u v hu hv k.1 c.1 c.2
  by_cases d : x≠u ∧ y≠u
  · exact good v u hv hu (by rw [add_comm v];exact k.1) d.1 d.2
  have q : x-y=e ∨ y-x=e := by
    obtain ⟨r,m⟩ := k
    have g : (u=x ∧ v=x) ∨ (u=y ∧ v=y) := by grind
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right;linear_combination (norm:=abel) r
    left;linear_combination (norm:=abel) r
  have r (M : Finset X) : shifted F M (x-y) ∨ shifted F M (y-x) :=
    by
      rcases q with h|h
      · exact Or.inl (Or.inl (by rw [h];exact t))
      exact Or.inr (Or.inl (by rw [h];exact t))
  exact ⟨x,sub a,fun M _ => ⟨fun _ => mem_filter.mpr ⟨b,x,sub a,n.symm,(r M).symm⟩,
    fun _ => mem_filter.mpr ⟨a,y,sub b,n,r M⟩⟩⟩
end Blocks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Blocks.row_choice

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Blocks
variable {X : Type} [AddCommGroup X] [DecidableEq X]
def partners (S P F : Finset X) (x : X) := S.filter (eligible P F x)

theorem many {S P F : Finset X} {c : ℝ} (sn : S.Nonempty)
    (h : c*(S.card:ℝ)^2 ≤ ∑ x ∈ S, ((partners S P F x).card:ℝ)) :
    c/2*S.card ≤ ((S.filter fun x => c/2*S.card ≤ ((partners S P F x).card:ℝ)).card:ℝ) := by
  let U := S.filter fun x => c/2*S.card ≤ ((partners S P F x).card:ℝ)
  have q := sum_sdiff (f:=fun x => ((partners S P F x).card:ℝ)) (show U ⊆ S from filter_subset _ _)
  have b := sum_le_card_nsmul U (fun x => ((partners S P F x).card:ℝ)) (S.card:ℝ)
    (fun _ _ => Nat.cast_le.mpr (card_filter_le _ _))
  have p : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr sn
  have a : 0 ≤ c/2*S.card ∨ c/2*S.card < 0 := le_or_gt _ _
  rcases a with a|a
  · have d := sum_le_card_nsmul (S \ U) (fun x => ((partners S P F x).card:ℝ)) (c/2*S.card)
      (fun i hi => le_of_not_ge (fun m => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,m⟩)))
    rw [nsmul_eq_mul] at b d
    have l := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show (S \ U).card ≤ S.card from card_le_card sdiff_subset)) a
    apply le_of_mul_le_mul_right _ p
    change c/2*S.card*S.card ≤ U.card*(S.card:ℝ)
    linarith only [h,q,b,d,l]
  exact a.le.trans (Nat.cast_nonneg _)

theorem contraction (S P F : Finset X) (sub : S ⊆ P) (sn : S.Nonempty)
    (c : ℝ) (cp : 0 < c)
    (dense : c*(S.card:ℝ)^2 ≤ ∑ x ∈ S, ((partners S P F x).card:ℝ)) :
    ∃ M ⊆ P, (M.card:ℝ) ≤ 4*P.card/Real.sqrt S.card ∧ ∃ L ⊆ S,
      min (c/8) (c^2/32)*S.card ≤ (L.card:ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ P \ L, reach (edge F M) x y := by
  let U := S.filter fun x => c/2*S.card ≤ ((partners S P F x).card:ℝ)
  have choice (i) (a : i ∈ U) (j) (b : j ∈ partners S P F i) :=
    row_choice sub (mem_filter.mp a).1 (mem_filter.mp b).1 (mem_filter.mp b).2
  choose! f v k using choice
  have p : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr sn
  have t : (S.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card sub)
  have l : 1 ≤ Real.sqrt S.card := Real.one_le_sqrt.mpr (by exact_mod_cast card_pos.mpr sn)
  have goals (M : Finset X) (a : M ⊆ P) (b : (M.card:ℝ) ≤ 4*P.card/Real.sqrt S.card)
      (g : 2*(min (c/8) (c^2/32)*S.card) ≤ ((touch S P F M).card:ℝ)) :
      ∃ M ⊆ P, (M.card:ℝ) ≤ 4*P.card/Real.sqrt S.card ∧ ∃ L ⊆ S,
      min (c/8) (c^2/32)*S.card ≤ (L.card:ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ P \ L, reach (edge F M) x y := by
    obtain ⟨L,sl,size,r⟩ := absorption P (touch S P F M)
      ((filter_subset _ _).trans sub) (edge F M) (fun _ _ e => ⟨e.1.symm,e.2.symm⟩)
      (by intro i hi;obtain ⟨j,hj,u⟩ := (mem_filter.mp hi).2; exact ⟨j,hj,u.1,u⟩)
    refine ⟨M,a,b,L,sl.trans (filter_subset _ _),?_,r⟩
    have d : ((touch S P F M).card:ℝ) ≤ 2*L.card := by exact_mod_cast size
    linarith
  rcases Sampling.two_sided U S P (partners S P F) f (c/2) (c/2)
    (by positivity) (by positivity) sn (many sn dense)
    (fun _ _ => filter_subset _ _) (fun _ h => (mem_filter.mp h).2) v with
    ⟨i,hi,W,w,u,h⟩|⟨T,a,W,b,z,h⟩
  · refine goals (insert i W) (insert_subset (sub (mem_filter.mp hi).1) w) ?_ ?_
    · have b : ((insert i W).card:ℝ) ≤ W.card+1 := by exact_mod_cast card_insert_le i W
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt p.le]
    have e : (partners S P F i).filter (fun j => f i j ∈ W) ⊆ touch S P F (insert i W) := by
      intro j hj
      obtain ⟨m,n⟩ := mem_filter.mp hj
      exact (k i hi j m _ (mem_insert_of_mem n)).1 (mem_insert_self _ _)
    linarith only [h,(Nat.cast_le (α:=ℝ)).mpr (card_le_card e),
      mul_le_mul_of_nonneg_right (min_le_left (c/8) (c^2/32)) p.le]
  refine goals (T ∪ W) (union_subset (a.trans sub) b) ?_ ?_
  · have l : ((T ∪ W).card:ℝ) ≤ (T.card:ℝ)+W.card := by exact_mod_cast card_union_le T W
    exact (l.trans z).trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have e : Sampling.served U (Sampling.marks (partners S P F) f T) W ⊆ touch S P F (T ∪ W) := by
    intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hw⟩ := not_disjoint_iff.mp n
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨r,s⟩ := mem_inter.mp hj
    exact (k i m j r _ (mem_union_right T hw)).2 (mem_union_left _ s)
  linarith only [h,(Nat.cast_le (α:=ℝ)).mpr (card_le_card e),
    mul_le_mul_of_nonneg_right (min_le_right (c/8) (c^2/32)) p.le]
end Blocks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Blocks.contraction
end

/- RectSplit -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Pieces
open Green27.Sparse.Field
variable {G I : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [DecidableEq I]
  (p : Frame G) (label : V → G) (s : I → Bool)
def letter (i : I) (v : V) := if s i then label v else -label v
def ball (M : Finset G) (r : ℕ) := univ.filter (p.Cheap M r)
def ok (w : I → V) (M : Finset G) (h : ℕ) (N : V → Finset V) (T : Finset I) :=
  p.Cheap M h (Split.mass w (letter label s) T) ∧
  (∀ i ∈ T, ∀ j ∈ T, w j ∈ N (w i)) ∧
  ((∀ i ∈ T, ∀ j ∈ T, w i=w j → s i=s j) ∨
    ∃ i j, T={i,j} ∧ w i=w j ∧ s i≠s j)

theorem cost {B : Finset V} {w : I → V} {M : Finset G} (h : ∀ i ∈ B, label i ∈ M)
    (T : Finset I) (hit : ∀ i ∈ T, w i ∈ B) :
    p.Cheap M T.card (Split.mass w (letter label s) T) := by
  induction T using Finset.induction_on with
  | empty => simpa [Split.mass] using (p.zero (M:=M) (r:=0))
  | @insert i T hi ih =>
    have b := p.mark (h _ (hit i (mem_insert_self _ _)))
    have e : p.Cheap M 1 (letter label s i (w i)) := by
      unfold letter;split;exact b;exact b.neg
    rw [card_insert_of_notMem hi,Split.mass,sum_insert hi,add_comm T.card]
    exact e.add (ih (fun j m => hit _ (mem_insert_of_mem m)))

theorem cut {d q r : ℕ} (n : Fintype.card I=8) (qp : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    (M : Finset G) {h : ℕ} (hp : 1 ≤ h) :
    ∃ (S : Finset V) (N : V → Finset V),
      q*S.card ≤ d*Fintype.card V ∧ (∀ x, x ∈ N x ∧ (N x).card ≤ 1+d*Petal.dstep r) ∧
      (∀ x y, y ∈ N x → x ∈ N y) ∧
      ∀ (w : I → V) (R : Finset I), R.card ≤ d →
        p.Cheap M h (Split.mass w (letter label s) R) →
        Divides R (ok p label s w (M ∪ S.image label) (10^d*h) N) := by
  induction d generalizing h M with
  | zero =>
    refine ⟨∅,fun x => {x},by simp,by simp,by simp [eq_comm],?_⟩
    intro w R hn _
    have a := card_eq_zero.mp (by omega : R.card=0)
    rw [a];apply Divides.single <;> simp [ok,Split.mass,Frame.zero]
  | succ d ih =>
    let f := letter label s
    let W := Split.layer f (ball p M h)
    obtain ⟨B,b,hit⟩ := Petal.sample W n qp room
    let U := M ∪ B.image label
    obtain ⟨S,N,sz,bd,sym,rec⟩ := ih U (h:=10*h) (by omega)
    let C (x : V) := N x ∪ Petal.raw W r x
    have incl (x) : N x ⊆ C x := subset_union_left
    refine ⟨B ∪ S,C,?_,?_,?_,?_⟩
    · refine (Nat.mul_le_mul_left q (card_union_le _ _)).trans ?_
      rw [mul_add,add_mul,one_mul,add_comm (q*B.card)]
      exact Nat.add_le_add sz b
    · intro x
      exact ⟨incl x (bd x).1,(card_union_le _ _).trans ((Nat.add_le_add
        (bd x).2 (Petal.raw_bound W rp n x)).trans (by rw [add_mul,one_mul,add_assoc]))⟩
    · intro x y t
      rcases mem_union.mp t with l|l
      · exact incl y (sym _ _ l)
      obtain ⟨R,w,a,b,c⟩ := (Petal.raw_spec _ _).mp l
      exact mem_union_right _ ((Petal.raw_spec _ _).mpr ⟨R,w,a,c,b⟩)
    intro w R hR good
    rw [image_union,← union_assoc,pow_succ,mul_assoc]
    let H := U ∪ S.image label
    let k := 10^d*(10*h)
    let P := ok p label s w H k C
    have empty : P ∅ := by simp [P,ok,Split.mass,Frame.zero]
    have restart (T : Finset I) (small : T.card ≤ d) (price : p.Cheap U (10*h) (Split.mass w f T)) :
        Divides T P := (rec w T small price).weaken (fun _ a =>
          ⟨a.1,fun i hi j hj => incl _ (a.2.1 i hi j hj),a.2.2⟩)
    have old : p.Cheap U h (Split.mass w f R) := good.incl subset_union_left le_rfl
    by_cases cancel : ∃ i ∈ R, ∃ j ∈ R, w i=w j ∧ s i≠s j
    · obtain ⟨i,hi,j,hj,a,b⟩ := cancel
      have ne : i ≠ j := fun e => b (congrArg _ e)
      have z : Split.mass w f {i,j}=0 := by
        simp only [Split.mass,sum_insert (notMem_singleton.mpr ne),sum_singleton,f,letter,a]
        cases t : s i <;> cases u : s j <;> simp [t,u] at b ⊢
      have sub : ({i,j} : Finset I) ⊆ R := insert_subset hi (singleton_subset_iff.mpr hj)
      apply Divides.glue sub
      · apply Divides.single _ empty
        refine ⟨?_,?_,.inr ⟨i,j,rfl,a,b⟩⟩
        · change p.Cheap H k (Split.mass w f {i,j})
          rw [z];exact p.zero
        intro x hx y hy
        have q : w y=w x := by simp only [mem_insert,mem_singleton] at hx hy;grind
        rw [q];exact incl _ (bd _).1
      have l : Split.mass w f (R \ {i,j}) = Split.mass w f R := by
        have r : Split.mass w f (R \ {i,j}) + Split.mass w f {i,j} = Split.mass w f R := sum_sdiff sub
        simpa only [z,add_zero] using r
      apply restart _ (by have v := card_sdiff_add_card_eq_card sub; rw [card_pair ne] at v;omega)
      rw [l];exact old.incl Subset.rfl (by omega)
    push Not at cancel
    by_cases pack : ∃ T, (T : Finset I).Nonempty ∧ T ⊂ R ∧ Petal.packing (Petal.family (W R) R T w) r
    · obtain ⟨T,ne,proper,a⟩ := pack
      obtain ⟨v,hv,eq,t⟩ := hit R T w a
      have t1 : p.Cheap M h (Split.mass v f R) := (mem_filter.mp (mem_filter.mp hv).2).2
      have l := cost p label s (M:=U) (fun _ x => mem_union_right _ (mem_image_of_mem _ x)) _ t
      have mass : Split.mass w f T=Split.mass v f T := sum_congr rfl (fun i m => by rw [eq i m])
      have z (u : I → V) : Split.mass u f (R \ T)+Split.mass u f T=Split.mass u f R :=
        sum_sdiff proper.1
      have price : p.Cheap U (h+(R \ T).card) (Split.mass w f T) := by
        rw [mass,show Split.mass v f T=Split.mass v f R-Split.mass v f (R \ T) by
          rw [← z v];abel]
        exact (t1.incl subset_union_left le_rfl).sub l
      have u := card_lt_card proper
      have y := card_pos.mpr ne
      have a := card_sdiff_add_card_eq_card proper.1
      have k := (card_le_univ (R \ T)).trans_eq n
      apply Divides.glue proper.1 (restart _ (by omega) (price.incl Subset.rfl (by omega)))
      apply restart _ (by omega)
      rw [show Split.mass w f (R \ T)=Split.mass w f R-Split.mass w f T by rw [← z w];abel]
      exact (old.sub price).incl Subset.rfl (by omega)
    have rem : w ∈ Petal.residual (W R) R r := by
      simp only [Petal.residual,mem_filter]
      refine ⟨?_,fun T ne pr t => pack ⟨T,ne,pr,t⟩⟩
      simp only [W,Split.layer,ball,mem_filter,mem_univ,true_and];exact good
    apply Divides.single _ empty
    refine ⟨old.incl subset_union_left ?_,fun i hi j hj => mem_union_right _ ?_,.inl cancel⟩
    · exact le_trans (by omega : h ≤ 10*h) (le_mul_of_one_le_left (by omega) (one_le_pow₀ (by decide)))
    exact (Petal.raw_spec _ _).mpr ⟨R,w,rem,mem_image_of_mem w hi,mem_image_of_mem w hj⟩
end Pieces
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Pieces.cut

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Pieces
open Green27.Sparse.Field
variable {G I : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [DecidableEq I]
  (p : Frame G) (label : V → G) (s : I → Bool)
theorem eight {n : ℕ} (h : Scale n) (cnt : (Fintype.card V:ℝ) ≤ (n:ℝ)^alphabetExp)
    (i : Fintype.card I=8) :
    ∃ (S : Finset V) (N : V → Finset V),
      (S.card:ℝ) ≤ 8*(n:ℝ)^(0.4998:ℝ) ∧
      (∀ x, x ∈ N x ∧ ((N x).card:ℝ) ≤ (n:ℝ)^(0.023:ℝ)) ∧
      (∀ x y, y ∈ N x → x ∈ N y) ∧
      ∀ w : I → V, p.Cheap ∅ 4 (Split.mass w (letter label s) univ) →
        Divides univ (ok p label s w (S.image label) (10^8*4) N) := by
  obtain ⟨S,N,k,a,b,c⟩ := cut p label s (d:=8) i (qbound h).1 (pbound h).1
    (sample_room h ⟨Nat.cast_nonneg _,cnt⟩) ∅ (h:=4) (by decide)
  refine ⟨S,N,?_,?_,b,?_⟩
  · have t : (Q n:ℝ)*S.card ≤ 8*(Fintype.card V:ℝ) := by exact_mod_cast k
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h.pos (0.0003:ℝ))
    rw [mul_left_comm,mul_comm ((n:ℝ)^(0.0003:ℝ)) (_^(0.4998:ℝ)),← Real.rpow_add h.pos,
      show (0.4998:ℝ)+0.0003=alphabetExp by norm_num [alphabetExp]]
    exact (mul_le_mul_of_nonneg_right (qbound h).2.1 (Nat.cast_nonneg _)).trans
      (t.trans (mul_le_mul_of_nonneg_left cnt (by norm_num)))
  · intro x
    refine ⟨(a x).1,le_trans ?_ (raw_cost h).2.2⟩
    exact Nat.cast_le.mpr ((a x).2.trans (Nat.le_mul_of_pos_left _ (qbound h).1))
  intro w z
  simpa only [empty_union] using c w univ (by rw [card_univ,i]) z
end Pieces

open Green27.Sparse.Field
theorem short_lists (K ε κ : ℝ) (pK : 0 < K) (ep : 0 < ε) (kp : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [Fact p.Prime], 2 ≤ n →
      ∀ (D : Finset (ZMod p)) (L : Marks p), (D.card:ℝ) ≤ K*Real.sqrt n →
      L.allowed n K → Real.log p ≤ C*Real.sqrt n ∨
        ∃ t : ZMod p, t≠0 ∧ (∀ i ∈ D, |phase t i| ≤ ε) ∧
          ∀ z, L.contains z → |phase t z| ≤ (n:ℝ)^(-κ) := by
  let q := max 2 ⌈1/ε⌉₊
  have q2 : 2 ≤ q := le_max_left _ _
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have l := Real.log_nonneg q1
  refine ⟨K*Real.log q+fee (max K 1) κ,add_pos_of_nonneg_of_pos (by positivity)
    (fee_pos (by positivity) kp),?_⟩
  intro n p hp hn D L d u
  obtain ⟨I,g,f,b,e⟩ := boxes L hn pK kp u
  let key (x : ZMod p) := (f x,bin D q (by omega) x)
  by_cases h : Function.Injective key
  · left
    haveI : Nonempty I := ⟨f 0⟩
    have m := Fintype.card_le_of_injective _ h
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at m
    have t := Real.log_le_log (by exact_mod_cast hp.out.pos : 0 < (p:ℝ)) (Nat.cast_le.mpr m)
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at t
    linarith only [b,t,mul_le_mul_of_nonneg_right d l]
  right
  obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp h
  have a := Field.same q2 ne (congrArg Prod.snd eq)
  refine ⟨x-y,sub_ne_zero.mpr ne,fun i hi => (a i hi).trans ?_,
    fun z hz => (e _ _ (congrArg Prod.fst eq) _ hz).trans (width_small hn kp).1⟩
  have t : 1/ε ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [div_le_iff₀ ep] at t
  rw [div_le_iff₀ (by positivity)]
  linarith
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Pieces.eight
#print axioms Green27.Repair.Rectangle.short_lists
end

/- RectHigh -/
section
/- Quantitative sharpening of the finite four-slot argument from the
base proof. The two selected heights are at least M-2τ each. -/
namespace Green27.MergedHigh
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem sharp_wrap_gap {τ M T S : ℝ} (ht : 0 ≤ τ) (hM : 10*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-4*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (sm : |S| ≤ M+2*τ) (cong : ∃ z : ℤ, |T-S-(z:ℝ)| ≤ τ) : False := by
  obtain ⟨z,hz⟩ := cong
  obtain ⟨l,u⟩ := abs_le.mp hz
  obtain ⟨s₁,s₂⟩ := abs_le.mp sm
  have a : (0:ℝ) < (z:ℝ) := by linarith
  have b : (z:ℝ) < 1 := by linarith
  have a' : (0:ℤ) < z := by exact_mod_cast a
  have b' : z < (1:ℤ) := by exact_mod_cast b
  omega

/-- X,Y,H are the output positions of the pieces containing x, y, and the
two high inputs together. Some positions may a priori be in none of them.
Live positions are marked by L. The cap for a live H-output is required
only when paired to a low witness from X or Y. -/
theorem sharp_merged_shape (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (low : ι → Prop) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, low i)
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, low i)
    (apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j)
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 10*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-4*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (cong : ∃ z : ℤ, |T - (∑ i ∈ H, lift i) - (z:ℝ)| ≤ τ)
    (dead : ∀ i ∈ H, i ∉ L → |lift i| ≤ τ)
    (near : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → low (mate i) → |lift i| ≤ M+τ) :
    ∃ x y, X = {x} ∧ Y = {y} ∧ x ≠ y ∧ mate x ≠ y ∧
      H = {mate x, mate y} ∧ H ⊆ L := by
  have lim := slot_budget n xy xh yh
  have ax := card_pos.mpr nx
  have ay := card_pos.mpr ny
  have ah : H.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    apply sharp_wrap_gap ht hM cap lo hi _ cong
    rw [he, sum_empty, abs_zero]
    linarith
  have count := card_pos.mpr ah
  obtain ⟨x,hx,hxl⟩ := lx (by omega)
  obtain ⟨y,hy,hyl⟩ := ly (by omega)
  have sep := apart x hx y hy hxl hyl
  have ne : x ≠ y := fun e => disjoint_left.mp xy hx (e.symm ▸ hy)
  have cover (w : ι) (hw : w ∈ H) : mate w = x ∨ mate w = y := by
    apply four_slots n mate inv free ne sep w
    · exact fun e => disjoint_left.mp xh hx (e ▸ hw)
    · exact fun e => disjoint_left.mp yh hy (e ▸ hw)
  have sub : H ⊆ {mate x, mate y} := by
    intro w hw
    rcases cover w hw with e | e
    · exact mem_insert.mpr (Or.inl (by rw [← e, inv w]))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← e, inv w])))
  have per (i : ι) (hi' : i ∈ H) :
      |lift i| ≤ τ + (if i ∈ L then M else 0) := by
    by_cases hl : i ∈ L
    · rw [if_pos hl, add_comm]
      apply near i hi' hl
      · rcases cover i hi' with e | e
        · rw [e]; exact mem_union_left _ hx
        · rw [e]; exact mem_union_right _ hy
      · rcases cover i hi' with e | e
        · rwa [e]
        · rwa [e]
    · rw [if_neg hl, add_zero]; exact dead i hi' hl
  have many : 2 ≤ (H ∩ L).card := by
    by_contra hsmall
    have h1 : ((H ∩ L).card:ℝ) ≤ 1 := by
      exact_mod_cast (show (H ∩ L).card ≤ 1 by omega)
    have h2 : (H.card:ℝ) ≤ 2 := by exact_mod_cast (show H.card ≤ 2 by omega)
    have bound : |∑ i ∈ H, lift i| ≤ ∑ i ∈ H, (τ + (if i ∈ L then M else 0)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum per)
    rw [sum_add_distrib, ← sum_filter] at bound
    have hf : H.filter (fun i => i ∈ L) = H ∩ L := by ext; simp
    rw [hf, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at bound
    apply sharp_wrap_gap ht hM cap lo hi _ cong
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ M),
      mul_le_mul_of_nonneg_right h2 ht]
  have subL : H ∩ L ⊆ H := fun _ h => (mem_inter.mp h).1
  have inc := card_le_card subL
  have heq : H ∩ L = H := eq_of_subset_of_card_le subL (by omega)
  have live : H ⊆ L := by
    intro i hi'
    have : i ∈ H ∩ L := by rwa [heq]
    exact (mem_inter.mp this).2
  refine ⟨x,y,?_,?_,ne,sep,?_,live⟩
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; omega)).symm
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
      (by rw [card_singleton]; omega)).symm
  · apply eq_of_subset_of_card_le sub
    have inj : mate x ≠ mate y := fun e => ne (inv.injective e)
    simp only [card_insert_of_notMem (show mate x ∉ ({mate y} : Finset ι)
      by simpa using inj), card_singleton]
    omega

theorem sharp_no_merged_repair {G V : Type*} [AddCommGroup G]
    (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (cl : ι → V) (high : V → Prop)
    (edge : V → V → Prop) (φ : V → ℝ) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, i ∈ L ∧ ¬high (cl i))
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, i ∈ L ∧ ¬high (cl i))
    (cover : ∀ v w, edge v w → high v ∨ high w)
    (cross : ∀ i ∈ X, ∀ j ∈ Y, i ∈ L → j ∈ L →
      mate i = j → edge (cl i) (cl j))
    (adj : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → mate i ∈ L →
      edge (cl i) (cl (mate i)))
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 10*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-4*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (cong : ∃ z : ℤ, |T - (∑ i ∈ H, lift i) - (z:ℝ)| ≤ τ)
    (dead : ∀ i ∈ H, i ∉ L → |lift i| ≤ τ)
    (repr : ∀ i ∈ H, i ∈ L → |lift i - φ (cl i)| ≤ τ)
    (hstar : ∀ v w, edge v w → high v → ¬high w → |φ v| ≤ M)
    (θ : G → ℝ) (inj : Function.Injective θ)
    (lifts : ∀ a b c d : G, a+b=c+d →
       ∃ z : ℤ, θ a + θ b - (θ c + θ d) = (z:ℝ))
    (x y a b : G) (out : ι → G)
    (repair : ∀ i j, i ≠ j → mate i ≠ j →
      a + b = out i + out j ∧ ¬ SamePair a b (out i) (out j))
    (ha : |θ (a-x)| < 1/4) (hb : |θ (b-y)| < 1/4)
    (mx : ∀ i, X = {i} → mate i ∈ H → mate i ∈ L →
      |θ (out i-x)| < 1/4 ∧ θ (out i-x) ≤ θ (a-x))
    (my : ∀ i, Y = {i} → mate i ∈ H → mate i ∈ L →
      |θ (out i-y)| < 1/4 ∧ θ (out i-y) ≤ θ (b-y)) :
    False := by
  let low := fun i => i ∈ L ∧ ¬high (cl i)
  have apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j := by
    intro i ix j jy il jl ij
    exact (cover _ _ (cross i ix j jy il.1 jl.1 ij)).elim il.2 jl.2
  have near : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → low (mate i) → |lift i| ≤ M+τ := by
    intro i ih il p pl
    have edge' := adj i ih il p pl.1
    have high' := (cover _ _ edge').resolve_right pl.2
    have hφ := hstar _ _ edge' high' pl.2
    obtain ⟨r₁,r₂⟩ := abs_le.mp (repr i ih il)
    obtain ⟨s₁,s₂⟩ := abs_le.mp hφ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,j,xi,yj,ne,sep,he,live⟩ :=
    sharp_merged_shape n mate inv free X Y H L low lift xy xh yh nx ny lx ly apart
      ht hM cap lo hi cong dead near
  have mi : mate i ∈ H := by simp [he]
  have mj : mate j ∈ H := by simp [he]
  obtain ⟨ai,ma⟩ := mx i xi mi (live mi)
  obtain ⟨bj,mb⟩ := my j yj mj (live mj)
  obtain ⟨heq,hdiff⟩ := repair i j ne sep
  exact hdiff (Or.inl (maximal_offsets θ inj lifts x y a b _ _ heq ha hb ai bj ma mb))
end Green27.MergedHigh

namespace Green27.Sparse
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Chart
variable (d : Chart G)
theorem sharp_no_stars (sp : d.Split) {t : Turn G} {τ M : ℝ}
    (test : d.Test t τ) (cv : d.Covers)
    (ht : 0 ≤ τ) (large : 10*τ < M) (cap : M ≤ 1/100)
    (hm : ∀ w ∈ d.incident, |t.f w| ≤ M)
    {x y h k a b : G} (sx : d.Star t x h a) (sy : d.Star t y k b)
    (lh : M-2*τ ≤ t.f h) (lk : M-2*τ ≤ t.f k)
    (far : y ∉ d.N₄ x) (fy : y ∉ d.N₄ h) (fx : x ∉ d.N₄ k) :
    False := by
  have tiny : τ ≤ 1/100 := by linarith
  obtain ⟨u,v,hu,hv,he,hd⟩ := d.alternative sx.point.1 sy.point.1
  obtain ⟨p⟩ := sp a b x h y k u v sx.edge sy.edge sx.point sy.point hu hv he hd
  have nxh : h ∉ d.N x := fun q => d.far₂ sx.edge (d.sub₂ _ q)
  have nyk : k ∉ d.N y := fun q => d.far₂ sy.edge (d.sub₂ _ q)
  have red {x y : G} (ne : y ∉ d.N₄ x) : y ∉ d.N x := fun q =>
    ne (d.sub₄ _ (d.sub₂ _ q))
  have a0 (j : Slot) (hj : p.pin 0 = p.pin j) : j = 0 := by
    have e := p.linked 0 j hj
    fin_cases j
    · rfl
    · exact (nxh e).elim
    · exact (red far e).elim
    · exact (red fx (d.sym e)).elim
  have a2 (j : Slot) (hj : p.pin 2 = p.pin j) : j = 2 := by
    have e := p.linked 2 j hj
    fin_cases j
    · exact (red far (d.sym e)).elim
    · exact (red fy (d.sym e)).elim
    · rfl
    · exact (nyk e).elim
  have ax : d.Alone (d.val u v) x (p.part 0) := p.only_input 0 a0
  have ay : d.Alone (d.val u v) y (p.part 2) := p.only_input 2 a2
  obtain ⟨H,hx,hy,price,Hpart⟩ := p.combine a0 a2
  let l := d.val u v
  let L := univ.filter (fun i => l i ∈ d.C)
  have memL (i : Slot) : i ∈ L ↔ l i ∈ d.C := by simp [L]
  have mx (s : Finset Slot) (z : G) (q : d.Alone l z s) (unpaid : ¬d.Paid z)
      (hc : s.card ≤ 2) : ∃ i ∈ s, i ∈ L ∧ ¬d.High (l i) := by
    obtain ⟨i,hi,e1,e2⟩ := q.low unpaid (d.val_ok hu hv) hc
    exact ⟨i, hi, (memL i).mpr e1, e2⟩
  have separated (i : Slot) (hi : i ∈ H) (li : i ∈ L)
      (j : Slot) (hj : j ∈ p.part 0 ∪ p.part 2) (lj : j ∈ L) :
      l i ∉ d.N₂ (l j) := by
    have h := Hpart i hi ((memL i).mp li)
    rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
    · change l i = _ ∨ l i = _ at h₁
      rcases mem_union.mp hj with hj|hj
      · have e : l j = x := Alone.single d ax h₂ hj
        rw [e]
        rcases h₁ with heq | heq <;> rw [heq]
        · exact d.far₂ sx.edge
        · exact fun a => fx (d.sub₄ _ (d.sym₂ a))
      · have e : l j = y := Alone.single d ay h₃ hj
        rw [e]
        rcases h₁ with heq | heq <;> rw [heq]
        · exact fun a => fy (d.sub₄ _ (d.sym₂ a))
        · exact d.far₂ sy.edge
    · rcases mem_union.mp hj with hj|hj
      · exact fun a => d.apart fx h₂ (ax.link j hj ((memL j).mp lj)) (d.sym₂ a)
      · exact fun a => d.apart fy h₁ (ay.link j hj ((memL j).mp lj)) (d.sym₂ a)
  have move (i : Slot) (hi : i ∈ H) (li : i ∈ L)
      (hj : mate4 i ∈ p.part 0 ∪ p.part 2) (lj : mate4 i ∈ L) :
      (l i, l (mate4 i)) ∈ d.E :=
    (d.atSlot hu hv i).edge ((memL i).mp li) ((memL _).mp lj)
      (fun a => separated i hi li _ hj lj (d.sym₂ a))
  have onStar (z w o : G) (S : d.Star t z w o) (s : Finset Slot)
      (A : d.Alone l z s) (sub : s ⊆ p.part 0 ∪ p.part 2)
      (i : Slot) (eq : s = {i}) (hi : mate4 i ∈ H) (li : mate4 i ∈ L) :
      |t.f (output u v i-z)| < 1/4 ∧ t.f (output u v i-z) ≤ t.f (o-z) := by
    have e : l i = z := A.matchOne i eq
    have hz := (memL i).mpr (e.symm ▸ d.vert S.edge)
    have sep := separated _ hi li i (sub (by simp [eq])) hz
    have inc : d.At (output u v i) z (l (mate4 i)) := e ▸ d.atSlot hu hv i
    have ed := inc.edge (d.vert S.edge) ((memL _).mp li) (by rwa [e] at sep)
    exact ⟨(d.star_offset test tiny cv S.xlow ed inc).2,S.top _ _ ed inc⟩
  have hiH : h ∈ d.incident :=
    d.incident_iff.mpr ⟨(cv sx.edge).resolve_left sx.xlow, x,sx.edge,sx.xlow⟩
  have hiK : k ∈ d.incident :=
    d.incident_iff.mpr ⟨(cv sy.edge).resolve_left sy.xlow, y,sy.edge,sy.xlow⟩
  have mh := (abs_le.mp (hm _ hiH)).2
  have mk := (abs_le.mp (hm _ hiK)).2
  apply MergedHigh.sharp_no_merged_repair (ι:=Slot) (by decide) mate4 mate_invol mate_free
    (p.part 0) (p.part 2) H L l d.High (fun v w => (v,w) ∈ d.E)
    t.f (fun i => t.f (l i))
    (p.disjoint (i:=0) (j:=2) (red far)) hx hy ax.ne ay.ne
    (mx _ _ ax sx.unpaid) (mx _ _ ay sy.unpaid) (fun _ _ e => cv e) _ move
    ht large cap (T:=t.f h+t.f k) (by linarith) (by linarith)
    (t.piece_bound H l h k (test.2.1 _ price)) _ _ _
    t.f t.inj t.four x y a b (output u v) (out_pair he hd)
    (d.star_offset test tiny cv sx.xlow sx.edge sx.point).2
    (d.star_offset test tiny cv sy.xlow sy.edge sy.point).2
    (onStar _ _ _ sx _ ax subset_union_left) (onStar _ _ _ sy _ ay subset_union_right)
  · intro i ix j jy il jl e
    have s := d.apart far (ax.link i ix ((memL _).mp il)) (ay.link j jy ((memL _).mp jl))
    have pair := d.atSlot hu hv i
    rw [e] at pair
    exact pair.edge ((memL _).mp il) ((memL _).mp jl) s
  · intro i _ ni
    have z : l i = 0 := (d.val_ok hu hv i).resolve_right (fun h => ni ((memL _).mpr h))
    change |t.f (l i)| ≤ τ
    simpa [z,t.zero] using ht
  · intro i _ _
    simpa using ht
  · intro v w e hv hw
    exact hm _ (d.incident_iff.mpr ⟨hv,w,d.rev e,hw⟩)

theorem sharp_positive_max_impossible {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ)
    {h₀ : G} (h0 : h₀ ∈ d.incident)
    (maximal : ∀ w ∈ d.incident, |t.f w| ≤ t.f h₀)
    (large : 10*τ < t.f h₀) : False := by
  have pos : 0 ≤ τ := le_trans (abs_nonneg _) (test.2.1 _ d.zero)
  have cap := (abs_le.mp (test.2.2 h₀ (mem_filter.mp h0).1)).2
  have tiny : τ ≤ 1/100 := by linarith
  have cross := d.crossing sp t (fun z hz => lt_of_le_of_lt (test.2.1 z hz) (by linarith))
  have cv : d.Covers := fun e => d.high_cover bd big cross e
  obtain ⟨S,hS,hcard,force⟩ := d.star_subset bd cross cv many
    (fun x hx => ⟨(rich x hx).1,(rich x hx).2.2⟩) h0
  have existsStar : ∀ x ∈ S, ∃ h a, d.Star t x h a := fun x hx =>
    d.choose_star t (rich x (hS hx)).1 (rich x (hS hx)).2.1 (force x hx)
  choose! f vals hf using existsStar
  obtain ⟨x,hx,y,hy,far,fy,fx⟩ := d.two_far bd hcard f
  exact d.sharp_no_stars sp test cv pos large cap maximal (hf _ hx) (hf _ hy)
    (d.star_large test tiny cv (hf _ hx) (force _ hx))
    (d.star_large test tiny cv (hf _ hy) (force _ hy))
    far fy fx

/-- Equation (3.1), for every admissible turn, with numerical size
requirements in place of asymptotic shorthand. -/
theorem sharp_high_phase_bound {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ) :
    ∀ h ∈ d.incident, |t.f h| ≤ 10*τ := by
  intro h hh
  obtain ⟨w,hw,top⟩ := d.incident.exists_max_image (fun x => |t.f x|) ⟨h,hh⟩
  apply le_trans (top h hh)
  by_contra! large
  by_cases pos : 0 ≤ t.f w
  · have hi := abs_of_nonneg pos
    exact d.sharp_positive_max_impossible bd sp big many rich test hw
      (fun v hv => (top v hv).trans_eq hi) (large.trans_eq hi)
  · have hi := abs_of_neg (lt_of_not_ge pos)
    have tn : d.Test t.neg τ := by
      refine ⟨t.minus test.1,fun z hz => ?_,fun z hz => ?_⟩
      · simpa [Turn.neg] using test.2.1 z hz
      · simpa [Turn.neg] using test.2.2 z hz
    exact d.sharp_positive_max_impossible bd sp big many rich tn hw
      (fun v hv => by simpa [Turn.neg] using (top v hv).trans_eq hi) (large.trans_eq hi)


theorem crossing_classes (sp : d.Split) (t : Turn G)
    (small : ∀ z ∈ d.F, |t.f z| < 1/4)
    {x h y k} (ex : (x,h) ∈ d.E) (ey : (y,k) ∈ d.E)
    (xy : y ∉ d.N x) (hy : y ∉ d.N h) (xk : k ∉ d.N x) (hk : k ∉ d.N h) :
    (∃ u v, d.At u x y ∧ d.At v h k) ∨ (∃ u v, d.At u x k ∧ d.At v h y) := by
  obtain ⟨a,ha,ma⟩ := d.select_max t ex
  obtain ⟨b,hb,mb⟩ := d.select_max t ey
  obtain ⟨u,v,hAlt,types⟩ := d.split_four sp ex ey ha hb xy xk hy hk
  rcases types with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩
  · have orig := MergedHigh.maximal_offsets t.f t.inj t.four (x+h) (y+k)
      a b u v hAlt.2.2.1 (small _ ha.error) (small _ hb.error)
      (small _ hu.error) (small _ hv.error) (ma _ hu) (mb _ hv)
    exact (hAlt.2.2.2 (Or.inl orig)).elim
  · exact .inl ⟨_,_,hu,hv⟩
  exact .inr ⟨_,_,hu,hv⟩
end Chart
end Green27.Sparse
#print axioms Green27.Sparse.Chart.crossing_classes
#print axioms Green27.Sparse.Chart.sharp_high_phase_bound
end

/- RectFinish -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Completion
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime]
def radius (n : ℕ) := (n:ℝ)^(-200:ℝ)

theorem budget {d : ℕ} (s : Scale n) (l : (d:ℝ) ≤ (n:ℝ)^(1-8*xi)) :
    ∃ m : ℕ, 0 < m ∧ d+1 ≤ m^2 ∧
    d*23^(Extend.steps n) < 8*24^(Extend.steps n) ∧
    radius n * 8^(Extend.steps n) < 1/32 ∧
    (↑(Extend.steps n*(5*m)+8:ℕ):ℝ) ≤ (n:ℝ)^(1/2-xi) := by
  let m := up n (1/2-3*xi)
  obtain ⟨q,k,b⟩ := s.round (by norm_num [xi] : 0 ≤ 1/2-3*xi)
  have one := s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have v := (Cost.sum (show Cost n d (1-8*xi) from ⟨by positivity,l⟩) one s
    (d:=(1/2-3*xi)+(1/2-3*xi)) (by norm_num [xi,gap]) (by norm_num [xi,gap])).2
  rw [Real.rpow_add s.pos] at v
  have f := s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have e := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  obtain ⟨t,u,y⟩ := Extend.step_size s
  refine ⟨m,q,?_,?_,?_,?_⟩
  · unfold m;rw [sq]
    exact_mod_cast v.trans (mul_le_mul k k (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _))
  · have d₁ : d ≤ n := by
      have p := l.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le
        (show 1-8*xi ≤ 1 by norm_num [xi]))
      rw [Real.rpow_one] at p;exact_mod_cast p
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ d₁) (t.trans_le
      (le_mul_of_one_le_left (by omega) (by decide)))
  · have positive := s.pos
    have h : (8:ℝ)^Extend.steps n ≤ (n:ℝ)^(189:ℝ) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_rpow positive]
      linarith only [u,mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)) (Nat.cast_nonneg (Extend.steps n) (α:=ℝ))]
    have h₀ : (32:ℝ) < (n:ℝ)^(11:ℝ) := by
      refine lt_of_lt_of_le (by norm_num : (32:ℝ)<10^20) (s.huge.trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le s.lt.le (by norm_num [gap])
    unfold radius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [← Real.rpow_add positive,show (-200:ℝ)+189= -11 by norm_num,
      Real.rpow_neg positive.le,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h₀
  unfold m
  push_cast
  exact ((y.prod (f.prod b s) s).sum e s (by norm_num [gap,xi]) (by norm_num [gap,xi])).2

theorem at_scale {A D : Finset (ZMod p)} (s : Scale A.card) (nus : Green27.NoUniqueSums A)
    (sub : D ⊆ A) (sz : (D.card:ℝ) ≤ (A.card:ℝ)^(1-8*xi))
    (ok : Turn (ZMod p) → Prop) (bd : ∀ t, ok t → t.Bounded)
    (cover : ∀ z ∈ A, (∀ t, ok t → |t.f z| ≤ 1/16) ∨
      ∃ x ∈ D, ∀ t, ok t → |t.f (z-x)| ≤ radius A.card)
    (test : ∀ N : Finset (ZMod p), (N.card:ℝ) ≤ (A.card:ℝ)^(1/2-xi) →
      ∃ t, ok t ∧ t.Small N (radius A.card)) : False := by
  obtain ⟨m,v,l,h,r,c⟩ := budget s sz
  have a := s.pos
  let P : Regime (ZMod p) := ⟨ok,bd,radius A.card,by unfold radius;positivity⟩
  have st : P.State A ∅ D D (radius A.card) := by
    refine ⟨Subset.rfl,?_,?_,fun _ x y => (y x).elim,le_rfl⟩
    · intro z hz
      rcases cover z hz with u|⟨x,hx,t⟩
      · exact .inl (fun w hw _ => u w hw)
      exact .inr ⟨x,hx,fun w hw _ => t w hw⟩
    intro x hx
    exact ⟨x,sub hx,fun t _ _ => by rw [sub_self,t.zero,abs_zero];exact P.pos⟩
  apply st.finish nus v _ l h r
  intro N hn
  simp only [card_empty,zero_add] at hn
  exact test N ((Nat.cast_le.mpr hn).trans c)
end Completion
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Completion.budget
#print axioms Green27.Repair.Rectangle.Completion.at_scale

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Completion
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime]
def extend (L : Marks p) (N : Finset (ZMod p)) : Marks p :=
  ⟨L.S,L.U ∪ N,L.h,max L.k 1⟩

theorem extend_allowed (L : Marks p) (N : Finset (ZMod p)) {K : ℝ} (kp : 0 < K)
    (s : Scale n) (h : L.allowed n K) (l : (N.card:ℝ) ≤ (n:ℝ)^(1/2-xi)) :
    (extend L N).allowed n (K+1) := by
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_,
    h.2.2.1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),?_⟩
  · have v : ((L.U ∪ N).card:ℝ) ≤ (L.U.card:ℝ)+N.card := by exact_mod_cast card_union_le L.U N
    exact v.trans (by linarith only [l,h.2.1])
  change (↑(max L.k 1):ℝ) ≤ _
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le (by linarith)))
    (Real.one_le_rpow s.lt.le (by positivity))

theorem incl {L : Marks p} {z} (u : L.contains z) (N) : (extend L N).contains z := by
  obtain ⟨a,b,l,h,e⟩ := u
  exact ⟨a,b,l,h.extend subset_union_left (le_max_left _ _),e⟩

theorem word_abs {D : Finset (ZMod p)} {x : ZMod p} {r : ℕ} (t : Turn (ZMod p))
    (b : t.Bounded) {ε : ℝ} (ep : 0 < ε) (m : t.Small D ε) (h : Word D r x) :
    |t.f x| ≤ r*ε := by
  obtain ⟨f,u,rfl⟩ := h
  refine (t.triangle_sum b _ _).trans ((sum_le_sum (s:=univ) (fun i _ =>
    (t.norm_zsmul b _ (f i)).trans (mul_le_mul_of_nonneg_left
      (m i.val i.property) (Nat.cast_nonneg _)))).trans ?_)
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) ep.le

def Valid (L : Marks p) (D : Finset (ZMod p)) (ε κ : ℝ) (n : ℕ) (t : Turn (ZMod p)) :=
  t.Bounded ∧ t.Small D ε ∧ ∀ f, L.contains f → |t.f f| ≤ (n:ℝ)^(-κ)

theorem completion {A D R : Finset (ZMod p)} (L : Marks p)
    {K ε κ C : ℝ} {r : ℕ} (kp : 0 < K) (ep : 0 < ε) (tiny : (r:ℝ)*ε ≤ 1/32)
    (k : 200 ≤ κ) (s : Scale A.card) (nus : Green27.NoUniqueSums A) (base : L.allowed A.card K)
    (sub : R ⊆ A) (size : (R.card:ℝ) ≤ (A.card:ℝ)^(1-8*xi))
    (cover : ∀ z ∈ A,
      (∃ x y, Word D r x ∧ L.contains y ∧ z=x+y) ∨
      ∃ x ∈ R, L.contains (z-x) ∨
        ∀ N, (extend L N).allowed A.card (K+1) →
          ∀ t, Valid (extend L N) D ε κ A.card t → |t.f (z-x)| ≤ radius A.card)
    (admitTests : ∀ M : Marks p, M.allowed A.card (K+1) →
      Real.log p ≤ C*Real.sqrt A.card ∨ Rows.Simultaneous D id M A.card ε κ) :
    Real.log p ≤ C*Real.sqrt A.card := by
  by_contra huge
  have small : (A.card:ℝ)^(-κ) ≤ radius A.card :=
    Real.rpow_le_rpow_of_exponent_le s.lt.le (by linarith)
  have lim : radius A.card ≤ 1/32 := by
    obtain ⟨_,_,_,_,h,_⟩ := budget s size
    have a := s.pos
    exact le_trans (le_mul_of_one_le_right (show 0 ≤ radius A.card by unfold radius;positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))) h.le
  let ok (t : Turn (ZMod p)) := ∃ N, (extend L N).allowed A.card (K+1) ∧ Valid (extend L N) D ε κ A.card t
  apply at_scale s nus sub size ok (by rintro t ⟨_,_,u⟩;exact u.1)
  · intro z hz
    rcases cover z hz with ⟨x,y,u,v,rfl⟩|⟨x,hx,a⟩
    · left
      rintro t ⟨N,_,l⟩
      exact (t.tri l.1 x y).trans (by
        linarith only [word_abs t l.1 ep l.2.1 u,l.2.2 y (incl v N),small,tiny,lim])
    right
    refine ⟨x,hx,?_⟩
    rintro t ⟨N,b,l⟩
    rcases a with v|v
    · exact (l.2.2 _ (incl v N)).trans small
    exact v N b t l
  intro N n
  have a := extend_allowed L N kp s base n
  obtain ⟨j,ne,u,v⟩ := (admitTests _ a).resolve_left huge
  refine ⟨turn j ne,⟨N,a,bounded _ _,u,v⟩,fun x hx => ?_⟩
  exact (v x ⟨0,x,Word.empty,(Word.letter (mem_union_right _ hx)).raise
    (le_max_right _ _),(zero_add x).symm⟩).trans small
end Completion
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Completion.completion
end

/- ExactStage -/
section
namespace Green27.Sparse.Tab.Strict
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem prepare [Fintype G] {A D M : Finset G} {r : ℕ} {p : Frame G}
    (nus : NoUniqueSums A) (st : Stage p A M D r) (ord : p.Orders M r) :
    ∃ T : Table G, T.D = D ∧ (∀ i ∈ D, ∀ j ∈ D, canon (T.f i j) = T.f i j) ∧ Accurate T p M (8*r) := by
  classical
  obtain ⟨f₀,h₀⟩ := stage_rows nus st ord
  let f := fun e => canon (f₀ e)
  have good : rawPair D f p M r := by
    intro i hi j hj
    obtain ⟨a,b,c⟩ := h₀ i hi j hj
    unfold f
    rcases canon_cases (f₀ (i,j)) with e|e
    · rw [e];exact ⟨a,b,c⟩
    rw [e]
    exact ⟨mem_product.mpr (mem_product.mp a).symm,
      fun z => b (samePair_trans z (Or.inr ⟨rfl,rfl⟩)),by
        simp only [Prod.fst_swap,Prod.snd_swap];rw [add_comm (f₀ (i,j)).2];exact c⟩
  let I := (D ×ˢ D).image canon
  obtain ⟨c,keep,inj,fixed⟩ := cycle_map I f
  let g := fun x => if c x = x then f x else c x
  have bound (s) (hs : s ∈ I) :
      g s ∈ D ×ˢ D ∧ ¬SamePair s.1 s.2 (g s).1 (g s).2 ∧
      p.Cheap M (8*r) (s.1+s.2-((g s).1+(g s).2)) := by
    obtain ⟨mem,eq⟩ := canon_ok s hs
    obtain ⟨ho,hd,err⟩ := good s.1 (mem_product.mp mem).1 s.2 (mem_product.mp mem).2
    by_cases h : c s = s
    · rw [show g s=f s by simp [g,h]]
      exact ⟨ho,hd,err.incl Subset.rfl (by omega)⟩
    rw [show g s=c s by simp [g,h]]
    obtain ⟨child,same⟩ := keep s hs
    obtain ⟨inD,eq'⟩ := canon_ok (c s) child
    have err' := (good _ (mem_product.mp inD).1 _ (mem_product.mp inD).2).2.2
    change p.Cheap M (4*r) ((c s).1+(c s).2-((f (c s)).1+(f (c s)).2)) at err'
    change p.Cheap M (4*r) (s.1+s.2-((f s).1+(f s).2)) at err
    rw [same] at err'
    refine ⟨inD,fun he => h (eq'.symm.trans ((canon_same (s:=s) (t:=c s) he).symm.trans eq)),?_⟩
    have delta := err.sub err'
    rw [sub_sub_sub_cancel_right] at delta
    exact delta.incl Subset.rfl (by omega)
  have few (x : G × G) : (I.filter (fun t => g t = x)).card ≤ 2 := by
    let P := I.filter (fun y => c y = y ∧ f y=x)
    let Q := I.filter (fun y => c y = x)
    have le₁ : P.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨a,b,d⟩ := mem_filter.mp hi
      obtain ⟨e,_,h⟩ := mem_filter.mp hj
      exact (fixed i a b j e (h.trans d.symm)).symm
    have le₂ : Q.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨d,e⟩ := mem_filter.mp hj
      exact inj a d (b.trans e.symm)
    have sub : I.filter (fun t => g t = x) ⊆ P ∪ Q := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      unfold g at b
      split at b
      · exact mem_union_left _ (mem_filter.mpr ⟨a,by assumption,b⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨a,b⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  let F := fun x y => g (canon (x,y))
  have mem (x) (hx : x ∈ D) (y) (hy : y ∈ D) : canon (x,y) ∈ I :=
    mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩)
  have ne (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ¬SamePair x y (F x y).1 (F x y).2 := by
    intro h
    apply (bound _ (mem x hx y hy)).2.1
    apply samePair_trans _ h
    rcases canon_cases (x,y) with c|c <;> rw [c]
    · exact samePair_refl _ _
    · exact Or.inr ⟨rfl,rfl⟩
  have capacity (u v : G) :
      ((D ×ˢ D).filter (fun t => F t.1 t.2=(u,v))).card ≤ 4 := by
    let Y := I.filter (fun t => g t=(u,v))
    let Z := (D ×ˢ D).filter (fun t => F t.1 t.2=(u,v))
    have incl : ∀ t ∈ Z, canon t ∈ Y := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ a,b⟩
    exact (card_le_mul_card_image_of_maps_to incl 2
      (fun y _ => canon_cap Z y)).trans (Nat.mul_le_mul_left _ (few (u,v)))
  refine ⟨⟨D,F,fun x y => congrArg g (canon_swap x y),
      fun x hx y hy => (bound _ (mem x hx y hy)).1,ne,capacity⟩,rfl,?_,?_⟩
  · intro i hi j hj
    have q := mem i hi j hj
    change canon (g (canon (i,j))) = g (canon (i,j))
    unfold g;split
    · exact (canon_ok _ (mem_image_of_mem _ (h₀ _ (mem_product.mp (canon_ok _ q).1).1 _ (mem_product.mp (canon_ok _ q).1).2).1)).2
    exact (canon_ok _ (keep _ q).1).2
  intro x hx y hy
  have h := (bound _ (mem x hx y hy)).2.2
  change p.Cheap M (8*r) (x+y-((g (canon (x,y))).1+(g (canon (x,y))).2))
  have e : (canon (x,y)).1+(canon (x,y)).2=x+y := by
    rcases canon_cases (x,y) with e|e <;> rw [e]
    exact add_comm _ _
  rwa [e] at h

section
variable {p : Frame G} {A M D : Finset G} {r : ℕ}
theorem contract (st : Stage p A M D r) (N : Finset G) :
    ∃ D', D' ⊆ D ∧ Stage p A (M ∪ N) D' (32*r) ∧
        3*D'.card + (touched p M D N r).card ≤ 3*D.card := by
  let T := touched p M D N r
  have ok : ∀ i ∈ T, ∃ v ∈ D, v ≠ i ∧ p.Cheap (M ∪ N) (10*r) (i-v) :=
    fun _ h => (mem_filter.mp h).2
  choose! f hd ne he using ok
  obtain ⟨S,sub,size,safe⟩ := Greedy.remove_many T f
  have su : S ⊆ D := sub.trans (filter_subset _ _)
  have c := card_sdiff_add_card_eq_card su
  refine ⟨D \ S,sdiff_subset,⟨by have := st.pos;omega,?_,?_⟩,(by change 3*(_ : ℕ)+T.card ≤ _; omega)⟩
  · intro z hz
    obtain ⟨i,hi,cost⟩ := st.cover z hz
    by_cases inside : i ∈ S
    · have mem := sub inside
      refine ⟨f i,mem_sdiff.mpr ⟨hd _ mem,(safe _ inside).resolve_left
        (fun e => ne _ mem e)⟩,?_⟩
      rw [← sub_add_sub_cancel z i]
      exact ((cost.incl subset_union_left le_rfl).add (he _ mem)).incl Subset.rfl (by omega)
    exact ⟨i,mem_sdiff.mpr ⟨hi,inside⟩,cost.incl subset_union_left (by omega)⟩
  · intro x hx
    obtain ⟨z,hz,cost⟩ := st.supports x (mem_sdiff.mp hx).1
    exact ⟨z,hz,cost.incl subset_union_left (by omega)⟩

end
variable [Fintype G]
structure Boot (A M D : Finset G) (U L j : ℕ) : Prop where
  st : Stage (emptyFrame G) A M D (32^j)
  debit : U*j + 3*D.card ≤ 3*A.card
  count : L*M.card+3*D.card ≤ 3*A.card
  live : D ⊆ A

theorem maximal_stage (A : Finset G) (U L : ℕ) (up : 0 < U) :
    ∃ M D j, Boot A M D U L j ∧ ∀ N, Saturated (emptyFrame G) M D N (32^j) L →
      (touched (emptyFrame G) M D N (32^j)).card < U := by
  classical
  let candidates := (range (3*A.card+1)).filter fun j => ∃ M D, Boot A M D U L j
  have init : Boot A ∅ A U L 0 := by
    refine ⟨⟨by simp,fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩,
      fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩⟩,by simp,by simp,Subset.rfl⟩
  have zero : 0 ∈ candidates := mem_filter.mpr
    ⟨mem_range.mpr (by omega),∅,A,init⟩
  obtain ⟨j,hj,top⟩ := candidates.exists_max_image id ⟨_,zero⟩
  obtain ⟨_,M,D,boot⟩ := mem_filter.mp hj
  refine ⟨M,D,j,boot,?_⟩
  intro N sat
  by_contra! large
  obtain ⟨D',sub,ok,shrink⟩ := contract boot.st N
  have bill := sat.cost
  have d := boot.debit
  have c := boot.count
  have m : D.card ≤ A.card := by omega
  have steps : U*(j+1)+3*D'.card ≤ 3*A.card := by
    rw [Nat.mul_succ]; omega
  have change : Boot A (M ∪ N) D' U L (j+1) := by
    refine ⟨by rw [pow_succ'];exact ok,steps,?_,sub.trans boot.live⟩
    have h := Nat.mul_le_mul_left L (card_union_le M N)
    rw [mul_add] at h
    omega
  have bound : j+1 ≤ 3*A.card := by
    have e := Nat.le_mul_of_pos_left (j+1) up
    omega
  have bad : j+1 ≤ j := top _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega : j+1 < 3*A.card+1),_,_,change⟩)
  omega
#print axioms Green27.Sparse.Tab.Strict.prepare
#print axioms Green27.Sparse.Tab.Strict.maximal_stage
end
end Green27.Sparse.Tab.Strict
end

/- ExactResidual -/
section
namespace Green27.Sparse.Tab.Strict
open Finset
open scoped Classical
noncomputable section
def L (n : ℕ) := up n (0.500000000009)
def light (n : ℕ) := up n 0.49999989

theorem Boot.limit {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A M D : Finset G} {j} (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) :
    D.card ≤ A.card ∧ (j:ℝ) ≤ 30*(A.card:ℝ)^beta ∧
      (M.card:ℝ) ≤ 30*(A.card:ℝ)^(1/2-alpha+beta) := by
  have debit := st.debit
  have p := s.pos
  have c : (U A.card:ℝ)*j ≤ 3*A.card := by
    exact_mod_cast (show U A.card*j ≤ 3*A.card by omega)
  have e := mul_le_mul_of_nonneg_right (u_bounds s).2.1 (Nat.cast_nonneg j : (0:ℝ)≤_)
  have bound : (j:ℝ) ≤ 30*(A.card:ℝ)^beta := by
    rw [Real.rpow_sub p,Real.rpow_one] at e
    apply le_of_mul_le_mul_left _ (div_pos p (Real.rpow_pos_of_pos p beta))
    have id : ((A.card:ℝ)/(A.card:ℝ)^beta) * (30*(A.card:ℝ)^beta) = 30*A.card := by
      have := Real.rpow_pos_of_pos p beta
      field_simp
    rw [id]
    linarith
  refine ⟨by omega,bound,?_⟩
  have q := s.round (a:=0.500000000009) (by norm_num [alpha])
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p (0.500000000009))
  have count : (L A.card:ℝ)*M.card ≤ 3*(A.card:ℝ) := by
    exact_mod_cast (show L A.card*M.card ≤ 3*A.card by have := st.count;omega)
  refine (mul_le_mul_of_nonneg_right q.2.1 (Nat.cast_nonneg M.card (α:=ℝ))).trans
    (count.trans ?_)
  rw [mul_left_comm _ (30:ℝ),← Real.rpow_add p,
    show 0.500000000009+(1/2-alpha+beta)=1 by norm_num [alpha,beta],Real.rpow_one]
  linarith

theorem Boot.fine {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A M D : Finset G} {j} (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) {P : Finset G} (hp : P.card ≤ 2*budget₁ A.card+1) :
    FineBounds A.card (M ∪ P).card 0 (20*32^j) 1 1000 := by
  have p := s.pos
  obtain ⟨_,eb,bill⟩ := st.limit s
  have a := s.round (a:=0.499999) (by norm_num)
  have m := (a.2.2.up s (show (0.499999:ℝ)+gap ≤ 1/2-alpha+beta by norm_num [gap,alpha,beta])).2
  have h : (P.card:ℝ) ≤ 2*(up A.card 0.499999:ℝ)+1 := by exact_mod_cast hp
  have b : 1 ≤ (A.card:ℝ)^(1/2-alpha+beta) :=
    Real.one_le_rpow s.lt.le (by norm_num [alpha,beta])
  have c : ((M ∪ P).card:ℝ) ≤ (M.card:ℝ)+P.card := by exact_mod_cast card_union_le M P
  refine ⟨by linarith, by push_cast; positivity,?_,?_⟩
  · push_cast
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have l₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)
    have l₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    have one := Real.one_le_rpow s.lt.le (show 0 ≤ beta by norm_num [beta])
    linarith only [l₁,eb,one,mul_le_mul_of_nonneg_left l₂ (Nat.cast_nonneg j : (0:ℝ)≤_)]
  · rw [Nat.cast_one]
    exact Real.one_le_rpow s.lt.le (by norm_num)
variable {n m : ℕ}
theorem deal (s : Scale n) (mle : m ≤ n) :
    Deal m (light n) (split n) (L n) (budget₁ n) (groups n) (budget₂ n) (spare n) (width n) := by
  obtain ⟨pp₁,L₁,_⟩ := s.round (a:=0.499999) (by norm_num)
  obtain ⟨_,L₂,c₂⟩ := s.round (a:=0.0000015) (by norm_num)
  obtain ⟨pp₃,L₃,_⟩ := s.round (a:=0.49999989) (by norm_num)
  obtain ⟨_,L₄,_⟩ := s.round (a:=0.999999) (by norm_num)
  obtain ⟨_,L₅,c₅⟩ := s.round (a:=0.499994) (by norm_num)
  obtain ⟨_,L₆,_⟩ := s.round (a:=0.50001) (by norm_num)
  obtain ⟨_,L₇,_⟩ := s.round (a:=0.9999995) (by norm_num)
  have w := (s.round (a:=0.500000000009) (by norm_num [alpha])).2.2
  have mc : Cost n m 1 := ⟨by positivity,by simpa using (Nat.cast_le (α:=ℝ)).mpr mle⟩
  have two := s.const (by norm_num : (0:ℝ)≤2) (by norm_num)
  have eight := s.const (by norm_num : (0:ℝ)≤8) (by norm_num)
  have prod (x y : ℕ) {u v : ℝ} (b₁ : (n:ℝ)^u ≤ x) (b₂ : (n:ℝ)^v ≤ y) :
      (n:ℝ)^(u+v) ≤ (x:ℝ)*y := by
    rw [Real.rpow_add s.pos]
    exact mul_le_mul b₁ b₂ (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
  have f := ((two.prod c₂ s).sum two s (d:=0.0000016)
    (by norm_num [gap]) (by norm_num [gap])).times 2 s
  have t := c₅.sum (two.prod w s) s (d:=0.50000001)
    (by norm_num [gap]) (by norm_num [gap,alpha])
  refine ⟨pp₁,pp₃,?_,?_,?_,?_⟩
  · have z := mul_le_mul (prod _ _ L₁ L₂) L₃ (Real.rpow_nonneg s.pos.le _)
      (by positivity)
    rw [← Real.rpow_add s.pos] at z
    have h := ((mc.prod eight s).up s
      (b:=0.499999+0.0000015+0.49999989) (by norm_num [gap])).2.trans z
    exact_mod_cast h
  · have a := f.prod ((two.prod c₅ s).prod (two.prod w s) s) s
    have b := (a.up s (b:=0.999999) (by norm_num [gap,alpha])).2.trans L₄
    exact_mod_cast b
  · have a := f.prod (mc.prod (eight.prod (mc.prod t s) s) s) s
    have b := mul_le_mul L₆ (prod _ _ L₇ L₄) (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add s.pos] at b
    have c := lt_of_le_of_lt a.2 ((Real.rpow_lt_rpow_of_exponent_lt s.lt
      (by norm_num [gap])).trans_le b)
    exact_mod_cast c
  · have b := mul_le_mul L₆ (prod _ _ L₇ L₅) (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add s.pos] at b
    have c := lt_of_le_of_lt (mc.prod mc s).2
      ((Real.rpow_lt_rpow_of_exponent_lt s.lt (by norm_num)).trans_le b)
    exact_mod_cast c
open Field
variable {p : ℕ} [Fact p.Prime] {A M D : Finset (ZMod p)} {j : ℕ}

theorem Boot.orders (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    (emptyFrame (ZMod p)).Orders M (32^j) := by
  let H := 20*32^j
  have b : FineBounds A.card M.card 0 H 1 1000 :=
    by simpa [H] using st.fine s (P:=∅) (by simp)
  let F : Frame (ZMod p) := ⟨M,∅,H,1,by unfold H; positivity,by decide⟩
  have allow : Allowance A.card F.B.card F.S.card F.b F.s 1000 := by
    have e := standard_bounds (by norm_num) s.big b
    have pos : 1 ≤ H := by change 0 < 20*(32:ℕ)^j; positivity
    simpa [F, max_eq_left pos, max_eq_left (by norm_num : (1:ℝ) ≤ 1000)] using e
  obtain ⟨t,sm⟩ := Extend.order s ((s.const (by norm_num : (0:ℝ) ≤ 1000+200) (by norm_num)).2)
    allow (r:=1) (by decide) (by exact Nat.one_le_pow _ _ (by decide))
    (M:=∅) (by simp) large
  refine ⟨t,fun z hz => sm z ⟨z,0,?_,Word.empty,by simp⟩⟩
  change Word M (20*32^j*1) z
  exact (plain hz).raise (by omega)

theorem Boot.finished (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) (nus : NoUniqueSums A)
    {B C R : Finset (ZMod p)}
    (b : B.card ≤ 2*budget₁ A.card+1)
    (hc : C.card ≤ 2*budget₂ A.card) (hr : R.card ≤ U A.card+2*spare A.card)
    (covers : ∀ z ∈ A, (emptyFrame (ZMod p)).Given C (M ∪ B) (20*32^j) z ∨
      ∃ x ∈ R, (emptyFrame (ZMod p)).Cheap (M ∪ B) (20*32^j) (z-x)) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  have rep : PartialRepresentation A C R (M ∪ B) ∅ (20*32^j) 1 := by
    intro z hz
    rcases covers z hz with ⟨u,hu,v,hv,h⟩|⟨x,hx,h⟩
    · exact Or.inl ⟨_,hu,_,hv,_,0,plain h,Word.empty,by abel⟩
    · exact Or.inr ⟨_,hx,_,0,plain h,Word.empty,by abel⟩
  have cond : max (1000:ℝ) 1 + 200 ≤ (A.card:ℝ)^gap :=
    (s.const (by norm_num) (by norm_num)).2
  exact extension_large s (by norm_num) cond nus
    ((Nat.cast_le.mpr hc).trans (ext_size s).1)
    ((Nat.cast_le.mpr hr).trans (ext_size s).2)
    (st.fine s b) rep

structure Residual (A : Finset (ZMod p)) where
  T : Table (ZMod p)
  sorted : ∀ i ∈ T.D, ∀ j ∈ T.D, canon (T.f i j)=T.f i j
  M : Finset (ZMod p)
  N : Finset (ZMod p)
  I : Finset (ZMod p)
  j : ℕ
  boot : Boot A M T.D (U A.card) (L A.card) j
  size : U A.card < T.D.card
  sat : Saturated (emptyFrame (ZMod p)) M T.D N (32^j) (L A.card)
  valid : Accurate T (emptyFrame (ZMod p)) M (8*32^j)
  keep : I = T.D \ touched (emptyFrame (ZMod p)) M T.D N (32^j)
  loss : (touched (emptyFrame (ZMod p)) M T.D N (32^j)).card < U A.card
  no : ¬T.ChartWitness (emptyFrame (ZMod p)) M I (32^j) (light A.card) (split A.card)

/-- Start with the whole NUS set. If its logarithm violates the fixed
bound, only the non-conflict table can survive. -/
theorem residual (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) : Nonempty (Residual A) := by
  classical
  obtain ⟨M,D,j,st,best⟩ := maximal_stage A (U A.card) (L A.card) (u_bounds s).1
  by_cases small : D.card ≤ U A.card
  · exfalso
    apply large.not_ge
    apply st.finished s nus (B:=∅) (C:=∅) (R:=D) (by simp) (by simp) (by omega)
    intro z hz
    obtain ⟨x,hx,e⟩ := st.st.cover _ hz
    exact Or.inr ⟨x,hx,e.incl subset_union_left (by omega)⟩
  obtain ⟨T,eq,sorted,valid⟩ := prepare nus st.st (st.orders s large)
  subst D
  obtain ⟨N,sat⟩ := saturate (emptyFrame (ZMod p)) M T.D (32^j) (L A.card)
  have loss := best N sat
  let I := T.D \ touched (emptyFrame (ZMod p)) M T.D N (32^j)
  refine ⟨⟨T,sorted,M,N,I,j,st,lt_of_not_ge small,sat,valid,rfl,loss,?_⟩⟩
  intro w
  obtain ⟨B,C,R,b,c,a,old⟩ := chart_reduction nus st.st valid sat rfl w (deal s (st.limit s).1)
  exact large.not_ge (st.finished s nus b c (le_trans a (Nat.add_le_add_right loss.le _)) old)
#print axioms Green27.Sparse.Tab.Strict.residual
end
end Green27.Sparse.Tab.Strict
end

/- ExactEstimates -/
section
namespace Green27.Sparse.Tab.Strict
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
def rectExp : ℝ := 1.499999989
def entryExp : ℝ := 0.5000000000091
theorem upperL (s : Scale n) : Cost n (L n) (0.500000000009+gap) :=
  (s.round (a:=0.500000000009) (by norm_num [alpha])).2.2
theorem lowL (s : Scale n) : Cost n (light n) (0.49999989+gap) :=
  (s.round (a:=0.49999989) (by norm_num)).2.2
theorem arithmetic {m x y : ℕ} (s : Scale n) (hm : m ≤ n)
    (hx : Cost n x cutExp) (hy : Cost n y cutExp) :
    Cost n ((x*y*light n + m*((r₀ n*2)*(2+light n)) +
       L n*((x+y)/q₀ n)*(2*x) : ℕ) : ℝ) rectExp := by
  have pos := (s.round (a:=0.00000003) (by norm_num)).1
  have low := (s.round (a:=0.00000003) (by norm_num)).2.1
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have m' : Cost n m 1 := ⟨Nat.cast_nonneg _,by simpa using (Nat.cast_le (α:=ℝ)).mpr hm⟩
  have r : Cost n (r₀ n) (0.00000007+gap) :=
    (s.round (a:=0.00000007) (by norm_num)).2.2
  have uv := (hx.prod hy s).prod (lowL s) s
  have sum := two.sum (lowL s) s (d:=0.499999901) (by norm_num [gap]) (by norm_num [gap])
  have mpart := m'.prod ((r.prod two s).prod sum s) s
  have div : (↑((x+y)/q₀ n:ℕ):ℝ) ≤ ((x:ℝ)+y)/(q₀ n:ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0<q₀ n from pos))]
    exact_mod_cast Nat.div_mul_le_self (x+y) (q₀ n)
  have u := (hx.sum hy s (d:=cutExp+gap) le_rfl le_rfl).over s low
  have part := ((upperL s).prod (u.smaller (Nat.cast_nonneg _) div) s).prod (two.prod hx s) s
  have first := uv.sum mpart s (d:=1.49999998)
    (by norm_num [gap,cutExp]) (by norm_num [gap])
  have all := first.sum part s (d:=rectExp) (by norm_num [gap,rectExp])
    (by norm_num [gap,rectExp,cutExp,alpha])
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact all

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
namespace Residual
variable (w : Residual A)

def rows := w.T.pool w.I (light A.card)
theorem incl : w.I ⊆ w.T.D := by rw [w.keep]; exact sdiff_subset
theorem bounds (s : Scale A.card) :
    (A.card:ℝ)^((1:ℝ)-2*beta) ≤ w.T.D.card ∧ w.T.D.card ≤ A.card :=
  ⟨(inv_size s).trans (Nat.cast_le.mpr w.size.le),(w.boot.limit s).1⟩

theorem entry (s : Scale A.card) {i} (hi : i ∈ w.I) (u) :
    Cost A.card (w.T.col w.I i u).card entryExp := by
  have limit : (w.T.col w.I i u).card ≤ 2 * L A.card := by
    rw [w.keep] at hi ⊢
    exact w.T.cap_col w.valid w.sat w.boot.st.pos i hi u
  have h := ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (upperL s) s).up s
    (b:=entryExp) (by norm_num [gap,alpha,entryExp])
  exact h.smaller (Nat.cast_nonneg _) (by exact_mod_cast limit)

theorem rectangle (s : Scale A.card) (Y W : Finset (ZMod p))
    (hy : Cost A.card Y.card cutExp) (hw : Cost A.card W.card cutExp) :
    Cost A.card (↑(∑ i ∈ Y, ∑ u ∈ W, (w.T.linkSet w.I (light A.card) i u).card):ℝ)
      rectExp := by
  have q := s.round (a:=0.00000003) (by norm_num)
  have k := s.round (a:=0.00000007) (by norm_num)
  have room : (w.T.D.card:ℝ)*q₀ A.card <
      Real.exp ((r₀ A.card:ℝ)/(q₀ A.card:ℝ)^2) :=
    Extend.room_gen s (Nat.cast_le.mpr (w.bounds s).2) q.1 q.2.2 (by norm_num [gap]) k.2.1
      (by norm_num [gap])
  have h := Table.cut (l:=light A.card) w.valid w.keep w.sat w.boot.st.pos Y W q.1 room
  exact (arithmetic s (w.bounds s).2 hy hw).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr h)

end Residual

open Field
namespace Residual
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def height := 20 * 32^w.j

theorem htpos : 0 < w.height := by unfold height; positivity

/-- The only required approximation on the good roots is at fixed precision.
All auxiliary marks may be fixed after the bad-root set is chosen. -/
theorem close (s : Scale A.card) (nus : NoUniqueSums A)
    (G : Finset (ZMod p)) (bad : Cost A.card (w.T.D \ G).card badExp)
    (tests : ∀ N : Finset (ZMod p), N.card ≤ fee A.card →
      ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) ∧
       t.Small G (1/32) ∧ t.Small N (1/(bins A.card:ℝ))) : False := by
  let τ : ℝ := 1/(bins A.card:ℝ)
  let R : Regime (ZMod p) :=
    ⟨fun t => t.Bounded ∧ t.Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) ∧
       t.Small G (1/32),fun _ a => a.1,τ,by unfold τ; positivity⟩
  have prec {z} (h : (emptyFrame (ZMod p)).Cheap w.M (32^w.j) z) :
      R.Fine ∅ τ z := by
    intro t ok _
    exact t.word ok.1 w.htpos (by have := bins_pos s; omega) ok.2.1
      ((plain h).raise (by unfold height; omega))
  let D := w.T.D \ G
  have state : R.State A ∅ D D τ := by
    refine ⟨Subset.rfl,?_,?_,fun _ hd hn => (hn hd).elim,le_rfl⟩
    · intro z hz
      obtain ⟨i,hi,e⟩ := w.boot.st.cover z hz
      by_cases g : i ∈ G
      · left
        intro t ok sm
        have u := t.tri ok.1 (z-i) i
        rw [sub_add_cancel] at u
        exact u.trans (by linarith only [prec e t ok sm,ok.2.2 i g,
          show τ ≤ 1/32 from (tau_radius s).2])
      exact Or.inr ⟨i,mem_sdiff.mpr ⟨hi,g⟩,prec e⟩
    intro d hd
    obtain ⟨z,hz,e⟩ := w.boot.st.supports _ (mem_sdiff.mp hd).1
    exact ⟨z,hz,prec e⟩
  obtain ⟨pos,_,bd⟩ := side_bounds s
  obtain ⟨cap,lim⟩ := bd _ bad
  refine state.finish nus pos (rounds A.card) cap lim (tau_radius s).1 ?_
  intro N b
  obtain ⟨t,std,a,c,d⟩ := tests N (by simpa [fee] using b)
  exact ⟨t,⟨std,a,c⟩,d⟩

end Residual
namespace Residual
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

theorem fee_bound (s : Scale A.card) {N : Finset (ZMod p)}
    (b : N.card ≤ fee A.card) :
    (w.M.card:ℝ)*Real.log (↑(w.height*bins A.card:ℕ):ℝ) +
      (N.card:ℝ)*Real.log (bins A.card) ≤ 2*Real.sqrt A.card := by
  have c := s.const (by norm_num : (0:ℝ) ≤ 1000) (by norm_num)
  have a : FineBounds A.card w.M.card 0 w.height 1 1000 :=
    by simpa [height] using w.boot.fine s (P:=∅) (by simp)
  have x := (c.prod (s.npow (1/2-alpha+beta)) s).smaller (Nat.cast_nonneg _) a.1
  have l := (c.prod (s.npow beta) s).smaller
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ w.height from w.htpos)))
    ((Real.log_le_iff_le_exp (by exact_mod_cast w.htpos)).mpr a.2.2.1)
  have y := (side_bounds s).2.1.smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr b)
  have d := log_d_cost s
  have z := l.sum d s (d:=beta+2*gap) (by norm_num [beta,gap]) (by norm_num [beta,gap])
  have u := ((x.prod z s).up s (b:=1/2) (by norm_num [gap,beta,alpha])).2
  have v := ((y.prod d s).up s (b:=1/2) (by norm_num [gap,xi])).2
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast w.htpos.ne')
    (by exact_mod_cast (show bins A.card ≠ 0 by have := bins_pos s; omega)),
    Real.sqrt_eq_rpow]
  linarith only [u,v]

/-- If all roots are exceptional, no decoding or tree estimate is needed. -/
theorem many (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    (A.card:ℝ)^(1-beta/2) < w.T.D.card := by
  by_contra! h
  have b : Cost A.card w.T.D.card (1-beta/2) := ⟨by positivity,h⟩
  apply w.close s nus ∅ (by simpa using b.up s (b:=badExp) (by norm_num [beta,badExp]))
  intro N hn
  have hd := bins_pos s
  have hp := w.htpos
  have room := w.fee_bound s hn
  obtain ⟨t,std,sm,sn,_,_⟩ := Field.price w.M N ∅ ∅
    (a:=w.height*bins A.card) (by nlinarith) hd
    (show 2 ≤ 2 by decide) (show 2 ≤ 2 by decide) (by
      simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      refine room.trans_lt (lt_of_le_of_lt ?_ large)
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)]) (Real.sqrt_nonneg _))
  exact ⟨t,std,sm,fun _ hz => (notMem_empty _ hz).elim,sn⟩
abbrev massN := w.T.D.card
theorem size_pos : 0 < w.massN := lt_of_le_of_lt (Nat.zero_le _) w.size
def misses := ((w.T.D ×ˢ w.T.D) \ w.rows).card

/-- Retain the exact factor m when normalizing the number of missing rows. -/
theorem missing_sum (s : Scale A.card) :
    (w.misses:ℝ)/w.massN ≤ 30*(A.card:ℝ)^(1-beta) := by
  have h := w.T.pool_loss w.valid w.incl w.no
  have loss : (w.T.D \ w.I).card ≤ U A.card := by
    rw [w.keep]
    refine (card_le_card ?_).trans w.loss.le
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  have u : Cost A.card (w.T.D \ w.I).card (1-beta) := by
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr loss).trans ?_⟩
    linarith [(u_bounds s).2.2,Real.rpow_nonneg s.pos.le (1-beta)]
  have v : Cost A.card (split A.card) (0.999999+gap) :=
    (s.round (a:=0.999999) (by norm_num)).2.2
  have a := (v.up s (b:=1-beta) (by norm_num [beta,gap])).2
  have b := Real.one_le_rpow s.lt.le (show 0 ≤ 1-beta by norm_num [beta])
  rw [div_le_iff₀ (by exact_mod_cast w.size_pos)]
  have k : w.misses ≤ 10*((w.T.D \ w.I).card+1+split A.card)*w.massN := by
    exact h.trans (by unfold massN;apply le_of_eq;ring)
  refine (Nat.cast_le.mpr k).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [u.2,a,b]) (Nat.cast_nonneg _)
end Residual

namespace Residual
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

abbrev hot := w.T.hot w.I (light A.card)

/-- With no heavy incidence either matching works. Always continuing to
an output makes the partner negative and the other leaf positive. -/
def orient (i j : ZMod p) :=
  let t := w.T.f i j
  if w.hot i t.2 ∨ w.hot j t.1 then t.swap else t
def next (i j : ZMod p) := (w.orient i j).1
def leaf (i j : ZMod p) := (w.orient i j).2

theorem oriented (i j : ZMod p) : w.T.row i j (w.next i j) (w.leaf i j) := by
  unfold next leaf orient
  dsimp only
  split
  · exact Or.inr (Prod.eta _).symm
  exact Or.inl (Prod.eta _).symm

variable {i j : ZMod p}
theorem off (h : (i,j) ∈ w.rows) : ¬w.hot i (w.leaf i j) ∧ ¬w.hot j (w.next i j) := by
  have r : w.T.row i j (w.T.f i j).1 (w.T.f i j).2 := Or.inl (Prod.eta _).symm
  have k := Table.pool_rev h
  unfold next leaf orient
  dsimp only
  split
  · rename_i or
    change ¬w.hot i (w.T.f i j).1 ∧ ¬w.hot j (w.T.f i j).2
    rcases or with a|a
    · exact ⟨fun b => Table.no_double_out h r b a,fun b => Table.no_double_in h r.flip a b⟩
    exact ⟨fun b => Table.no_double_in h r b a,fun b => Table.no_double_out k r.rev a b⟩
  · rename_i n
    exact not_or.mp n

theorem labels (h : (i,j) ∈ w.rows) :
    i ∈ w.T.D ∧ j ∈ w.T.D ∧ w.next i j ∈ w.T.D ∧ w.leaf i j ∈ w.T.D := by
  obtain ⟨a,b,_⟩ := Table.members h
  exact ⟨w.incl a,w.incl b,(w.oriented i j).out (w.incl a) (w.incl b)⟩

theorem distinct (h : (i,j) ∈ w.rows) :
    j ≠ w.next i j ∧ j ≠ w.leaf i j ∧ w.next i j ≠ w.leaf i j := by
  have e := w.oriented i j
  refine ⟨Table.all_distinct w.valid w.keep h e.flip,Table.all_distinct w.valid w.keep h e,?_⟩
  have t := (Table.members h).2.2.2.2.2
  rcases e with a|a <;> rw [a] at t
  · exact t
  exact Ne.symm t

def err (i j : ZMod p) := i+j-(w.next i j+w.leaf i j)

theorem error (h : (i,j) ∈ w.rows) : Word w.M w.height (w.err i j) := by
  obtain ⟨a,b,_⟩ := w.labels h
  exact (plain ((w.oriented i j).cost w.valid a b)).raise (by unfold height; omega)

open Observe Field
def binN := w.height * bins A.card
def fine (h : ZMod p) := ∀ u ∈ w.M, |phase h u| ≤ 1/(w.binN:ℝ)

theorem bins_ok (s : Scale A.card) : 2 ≤ w.binN :=
  (bins_pos s).trans (Nat.le_mul_of_pos_left _ w.htpos)

def labelsCode (s : Scale A.card) (N : Finset (ZMod p)) (x : ZMod p) :=
  (bin w.M w.binN (by have := w.bins_ok s; omega) x,
   bin N (bins A.card) (by have := bins_pos s; omega) x)
theorem base_fine (s : Scale A.card) {N x y} (e : w.labelsCode s N x=w.labelsCode s N y) :
    w.fine (x-y) := by
  by_cases ne : x=y
  · intro z _
    simp only [ne,sub_self,phase,zero_mul,ZMod.valMinAbs_zero,Int.cast_zero,zero_div,abs_zero]
    positivity
  exact Field.same (w.bins_ok s) ne (congrArg Prod.fst e)

end Residual
#print axioms Green27.Sparse.Tab.Strict.Residual.missing_sum
#print axioms Green27.Sparse.Tab.Strict.Residual.rectangle
#print axioms Green27.Sparse.Tab.Strict.Residual.many
end
end Green27.Sparse.Tab.Strict
end

/- ExactRows -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
def labels := w.rows.filter fun e => e.1.val < e.2.val
theorem kept (e : labels w) : e.val ∈ w.rows := (mem_filter.mp e.property).1
theorem ordered (e : labels w) : e.val.1.val < e.val.2.val := (mem_filter.mp e.property).2
def rows : Rows w.T.D (labels w) where
  l e := ⟨_,(w.labels (kept w e)).1⟩
  r e := ⟨_,(w.labels (kept w e)).2.1⟩
  u e := ⟨_,(w.labels (kept w e)).2.2.1⟩
  v e := ⟨_,(w.labels (kept w e)).2.2.2⟩
  heavy _ i z := w.hot i.val z.val
  four := by
    intro e
    let i := e.val.1
    let j := e.val.2
    have h : (i,j) ∈ w.rows := kept _ e
    have k := w.oriented i j
    have r := Table.pool_rev h
    obtain ⟨a,b,c⟩ := w.distinct h
    exact ⟨fun t => (Table.members h).2.2.1 (congrArg Subtype.val t),
      fun t => Table.all_distinct w.valid w.keep r k.rev.flip (congrArg Subtype.val t),
      fun t => Table.all_distinct w.valid w.keep r k.rev (congrArg Subtype.val t),
      fun t => a (congrArg Subtype.val t),fun t => b (congrArg Subtype.val t),
      fun t => c (congrArg Subtype.val t)⟩
  unique := by
    intro e j t
    rcases t with ⟨a,b⟩|⟨a,b⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val a) (congrArg Subtype.val b))
    have x : e.val.1=j.val.2 := congrArg Subtype.val a
    have y : e.val.2=j.val.1 := congrArg Subtype.val b
    have z := ordered w e
    rw [x,y] at z
    exact (lt_asymm z (ordered w j)).elim
  matching := fun e _ => w.off (kept w e)

theorem output (x z : w.T.D) : number ((rows w).output x z) ≤ 8 := by
  rw [card_count]
  have m := w.T.out_cap x.val z.val
  norm_cast
  refine le_trans ?_ m
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
  intro e he
  obtain ⟨a,b,n⟩ := (mem_filter.mp he).2
  have r := w.oriented e.val.1 e.val.2
  have k := w.labels (kept w e)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨k.1,k.2.1⟩,?_⟩
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact (n rfl).elim
  · exact r
  · exact r.flip
  exact (n rfl).elim

def other (x : w.T.D) (e : labels w) := ((rows w).partner x e).val

theorem source {x : w.T.D} {e : labels w} (a : (rows w).src e x) :
    (x.val,other w x e) ∈ w.rows ∧ w.T.row x.val (other w x e) ((rows w).u e).val ((rows w).v e).val := by
  have n := ((rows w).four e).1
  have q := w.oriented e.val.1 e.val.2
  rcases a with rfl|rfl
  · simp only [other,Rows.partner,if_pos rfl]
    exact ⟨kept w e,q⟩
  simp only [other,Rows.partner,if_neg n.symm]
  exact ⟨Table.pool_rev (kept w e),q.rev⟩

theorem cross_bound (x z : w.T.D) :
    number ((rows w).cross x z) ≤
      ((w.T.linkSet w.I (Strict.light A.card) x.val z.val).card:ℝ) := by
  rw [card_count,Nat.cast_le]
  apply card_le_card_of_injOn (other w x)
  · intro e he
    obtain ⟨a,b⟩ := (mem_filter.mp he).2
    obtain ⟨m,r⟩ := source w a
    refine mem_filter.mpr ⟨(w.labels m).2.1,m,?_⟩
    rcases b with rfl|rfl
    · exact r.mem
    exact r.flip.mem
  intro e he j hj h
  have a := (mem_filter.mp he).2.1
  have b := (mem_filter.mp hj).2.1
  have u : (rows w).partner x e = (rows w).partner x j := Subtype.ext h
  apply (rows w).unique
  have k := ((rows w).four e).1
  have v := ((rows w).four j).1
  unfold Rows.partner at u
  unfold Rows.src at a b
  grind
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.output
#print axioms Green27.Repair.Rectangle.Exact.cross_bound

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
theorem cross_col (x z : w.T.D) :
    number ((rows w).cross x z) ≤ ((w.T.col w.I x.val z.val).card:ℝ) := by
  refine (cross_bound w x z).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro j hj
  obtain ⟨_,k,t⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(Table.members k).2.1,t⟩

theorem cross_size (s : Scale A.card) (x z : w.T.D) :
    number ((rows w).cross x z) ≤ (A.card:ℝ)^Strict.entryExp := by
  by_cases k : x.val ∈ w.I
  · exact (cross_col w _ _).trans (w.entry s k _).2
  have a : w.T.linkSet w.I (Strict.light A.card) x.val z.val=∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => k (Table.members (mem_filter.mp h).2.1).1
  refine (cross_bound w x z).trans ?_
  rw [a,card_empty,Nat.cast_zero];positivity

theorem rare (s : Scale A.card) (x z : w.T.D) :
    number ((rows w).light x z) ≤ (A.card:ℝ)^(0.49999989+gap) := by
  by_cases q : w.hot x.val z.val
  · have a : univ.filter ((rows w).light x z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ h => (mem_filter.mp h).2.2 q)
    rw [card_count,a,card_empty,Nat.cast_zero]
    positivity
  refine (count_mono (fun _ h => h.1 : ∀ e, (rows w).light x z e →
    (rows w).cross x z e)).trans ((cross_col w x z).trans ?_)
  exact (Nat.cast_le.mpr (le_of_not_ge q)).trans (Strict.lowL s).2

theorem rect (s : Scale A.card) (Y W : Finset w.T.D)
    (hy : (Y.card:ℝ) ≤ nV w.T.D ^ cutExp) (hw : (W.card:ℝ) ≤ nV w.T.D ^ cutExp) :
    (rows w).records Y W ≤ (A.card:ℝ)^Strict.rectExp := by
  have b : nV w.T.D ≤ A.card := by rw [nV,Fintype.card_coe];exact_mod_cast (w.bounds s).2
  have t (X : Finset w.T.D) (x : (X.card:ℝ) ≤ nV w.T.D ^ cutExp) :
      Cost A.card (X.image Subtype.val).card cutExp :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr card_image_le).trans (x.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) b (by norm_num [cutExp])))⟩
  have h := (w.rectangle s _ _ (t Y hy) (t W hw)).2
  simp only [sum_image (Subtype.val_injective.injOn),Nat.cast_sum] at h
  exact le_trans (sum_le_sum (s:=Y) fun x _ => sum_le_sum (s:=W)
    fun z _ => cross_bound w x z) h

theorem represented {x z : ZMod p} (h : (x,z) ∈ w.rows) :
    ∃ e : labels w, (e.val.1=x ∧ e.val.2=z) ∨ (e.val.1=z ∧ e.val.2=x) := by
  have n := (ZMod.val_injective p).ne (Table.members h).2.2.1
  rcases lt_or_gt_of_ne n with e|e
  · exact ⟨⟨(x,z),mem_filter.mpr ⟨h,e⟩⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨(z,x),mem_filter.mpr ⟨Table.pool_rev h,e⟩⟩,.inr ⟨rfl,rfl⟩⟩

theorem missing : (rows w).missing ≤ (w.misses:ℝ) := by
  let U := w.T.D
  let F (x : ZMod p) := w.rows.filter fun b => b.1=x
  have t (x : U) : (↑(F x.val).card:ℝ) ≤ number (fun e => (rows w).src e x) := by
    rw [card_count,Nat.cast_le]
    let J := univ.filter fun e => (rows w).src e x
    have b : F x.val ⊆ J.image (fun j => (x.val,other w x j)) := by
      rintro ⟨a,z⟩ m
      obtain ⟨h,e⟩ := mem_filter.mp m
      change a=x.val at e
      subst a
      obtain ⟨j,q⟩ := represented w h
      have r : (rows w).l j ≠ (rows w).r j := ((rows w).four j).1
      rcases q with ⟨l,y⟩|⟨l,y⟩
      · have g : x=(rows w).l j := Subtype.ext l.symm
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inl g⟩,
          Prod.ext rfl (by simp only [other,Rows.partner,if_pos g];exact y)⟩
      have g : x=(rows w).r j := Subtype.ext y.symm
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inr g⟩,
        Prod.ext rfl (by simp only [other,Rows.partner,if_neg (show x≠(rows w).l j by exact g ▸ r.symm)];exact l)⟩
    exact (card_le_card b).trans card_image_le
  have f : ∑ x : U, (F x.val).card = w.rows.card := by
    rw [← sum_subtype U (fun _ => Iff.rfl) (fun x => (F x).card)]
    unfold F
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun b hb => (w.labels hb).1)]
  have sub : w.rows ⊆ U ×ˢ U := fun _ h =>
    mem_product.mpr ⟨(w.labels h).1,(w.labels h).2.1⟩
  have c := card_sdiff_add_card_eq_card sub
  rw [card_product] at c
  have g : (w.misses:ℝ)+w.rows.card = U.card*(U.card:ℝ) := by exact_mod_cast c
  have k := sum_le_sum (s:=univ) fun j _ => t j
  rw [← Nat.cast_sum,f] at k
  rw [Rows.missing,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,nV,Fintype.card_coe]
  exact sub_le_iff_le_add.mpr (g.ge.trans (add_le_add le_rfl k))
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.rect
#print axioms Green27.Repair.Rectangle.Exact.missing

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
theorem output_two (x z : w.T.D) : number ((rows w).output x z) ≤ 2 := by
  let S := univ.filter ((rows w).output x z)
  let y := canon (x.val,z.val)
  let T := (w.T.D ×ˢ w.T.D).filter fun a => w.T.f a.1 a.2 = (y.1,y.2)
  have capacity : T.card ≤ 4 := w.T.capacity _ _
  have mem (e) (h : e ∈ S) : e.val ∈ T ∧ e.val.swap ∈ T := by
    have q := w.labels (kept w e)
    have k : w.T.row e.val.1 e.val.2 x.val z.val := by
      obtain ⟨a,b,n⟩ := (mem_filter.mp h).2
      have v := w.oriented e.val.1 e.val.2
      rcases a with rfl|rfl <;> rcases b with rfl|rfl
      · exact (n rfl).elim
      · exact v
      · exact v.flip
      exact (n rfl).elim
    have p : w.T.f e.val.1 e.val.2 = y := by
      rw [← w.sorted _ q.1 _ q.2.1]
      rcases k with k|k
      · rw [k]
      rw [k];exact canon_swap _ _
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q.1,q.2.1⟩,p⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨q.2.1,q.1⟩,(w.T.sym _ _).trans p⟩⟩
  let f (e : labels w) := e.val.swap
  have inj : Function.Injective f := fun _ _ a => Subtype.ext (Prod.swap_injective a)
  have dis : Disjoint (S.image Subtype.val) (S.image f) := by
    rw [disjoint_left]
    intro a h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp k
    have m := ordered w i
    rw [← e] at m
    exact lt_asymm (ordered w j) m
  have sub : S.image Subtype.val ∪ S.image f ⊆ T := by
    intro a h
    rcases mem_union.mp h with l|l <;> obtain ⟨e,he,rfl⟩ := mem_image.mp l
    · exact (mem e he).1
    exact (mem e he).2
  have c := (card_le_card sub).trans capacity
  rw [card_union_of_disjoint dis,card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ inj] at c
  rw [card_count]
  exact_mod_cast (by omega : S.card ≤ 2)
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.output_two
end

/- ExactBounds -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
def params : Data :=
  ⟨2,0.00000000001,0.0000001,0.00000001,0.000000001,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def μ : ℝ := beta/2
theorem μp : 0 < μ := by norm_num [μ,beta]
def plan := params.chosen μ μp

theorem convert_power {x y n m : ℝ} (p : 1 ≤ n)
    (l : n^(1-beta/2) ≤ m) (q : 0 ≤ y) (z : x ≤ (1-beta/2)*y) :
    n^x ≤ m^y := by
  have v : 0 < n := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le p z).trans ?_
  rw [Real.rpow_mul v.le]
  exact Real.rpow_le_rpow (by positivity) l q

theorem sz : nV w.T.D = (w.T.D.card:ℝ) := by rw [nV,Fintype.card_coe]
theorem upper (s : Scale A.card) : nV w.T.D ≤ (A.card:ℝ) := by
  rw [sz];exact_mod_cast (w.bounds s).2
theorem positive : 0 < nV w.T.D := by rw [sz];exact_mod_cast w.size_pos

structure TableBounds (T : Rows V E) : Prop where
  loss : T.missing ≤ 30*nV V^(2-beta/2)
  out : ∀ x z, number (T.output x z) ≤ 2
  crossing : ∀ x z, number (T.cross x z) ≤ nV V^(1/2+alpha)
  light : ∀ x z, number (T.light x z) ≤ nV V^(1/2-(0.0000001:ℝ))
  rect : ∀ Y W : Finset V, (Y.card:ℝ) ≤ nV V^(1/2+(0.000000001:ℝ)) →
    (W.card:ℝ) ≤ nV V^(1/2+(0.000000001:ℝ)) →
      T.records Y W < nV V^(3/2-(0.00000001:ℝ))

theorem data (s : Scale A.card) (l : (A.card:ℝ)^(1-beta/2) ≤ nV w.T.D) :
    TableBounds (rows w) := by
  have np : 1 ≤ (A.card:ℝ) := by exact_mod_cast (Nat.le_of_succ_le s.big)
  refine ⟨?_,output_two w,?_,?_,?_⟩
  · have t := (w.missing_sum s).trans (mul_le_mul_of_nonneg_left (convert_power np l
      (by norm_num [beta] : 0 ≤ 1-beta/2) (by norm_num [beta])) (by norm_num))
    rw [show 2-beta/2=1-beta/2+1 by ring,Real.rpow_add_one (positive w).ne',← mul_assoc]
    rw [sz] at t ⊢
    exact (missing w).trans ((div_le_iff₀ (by exact_mod_cast w.size_pos)).mp t)
  · intro x z
    exact (cross_size w s x z).trans (convert_power np l
      (by norm_num [alpha]) (by norm_num [alpha,beta,Strict.entryExp]))
  · intro x z
    exact (rare w s x z).trans (convert_power np l
      (by norm_num) (by norm_num [gap,beta]))
  intro Y W u v
  rw [show 1/2+(0.000000001:ℝ)=cutExp by norm_num [cutExp]] at u v
  refine lt_of_le_of_lt (rect w s Y W u v) ?_
  refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt
    (by norm_num [Strict.rectExp] : Strict.rectExp < 1.4999999895)) ?_
  exact convert_power np l (by norm_num) (by norm_num [beta])

theorem bounds {T : Rows V E} (h : TableBounds T) : T.Bounds params := by
  have e (x : ℝ) : nV V^x ≤ 2*nV V^x :=
    le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  refine ⟨h.out,?_,?_,?_⟩
  · intro i j
    have b : params.α=alpha := by norm_num [params,alpha]
    rw [b];exact (h.crossing _ _).trans (e _)
  · exact fun i j => (h.light _ _).trans (e _)
  exact fun Y W a b => (h.rect Y W a b).le.trans (e _)

def good := (rows w).sys.roots plan.r (plan.L w.T.D)
def reps : Finset (ZMod p) := (good w).image Subtype.val

theorem bad_reps (s : Scale A.card) (big : lossCost plan 30 μ ≤ (A.card:ℝ)^gap)
    (f : ((univ \ good w).card:ℝ) ≤ lossCost plan 30 μ*nV w.T.D^(1-μ/2)) :
    Cost A.card (w.T.D \ reps w).card badExp := by
  have v : w.T.D \ reps w ⊆ (univ \ good w).image Subtype.val := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_image.mpr ⟨⟨i,a⟩,mem_sdiff.mpr ⟨mem_univ _,fun h =>
      b (mem_image_of_mem _ h)⟩,rfl⟩
  have z : 0 ≤ lossCost plan 30 μ := by
    have b := plan.bp;have p := plan.pos;have q := μp
    unfold lossCost;positivity
  have k : Cost A.card (nV w.T.D^(1-μ/2)) (1-μ/2) :=
    ⟨Real.rpow_nonneg (positive w).le _,Real.rpow_le_rpow (positive w).le (upper w s) (by norm_num [μ,beta])⟩
  have c : Cost A.card (lossCost plan 30 μ) gap := ⟨z,big⟩
  exact ((c.prod k s).up s (b:=badExp) (by norm_num [μ,beta,gap,badExp])).smaller
    (Nat.cast_nonneg _) ((Nat.cast_le.mpr ((card_le_card v).trans card_image_le)).trans f)
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.data
#print axioms Green27.Repair.Rectangle.Exact.bad_reps
end

/- ExactEnd -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
def offsets : Marks p := ⟨w.M,∅,w.height,0⟩
def error (e : labels w) := w.err e.val.1 e.val.2
theorem accurate : (rows w).Accurate Subtype.val (error w) (offsets w) := by
  intro e
  refine ⟨⟨_,0,w.error (kept w e),⟨fun _ => 0,by simp,by simp⟩,by rw [add_zero];rfl⟩,?_⟩
  change e.val.1+e.val.2=w.next e.val.1 e.val.2+w.leaf e.val.1 e.val.2+w.err e.val.1 e.val.2
  rw [Strict.Residual.err,add_sub_cancel]

theorem fine_error (s : Scale A.card) {N x y}
    (h : w.labelsCode s N x=w.labelsCode s N y)
    (z : ZMod p) (m : (offsets w).contains z) :
    8*|phase (x-y) z| ≤ 1/(A.card:ℝ) := by
  by_cases ne : x=y
  · simp [ne,phase]
  obtain ⟨u,v,b,c,rfl⟩ := m
  have vu : v=0 := by
    change Word ∅ 0 v at c
    obtain ⟨f,_,e⟩ := c
    simpa using e.symm
  rw [vu,add_zero]
  have small : (turn _ (sub_ne_zero.mpr ne)).Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) :=
    w.base_fine s h
  have k : |phase (x-y) u| ≤ 1/(bins A.card:ℝ) :=
    (turn _ _).word (bounded _ _) w.htpos (by have := bins_pos s;omega) small b
  refine (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  have r : 8*A.card ≤ bins A.card :=
    le_trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 10000))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have bp : 0 < (bins A.card:ℝ) := by
    exact_mod_cast (show 0 < bins A.card by have := bins_pos s;omega)
  rw [← mul_div_assoc,div_le_div_iff₀ bp s.pos,mul_one,one_mul]
  exact_mod_cast r

def Test (N : Finset (ZMod p)) :=
  ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(w.binN:ℝ)) ∧
    t.Small (reps w) (1/32) ∧ t.Small N (1/(bins A.card:ℝ))

theorem cap (s : Scale A.card) {C : ℝ} (pack : (rows w).Packs plan C)
    (sl : scale plan (nV w.T.D) ≤ 1/32) (N : Finset (ZMod p)) (no : ¬Test w N)
    (y : ZMod p) :
    ((univ.filter fun x => w.labelsCode s N x = w.labelsCode s N y).card:ℝ)
        ≤ Real.exp (C*Real.sqrt (nV w.T.D)) := by
  let B := univ.filter fun x => w.labelsCode s N x = w.labelsCode s N y
  let f (x : ZMod p) (i : w.T.D) := chi x i.val
  have e (x) (hx : x ∈ B) (z) (hz : z ∈ B) (ne : x ≠ z) :
      ∃ i ∈ good w, scale plan (nV w.T.D) ≤ ‖f x i-f z i‖ := by
    by_contra! t
    have k := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    apply no
    refine ⟨_,bounded (x-z) (sub_ne_zero.mpr ne),
      Field.same (w.bins_ok s) ne (congrArg Prod.fst k),?_,
      Field.same (bins_pos s) ne (congrArg Prod.snd k)⟩
    intro a ha
    obtain ⟨i,b,rfl⟩ := mem_image.mp ha
    change |phase (x-z) i.val| ≤ 1/32
    have q := t i b
    unfold f at q
    linarith [phase_small x z i.val ne]
  have inj : Set.InjOn f B := by
    intro x hx z hz a
    by_contra n
    obtain ⟨i,_,r⟩ := e x hx z hz n
    rw [a,sub_self,norm_zero] at r
    exact (Real.rpow_pos_of_pos (positive w) (-plan.Δ/8)).not_ge r
  have l : 1 ≤ nV w.T.D := by rw [sz];exact_mod_cast w.size_pos
  have a := pack (fun j => chi y (error w j)) (fun _ => norm_chi _ _) (↑(B.image f))
    (by
      intro z hz
      obtain ⟨i,h,rfl⟩ := mem_image.mp hz
      exact (rows w).family (accurate w) plan l (upper w s) (fine_error w s (mem_filter.mp h).2))
    (by
      intro v hv z hz n
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact e x hx u hu (fun k => n (congrArg _ k)))
  have q := a.2
  rw [Set.ncard_coe_finset,card_image_of_injOn inj] at q
  exact q
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.accurate
#print axioms Green27.Repair.Rectangle.Exact.cap

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
theorem testing (s : Scale A.card) {C : ℝ} (cp : 0 < C)
    (pack : (rows w).Packs plan C) (sl : scale plan (nV w.T.D) ≤ 1/32)
    (big : (C+2)*Real.sqrt A.card < Real.log p)
    (N : Finset (ZMod p)) (small : N.card ≤ Tab.fee A.card) : Test w N := by
  by_contra no
  obtain ⟨y,h⟩ := pick (w.labelsCode s N)
  have k := cap w s pack sl N no y
  let q : ℝ := (w.binN:ℝ)^w.M.card*(bins A.card:ℝ)^N.card
  have b : 0 < w.binN := by have := w.bins_ok s;omega
  have z : 0 < bins A.card := by have := bins_pos s;omega
  have qp : 0 < q := by unfold q;positivity
  have r : Real.log q ≤ 2*Real.sqrt A.card := by
    rw [show q = (w.binN:ℝ)^w.M.card*(bins A.card:ℝ)^N.card from rfl,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact w.fee_bound s small
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_pow] at h
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have l := Real.log_le_log pp (h.trans (mul_le_mul_of_nonneg_right k qp.le))
  rw [Real.log_mul (by positivity) qp.ne',Real.log_exp] at l
  linarith only [big,l,r,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (upper w s)) cp.le]

def Partition (A D M : Finset (ZMod p)) (h : ℕ) :=
  D ⊆ A ∧ ∃ f : A → D, (∀ x : A, x.val ∈ D → (f x).val=x.val) ∧
    ∀ x : A, Word M h (x.val-(f x).val)

theorem blocks : Partition A w.T.D w.M w.height := by
  refine ⟨w.boot.live,?_⟩
  have ex (x : A) : ∃ y : w.T.D, (x.val ∈ w.T.D → y.val=x.val) ∧
      Word w.M w.height (x.val-y.val) := by
    by_cases t : x.val ∈ w.T.D
    · exact ⟨⟨_,t⟩,fun _ => rfl,by simp [Word.empty]⟩
    obtain ⟨y,m,k⟩ := w.boot.st.cover _ x.property
    refine ⟨⟨y,m⟩,fun e => (t e).elim,(plain k).raise ?_⟩
    unfold Strict.Residual.height;omega
  choose f a b using ex
  exact ⟨f,a,b⟩

def Reduction : Prop :=
  ∀ n : ℕ, Scale n → ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    A.card=n → Green27.NoUniqueSums A →
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt n ∨
    ∃ (D M : Finset (ZMod p)) (h : ℕ) (E : Type) (_ : Fintype E)
        (T : Rows D E) (F : E → ZMod p),
      (n:ℝ)^(1-beta/2) < (D.card:ℝ) ∧ Partition A D M h ∧
      FineBounds n M.card 0 h 1 1000 ∧ TableBounds T ∧
      (∀ e j x z, T.heavy e x z ↔ T.heavy j x z) ∧
      (∀ e, Word M h (F e) ∧ (T.l e).val+(T.r e).val=(T.u e).val+(T.v e).val+F e)

theorem reduction : Reduction := by
  intro n s p hp A eq nus
  subst n
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨w⟩ := Strict.residual s nus (lt_of_not_ge h)
  have gt := w.many s nus (lt_of_not_ge h)
  refine ⟨w.T.D,w.M,w.height,labels w,inferInstance,rows w,error w,gt,blocks w,?_,
    data w s (by rw [sz];exact gt.le),fun _ _ _ _ => Iff.rfl,?_⟩
  · simpa [Strict.Residual.height] using w.boot.fine s (P:=∅) (by simp)
  intro e
  exact ⟨w.error (kept w e),(accurate w e).2⟩

open Green27.Closure

/-- This proof reuses table reduction and completion, but invokes the general
rectangle criterion and the weighted repair tree theorem for the main case. -/
theorem large : LargeSetEstimate := by
  obtain ⟨N,C,cp,h⟩ := table_packing params μ μp 30 (by norm_num)
  obtain ⟨J,t⟩ := low_scale plan (by norm_num : (0:ℝ)<1/32)
  obtain ⟨n₀,u⟩ := Scale.huge_for (max (lossCost plan 30 μ) (max (N:ℝ) J))
  let B := max (3+4*Real.log 128) (C+2)
  have cb : C+2 ≤ B := le_max_right _ _
  refine ⟨B,by linarith,n₀,?_⟩
  intro p hp _ A nus hn
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,k⟩ := u _ hn
  obtain ⟨cost,top⟩ := max_le_iff.mp k
  by_contra! high
  have old := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show 3+4*Real.log 128 ≤ B from le_max_left _ _) (Real.sqrt_nonneg A.card)) high
  obtain ⟨w⟩ := Strict.residual s nus old
  have l : (A.card:ℝ)^(1-beta/2) ≤ nV w.T.D := by rw [sz];exact (w.many s nus old).le
  have m : max (N:ℝ) J ≤ nV w.T.D :=
    top.trans ((Real.rpow_le_rpow_of_exponent_le (le_of_lt s.lt) (by norm_num [gap,beta])).trans l)
  obtain ⟨sn,sj⟩ := max_le_iff.mp m
  obtain ⟨f,b⟩ := h w.T.D (labels w) (rows w) (Nat.cast_le.mp sn) (bounds (data w s l)) (data w s l).loss
  exact w.close s nus (reps w) (bad_reps w s cost f)
    (testing w s cp b (t _ (Nat.cast_le.mp sj))
      ((mul_le_mul_of_nonneg_right cb (Real.sqrt_nonneg _)).trans_lt high))

theorem lower : FixedLower := lower_iff_large.mpr large
theorem prime_field : Theorem11 := theorem11_iff_lower.mpr lower
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.reduction
#print axioms Green27.Repair.Rectangle.Exact.testing
#print axioms Green27.Repair.Rectangle.Exact.large
#print axioms Green27.Repair.Rectangle.Exact.lower
#print axioms Green27.Repair.Rectangle.Exact.prime_field
end

/- RectRecords -/
section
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
end

/- RectPaper -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field

def AtTable : Prop :=
  ∀ K ε κ : ℝ, 0 < K → 0 < ε → 0 < κ →
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n p : ℕ) [Fact p.Prime] (D : Finset (ZMod p)) (E : Type) [Fintype E]
        (T : Rows D E), N ≤ n → (n:ℝ)^(1-beta/2) < D.card → D.card ≤ n →
        Exact.TableBounds T → ∀ (M : Finset (ZMod p)) (h : ℕ) (F : E → ZMod p),
        FineBounds n M.card 0 h 1 1000 →
        (∀ e, Word M h (F e) ∧ (T.l e).val+(T.r e).val=(T.u e).val+(T.v e).val+F e) →
        let U := T.sys.roots Exact.plan.r (Exact.plan.L D)
        ((univ \ U).card:ℝ) ≤ C*(D.card:ℝ)^(1-beta/4) ∧
        ∀ L : Marks p, L.allowed n K →
          Real.log p ≤ C*Real.sqrt n ∨ Rows.Simultaneous U Subtype.val L n ε κ

theorem at_table : AtTable := by
  intro K ε κ k ep t
  let A := max 1000 K
  obtain ⟨J,C,cp,H⟩ := simultaneous Exact.params Exact.μ Exact.μp A ε κ
    (by unfold A;positivity) ep t
  obtain ⟨N,y⟩ := Scale.huge_for J
  refine ⟨N,C,cp,?_⟩
  intro n p hp D E i T hn gt le b M h F sz eq U
  obtain ⟨s,j⟩ := y n hn
  have m : J ≤ Fintype.card D := by
    rw [Fintype.card_coe]
    exact Nat.cast_le.mp (j.trans ((Real.rpow_le_rpow_of_exponent_le s.lt.le
      (by norm_num [gap,beta])).trans gt.le))
  have np := s.pos
  have mono {x : ℝ} (z : x ≤ A) {L : Marks p} (h : L.allowed n x) : L.allowed n A :=
    ⟨h.1.trans (mul_le_mul_of_nonneg_right z (by positivity)),
      h.2.1.trans (mul_le_mul_of_nonneg_right z (by positivity)),
      h.2.2.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right z (by positivity))),
      h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le z)⟩
  let L₀ : Marks p := ⟨M,∅,h,1⟩
  have base : L₀.allowed n A := mono (le_max_left _ _) sz
  have a : T.Accurate Subtype.val F L₀ :=
    fun e => ⟨⟨_,0,(eq e).1,Word.empty,(add_zero _).symm⟩,(eq e).2⟩
  have v := H n p D E T m (by rwa [Fintype.card_coe]) (Exact.bounds b)
    (b.loss.trans (mul_le_mul_of_nonneg_right
      (show 30 ≤ A by unfold A; exact le_trans (by norm_num) (le_max_left _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) Subtype.val F L₀
  have first := (v L₀ base base a).1
  rw [nV,Fintype.card_coe,show 1-Exact.μ/2=1-beta/4 by unfold Exact.μ;ring] at first
  exact ⟨first,fun L l => (v L base (mono (le_max_right _ _) l) a).2⟩
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.at_table
end

/- RectChart -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Paper
open Green27.Sparse.Field
variable {n D : ℕ} {G : Type} [AddCommGroup G] [DecidableEq G] (d : Chart G)
theorem chart_sizes (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ)) :
    8*D^2*d.C.card ≤ d.E.card ∧ 5*(D:ℝ)^4 < (n:ℝ)^(0.25:ℝ) := by
  have f := s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have e := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have r : Cost n D 0.026 := ⟨by positivity,degree⟩
  have m : Cost n d.C.card alphabetExp := ⟨by positivity,size⟩
  have a := (((e.prod (r.times 2 s) s).prod m s).up s (b:=0.85)
    (by norm_num [gap,alphabetExp])).2.trans many.le
  refine ⟨by exact_mod_cast a,?_⟩
  exact (f.prod (r.times 4 s) s).2.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt s.lt (by norm_num [gap]))

theorem cover (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ))
    (bd : ∀ x, (d.N x).card ≤ D) (sp : d.Split)
    (t : Turn G) (sm : ∀ x ∈ d.F, |t.f x| < 1/4) : d.Covers :=
  fun h => d.high_cover bd (chart_sizes d s degree size many).1 (d.crossing sp t sm) h

theorem incident (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ))
    (bd : ∀ x, (d.N x).card ≤ D) (sp : d.Split) (X : Finset G)
    (large : (n:ℝ)^(0.25:ℝ) < X.card)
    (rich : ∀ x ∈ X, ¬d.High x ∧ ¬d.Paid x ∧ (n:ℝ)^(0.25:ℝ) ≤ (d.nb x).card)
    (t : Turn G) (τ : ℝ) (hp : 0 < τ) (test : d.Test t (9*τ)) :
    ∀ h ∈ d.incident, |t.f h| ≤ 100*τ := by
  obtain ⟨m,k⟩ := chart_sizes d s degree size many
  have l : 5*D^4 < X.card := by exact_mod_cast k.trans large
  have g (x) (hx : x ∈ X) : ¬d.High x ∧ ¬d.Paid x ∧ 2*D^4 < (d.nb x).card := by
    obtain ⟨u,v,r⟩ := rich x hx
    refine ⟨u,v,?_⟩
    exact_mod_cast (show (2:ℝ)*(D:ℝ)^4 < (d.nb x).card by linarith [show 0 ≤ (D:ℝ)^4 by positivity])
  intro h hh
  exact (d.sharp_high_phase_bound bd sp m l g test h hh).trans (by linarith)
end Paper
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Paper.cover
#print axioms Green27.Repair.Rectangle.Paper.incident
end
