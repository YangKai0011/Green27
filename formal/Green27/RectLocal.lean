import Green27.RectOrientation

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
