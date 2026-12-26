import Green27.RectLocal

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
