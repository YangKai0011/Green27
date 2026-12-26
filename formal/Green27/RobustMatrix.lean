import Green27NewChapters

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def sn (b : Bool) : ℝ := if b then -1 else 1
def linearRow (v : V → ℝ) (x : V) (j : E) :=
  sn (s.y x j)*v (g.y x j)+sn (s.u x j)*v (g.u x j)+sn (s.v x j)*v (g.v x j)
def op : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun v x := (g.draw x).E (linearRow g s v x)
  map_add' := by
    intro a b;funext x
    change (g.draw x).E _ = (g.draw x).E _ + (g.draw x).E _
    rw [← Law.add]
    congr 1; funext j
    simp only [linearRow,Pi.add_apply];ring
  map_smul' := by
    intro c v;funext x
    change (g.draw x).E _ = c * (g.draw x).E _
    rw [← Law.scale]
    congr 1;funext j
    simp only [linearRow,Pi.smul_apply,smul_eq_mul];ring

def row (r : ℕ) (x y : V) := ((op g s)^r) (fun j => if y=j then 1 else 0) x
def energy (v : V → ℝ) := ∑ i, v i ^ 2
def D (r : ℕ) := sSup (insert (1:ℝ) (Set.range fun i => nV V * energy (row g s r i)))
theorem D_spec (r : ℕ) {a : ℝ} :
    D g s r ≤ a ↔ 1 ≤ a ∧ ∀ x, nV V*energy (row g s r x) ≤ a := by
  unfold D
  rw [csSup_le_iff ((Set.finite_range _).insert _).bddAbove (Set.insert_nonempty _ _)]
  simp [Set.range]
theorem D_lower (r) : 1 ≤ D g s r := ((D_spec g s r).mp le_rfl).1
theorem row_apply (r) (x) (v : V → ℝ) :
    ∑ j, row g s r x j*v j = ((op g s)^r) v x := by
  have e : ∑ j, v j • (fun y => if j=y then (1:ℝ) else 0) = v := by
    funext i; simp [Finset.sum_apply,mul_ite]
  have t := congrArg (fun f => ((op g s)^r) f x) e
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at t
  simpa only [row,mul_comm] using t

theorem row_abs (v : V → ℝ) (x j) :
    |linearRow g s v x j| ≤ |v (g.y x j)| + |v (g.u x j)| + |v (g.v x j)| := by
  have m (b) (z : ℝ) : |sn b*z| = |z| := by cases b <;> simp [sn]
  unfold linearRow
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by simp only [m,le_refl]))

theorem dominate (r : ℕ) (v : V → ℝ) (x) :
    |((op g s)^r) v x| ≤ (g.M^[r]) (fun i => |v i|) x := by
  induction r generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply']
    refine le_trans ?_ (g.mono ih x)
    change |(g.draw x).E (linearRow g s _ x)| ≤ _
    rw [draw_eq,M,draw_eq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum;intro j _
    rw [abs_mul,abs_of_nonneg (g.nonneg x j)]
    exact mul_le_mul_of_nonneg_left (row_abs _ _ _ _ _) (g.nonneg _ _)

theorem abs_row (r x y) : |row g s r x y| ≤ g.power r x y := by
  unfold row power
  simpa only [apply_ite abs,abs_one,abs_zero] using
    dominate g s r (fun j => if y=j then 1 else 0) x

theorem D_cap {r : ℕ} {d : ℝ} (p : 0 ≤ d) (m : 1 ≤ nV V * (d * 3^r))
    (h : ∀ x y, g.power r x y ≤ d) : D g s r ≤ nV V * (d * 3^r) := by
  refine (D_spec _ _ _).mpr ⟨m,fun x => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have q (y) : (row g s r x y)^2 ≤ d*g.power r x y := by
    have a := abs_row g s r x y
    rw [← sq_abs,sq]
    exact mul_le_mul (a.trans (h _ _)) a (abs_nonneg _) p
  refine (sum_le_sum (s:=univ) (fun y _ => q y)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ p
  simpa only [← g.power_apply,mul_one] using
    g.iterate_cap (f:=fun _ => 1) zero_le_one (fun _ => le_rfl) r x
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.row_apply
#print axioms Green27.Repair.Robust.D_cap
