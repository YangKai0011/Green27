import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace Green27.FiniteSimultaneousApproximation

theorem same_bin_difference (p m x y : ℕ) (hp : 0<p)
    (heq : m*x/p=m*y/p) : (m : ℤ)*|((x : ℤ)-y)|<p := by
  have hx : (m*x)%p<p := Nat.mod_lt _ hp
  have hy : (m*y)%p<p := Nat.mod_lt _ hp
  have hx' : (((m*x)%p : ℕ) : ℤ)<p := by exact_mod_cast hx
  have hy' : (((m*y)%p : ℕ) : ℤ)<p := by exact_mod_cast hy
  have ex : (((m*x)%p : ℕ) : ℤ)+(p : ℤ)*((m*x/p : ℕ) : ℤ)=(m : ℤ)*x := by
    exact_mod_cast Nat.mod_add_div (m*x) p
  have ey : (((m*y)%p : ℕ) : ℤ)+(p : ℤ)*((m*y/p : ℕ) : ℤ)=(m : ℤ)*y := by
    exact_mod_cast Nat.mod_add_div (m*y) p
  rw [heq] at ex
  have hh : |(m : ℤ)*((x : ℤ)-y)|<p := by
    apply abs_lt.mpr
    constructor <;> nlinarith [Int.natCast_nonneg ((m*x)%p),Int.natCast_nonneg ((m*y)%p)]
  rwa [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ)≤m)] at hh

/-- Finite-box simultaneous approximation, with an integer inequality and
an explicit nonzero multiplier. No primality or coprimality is required. -/
theorem exists_small_multiple {p : ℕ} [NeZero p]
    {ι : Type*} [Fintype ι] (c : ι → ZMod p) (m : ℕ) (hm : 0<m)
    (hsize : m^Fintype.card ι<p) :
    ∃ t : ZMod p, t≠0 ∧ ∃ l : ι → ℤ,
      (∀ i,(l i : ZMod p)=t*c i) ∧ (∀ i,(m : ℤ)*|l i|<p) := by
  classical
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  let box (t : ZMod p) (i : ι) : Fin m :=
    ⟨m*(t*c i).val/p,(Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mul_lt_mul_of_pos_left (t*c i).val_lt hm)⟩
  obtain ⟨x,y,hxy,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simpa using hsize)
  refine ⟨x-y,sub_ne_zero.mpr hxy,(fun i => ((x*c i).val : ℤ)-(y*c i).val),?_,?_⟩
  · intro i
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro i
    have hb := congrArg Fin.val (congrFun hbox i)
    exact same_bin_difference p m (x*c i).val (y*c i).val hp hb

end Green27.FiniteSimultaneousApproximation
