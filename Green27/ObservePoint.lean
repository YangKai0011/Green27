import Green27.ObserveModel

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
/-- A five point law. Zero is the common observation. The four other
values have total probability 8/g and encode the two signed coordinates. -/
abbrev Letter := Fin 5

def val (g : ℝ) : Letter → ℂ :=
  ![0, ↑g/4, -(↑g/4), (↑g/4)*Complex.I, -((↑g/4)*Complex.I)]
def density (g : ℝ) (z : ℂ) : Letter → ℝ :=
  ![1-8/g, 2*(1+z.re)/g, 2*(1-z.re)/g, 2*(1+z.im)/g, 2*(1-z.im)/g]
def env (g : ℝ) (i : Letter) := if i=0 then 1 else 4/g

variable {g : ℝ} {z : ℂ}
theorem draw_bounds (hg : 8 ≤ g) (u : ‖z‖=1) (i : Letter) :
    0 ≤ density g z i ∧ density g z i ≤ env g i := by
  have p : 0 < g := by linarith
  have x := abs_le.mp ((Complex.abs_re_le_norm z).trans u.le)
  have y := abs_le.mp ((Complex.abs_im_le_norm z).trans u.le)
  fin_cases i <;> norm_num [density,env] <;> constructor <;> field_simp <;> linarith

theorem env_sum (g : ℝ) : ∑ i, env g i = 1+16/g := by
  rw [Fin.sum_univ_five]
  change 1+4/g+4/g+4/g+4/g = _
  ring

theorem density_sum (g : ℝ) (z : ℂ) : ∑ i, density g z i = 1 := by
  rw [Fin.sum_univ_five]
  change 1-8/g + 2*(1+z.re)/g + 2*(1-z.re)/g + 2*(1+z.im)/g + 2*(1-z.im)/g = _
  ring

theorem first (hg : 8 ≤ g) (z : ℂ) : ∑ i, ↑(density g z i)*val g i = z := by
  have p : 0 < g := by linarith
  have q : (g:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [Fin.sum_univ_five]
  change (↑(1-8/g):ℂ)*0 + ↑(2*(1+z.re)/g) * (↑g/4) + ↑(2*(1-z.re)/g)*(-(↑g/4)) +
    ↑(2*(1+z.im)/g)*((↑g/4)*Complex.I) + ↑(2*(1-z.im)/g)*(-((↑g/4)*Complex.I)) = _
  push_cast
  apply Eq.trans _ (Complex.re_add_im z)
  field_simp
  ring

theorem second (hg : 8 ≤ g) (z : ℂ) : ∑ i, density g z i*‖val g i‖^2 = g/2 := by
  have p : 0 < g := by linarith
  rw [Fin.sum_univ_five]
  change (1-8/g)*‖(0:ℂ)‖^2 + 2*(1+z.re)/g * ‖(↑g/4:ℂ)‖^2 +
    2*(1-z.re)/g * ‖-(↑g/4:ℂ)‖^2 + 2*(1+z.im)/g * ‖(↑g/4)*Complex.I‖^2 +
    2*(1-z.im)/g * ‖-((↑g/4)*Complex.I)‖^2 = _
  norm_num [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,Complex.norm_I]
  field_simp
  ring

variable {G : Type} [Fintype G] [DecidableEq G]
def law (D : Finset G) (g : ℝ) (Z : G → ℂ) (y : G) (i : Letter) :=
  if y ∈ D then density g (Z y) i else if i=0 then 1 else 0
def cover (D : Finset G) (g : ℝ) (y : G) (i : Letter) :=
  if y ∈ D then env g i else if i=0 then 1 else 0

theorem law_sum (D : Finset G) (Z : G → ℂ) (g : ℝ) (y : G) :
    ∑ i, law D g Z y i = 1 := by
  by_cases h : y ∈ D <;> simp [law,h,density_sum]
theorem law_bounds (D : Finset G) (hg : 8 ≤ g) {Z : G → ℂ} (u : ∀ y, ‖Z y‖=1)
    (y : G) (i : Letter) : 0 ≤ law D g Z y i ∧ law D g Z y i ≤ cover D g y i := by
  by_cases h : y ∈ D
  · simpa only [law,cover,if_pos h] using draw_bounds hg (u y) i
  simp only [law,cover,if_neg h]
  split <;> norm_num

end Observe
end
#print axioms Observe.draw_bounds
#print axioms Observe.first
#print axioms Observe.second

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {G : Type} [Fintype G] [DecidableEq G] {D : Finset G}
  {Z : G → ℂ} {g : ℝ} {a b : Pattern G}

theorem letter_mean (hg : 8 ≤ g) (ha : a.1 ⊆ D)
    (Z : G → ℂ) (y : G) :
    ∑ i, (↑(law D g Z y i):ℂ)*symbol a y (val g i) = symbol a y (Z y) := by
  by_cases m : y ∈ a.1
  · simp only [law,if_pos (ha m),symbol,if_pos m,flip]
    by_cases neg : y ∈ a.2
    · simp only [if_pos neg]
      have h := congrArg conj (first hg (Z y))
      simpa only [map_sum,map_mul,Complex.conj_ofReal] using h
    simp only [if_neg neg]
    exact first hg (Z y)
  simp only [symbol,if_neg m,mul_one,← Complex.ofReal_sum,law_sum,Complex.ofReal_one]

def coord (D : Finset G) (g : ℝ) (Z : G → ℂ) (a b : Pattern G) (y : G) : ℂ :=
  ∑ i, (↑(law D g Z y i):ℂ)*(symbol a y (val g i) * conj (symbol b y (val g i)))

theorem coord_small (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (ha : a.1 ⊆ D) (hb : b.1 ⊆ D)
    (y : G) :
    ‖coord D g Z a b y - symbol a y (Z y)*conj (symbol b y (Z y))‖ ≤
    (if y ∈ b.1 ∩ a.1 then 1+g else 1)-1 := by
  by_cases m : y ∈ b.1
  · by_cases n : y ∈ a.1
    · rw [if_pos (mem_inter.mpr ⟨m,n⟩)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,Complex.norm_conj,symbol_unit _ _ (u y),symbol_unit _ _ (u y),mul_one]
      have h : ‖coord D g Z a b y‖ ≤ g/2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [← second hg (Z y)]
        apply sum_le_sum
        intro i _
        rw [law,if_pos (ha n),norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg (draw_bounds hg (u y) i).1,norm_mul,Complex.norm_conj]
        simp only [symbol,if_pos n,if_pos m,norm_flip,sq,le_refl]
      linarith
    have e := congrArg conj (letter_mean hg hb Z y)
    simp only [map_sum,map_mul,Complex.conj_ofReal] at e
    simp only [coord,symbol,if_neg n,one_mul]
    simp only [symbol] at e
    rw [e,sub_self,norm_zero]
    simp [n]
  have h := letter_mean hg ha Z y
  simp only [coord,symbol,if_neg m,map_one,mul_one]
  simp only [symbol] at h
  rw [h,sub_self,norm_zero]
  simp [m]

end Observe
end
#print axioms Observe.letter_mean
#print axioms Observe.coord_small

end Green27.Sparse
