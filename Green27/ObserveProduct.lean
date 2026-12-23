import Green27.ObservePoint

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
theorem product_gap {I : Type} (S : Finset I) (C D : I → ℂ) (E : I → ℝ)
    (u : ∀ i, ‖D i‖ = 1) (r : ∀ i, ‖C i - D i‖ ≤ E i-1) :
    ‖(∏ i ∈ S, C i) - ∏ i ∈ S, D i‖ ≤ (∏ i ∈ S, E i)-1 := by
  have b (i) : ‖C i‖ ≤ E i := by
    have a := norm_add_le (C i-D i) (D i)
    rw [sub_add_cancel,u] at a
    linarith [r i]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    let c := ∏ j ∈ S, C j
    let d := ∏ j ∈ S, D j
    have p : ‖c‖ ≤ ∏ j ∈ S, E j := by
      unfold c; rw [norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => b _)
    have a := mul_le_mul (r i) p (norm_nonneg c) ((norm_nonneg _).trans (r i))
    change ‖C i*c - D i*d‖ ≤ _
    rw [show C i*c - D i*d = (C i-D i)*c + D i*(c-d) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,u,one_mul]
    change ‖c-d‖ ≤ _ at ih
    linarith only [ih,a]

abbrev Obs (G : Type) := G → Letter
variable {G : Type} [Fintype G] [DecidableEq G]
def dist (D : Finset G) (g : ℝ) (Z : G → ℂ) (o : Obs G) := ∏ y, law D g Z y (o y)
def envelope (D : Finset G) (g : ℝ) (o : Obs G) := ∏ y, cover D g y (o y)
def read (g : ℝ) (o : Obs G) (y : G) := val g (o y)

theorem dist_one (D : Finset G) (g : ℝ) (Z : G → ℂ) :
    ∑ o, dist D g Z o = 1 := by
  unfold dist
  rw [← Fintype.prod_sum (law D g Z)]
  simp [law_sum]

theorem env_total (D : Finset G) (g : ℝ) :
    ∑ o, envelope D g o = (1+16/g)^D.card := by
  have e (y) : ∑ i, cover D g y i = if y ∈ D then 1+16/g else 1 := by
    by_cases h : y ∈ D <;> simp [cover,h,env_sum]
  unfold envelope
  rw [← Fintype.prod_sum (cover D g)]
  simp_rw [e]
  rw [prod_ite_mem,univ_inter,prod_const]

variable {g : ℝ} {Z : G → ℂ} {D : Finset G}
theorem dist_le (D : Finset G) (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (o : Obs G) :
    0 ≤ dist D g Z o ∧ dist D g Z o ≤ envelope D g o :=
  ⟨prod_nonneg (fun _ _ => (law_bounds D hg u _ _).1),
    prod_le_prod (fun _ _ => (law_bounds D hg u _ _).1) (fun _ _ => (law_bounds D hg u _ _).2)⟩

theorem factor (D : Finset G) (g : ℝ) (Z : G → ℂ) (f : G → Letter → ℂ) :
    (∑ o : Obs G, (↑(dist D g Z o):ℂ)*∏ y, f y (o y)) =
    ∏ y, ∑ i, (↑(law D g Z y i):ℂ)*f y i := by
  simp only [dist,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun y i => (↑(law D g Z y i):ℂ)*f y i)).symm

variable {a b : Pattern G}
theorem unbiased (hg : 8 ≤ g) (ha : a.1 ⊆ D) (Z : G → ℂ) :
    (∑ o : Obs G, (↑(dist D g Z o):ℂ)*decode a (read g o)) = decode a Z := by
  have e := factor D g Z (fun y i => symbol a y (val g i))
  simp only [letter_mean hg ha] at e
  exact e

theorem pair_bound (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (ha : a.1 ⊆ D) (hb : b.1 ⊆ D) :
    ‖(∑ o : Obs G, (↑(dist D g Z o):ℂ)*(decode a (read g o)*conj (decode b (read g o))))
       - decode a Z*conj (decode b Z)‖ ≤ (1+g)^(b.1 ∩ a.1).card - 1 := by
  let U := fun y => symbol a y (Z y)*conj (symbol b y (Z y))
  have h := product_gap univ (coord D g Z a b) U
    (fun y => if y ∈ b.1 ∩ a.1 then 1+g else 1)
    (fun y => by simp [U,norm_mul,symbol_unit _ _ (u y)]) (coord_small hg u ha hb)
  rw [prod_ite_mem,univ_inter,prod_const] at h
  unfold decode read
  simp only [map_prod,← prod_mul_distrib]
  rw [factor D g Z (fun y i => symbol a y (val g i)*conj (symbol b y (val g i)))]
  exact h

end Observe
end
#print axioms Observe.dist_one
#print axioms Observe.env_total
#print axioms Observe.unbiased
#print axioms Observe.pair_bound

end Green27.Sparse
