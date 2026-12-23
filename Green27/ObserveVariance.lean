import Green27.ObserveProduct

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {I J : Type} [Fintype I] [Fintype J]

def avg (p : I → ℝ) (f : I → ℂ) := ∑ i, (p i:ℂ)*f i

theorem avg_const {p : I → ℝ} (h : ∑ i, p i = 1) (c : ℂ) :
    avg p (fun _ => c) = c := by
  rw [avg,← sum_mul,← Complex.ofReal_sum,h,Complex.ofReal_one,one_mul]
theorem avg_sub (p : I → ℝ) (f g : I → ℂ) :
    avg p (fun i => f i-g i) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem avg_left (p : I → ℝ) (c : ℂ) (f : I → ℂ) :
    avg p (fun i => c*f i) = c*avg p f := by
  unfold avg; rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)
theorem avg_right (p : I → ℝ) (c : ℂ) (f : I → ℂ) :
    avg p (fun i => f i*c) = avg p f*c := by
  simp only [avg,sum_mul,mul_assoc]
theorem avg_conj (p : I → ℝ) (f : I → ℂ) :
    avg p (fun i => conj (f i)) = conj (avg p f) := by
  simp only [avg,map_sum,map_mul,Complex.conj_ofReal]
theorem avg_swap (p : I → ℝ) (q : J → ℝ) (f : I → J → ℂ) :
    avg p (fun i => avg q (fun j => f i j)) = avg q (fun j => avg p (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun _ _ => by ring)

theorem avg_bound {p : I → ℝ} (h : ∀ i, 0 ≤ p i) {f : I → ℂ} {g : I → ℝ}
    (le : ∀ i, p i ≠ 0 → ‖f i‖ ≤ g i) : ‖avg p f‖ ≤ ∑ i, p i*g i := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h i)]
  by_cases z : p i=0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (le i z) (h i)

theorem avg_uniform {p : I → ℝ} (pos : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    {f : I → ℂ} {c : ℝ} (le : ∀ i, p i ≠ 0 → ‖f i‖ ≤ c) : ‖avg p f‖ ≤ c := by
  refine (avg_bound (g:=fun _ => c) pos le).trans ?_
  rw [← sum_mul,h,one_mul]

theorem cov_id {p : I → ℝ} (h : ∑ i, p i = 1) (f g : I → ℂ) :
    avg p (fun i => (f i-avg p f)*conj (g i-avg p g)) =
      avg p (fun i => f i*conj (g i)) - avg p f * conj (avg p g) := by
  simp only [map_sub,sub_mul,mul_sub,avg_sub]
  rw [avg_right,avg_left,avg_const h,avg_conj]
  ring

theorem diag_id (p : I → ℝ) (f : I → ℂ) :
    (∑ i, p i*‖f i‖^2) = (avg p (fun i => f i*conj (f i))).re := by
  simp only [avg,Complex.re_sum,Complex.re_ofReal_mul,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem quad_id (p : I → ℝ) (q : J → ℝ) (f : J → I → ℂ) :
    (∑ i, p i*‖avg q (fun a => f a i)‖^2) =
      (avg q (fun a => avg q (fun b => avg p (fun i => f a i*conj (f b i))))).re := by
  rw [diag_id p (fun i => avg q (fun a => f a i))]
  have e (i) : avg q (fun a => f a i) * conj (avg q (fun a => f a i)) =
      avg q (fun a => avg q (fun b => f a i*conj (f b i))) := by
    simp only [avg_left,avg_conj,avg_right]
  simp_rw [e]
  rw [avg_swap p q]
  simp_rw [avg_swap p q]

end Observe
end
#print axioms Observe.cov_id
#print axioms Observe.quad_id

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {G : Type} [Fintype G] [DecidableEq G] {D : Finset G} {g v : ℝ}
    {q : Pattern G → ℝ} {Z : G → ℂ}

def estimate (q : Pattern G → ℝ) (Z : G → ℂ) := avg q (fun a => decode a Z)

theorem covariance (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1)
    {a b : Pattern G} (ha : a.1 ⊆ D) (hb : b.1 ⊆ D) :
    ‖avg (dist D g Z) (fun o =>
      (decode a (read g o)-decode a Z)*conj (decode b (read g o)-decode b Z))‖ ≤
        (1+g)^(b.1 ∩ a.1).card - 1 := by
  have e := cov_id (dist_one D g Z) (fun o => decode a (read g o)) (fun o => decode b (read g o))
  unfold avg at *
  rw [unbiased hg ha,unbiased hg hb] at e
  rw [e]
  exact pair_bound hg u ha hb

theorem variance (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (F : Family D g v q) :
    ∑ o, dist D g Z o*‖estimate q (read g o) - estimate q Z‖^2 ≤ v := by
  let f := fun a o => decode a (read g o)-decode a Z
  have e (o) : estimate q (read g o)-estimate q Z = avg q (fun a => f a o) :=
    (avg_sub _ _ _).symm
  simp_rw [e]
  rw [quad_id (dist D g Z) q f]
  refine (Complex.re_le_norm _).trans (avg_uniform F.pos F.one ?_)
  intro a ha
  refine le_trans ?_ (F.moment a ha)
  apply avg_bound F.pos
  intro b hb
  exact covariance hg u (F.sub a ha) (F.sub b hb)

theorem bias (F : Family D g v q) {z : ℂ}
    (e : ∀ a, q a ≠ 0 → ‖decode a Z - z‖ ≤ 1/256) :
    ‖estimate q Z - z‖ ≤ 1/256 := by
  have h := avg_uniform F.pos F.one (f:=fun a => decode a Z - z) e
  rwa [avg_sub,avg_const F.one] at h

def misses (q : Pattern G → ℝ) (g : ℝ) (z : ℂ) (o : Obs G) :=
  (1:ℝ)/16 < ‖estimate q (read g o)-z‖

theorem single_fail (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (F : Family D g v q) {z : ℂ}
    (e : ∀ a, q a ≠ 0 → ‖decode a Z - z‖ ≤ 1/256) :
    (∑ o, if misses q g z o then dist D g Z o else 0) ≤ 1024*v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (variance hg u F) (by norm_num : (0:ℝ) ≤ 1024))
  rw [mul_sum]
  apply sum_le_sum
  intro o _
  have p := (dist_le D hg u o).1
  split
  · rename_i bad
    unfold misses at bad
    have k := norm_sub_le (estimate q (read g o)-estimate q Z) (z-estimate q Z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev z] at k
    have l : (1:ℝ)/32 ≤ ‖estimate q (read g o)-estimate q Z‖ := by linarith [bias F e]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l 2) p
    linarith only [h]
  positivity

end Observe
end
#print axioms Observe.variance
#print axioms Observe.bias
#print axioms Observe.single_fail

end Green27.Sparse
