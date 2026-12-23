import Green27.Resolution

/-! A second, grouped proof of the norm contraction used in Section 7.
The function N can in particular be the maximum absolute coordinate. -/
namespace Green27.Resolution

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem three_block
    (P K : Module.End ℝ V) (N : V → ℝ) (ρ : ℝ)
    (hn : ∀ v, 0 ≤ N v) (plus : ∀ x y, N (x+y) ≤ N x + N y)
    (hp : ∀ x, N (P x) ≤ N x)
    (hR : ∀ x, N ((K-P) x) ≤ ρ * N x) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (v : V) :
    N ((K^3) v) ≤ N ((P^3) v) + 7*ρ*N v := by
  have hk (x : V) : N (K x) ≤ 2*N x := by
    have e : P x + (K-P) x = K x := by simp
    have q := plus (P x) ((K-P) x)
    rw [e] at q
    linarith [hp x, hR x, mul_le_mul_of_nonneg_right hr' (hn x)]
  have split : (K^3) v = (P^3) v + (K-P) (K (K v)) +
          P ((K-P) (K v)) + P (P ((K-P) v)) := by
    simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply,
               LinearMap.sub_apply, map_sub]
    abel
  have a : N ((K-P) (K (K v))) ≤ ρ * (4*N v) := by
    apply le_trans (hR _)
    apply mul_le_mul_of_nonneg_left _ hr
    linarith [hk (K v), hk v]
  have b : N (P ((K-P) (K v))) ≤ ρ * (2*N v) := by
    exact le_trans (hp _) ((hR _).trans (mul_le_mul_of_nonneg_left (hk v) hr))
  have c : N (P (P ((K-P) v))) ≤ ρ * N v := by
    exact le_trans (hp _) ((hp _).trans (hR _))
  rw [split]
  apply le_trans (plus _ _)
  linarith [plus ((P^3) v) ((K-P) (K (K v))),
    plus ((P^3) v + (K-P) (K (K v))) (P ((K-P) (K v)))]

theorem three_step_decay
    (P K : Module.End ℝ V) (N : V → ℝ) (ρ δ : ℝ)
    (hn : ∀ v, 0 ≤ N v) (plus : ∀ x y, N (x+y) ≤ N x + N y)
    (hp : ∀ x, N (P x) ≤ N x)
    (hR : ∀ x, N ((K-P) x) ≤ ρ * N x)
    (hr : 0 ≤ ρ) (hr' : 14*ρ ≤ 1) (hd : 0 ≤ δ)
    (v : V) (h j r : ℕ) (hj : 3*j+r ≤ h)
    (spread : ∀ s : ℕ, s ≤ h → N ((P^3) ((K^s) v)) ≤ δ) :
    N ((K^(3*j+r)) v) ≤ 2*δ + (7*ρ)^j * N ((K^r) v) := by
  induction j with
  | zero =>
    simp
    linarith
  | succ j ih =>
    have old : 3*j+r ≤ h := by omega
    have step := three_block P K N ρ hn plus hp hR hr (by linarith) ((K^(3*j+r)) v)
    rw [show 3*(j+1)+r = 3+(3*j+r) by omega, pow_add, Module.End.mul_apply]
    refine step.trans ?_
    have gain := mul_le_mul_of_nonneg_left (ih old) (show 0 ≤ 7*ρ by linarith)
    rw [pow_succ (7*ρ) j]
    linarith only [gain, spread (3*j+r) old, mul_le_mul_of_nonneg_right hr' hd]

#print axioms three_block
#print axioms three_step_decay
end Green27.Resolution
