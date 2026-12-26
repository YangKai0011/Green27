import Green27Rectangle

/- Formulas connecting the manuscript's original fine-error set to the
finite chart API. No dependency on a prime-field conclusion. -/
namespace Green27.Sparse.Chart
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] (d : Chart G)
theorem crossing_offsets (sp : d.Split) (t : Turn G)
    (small : ∀ {z x y}, d.At z x y → |t.f (z-(x+y))| < 1/4)
    {x h y k} (ex : (x,h) ∈ d.E) (ey : (y,k) ∈ d.E)
    (xy : y ∉ d.N x) (hy : y ∉ d.N h) (xk : k ∉ d.N x) (hk : k ∉ d.N h) :
    (∃ u v, d.At u x y ∧ d.At v h k) ∨ (∃ u v, d.At u x k ∧ d.At v h y) := by
  obtain ⟨a,ha,ma⟩ := d.select_max t ex
  obtain ⟨b,hb,mb⟩ := d.select_max t ey
  obtain ⟨u,v,hAlt,types⟩ := d.split_four sp ex ey ha hb xy xk hy hk
  rcases types with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩
  · have orig := MergedHigh.maximal_offsets t.f t.inj t.four (x+h) (y+k)
      a b u v hAlt.2.2.1 (small ha) (small hb)
      (small hu) (small hv) (ma _ hu) (mb _ hv)
    exact (hAlt.2.2.2 (Or.inl orig)).elim
  · exact .inl ⟨_,_,hu,hv⟩
  exact .inr ⟨_,_,hu,hv⟩

end Green27.Sparse.Chart

namespace Green27.Repair.Rectangle.Alignment
open Green27.Sparse Green27.Sparse.Observe Finset
open scoped Classical
noncomputable section
variable {p n : ℕ} [Fact p.Prime] (d : Chart (ZMod p))

theorem pieces_bound {t : Turn (ZMod p)} (bd : t.Bounded) {H : Finset (ZMod p)}
    {τ : ℝ} (tp : 0 < τ) (hh : t.Small H τ) {m : ℕ} {x : ZMod p}
    (v : Word H m x) : |t.f x| ≤ m*τ :=
  Completion.word_abs t bd tp hh v

theorem crossing (sp : d.Split) {t : Turn (ZMod p)} (bd : t.Bounded)
    {F : Finset (ZMod p)} (offset : ∀ {z x y}, d.At z x y → Word F 3 (z-(x+y)))
    {τ : ℝ} (tp : 0 < τ) (tu : τ < 1/24) (test : t.Small F τ)
    {x h y k} (ex : (x,h) ∈ d.E) (ey : (y,k) ∈ d.E)
    (xy : y ∉ d.N x) (hy : y ∉ d.N h) (xk : k ∉ d.N x) (hk : k ∉ d.N h) :
    (∃ u v, d.At u x y ∧ d.At v h k) ∨ (∃ u v, d.At u x k ∧ d.At v h y) := by
  apply d.crossing_offsets sp t _ ex ey xy hy xk hk
  intro z i j e
  exact (pieces_bound bd tp test (offset e)).trans_lt (by norm_num;linarith)

theorem small_high {D : ℕ} (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^Field.alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ))
    (bd : ∀ x, (d.N x).card ≤ D) (sp : d.Split) (X : Finset (ZMod p))
    (large : (n:ℝ)^(0.25:ℝ) < X.card)
    (rich : ∀ x ∈ X, ¬d.High x ∧ ¬d.Paid x ∧ (n:ℝ)^(0.25:ℝ) ≤ (d.nb x).card)
    (F : Finset (ZMod p)) (pieces : ∀ z ∈ d.F, Word F 9 z)
    (t : Turn (ZMod p)) (v : t.Bounded) (τ : ℝ) (hp : 0 < τ)
    (low : t.Small F τ) (hi : t.Small d.highs (1/100)) :
    ∀ h ∈ d.incident, |t.f h| ≤ 100*τ := by
  refine Paper.incident d s degree size many bd sp X large rich t τ hp ⟨v,?_,hi⟩
  intro z hz
  simpa only [Nat.cast_ofNat] using pieces_bound v hp low (pieces _ hz)

theorem envelope (m J : ℕ) {γ : ℝ} (p : 0 < γ) :
    Real.log (((1+16/γ)^m)^J) ≤ 16*J*m/γ := by
  rw [Real.log_pow,Real.log_pow]
  have k := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+16/γ)
  have e : Real.log (1+16/γ) ≤ 16/γ := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e
    (Nat.cast_nonneg m (α:=ℝ))) (Nat.cast_nonneg J (α:=ℝ))).trans ?_
  exact le_of_eq (by ring)

open Completion
theorem completion_variants {A D R : Finset (ZMod p)} (L : Marks p)
    {K ε₀ κ₀ δ : ℝ} {r : ℕ} (kp : 0 < K) (ep : 0 < ε₀) (de : 8*xi ≤ δ)
    (s : Scale A.card) (nus : Green27.NoUniqueSums A) (base : L.allowed A.card K)
    (sub : R ⊆ A) (size : (R.card:ℝ) ≤ (A.card:ℝ)^(1-δ))
    (cover : ∀ z ∈ A, (∃ x y, Word D r x ∧ L.contains y ∧ z=x+y) ∨
      ∃ x ∈ R, L.contains (z-x) ∨
        ∀ N, (extend L N).allowed A.card (K+1) →
          ∀ t, Valid (extend L N) D ε₀ κ₀ A.card t → |t.f (z-x)| ≤ radius A.card)
    (C : ℝ → ℝ → ℝ)
    (admitTests : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∀ M : Marks p, M.allowed A.card (K+1) →
      Real.log p ≤ C ε κ*Real.sqrt A.card ∨ Rows.Simultaneous D id M A.card ε κ) :
    Real.log p ≤ C (min ε₀ (1/(32*(r+1:ℝ)))) (max 200 κ₀)*Real.sqrt A.card := by
  let ε := min ε₀ (1/(32*(r+1:ℝ)))
  let κ := max 200 κ₀
  have x : 0 < ε := by unfold ε;positivity
  have y : (200:ℝ) ≤ κ := le_max_left _ _
  have b : (r:ℝ)*ε ≤ 1/32 := by
    have h : ε ≤ 1/(32*(r+1:ℝ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  apply completion L kp x b y s nus base sub
    (size.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le (by linarith))) _
    (admitTests ε κ x (by linarith))
  intro z h
  rcases cover z h with a|⟨w,hw,l⟩
  · exact Or.inl a
  right
  refine ⟨w,hw,?_⟩
  rcases l with l|l
  · exact Or.inl l
  right
  intro N hn t ht
  apply l N hn t
  exact ⟨ht.1,fun i hi => (ht.2.1 i hi).trans (min_le_left _ _),
    fun i hi => (ht.2.2 i hi).trans (Real.rpow_le_rpow_of_exponent_le s.lt.le
      (neg_le_neg (le_max_right _ _)))⟩
end
end Green27.Repair.Rectangle.Alignment
#print axioms Green27.Repair.Rectangle.Alignment.crossing
#print axioms Green27.Repair.Rectangle.Alignment.small_high
#print axioms Green27.Repair.Rectangle.Alignment.envelope
#print axioms Green27.Repair.Rectangle.Alignment.completion_variants
