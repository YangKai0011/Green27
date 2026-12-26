import Green27.FineGrowth

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Duality
open Geometry Module System Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]
def primeChar (k : ZMod p) : TestChar (ZMod p) :=
  ⟨chi k,norm_chi k,chi_zero k,chi_add k⟩

theorem small_congruent {s t : ℝ} (e : circle s = circle t)
    (p : |s-t| ≤ 1/2) : s=t := by
  have l := chord_lower p
  rw [circle_sub,e,div_self (nz (unit _)),sub_self,norm_zero] at l
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))

theorem close_multiplier {j k x : ZMod p} {v : ℝ}
    (small : |v| ≤ 1/16) (rel : circle v = chi j x/chi k x) :
    phase (j-k) x = v := by
  have q : circle (phase (j-k) x) = circle v := by
    rw [rel]
    change chi (j-k) x = _
    rw [chi_sym (j-k),chi_sym j,chi_sym k]
    exact (primeChar x).sub _ _
  have u : |phase (j-k) x| ≤ 1/2 := by
    by_cases e : j=k
    · simp [e,phase]
    exact bounded _ (sub_ne_zero.mpr e) _
  have l := chord_lower u
  rw [q,chord] at l
  have b := Real.abs_sin_le_abs (x:=Real.pi*v)
  rw [abs_mul,abs_of_pos Real.pi_pos] at b
  apply small_congruent q
  refine (abs_sub _ _).trans ?_
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg v]

def fits (A : Finset (ZMod p)) (h : ℕ) (j : ZMod p) :=
  ∀ x ∈ A, |phase j x| ≤ 1/(16*(h:ℝ))
def multipliers (A : Finset (ZMod p)) (h : ℕ) :=
  univ.filter (fits A h)

theorem multiplier_count {a : V → ZMod p} {R : Set (V → ℤ)}
    {h : ℕ} (hp : 1 ≤ h) {Q : ℝ} (pos : 0 < Q)
    (cover : Cells (solutions R) Q (fine R h)) (rows : respects R a) :
    (p:ℝ)/Q ≤ ((multipliers (univ.image a) h).card:ℝ) := by
  obtain ⟨n,b,f,t⟩ := cover.partition
  let label (j : ZMod p) := f ⟨_,(primeChar j).solution rows⟩
  obtain ⟨k,hk⟩ := pigeon label
  let T := univ.filter fun j => label j=label k
  have e : T.card ≤ (multipliers (univ.image a) h).card := by
    apply card_le_card_of_injOn (fun j => j-k)
    · intro j hj
      obtain ⟨v,_,u,z⟩ := t ⟨_,(primeChar j).solution rows⟩ ⟨_,(primeChar k).solution rows⟩
        (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have l : (1:ℝ) ≤ h := by exact_mod_cast hp
      have p := close_multiplier (j:=j) (k:=k) (x:=a i) ((u i).trans
        (one_div_le_one_div_of_le (by norm_num) (by linarith))) (z i)
      rw [p];exact u i
    exact fun _ _ _ _ s => sub_left_injective s
  rw [ZMod.card] at hk
  rw [div_le_iff₀ pos]
  exact (show (p:ℝ) ≤ T.card*(n:ℝ) by exact_mod_cast hk).trans
    (mul_le_mul (Nat.cast_le.mpr e) b (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem phase_sum {h : ℕ} (hp : 1 ≤ h) {A : Finset (ZMod p)}
    {k : ZMod p} (s : fits A h k) (x : Fin h → A) :
    |∑ i, phase k (x i).val| ≤ 1/16 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) (fun i _ => s _ (x i).property)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have a : (0:ℝ) < h := by positivity
  exact le_of_eq (by field_simp)

theorem circle_phase_sum {h : ℕ} {A : Finset (ZMod p)}
    (k : ZMod p) (x : Fin h → A) :
    circle (∑ i, phase k (x i).val) = chi k (∑ i, (x i).val) := by
  rw [chi_sum]
  simp only [chi,circle,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem freiman {h : ℕ} (hp : 1 ≤ h) {A : Finset (ZMod p)}
    {k : ZMod p} (nz : k ≠ 0) (s : fits A h k) :
    let L := fun x : A => (k*x.val).valMinAbs
    Function.Injective L ∧ ∀ x y : Fin h → A,
      (∑ i, (x i).val = ∑ i, (y i).val) ↔ (∑ i, L (x i) = ∑ i, L (y i)) := by
  intro L
  refine ⟨?_,?_⟩
  · intro x y e
    apply Subtype.ext
    apply mul_left_cancel₀ nz
    simpa [L] using congrArg (fun i : ℤ => (i:ZMod p)) e
  intro x y
  constructor
  · intro e
    have c : circle (∑ i, phase k (x i).val) = circle (∑ i, phase k (y i).val) := by
      rw [circle_phase_sum,circle_phase_sum,e]
    have u := small_congruent c ((abs_sub _ _).trans (by
      linarith [phase_sum hp s x,phase_sum hp s y]))
    simp only [phase,← sum_div] at u
    have a := (div_left_inj' (show (p:ℝ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mp u
    unfold L
    exact_mod_cast a
  intro e
  apply mul_left_cancel₀ nz
  simpa [L,mul_sum] using congrArg (fun i : ℤ => (i:ZMod p)) e
end Duality

namespace Duality
open Geometry Module System Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]
def rectified (A : Finset (ZMod p)) (h : ℕ) :=
  ∃ k : ZMod p, k ≠ 0 ∧ fits A h k ∧
    let L := fun x : A => (k*x.val).valMinAbs
    Function.Injective L ∧ ∀ x y : Fin h → A,
      (∑ i, (x i).val = ∑ i, (y i).val) ↔ (∑ i, L (x i) = ∑ i, L (y i))

theorem prime_rectification (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R →
      ∀ (p : ℕ) [Fact p.Prime] (b : V → ZMod p), respects R b → ∀ h : ℕ, 1 ≤ h →
      let Q := cost C (nV V) (univ \ g.roots a.r (a.L V)).card (finrank ℝ (space R)) h
      let A := univ.image b
      (p:ℝ)/Q ≤ ((multipliers A h).card:ℝ) ∧ (1 < (p:ℝ)/Q → rectified A h) := by
  obtain ⟨N,C,cp,H⟩ := fine_cover a
  refine ⟨N,C,cp,?_⟩
  intro V E _ _ _ g hn sp s R inc sh p pp b hb h hh Q A
  have pos : 0 < Q := by unfold Q cost; positivity
  have z := multiplier_count hh pos (H V E g hn sp s R inc sh h hh) hb
  refine ⟨z,fun e => ?_⟩
  have t : 1 < (multipliers A h).card := by exact_mod_cast (e.trans_le z)
  by_cases k : ∃ j ∈ multipliers A h, j ≠ 0
  · obtain ⟨j,m,n⟩ := k
    have y := (mem_filter.mp m).2
    exact ⟨j,n,y,freiman hh n y⟩
  push Not at k
  exact (not_le.mpr t (card_le_one.mpr fun x hx y hy => (k _ hx).trans (k _ hy).symm)).elim
end Duality

end
end Green27.Repair
#print axioms Green27.Repair.Duality.multiplier_count
#print axioms Green27.Repair.Duality.freiman
#print axioms Green27.Repair.Duality.prime_rectification
