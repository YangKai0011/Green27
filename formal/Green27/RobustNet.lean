import Green27.RobustError

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def pairing (w v : V → ℝ) := ∑ j, w j*v j
theorem update (w v : V → ℝ) (c : ℝ) :
    energy (v-c • w) = energy v - 2*c*pairing w v + c^2*energy w := by
  simp only [energy,pairing,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp;ring

theorem decrease {A t : ℝ} (p : 0 < A) (q : 0 < t)
    (w v : V → ℝ) (b : energy w ≤ A) (h : t/8 < |pairing w v|) :
    ∃ d : Bool, energy (v-(sn d*t/(8*A)) • w) + t^2/(64*A) ≤ energy v := by
  have k := mul_le_mul_of_nonneg_left b (sq_nonneg t)
  rcases lt_abs.mp h with r|r
  · refine ⟨false,?_⟩
    rw [update]; norm_num [sn]
    field_simp
    nlinarith [mul_lt_mul_of_pos_left r (mul_pos q p)]
  refine ⟨true,?_⟩
  rw [update]; norm_num [sn]
  field_simp
  nlinarith [mul_lt_mul_of_pos_left r (mul_pos q p)]

theorem codes (W : V → V → ℝ) {A t : ℝ} (p : 0 < A) (q : 0 < t)
    (b : ∀ i, energy (W i) ≤ A) (k : ℕ) :
    ∃ T : Finset (V → ℝ), T.card ≤ (1+2*Fintype.card V)^k ∧
      ∀ v : V → ℝ, energy v ≤ k*(t^2/(64*A)) →
      ∃ u ∈ T, ∀ i, |pairing (W i) (v-u)| ≤ t/8 := by
  induction k with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro v e
    simp only [Nat.cast_zero,zero_mul] at e
    have a : v=0 := by
      funext i
      have c := (single_le_sum (s:=univ) (f:=fun i => v i ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)).trans e
      exact (sq_eq_zero_iff.mp (le_antisymm c (sq_nonneg _)))
    refine ⟨0,mem_singleton_self _,?_⟩
    simp [a,pairing];intro i;positivity
  | succ k ih =>
    obtain ⟨T,sz,C⟩ := ih
    let step (x : Bool × V) := (sn x.1*t/(8*A)) • W x.2
    let U := (univ : Finset (Bool × V)).biUnion fun i => T.image (fun u => step i+u)
    refine ⟨insert 0 U,?_,?_⟩
    · have z : U.card ≤ 2*Fintype.card V * (1+2*Fintype.card V)^k := by
        refine card_biUnion_le.trans ?_
        have h := sum_le_sum (s:=(univ : Finset (Bool × V))) fun i _ =>
          (card_image_le (s:=T) (f:=fun u => step i+u)).trans sz
        simpa [Fintype.card_prod] using h
      rw [pow_succ',add_mul,one_mul]
      exact (card_insert_le _ _).trans (by have := Nat.one_le_pow k (1+2*Fintype.card V) (by omega);omega)
    intro v e
    by_cases h : ∀ i, |pairing (W i) v| ≤ t/8
    · exact ⟨0,mem_insert_self _ _,by simpa⟩
    push Not at h
    obtain ⟨i,l⟩ := h
    obtain ⟨d,c⟩ := decrease p q _ _ (b i) l
    rw [Nat.cast_succ,add_mul,one_mul] at e
    obtain ⟨u,m,z⟩ := C (v-step (d,i)) (by change energy (v-(sn d*t/(8*A)) • W i) ≤ _;linarith)
    exact ⟨step (d,i)+u,mem_insert_of_mem (mem_biUnion.mpr
      ⟨(d,i),mem_univ _,mem_image_of_mem _ m⟩),by rw [← sub_sub];exact z⟩
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.decrease
#print axioms Green27.Repair.Robust.codes

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def count (r : ℕ) := ⌈64*D g s r⌉₊
theorem predict (r : ℕ) {t : ℝ} (q : 0 < t) (m : 0 < nV V) :
    ∃ T : Finset (V → ℝ), T.card ≤ (1+2*Fintype.card V)^count g s r ∧
      ∀ v : V → ℝ, (∀ i, |v i| ≤ t) →
      ∃ u ∈ T, ∀ i, |((op g s)^r) v i-((op g s)^r) u i| ≤ t/8 := by
  let A := D g s r / nV V
  have e := D_lower g s r
  have p : 0 < A := by unfold A;positivity
  have b (i) : energy (row g s r i) ≤ A := by
    unfold A;rw [le_div_iff₀ m,mul_comm]
    exact ((D_spec g s r).mp le_rfl).2 i
  obtain ⟨T,h,k⟩ := codes (row g s r) p q b (count g s r)
  refine ⟨T,h,fun v hv => ?_⟩
  have a : energy v ≤ nV V*t^2 := by
    have u := sum_le_sum (s:=univ) fun i _ => (sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2)
    simpa only [energy,nV,sum_const,nsmul_eq_mul,card_univ] using u
  have l : nV V*t^2 = (64*D g s r)*(t^2/(64*A)) := by
    unfold A;have z : 0 < D g s r := by linarith
    field_simp
  obtain ⟨u,m,z⟩ := k v (a.trans (l.le.trans (mul_le_mul_of_nonneg_right
    (Nat.le_ceil _) (by positivity))))
  exact ⟨u,m,by intro i;have h := z i;rw [pairing,row_apply,map_sub,Pi.sub_apply] at h;exact h⟩
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.predict
