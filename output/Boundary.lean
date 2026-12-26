import Arbitrary
import CriticalConsequences
set_option maxHeartbeats 1400000
namespace Green27.Repair.Boundary
open Finset Green27.Sparse Layers Filter CriticalSharp Divergence Additive
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {Q d j k : ℕ}
def logRatio (A S : Finset G) :=
  Real.log ({x | Word S A.card x}.ncard:ℝ) / Real.sqrt A.card
def ratios (A : Finset G) (θ : ℝ) :=
  (logRatio A) '' {S | S ⊆ A ∧ θ*A.card ≤ (S.card:ℝ)}
def minimum (A : Finset G) (θ : ℝ) := sInf (ratios A θ)

theorem min_attained (A : Finset G) {θ : ℝ} (tu : θ ≤ 1) :
    (∃ S ⊆ A, θ*A.card ≤ (S.card:ℝ) ∧ minimum A θ = logRatio A S) ∧
    minimum A θ ≤ logRatio A A := by
  have full : logRatio A A ∈ ratios A θ :=
    ⟨A,⟨Subset.rfl,mul_le_of_le_one_left (Nat.cast_nonneg _) tu⟩,rfl⟩
  have fin : (ratios A θ).Finite := by
    apply Set.Finite.image
    exact (A.powerset.finite_toSet.subset (fun S h => mem_powerset.mpr h.1))
  have nonempty : (ratios A θ).Nonempty := Set.nonempty_of_mem full
  obtain ⟨t,hm,minimal⟩ := Finset.exists_min_image fin.toFinset id
    ⟨_,fin.mem_toFinset.mpr full⟩
  have mem := fin.mem_toFinset.mp hm
  have h : minimum A θ = t := le_antisymm (csInf_le fin.bddBelow mem)
    (le_csInf nonempty (fun _ hx => minimal _ (fin.mem_toFinset.mpr hx)))
  obtain ⟨S,⟨a,b⟩,e⟩ := mem
  exact ⟨⟨S,a,b,h.trans e.symm⟩,csInf_le fin.bddBelow full⟩

def Dense (A : Finset G) :=
  (1/16:ℝ)*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ) - (restricted A).card
def Partners (A : Finset G) (ε : ℝ) :=
  ∀ x ∈ A, (1-ε)*A.card ≤ ((A.filter (repeated A x)).card:ℝ)
def Maximum (A : Finset G) (d : ℕ) :=
  (∀ v : G, v ≠ 0 → ((A ×ˢ A).filter (fun z => z.1-z.2=v)).card ≤ d) ∧
  ∃ v : G, v ≠ 0 ∧ ((A ×ˢ A).filter (fun z => z.1-z.2=v)).card=d
theorem maximum {A : Finset G} (a : differences A d)
    (b : ∃ v, v ≠ 0 ∧ (Selected.freq A v).card=d) : Maximum A d := by
  obtain ⟨v,n,h⟩ := b
  exact ⟨fun x e => by rw [← Critical.diff_card];exact a _ e,
    v,n,by rw [← Critical.diff_card];exact h⟩

def SharpAtOne : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ θ ε : ℝ, 0 < θ → θ ≤ 1 → 0 < ε →
    ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
    let d := width 1 Q
    let A := Layers.set (Layers.coeff Q d)
    Q ≤ A.card ∧ Dense A ∧ Partners A ε ∧ Maximum A d ∧
    Real.sqrt A.card/(2*Real.log A.card) ≤ d ∧
    (d:ℝ) ≤ 2*Real.sqrt A.card/Real.log A.card ∧
    θ/8 ≤ minimum A θ ∧ minimum A θ ≤ C

theorem sharp_at_one : SharpAtOne := by
  obtain ⟨N,C,n2,cp,u⟩ := Endpoint.upper_n (δ:=1/4) (K:=2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,cp,?_⟩
  intro θ ε tp tu ep
  obtain ⟨M,t⟩ := endpoint_lower θ (min ε (1/2)) tp (by positivity)
  refine ⟨max M N,?_⟩
  intro Q pr h d A
  obtain ⟨m,_,den,ds,att,cmp,pa,lo⟩ := t Q (max_le_iff.mp h).1
  change Q ≤ A.card at m
  change comparable A.card d 1 at cmp
  unfold comparable at cmp
  rw [Real.rpow_one] at cmp
  have l : N ≤ A.card := (max_le_iff.mp h).2.trans m
  have a : 2 ≤ A.card := n2.trans l
  have ln := Real.log_pos (show 1 < (A.card:ℝ) by exact_mod_cast (by omega : 1 < A.card))
  have sq : 0 < Real.sqrt (A.card:ℝ) := by positivity
  have full : Partners A (min ε (1/2)) := pa
  have grow := u _ A d l ds ((le_div_iff₀ ln).mp cmp.2) (fun x hx =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (1/2:ℝ)] :
        (1:ℝ)/4 ≤ 1-min ε (1/2)) (Nat.cast_nonneg A.card)) (full x hx))
  obtain ⟨⟨S,sub,tall,r⟩,ma⟩ := min_attained A tu
  refine ⟨m,den,?_,maximum ds att,cmp.1,cmp.2,?_,ma.trans ((div_le_iff₀ sq).mpr grow)⟩
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (Nat.cast_nonneg _)).trans (full x hx)
  rw [r]
  apply (le_div_iff₀ sq).mpr
  simpa using (lo S sub tall).2

structure Example where
  q : ℕ
  d : ℕ
  prime : q.Prime
instance (v : Example) : Fact v.q.Prime := ⟨v.prime⟩
def points (v : Example) := Layers.set (Layers.coeff v.q v.d)

/-- Both quantified asymptotic statements use a sequence fixed before θ.
The nonzero maximum is computed using ordered pairs. -/
def Beyond : Prop :=
  ∀ ω : ℕ → ℝ, Tendsto ω atTop atTop →
    ∃ v : ℕ → Example, Tendsto (fun i => (points (v i)).card) atTop atTop ∧
    (∀ i, let A := points (v i)
          Dense A ∧ Maximum A (v i).d ∧
            ((v i).d:ℝ) ≤ ω A.card*Real.sqrt A.card/Real.log A.card) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, Partners (points (v i)) ε) ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      Tendsto (fun i => minimum (points (v i)) θ) atTop atTop

theorem beyond : Beyond := by
  intro ω div
  obtain ⟨q,d,h⟩ := arbitrary_factor ω div
  let v : ℕ → Example := fun i => ⟨q i,d i,(h i).1⟩
  letI inst (i : ℕ) : Fact (q i).Prime := ⟨(h i).1⟩
  have rich (i : ℕ) : Rich ω (i+1) (v i).q (v i).d := (h i).2.2.1
  have good (i : ℕ) : Breaks ω (i+1) (v i).d (points (v i)) := (rich i).2.1
  refine ⟨v,tendsto_atTop.2 ?_,?_,?_,?_⟩
  · intro b
    exact eventually_atTop.2 ⟨b,fun i hi => (hi.trans (Nat.le_succ i)).trans (good i).1⟩
  · intro i A
    have m : 5 ≤ A.card := by
      have g : 5 ≤ (v i).q := (h i).2.1.1
      have u : 2 ≤ (v i).d := (h i).2.1.2.2.1
      change (5:ℕ) ≤ (Layers.set (Layers.coeff (v i).q (v i).d)).card
      rw [(rich i).1]
      exact g.trans (Nat.le_mul_of_pos_left _ (by omega))
    have p := Real.log_pos (show (1:ℝ) < A.card by exact_mod_cast (by omega : 1 < A.card))
    exact ⟨(rich i).2.2.2.1,maximum (good i).2.1 (rich i).2.2.1,(le_div_iff₀ p).mpr (good i).2.2.1⟩
  · intro ε ep
    obtain ⟨k,t⟩ := exists_nat_gt (2/ε)
    apply eventually_atTop.2
    refine ⟨k,?_⟩
    intro i hi x hx
    have a : 2/((i+1:ℕ):ℝ) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ep] at t
      linarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (↑(i+1:ℕ):ℝ) by exact_mod_cast (by omega : k ≤ i+1)) ep.le]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left a _) (Nat.cast_nonneg _)).trans
      ((rich i).2.2.2.2 x hx)
  intro θ tp tu
  apply tendsto_atTop.2
  intro C
  refine (eventual_lower (ω:=ω) tp tu C).mono ?_
  intro i hi
  obtain ⟨S,sub,tall,r⟩ := (min_attained (points (v i)) tu).1
  rw [r]
  exact (hi _ _ _ (good i) S sub tall).le

theorem theorem13 : SharpAtOne ∧ Beyond := ⟨sharp_at_one,beyond⟩
end
end Green27.Repair.Boundary
#print axioms Green27.Repair.Boundary.theorem13
