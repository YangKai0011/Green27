import Green27CriticalSharp
import Green27Critical
import Green27Remaining

set_option maxHeartbeats 1400000
namespace Green27.Repair.Divergence
open Finset Green27.Sparse Layers CriticalSharp Filter
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {Q d j : ℕ}

/-- A fixed member of the sequence. The threshold on the subset density
decreases with the index; the example is independent of the density. -/
def Breaks (ω : ℕ → ℝ) (j d : ℕ) (A : Finset G) : Prop :=
  let n := A.card
  j ≤ n ∧ Additive.differences A d ∧
  (d:ℝ)*Real.log n ≤ ω n*Real.sqrt n ∧
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 2 ≤ θ*j →
  ∀ S ⊆ A, θ*n ≤ (S.card:ℝ) →
    let Y := {x | Word S n x}
    Y.Finite ∧ θ*j/4*Real.sqrt n ≤ Real.log ((sumset S n).card:ℝ) ∧
    θ*j/4*Real.sqrt n ≤ Real.log (Y.ncard:ℝ)

def Stage (ω : ℕ → ℝ) (j Q d : ℕ) : Prop :=
  5 ≤ Q ∧ j ≤ Q ∧ 2 ≤ d ∧ j ≤ d ∧ d ≤ (Q-1)/2 ∧
  (d:ℝ)*Real.log (↑(d*Q:ℕ):ℝ) ≤ ω (d*Q)*Real.sqrt ↑(d*Q:ℕ) ∧
  (j:ℝ)*Real.sqrt ↑(d*Q:ℕ) ≤ 2*d*Real.log Q

theorem stage (ω : ℕ → ℝ) (div : Tendsto ω atTop atTop) (jp : 1 ≤ j) (N : ℕ) :
    ∃ Q d : ℕ, Q.Prime ∧ N ≤ Q ∧ Stage ω j Q d := by
  obtain ⟨n₁,h₁⟩ := width_large (b:=1) (by norm_num) le_rfl (j:ℝ)
  obtain ⟨n₂,h₂⟩ := eventual_power (b:=1) (by norm_num) (4*j)
  obtain ⟨n₃,h₃⟩ := eventually_atTop.1 (tendsto_atTop.1 div (2*j))
  obtain ⟨Q,hQ,pr⟩ := Nat.exists_infinite_primes (N+n₁+n₂+n₃+j)
  obtain ⟨a,c,v,t,w⟩ := h₁ Q (by omega)
  obtain ⟨lo,hi,_⟩ := width_scale (b:=1) (by norm_num) le_rfl a v rfl t w
  rw [Real.rpow_one] at lo hi
  let r := width 1 Q
  let d := j^2*r
  have jr : j ≤ r := by exact_mod_cast c
  have rd : r ≤ d := Nat.le_mul_of_pos_left _ (by positivity)
  have v' : 2 ≤ r := v
  have l := h₂ Q (by omega)
  rw [Real.rpow_one] at l
  have rpos : 0 < (r:ℝ) := by positivity
  have jpos : 0 < (j:ℝ) := by positivity
  have qpos : 0 < (Q:ℝ) := by positivity
  have dp : 0 < (d:ℝ) := by positivity
  have eq : (d:ℝ)=(j:ℝ)^2*r := by simp [d]
  have cap : 4*d ≤ Q := by
    have z : 4*(j:ℝ)*r ≤ Real.sqrt ((r:ℝ)*Q) := by
      refine le_trans ?_ lo
      nlinarith [mul_le_mul_of_nonneg_left l rpos.le]
    have s := (Real.le_sqrt (by positivity) (by positivity)).mp z
    have k : 4*(d:ℝ) ≤ Q := by
      rw [eq]
      apply le_of_mul_le_mul_left _ rpos
      linarith only [s,show (0:ℝ) ≤ r*Q by positivity]
    exact_mod_cast k
  have n := Nat.le_mul_of_pos_left Q (by omega : 0 < d)
  have z : Real.sqrt ↑(d*Q:ℕ) = (j:ℝ)*Real.sqrt ((r:ℝ)*Q) := by
    rw [Nat.cast_mul,eq,mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq jpos.le]
  refine ⟨Q,d,pr,by omega,a,by omega,by omega,by omega,by omega,?_,?_⟩
  · have m : Real.log ↑(d*Q:ℕ) ≤ 2*Real.log Q := by
      rw [Nat.cast_mul,Real.log_mul dp.ne' qpos.ne']
      linarith [Real.log_le_log dp (by exact_mod_cast (by omega : d ≤ Q) : (d:ℝ) ≤ Q)]
    refine le_trans (mul_le_mul_of_nonneg_left m dp.le) (le_trans ?_
      (mul_le_mul_of_nonneg_right (h₃ (d*Q) (by omega)) (Real.sqrt_nonneg _)))
    rw [z,eq]
    change (r:ℝ)*Real.log Q ≤ _ at lo
    linarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg (j:ℝ))]
  rw [z,eq]
  change _ ≤ 2*(r:ℝ)*Real.log Q at hi
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (j:ℝ))]

theorem breaks {ω : ℕ → ℝ} (st : Stage ω j Q d) (jp : 1 ≤ j) {A : Finset G}
    (sz : A.card=d*Q) (fr : Additive.differences A d)
    (low : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 2/θ ≤ d → ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
      (θ/2)*d*Real.log Q ≤ Real.log ((sumset S A.card).card:ℝ)) : Breaks ω j d A := by
  obtain ⟨a,b,c,k,w,u,h⟩ := st
  have n : j ≤ A.card := sz.symm ▸ b.trans (Nat.le_mul_of_pos_left Q (by omega : 0<d))
  refine ⟨n,fr,by rw [sz]; exact u,?_⟩
  intro θ tp tu lim S sub dense Y
  have dl : 2/θ ≤ d := (div_le_iff₀ tp).mpr (by nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k : (j:ℝ) ≤ d) tp.le])
  have ll := low θ tp tu dl S sub dense
  have z : θ*j/4*Real.sqrt A.card ≤ Real.log ((sumset S A.card).card:ℝ) := by
    refine le_trans ?_ ll
    rw [sz]
    linarith only [mul_le_mul_of_nonneg_left h tp.le]
  have fin := finite_words S A.card
  refine ⟨fin,z,z.trans ?_⟩
  have inc : (↑(sumset S A.card) : Set _) ⊆ Y := fun x hx => signed_inclusion _ _ x hx
  have bnd := Set.ncard_le_ncard inc fin
  rw [Set.ncard_coe_finset] at bnd
  have card : 0 < (sumset S A.card).card := by
    by_contra! hn
    rw [show (sumset S A.card).card = 0 by omega,Nat.cast_zero,Real.log_zero] at z
    have np : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    exact z.not_gt (by positivity)
  exact Real.log_le_log (by exact_mod_cast card : 0 < ((sumset S A.card).card:ℝ)) (Nat.cast_le.mpr bnd)

def Rich (ω : ℕ → ℝ) (j Q d : ℕ) [Fact Q.Prime] : Prop :=
  let A := set (coeff Q d)
  A.card = d*Q ∧ Breaks ω j d A ∧
  (∃ v, v ≠ 0 ∧ (Selected.freq A v).card=d) ∧
  (1/16:ℝ)*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ) - (Additive.restricted A).card ∧
  ∀ x ∈ A, (1-2/(j:ℝ))*A.card ≤ ((A.filter (Additive.repeated A x)).card:ℝ)

theorem rich {ω : ℕ → ℝ} [Fact Q.Prime] (jp : 1 ≤ j) (st : Stage ω j Q d) :
    Rich ω j Q d := by
  obtain ⟨a,_,v,k,t,_⟩ := id st
  obtain ⟨sz,ds,att,count,_⟩ := prime_layers a v t
  unfold Rich
  intro A
  change A.card=d*Q at sz
  refine ⟨sz,breaks st jp sz ds ?_,att,dense_layers a v t,?_⟩
  · intro θ tp tu l S sub dense
    have h := log_obstruction (c:=coeff Q d) sub tp dense (by simpa using (show 1 ≤ d by omega))
    rw [Fintype.card_fin,ZMod.card] at h
    rw [div_le_iff₀ tp] at l
    rw [sz]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.log_nonneg (show 1 ≤ (Q:ℝ) by exact_mod_cast (by omega : 1 ≤ Q)))) h
  intro x hx
  rw [count x hx,sz]
  apply density_limit (by positivity) v (by omega)
  rw [div_div_eq_mul_div]
  linarith only [show (j:ℝ) ≤ d by exact_mod_cast k]

open Robust.Coding
def Lifted (ω : ℕ → ℝ) (j Q d : ℕ) (G : Type) [AddCommGroup G] [DecidableEq G] :=
  ∃ A : Finset G, specification A Q d ∧ Breaks ω j d A

theorem lifted {ω : ℕ → ℝ} (jp : 1 ≤ j) (st : Stage ω j Q d)
    (ex : ∃ A : Finset G, specification A Q d) : Lifted ω j Q d G := by
  obtain ⟨A,h⟩ := ex
  obtain ⟨a,_,v,k,t,_⟩ := id st
  exact ⟨A,h,breaks st jp h.1 h.2.2.2.1 (fun _ tp tu l _ sub den =>
    lower_transfer a v (by omega) tp tu l h sub den)⟩

/-- One sequence works for every positive relative density, even when ω
oscillates. Integer and prime-field lifts use the very same widths. -/
def ArbitraryFactor : Prop :=
  ∀ ω : ℕ → ℝ, Tendsto ω atTop atTop →
    ∃ q w : ℕ → ℕ, ∀ k : ℕ,
      let Q := q k
      let d := w k
      Q.Prime ∧ Stage ω (k+1) Q d ∧ (∀ [Fact Q.Prime], Rich ω (k+1) Q d) ∧
      Lifted ω (k+1) Q d ℤ ∧
      ∀ p : ℕ, p.Prime → (4*(d*Q)*Q+1)^(d+2) < p → Lifted ω (k+1) Q d (ZMod p)

theorem arbitrary_factor : ArbitraryFactor := by
  intro ω div
  obtain ⟨N,H⟩ := integer_lifts
  choose q w h using fun k : ℕ => stage ω div (show 1 ≤ k+1 by omega) N
  refine ⟨q,w,?_⟩
  intro k Q d
  obtain ⟨pr,n,st⟩ := h k
  haveI : Fact Q.Prime := ⟨pr⟩
  have jp : 1 ≤ k+1 := by omega
  obtain ⟨u,v⟩ := H Q n d st.2.2.1 st.2.2.2.2.1
  refine ⟨pr,st,fun [_] => rich jp st,lifted jp st u,?_⟩
  intro p hp big
  haveI : Fact p.Prime := ⟨hp⟩
  exact lifted jp st (v p big)

theorem eventual_lower {ω : ℕ → ℝ} {θ : ℝ} (tp : 0 < θ) (tu : θ ≤ 1) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (d : ℕ) (A : Finset G), Breaks ω (k+1) d A →
      ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
        C < Real.log ({x | Word S A.card x}.ncard:ℝ) / Real.sqrt A.card := by
  obtain ⟨N,n⟩ := exists_nat_gt (max 2 (4*C)/θ)
  rw [div_lt_iff₀ tp] at n
  apply eventually_atTop.2
  refine ⟨N,?_⟩
  intro k hk G _ _ d A h S sub sz
  have u : max 2 (4*C) < θ*((k+1:ℕ):ℝ) := by
    rw [mul_comm θ]
    exact n.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show N ≤ k+1 by omega)) tp.le)
  have a := h.2.2.2 θ tp tu ((le_max_left _ _).trans u.le) S sub sz
  have p : 0 < A.card := (Nat.succ_pos k).trans_le h.1
  have pp : 0 < Real.sqrt (A.card:ℝ) := by positivity
  exact (lt_div_iff₀ pp).mpr ((mul_lt_mul_of_pos_right
    (show C < θ*((k+1:ℕ):ℝ)/4 by linarith [le_max_right (2:ℝ) (4*C)]) pp).trans_le a.2.2)

end
end Green27.Repair.Divergence
#print axioms Green27.Repair.Divergence.arbitrary_factor
#print axioms Green27.Repair.Divergence.eventual_lower
