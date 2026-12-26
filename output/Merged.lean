import Boundary
import Details
import Lifted
import ReductionMod
import Green27Rectangle
set_option maxHeartbeats 1200000
namespace Green27.Repair.Merged
open Finset Green27.Sparse Selected Additive Module
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def count (A : Finset G) (v : G) := ((A ×ˢ A).filter fun z => z.1-z.2=v).card
def R (A : Finset G) := (((A ×ˢ A).image fun z => z.1-z.2).erase 0).sup (count A)

theorem maximum_iff (A : Finset G) (r : ℕ) : R A ≤ r ↔ ∀ v ≠ (0:G), count A v ≤ r := by
  unfold R
  rw [Finset.sup_le_iff]
  constructor
  · intro h v ne
    by_cases hv : 0 < count A v
    · obtain ⟨z,hz⟩ := card_pos.mp hv
      exact h v (mem_erase.mpr ⟨ne,mem_image.mpr ⟨z,mem_filter.mp hz⟩⟩)
    omega
  exact fun h v hv => h v (mem_erase.mp hv).1

theorem correct (A : Finset G) : differences A (R A) := by
  intro v ne
  rw [Critical.diff_card]
  exact (maximum_iff A _).mp le_rfl v ne

theorem attained {A : Finset G} {r : ℕ} (t : Boundary.Maximum A r) : R A = r := by
  obtain ⟨v,n,h⟩ := t.2
  exact le_antisymm ((maximum_iff A _).mpr t.1)
    (h ▸ ((maximum_iff A _).mp le_rfl v n : ((A ×ˢ A).filter fun z => z.1-z.2=v).card ≤ R A))

/-- The selected set is bound outside all lengths, primes and test subsets. -/
def Profile (δ K C : ℝ) (A B : Finset G) :=
  let n := A.card
  let d := finrank ℤ (U₂ B)
  simultaneous n (R A) C B ∧
  (∀ h : ℕ, 1 ≤ h →
    let Y : Set G := {x | ∃ w : B → ℤ, (∑ i, (w i).natAbs) ≤ h ∧ (∑ i : B, w i • i.val) = x}
    Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤ C*Real.sqrt n+C*R A*Real.log (2*h:ℝ)) ∧
  Real.log ({x | Word B n x}.ncard:ℝ) ≤ C*(1+2*K)*Real.sqrt n ∧
  (d:ℝ) ≤ 48/δ*R A ∧
  (∀ p : ℕ, p.Prime →
    let m := (homs B (ZMod p)).ncard
    p^d ≤ m ∧ (m:ℝ) ≤ (p:ℝ)^d*Real.exp (C*Real.sqrt n) ∧
      (Real.exp (C*Real.sqrt n) < p → m=p^d)) ∧
  (∀ D ⊆ B, dissociated D → (D.card:ℝ) ≤ C*(1+2*K)/Real.log 2*Real.sqrt n) ∧
  (∀ D ⊆ B, minimal D → Finite (generated D) ∧
    (Nat.card (generated D):ℝ) ≤ Real.exp (C*Real.sqrt n)) ∧
  (Finite G → balanced B → Real.log ((Nat.card G).minFac:ℝ) ≤ C*Real.sqrt n)

theorem assemble {A B : Finset G} {δ K C : ℝ}
    (cp : 0 < C) (m : 2 ≤ A.card) (up : (R A:ℝ)*Real.log A.card ≤ K*Real.sqrt A.card)
    (sub : B ⊆ A) (z : Endpoint.Strong δ A.card (R A) C B) : Profile δ K C A B := by
  have h := z.1
  refine ⟨h,h.1,((h.1 _ (by omega : 1 ≤ A.card)).2.trans (Endpoint.absorb_log cp m up)),z.2,
    ?_,fun D d a => Endpoint.dissociated_limit h cp m up (card_le_card sub) d a,
    fun D d a => balanced_bound a d h,?_⟩
  · intro p pr
    haveI : Fact p.Prime := ⟨pr⟩
    exact freiman_count h p
  intro i b
  exact least_prime b h

def Theorem12 : Prop :=
  ∀ δ K : ℝ, 0 < δ → δ < 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      let n := A.card
      N ≤ n → (R A:ℝ)*Real.log n ≤ K*Real.sqrt n →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(A.offDiag.image (fun z => z.1+z.2)).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ Profile δ K C A B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (repeated A x)).card:ℝ)) → Profile δ K C A A))

theorem theorem12 : Theorem12 := by
  intro δ K dp du kp
  obtain ⟨N,C,n2,cp,t⟩ := Endpoint.joint δ K dp du kp
  refine ⟨N,C,n2,cp,?_⟩
  intro G _ _ A n m up
  obtain ⟨g,l⟩ := t G A (R A) m (correct A) up
  constructor
  · intro den
    obtain ⟨B,sub,sz,q⟩ := g den
    exact ⟨B,sub,sz,assemble cp (n2.trans m) up sub q⟩
  exact fun hf => assemble cp (n2.trans m) up Subset.rfl (l hf)

theorem headlines : Green27.Closure.Theorem11 ∧ RepairTreeTarget ∧ Theorem12 ∧
    Boundary.SharpAtOne ∧ Boundary.Beyond :=
  ⟨Rectangle.Exact.prime_field,repair_tree,theorem12,Boundary.theorem13⟩

end
end Green27.Repair.Merged
#print axioms Green27.Repair.Merged.headlines
#print axioms Green27.Repair.Merged.attained
