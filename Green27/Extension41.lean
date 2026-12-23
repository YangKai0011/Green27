import Green27.ExtensionSize

namespace Green27.Sparse
open Finset

open Field
noncomputable section

/-- The ordinary part may use arbitrary centres. Overlaps are allowed.
The first disjunct holds with the two original fine-error lists. -/
def PartialRepresentation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C D S₀ S₁ : Finset G) (h₀ h₁ : ℕ) : Prop :=
  ∀ z ∈ A,
    (∃ u ∈ C, ∃ v ∈ C, ∃ a b, Word S₀ h₀ a ∧ Word S₁ h₁ b ∧ z=u+v+(a+b)) ∨
    (∃ x ∈ D, ∃ a b, Word S₀ h₀ a ∧ Word S₁ h₁ b ∧ z=x+(a+b))

theorem partial_init {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A C D S₀ S₁ : Finset G} {h₀ h₁ : ℕ} (rep : PartialRepresentation A C D S₀ S₁ h₀ h₁)
    (F : Frame G) (hF : F.B = S₀) (hS : F.S = S₁) (b : h₀ ≤ F.b) (c : h₁ ≤ F.s) :
    ∃ R ⊆ D, F.Partial A (insert 0 C) ∅ R 1 := by
  classical
  let R := D.filter (fun x => ∃ z ∈ A, F.Cheap ∅ 1 (z-x))
  have fine {x y a b' : G} (e : x=y+(a+b')) (u : Word S₀ h₀ a) (v : Word S₁ h₁ b') :
      F.Cheap ∅ 1 (x-y) := by
    unfold Frame.Cheap
    simp only [mul_one,union_empty,hF,hS]
    exact ⟨a,b',u.raise b,v.raise c,by rw [e];abel⟩
  refine ⟨R,filter_subset _ _,mem_insert_self _ _,le_rfl,?_,fun _ h => (mem_filter.mp h).2⟩
  intro z hz
  rcases rep _ hz with ⟨u,hu,v,hv,a,b',ha,hb,e⟩|⟨x,hx,a,b',ha,hb,e⟩
  · exact Or.inl ⟨u,mem_insert_of_mem hu,v,mem_insert_of_mem hv,fine e ha hb⟩
  · exact Or.inr ⟨x,mem_filter.mpr ⟨hx,z,hz,fine e ha hb⟩,fine e ha hb⟩

theorem extension_large {p : ℕ} [Fact p.Prime] {A C D S₀ S₁ : Finset (ZMod p)}
    {h₀ h₁ : ℕ} {K : ℝ}
    (s : Scale A.card) (hk : 0 < K) (hK : max K 1 + 200 ≤ (A.card:ℝ)^gap)
    (nus : NoUniqueSums A)
    (hc : (C.card:ℝ) ≤ (A.card:ℝ)^(0.50002:ℝ))
    (hd : (D.card:ℝ) ≤ (A.card:ℝ)^(1-beta))
    (hb : FineBounds A.card S₀.card S₁.card h₀ h₁ K)
    (rep : PartialRepresentation A C D S₀ S₁ h₀ h₁) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  by_contra! large
  let F : Frame (ZMod p) := ⟨S₀,S₁,max h₀ 1,max h₁ 1,by omega,by omega⟩
  obtain ⟨U,sub,st⟩ := partial_init rep F rfl rfl (le_max_left _ _) (le_max_left _ _)
  have allow : Allowance A.card F.B.card F.S.card F.b F.s (max K 1) :=
    standard_bounds hk s.big hb
  obtain ⟨budget,steps,space,_⟩ := Extend.for_rounds s
    ((Nat.cast_le.mpr (card_le_card sub)).trans hd) hc
  have size : (insert 0 C).card ≤ C.card+1 := card_insert_le _ _
  have bu : Mixed.Budget U.card U.card (insert 0 C).card
      (Extend.R A.card) (Extend.Q₁ A.card) (Extend.Q₂ A.card) :=
    { budget with two := size.trans budget.two }
  have ord : ∀ M : Finset (ZMod p), M.card ≤ (∅ : Finset (ZMod p)).card +
      Extend.steps A.card*(17*Extend.R A.card) →
      F.Orders M (1*8^(Extend.steps A.card)) := by
    intro M hm
    rw [one_mul]
    exact Extend.order s hK allow (by positivity) le_rfl (by simpa using hm) large
  obtain ⟨N,R,cost,low,rem⟩ := Frame.Partial.iter nus _ st steps bu ord
  rw [one_mul] at rem
  have amount : ((insert 0 C).card:ℝ)+8 ≤ (A.card:ℝ)^alphabetExp :=
    le_trans (add_le_add (Nat.cast_le.mpr size) le_rfl) space
  obtain ⟨C',hc',words⟩ := rem.finishWords low amount
  have final := Extend.enlarge s allow (by positivity : 0 < 8^(Extend.steps A.card)) le_rfl
    (M:=N) (by simpa using cost)
  have origin : FineBounds A.card F.B.card (F.S ∪ N).card
      (F.b * 8^(Extend.steps A.card)) (F.s * 8^(Extend.steps A.card)) (max K 1+200) := by
    refine ⟨final.marks₀,final.marks₁,?_,?_⟩
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast final.pos₀)).mp final.log₀
    · have log := final.log₁
      rw [← Real.log_rpow s.pos] at log
      exact (Real.log_le_log_iff (by exact_mod_cast final.pos₁)
        (Real.rpow_pos_of_pos s.pos _)).mp log
  have Kpos : (0:ℝ)<max K 1+200 := by linarith [le_max_right K (1:ℝ)]
  have kmax := max_eq_left (show (1:ℝ) ≤ max K 1+200 by linarith [le_max_right K (1:ℝ)])
  exact large.not_ge (alphabet_large s Kpos (by rw [kmax];exact hK) nus hc' origin words)

def Extension41 : Prop :=
  ∀ K : ℝ, 0 < K → ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A C D S₀ S₁ : Finset (ZMod p), ∀ h₀ h₁ : ℕ,
      NoUniqueSums A →
      (C.card:ℝ) ≤ (A.card:ℝ)^(0.50002:ℝ) →
      (D.card:ℝ) ≤ (A.card:ℝ)^(1-beta) →
      FineBounds A.card S₀.card S₁.card h₀ h₁ K →
      PartialRepresentation A C D S₀ S₁ h₀ h₁ →
      Real.log p ≤ B * Real.sqrt A.card

theorem extension41 : Extension41 := by
  intro K hk
  obtain ⟨N,large⟩ := Scale.huge_for (max K 1+200)
  let c : ℝ := 3+4*Real.log 128
  have cpos : 0 < c := by
    unfold c; linarith [Real.log_pos (by norm_num : (1:ℝ)<128)]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c+N*Real.log 4,by positivity,?_⟩
  intro p hp _ A C D S₀ S₁ h₀ h₁ nus hc hd hb rep
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : N ≤ A.card
  · obtain ⟨s,hk'⟩ := large _ hn
    exact (extension_large s hk hk' nus hc hd hb rep).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  have hle : (A.card:ℝ) ≤ N := by exact_mod_cast le_of_not_ge hn
  have hA : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from le_trans (by decide) nus.1)
  have hs : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt hA
  calc
    _ ≤ (A.card:ℝ)*Real.log 4 := Green27.Closure.elementary_log hp nus
    _ ≤ (N:ℝ)*Real.log 4 := mul_le_mul_of_nonneg_right hle h4.le
    _ ≤ c+N*Real.log 4 := le_add_of_nonneg_left cpos.le
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ c+N*Real.log 4 by positivity)
end

#print Green27.Sparse.Extension41
#print axioms Green27.Sparse.extension41

end Green27.Sparse
