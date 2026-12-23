import Green27.CountClose

/-!
The two endpoints below expose the repair relation without any project
predicate. In particular both universal inputs may coincide. The second
formulation also supplies a witness for the upper bound at every prime.
-/

namespace Green27.Checked

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 2 < p →
      ∀ A : Finset (ZMod p), 2 ≤ A.card →
        (∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
           a+b = u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))) →
        c*(Real.log p)^2 ≤ (A.card : ℝ) := by
  obtain ⟨c,hc,h⟩ := Sparse.fixedLower
  exact ⟨c,hc,fun p hp ho A ha repair => h p hp ho A ⟨ha,repair⟩⟩

theorem allPrimes :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      let Q : Finset (ZMod p) → Prop := fun A => 2 ≤ A.card ∧
        ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
          a+b = u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))
      (∀ A, Q A → c*(Real.log p)^2 ≤ (A.card:ℝ)) ∧
      (∃ A, Q A ∧ (A.card:ℝ) ≤ C*(Real.log p)^2) := by
  obtain ⟨c,pc,l⟩ := Sparse.fixedLower
  obtain ⟨C,pC,u⟩ := Closure.upper_closed
  refine ⟨c,C,pc,pC,?_⟩
  intro p hp ho
  obtain ⟨A,nus,eq⟩ := Closure.attained hp ho
  exact ⟨l p hp ho,A,nus,by rw [eq]; exact u p hp ho⟩

theorem minimum :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      let m : ℕ := sInf {n : ℕ | ∃ A : Finset (ZMod p),
        (2 ≤ A.card ∧ ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
          a+b = u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))) ∧ A.card = n}
      c*(Real.log p)^2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ C*(Real.log p)^2 :=
  Sparse.green27

#check lower
#check allPrimes
#check minimum
#print axioms lower
#print axioms allPrimes
#print axioms minimum

end Green27.Checked
