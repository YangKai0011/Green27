import Green27.Basic
import Mathlib.Data.ZMod.Basic

namespace Green27
variable {K : Type*} [Field K] [DecidableEq K]

def Balanced (C : Finset K) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∃ u ∈ C, ∃ v ∈ C,
    u + v = x + x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x

def WeakTernaryBalanced (C : Finset K) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C,
    u + v + w = x + x + x ∧ ¬ (u = x ∧ v = x ∧ w = x)

theorem samePair_sum {a b c d : K} (h : SamePair a b c d) : a + b = c + d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- The two recombinations can both fail only in the triple-coincidence case. -/
theorem recombination_exception {C : Finset K} {a b c d : K}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (h₁ : SamePair (a+b) (c+d) (a+c) (b+d))
    (h₂ : SamePair (a+b) (c+d) (a+d) (b+c)) :
    ∃ x ∈ C, ∃ y ∈ C, SamePair (a+b) (c+d) (x+x) (x+y) := by
  rcases h₁ with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
    rcases h₂ with ⟨h₂, _⟩ | ⟨h₂, _⟩
  · have hbc : b = c := by linear_combination h₁
    have hbd : b = d := by linear_combination h₂
    subst c; subst d
    exact ⟨b, hb, a, ha, Or.inr ⟨add_comm _ _, rfl⟩⟩
  · have hbc : b = c := by linear_combination h₁
    have had : a = c := by linear_combination h₂
    subst c; subst b
    exact ⟨a, ha, d, hd, Or.inl ⟨rfl, rfl⟩⟩
  · have had : a = d := by linear_combination h₁
    have hbd : b = d := by linear_combination h₂
    subst d; subst b
    exact ⟨a, ha, c, hc, Or.inl ⟨rfl, add_comm _ _⟩⟩
  · have had : a = d := by linear_combination h₁
    have hac : a = c := by linear_combination h₂
    subst d; subst c
    exact ⟨a, ha, b, hb, Or.inr ⟨rfl, rfl⟩⟩

theorem sumset_nus_of_exceptional_repairs {C : Finset K} (hne : C.Nonempty)
    (hex : ∀ x ∈ C, ∀ y ∈ C, ∃ u ∈ Sumset C, ∃ v ∈ Sumset C,
      (x+x)+(x+y)=u+v ∧ ¬ SamePair (x+x) (x+y) u v) :
    NoUniqueSums (Sumset C) := by
  have hR : Repairs (Sumset C) := by
    intro s hs t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hs
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sumset.mp ht
    by_cases h₁ : SamePair (a+b) (c+d) (a+c) (b+d)
    · by_cases h₂ : SamePair (a+b) (c+d) (a+d) (b+c)
      · obtain ⟨x, hx, y, hy, hp⟩ := recombination_exception ha hb hc hd h₁ h₂
        obtain ⟨u, hu, v, hv, heq, hdiff⟩ := hex x hx y hy
        refine ⟨u, hu, v, hv, (samePair_sum hp).trans heq, ?_⟩
        exact fun h => hdiff (samePair_trans (samePair_symm hp) h)
      · exact ⟨a+d, add_mem_sumset ha hd, b+c, add_mem_sumset hb hc,
          by ring, h₂⟩
    · exact ⟨a+c, add_mem_sumset ha hc, b+d, add_mem_sumset hb hd,
        by ring, h₁⟩
  exact ⟨repairs_card_two (sumset_nonempty hne) hR, hR⟩

/-- Appendix A: balanced seeds have NUS sumsets. -/
theorem balanced_sumset_nus {C : Finset K} (hC : Balanced C) :
    NoUniqueSums (Sumset C) := by
  apply sumset_nus_of_exceptional_repairs hC.1
  intro x hx y hy
  obtain ⟨u, hu, v, hv, huv, hne, hux, hvx⟩ := hC.2 x hx
  by_cases huy : u+y = x+x
  · have hvy : v+y ≠ x+x := by
      intro h
      exact hne (add_right_cancel (huy.trans h.symm))
    have hvy' : v+y ≠ x+y := fun h => hvx (add_right_cancel h)
    refine ⟨v+y, add_mem_sumset hv hy, u+x, add_mem_sumset hu hx,
      by linear_combination -huv, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hvy h.symm
    · exact hvy' h.symm
  · have huy' : u+y ≠ x+y := fun h => hux (add_right_cancel h)
    refine ⟨u+y, add_mem_sumset hu hy, v+x, add_mem_sumset hv hx,
      by linear_combination -huv, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact huy h.symm
    · exact huy' h.symm

theorem nus_balanced (htwo : (2 : K) ≠ 0) {C : Finset K} (hC : NoUniqueSums C) :
    Balanced C := by
  refine ⟨nus_nonempty hC, ?_⟩
  intro x hx
  obtain ⟨u, hu, v, hv, hsum, hdiff⟩ := hC.2 x hx x hx
  have hux : u ≠ x := by
    intro h
    have hvx : v = x := by linear_combination -hsum - h
    exact hdiff (Or.inl ⟨h.symm, hvx.symm⟩)
  have hvx : v ≠ x := by
    intro h
    apply hux
    linear_combination -hsum - h
  have huv : u ≠ v := by
    intro h
    have hmul : (2 : K) * (u-x) = 0 := by linear_combination -hsum + h
    have hueq : u = x := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htwo)
    exact hux hueq
  exact ⟨u, hu, v, hv, hsum.symm, huv, hux, hvx⟩

theorem ternary_good_entry (htwo : (2 : K) ≠ 0) (hthree : (3 : K) ≠ 0)
    {x y u v w : K} (hsum : u+v+w=x+x+x)
    (hne : ¬ (u=x ∧ v=x ∧ w=x)) :
    ∃ z, (z=u ∨ z=v ∨ z=w) ∧ z ≠ x ∧ z ≠ x+x-y := by
  by_contra! h
  have hu : u=x ∨ u=x+x-y := by
    by_cases hux : u=x
    · exact Or.inl hux
    · exact Or.inr (h u (Or.inl rfl) hux)
  have hv : v=x ∨ v=x+x-y := by
    by_cases hvx : v=x
    · exact Or.inl hvx
    · exact Or.inr (h v (Or.inr (Or.inl rfl)) hvx)
  have hw : w=x ∨ w=x+x-y := by
    by_cases hwx : w=x
    · exact Or.inl hwx
    · exact Or.inr (h w (Or.inr (Or.inr rfl)) hwx)
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact hne ⟨hu, hv, hw⟩
  all_goals
    rw [hu, hv, hw] at hsum
    have hxy : x=y := by
      first
      | apply sub_eq_zero.mp; linear_combination hsum
      | have hz : (2 : K) * (x-y) = 0 := by linear_combination hsum
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left htwo)
      | have hz : (3 : K) * (x-y) = 0 := by linear_combination hsum
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hthree)
    apply hne
    simp_all

/-- Appendix A: the weak ternary transfer, in any field of characteristic not 2 or 3. -/
theorem weak_ternary_sumset_nus (htwo : (2 : K) ≠ 0) (hthree : (3 : K) ≠ 0)
    {C : Finset K} (hC : WeakTernaryBalanced C) : NoUniqueSums (Sumset C) := by
  apply sumset_nus_of_exceptional_repairs hC.1
  intro x hx y hy
  obtain ⟨u, hu, v, hv, w, hw, hsum, hne⟩ := hC.2 x hx
  obtain ⟨z, hz, hzx, hzy⟩ := ternary_good_entry htwo hthree hsum hne (y := y)
  have hzsum₁ : z+y ≠ x+x := by
    intro h
    apply hzy
    linear_combination h
  have hzsum₂ : z+y ≠ x+y := fun h => hzx (add_right_cancel h)
  have hdiff : ∀ q, ¬ SamePair (x+x) (x+y) (z+y) q := by
    intro q
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hzsum₁ h.symm
    · exact hzsum₂ h.symm
  rcases hz with rfl | rfl | rfl
  · exact ⟨z+y, add_mem_sumset hu hy, v+w, add_mem_sumset hv hw,
      by linear_combination -hsum, hdiff _⟩
  · exact ⟨z+y, add_mem_sumset hv hy, u+w, add_mem_sumset hu hw,
      by linear_combination -hsum, hdiff _⟩
  · exact ⟨z+y, add_mem_sumset hw hy, u+v, add_mem_sumset hu hv,
      by linear_combination -hsum, hdiff _⟩

theorem weak_ternary_sumset_nus_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {C : Finset (ZMod p)} (hC : WeakTernaryBalanced C) : NoUniqueSums (Sumset C) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    omega
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    have := Nat.le_of_dvd (by norm_num : 0 < 3) hd
    omega
  exact weak_ternary_sumset_nus htwo hthree hC

end Green27

#print axioms Green27.balanced_sumset_nus
#print axioms Green27.nus_balanced
#print axioms Green27.weak_ternary_sumset_nus
#print axioms Green27.weak_ternary_sumset_nus_zmod
