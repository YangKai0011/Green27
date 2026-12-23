import Green27.Basic

/-! A NEW PARTIAL RESULT ONLY. This file does not state or prove the
fixed-constant quadratic lower bound. It reuses the archived NUS definitions.
Two surviving representations of 2x suffice for rational rigidity after
the representation {x,x} is removed. -/

namespace Green27.OmittedDiagonal

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Allowed (x a b : G) : Prop := a ≠ x ∨ b ≠ x

def PreservesExcept (A : Finset G) (x : G) (f : G → ℚ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    Allowed x a b → Allowed x c d → a+b=c+d → f a+f b=f c+f d

def RepairsExcept (A : Finset G) (x : G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Allowed x a b →
    ∃ c ∈ A, ∃ d ∈ A, Allowed x c d ∧ a+b=c+d ∧ ¬ SamePair a b c d

theorem repairsExcept_of_two_survivors {A : Finset G} {x u v r s : G}
    (hA : NoUniqueSums A)
    (hu : u ∈ A) (hv : v ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (huv : Allowed x u v) (hrs : Allowed x r s)
    (huvs : u+v=x+x) (hrss : r+s=x+x)
    (hdiff : ¬ SamePair u v r s) : RepairsExcept A x := by
  intro a ha b hb hab
  obtain ⟨c,hc,d,hd,hsum,hne⟩ := hA.2 a ha b hb
  by_cases hcd : Allowed x c d
  · exact ⟨c,hc,d,hd,hcd,hsum,hne⟩
  · have hcx : c=x := by simpa [Allowed, not_or] using (not_or.mp hcd).1
    have hdx : d=x := by simpa [Allowed, not_or] using (not_or.mp hcd).2
    have habsum : a+b=x+x := by simpa [hcx,hdx] using hsum
    by_cases hauv : SamePair a b u v
    · refine ⟨r,hr,s,hs,hrs,habsum.trans hrss.symm,?_⟩
      intro hars
      exact hdiff (samePair_trans (samePair_symm hauv) hars)
    · exact ⟨u,hu,v,hv,huv,habsum.trans huvs.symm,hauv⟩

theorem value_at_x_is_max {A : Finset G} {x : G}
    (hA : MinimalNUS A) (hx : x ∈ A)
    (hrepair : RepairsExcept A x)
    {f : G → ℚ} (hf : PreservesExcept A x f) :
    ∀ a ∈ A, f a ≤ f x := by
  classical
  obtain ⟨a₀,ha₀,hmax⟩ := A.exists_max_image f (nus_nonempty hA.1)
  have hfx : f a₀ = f x := by
    by_contra hneq
    let B := A.filter (fun a => f a=f a₀)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hBne : B.Nonempty := ⟨a₀,Finset.mem_filter.mpr ⟨ha₀,rfl⟩⟩
    have hnotx : ∀ a ∈ B, a ≠ x := by
      intro a ha hax
      have hfa := (Finset.mem_filter.mp ha).2
      exact hneq (hax ▸ hfa).symm
    have hBR : Repairs B := by
      intro a ha b hb
      have haA := hBA ha
      have hbA := hBA hb
      have hab : Allowed x a b := Or.inl (hnotx a ha)
      obtain ⟨c,hc,d,hd,hcd,hsum,hdiff⟩ := hrepair a haA b hbA hab
      have hfsum := hf a haA b hbA c hc d hd hab hcd hsum
      have hfa := (Finset.mem_filter.mp ha).2
      have hfb := (Finset.mem_filter.mp hb).2
      have hfc := hmax c hc
      have hfd := hmax d hd
      have heqc : f c=f a₀ := by linarith
      have heqd : f d=f a₀ := by linarith
      exact ⟨c,Finset.mem_filter.mpr ⟨hc,heqc⟩,
        d,Finset.mem_filter.mpr ⟨hd,heqd⟩,hsum,hdiff⟩
    have hBN : NoUniqueSums B := ⟨repairs_card_two hBne hBR,hBR⟩
    have hAB := hA.2 B hBA hBN
    exact hnotx x (hAB hx) rfl
  intro a ha
  exact (hmax a ha).trans_eq hfx

theorem constant_of_repairsExcept {A : Finset G} {x : G}
    (hA : MinimalNUS A) (hx : x ∈ A)
    (hrepair : RepairsExcept A x)
    {f : G → ℚ} (hf : PreservesExcept A x f) :
    ∀ a ∈ A, f a=f x := by
  have hneg : PreservesExcept A x (fun a => -f a) := by
    intro a ha b hb c hc d hd hab hcd hsum
    dsimp
    linarith [hf a ha b hb c hc d hd hab hcd hsum]
  have hhi := value_at_x_is_max hA hx hrepair hf
  have hlo := value_at_x_is_max hA hx hrepair hneg
  intro a ha
  have h1 := hhi a ha
  have h2 := hlo a ha
  linarith

/-- If 2x has two different surviving representations besides {x,x},
the restricted collision relations already force constancy. No injective
real model of A\{x} is assumed. This is a qualitative result only. -/
theorem rigidity_of_two_surviving_pairs {A : Finset G} {x u v r s : G}
    (hA : MinimalNUS A) (hx : x ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (huv : Allowed x u v) (hrs : Allowed x r s)
    (huvs : u+v=x+x) (hrss : r+s=x+x)
    (hdiff : ¬ SamePair u v r s)
    {f : G → ℚ} (hf : PreservesExcept A x f) :
    ∀ a ∈ A, f a=f x := by
  exact constant_of_repairsExcept hA hx
    (repairsExcept_of_two_survivors hA.1 hu hv hr hs huv hrs huvs hrss hdiff) hf

#print axioms rigidity_of_two_surviving_pairs

/-- Algebraic component of the NEW universal detecting-gap argument.
If a surviving integral kernel reduces to a nonzero function h vanishing at
x, and two distinct actual labels have the same h-value, then the constants,
h, and the actual label function are linearly independent over the field.
Existence of the primitive integral kernel is proved in the research note,
not postulated as a proof of the main Green27 bound. -/
theorem three_functions_independent
    {K : Type*} [Field K] (A : Set G) (h lab : G → K)
    {x u v w : G} (hx : x ∈ A) (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hxzero : h x=0) (hwnonzero : h w ≠ 0)
    (huveq : h u=h v) (huvlabel : lab u ≠ lab v)
    {a b c : K} (hzero : ∀ z ∈ A, a+b*h z+c*lab z=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hequ := hzero u hu
  have heqv := hzero v hv
  rw [huveq] at hequ
  have hcprod : c*(lab u-lab v)=0 := by linear_combination hequ-heqv
  have hc : c=0 := (mul_eq_zero.mp hcprod).resolve_right (sub_ne_zero.mpr huvlabel)
  have ha : a=0 := by simpa [hxzero,hc] using hzero x hx
  have hbprod : b*h w=0 := by simpa [ha,hc] using hzero w hw
  have hb : b=0 := (mul_eq_zero.mp hbprod).resolve_right hwnonzero
  exact ⟨ha,hb,hc⟩

#print axioms three_functions_independent

end Green27.OmittedDiagonal
