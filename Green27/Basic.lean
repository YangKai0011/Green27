import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
Foundational statements for the supplied paper. Unordered pairs are represented
by equality up to permutation; in particular diagonal pairs are not excluded.
No assertion in this file assumes either main theorem of the paper.
-/
namespace Green27

def SamePair {G : Type*} (a b c d : G) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem samePair_refl {G : Type*} (a b : G) : SamePair a b a b :=
  Or.inl ⟨rfl, rfl⟩

theorem samePair_symm {G : Type*} {a b c d : G}
    (h : SamePair a b c d) : SamePair c d a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact samePair_refl _ _
  · exact Or.inr ⟨rfl, rfl⟩

theorem samePair_trans {G : Type*} {a b c d e f : G}
    (h : SamePair a b c d) (k : SamePair c d e f) : SamePair a b e f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SamePair]

section Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Repairs (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    a + b = c + d ∧ ¬ SamePair a b c d

def NoUniqueSums (A : Finset G) : Prop := 2 ≤ A.card ∧ Repairs A

def MinimalNUS (A : Finset G) : Prop :=
  NoUniqueSums A ∧ ∀ B ⊆ A, NoUniqueSums B → A ⊆ B

theorem repairs_card_two {A : Finset G} (hne : A.Nonempty)
    (h : Repairs A) : 2 ≤ A.card := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hc, d, hd, _, hdiff⟩ := h a ha a ha
  by_contra hcard
  have hle : A.card ≤ 1 := by omega
  have hsub := Finset.card_le_one.mp hle
  have hac : a = c := hsub a ha c hc
  have had : a = d := hsub a ha d hd
  exact hdiff (Or.inl ⟨hac, had⟩)

theorem nus_nonempty {A : Finset G} (h : NoUniqueSums A) : A.Nonempty :=
  Finset.card_pos.mp (by have := h.1; omega)

theorem exists_minimal_nus {A : Finset G} (hA : NoUniqueSums A) :
    ∃ B ⊆ A, MinimalNUS B := by
  classical
  let candidates := A.powerset.filter NoUniqueSums
  have hne : candidates.Nonempty := by
    refine ⟨A, ?_⟩
    simp [candidates, hA]
  obtain ⟨B, hB, hmin⟩ := candidates.exists_min_image Finset.card hne
  have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  have hBN : NoUniqueSums B := (Finset.mem_filter.mp hB).2
  refine ⟨B, hBA, hBN, ?_⟩
  intro C hCB hCN
  have hC : C ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hCB.trans hBA), hCN⟩
  have heq : C = B := Finset.eq_of_subset_of_card_le hCB (hmin C hC)
  exact heq ▸ Finset.Subset.refl B

def PreservesCollisions (A : Finset G) (f : G → ℚ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → f a + f b = f c + f d

/-- The maximum-level argument underlying the rational-kernel part of Lemma 2.1. -/
theorem minimal_collision_map_constant {A : Finset G} (hA : MinimalNUS A)
    {f : G → ℚ} (hf : PreservesCollisions A f) :
    ∃ q : ℚ, ∀ a ∈ A, f a = q := by
  classical
  obtain ⟨a₀, ha₀, hmax⟩ := A.exists_max_image f (nus_nonempty hA.1)
  let B := A.filter (fun a => f a = f a₀)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hBne : B.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
  have hBR : Repairs B := by
    intro a ha b hb
    obtain ⟨haA, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hfb⟩ := Finset.mem_filter.mp hb
    obtain ⟨c, hc, d, hd, hsum, hdiff⟩ := hA.1.2 a haA b hbA
    have hfsum := hf a haA b hbA c hc d hd hsum
    have hfc := hmax c hc
    have hfd := hmax d hd
    have heqc : f c = f a₀ := by linarith
    have heqd : f d = f a₀ := by linarith
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, heqc⟩,
      d, Finset.mem_filter.mpr ⟨hd, heqd⟩, hsum, hdiff⟩
  have hBN : NoUniqueSums B := ⟨repairs_card_two hBne hBR, hBR⟩
  have hAB := hA.2 B hBA hBN
  exact ⟨f a₀, fun a ha => (Finset.mem_filter.mp (hAB ha)).2⟩

def Sumset (A : Finset G) : Finset G :=
  A.biUnion fun a => A.image fun b => a + b

@[simp] theorem mem_sumset {A : Finset G} {x : G} :
    x ∈ Sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = x := by
  constructor
  · intro h
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hx
    exact ⟨a, ha, b, hb, heq⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩

theorem add_mem_sumset {A : Finset G} {a b : G} (ha : a ∈ A) (hb : b ∈ A) :
    a + b ∈ Sumset A := mem_sumset.mpr ⟨a, ha, b, hb, rfl⟩

theorem sumset_nonempty {A : Finset G} (h : A.Nonempty) : (Sumset A).Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a + a, add_mem_sumset ha ha⟩

end Additive
end Green27

#print axioms Green27.exists_minimal_nus
#print axioms Green27.minimal_collision_map_constant
