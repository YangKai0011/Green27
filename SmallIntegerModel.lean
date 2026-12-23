import Green27.Basic
import Mathlib.Data.ZMod.Basic

namespace Green27.SmallIntegerModel
open Finset
open scoped BigOperators

theorem scaled_sum_bound {ι : Type*} [Fintype ι]
    (p H : ℕ) (hp : 0<p) (hH : 0<H) (z l : ι → ℤ)
    (hz : ∑ i,|z i|≤H) (hl : ∀ i,(4*H : ℤ)*|l i|<p) :
    4*|∑ i,z i*l i|<p := by
  have htri : |∑ i,z i*l i|≤∑ i,|z i| *|l i| := by
    simpa only [abs_mul] using (abs_sum_le_sum_abs (fun i => z i*l i) univ)
  have hscaled : (4*H : ℤ)*|∑ i,z i*l i|≤(H : ℤ)*(p-1) := by
    calc
      (4*H : ℤ)*|∑ i,z i*l i|≤(4*H : ℤ)*(∑ i,|z i| *|l i|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ∑ i,|z i| *((4*H : ℤ)*|l i|) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i,|z i| *((p : ℤ)-1) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (by have := hl i; omega) (abs_nonneg _)
      _ = (∑ i,|z i|)*((p : ℤ)-1) := (sum_mul _ _ _).symm
      _ ≤ (H : ℤ)*((p : ℤ)-1) :=
        mul_le_mul_of_nonneg_right hz (by
          have hpz : (0 : ℤ)<p := by exact_mod_cast hp
          omega)
  have hHz : (0 : ℤ)<H := by exact_mod_cast hH
  nlinarith

theorem no_injective_model {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : NoUniqueSums A) (f : A → ℤ) (hinj : Function.Injective f)
    (hcoll : ∀ a b c d : A, (a : G)+b=c+d → f a+f b=f c+f d) : False := by
  classical
  obtain ⟨a,ha⟩ := nus_nonempty hA
  have hne : (univ : Finset A).Nonempty := ⟨⟨a,ha⟩,mem_univ _⟩
  obtain ⟨a,_,hmax⟩ := (univ : Finset A).exists_max_image f hne
  obtain ⟨c,hc,d,hd,heq,hdiff⟩ := hA.2 a a.property a a.property
  have heqf := hcoll a a ⟨c,hc⟩ ⟨d,hd⟩ heq
  have hfc := hmax ⟨c,hc⟩ (mem_univ _)
  have hfd := hmax ⟨d,hd⟩ (mem_univ _)
  have hca : (⟨c,hc⟩ : A)=a := hinj (by linarith)
  have hda : (⟨d,hd⟩ : A)=a := hinj (by linarith)
  exact hdiff (Or.inl ⟨(congrArg Subtype.val hca).symm,(congrArg Subtype.val hda).symm⟩)

theorem small_divisible_zero {p : ℕ} {r : ℤ}
    (hd : (p : ℤ)∣r) (hr : |r|<p) : r=0 := by
  by_contra hne
  have hh := Int.natAbs_le_of_dvd_ne_zero hd hne
  have hh' : (p : ℤ)≤r.natAbs := by exact_mod_cast hh
  have hh'' : (p : ℤ)≤|r| := by simpa using hh'
  omega

theorem no_small_modular_model {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hA : NoUniqueSums A) (f : A → ℤ)
    (t : ZMod p) (ht : t≠0) (hlabel : ∀ a,(f a : ZMod p)=t*(a : ZMod p))
    (hheight : ∀ a,4*|f a|<p) : False := by
  apply no_injective_model hA f
  · intro a b heq
    apply Subtype.ext
    apply mul_left_cancel₀ ht
    rw [← hlabel a,← hlabel b,heq]
  · intro a b c d heq
    let r := f a+f b-f c-f d
    have hr0 : (r : ZMod p)=0 := by
      dsimp only [r]
      push_cast
      rw [hlabel a,hlabel b,hlabel c,hlabel d]
      linear_combination t*heq
    have hd : (p : ℤ)∣r := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hr0
    have htri : |r|≤|f a|+|f b|+|f c|+|f d| := by
      have h1 := abs_sub (f a+f b-f c) (f d)
      have h2 := abs_sub (f a+f b) (f c)
      have h3 := abs_add_le (f a) (f b)
      dsimp [r]
      linarith
    have hr : |r|<p := by
      have := hheight a
      have := hheight b
      have := hheight c
      have := hheight d
      linarith
    have hz := small_divisible_zero hd hr
    dsimp [r] at hz
    linarith

end Green27.SmallIntegerModel
