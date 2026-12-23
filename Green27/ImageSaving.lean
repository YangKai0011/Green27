import Green27.SumsetCard

namespace Green27
noncomputable section

theorem image_card_saving {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (f : α → β) (c : β) (hsub : T ⊆ S)
    (hc : ∀ x ∈ T, f x=c) : (S.image f).card ≤ S.card-T.card+1 := by
  have himage : S.image f ⊆ insert c ((S \ T).image f) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases hT : x ∈ T
    · rw [hc x hT]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hT⟩,rfl⟩)
  have h₁ := Finset.card_le_card himage
  have h₂ := Finset.card_insert_le c ((S \ T).image f)
  have h₃ : ((S \ T).image f).card ≤ (S \ T).card := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hsub] at h₃
  omega

end
end Green27
