import Green27.BinarySeed

namespace Green27
noncomputable section

theorem binarySeed_balanced {p : ℕ} [Fact p.Prime] (hp : 2 < p) : Balanced (binarySeed p) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    omega
  have hposcert (x : ZMod p) (hx : x ∈ binaryPositive p) :
      ∃ u ∈ binarySeed p, ∃ v ∈ binarySeed p, u+v=x+x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,v,hv,hs,hu'⟩ := binary_positive_midpoint hp (Finset.mem_Icc.mp hj)
    have hn := midpoint_nontrivial_of_first htwo hs hu'
    exact ⟨u,hu,v,hv,hs,hn.1,hu',hn.2⟩
  refine ⟨⟨0,binarySeed_zero_mem p⟩,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have h1 := binarySeed_one_mem (by omega : 2 ≤ p)
    have hs : (1 : ZMod p)+(-1)=0+0 := by ring
    have hn := midpoint_nontrivial_of_first htwo hs (by exact one_ne_zero)
    exact ⟨1,h1,-1,binarySeed_neg_mem h1,hs,hn.1,one_ne_zero,hn.2⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hposcert x hx
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,v,hv,hs,huv,huy,hvy⟩ := hposcert y hy
    refine ⟨-u,binarySeed_neg_mem hu,-v,binarySeed_neg_mem hv,?_,?_,?_,?_⟩
    · linear_combination -hs
    · exact fun h => huv (neg_injective h)
    · exact fun h => huy (neg_injective h)
    · exact fun h => hvy (neg_injective h)

theorem binaryPositive_nonzero {p : ℕ} (hp : 2 ≤ p) {x : ZMod p} (hx : x ∈ binaryPositive p) : x ≠ 0 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact binaryPrefix_mod_ne_zero hp (Finset.mem_Icc.mp hj)

theorem binaryPositive_ne_neg {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {x y : ZMod p} (hx : x ∈ binaryPositive p) (hy : y ∈ binaryPositive p) : x ≠ -y := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_Icc.mp hk
  have hjpos := binaryPrefix_pos (by omega : 0 < p) hj'.2
  have hkpos := binaryPrefix_pos (by omega : 0 < p) hk'.2
  have hjhalf := binaryPrefix_le_half hj'.1 (p := p)
  have hkhalf := binaryPrefix_le_half hk'.1 (p := p)
  have hmod : p%2=1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hpos : 0 < binaryPrefix p j+binaryPrefix p k := by omega
  have hlt : binaryPrefix p j+binaryPrefix p k < p := by omega
  intro h
  have hz : ((binaryPrefix p j+binaryPrefix p k : ℕ) : ZMod p)=0 := by push_cast; rw [h]; ring
  exact Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff _ p).mp hz)

theorem binaryPositive_card {p : ℕ} (hp : 2 ≤ p) : (binaryPositive p).card=Nat.log 2 p := by
  unfold binaryPositive
  rw [Finset.card_image_of_injOn]
  · simp
  · intro j hj k hk heq
    exact binaryPrefix_mod_injective hp (Finset.mem_Icc.mp hj) (Finset.mem_Icc.mp hk) heq

theorem binarySeed_card {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (binarySeed p).card=2*Nat.log 2 p+1 := by
  have h0 : (0 : ZMod p) ∉ binaryPositive p ∪ (binaryPositive p).image Neg.neg := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact binaryPositive_nonzero (by omega : 2 ≤ p) h rfl
    · obtain ⟨x,hx,hx0⟩ := Finset.mem_image.mp h
      exact binaryPositive_nonzero (by omega : 2 ≤ p) hx (neg_eq_zero.mp hx0)
  have hdis : Disjoint (binaryPositive p) ((binaryPositive p).image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro x hx hneg
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hneg
    exact binaryPositive_ne_neg hp hx hy heq.symm
  unfold binarySeed
  rw [Finset.card_insert_of_notMem h0,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ neg_injective,binaryPositive_card (by omega : 2 ≤ p)]
  omega

end
end Green27

