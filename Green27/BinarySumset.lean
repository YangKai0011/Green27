import Green27.BinaryBalance
import Green27.ImageSaving

namespace Green27
noncomputable section

def binaryZeroPairs (p : ℕ) : Finset (Sym2 (ZMod p)) :=
  insert s(0,0) ((binaryPositive p).image (fun x => s(x,-x)))

theorem binaryZeroPairs_card {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (binaryZeroPairs p).card=Nat.log 2 p+1 := by
  have hnot : s((0 : ZMod p),0) ∉ (binaryPositive p).image (fun x => s(x,-x)) := by
    intro h
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp h
    have hh := (Sym2.mk_eq_mk_iff (p := (x,-x)) (q := (0,0))).mp heq
    rcases hh with hh | hh
    · exact binaryPositive_nonzero (by omega : 2 ≤ p) hx (congrArg Prod.fst hh)
    · exact binaryPositive_nonzero (by omega : 2 ≤ p) hx (congrArg Prod.fst hh)
  have hinj : Set.InjOn (fun x : ZMod p => s(x,-x)) (binaryPositive p) := by
    intro x hx y hy heq
    rcases (Sym2.mk_eq_mk_iff (p := (x,-x)) (q := (y,-y))).mp heq with h | h
    · exact congrArg Prod.fst h
    · exact False.elim (binaryPositive_ne_neg hp hx hy (congrArg Prod.fst h))
  unfold binaryZeroPairs
  rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj,
    binaryPositive_card (by omega : 2 ≤ p)]

theorem binaryZeroPairs_subset (p : ℕ) : binaryZeroPairs p ⊆ (binarySeed p).sym2 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Finset.mk_mem_sym2_iff.mpr ⟨binarySeed_zero_mem p,binarySeed_zero_mem p⟩
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    have hx' := binaryPositive_subset_seed p hx
    exact Finset.mk_mem_sym2_iff.mpr ⟨hx',binarySeed_neg_mem hx'⟩

theorem binaryZeroPairs_sum (p : ℕ) : ∀ q ∈ binaryZeroPairs p, symmetricPairSum q=0 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · simp [symmetricPairSum]
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    simp [symmetricPairSum]

theorem binary_sumset_card_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (Sumset (binarySeed p)).card ≤ 2*(Nat.log 2 p)^2+2*Nat.log 2 p+1 := by
  have h := image_card_saving (binarySeed p).sym2 (binaryZeroPairs p) symmetricPairSum 0
    (binaryZeroPairs_subset p) (binaryZeroPairs_sum p)
  rw [← sumset_eq_symmetric_image,Finset.card_sym2,binarySeed_card hp,binaryZeroPairs_card hp] at h
  let L := Nat.log 2 p
  have hL : 1 ≤ L := binary_log_pos (by omega : 2 ≤ p)
  change (Sumset (binarySeed p)).card ≤ (Nat.choose (2*L+1+1) 2)-(L+1)+1 at h
  rw [Nat.choose_two_right] at h
  have heq : 2*L+1+1-1=2*L+1 := by omega
  rw [heq] at h
  have hdiv := Nat.div_mul_le_self ((2*L+1+1)*(2*L+1)) 2
  have hlo : L+1 ≤ ((2*L+1+1)*(2*L+1))/2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    nlinarith
  have hcard : (Sumset (binarySeed p)).card+L ≤ ((2*L+1+1)*(2*L+1))/2 := by omega
  change (Sumset (binarySeed p)).card ≤ 2*L^2+2*L+1
  nlinarith only [hdiv,hcard]

theorem binary_sumset_card_le_prime {p : ℕ} [Fact p.Prime] :
    (Sumset (binarySeed p)).card ≤ p := by
  have h := Finset.card_le_univ (Sumset (binarySeed p))
  simpa only [ZMod.card] using h

theorem all_odd_prime_binary_construction {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Balanced (binarySeed p) ∧ (binarySeed p).card=2*Nat.log 2 p+1 ∧
    NoUniqueSums (Sumset (binarySeed p)) ∧
    (Sumset (binarySeed p)).card ≤ min p (2*(Nat.log 2 p)^2+2*Nat.log 2 p+1) := by
  exact ⟨binarySeed_balanced hp,binarySeed_card hp,balanced_sumset_nus (binarySeed_balanced hp),
    le_min binary_sumset_card_le_prime (binary_sumset_card_bound hp)⟩

end
end Green27

