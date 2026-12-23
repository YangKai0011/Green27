import Green27.BinaryArithmetic

namespace Green27
noncomputable section

def binaryPositive (p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 (Nat.log 2 p)).image (fun j => (binaryPrefix p j : ZMod p))

def binarySeed (p : ℕ) : Finset (ZMod p) := insert 0 (binaryPositive p ∪ (binaryPositive p).image Neg.neg)

theorem binarySeed_zero_mem (p : ℕ) : (0 : ZMod p) ∈ binarySeed p := Finset.mem_insert_self _ _

theorem binaryPositive_subset_seed (p : ℕ) : binaryPositive p ⊆ binarySeed p :=
  Finset.subset_union_left.trans (Finset.subset_insert _ _)

theorem binarySeed_neg_mem {p : ℕ} {x : ZMod p} (hx : x ∈ binarySeed p) : -x ∈ binarySeed p := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simpa using binarySeed_zero_mem p
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa using binaryPositive_subset_seed p hy

theorem binarySeed_one_mem {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ∈ binarySeed p := by
  apply binaryPositive_subset_seed p
  apply Finset.mem_image.mpr
  refine ⟨Nat.log 2 p,Finset.mem_Icc.mpr ⟨binary_log_pos hp,le_refl _⟩,?_⟩
  rw [binaryPrefix_last (by omega),Nat.cast_one]

theorem binaryPrefix_mod_ne_zero {p j : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j ∧ j ≤ Nat.log 2 p) :
    (binaryPrefix p j : ZMod p) ≠ 0 := by
  have hpos := binaryPrefix_pos (by omega : 0 < p) hj.2
  have hhalf := binaryPrefix_le_half hj.1 (p := p)
  have hlt : binaryPrefix p j < p := by omega
  intro hz
  have h := (ZMod.natCast_eq_zero_iff _ p).mp hz
  exact (Nat.not_dvd_of_pos_of_lt hpos hlt) h

theorem binaryPrefix_mod_injective {p : ℕ} (hp : 2 ≤ p) :
    Set.InjOn (fun j => (binaryPrefix p j : ZMod p)) (Set.Icc 1 (Nat.log 2 p)) := by
  intro j hj k hk heq
  have hjlt : binaryPrefix p j < p := by have := binaryPrefix_le_half hj.1 (p := p); omega
  have hklt : binaryPrefix p k < p := by have := binaryPrefix_le_half hk.1 (p := p); omega
  have h := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hjlt,ZMod.val_natCast_of_lt hklt] at h
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have := binaryPrefix_strict (by omega : 0 < p) hjk hk.2
    omega
  · rfl
  · have := binaryPrefix_strict (by omega : 0 < p) hkj hj.2
    omega

theorem midpoint_nontrivial_of_first {K : Type*} [Field K] (htwo : (2 : K) ≠ 0)
    {x u v : K} (hs : u+v=x+x) (hu : u ≠ x) : u ≠ v ∧ v ≠ x := by
  have hv : v ≠ x := by intro h; apply hu; linear_combination hs-h
  refine ⟨?_,hv⟩
  intro huv
  have hh : (2 : K)*(u-x)=0 := by linear_combination hs+huv
  exact hu (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left htwo))

theorem binary_positive_midpoint {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {j : ℕ} (hj : 1 ≤ j ∧ j ≤ Nat.log 2 p) :
    ∃ u ∈ binarySeed p, ∃ v ∈ binarySeed p,
      u+v=(binaryPrefix p j : ZMod p)+(binaryPrefix p j : ZMod p) ∧ u ≠ (binaryPrefix p j : ZMod p) := by
  let k := j-1
  let q := binaryPrefix p k
  let r := q%2
  have hkj : k+1=j := by dsimp [k]; omega
  have hs := binaryPrefix_step p k
  rw [hkj] at hs
  have hqmem : (q : ZMod p) ∈ binarySeed p := by
    by_cases hk : k=0
    · have heq : q=p := by simp [q,hk,binaryPrefix_zero]
      simpa [heq] using binarySeed_zero_mem p
    · apply binaryPositive_subset_seed p
      exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
  have hrmem : -(r : ZMod p) ∈ binarySeed p := by
    have hr : r=0 ∨ r=1 := by dsimp [r]; omega
    rcases hr with hr | hr
    · rw [hr]
      simpa using binarySeed_zero_mem p
    · rw [hr]
      simpa using binarySeed_neg_mem (binarySeed_one_mem (by omega : 2 ≤ p))
  have hne : (q : ZMod p) ≠ (binaryPrefix p j : ZMod p) := by
    by_cases hk : k=0
    · have heq : q=p := by simp [q,hk,binaryPrefix_zero]
      simpa [heq,eq_comm] using binaryPrefix_mod_ne_zero (by omega : 2 ≤ p) hj
    · intro he
      have h := binaryPrefix_mod_injective (by omega : 2 ≤ p)
        (show k ∈ Set.Icc 1 (Nat.log 2 p) from ⟨by omega,by omega⟩) hj he
      omega
  refine ⟨(q : ZMod p),hqmem,-(r : ZMod p),hrmem,?_,hne⟩
  have hcast : (q : ZMod p)=2*(binaryPrefix p j : ZMod p)+(r : ZMod p) := by
    dsimp [q,r]
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) hs
    push_cast at hh
    exact hh
  linear_combination hcast

end
end Green27
