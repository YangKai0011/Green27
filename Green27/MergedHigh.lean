import Green27.Basic

/-!
Section 3 of Green27_resolution.tex, local high-endpoint argument.
The four objects are occurrences, not necessarily distinct field values.
This checks the local implications. Construction of the pieces, the graph
and their lift bounds from a general NUS set is a separate task.
-/
namespace Green27.MergedHigh
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two low witnesses cannot be partners. Hence every other occurrence
has a low partner. No assertion about distinct values is needed. -/
theorem four_slots (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    {x y : ι} (ne : x ≠ y) (apart : mate x ≠ y)
    (w : ι) (wx : w ≠ x) (wy : w ≠ y) :
    mate w = x ∨ mate w = y := by
  have rev : mate y ≠ x := by
    intro h
    exact apart (by rw [← h, inv y])
  have inj : mate x ≠ mate y := fun h => ne (inv.injective h)
  have eq : ({x, y, mate x, mate y} : Finset ι) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, n]
    simp [ne, (free x).symm, (free y).symm, apart.symm, rev.symm, inj]
  have mem : w ∈ ({x, y, mate x, mate y} : Finset ι) := by
    rw [eq]; exact mem_univ _
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with h | h | h | h
  · exact (wx h).elim
  · exact (wy h).elim
  · exact Or.inl (by rw [h, inv x])
  · exact Or.inr (by rw [h, inv y])

/-- Room for at most four output occurrences, including any output-only pieces. -/
theorem slot_budget (n : Fintype.card ι = 4) {X Y H : Finset ι}
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H) :
    X.card + Y.card + H.card ≤ 4 := by
  have both : Disjoint (X ∪ Y) H := disjoint_union_left.mpr ⟨xh,yh⟩
  rw [← card_union_of_disjoint xy, ← card_union_of_disjoint both, ← n]
  exact card_le_univ _

/-- A sum near 2M cannot be supplied modulo 1 by a sum of absolute
value at most M+2τ. This also rules out a high piece with no outputs. -/
theorem wrap_gap {τ M T S : ℝ} (ht : 0 ≤ τ) (hM : 100*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-14*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (sm : |S| ≤ M+2*τ) (cong : ∃ z : ℤ, |T-S-(z:ℝ)| ≤ τ) : False := by
  obtain ⟨z,hz⟩ := cong
  obtain ⟨l,u⟩ := abs_le.mp hz
  obtain ⟨s₁,s₂⟩ := abs_le.mp sm
  have a : (0:ℝ) < (z:ℝ) := by linarith
  have b : (z:ℝ) < 1 := by linarith
  have a' : (0:ℤ) < z := by exact_mod_cast a
  have b' : z < (1:ℤ) := by exact_mod_cast b
  omega

/-- X,Y,H are the output positions of the pieces containing x, y, and the
two high inputs together. Some positions may a priori be in none of them.
Live positions are marked by L. The cap for a live H-output is required
only when paired to a low witness from X or Y. -/
theorem merged_shape (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (low : ι → Prop) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, low i)
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, low i)
    (apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j)
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 100*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-14*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (cong : ∃ z : ℤ, |T - (∑ i ∈ H, lift i) - (z:ℝ)| ≤ τ)
    (dead : ∀ i ∈ H, i ∉ L → |lift i| ≤ τ)
    (near : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → low (mate i) → |lift i| ≤ M+τ) :
    ∃ x y, X = {x} ∧ Y = {y} ∧ x ≠ y ∧ mate x ≠ y ∧
      H = {mate x, mate y} ∧ H ⊆ L := by
  have lim := slot_budget n xy xh yh
  have ax := card_pos.mpr nx
  have ay := card_pos.mpr ny
  have ah : H.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    apply wrap_gap ht hM cap lo hi _ cong
    rw [he, sum_empty, abs_zero]
    linarith
  have count := card_pos.mpr ah
  obtain ⟨x,hx,hxl⟩ := lx (by omega)
  obtain ⟨y,hy,hyl⟩ := ly (by omega)
  have sep := apart x hx y hy hxl hyl
  have ne : x ≠ y := fun e => disjoint_left.mp xy hx (e.symm ▸ hy)
  have cover (w : ι) (hw : w ∈ H) : mate w = x ∨ mate w = y := by
    apply four_slots n mate inv free ne sep w
    · exact fun e => disjoint_left.mp xh hx (e ▸ hw)
    · exact fun e => disjoint_left.mp yh hy (e ▸ hw)
  have sub : H ⊆ {mate x, mate y} := by
    intro w hw
    rcases cover w hw with e | e
    · exact mem_insert.mpr (Or.inl (by rw [← e, inv w]))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← e, inv w])))
  have per (i : ι) (hi' : i ∈ H) :
      |lift i| ≤ τ + (if i ∈ L then M else 0) := by
    by_cases hl : i ∈ L
    · rw [if_pos hl, add_comm]
      apply near i hi' hl
      · rcases cover i hi' with e | e
        · rw [e]; exact mem_union_left _ hx
        · rw [e]; exact mem_union_right _ hy
      · rcases cover i hi' with e | e
        · rwa [e]
        · rwa [e]
    · rw [if_neg hl, add_zero]; exact dead i hi' hl
  have many : 2 ≤ (H ∩ L).card := by
    by_contra hsmall
    have h1 : ((H ∩ L).card:ℝ) ≤ 1 := by
      exact_mod_cast (show (H ∩ L).card ≤ 1 by omega)
    have h2 : (H.card:ℝ) ≤ 2 := by exact_mod_cast (show H.card ≤ 2 by omega)
    have bound : |∑ i ∈ H, lift i| ≤ ∑ i ∈ H, (τ + (if i ∈ L then M else 0)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum per)
    rw [sum_add_distrib, ← sum_filter] at bound
    have hf : H.filter (fun i => i ∈ L) = H ∩ L := by ext; simp
    rw [hf, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at bound
    apply wrap_gap ht hM cap lo hi _ cong
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ M),
      mul_le_mul_of_nonneg_right h2 ht]
  have subL : H ∩ L ⊆ H := fun _ h => (mem_inter.mp h).1
  have inc := card_le_card subL
  have heq : H ∩ L = H := eq_of_subset_of_card_le subL (by omega)
  have live : H ⊆ L := by
    intro i hi'
    have : i ∈ H ∩ L := by rwa [heq]
    exact (mem_inter.mp this).2
  refine ⟨x,y,?_,?_,ne,sep,?_,live⟩
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; omega)).symm
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
      (by rw [card_singleton]; omega)).symm
  · apply eq_of_subset_of_card_le sub
    have inj : mate x ≠ mate y := fun e => ne (inv.injective e)
    simp only [card_insert_of_notMem (show mate x ∉ ({mate y} : Finset ι)
      by simpa using inj), card_singleton]
    omega

/-- The maximum argument for a matched pair of outputs. The same
subtraction is used for two whole blocks or for the two low stars.
The upper bounds are ordinary real inequalities. -/
theorem maximal_offsets {G : Type*} [AddCommGroup G] (θ : G → ℝ)
    (inj : Function.Injective θ)
    (lifts : ∀ a b c d : G, a+b=c+d →
       ∃ z : ℤ, θ a + θ b - (θ c + θ d) = (z:ℝ))
    (x y a b u v : G) (sumEq : a+b=u+v)
    (h₁ : |θ (a-x)| < 1/4) (h₂ : |θ (b-y)| < 1/4)
    (h₃ : |θ (u-x)| < 1/4) (h₄ : |θ (v-y)| < 1/4)
    (ma : θ (u-x) ≤ θ (a-x)) (mb : θ (v-y) ≤ θ (b-y)) :
    a = u ∧ b = v := by
  have subeq : (a-x)+(b-y)=(u-x)+(v-y) := by
    rw [sub_add_sub_comm, sub_add_sub_comm u, sumEq]
  obtain ⟨z,hz⟩ := lifts _ _ _ _ subeq
  obtain ⟨l₁,u₁⟩ := abs_lt.mp h₁
  obtain ⟨l₂,u₂⟩ := abs_lt.mp h₂
  obtain ⟨l₃,u₃⟩ := abs_lt.mp h₃
  obtain ⟨l₄,u₄⟩ := abs_lt.mp h₄
  have hzn : (0:ℝ) ≤ (z:ℝ) := by linarith
  have hzp : (z:ℝ) < 1 := by linarith
  have hn : (0:ℤ) ≤ z := by exact_mod_cast hzn
  have hp : z < (1:ℤ) := by exact_mod_cast hzp
  have he : z = 0 := by omega
  rw [he, Int.cast_zero] at hz
  have ax : a-x=u-x := inj (by linarith)
  have by' : b-y=v-y := inj (by linarith)
  constructor
  · simpa using congrArg (fun t => t + x) ax
  · simpa using congrArg (fun t => t + y) by'

/-- Combine the forced slot shape with the maximum argument.
The edge and class assumptions are local obligations for the global
construction. `out i` is the actual point containing output position i.
Distinct slots can represent equal values. -/
theorem no_merged_repair {G V : Type*} [AddCommGroup G]
    (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (cl : ι → V) (high : V → Prop)
    (edge : V → V → Prop) (φ : V → ℝ) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, i ∈ L ∧ ¬high (cl i))
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, i ∈ L ∧ ¬high (cl i))
    (cover : ∀ v w, edge v w → high v ∨ high w)
    (cross : ∀ i ∈ X, ∀ j ∈ Y, i ∈ L → j ∈ L →
      mate i = j → edge (cl i) (cl j))
    (adj : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → mate i ∈ L →
      edge (cl i) (cl (mate i)))
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 100*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-14*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (cong : ∃ z : ℤ, |T - (∑ i ∈ H, lift i) - (z:ℝ)| ≤ τ)
    (dead : ∀ i ∈ H, i ∉ L → |lift i| ≤ τ)
    (repr : ∀ i ∈ H, i ∈ L → |lift i - φ (cl i)| ≤ τ)
    (hstar : ∀ v w, edge v w → high v → ¬high w → |φ v| ≤ M)
    (θ : G → ℝ) (inj : Function.Injective θ)
    (lifts : ∀ a b c d : G, a+b=c+d →
       ∃ z : ℤ, θ a + θ b - (θ c + θ d) = (z:ℝ))
    (x y a b : G) (out : ι → G)
    (repair : ∀ i j, i ≠ j → mate i ≠ j →
      a + b = out i + out j ∧ ¬ SamePair a b (out i) (out j))
    (ha : |θ (a-x)| < 1/4) (hb : |θ (b-y)| < 1/4)
    (mx : ∀ i, X = {i} → mate i ∈ H → mate i ∈ L →
      |θ (out i-x)| < 1/4 ∧ θ (out i-x) ≤ θ (a-x))
    (my : ∀ i, Y = {i} → mate i ∈ H → mate i ∈ L →
      |θ (out i-y)| < 1/4 ∧ θ (out i-y) ≤ θ (b-y)) :
    False := by
  let low := fun i => i ∈ L ∧ ¬high (cl i)
  have apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j := by
    intro i ix j jy il jl ij
    exact (cover _ _ (cross i ix j jy il.1 jl.1 ij)).elim il.2 jl.2
  have near : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → low (mate i) → |lift i| ≤ M+τ := by
    intro i ih il p pl
    have edge' := adj i ih il p pl.1
    have high' := (cover _ _ edge').resolve_right pl.2
    have hφ := hstar _ _ edge' high' pl.2
    obtain ⟨r₁,r₂⟩ := abs_le.mp (repr i ih il)
    obtain ⟨s₁,s₂⟩ := abs_le.mp hφ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,j,xi,yj,ne,sep,he,live⟩ :=
    merged_shape n mate inv free X Y H L low lift xy xh yh nx ny lx ly apart
      ht hM cap lo hi cong dead near
  have mi : mate i ∈ H := by simp [he]
  have mj : mate j ∈ H := by simp [he]
  obtain ⟨ai,ma⟩ := mx i xi mi (live mi)
  obtain ⟨bj,mb⟩ := my j yj mj (live mj)
  obtain ⟨heq,hdiff⟩ := repair i j ne sep
  exact hdiff (Or.inl (maximal_offsets θ inj lifts x y a b _ _ heq ha hb ai bj ma mb))

#print axioms maximal_offsets
#print axioms no_merged_repair

#print axioms four_slots
#print axioms slot_budget
#print axioms wrap_gap
#print axioms merged_shape
end Green27.MergedHigh
