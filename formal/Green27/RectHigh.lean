import Green27.RectSplit

/- Quantitative sharpening of the finite four-slot argument from the
base proof. The two selected heights are at least M-2τ each. -/
namespace Green27.MergedHigh
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem sharp_wrap_gap {τ M T S : ℝ} (ht : 0 ≤ τ) (hM : 10*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-4*τ ≤ T) (hi : T ≤ 2*M+2*τ)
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
theorem sharp_merged_shape (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (low : ι → Prop) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, low i)
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, low i)
    (apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j)
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 10*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-4*τ ≤ T) (hi : T ≤ 2*M+2*τ)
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
    apply sharp_wrap_gap ht hM cap lo hi _ cong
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
    apply sharp_wrap_gap ht hM cap lo hi _ cong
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

theorem sharp_no_merged_repair {G V : Type*} [AddCommGroup G]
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
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 10*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-4*τ ≤ T) (hi : T ≤ 2*M+2*τ)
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
    sharp_merged_shape n mate inv free X Y H L low lift xy xh yh nx ny lx ly apart
      ht hM cap lo hi cong dead near
  have mi : mate i ∈ H := by simp [he]
  have mj : mate j ∈ H := by simp [he]
  obtain ⟨ai,ma⟩ := mx i xi mi (live mi)
  obtain ⟨bj,mb⟩ := my j yj mj (live mj)
  obtain ⟨heq,hdiff⟩ := repair i j ne sep
  exact hdiff (Or.inl (maximal_offsets θ inj lifts x y a b _ _ heq ha hb ai bj ma mb))
end Green27.MergedHigh

namespace Green27.Sparse
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Chart
variable (d : Chart G)
theorem sharp_no_stars (sp : d.Split) {t : Turn G} {τ M : ℝ}
    (test : d.Test t τ) (cv : d.Covers)
    (ht : 0 ≤ τ) (large : 10*τ < M) (cap : M ≤ 1/100)
    (hm : ∀ w ∈ d.incident, |t.f w| ≤ M)
    {x y h k a b : G} (sx : d.Star t x h a) (sy : d.Star t y k b)
    (lh : M-2*τ ≤ t.f h) (lk : M-2*τ ≤ t.f k)
    (far : y ∉ d.N₄ x) (fy : y ∉ d.N₄ h) (fx : x ∉ d.N₄ k) :
    False := by
  have tiny : τ ≤ 1/100 := by linarith
  obtain ⟨u,v,hu,hv,he,hd⟩ := d.alternative sx.point.1 sy.point.1
  obtain ⟨p⟩ := sp a b x h y k u v sx.edge sy.edge sx.point sy.point hu hv he hd
  have nxh : h ∉ d.N x := fun q => d.far₂ sx.edge (d.sub₂ _ q)
  have nyk : k ∉ d.N y := fun q => d.far₂ sy.edge (d.sub₂ _ q)
  have red {x y : G} (ne : y ∉ d.N₄ x) : y ∉ d.N x := fun q =>
    ne (d.sub₄ _ (d.sub₂ _ q))
  have a0 (j : Slot) (hj : p.pin 0 = p.pin j) : j = 0 := by
    have e := p.linked 0 j hj
    fin_cases j
    · rfl
    · exact (nxh e).elim
    · exact (red far e).elim
    · exact (red fx (d.sym e)).elim
  have a2 (j : Slot) (hj : p.pin 2 = p.pin j) : j = 2 := by
    have e := p.linked 2 j hj
    fin_cases j
    · exact (red far (d.sym e)).elim
    · exact (red fy (d.sym e)).elim
    · rfl
    · exact (nyk e).elim
  have ax : d.Alone (d.val u v) x (p.part 0) := p.only_input 0 a0
  have ay : d.Alone (d.val u v) y (p.part 2) := p.only_input 2 a2
  obtain ⟨H,hx,hy,price,Hpart⟩ := p.combine a0 a2
  let l := d.val u v
  let L := univ.filter (fun i => l i ∈ d.C)
  have memL (i : Slot) : i ∈ L ↔ l i ∈ d.C := by simp [L]
  have mx (s : Finset Slot) (z : G) (q : d.Alone l z s) (unpaid : ¬d.Paid z)
      (hc : s.card ≤ 2) : ∃ i ∈ s, i ∈ L ∧ ¬d.High (l i) := by
    obtain ⟨i,hi,e1,e2⟩ := q.low unpaid (d.val_ok hu hv) hc
    exact ⟨i, hi, (memL i).mpr e1, e2⟩
  have separated (i : Slot) (hi : i ∈ H) (li : i ∈ L)
      (j : Slot) (hj : j ∈ p.part 0 ∪ p.part 2) (lj : j ∈ L) :
      l i ∉ d.N₂ (l j) := by
    have h := Hpart i hi ((memL i).mp li)
    rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
    · change l i = _ ∨ l i = _ at h₁
      rcases mem_union.mp hj with hj|hj
      · have e : l j = x := Alone.single d ax h₂ hj
        rw [e]
        rcases h₁ with heq | heq <;> rw [heq]
        · exact d.far₂ sx.edge
        · exact fun a => fx (d.sub₄ _ (d.sym₂ a))
      · have e : l j = y := Alone.single d ay h₃ hj
        rw [e]
        rcases h₁ with heq | heq <;> rw [heq]
        · exact fun a => fy (d.sub₄ _ (d.sym₂ a))
        · exact d.far₂ sy.edge
    · rcases mem_union.mp hj with hj|hj
      · exact fun a => d.apart fx h₂ (ax.link j hj ((memL j).mp lj)) (d.sym₂ a)
      · exact fun a => d.apart fy h₁ (ay.link j hj ((memL j).mp lj)) (d.sym₂ a)
  have move (i : Slot) (hi : i ∈ H) (li : i ∈ L)
      (hj : mate4 i ∈ p.part 0 ∪ p.part 2) (lj : mate4 i ∈ L) :
      (l i, l (mate4 i)) ∈ d.E :=
    (d.atSlot hu hv i).edge ((memL i).mp li) ((memL _).mp lj)
      (fun a => separated i hi li _ hj lj (d.sym₂ a))
  have onStar (z w o : G) (S : d.Star t z w o) (s : Finset Slot)
      (A : d.Alone l z s) (sub : s ⊆ p.part 0 ∪ p.part 2)
      (i : Slot) (eq : s = {i}) (hi : mate4 i ∈ H) (li : mate4 i ∈ L) :
      |t.f (output u v i-z)| < 1/4 ∧ t.f (output u v i-z) ≤ t.f (o-z) := by
    have e : l i = z := A.matchOne i eq
    have hz := (memL i).mpr (e.symm ▸ d.vert S.edge)
    have sep := separated _ hi li i (sub (by simp [eq])) hz
    have inc : d.At (output u v i) z (l (mate4 i)) := e ▸ d.atSlot hu hv i
    have ed := inc.edge (d.vert S.edge) ((memL _).mp li) (by rwa [e] at sep)
    exact ⟨(d.star_offset test tiny cv S.xlow ed inc).2,S.top _ _ ed inc⟩
  have hiH : h ∈ d.incident :=
    d.incident_iff.mpr ⟨(cv sx.edge).resolve_left sx.xlow, x,sx.edge,sx.xlow⟩
  have hiK : k ∈ d.incident :=
    d.incident_iff.mpr ⟨(cv sy.edge).resolve_left sy.xlow, y,sy.edge,sy.xlow⟩
  have mh := (abs_le.mp (hm _ hiH)).2
  have mk := (abs_le.mp (hm _ hiK)).2
  apply MergedHigh.sharp_no_merged_repair (ι:=Slot) (by decide) mate4 mate_invol mate_free
    (p.part 0) (p.part 2) H L l d.High (fun v w => (v,w) ∈ d.E)
    t.f (fun i => t.f (l i))
    (p.disjoint (i:=0) (j:=2) (red far)) hx hy ax.ne ay.ne
    (mx _ _ ax sx.unpaid) (mx _ _ ay sy.unpaid) (fun _ _ e => cv e) _ move
    ht large cap (T:=t.f h+t.f k) (by linarith) (by linarith)
    (t.piece_bound H l h k (test.2.1 _ price)) _ _ _
    t.f t.inj t.four x y a b (output u v) (out_pair he hd)
    (d.star_offset test tiny cv sx.xlow sx.edge sx.point).2
    (d.star_offset test tiny cv sy.xlow sy.edge sy.point).2
    (onStar _ _ _ sx _ ax subset_union_left) (onStar _ _ _ sy _ ay subset_union_right)
  · intro i ix j jy il jl e
    have s := d.apart far (ax.link i ix ((memL _).mp il)) (ay.link j jy ((memL _).mp jl))
    have pair := d.atSlot hu hv i
    rw [e] at pair
    exact pair.edge ((memL _).mp il) ((memL _).mp jl) s
  · intro i _ ni
    have z : l i = 0 := (d.val_ok hu hv i).resolve_right (fun h => ni ((memL _).mpr h))
    change |t.f (l i)| ≤ τ
    simpa [z,t.zero] using ht
  · intro i _ _
    simpa using ht
  · intro v w e hv hw
    exact hm _ (d.incident_iff.mpr ⟨hv,w,d.rev e,hw⟩)

theorem sharp_positive_max_impossible {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ)
    {h₀ : G} (h0 : h₀ ∈ d.incident)
    (maximal : ∀ w ∈ d.incident, |t.f w| ≤ t.f h₀)
    (large : 10*τ < t.f h₀) : False := by
  have pos : 0 ≤ τ := le_trans (abs_nonneg _) (test.2.1 _ d.zero)
  have cap := (abs_le.mp (test.2.2 h₀ (mem_filter.mp h0).1)).2
  have tiny : τ ≤ 1/100 := by linarith
  have cross := d.crossing sp t (fun z hz => lt_of_le_of_lt (test.2.1 z hz) (by linarith))
  have cv : d.Covers := fun e => d.high_cover bd big cross e
  obtain ⟨S,hS,hcard,force⟩ := d.star_subset bd cross cv many
    (fun x hx => ⟨(rich x hx).1,(rich x hx).2.2⟩) h0
  have existsStar : ∀ x ∈ S, ∃ h a, d.Star t x h a := fun x hx =>
    d.choose_star t (rich x (hS hx)).1 (rich x (hS hx)).2.1 (force x hx)
  choose! f vals hf using existsStar
  obtain ⟨x,hx,y,hy,far,fy,fx⟩ := d.two_far bd hcard f
  exact d.sharp_no_stars sp test cv pos large cap maximal (hf _ hx) (hf _ hy)
    (d.star_large test tiny cv (hf _ hx) (force _ hx))
    (d.star_large test tiny cv (hf _ hy) (force _ hy))
    far fy fx

/-- Equation (3.1), for every admissible turn, with numerical size
requirements in place of asymptotic shorthand. -/
theorem sharp_high_phase_bound {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ) :
    ∀ h ∈ d.incident, |t.f h| ≤ 10*τ := by
  intro h hh
  obtain ⟨w,hw,top⟩ := d.incident.exists_max_image (fun x => |t.f x|) ⟨h,hh⟩
  apply le_trans (top h hh)
  by_contra! large
  by_cases pos : 0 ≤ t.f w
  · have hi := abs_of_nonneg pos
    exact d.sharp_positive_max_impossible bd sp big many rich test hw
      (fun v hv => (top v hv).trans_eq hi) (large.trans_eq hi)
  · have hi := abs_of_neg (lt_of_not_ge pos)
    have tn : d.Test t.neg τ := by
      refine ⟨t.minus test.1,fun z hz => ?_,fun z hz => ?_⟩
      · simpa [Turn.neg] using test.2.1 z hz
      · simpa [Turn.neg] using test.2.2 z hz
    exact d.sharp_positive_max_impossible bd sp big many rich tn hw
      (fun v hv => by simpa [Turn.neg] using (top v hv).trans_eq hi) (large.trans_eq hi)


theorem crossing_classes (sp : d.Split) (t : Turn G)
    (small : ∀ z ∈ d.F, |t.f z| < 1/4)
    {x h y k} (ex : (x,h) ∈ d.E) (ey : (y,k) ∈ d.E)
    (xy : y ∉ d.N x) (hy : y ∉ d.N h) (xk : k ∉ d.N x) (hk : k ∉ d.N h) :
    (∃ u v, d.At u x y ∧ d.At v h k) ∨ (∃ u v, d.At u x k ∧ d.At v h y) := by
  obtain ⟨a,ha,ma⟩ := d.select_max t ex
  obtain ⟨b,hb,mb⟩ := d.select_max t ey
  obtain ⟨u,v,hAlt,types⟩ := d.split_four sp ex ey ha hb xy xk hy hk
  rcases types with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩
  · have orig := MergedHigh.maximal_offsets t.f t.inj t.four (x+h) (y+k)
      a b u v hAlt.2.2.1 (small _ ha.error) (small _ hb.error)
      (small _ hu.error) (small _ hv.error) (ma _ hu) (mb _ hv)
    exact (hAlt.2.2.2 (Or.inl orig)).elim
  · exact .inl ⟨_,_,hu,hv⟩
  exact .inr ⟨_,_,hu,hv⟩
end Chart
end Green27.Sparse
#print axioms Green27.Sparse.Chart.crossing_classes
#print axioms Green27.Sparse.Chart.sharp_high_phase_bound
