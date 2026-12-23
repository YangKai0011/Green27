import Green27.SparseCross

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Chart
variable (d : Chart G)

theorem Alone.single {v : Slot → G} {x : G} {s : Finset Slot}
    (p : d.Alone v x s) (hs : s.card = 1) {i} (hi : i ∈ s) : v i = x := by
  obtain ⟨j,e⟩ := card_eq_one.mp hs
  rw [e, mem_singleton] at hi
  exact hi.symm ▸ p.matchOne j e

/-- No repair survives when the two chosen low stars attain their maxima
and both of their high labels approach the largest incident phase. -/
theorem no_stars (sp : d.Split) {t : Turn G} {τ M : ℝ}
    (test : d.Test t τ) (cv : d.Covers)
    (ht : 0 ≤ τ) (large : 100*τ < M) (cap : M ≤ 1/100)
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
  apply MergedHigh.no_merged_repair (ι:=Slot) (by decide) mate4 mate_invol mate_free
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

end Chart
#print axioms Chart.no_stars

namespace Chart
variable (d : Chart G)

theorem positive_max_impossible {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ)
    {h₀ : G} (h0 : h₀ ∈ d.incident)
    (maximal : ∀ w ∈ d.incident, |t.f w| ≤ t.f h₀)
    (large : 100*τ < t.f h₀) : False := by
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
  exact d.no_stars sp test cv pos large cap maximal (hf _ hx) (hf _ hy)
    (d.star_large test tiny cv (hf _ hx) (force _ hx))
    (d.star_large test tiny cv (hf _ hy) (force _ hy))
    far fy fx

/-- Equation (3.1), for every admissible turn, with numerical size
requirements in place of asymptotic shorthand. -/
theorem high_phase_bound {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ) :
    ∀ h ∈ d.incident, |t.f h| ≤ 100*τ := by
  intro h hh
  obtain ⟨w,hw,top⟩ := d.incident.exists_max_image (fun x => |t.f x|) ⟨h,hh⟩
  apply le_trans (top h hh)
  by_contra! large
  by_cases pos : 0 ≤ t.f w
  · have hi := abs_of_nonneg pos
    exact d.positive_max_impossible bd sp big many rich test hw
      (fun v hv => (top v hv).trans_eq hi) (large.trans_eq hi)
  · have hi := abs_of_neg (lt_of_not_ge pos)
    have tn : d.Test t.neg τ := by
      refine ⟨t.minus test.1,fun z hz => ?_,fun z hz => ?_⟩
      · simpa [Turn.neg] using test.2.1 z hz
      · simpa [Turn.neg] using test.2.2 z hz
    exact d.positive_max_impossible bd sp big many rich tn hw
      (fun v hv => by simpa [Turn.neg] using (top v hv).trans_eq hi) (large.trans_eq hi)

end Chart
#print axioms Chart.high_phase_bound

end Green27.Sparse
