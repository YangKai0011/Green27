import Green27.SparseHigh

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Turn
variable (t : Turn G)
theorem short_add (std : t.Bounded) {x y : G} {u v : ℝ}
    (hx : |t.f x| ≤ u) (hy : |t.f y| ≤ v) (small : u+v < 1/2) :
    |t.f (x+y)| ≤ u+v := by
  obtain ⟨z,e⟩ := t.add x y
  obtain ⟨l,r⟩ := abs_le.mp (std (x+y))
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  have p : (-1:ℝ) < (z:ℝ) := by linarith
  have q : (z:ℝ) < 1 := by linarith
  have p' : (-1:ℤ) < z := by exact_mod_cast p
  have q' : z < (1:ℤ) := by exact_mod_cast q
  rw [show z=0 by omega, Int.cast_zero] at e
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Turn

/-- The cover is fixed before the turn is chosen. The very same ordinary
centre works for all tests, even if the test includes additional marks. -/
def TailCover (A F H R : Finset G) (ε τ : ℝ) : Prop :=
  ∀ z ∈ A, (∀ t : Turn G, t.Bounded → (∀ f ∈ F, |t.f f| ≤ τ) →
      (∀ h ∈ H, |t.f h| ≤ ε) → |t.f z| ≤ 5*ε) ∨
    ∃ r ∈ R, ∀ t : Turn G, t.Bounded → (∀ f ∈ F, |t.f f| ≤ τ) →
      (∀ h ∈ H, |t.f h| ≤ ε) → |t.f (z-r)| ≤ 103*τ

namespace Chart
variable (d : Chart G)
def pairs (S : Finset (G × G)) := S.image fun p => p.1+p.2
def base := insert 0 (d.C ∪ (d.C.biUnion (fun x => (d.N₂ x).image (fun y => x+y))))

theorem base_count {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D) :
    d.base.card ≤ d.C.card + d.C.card*D^2 + 1 := by
  unfold base
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left (card_biUnion_le_card_mul d.C
    (fun x => (d.N₂ x).image (fun y => x+y)) (D^2)
    (fun x _ => card_image_le.trans (d.balls bd x).1)) _

theorem base_or_edge {z : G} (hz : z ∈ d.A) :
    d.l z + d.r z ∈ d.base ∨ (d.l z,d.r z) ∈ d.E := by
  obtain ⟨p,q⟩ := d.labels z hz
  rcases p with p|p <;> rcases q with q|q
  · left; simp [base,p,q]
  · left; simp [base,p,q]
  · left; simp [base,p,q]
  by_cases h : d.r z ∈ d.N₂ (d.l z)
  · left
    exact mem_insert_of_mem (mem_union_right _
      (mem_biUnion.mpr ⟨_,p,mem_image.mpr ⟨_,h,rfl⟩⟩))
  · exact Or.inr ((d.realize _ _).mpr ⟨p,q,h,z,hz,samePair_refl _ _⟩)

theorem edges_le : d.E.card ≤ 2*d.A.card := by
  let f := fun z => (d.l z,d.r z)
  let g := fun z => (d.r z,d.l z)
  have sub : d.E ⊆ d.A.image f ∪ d.A.image g := by
    rintro ⟨x,y⟩ he
    obtain ⟨z,hz,hpair⟩ := d.edgeAt he
    rcases hpair with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨z,hz,Prod.ext h.1.symm h.2.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z,hz,Prod.ext h.1.symm h.2.symm⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem fine_cover {S : Finset G} {ε τ : ℝ} (ht : 0 ≤ τ)
    (z x y : G) (atZ : d.At z x y) (mem : x+y ∈ S) :
    ∃ r ∈ S, ∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
      (∀ h ∈ d.highs, |t.f h| ≤ ε) → |t.f (z-r)| ≤ 103*τ :=
  ⟨_,mem,fun _ _ hf _ => (hf _ atZ.error).trans (by linarith)⟩

theorem paid_bound {x : G} (hx : d.Paid x)
    {ε τ : ℝ} (he : 0 ≤ ε) (ht : τ ≤ ε) (sm : ε ≤ 1/100)
    {t : Turn G} (std : t.Bounded) (hf : ∀ f ∈ d.F, |t.f f| ≤ τ)
    (hh : ∀ h ∈ d.highs, |t.f h| ≤ ε) : |t.f x| ≤ 3 * ε := by
  obtain ⟨u,v,l,r,err⟩ := hx
  have ctl (w : G) (h : w = 0 ∨ w ∈ d.highs) : |t.f w| ≤ ε := by
    rcases h with rfl|h
    · simpa [t.zero] using he
    · exact hh _ h
  have h1 := t.short_add std (ctl u l) (ctl v r) (by linarith)
  have h2 := t.short_add std (hf _ err) h1 (by linarith)
  rw [sub_add_cancel] at h2
  exact h2.trans (by linarith)

theorem old {x h z : G} (az : d.At z x h)
    (xh : x ∈ d.highs ∨ d.Paid x) (hh : h ∈ d.highs)
    {ε τ : ℝ} (he : 0 ≤ ε) (ht : τ ≤ ε) (sm : ε ≤ 1/100) :
    ∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
      (∀ h ∈ d.highs, |t.f h| ≤ ε) → |t.f z| ≤ 5*ε := by
  intro t std hf hl
  have lo : |t.f x| ≤ 3*ε :=
    xh.elim (fun h => (hl _ h).trans (by linarith))
      (fun h => d.paid_bound h he ht sm std hf hl)
  have pair := t.short_add std lo (hl h hh) (by linarith)
  have res := t.short_add std (hf _ az.error) pair (by linarith)
  rw [sub_add_cancel] at res
  exact res.trans (by linarith)
end Chart

namespace Chart
variable (d : Chart G)

def rare (D : ℕ) (x : G) : Finset G :=
  if (d.nb x).card ≤ 2*D^4 then (d.nb x).image (x+·) else ∅

theorem few {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    {ε τ : ℝ} (ht : 0 ≤ τ) (he : τ ≤ ε) (sm : ε ≤ 1/100)
    (cv : d.Covers) (X : Finset G) (hx : X.card ≤ 5*D^4)
    (inc : ∀ x ∈ d.C, ¬d.High x → ¬d.Paid x → 2*D^4 < (d.nb x).card → x ∈ X) :
    ∃ R : Finset G, R.card ≤ 12*d.C.card*(D^4+1)+1 ∧
      TailCover d.A d.F d.highs R ε τ := by
  let Q := d.C.biUnion (d.rare D)
  have hq : Q.card ≤ d.C.card*(2*D^4) := by
    apply card_biUnion_le_card_mul
    intro x _
    unfold rare
    split
    · exact card_image_le.trans (by assumption)
    · simp
  let R := (d.base ∪ Q) ∪ pairs (X ×ˢ d.C)
  have bound : R.card ≤ 12*d.C.card*(D^4+1)+1 := by
    have hc : (pairs (X ×ˢ d.C)).card ≤ 5*D^4*d.C.card := by
      refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul_right _ hx
    refine (card_union_le _ _).trans (le_trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (d.base_count bd) hq)) hc) ?_)
    have p : D^2 ≤ D^4+1 := by nlinarith [sq_nonneg ((D:ℤ)^2-1)]
    nlinarith [Nat.mul_le_mul_left d.C.card p]
  refine ⟨R,bound,?_⟩
  have edgeCase (x h z : G) (az : d.At z x h) (e : (x,h) ∈ d.E)
      (hh : d.High h) :
      (∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
        (∀ v ∈ d.highs, |t.f v| ≤ ε) → |t.f z| ≤ 5*ε) ∨
      ∃ r ∈ R, ∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
        (∀ v ∈ d.highs, |t.f v| ≤ ε) → |t.f (z-r)| ≤ 103*τ := by
    have hl := (d.high_iff (d.vert (d.rev e))).mpr hh
    by_cases paid : x ∈ d.highs ∨ d.Paid x
    · exact Or.inl (d.old az paid hl (ht.trans he) he sm)
    right
    apply d.fine_cover ht z x h az
    by_cases low : (d.nb x).card ≤ 2*D^4
    · apply mem_union_left
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨x,d.vert e,?_⟩
      rw [rare, if_pos low]
      exact mem_image.mpr ⟨h,d.mem_nb.mpr e,rfl⟩
    · have vx := d.vert e
      have mem := inc x vx (fun hh' => paid (Or.inl ((d.high_iff vx).mpr hh')))
        (fun u => paid (Or.inr u)) (lt_of_not_ge low)
      exact mem_union_right _ (mem_image.mpr ⟨(x,h),mem_product.mpr ⟨mem,d.vert (d.rev e)⟩,rfl⟩)
  intro z hz
  have aa : d.At z (d.l z) (d.r z) := ⟨hz,samePair_refl _ _⟩
  rcases d.base_or_edge hz with mem|e
  · exact Or.inr (d.fine_cover ht _ _ _ aa (mem_union_left _ (mem_union_left _ mem)))
  · rcases cv e with u|u
    · exact edgeCase _ _ _ aa.symm (d.rev e) u
    · exact edgeCase _ _ _ aa e u

/-- Reduction after constructing the normalized decomposition. The
powers of D here are integer powers of a bound on closed neighbourhoods.
No asymptotic costs or unquantified precision losses occur in the statement. -/
theorem reduce {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) {ε τ : ℝ} (ht : 0 ≤ τ) (he : τ ≤ ε) (sm : ε ≤ 1/100)
    (start : ∃ t : Turn G, ∀ f ∈ d.F, |t.f f| ≤ τ) :
    ∃ H R : Finset G, H.card^2 ≤ 16*d.A.card ∧
      R.card ≤ 12*d.C.card*(D^4+1)+1 ∧ TailCover d.A d.F H R ε τ := by
  classical
  by_cases small : d.E.card ≤ 8*D^2*d.C.card
  · let R := d.base ∪ pairs d.E
    have bd' : R.card ≤ 12*d.C.card*(D^4+1)+1 := by
      refine (card_union_le _ _).trans ((Nat.add_le_add (d.base_count bd)
        (show (pairs d.E).card ≤ _ from card_image_le.trans small)).trans ?_)
      have p : D^2 ≤ D^4+1 := by nlinarith [sq_nonneg ((D:ℤ)^2-1)]
      nlinarith [Nat.mul_le_mul_left d.C.card p]
    refine ⟨∅,R,by simp,bd',?_⟩
    intro z hz
    have mem : d.l z + d.r z ∈ R := by
      rcases d.base_or_edge hz with a|a
      · exact mem_union_left _ a
      · exact mem_union_right _ (mem_image.mpr ⟨(d.l z,d.r z),a,rfl⟩)
    exact Or.inr ⟨_,mem,fun _ _ hf _ => (hf _ (d.err _ hz)).trans (by linarith)⟩
  have big := le_of_not_ge small
  obtain ⟨t,sz⟩ := start
  have cv : d.Covers := fun e => d.high_cover bd big
    (d.crossing sp t (fun z hz => lt_of_le_of_lt (sz z hz) (by linarith))) e
  have hcount : d.highs.card^2 ≤ 16*d.A.card := by
    have epos : 0 < d.E.card := by omega
    exact (d.high_count epos).trans (by linarith [d.edges_le])
  let X := d.C.filter fun x => ¬d.High x ∧ ¬d.Paid x ∧ 2*D^4 < (d.nb x).card
  by_cases fewx : X.card ≤ 5*D^4
  · obtain ⟨R,hr,cov⟩ := d.few bd ht he sm cv X fewx
      (fun x hx a b c => mem_filter.mpr ⟨hx,a,b,c⟩)
    exact ⟨d.highs,R,hcount,hr,cov⟩
  have many := lt_of_not_ge fewx
  let R := d.base ∪ d.C
  have bd' : R.card ≤ 12*d.C.card*(D^4+1)+1 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_right (d.base_count bd) _).trans ?_)
    have p : D^2 ≤ D^4+1 := by nlinarith [sq_nonneg ((D:ℤ)^2-1)]
    nlinarith [Nat.mul_le_mul_left d.C.card p,Nat.zero_le (d.C.card * D^4)]
  refine ⟨d.highs,R,hcount,bd',?_⟩
  have useLow (z x h : G) (az : d.At z x h) (e : (x,h) ∈ d.E)
      (low : ¬d.High x) : ∃ r ∈ R, ∀ s : Turn G, s.Bounded →
      (∀ f ∈ d.F, |s.f f| ≤ τ) → (∀ v ∈ d.highs, |s.f v| ≤ ε) →
      |s.f (z-r)| ≤ 103*τ := by
    refine ⟨x,mem_union_right _ (d.vert e),?_⟩
    intro s std hf hh
    have test : d.Test s τ := ⟨std,hf,fun v hv => (hh v hv).trans sm⟩
    have max := d.high_phase_bound bd sp big many
      (fun a ha => (mem_filter.mp ha).2) test h
      (d.incident_iff.mpr ⟨(cv e).resolve_left low,x,e,low⟩)
    obtain ⟨a,b⟩ := abs_le.mp max
    obtain ⟨l,u⟩ := abs_le.mp (d.star_offset test (he.trans sm) cv low e az).1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro z hz
  have aa : d.At z (d.l z) (d.r z) := ⟨hz,samePair_refl _ _⟩
  rcases d.base_or_edge hz with mem|e
  · exact Or.inr (d.fine_cover ht _ _ _ aa (mem_union_left _ mem))
  by_cases l : d.High (d.l z)
  · by_cases r : d.High (d.r z)
    · exact Or.inl (d.old aa (Or.inl ((d.high_iff (d.vert e)).mpr l))
        ((d.high_iff (d.vert (d.rev e))).mpr r) (ht.trans he) he sm)
    · exact Or.inr (useLow _ _ _ aa.symm (d.rev e) r)
  · exact Or.inr (useLow _ _ _ aa e l)
end Chart

#print axioms Chart.reduce

end Green27.Sparse
