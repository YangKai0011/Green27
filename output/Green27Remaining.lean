import Green27NewChapters

set_option maxHeartbeats 1500000

/- RobustMatrix -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def sn (b : Bool) : ℝ := if b then -1 else 1
def linearRow (v : V → ℝ) (x : V) (j : E) :=
  sn (s.y x j)*v (g.y x j)+sn (s.u x j)*v (g.u x j)+sn (s.v x j)*v (g.v x j)
def op : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun v x := (g.draw x).E (linearRow g s v x)
  map_add' := by
    intro a b;funext x
    change (g.draw x).E _ = (g.draw x).E _ + (g.draw x).E _
    rw [← Law.add]
    congr 1; funext j
    simp only [linearRow,Pi.add_apply];ring
  map_smul' := by
    intro c v;funext x
    change (g.draw x).E _ = c * (g.draw x).E _
    rw [← Law.scale]
    congr 1;funext j
    simp only [linearRow,Pi.smul_apply,smul_eq_mul];ring

def row (r : ℕ) (x y : V) := ((op g s)^r) (fun j => if y=j then 1 else 0) x
def energy (v : V → ℝ) := ∑ i, v i ^ 2
def D (r : ℕ) := sSup (insert (1:ℝ) (Set.range fun i => nV V * energy (row g s r i)))
theorem D_spec (r : ℕ) {a : ℝ} :
    D g s r ≤ a ↔ 1 ≤ a ∧ ∀ x, nV V*energy (row g s r x) ≤ a := by
  unfold D
  rw [csSup_le_iff ((Set.finite_range _).insert _).bddAbove (Set.insert_nonempty _ _)]
  simp [Set.range]
theorem D_lower (r) : 1 ≤ D g s r := ((D_spec g s r).mp le_rfl).1
theorem row_apply (r) (x) (v : V → ℝ) :
    ∑ j, row g s r x j*v j = ((op g s)^r) v x := by
  have e : ∑ j, v j • (fun y => if j=y then (1:ℝ) else 0) = v := by
    funext i; simp [Finset.sum_apply,mul_ite]
  have t := congrArg (fun f => ((op g s)^r) f x) e
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at t
  simpa only [row,mul_comm] using t

theorem row_abs (v : V → ℝ) (x j) :
    |linearRow g s v x j| ≤ |v (g.y x j)| + |v (g.u x j)| + |v (g.v x j)| := by
  have m (b) (z : ℝ) : |sn b*z| = |z| := by cases b <;> simp [sn]
  unfold linearRow
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by simp only [m,le_refl]))

theorem dominate (r : ℕ) (v : V → ℝ) (x) :
    |((op g s)^r) v x| ≤ (g.M^[r]) (fun i => |v i|) x := by
  induction r generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply']
    refine le_trans ?_ (g.mono ih x)
    change |(g.draw x).E (linearRow g s _ x)| ≤ _
    rw [draw_eq,M,draw_eq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum;intro j _
    rw [abs_mul,abs_of_nonneg (g.nonneg x j)]
    exact mul_le_mul_of_nonneg_left (row_abs _ _ _ _ _) (g.nonneg _ _)

theorem abs_row (r x y) : |row g s r x y| ≤ g.power r x y := by
  unfold row power
  simpa only [apply_ite abs,abs_one,abs_zero] using
    dominate g s r (fun j => if y=j then 1 else 0) x

theorem D_cap {r : ℕ} {d : ℝ} (p : 0 ≤ d) (m : 1 ≤ nV V * (d * 3^r))
    (h : ∀ x y, g.power r x y ≤ d) : D g s r ≤ nV V * (d * 3^r) := by
  refine (D_spec _ _ _).mpr ⟨m,fun x => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have q (y) : (row g s r x y)^2 ≤ d*g.power r x y := by
    have a := abs_row g s r x y
    rw [← sq_abs,sq]
    exact mul_le_mul (a.trans (h _ _)) a (abs_nonneg _) p
  refine (sum_le_sum (s:=univ) (fun y _ => q y)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ p
  simpa only [← g.power_apply,mul_one] using
    g.iterate_cap (f:=fun _ => 1) zero_le_one (fun _ => le_rfl) r x
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.row_apply
#print axioms Green27.Repair.Robust.D_cap
end

/- RobustError -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def flag (w : Coeff V E) (z : V → ℂ) (x : V) (j : E) : ℝ :=
  if z x = g.rhs s w z x j then 0 else 1
def sparse (w : Coeff V E) (δ : ℝ) (z : V → ℂ) :=
  UnitPhase z ∧ ∀ i, (g.draw i).E (flag g s w z i) ≤ δ
def near (t : ℝ) (z y : V → ℂ) :=
  ∃ v : V → ℝ, (∀ i, |v i| ≤ t) ∧ ∀ i, circle (v i) = z i / y i

theorem small {z y : V → ℂ} (hz : UnitPhase z) (hy : UnitPhase y)
    (n : ∀ i, ‖z i-y i‖ ≤ 1/8) : near (1/32) z y :=
  ⟨liftAt z y,fun i => near_turn (hz _) (hy _) (n _),fun i =>
    argTurn_eq (by rw [norm_div,hz i,hy i,div_one])⟩

theorem sign_circle (b : Bool) {z y : ℂ} {v : ℝ} (e : circle v=z/y) :
    circle (sn b*v) = sg b z/sg b y := by
  cases b
  · simp [sn,sg,e]
  have q : circle (-v) = conj (circle v) := by
    rw [← Complex.inv_eq_conj (unit v),show -v=0-v by ring,circle_sub,circle_zero,one_div]
  simp [sn,sg,q,e]

variable {w : Coeff V E} {z y : V → ℂ} {t δ : ℝ}
theorem row_error (v : V → ℝ) (cap : ∀ i, |v i| ≤ t) (tp : 0 ≤ t) (ts : t ≤ 1/32)
    (e : ∀ i, circle (v i)=z i/y i) (x j) :
    |v x-linearRow g s v x j| ≤ 4*t*(flag g s w z x j+flag g s w y x j) := by
  have k : |v x-linearRow g s v x j| ≤ 4*t :=
    (abs_sub _ _).trans (by linarith only [cap x,cap (g.y x j),cap (g.u x j),cap (g.v x j),row_abs g s v x j])
  unfold flag
  split_ifs with a b b
  · have u : circle (v x)=circle (linearRow g s v x j) := by
      rw [e x,a,b,linearRow,circle_add,circle_add,sign_circle _ (e _),
        sign_circle _ (e _),sign_circle _ (e _),rhs,rhs]
      simp only [← mul_div_mul_comm, mul_assoc]
      rw [mul_div_mul_left _ _ (nz (w.unit x j))]
    rw [Duality.small_congruent u (by linarith),sub_self,abs_zero]
    norm_num
  all_goals linarith

theorem residual (loss : ∀ x, g.loss x=0) (hz : sparse g s w δ z) (hy : sparse g s w δ y)
    (v : V → ℝ) (cap : ∀ i, |v i| ≤ t) (tp : 0 ≤ t) (ts : t ≤ 1/32)
    (e : ∀ i, circle (v i)=z i/y i) (x) :
    |v x-op g s v x| ≤ 8*δ*t := by
  have m : (g.draw x).mass = 1 := by have := loss x;unfold System.loss at this;linarith
  have k := (g.draw x).const (v x)
  rw [m,mul_one] at k
  change |v x-(g.draw x).E (linearRow g s v x)| ≤ _
  rw [← k,← Law.sub]
  have a := (g.draw x).mono (fun j => row_error g s (w:=w) v cap tp ts e x j)
  rw [Law.scale,Law.add] at a
  refine le_trans ?_ (a.trans ?_)
  · rw [draw_eq,draw_eq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (g.nonneg _ _)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hz.2 x) (hy.2 x)) tp]

theorem iter_error {v : V → ℝ} {B : ℝ} (p : 0 ≤ B) (h : ∀ x, |v x-op g s v x| ≤ B)
    (r : ℕ) (i : V) : |v i-((op g s)^r) v i| ≤ 4^r*B := by
  induction r generalizing i with
  | zero => simpa
  | succ r ih =>
    have a := (dominate g s 1 (v-((op g s)^r) v) i).trans
      (g.iterate_cap (by positivity : 0 ≤ 4^r*B) ih 1 i)
    rw [pow_one,map_sub,Pi.sub_apply,pow_one] at a
    rw [pow_succ',Module.End.mul_apply,pow_succ' (4:ℝ)]
    refine (abs_sub_le _ (op g s v i) _).trans ?_
    linarith [h i,mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=r)) p]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.row_error
#print axioms Green27.Repair.Robust.residual
#print axioms Green27.Repair.Robust.iter_error
end

/- RobustNet -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def pairing (w v : V → ℝ) := ∑ j, w j*v j
theorem update (w v : V → ℝ) (c : ℝ) :
    energy (v-c • w) = energy v - 2*c*pairing w v + c^2*energy w := by
  simp only [energy,pairing,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp;ring

theorem decrease {A t : ℝ} (p : 0 < A) (q : 0 < t)
    (w v : V → ℝ) (b : energy w ≤ A) (h : t/8 < |pairing w v|) :
    ∃ d : Bool, energy (v-(sn d*t/(8*A)) • w) + t^2/(64*A) ≤ energy v := by
  have k := mul_le_mul_of_nonneg_left b (sq_nonneg t)
  rcases lt_abs.mp h with r|r
  · refine ⟨false,?_⟩
    rw [update]; norm_num [sn]
    field_simp
    nlinarith [mul_lt_mul_of_pos_left r (mul_pos q p)]
  refine ⟨true,?_⟩
  rw [update]; norm_num [sn]
  field_simp
  nlinarith [mul_lt_mul_of_pos_left r (mul_pos q p)]

theorem codes (W : V → V → ℝ) {A t : ℝ} (p : 0 < A) (q : 0 < t)
    (b : ∀ i, energy (W i) ≤ A) (k : ℕ) :
    ∃ T : Finset (V → ℝ), T.card ≤ (1+2*Fintype.card V)^k ∧
      ∀ v : V → ℝ, energy v ≤ k*(t^2/(64*A)) →
      ∃ u ∈ T, ∀ i, |pairing (W i) (v-u)| ≤ t/8 := by
  induction k with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro v e
    simp only [Nat.cast_zero,zero_mul] at e
    have a : v=0 := by
      funext i
      have c := (single_le_sum (s:=univ) (f:=fun i => v i ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)).trans e
      exact (sq_eq_zero_iff.mp (le_antisymm c (sq_nonneg _)))
    refine ⟨0,mem_singleton_self _,?_⟩
    simp [a,pairing];intro i;positivity
  | succ k ih =>
    obtain ⟨T,sz,C⟩ := ih
    let step (x : Bool × V) := (sn x.1*t/(8*A)) • W x.2
    let U := (univ : Finset (Bool × V)).biUnion fun i => T.image (fun u => step i+u)
    refine ⟨insert 0 U,?_,?_⟩
    · have z : U.card ≤ 2*Fintype.card V * (1+2*Fintype.card V)^k := by
        refine card_biUnion_le.trans ?_
        have h := sum_le_sum (s:=(univ : Finset (Bool × V))) fun i _ =>
          (card_image_le (s:=T) (f:=fun u => step i+u)).trans sz
        simpa [Fintype.card_prod] using h
      rw [pow_succ',add_mul,one_mul]
      exact (card_insert_le _ _).trans (by have := Nat.one_le_pow k (1+2*Fintype.card V) (by omega);omega)
    intro v e
    by_cases h : ∀ i, |pairing (W i) v| ≤ t/8
    · exact ⟨0,mem_insert_self _ _,by simpa⟩
    push Not at h
    obtain ⟨i,l⟩ := h
    obtain ⟨d,c⟩ := decrease p q _ _ (b i) l
    rw [Nat.cast_succ,add_mul,one_mul] at e
    obtain ⟨u,m,z⟩ := C (v-step (d,i)) (by change energy (v-(sn d*t/(8*A)) • W i) ≤ _;linarith)
    exact ⟨step (d,i)+u,mem_insert_of_mem (mem_biUnion.mpr
      ⟨(d,i),mem_univ _,mem_image_of_mem _ m⟩),by rw [← sub_sub];exact z⟩
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.decrease
#print axioms Green27.Repair.Robust.codes

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def count (r : ℕ) := ⌈64*D g s r⌉₊
theorem predict (r : ℕ) {t : ℝ} (q : 0 < t) (m : 0 < nV V) :
    ∃ T : Finset (V → ℝ), T.card ≤ (1+2*Fintype.card V)^count g s r ∧
      ∀ v : V → ℝ, (∀ i, |v i| ≤ t) →
      ∃ u ∈ T, ∀ i, |((op g s)^r) v i-((op g s)^r) u i| ≤ t/8 := by
  let A := D g s r / nV V
  have e := D_lower g s r
  have p : 0 < A := by unfold A;positivity
  have b (i) : energy (row g s r i) ≤ A := by
    unfold A;rw [le_div_iff₀ m,mul_comm]
    exact ((D_spec g s r).mp le_rfl).2 i
  obtain ⟨T,h,k⟩ := codes (row g s r) p q b (count g s r)
  refine ⟨T,h,fun v hv => ?_⟩
  have a : energy v ≤ nV V*t^2 := by
    have u := sum_le_sum (s:=univ) fun i _ => (sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2)
    simpa only [energy,nV,sum_const,nsmul_eq_mul,card_univ] using u
  have l : nV V*t^2 = (64*D g s r)*(t^2/(64*A)) := by
    unfold A;have z : 0 < D g s r := by linarith
    field_simp
  obtain ⟨u,m,z⟩ := k v (a.trans (l.le.trans (mul_le_mul_of_nonneg_right
    (Nat.le_ceil _) (by positivity))))
  exact ⟨u,m,by intro i;have h := z i;rw [pairing,row_apply,map_sub,Pi.sub_apply] at h;exact h⟩
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.predict
end

/- RobustCells -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def factor (r : ℕ) := (1+2*nV V)^count g s r
theorem halve {r : ℕ} {δ t : ℝ} {w : Coeff V E} {S : Set (V → ℂ)}
    (m : 0 < nV V) (loss : ∀ i, g.loss i=0)
    (dp : 0 ≤ δ) (smallδ : 4^r*(8*δ) ≤ 1/8)
    (sat : ∀ z ∈ S, sparse g s w δ z)
    (p : 0 < t) (q : t ≤ 1/32) (ne : S.Nonempty)
    (close : ∀ z ∈ S, ∀ y ∈ S, near t z y) :
    Cells S (factor g s r) (near (t/2)) := by
  obtain ⟨T,h,k⟩ := predict g s r p m
  obtain ⟨b,hb⟩ := ne
  let A := (op g s)^r
  let group (u : V → ℝ) := {z | z ∈ S ∧ ∃ v : V → ℝ,
    (∀ i, circle (v i)=z i/b i) ∧ ∀ i, |v i-A u i| ≤ t/4}
  refine ⟨T.image group,?_,?_,?_⟩
  · unfold factor nV
    exact_mod_cast card_image_le.trans h
  · intro z hz
    obtain ⟨v,c,e⟩ := close z hz b hb
    obtain ⟨u,hu,l⟩ := k v c
    refine ⟨_,mem_image_of_mem group hu,hz,v,e,fun i => ?_⟩
    have a := iter_error g s (by positivity : 0 ≤ 8*δ*t)
      (residual g s loss (sat _ hz) (sat _ hb) v c p.le q e) r i
    refine (abs_sub_le _ (A v i) _).trans ?_
    unfold A
    linarith only [a,l i,mul_le_mul_of_nonneg_right smallδ p.le]
  intro U hU
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
  refine ⟨fun _ z => z.1,?_⟩
  rintro z ⟨_,v,cv,pv⟩ y ⟨_,a,ca,pa⟩
  refine ⟨v-a,fun i => ?_,fun i => ?_⟩
  · rw [Pi.sub_apply]
    refine (abs_sub_le _ (A u i) _).trans ?_
    rw [abs_sub_comm (A u i)]
    linarith only [pv i,pa i]
  rw [Pi.sub_apply,circle_sub,cv,ca,div_div_div_cancel_right₀ (nz ((sat _ hb).1 _))]

theorem subdivision {r : ℕ} {δ c : ℝ} {w : Coeff V E} {S : Set (V → ℂ)}
    (m : 0 < nV V) (loss : ∀ i, g.loss i=0)
    (dp : 0 ≤ δ) (smallδ : 4^r*(8*δ) ≤ 1/8)
    (sat : ∀ z ∈ S, sparse g s w δ z)
    (init : Cells S c (near (1/32))) (n : ℕ) :
    Cells S (c*factor g s r^n) (near ((1/32)/2^n)) := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← div_div]
    apply ih.refine (by unfold factor nV;positivity)
    intro U sub ne e
    apply halve g s m loss dp smallδ (fun _ h => sat _ (sub h)) (by positivity) _ ne e
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem tiny_chord {t : ℝ} {z y : V → ℂ} (hy : UnitPhase y) (h : near t z y) (i : V) :
    ‖z i-y i‖ ≤ 8*t := by
  obtain ⟨v,b,e⟩ := h
  have R := chord (v i)
  rw [e,div_sub_one (nz (hy i)),norm_div,hy i,div_one] at R
  have k := Real.abs_sin_le_abs (x:=Real.pi*v i)
  rw [abs_mul,abs_of_pos Real.pi_pos] at k
  nlinarith [b i,Real.pi_lt_four,abs_nonneg (v i)]

theorem cardinal {S : Set (V → ℂ)} {c t ξ : ℝ} (a : Cells S c (near t))
    (p : 8*t < ξ) (unit : ∀ z ∈ S, UnitPhase z)
    (sep : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → ∃ i, ξ ≤ ‖z i-y i‖) :
    S.Finite ∧ (S.ncard:ℝ) ≤ c := by
  obtain ⟨n,l,f,k⟩ := a.partition
  have inj : Function.Injective f := by
    intro z y e
    apply Subtype.ext
    by_contra d
    obtain ⟨i,hi⟩ := sep _ z.property _ y.property d
    exact p.not_ge (hi.trans (tiny_chord (unit _ y.property) (k _ _ e) i))
  haveI := Finite.of_injective _ inj
  refine ⟨Set.finite_coe_iff.mp this,?_⟩
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fin] at b
  exact (Nat.cast_le.mpr b).trans l
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.halve
#print axioms Green27.Repair.Robust.subdivision
#print axioms Green27.Repair.Robust.cardinal

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
theorem approximate {δ ε : ℝ} {w : Coeff V E} {z : V → ℂ} (h : sparse g s w δ z)
    (k : 2*δ ≤ ε) : g.approximate s w z ε := by
  refine ⟨h.1,fun i => ?_⟩
  have t := mul_le_mul_of_nonneg_left (h.2 i) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← Law.scale] at t
  refine le_trans ((g.draw i).mono ?_) (t.trans k)
  intro j
  unfold flag
  split
  · rename_i e;rw [e];simp
  refine (norm_sub_le _ _).trans ?_
  have hz (i) := h.1 i
  simp only [rhs,norm_mul,w.unit,sg_norm,hz];norm_num

theorem coarse_cells (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    {c δ : ℝ} (loss : ∀ i, g.loss i=0)
    (pack : g.Pack a.r (a.L V) a.Δ c) (ok : nV V^(-a.Δ/8) ≤ 1/16)
    (bd : 2*δ ≤ (1/16)/(16*(tests a.r (a.L V):ℝ)))
    {w : Coeff V E} {S : Set (V → ℂ)} (sat : ∀ z ∈ S, sparse g s w δ z) :
    Cells S (Real.exp (c*Real.sqrt (nV V))) (near (1/32)) := by
  have u : Cells S (Real.exp (c*Real.sqrt (nV V))) (closeOn univ) := by
    apply net S (fun x y => ∀ i, ‖x i-y i‖ < 1/16)
      (fun x y t i => by rw [norm_sub_rev];exact t i) (fun _ _ => by norm_num)
    · intro T ht q
      have z := pack (1/16) ok (by norm_num) s w T
        (fun z hz => approximate g s (sat z (ht hz)) bd) (by
          intro x hx y hy n
          have l := q _ hx _ hy n
          push Not at l
          obtain ⟨i,h⟩ := l
          rw [g.all_roots (by linarith [a.hb]) sp.cols _ _ loss]
          exact ⟨i,mem_univ _,h⟩)
      simpa using z.2
    intro x y z h k i _
    linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (z i) (y i),
      h i,k i,norm_sub_rev (y i) (z i)]
  obtain ⟨T,h,cv,H⟩ := u
  refine ⟨T,h,cv,fun U hU => ⟨(H U hU).1,?_⟩⟩
  intro x hx y hy
  exact small (sat x ((H U hU).1 hx)).1 (sat y ((H U hU).1 hy)).1
    (fun i => (H U hU).2 x hx y hy i (mem_univ i))

theorem half_log : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h;linarith

def depth (ξ : ℝ) := ⌈2*Real.log (2/ξ)⌉₊
theorem depth_ok {ξ : ℝ} (p : 0 < ξ) (u : ξ ≤ 1) :
    8*((1/32)/2^depth ξ) < ξ ∧ (depth ξ:ℝ) ≤ 4*Real.log (2/ξ) := by
  have l : 1/2 ≤ Real.log (2/ξ) :=
    half_log.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ p).mpr (by linarith)))
  have e : 2*Real.log (2/ξ) ≤ (depth ξ:ℝ) := Nat.le_ceil _
  have y : 2/ξ ≤ (2:ℝ)^depth ξ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    nlinarith [half_log,Nat.cast_nonneg (depth ξ) (α:=ℝ)]
  refine ⟨?_,?_⟩
  · rw [div_le_iff₀ p] at y
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  unfold depth
  linarith [Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 2*Real.log (2/ξ))]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.coarse_cells
#print axioms Green27.Repair.Robust.depth_ok
end

/- RobustPacking -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def J (a : Parameters) := (3:ℝ)^a.r*(a.rate+2)
def tolerance (a : Parameters) := 1/(512*J a+64*4^a.r)
theorem J_pos (a : Parameters) : 0 < J a := by have := a.pos;unfold J;positivity
theorem tol_pos (a : Parameters) : 0 < tolerance a := by
  have := J_pos a;unfold tolerance;positivity

theorem tests_le (a : Parameters) (m : 4 ≤ nV V) :
    (tests a.r (a.L V):ℝ) ≤ J a * Real.log (nV V) ∧ 1 ≤ Real.log (nV V) := by
  have t : 1 ≤ Real.log (nV V) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) m)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [half_log]
  have b := (Nat.ceil_lt_add_one (show 0 ≤ a.rate*Real.log (nV V) from
    mul_nonneg a.pos.le (by linarith)))
  have p : (((3^a.r-1)/2:ℕ):ℝ) ≤ (3:ℝ)^a.r := by
    exact_mod_cast (by exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _) : ((3:ℕ)^a.r-1)/2 ≤ (3:ℕ)^a.r)
  refine ⟨?_,t⟩
  unfold tests J Parameters.L lengthAt
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [p,mul_le_mul_of_nonneg_left
    (show 1+(⌈a.rate*Real.log (nV V)⌉₊:ℝ) ≤ (a.rate+2)*Real.log (nV V) by linarith)
    (show 0 ≤ (3:ℝ)^a.r by positivity)]

theorem tol_spec (a : Parameters) (m : 4 ≤ nV V) :
    let δ := tolerance a/Real.log (nV V)
    0 ≤ δ ∧ 4^a.r*(8*δ) ≤ 1/8 ∧ 2*δ ≤ (1/16)/(16*(tests a.r (a.L V):ℝ)) := by
  intro δ
  obtain ⟨l,u⟩ := tests_le a m
  have tp := tol_pos a
  have jp := J_pos a
  have logp : 0 < Real.log (nV V) := by linarith
  have hp : 0 < (tests a.r (a.L V):ℝ) := by
    have e := tests_pos a.hr (a.L V)
    rw [Shape.plan_steps] at e
    unfold tests;exact_mod_cast e
  refine ⟨by unfold δ;positivity,?_,?_⟩
  · have k : δ ≤ 1/(64*4^a.r) :=
      (div_le_self tp.le u).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [le_div_iff₀ (by positivity)] at k
    linarith
  rw [le_div_iff₀ (by positivity)]
  have k : δ*(J a*Real.log (nV V)) ≤ 1/512 := by
    unfold δ tolerance;field_simp;linarith [show 0 < (4:ℝ)^a.r by positivity]
  linarith only [k,mul_le_mul_of_nonneg_left l (show 0 ≤ δ by unfold δ;positivity)]

variable (g : System V E) (s : Signs V E)
theorem log_factor {r : ℕ} (m : 4 ≤ nV V) :
    Real.log (factor g s r) ≤ 130*D g s r*Real.log (2*nV V) := by
  have d := D_lower g s r
  have q : (count g s r:ℝ) ≤ 65*D g s r := by
    unfold count
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 64*D g s r by linarith)]
  have a : Real.log (1+2*nV V) ≤ 2*Real.log (2*nV V) := by
    rw [two_mul (Real.log _),← Real.log_mul (by linarith : 2*nV V ≠ 0) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  rw [factor,Real.log_pow]
  linarith only [mul_le_mul q a (Real.log_nonneg (by linarith)) (by linarith)]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.tol_spec
#print axioms Green27.Repair.Robust.log_factor

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def limit (C m d ξ : ℝ) := C*Real.sqrt m+C*d*Real.log (2*m)*Real.log (2/ξ)
def separated (S : Set (V → ℂ)) (ξ : ℝ) :=
  ∀ z ∈ S, ∀ y ∈ S, z ≠ y → ∃ i, ξ ≤ ‖z i-y i‖

def Target : Prop :=
  ∀ a : Parameters, ∃ (N : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r → (∀ i, g.loss i=0) →
      ∀ (s : Signs V E) (w : Coeff V E) (ξ : ℝ), 0 < ξ → ξ ≤ 1 →
      ∀ S : Set (V → ℂ), (∀ z ∈ S, sparse g s w (c/Real.log (nV V)) z) →
        separated S ξ → S.Finite ∧ Real.log (S.ncard:ℝ) ≤ limit C (nV V) (D g s a.r) ξ

theorem robust_packing : Target := by
  intro a
  obtain ⟨N,_,_,B,_,_,bp,h⟩ := repair_tree a
  obtain ⟨k,u⟩ := large_for (by have := a.dp;positivity : 0 < a.Δ/8) 16
  refine ⟨max 4 (max N k),tolerance a,B+520,tol_pos _,by positivity,?_⟩
  intro V E _ _ _ g n sp loss s w ξ p l S sat sep
  obtain ⟨m,v⟩ := max_le_iff.mp n
  obtain ⟨n1,n2⟩ := max_le_iff.mp v
  have m4 : 4 ≤ nV V := by unfold nV;exact_mod_cast m
  have mp : 0 < nV V := by linarith
  obtain ⟨dp,sm,j⟩ := tol_spec a m4
  have ok : nV V^(-a.Δ/8) ≤ 1/16 := by
    rw [neg_div,Real.rpow_neg mp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (u _ n2).2
  have init := coarse_cells g s a sp loss (h V E g n1 sp).2.2.2 ok j sat
  have c := subdivision g s mp loss dp sm sat init (depth ξ)
  obtain ⟨fin,b⟩ := cardinal c (depth_ok p l).1 (fun z hz => (sat z hz).1) sep
  refine ⟨fin,?_⟩
  have q := D_lower g s a.r
  have logx := Real.log_nonneg (show 1 ≤ 2/ξ from (le_div_iff₀ p).mpr (by linarith))
  have logm := Real.log_nonneg (by linarith : 1 ≤ 2*nV V)
  unfold limit
  by_cases e : S.ncard = 0
  · rw [e,Nat.cast_zero,Real.log_zero];positivity
  have fp : 1 ≤ factor g s a.r := one_le_pow₀ (by linarith)
  have r := Real.log_le_log (by positivity : 0 < (S.ncard:ℝ)) b
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at r
  refine r.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) ?_)
  have q' := mul_le_mul (depth_ok p l).2 (log_factor g s (r:=a.r) m4)
    (Real.log_nonneg fp) (by positivity)
  linarith only [q',show 0 ≤ B*D g s a.r*Real.log (2*nV V)*Real.log (2/ξ) by positivity]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.robust_packing
end

/- RobustCyclic -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected
variable {Q : ℕ} [NeZero Q]
def root (x : ZMod Q) := circle ((x.valMinAbs:ℝ)/Q)
theorem root_norm (x : ZMod Q) : ‖root x‖=1 := unit _
theorem root_add (x y : ZMod Q) : root (x+y)=root x*root y := by
  let d := (x+y).valMinAbs - x.valMinAbs - y.valMinAbs
  have z : (d:ZMod Q) = 0 := by unfold d;push_cast;ring
  obtain ⟨k,h⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d Q).mp z
  have r := congrArg (Int.cast : ℤ → ℝ) h
  unfold d at r;push_cast at r
  have p : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have t : ((x+y).valMinAbs:ℝ)/Q = x.valMinAbs/Q + y.valMinAbs/Q + (k:ℝ) := by
    field_simp;linarith
  unfold root;rw [t,circle_add,circle_int,mul_one,circle_add]

theorem root_apart (x y : ZMod Q) (n : x ≠ y) :
    1/(Q:ℝ) ≤ ‖root x-root y‖ := by
  let a := (x-y).valMinAbs
  have p : 0 < (Q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have l : 2*|a| ≤ (Q:ℤ) := by
    rw [← Int.natCast_natAbs]
    have h : a.natAbs ≤ Q/2 := ZMod.natAbs_valMinAbs_le _
    omega
  have u : a ≠ 0 := by
    intro e
    have m := congrArg (fun i : ℤ => (i:ZMod Q)) e
    simp [a] at m
    exact n (sub_eq_zero.mp m)
  have t : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (by have := abs_pos.mpr u;omega : (1:ℤ) ≤ |a|)
  have b : |(a:ℝ)/Q| ≤ 1/2 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [show 2*|(a:ℝ)| ≤ Q by exact_mod_cast l]
  have k := chord_lower b
  change _ ≤ ‖root (x-y)-1‖ at k
  have e : (root (x-y)-1)*root y=root x-root y := by
    rw [sub_mul,one_mul,← root_add,sub_add_cancel]
  rw [← e,norm_mul,root_norm,mul_one]
  refine le_trans ?_ k
  rw [abs_div,abs_of_pos p,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) p.le

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
def badPartners (f : A → ZMod Q) (x : A) :=
  univ.filter fun y : A => x ≠ y ∧ ∃ u v : A, u ≠ v ∧
    x.val+y.val=u.val+v.val ∧ f x+f y ≠ f u+f v
def partners (A : Finset G) (x : A) := (A.filter (Additive.repeated A x.val)).card
def maps (A : Finset G) (Q : ℕ) [NeZero Q] (c : ℝ) :=
  (univ : Finset (A → ZMod Q)).filter fun f =>
    ∀ x, ((badPartners f x).card:ℝ) ≤ c*partners A x / Real.log A.card
def encode (f : A → ZMod Q) (x : A) := root (f x)

variable [DecidableEq E] (F : Frame A E)
theorem flags (eq : ∀ x, ∀ e ∈ F.star x, x.val+(F.y x e).val=(F.u x e).val+(F.v x e).val)
    (f : A → ZMod Q) (x) (e) (h : e ∈ F.star x) :
    flag F.sys (signs A E) (ones A E) (encode f) x e ≤
      if F.y x e ∈ badPartners f x then 1 else 0 := by
  have d := F.distinct x e h
  unfold flag
  split
  · split <;> norm_num
  rename_i ne
  have t : F.y x e ∈ badPartners f x := by
    refine mem_filter.mpr ⟨mem_univ _,d.1,F.u x e,F.v x e,d.2.2.2.2.2,eq x e h,?_⟩
    intro r
    have z := congrArg root r
    rw [root_add,root_add] at z
    apply ne
    change root (f x)=1*conj (root (f (F.y x e)))*root (f (F.u x e))*root (f (F.v x e))
    rw [← Complex.inv_eq_conj (root_norm _),one_mul,mul_assoc,← z]
    have nz := nz (root_norm (f (F.y x e)))
    field_simp
  rw [if_pos t]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.root_apart
#print axioms Green27.Repair.Robust.flags

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
variable [DecidableEq E] (F : Frame A E)
theorem error_transfer {Q : ℕ} [NeZero Q]
    (eq : ∀ x, ∀ e ∈ F.star x, x.val+(F.y x e).val=(F.u x e).val+(F.v x e).val)
    {δ c : ℝ} (p : 0 < δ) (cp : 0 < c) (a : 2 ≤ A.card)
    (d : F.minimum (δ*A.card/4)) {f : A → ZMod Q} (hf : f ∈ maps A Q (c*δ/8)) :
    sparse F.sys (signs A E) (ones A E) (c/Real.log A.card) (encode f) := by
  have np : 0 < (A.card:ℝ) := by positivity
  have l := Real.log_pos (show (1:ℝ)<A.card by exact_mod_cast a)
  refine ⟨fun _ => root_norm _,fun x => ?_⟩
  let U := (F.star x).filter fun e => F.y x e ∈ badPartners f x
  have m : U.card ≤ 2*(badPartners f x).card := by
    apply card_le_mul_card_image_of_maps_to (f:=F.y x) (fun _ h => (mem_filter.mp h).2)
    intro y _
    refine le_trans (card_le_card ?_) (F.twice x y)
    intro j h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have k : (partners A x:ℝ) ≤ A.card := Nat.cast_le.mpr (card_filter_le _ _)
  have b := (mem_filter.mp hf).2 x
  have r : (U.card:ℝ) ≤ 2*(c*δ/8*A.card/Real.log A.card) :=
    le_trans (by exact_mod_cast m : (U.card:ℝ) ≤ 2*(badPartners f x).card)
      (mul_le_mul_of_nonneg_left (b.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left k (by positivity)) l.le)) (by norm_num))
  refine (F.event (by positivity) d x _ _ (flags F eq f x)).trans ?_
  refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
  exact le_of_eq (by field_simp;ring)

theorem map_separated {Q : ℕ} [NeZero Q] (B : Finset (A → ZMod Q)) :
    separated (V:=↥A) (↑(B.image encode)) (1/(Q:ℝ)) := by
  intro x hx y hy n
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  have ne : v ≠ u := fun e => n (congrArg _ e)
  obtain ⟨i,p⟩ := Function.ne_iff.mp ne
  exact ⟨i,root_apart _ _ p⟩

theorem encode_inj {Q : ℕ} [NeZero Q] :
    Function.Injective (encode (A:=A) (Q:=Q)) := by
  intro f g e
  funext i
  by_contra n
  have a := root_apart _ _ n
  change 1/(Q:ℝ) ≤ ‖encode f i-encode g i‖ at a
  rw [e,sub_self,norm_zero] at a
  have pos := Nat.pos_of_ne_zero (NeZero.ne Q)
  exact (by positivity : 0 < 1/(Q:ℝ)).not_ge a
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.error_transfer
#print axioms Green27.Repair.Robust.map_separated
end

/- RobustMaps -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected Selected.Table Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
variable {δ σ K : ℝ} {R : ℕ}

theorem D_single [DecidableEq E] (F : Frame A E) (p : 0 < δ) (u : δ < 1/2)
    (a : 2 ≤ A.card) (r : 1 ≤ R)
    (d : F.minimum (δ*A.card/4)) (h : F.bounded R) :
    D F.sys (signs A E) 1 ≤ 48/δ*R := by
  have m : 0 < (A.card:ℝ) := by positivity
  have l : 1 ≤ (R:ℝ) := by exact_mod_cast r
  let b := (2+2*(R:ℝ))*(1/(δ*A.card/4))
  have k : nV A*(b*3^1) = (24+24*(R:ℝ))/δ := by
    unfold nV b;rw [Fintype.card_coe];field_simp;ring
  have y : 1 ≤ nV A*(b*3^1) := by rw [k,le_div_iff₀ p];linarith
  refine (D_cap F.sys (signs A E) (by unfold b;positivity) y (F.entry_cap
    (by positivity) d h)).trans ?_
  rw [k];field_simp;linarith

def MapTarget : Prop :=
  ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
  ∃ (N : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → differences A R → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
      (∀ x : A, δ*A.card ≤ (partners A x:ℝ)) →
      ∀ (Q : ℕ) [NeZero Q], 2 ≤ Q →
      Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card +
        C*R*Real.log (2*A.card:ℝ)*Real.log (2*Q:ℝ)

theorem approx_maps : MapTarget := by
  intro δ σ K dp du sp su kp
  let a := param δ σ K dp du sp su kp
  obtain ⟨N,c,C,cp,cp',h⟩ := robust_packing a
  let B := C+C*(48/δ)
  refine ⟨max N 2,c*δ/8,B,by positivity,by unfold B;positivity,?_⟩
  intro G _ _ A R hn diff up sat Q _ q
  obtain ⟨n1,n2⟩ := max_le_iff.mp hn
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n2
  have r : 1 ≤ R := by
    have m := card_pos.mpr (show (A.filter fun i => i-(x-y) ∈ A).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,by rw [sub_sub_cancel];exact hy⟩⟩)
    exact m.trans_le (diff _ (sub_ne_zero.mpr ne))
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  have T : On A A f (chosen A) := ⟨H,Subset.rfl,inside H⟩
  let F := T.frame
  have den : F.minimum (δ*A.card/4) := by
    apply T.min_degree
    intro z hz
    have k := (sat ⟨z,hz⟩).trans (Nat.cast_le.mpr (degree_full H z hz))
    linarith [show 0 ≤ δ*(A.card:ℝ) by positivity]
  have b := T.bounded Subset.rfl diff
  have u : nV A = (A.card:ℝ) := by rw [nV,Fintype.card_coe]
  have m : 1 ≤ nV A := by rw [u];exact_mod_cast (show 1 ≤ A.card by omega)
  have l : F.sys.Spreading a.B a.σ a.τ a.r := F.spread dp kp sp su m u.le den b up
  let M := maps A Q (c*δ/8)
  let w := ones A (chosen A)
  let s := signs A (chosen A)
  have lift : ∀ z ∈ (↑(M.image encode) : Set (A → ℂ)), sparse F.sys s w (c/Real.log (nV A)) z := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [u]
    exact error_transfer F T.additive dp cp n2 den hv
  have qq : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hn' := h A (chosen A) F.sys (by simpa using n1) l (F.no_loss (by positivity) den)
    s w (1/Q) (by positivity) (one_div_le_one_div_of_le (by norm_num) qq |>.trans (by norm_num))
      _ lift (map_separated M)
  have z := hn'.2
  rw [Set.ncard_coe_finset,card_image_of_injOn (encode_inj.injOn),limit,u,
    show 2/(1/(Q:ℝ))=2*Q by simp [div_eq_mul_inv]] at z
  have q1 : 0 ≤ Real.log (2*Q:ℝ) := Real.log_nonneg (by linarith)
  have q2 : 0 ≤ Real.log (2*A.card:ℝ) := Real.log_nonneg (by linarith)
  refine z.trans (add_le_add (mul_le_mul_of_nonneg_right (by unfold B;exact le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)) ?_)
  apply mul_le_mul_of_nonneg_right _ q1
  apply mul_le_mul_of_nonneg_right _ q2
  have y := mul_le_mul_of_nonneg_left (D_single F dp du n2 r den b) cp'.le
  change C*D F.sys (signs A (chosen A)) 1 ≤ _
  unfold B
  linarith only [y,show 0 ≤ C*R by positivity]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.D_single
#print axioms Green27.Repair.Robust.approx_maps

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {m b σ C d L ξ : ℝ}
theorem log_pair (p : 1 ≤ m) (s : 0 < σ) (bp : 0 < b)
    (q : 0 < ξ) (l : ξ ≤ 1) (e : m^(-b) ≤ ξ) :
    Real.log (2*m)*Real.log (2/ξ) ≤ ((1+2/σ)*(1+2*b/σ))*m^σ := by
  have mp : 0 < m := by linarith
  have one := Real.one_le_rpow p (show 0 ≤ σ/2 by linarith)
  have t := Real.log_le_rpow_div mp.le (show 0 < σ/2 by linarith)
  have y := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have k := Real.log_le_log (by positivity) e
  rw [Real.log_rpow mp] at k
  have a : Real.log (2*m) ≤ (1+2/σ)*m^(σ/2) := by
    rw [Real.log_mul (by norm_num) mp.ne',show (1+2/σ)*m^(σ/2) =
      m^(σ/2)+m^(σ/2)/(σ/2) by ring]
    linarith
  have z : Real.log (2/ξ) ≤ (1+2*b/σ)*m^(σ/2) := by
    rw [Real.log_div (by norm_num) q.ne',show (1+2*b/σ)*m^(σ/2) =
      m^(σ/2)+b*(m^(σ/2)/(σ/2)) by ring]
    linarith [mul_le_mul_of_nonneg_left t bp.le]
  refine (mul_le_mul a z (Real.log_nonneg ((le_div_iff₀ q).mpr (by linarith))) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add mp,add_halves]

def polyCost (C L b σ : ℝ) := C + C*L*((1+2/σ)*(1+2*b/σ))
theorem polynomial (p : 1 ≤ m) (s : 0 < σ) (bp : 0 < b)
    (cp : 0 < C) (lp : 0 < L) (dp : 0 ≤ d)
    (a : d ≤ L*m^(1/2-σ)) (q : 0 < ξ) (l : ξ ≤ 1) (e : m^(-b) ≤ ξ) :
    limit C m d ξ ≤ polyCost C L b σ * Real.sqrt m := by
  have mp : 0 < m := by linarith
  have v := mul_le_mul a (log_pair p s bp q l e)
    (mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg ((le_div_iff₀ q).mpr (by linarith))))
    (by positivity)
  rw [mul_mul_mul_comm L,← Real.rpow_add mp,sub_add_cancel,← Real.sqrt_eq_rpow] at v
  unfold limit polyCost
  linarith only [mul_le_mul_of_nonneg_left v cp.le]

theorem poly_maps {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {R Q : ℕ}
    [NeZero Q] (p : 1 ≤ (A.card:ℝ)) (s : 0 < σ) (bp : 0 < b)
    (cp : 0 < C) (lp : 0 < L)
    (a : (R:ℝ) ≤ L*(A.card:ℝ)^(1/2-σ)) (q : 2 ≤ Q) (e : (Q:ℝ) ≤ (A.card:ℝ)^b)
    {c : ℝ} (h : Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card +
        C*R*Real.log (2*A.card:ℝ)*Real.log (2*Q:ℝ)) :
    Real.log ((maps A Q c).card:ℝ) ≤ polyCost C L b σ * Real.sqrt A.card := by
  have m : 0 < (A.card:ℝ) := by linarith
  have t : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have z := polynomial p s bp cp lp (Nat.cast_nonneg R) a
    (by positivity : 0 < 1/(Q:ℝ)) ((div_le_one (by positivity)).mpr t)
    (by rw [Real.rpow_neg m.le,← one_div];exact one_div_le_one_div_of_le (by positivity) e)
  unfold limit at z
  rw [show 2/(1/(Q:ℝ))=2*Q by simp [div_eq_mul_inv]] at z
  exact h.trans z

theorem D_spread (a : Parameters) (g : System V E) (s : Signs V E)
    (m : 1 ≤ nV V) (h : g.Spreading a.B a.σ a.τ a.r) :
    D g s a.r ≤ (3^a.r*a.B)*nV V^(1/2-a.σ) := by
  have k := a.hb
  have p : 0 < nV V := by linarith
  have e : nV V*(a.B*nV V^(-1/2-a.σ)*3^a.r) =
      (3^a.r*a.B)*nV V^(1/2-a.σ) := by
    rw [show (1/2:ℝ)-a.σ=1+(-1/2-a.σ) by ring, Real.rpow_add p,Real.rpow_one];ring
  refine (D_cap g s (by positivity) ?_ h.spread).trans e.le
  rw [e]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by linarith)) (Real.one_le_rpow m (by linarith [a.hs]))
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.polynomial
#print axioms Green27.Repair.Robust.poly_maps
#print axioms Green27.Repair.Robust.D_spread
end

/- LayerScale -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Layers
variable {b θ ε : ℝ} {Q d : ℕ}
def width (b : ℝ) (Q : ℕ) := ⌊(Q:ℝ)/(Real.log Q)^(2*b)⌋₊

theorem width_large (p : 0 < b) (u : b < 1) (M : ℝ) :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q → 5 ≤ Q ∧ M ≤ (width b Q:ℝ) ∧ 2 ≤ width b Q ∧
      width b Q ≤ (Q-1)/2 ∧ 2 ≤ (Real.log Q)^b := by
  obtain ⟨n,h⟩ := large_for (by norm_num : (0:ℝ)<1/2) (16*(max M 2+1))
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((2:ℝ)^b⁻¹))
  refine ⟨max 5 (max n k),?_⟩
  intro Q hQ
  obtain ⟨a,c⟩ := max_le_iff.mp hQ
  obtain ⟨v,z⟩ := max_le_iff.mp c
  have q : 0 < (Q:ℝ) := by positivity
  have l : (2:ℝ)^b⁻¹ ≤ Real.log Q := by
    have t := Real.log_le_log (Real.exp_pos _) (hk.le.trans (Nat.cast_le.mpr z))
    rwa [Real.log_exp] at t
  have lo : 1 ≤ Real.log Q := (Real.one_le_rpow (by norm_num) (by positivity)).trans l
  have tl : 2 ≤ Real.log Q ^ b := by
    have t := Real.rpow_le_rpow (by positivity) l p.le
    rwa [Real.rpow_inv_rpow (by norm_num) p.ne'] at t
  have low : 4 ≤ Real.log Q ^ (2*b) := by
    rw [mul_comm (2:ℝ),← Nat.cast_two (R:=ℝ),Real.rpow_mul_natCast (by linarith)]
    nlinarith
  have cap : Real.log Q ^ (2*b) ≤ 16*Real.sqrt Q := by
    have t := Real.log_le_rpow_div q.le (by norm_num : (0:ℝ)<1/4)
    have r := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log Q) t 2
    refine (Real.rpow_le_rpow_of_exponent_le lo (by linarith : 2*b ≤ (2:ℝ))).trans ?_
    rw [Real.rpow_two]
    refine r.trans (le_of_eq ?_)
    rw [div_pow,← Real.rpow_mul_natCast q.le,Real.sqrt_eq_rpow]
    norm_num;ring
  have huge := (h Q v).2
  rw [← Real.sqrt_eq_rpow] at huge
  have m : max M 2+1 ≤ (Q:ℝ)/Real.log Q^(2*b) := by
    rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_left cap (by have := le_max_right M 2;linarith)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right huge (Real.sqrt_nonneg (Q:ℝ)),Real.sq_sqrt q.le]
  have e : max M 2 ≤ (width b Q:ℝ) := by
    unfold width;linarith [Nat.lt_floor_add_one ((Q:ℝ)/Real.log Q^(2*b))]
  have t := (Nat.floor_le (div_nonneg q.le (by linarith : 0 ≤ Real.log Q^(2*b)))).trans
    (div_le_div_of_nonneg_left q.le (by norm_num) low)
  have hi : 4*width b Q ≤ Q := by
    rw [le_div_iff₀ (by norm_num)] at t
    unfold width;exact_mod_cast (show (4:ℝ)*↑⌊(Q:ℝ)/Real.log Q^(2*b)⌋₊ ≤ Q by linarith)
  refine ⟨a,(le_max_left _ _).trans e,?_,by omega,tl⟩
  exact_mod_cast (le_max_right _ _).trans e
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.width_large

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Layers
variable {b θ ε : ℝ} {Q d : ℕ}
theorem width_scale (p : 0 < b) (u : b < 1) (a : 5 ≤ Q) (v : 2 ≤ d)
    (w : d=width b Q) (k : d ≤ (Q-1)/2) (l : 2 ≤ Real.log Q ^ b) :
    let n := (d:ℝ)*Q
    let L := Real.log Q
    let N := Real.log n
    (d:ℝ)*L^b ≤ Real.sqrt n ∧ Real.sqrt n ≤ 2*d*L^b ∧
    Real.sqrt n/(2*N^b) ≤ d ∧ (d:ℝ) ≤ 2*Real.sqrt n/N^b ∧
    Real.sqrt n*N^(1-b) ≤ 4*d*L := by
  intro n L N
  have q : 1 < (Q:ℝ) := by exact_mod_cast (by omega : 1 < Q)
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have lp : 0 < L := Real.log_pos q
  have logs : L ≤ N ∧ N ≤ 2*L := by
    have h := Real.log_le_log (by linarith : 0 < (d:ℝ))
      (by exact_mod_cast (by omega : d ≤ Q) : (d:ℝ) ≤ Q)
    unfold N n L
    rw [Real.log_mul (by positivity) (by positivity)]
    constructor <;> linarith [Real.log_nonneg dp]
  have np := lp.trans_le logs.1
  have e : L^(2*b) = (L^b)^2 := by
    rw [mul_comm (2:ℝ),← Nat.cast_two (R:=ℝ),Real.rpow_mul_natCast lp.le]
  have z : (d:ℝ) ≤ Q/L^(2*b) := by rw [w];exact Nat.floor_le (by positivity)
  have r : (Q:ℝ)/L^(2*b) ≤ 2*d := by
    have j : (Q:ℝ)/L^(2*b) < d+1 := by rw [w];exact Nat.lt_floor_add_one _
    linarith
  rw [le_div_iff₀ (by positivity),e] at z
  rw [div_le_iff₀ (by positivity),e] at r
  have lo : (d:ℝ)*L^b ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (by unfold n;positivity)).mpr
    unfold n;linarith only [mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ d by positivity)]
  have hi : Real.sqrt n ≤ 2*d*L^b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold n;linarith only [mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ d by positivity),
      sq_nonneg ((d:ℝ)*L^b)]
  have cap (t : ℝ) (tp : 0 ≤ t) (te : t ≤ 1) : N^t ≤ 2*L^t := by
    refine (Real.rpow_le_rpow np.le logs.2 tp).trans ?_
    rw [Real.mul_rpow (by norm_num) lp.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) te).trans (by rw [Real.rpow_one]))
      (by positivity)
  refine ⟨lo,hi,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hi,mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lp.le logs.1 p.le)
      (show (0:ℝ) ≤ d by positivity)]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [lo,mul_le_mul_of_nonneg_left (cap b p.le u.le) (show (0:ℝ) ≤ d by positivity)]
  refine (mul_le_mul hi (cap (1-b) (by linarith) (by linarith)) (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add lp,add_sub_cancel,Real.rpow_one]
  exact le_of_eq (by ring)

theorem density_limit (p : 0 < ε) (a : 2 ≤ d) (k : d ≤ Q)
    (l : 2/ε ≤ d) :
    (1-ε)*((d*Q:ℕ):ℝ) ≤ (↑((d-1)*(Q-1):ℕ):ℝ) := by
  have m : (d:ℝ) ≤ Q := by exact_mod_cast k
  rw [div_le_iff₀ p] at l
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg Q (α:=ℝ))]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.width_scale
#print axioms Green27.Repair.Robust.density_limit

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Layers
variable {b θ ε : ℝ} {Q d : ℕ}
def comparable (n d : ℕ) (b : ℝ) : Prop :=
  Real.sqrt n/(2*Real.log n^b) ≤ d ∧ (d:ℝ) ≤ 2*Real.sqrt n/Real.log n^b

def obstruction (b : ℝ) :=
  ∀ θ ε : ℝ, 0 < θ → 0 < ε → ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
  let d := width b Q
  let A := Layers.set (coeff Q d)
  let n := A.card
  5 ≤ Q ∧ 2 ≤ d ∧ d ≤ (Q-1)/2 ∧ n=d*Q ∧
  Additive.differences A d ∧ (∃ v, v ≠ 0 ∧ (Selected.freq A v).card=d) ∧
  comparable n d b ∧ (d:ℝ) ≤ ε*Real.sqrt n ∧
  (∀ x ∈ A, (1-ε)*n ≤ ((A.filter (Additive.repeated A x)).card:ℝ)) ∧
  ∀ S ⊆ A, θ*n ≤ (S.card:ℝ) →
    (θ/8)*Real.sqrt n*(Real.log n)^(1-b) ≤ Real.log ((sumset S n).card:ℝ)

theorem eventual_power (s : 0 < b) (M : ℝ) :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q → M ≤ (Real.log Q)^b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((max 1 M)^b⁻¹))
  refine ⟨k,fun Q l => ?_⟩
  have t := Real.log_le_log (Real.exp_pos _) (hk.le.trans (Nat.cast_le.mpr l))
  rw [Real.log_exp] at t
  have e := Real.rpow_le_rpow (by positivity) t s.le
  rw [Real.rpow_inv_rpow (by positivity) s.ne'] at e
  exact (le_max_right _ _).trans e

theorem obstruction_proof (p : 0 < b) (u : b < 1) : obstruction b := by
  intro θ ε tp ep
  obtain ⟨k,H⟩ := width_large p u (max (2/ε) (2/θ))
  obtain ⟨j,hj⟩ := eventual_power p (1/ε)
  refine ⟨max k j,?_⟩
  intro Q prime nQ d A n
  obtain ⟨a,c,v,t,w⟩ := H Q ((max_le_iff.mp nQ).1)
  obtain ⟨l,m⟩ := max_le_iff.mp c
  obtain ⟨lo,_,z,y,h⟩ := width_scale p u a v rfl t w
  obtain ⟨sz,ds,att,count,_⟩ := prime_layers a v t
  change A.card = d*Q at sz
  refine ⟨a,v,t,sz,ds,att,?_,?_,?_,?_⟩
  · unfold comparable n;rw [sz,Nat.cast_mul];exact ⟨z,y⟩
  · have e := mul_le_mul_of_nonneg_left (hj Q ((max_le_iff.mp nQ).2)) (Nat.cast_nonneg d (α:=ℝ))
    unfold n;rw [sz,Nat.cast_mul,mul_comm ε,← div_le_iff₀ ep]
    exact le_trans (by rw [div_eq_mul_one_div];exact e) lo
  · intro x hx
    unfold n;rw [count _ hx,sz]
    exact density_limit ep v (by omega) l
  intro S sub dense
  have bnd := log_obstruction (c:=coeff Q d) sub tp dense (by simpa using (show 1 ≤ d by omega))
  rw [Fintype.card_fin,ZMod.card] at bnd
  rw [div_le_iff₀ tp] at m
  have z := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast (by omega : 1 ≤ Q))
  unfold n;rw [sz,Nat.cast_mul]
  change Real.sqrt ((d:ℝ)*Q)*Real.log ((d:ℝ)*Q)^(1-b) ≤ 4*d*Real.log Q at h
  change 2 ≤ (d:ℝ)*θ at m
  refine le_trans ?_ bnd
  linarith only [mul_le_mul_of_nonneg_left h tp.le,mul_le_mul_of_nonneg_right m z]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.obstruction_proof
end

/- LiftRandom -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
abbrev Bit := Bool × Bool
variable {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
theorem disjoint_subfamily (T : Finset Y) (J : Y → Finset X)
    (cap : ∀ y ∈ T, (T.filter fun z => ¬Disjoint (J y) (J z)).card ≤ 3)
    (ne : ∀ y ∈ T, (J y).Nonempty) :
    ∃ U ⊆ T, T.card ≤ 3*U.card ∧ ∀ y ∈ U, ∀ z ∈ U, y ≠ z → Disjoint (J y) (J z) := by
  let P (U : Finset Y) := ∀ y ∈ U, ∀ z ∈ U, y ≠ z → Disjoint (J y) (J z)
  let M := T.powerset.filter P
  have n : ∅ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [P]⟩
  obtain ⟨U,u,b⟩ := M.exists_max_image Finset.card ⟨_,n⟩
  obtain ⟨s,t⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  let L (y) := T.filter fun z => ¬Disjoint (J y) (J z)
  have v : T ⊆ U.biUnion L := by
    intro y hy
    by_contra e
    have h (z) (hz : z ∈ U) : Disjoint (J z) (J y) := by
      by_contra m
      exact e (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,m⟩⟩)
    have i : y ∉ U := fun l => (ne y hy).ne_empty (disjoint_self.mp (h y l))
    have r : insert y U ∈ M := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),?_⟩
      intro a ha d hd w
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hd with rfl|hd'
      · exact (w rfl).elim
      · exact (h d hd').symm
      · exact h _ ha'
      exact t _ ha' _ hd' w
    have g := b _ r
    rw [card_insert_of_notMem i] at g
    omega
  refine ⟨U,sub,(card_le_card v).trans (card_biUnion_le.trans ?_),t⟩
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum (s:=U) (fun y m => cap y (sub m))

def score (P : Y → (X → Bit) → Prop) (T : Finset Y) (s : X → Bit) :=
  ((1:ℝ)/2)^((T.filter fun y => P y s).card)

theorem one_step (P : (X → Bit) → Prop) (J : Finset X) (small : J.card ≤ 3)
    (w : (X → Bit) → ℝ) (pos : ∀ s, 0 ≤ w s)
    (change : ∀ s, ∃ t, P t ∧ w t=w s ∧ ∀ i, i ∉ J → t i=s i) :
    ∑ s, (if P s then (1:ℝ)/2 else 1)*w s ≤ (127/128)*∑ s, w s := by
  choose f h k e using change
  let g (s : X → Bit) := (f s,fun i : J => s i.val)
  have inj : Function.Injective g := by
    intro s t a
    funext i
    by_cases b : i ∈ J
    · exact congrFun (congrArg Prod.snd a) ⟨i,b⟩
    exact (e s i b).symm.trans ((congrFun (congrArg Prod.fst a) i).trans (e t i b))
  let F (p : (X → Bit) × (J → Bit)) := if P p.1 then w p.1 else 0
  have l : (∑ s, w s) ≤ ∑ p, F p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ (univ.image g))
      (fun p _ _ => by unfold F;split;exact pos _;exact le_rfl))
    rw [sum_image inj.injOn]
    exact sum_le_sum fun s _ => by simp [g,F,h,k]
  rw [Fintype.sum_prod_type] at l
  have a : (Fintype.card (J → Bit):ℝ) ≤ 64 := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact_mod_cast (by simpa [Bit] using Nat.pow_le_pow_right (by norm_num : 0 < 4) small :
      Fintype.card Bit ^ J.card ≤ 64)
  let z := fun s => if P s then w s else 0
  have nn (s) : 0 ≤ z s := by unfold z;split;exact pos _;exact le_rfl
  have b : (∑ s, w s) ≤ 64*∑ s, z s := by
    rw [mul_sum]
    refine l.trans (sum_le_sum fun s _ => ?_)
    change (∑ _i : J → Bit, z s) ≤ _
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a (nn _)
  have u (s) : (if P s then (1:ℝ)/2 else 1)*w s = w s - z s/2 := by
    unfold z;split <;> ring
  simp only [u,sum_sub_distrib,← sum_div]
  linarith only [b]
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.disjoint_subfamily
#print axioms Green27.Repair.Robust.RandomLift.one_step

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
variable {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
structure Trials (base : X) (T : Finset Y) (P : Y → (X → Bit) → Prop) (J : Y → Finset X) : Prop where
  small : ∀ y ∈ T, (J y).card ≤ 3
  dis : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (J y) (J z)
  away : ∀ y ∈ T, base ∉ J y
  localP : ∀ y ∈ T, ∀ s t : X → Bit, s base=t base → (∀ i ∈ J y, s i=t i) → (P y s ↔ P y t)
  feasible : ∀ y ∈ T, ∀ s : X → Bit, ∃ t, P y t ∧ ∀ i, i ∉ J y → t i=s i

theorem exponential {base : X} {T : Finset Y} {P : Y → (X → Bit) → Prop} {J : Y → Finset X}
    (h : Trials base T P J) (S : Finset Y) (sub : S ⊆ T) :
    ∑ s, score P S s ≤ (127/128:ℝ)^S.card * Fintype.card (X → Bit) := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert y S ny ih =>
    have hy := sub (mem_insert_self _ _)
    have u : S ⊆ T := (subset_insert _ _).trans sub
    have eq (s) : score P (insert y S) s =
        (if P y s then (1:ℝ)/2 else 1)*score P S s := by
      unfold score
      by_cases a : P y s
      · rw [filter_insert,if_pos a,card_insert_of_notMem
          (fun m => ny (mem_filter.mp m).1),pow_succ',if_pos a]
      simp [filter_insert,a]
    simp_rw [eq]
    rw [card_insert_of_notMem ny,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih u) (by norm_num))
    apply one_step _ (J y) (h.small _ hy) _ (by intro s;unfold score;positivity)
    intro s
    obtain ⟨t,a,b⟩ := h.feasible y hy s
    refine ⟨t,a,?_,b⟩
    unfold score
    rw [filter_congr (show ∀ z ∈ S, P z t ↔ P z s from fun z hz =>
      h.localP z (u hz) t s (b _ (h.away _ hy))
        (fun i m => b _ (disjoint_left.mp (h.dis z (u hz) y hy (by rintro rfl;contradiction)) m)))]

theorem failures {base : X} {T : Finset Y} {P : Y → (X → Bit) → Prop} {J : Y → Finset X}
    (h : Trials base T P J) {U : Finset Y} (sub : T ⊆ U) (size : U.card ≤ 3*T.card) :
    (↑(univ.filter (fun s => 384*(U.filter (fun y => P y s)).card < U.card)).card:ℝ) ≤
      Real.exp (-(U.card:ℝ)/5000) * Fintype.card (X → Bit) := by
  let F := fun s => 384*(U.filter (fun y => P y s)).card < U.card
  have log2 : Real.log 2 ≤ 5/6 := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
    rw [show (2:ℝ)=4/3*(3/2) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have l (s) : (if F s then (1:ℝ) else 0) ≤ Real.exp (U.card/420)*score P T s := by
    unfold score
    split
    · rename_i e
      have k := card_le_card (filter_subset_filter (fun y => P y s) sub)
      have b : 384*((T.filter fun y => P y s).card:ℝ) ≤ U.card := by
        exact_mod_cast (Nat.mul_le_mul_left 384 k).trans (le_of_lt e)
      rw [← Real.exp_log (by norm_num : (0:ℝ)<1/2),← Real.exp_nat_mul,
        ← Real.exp_add,Real.one_le_exp_iff,one_div,Real.log_inv]
      linarith only [b,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (T.filter fun y => P y s).card (α:=ℝ)),
        Nat.cast_nonneg U.card (α:=ℝ)]
    positivity
  have z := sum_le_sum (s:=univ) fun s _ => l s
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at z
  refine z.trans ((mul_le_mul_of_nonneg_left (exponential h T Subset.rfl)
    (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Real.exp_log (by norm_num : (0:ℝ)<127/128),← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_exp]
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<127/128 by norm_num)
  have d : (U.card:ℝ) ≤ 3*T.card := by exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg T.card (α:=ℝ)),d,
    Nat.cast_nonneg T.card (α:=ℝ)]
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.exponential
#print axioms Green27.Repair.Robust.RandomLift.failures
end

/- LiftTriple -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
open Layers
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K] [DecidableEq K]
variable {c : I → K} {i j : I} {x y : K}
def Y (c : I → K) (i j : I) (x : K) := univ.erase (c i*x/c j)
def left (c : I → K) (i j : I) (x y : K) := (i,flipX (c i) (c j) x y)
def right (c : I → K) (i j : I) (x y : K) := (j,flipY (c i) (c j) x y)
def triple (c : I → K) (i j : I) (x y : K) :=
  ({(j,y),left c i j x y,right c i j x y} : Finset (I × K))
theorem nofix (h : Admissible c) (k : y ∈ Y c i j x) :
    flipX (c i) (c j) x y ≠ x ∧ flipY (c i) (c j) x y ≠ y := by
  have n : c i*x ≠ c j*y := fun a => (mem_erase.mp k).1
    ((eq_div_iff (h.nonzero j)).mpr ((mul_comm _ _).trans a.symm))
  have e := mt (flip_eq h i j x y).mp n
  exact ⟨e,fun k => e (by unfold flipY at k;linear_combination -k)⟩

theorem conflict (h : Admissible c) (n : i ≠ j) (x y : K) :
    ((Y c i j x).filter fun z => ¬ Disjoint (triple c i j x y) (triple c i j x z)).card ≤ 3 := by
  let a := flipX (c i) (c j) x
  let b := flipY (c i) (c j) x
  have fa : Function.Injective a := by
    intro u v e
    unfold a flipX at e
    have p := (div_left_inj' (h.sums i j)).mp (sub_left_inj.mp e)
    exact add_left_cancel (mul_left_cancel₀ (mul_ne_zero h.two (h.nonzero j)) p)
  have fb : Function.Injective b := by
    intro u v e
    unfold b flipY flipX at e
    have p := h.sums i j
    field_simp at e
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (c i-c j)*(u-v)=0 by linear_combination e)).resolve_left
    exact sub_ne_zero.mpr (h.inj.ne n)
  let T := (Y c i j x).filter fun z => b z=y
  have u : T.card ≤ 1 := card_le_one.mpr fun _ a _ d =>
    fb ((mem_filter.mp a).2.trans (mem_filter.mp d).2.symm)
  refine (card_le_card (t:=insert y (insert (b y) T)) ?_).trans
    ((card_insert_le _ _).trans (by have := card_insert_le (b y) T;omega))
  intro z hz
  obtain ⟨m,p⟩ := mem_filter.mp hz
  obtain ⟨w,r,t⟩ := not_disjoint_iff.mp p
  have l : w=(j,y) ∨ w=(i,a y) ∨ w=(j,b y) := by simpa [triple,a,b,left,right] using r
  have k : w=(j,z) ∨ w=(i,a z) ∨ w=(j,b z) := by simpa [triple,a,b,left,right] using t
  simp only [mem_insert,T,mem_filter,m,true_and]
  have e : a y = a z → y=z := fun q => fa q
  have f : b y = b z → y=z := fun q => fb q
  grind

theorem select (h : Admissible c) (n : i ≠ j) (x : K) :
    ∃ T ⊆ Y c i j x, (Y c i j x).card ≤ 3*T.card ∧
      ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (triple c i j x y) (triple c i j x z) :=
  disjoint_subfamily _ _ (fun y _ => conflict h n x y) (fun y _ => ⟨(j,y),mem_insert_self _ _⟩)
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.nofix
#print axioms Green27.Repair.Robust.RandomLift.select

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
open Layers
variable {Q : ℕ} [Fact Q.Prime] {I : Type} [DecidableEq I] [Fintype I]
variable {c : I → ZMod Q} {i j : I} {x y : ZMod Q}
def digit (a : ZMod Q) (b : Bool) : ℤ := a.val + if b then (Q:ℤ) else 0
theorem digit_spec (a : ZMod Q) (b : Bool) :
    0 ≤ digit a b ∧ digit a b < 2*Q ∧ (digit a b : ZMod Q)=a := by
  have t := a.val_lt
  refine ⟨?_,?_,?_⟩
  · unfold digit;split <;> omega
  · unfold digit;split <;> omega
  cases b <;> simp [digit]

theorem fix_digit {a b u v : ZMod Q} (e : a+b=u+v) (t : Bool) :
    ∃ l m n, digit a t + digit b l = digit u m + digit v n := by
  let d : ℤ := a.val + (b.val:ℤ)-u.val-v.val
  have z : (d:ZMod Q)=0 := by unfold d;push_cast;simp only [ZMod.natCast_zmod_val];rw [e];ring
  obtain ⟨r,h⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d Q).mp z
  have bnd : -(2*(Q:ℤ)) < d ∧ d < 2*(Q:ℤ) := by
    unfold d;have := a.val_lt;have := b.val_lt;have := u.val_lt;have := v.val_lt;omega
  have p : 0 < (Q:ℤ) := by exact_mod_cast (Fact.out : Q.Prime).pos
  have cap : -1 ≤ r ∧ r ≤ 1 := by
    constructor
    · by_contra! k
      nlinarith [show r ≤ -2 by omega]
    by_contra! k
    nlinarith [show 2 ≤ r by omega]
  unfold d at h
  obtain ⟨l,m⟩ := cap
  interval_cases r <;> cases t <;>
    first | (exact ⟨false,false,false,by norm_num [digit] at h ⊢;omega⟩)
          | (exact ⟨true,false,false,by norm_num [digit] at h ⊢;omega⟩)
          | (exact ⟨false,true,false,by norm_num [digit] at h ⊢;omega⟩)
          | (exact ⟨false,true,true,by norm_num [digit] at h ⊢;omega⟩)

abbrev Site (I : Type) (Q : ℕ) := I × ZMod Q
def last (c : I → ZMod Q) (p : Site I Q) := c p.1*p.2^2
def val (c : I → ZMod Q) (s : Site I Q → Bit) (p : Site I Q) : (I → ℤ) × ℤ × ℤ :=
  (basis p.1,digit p.2 (s p).1,digit (last c p) (s p).2)
def wins (c : I → ZMod Q) (i j : I) (x y : ZMod Q) (s : Site I Q → Bit) :=
  val c s (i,x)+val c s (j,y) = val c s (left c i j x y)+val c s (right c i j x y)

theorem trials (h : Admissible c) (n : i ≠ j) {T : Finset (ZMod Q)}
    (sub : T ⊆ Y c i j x) (dis : ∀ y ∈ T, ∀ z ∈ T, y ≠ z →
      Disjoint (triple c i j x y) (triple c i j x z)) :
    Trials (i,x) T (wins c i j x) (triple c i j x) := by
  refine ⟨fun y _ => (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1),
    dis,?_,?_,?_⟩
  · intro y m
    have k := (nofix h (sub m)).1
    simp [triple,left,right,n,Ne.symm k]
  · intro y _ s t a b
    have z (p) (m : p ∈ triple c i j x y) : val c s p=val c t p := by simp [val,b p m]
    unfold wins
    rw [z (j,y) (by simp [triple]),z (left c i j x y) (by simp [triple]),
      z (right c i j x y) (by simp [triple])]
    simp only [val,a]
  intro y m s
  let a := left c i j x y
  let b := right c i j x y
  have yb : (j,y) ≠ b := fun z => (nofix h (sub m)).2 (congrArg Prod.snd z.symm)
  have xa : (i,x) ≠ a := fun z => (nofix h (sub m)).1 (congrArg Prod.snd z.symm)
  have ab : a ≠ b := fun z => n (congrArg Prod.fst z)
  have xb : (i,x) ≠ b := fun z => n (congrArg Prod.fst z)
  have ya : (j,y) ≠ a := fun z => n (congrArg Prod.fst z.symm)
  have eq := flip_sum h i j x y
  obtain ⟨r,u,v,d⟩ := fix_digit (show x+y = a.2+b.2 from congrArg (fun t => t.2.1) eq) (s (i,x)).1
  obtain ⟨r',u',v',d'⟩ := fix_digit (show last c (i,x)+last c (j,y)=last c a+last c b from
    congrArg (fun t => t.2.2) eq) (s (i,x)).2
  let t := fun p => if p=(j,y) then (r,r') else if p=a then (u,u') else if p=b then (v,v') else s p
  refine ⟨t,?_,?_⟩
  · change val c t (i,x)+val c t (j,y)=val c t a + val c t b
    have r0 : t (i,x)=s (i,x) := by simp [t,xa,xb,n]
    have r1 : t (j,y)=(r,r') := by simp [t]
    have r2 : t a=(u,u') := by simp [t,Ne.symm ya]
    have r3 : t b=(v,v') := by simp [t,Ne.symm yb,Ne.symm ab]
    simp only [val,r0,r1,r2,r3,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨rfl,d,d'⟩ 
  intro p k
  simp only [triple,mem_insert,mem_singleton,not_or] at k
  simp [t,k.1,show p ≠ a from k.2.1,show p ≠ b from k.2.2]
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.digit_spec
#print axioms Green27.Repair.Robust.RandomLift.fix_digit
#print axioms Green27.Repair.Robust.RandomLift.trials
end

/- LiftChoice -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
open Layers
variable {Q : ℕ} [Fact Q.Prime] {I : Type} [DecidableEq I] [Fintype I]
variable {c : I → ZMod Q} {i j : I} {x y : ZMod Q}
theorem union_small :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q →
      (Q:ℝ)^3 * Real.exp (-((Q:ℝ)-1)/5000) < 1 := by
  obtain ⟨N,h⟩ := large_for (by norm_num : (0:ℝ)<1/2) 40000
  refine ⟨N,fun Q n => ?_⟩
  obtain ⟨p,k⟩ := h Q n
  have qp := p.pos
  have e := Real.log_le_rpow_div qp.le (show (0:ℝ)<1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at e k
  rw [← Real.log_lt_log_iff (by positivity) (by norm_num),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_exp,Real.log_one]
  norm_num
  nlinarith [Real.sq_sqrt qp.le]

def enough (c : I → ZMod Q) (s : Site I Q → Bit) :=
  ∀ i j, i ≠ j → ∀ x, (Y c i j x).card ≤
    384*((Y c i j x).filter (fun y => wins c i j x y s)).card

theorem simultaneous (h : Admissible c) (d : Fintype.card I ≤ Q)
    (p : (Q:ℝ)^3 * Real.exp (-((Q:ℝ)-1)/5000) < 1) :
    ∃ s, enough c s := by
  let Ω := Site I Q → Bit
  let events := I × I × ZMod Q
  let F (e : events) := if e.1=e.2.1 then (∅ : Finset Ω) else
    univ.filter (fun s => 384*((Y c e.1 e.2.1 e.2.2).filter
      (fun y => wins c e.1 e.2.1 e.2.2 y s)).card < (Y c e.1 e.2.1 e.2.2).card)
  have u : (Fintype.card events:ℝ) ≤ (Q:ℝ)^3 := by
    unfold events;rw [Fintype.card_prod,Fintype.card_prod,ZMod.card]
    have z := Nat.mul_le_mul d (Nat.mul_le_mul_right Q d)
    rw [show (Q:ℝ)^3 = Q*(Q*(Q:ℝ)) by ring]
    exact_mod_cast z
  have a (e : events) : ((F e).card:ℝ) ≤
      Real.exp (-((Q:ℝ)-1)/5000)*Fintype.card Ω := by
    obtain ⟨i,j,x⟩ := e
    by_cases n : i=j
    · simp only [F,if_pos n,card_empty,Nat.cast_zero];positivity
    obtain ⟨T,sub,m,b⟩ := select h n x
    have t := failures (trials h n sub b) sub m
    have q : (↑(Y c i j x).card:ℝ)=Q-1 := by
      rw [Y,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
        Nat.cast_sub (Fact.out : Q.Prime).pos,Nat.cast_one]
    rw [q] at t
    simp only [F,if_neg n]
    exact t
  have cap : ((univ.biUnion F).card:ℝ) < Fintype.card Ω := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => a i)) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc]
    have m : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
    exact mul_lt_of_lt_one_left m (lt_of_le_of_lt (mul_le_mul_of_nonneg_right u
      (Real.exp_pos _).le) p)
  by_contra! z
  have e : (univ : Finset Ω) ⊆ univ.biUnion F := by
    intro s _
    have w := z s
    unfold enough at w
    push Not at w
    obtain ⟨i,j,n,x,m⟩ := w
    exact mem_biUnion.mpr ⟨(i,j,x),mem_univ _,by simp only [F,if_neg n];exact mem_filter.mpr ⟨mem_univ _,m⟩⟩
  exact cap.not_ge (Nat.cast_le.mpr ((card_univ.symm).le.trans (card_le_card e)))
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.union_small
#print axioms Green27.Repair.Robust.RandomLift.simultaneous
end

/- LiftCode -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
def inside (B : ℤ) (x : ℤ) := 0 ≤ x ∧ x < B

theorem positional (B : ℤ) (pos : 0 < B) (π : I → G →+ ℤ) (S : Finset I) :
    ∃ F : G →+ ℤ, (∀ x, (∀ i ∈ S, inside B (π i x)) → inside (B^S.card) (F x)) ∧
      ∀ x y, (∀ i ∈ S, inside B (π i x)) → (∀ i ∈ S, inside B (π i y)) →
      F x=F y → ∀ i ∈ S, π i x=π i y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [inside],by simp⟩
  | @insert a T n ih =>
    obtain ⟨F,p,q⟩ := ih
    refine ⟨π a + B • F,?_,?_⟩
    · intro x h
      obtain ⟨k,l⟩ := p x (fun i m => h i (mem_insert_of_mem m))
      obtain ⟨r,s⟩ := h a (mem_insert_self _ _)
      rw [card_insert_of_notMem n,pow_succ']
      change inside _ (π a x+B*F x)
      have u : F x+1 ≤ B^T.card := by omega
      exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left u pos.le]⟩
    intro x y h k e
    change π a x+B*F x=π a y+B*F y at e
    obtain ⟨c,d⟩ := h a (mem_insert_self _ _)
    obtain ⟨r,s⟩ := k a (mem_insert_self _ _)
    have t : F x=F y := by
      rcases lt_trichotomy (F x) (F y) with v|v|v
      · linarith [mul_le_mul_of_nonneg_left (show F x+1 ≤ F y by omega) pos.le]
      · exact v
      linarith [mul_le_mul_of_nonneg_left (show F y+1 ≤ F x by omega) pos.le]
    intro i m
    rcases mem_insert.mp m with rfl|m
    · rw [t] at e;exact add_right_cancel e
    exact q x y (fun i m => h i (mem_insert_of_mem m)) (fun i m => k i (mem_insert_of_mem m)) t _ m

abbrev Vec (I : Type) := (I → ℤ) × ℤ × ℤ
def coord (I : Type) : Option (Option I) → Vec I →+ ℤ
  | none => (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd _ _)
  | some none => (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd _ _)
  | some (some i) => ⟨⟨fun x => x.1 i,rfl⟩,fun _ _ => rfl⟩

def box (B : ℕ) (x : Vec I) := ∀ i, inside B (coord I i x)
def faithful (B : ℕ) (f : Vec I →+ G) :=
  ∀ x y, box B x → box B y → f x=f y → x=y

theorem code (I : Type) [DecidableEq I] [Fintype I] (B : ℕ) (p : 0 < B) :
    ∃ F : Vec I →+ ℤ, faithful B F ∧
      ∀ x, box B x → inside ((B:ℤ)^(Fintype.card I+2)) (F x) := by
  obtain ⟨F,h,u⟩ := positional B (by positivity) (coord I) univ
  refine ⟨F,?_,?_⟩
  · intro x y c d e
    have t := u x y (fun i _ => c i) (fun i _ => d i) e
    exact Prod.ext (funext fun i => t (some (some i)) (mem_univ _))
      (Prod.ext (t (some none) (mem_univ _)) (t none (mem_univ _)))
  intro x m
  simpa only [card_univ,Fintype.card_option,add_assoc] using h x (fun i _ => m i)

theorem code_mod (I : Type) [DecidableEq I] [Fintype I] (B p : ℕ) (bp : 0 < B)
    (l : B^(Fintype.card I+2) < p) : ∃ F : Vec I →+ ZMod p, faithful B F := by
  obtain ⟨F,f,t⟩ := code I B bp
  refine ⟨(Int.castAddHom (ZMod p)).comp F,?_⟩
  intro x y a b e
  apply f _ _ a b
  change ((F x : ℤ) : ZMod p) = (F y : ZMod p) at e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (F x-F y) p).mp (by rw [Int.cast_sub,e,sub_self])
  have m : (B:ℤ)^(Fintype.card I+2) < p := by exact_mod_cast l
  obtain ⟨hx,hx'⟩ := t x a
  obtain ⟨hy,hy'⟩ := t y b
  have g : |F x-F y| < (p:ℤ) := by rw [abs_lt];omega
  obtain ⟨k,hk⟩ := d
  rcases lt_trichotomy k 0 with k0|k0|k0
  · nlinarith [show k ≤ -1 by omega,neg_le_abs (F x-F y)]
  · rw [k0,mul_zero] at hk;exact sub_eq_zero.mp hk
  nlinarith [show 1 ≤ k by omega,le_abs_self (F x-F y)]
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.positional
#print axioms Green27.Repair.Robust.Coding.code
#print axioms Green27.Repair.Robust.Coding.code_mod

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
open Layers RandomLift
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
variable {Q : ℕ} [Fact Q.Prime]
def radix (d Q : ℕ) := 4*(d*Q)*Q+1
structure Model (I G : Type) [DecidableEq I] [Fintype I] [AddCommGroup G] (Q : ℕ) [Fact Q.Prime] where
  c : I → ZMod Q
  adm : Admissible c
  bits : Site I Q → Bit
  enough : RandomLift.enough c bits
  encode : Vec I →+ G
  exactOn : faithful (radix (Fintype.card I) Q) encode
  layers : 2 ≤ Fintype.card I

namespace Model
variable (M : Model I G Q)
def lift (x : Site I Q) := val M.c M.bits x
def image (x : Site I Q) := M.encode (M.lift x)
def A := univ.image M.image

theorem bound (x : Site I Q) (i) : 0 ≤ coord I i (M.lift x) ∧ coord I i (M.lift x) ≤ 2*Q := by
  rcases i with _|_|i
  · exact ⟨(digit_spec _ _).1,(digit_spec _ _).2.1.le⟩
  · exact ⟨(digit_spec _ _).1,(digit_spec _ _).2.1.le⟩
  change 0 ≤ basis x.1 i ∧ basis x.1 i ≤ 2*Q
  have p := (Fact.out : Q.Prime).pos
  unfold basis;split <;> omega

theorem addbox (x y : Site I Q) : box (radix (Fintype.card I) Q) (M.lift x+M.lift y) := by
  intro i
  rw [map_add]
  have a := M.bound x i
  have b := M.bound y i
  have n : (1:ℤ) ≤ Fintype.card I * (Q:ℤ) := by
    have l : (1:ℤ) ≤ Fintype.card I := by exact_mod_cast (Nat.le_of_succ_le M.layers)
    exact one_le_mul_of_one_le_of_one_le l (by exact_mod_cast (Fact.out : Q.Prime).pos)
  unfold inside radix
  push_cast
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_right n (Nat.cast_nonneg Q (α:=ℤ))]

def back (I : Type) (Q : ℕ) : Vec I →+ (I → ℤ) × ZMod Q × ZMod Q where
  toFun x := (x.1,x.2.1,x.2.2)
  map_zero' := by simp
  map_add' := by intro x y;simp

theorem project (x : Site I Q) : back I Q (M.lift x) = point M.c x := by
  exact Prod.ext rfl (Prod.ext (digit_spec _ _).2.2 (digit_spec _ _).2.2)

theorem reflect {x y u v : Site I Q} (e : M.image x+M.image y=M.image u+M.image v) :
    point M.c x+point M.c y=point M.c u+point M.c v := by
  unfold image at e
  rw [← map_add,← map_add] at e
  have a := congrArg (back I Q) (M.exactOn _ _ (M.addbox x y) (M.addbox u v) e)
  simpa only [map_add,M.project] using a

theorem inj : Function.Injective M.image := by
  intro x y e
  exact Layers.injective M.c (add_right_cancel (M.reflect (congrArg (· + M.image x) e)))
theorem card : M.A.card = Fintype.card I*Q := by
  rw [A,card_image_of_injective _ M.inj,card_univ,Fintype.card_prod,ZMod.card]
theorem mem (x : Site I Q) : M.image x ∈ M.A := mem_image_of_mem _ (mem_univ _)

theorem diagonal (z) (hz : z ∈ M.A) (u) (hu : u ∈ M.A) (v) (hv : v ∈ M.A)
    (eq : z+z=u+v) : z=u ∧ z=v := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨k,y⟩,_,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨l,w⟩,_,rfl⟩ := mem_image.mp hv
  rcases within M.adm (M.reflect eq) with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨congrArg _ a,congrArg _ b⟩
  exact ⟨congrArg _ b,congrArg _ a⟩
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.reflect
#print axioms Green27.Repair.Robust.Coding.Model.diagonal
end

/- LiftDiff -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
open Layers RandomLift
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
variable {Q : ℕ} [Fact Q.Prime]
namespace Model
variable (M : Model I G Q)
theorem upper [Nonempty I] : Additive.differences M.A (Fintype.card I) := by
  intro v n
  let T := Selected.freq M.A v
  let g := Function.invFun M.image
  have re (x) (h : x ∈ M.A) : M.image (g x)=x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [show g (M.image i)=i from Function.leftInverse_invFun M.inj i]
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  obtain ⟨u,w⟩ := mem_filter.mp ha
  let d := point M.c (g a) - point M.c (g (a-v))
  have z : d ≠ 0 := by
    intro h
    have eq := congrArg M.image (Layers.injective M.c (sub_eq_zero.mp h))
    rw [re _ u,re _ w] at eq
    exact n (by linear_combination (norm:=abel) eq)
  refine le_trans ?_ (Layers.differences M.adm M.layers d z)
  apply card_le_card_of_injOn (fun x => point M.c (g x))
  · intro x hx
    obtain ⟨p,r⟩ := mem_filter.mp hx
    have e := M.reflect (x:=g x) (y:=g (a-v)) (u:=g (x-v)) (v:=g a)
      (by rw [re _ p,re _ w,re _ r,re _ u];abel)
    refine mem_filter.mpr ⟨Layers.mem _,?_⟩
    change point M.c (g x) - d ∈ _
    rw [show point M.c (g x) - d = point M.c (g (x-v)) by
      unfold d;linear_combination (norm:=abel) e]
    exact Layers.mem _
  intro x hx y hy e
  exact (re x (mem_filter.mp hx).1).symm.trans
    ((congrArg _ (Layers.injective M.c e)).trans (re y (mem_filter.mp hy).1))

def hi (Q : ℕ) [Fact Q.Prime] (i : I) : Site I Q := (i,1/2)
def lo (Q : ℕ) [Fact Q.Prime] (i : I) : Site I Q := (i,-(1/2))

theorem lower [Nonempty I] :
    ∃ v, v ≠ 0 ∧ Fintype.card I ≤ 16*(Selected.freq M.A v).card := by
  let f (i : I) := (M.bits (hi Q i),M.bits (lo Q i))
  obtain ⟨j,_,h⟩ := exists_max_image univ (fun i => (univ.filter fun k => f k=f i).card)
    univ_nonempty
  let T := univ.filter fun i => f i=f j
  have m : Fintype.card I ≤ 16*T.card := by
    have d := card_le_mul_card_image_of_maps_to (f:=f) (s:=univ) (t:=univ)
      (fun _ _ => mem_univ _) T.card (by
        intro b _
        by_cases e : ∃ i, f i=b
        · obtain ⟨i,rfl⟩ := e;exact h i (mem_univ _)
        push Not at e;simp [e])
    simpa [Bit,mul_comm] using d
  let v := M.image (hi Q j)-M.image (lo Q j)
  have e : v ≠ 0 := by
    intro k
    have u : (1:ZMod Q)/2 = -(1/2) := congrArg Prod.snd (M.inj (sub_eq_zero.mp k))
    have t := M.adm.two
    field_simp at u
    exact t (by linear_combination u)
  refine ⟨v,e,m.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun i => M.image (hi Q i))
  · intro i h
    have r : f i = f j := (mem_filter.mp h).2
    have a : M.bits (hi Q i)=M.bits (hi Q j) := congrArg Prod.fst r
    have b : M.bits (lo Q i)=M.bits (lo Q j) := congrArg Prod.snd r
    have w : M.lift (hi Q i)-M.lift (lo Q i)=M.lift (hi Q j)-M.lift (lo Q j) := by
      unfold lift RandomLift.val
      rw [a,b]
      simp [last,hi,lo,digit,neg_sq]
    have p : M.image (hi Q i)-M.image (lo Q i)=v := by
      simpa only [map_sub,v,image] using congrArg M.encode w
    refine mem_filter.mpr ⟨M.mem _,?_⟩
    change M.image (hi Q i)-v ∈ _
    rw [← p,sub_sub_cancel];exact M.mem _
  exact fun a _ b _ eq => congrArg Prod.fst (M.inj eq)
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.upper
#print axioms Green27.Repair.Robust.Coding.Model.lower

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
open Layers RandomLift
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
variable {Q : ℕ} [Fact Q.Prime]
namespace Model
variable (M : Model I G Q)
theorem partner (i j : I) (ne : i ≠ j) (x y : ZMod Q) (t : y ∈ Y M.c i j x)
    (w : wins M.c i j x y M.bits) :
    Additive.repeated M.A (M.image (i,x)) (M.image (j,y)) := by
  let a := left M.c i j x y
  let b := right M.c i j x y
  refine ⟨fun e => ne (congrArg Prod.fst (M.inj e)),M.image a,M.mem _,M.image b,M.mem _,
    fun e => ne (congrArg Prod.fst (M.inj e)),?_,?_⟩
  · unfold image;rw [← map_add,← map_add];exact congrArg M.encode w
  rintro (⟨e,_⟩|⟨e,_⟩)
  · exact (nofix M.adm t).1 (congrArg Prod.snd (M.inj e.symm))
  exact ne (congrArg Prod.fst (M.inj e))

theorem partners_min (q : 5 ≤ Q) (z : G) (hz : z ∈ M.A) :
    M.A.card ≤ 1000*(M.A.filter (Additive.repeated M.A z)).card := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hz
  let T := (univ : Finset (Site I Q)).filter (fun p =>
    Additive.repeated M.A (M.image (i,x)) (M.image p))
  let J := (univ : Finset I).erase i
  have k (j) (hj : j ∈ J) :
      Q-1 ≤ 384*(T.filter (fun p => p.1=j)).card := by
    have n := (mem_erase.mp hj).1.symm
    have m := M.enough i j n x
    rw [Y,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at m
    refine m.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun y => (j,y))
    · intro y hy
      obtain ⟨t,w⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,M.partner i j n x y t w⟩,rfl⟩
    exact fun _ _ _ _ e => congrArg Prod.snd e
  have y := sum_le_sum k
  rw [sum_const,smul_eq_mul,← mul_sum,sum_card_fiberwise_eq_card_filter] at y
  have u : J.card=Fintype.card I-1 := by simp [J]
  rw [u] at y
  have a : T.card ≤ (M.A.filter (Additive.repeated M.A (M.image (i,x)))).card := by
    apply card_le_card_of_injOn M.image
    · exact fun p hp => mem_filter.mpr ⟨M.mem _,(mem_filter.mp hp).2⟩
    exact M.inj.injOn
  have d := M.layers
  have b : Fintype.card I*Q*384 ≤ 1000*((Fintype.card I-1)*(Q-1)) := by
    have e := Nat.mul_le_mul (by omega : Fintype.card I ≤ 2*(Fintype.card I-1))
      (by omega : 4*Q ≤ 5*(Q-1))
    nlinarith
  have v := y.trans (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans a))
  rw [M.card]
  omega
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.partner
#print axioms Green27.Repair.Robust.Coding.Model.partners_min
end

/- LiftGrowth -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
open Layers RandomLift
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
variable {Q : ℕ} [Fact Q.Prime]
namespace Model
variable (M : Model I G Q)
theorem sum_box {X : Type} (w : X → Site I Q) (T : Multiset X)
    (h : T.card ≤ Fintype.card I * Q) :
    box (radix (Fintype.card I) Q) ((T.map (fun i => M.lift (w i))).sum) := by
  intro i
  rw [map_multiset_sum,Multiset.map_map]
  let a := fun x => coord I i (M.lift (w x))
  change inside _ (T.map a).sum
  unfold inside
  constructor
  · apply Multiset.sum_nonneg
    intro v hv
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hv
    exact (M.bound _ _).1
  have u : (T.map a).sum ≤ (T.map a).card • (2*(Q:ℤ)) := by
    apply Multiset.sum_le_card_nsmul
    intro v hv
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hv
    exact (M.bound _ _).2
  rw [Multiset.card_map,nsmul_eq_mul] at u
  have t : (T.card:ℤ) ≤ Fintype.card I*(Q:ℤ) := by exact_mod_cast h
  unfold radix;push_cast
  linarith only [u,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg Q (α:=ℤ)),
    show (0:ℤ) ≤ Fintype.card I*(Q:ℤ)*Q by positivity]

def support (S : Finset G) := (univ : Finset I).filter fun i => ∃ x, M.image (i,x) ∈ S

theorem hit {S : Finset G} (sub : S ⊆ M.A) (θ : ℝ)
    (dense : θ*M.A.card ≤ (S.card:ℝ)) : θ*Fintype.card I ≤ ((M.support S).card:ℝ) := by
  have h : S ⊆ ((M.support S) ×ˢ (univ : Finset (ZMod Q))).image M.image := by
    intro z hz
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp (sub hz)
    exact mem_image.mpr ⟨(i,x),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,x,hz⟩,mem_univ _⟩,rfl⟩
  have sz := (card_le_card h).trans card_image_le
  rw [card_product,card_univ,ZMod.card] at sz
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q by exact_mod_cast (Fact.out : Q.Prime).pos)
  rw [M.card,Nat.cast_mul] at dense
  rw [mul_assoc]
  exact dense.trans (by exact_mod_cast sz)

theorem many (S : Finset G) (h : ℕ) (cap : h ≤ M.A.card) :
    ((M.support S).card+h-1).choose h ≤ (sumset S h).card := by
  let J := M.support S
  have sel (i : J) : ∃ y, M.image (i.val,y) ∈ S := (mem_filter.mp i.property).2
  choose y hy using sel
  let w (i : J) := (i.val,y i)
  let u (i : J) : S := ⟨M.image (w i),hy i⟩
  let f (t : Sym J h) := ((t : Multiset J).map fun i => M.lift (w i)).sum
  let g (t : Sym J h) := M.encode (f t)
  have inj : Function.Injective g := by
    intro a b e
    have p (t : Sym J h) : box (radix (Fintype.card I) Q) (f t) :=
      M.sum_box w _ (by rw [Sym.card_coe]; rwa [M.card] at cap)
    have z := M.exactOn (f a) (f b) (p a) (p b) e
    let π := AddMonoidHom.fst (I → ℤ) (ℤ × ℤ)
    have cnt (t : Multiset J) (j : J) :
        π (t.map fun i => M.lift (w i)).sum j.val = (t.count j:ℤ) := by
      induction t using Multiset.induction_on with
      | empty => simp
      | @cons a T ih =>
        rw [Multiset.map_cons,Multiset.sum_cons,map_add,Pi.add_apply,
          show π (M.lift (w a))=basis a.val from rfl,ih,Multiset.count_cons]
        by_cases n : j=a
        · subst a;simp [basis,add_comm]
        simp [basis,n,show a.val ≠ j.val from fun k => n (Subtype.ext k.symm)]
    apply Sym.ext
    apply Multiset.ext.mpr
    intro j
    have e : π (f a) j.val = π (f b) j.val := by rw [z]
    unfold f at e
    rw [cnt,cnt] at e
    exact_mod_cast e
  have sub : univ.image g ⊆ sumset S h := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨Sym.map u t,mem_univ _,?_⟩
    unfold g f
    rw [Sym.coe_map,Multiset.map_map,map_multiset_sum,Multiset.map_map]
    rfl
  have e := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] at e
  exact e
end Model
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.hit
#print axioms Green27.Repair.Robust.Coding.Model.many

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
open Layers RandomLift
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
variable {Q : ℕ} [Fact Q.Prime]
def specification (A : Finset G) (Q d : ℕ) :=
  A.card=d*Q ∧
  (∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+x=u+v → x=u ∧ x=v) ∧
  (∀ x ∈ A, A.card ≤ 1000*(A.filter (Additive.repeated A x)).card) ∧
  Additive.differences A d ∧
  (∃ v, v ≠ 0 ∧ d ≤ 16*(Selected.freq A v).card) ∧
  ∀ h : ℕ, 1 ≤ h → h ≤ A.card → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
      (h+⌈θ*d⌉₊-1).choose (⌈θ*d⌉₊-1) ≤ (sumset S h).card

theorem Model.spec [Nonempty I] (M : Model I G Q) (q : 5 ≤ Q) :
    specification M.A Q (Fintype.card I) := by
  refine ⟨M.card,M.diagonal,M.partners_min q,M.upper,M.lower,?_⟩
  intro h hp cap θ tp tu S sub dense
  have t := M.hit sub θ dense
  have l := Nat.ceil_le.mpr t
  have dp := M.layers
  have a : 1 ≤ ⌈θ*Fintype.card I⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [Nat.choose_symm_of_eq_add (show h+⌈θ*Fintype.card I⌉₊-1 =
    (⌈θ*Fintype.card I⌉₊-1)+h by omega)]
  exact (Nat.choose_le_choose h (by omega : h+⌈θ*Fintype.card I⌉₊-1 ≤
    (M.support S).card+h-1)).trans (M.many S h cap)

def IntegerTarget : Prop :=
  ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
    ∀ d : ℕ, 2 ≤ d → d ≤ (Q-1)/2 →
      (∃ A : Finset ℤ, specification A Q d) ∧
      ∀ (p : ℕ) [Fact p.Prime], (4*(d*Q)*Q+1)^(d+2) < p →
        ∃ A : Finset (ZMod p), specification A Q d

theorem integer_lifts : IntegerTarget := by
  obtain ⟨N,u⟩ := RandomLift.union_small
  refine ⟨max 5 N,?_⟩
  intro Q prime h d lo hi
  obtain ⟨a,b⟩ := max_le_iff.mp h
  haveI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let c := coeff Q d
  have adm : Admissible c := coefficients a hi
  have l : 2 ≤ Fintype.card (Fin d) := by simpa
  obtain ⟨s,t⟩ := RandomLift.simultaneous adm (by rw [Fintype.card_fin];omega) (u Q b)
  let B := radix (Fintype.card (Fin d)) Q
  have bp : 0 < B := by unfold B radix;omega
  constructor
  · obtain ⟨F,r,_⟩ := code (Fin d) B bp
    let M : Model (Fin d) ℤ Q := ⟨c,adm,s,t,F,r,l⟩
    exact ⟨M.A,by simpa using M.spec a⟩
  intro p pr k
  obtain ⟨F,r⟩ := code_mod (Fin d) B p bp (by simpa [B,radix] using k)
  let M : Model (Fin d) (ZMod p) Q := ⟨c,adm,s,t,F,r,l⟩
  exact ⟨M.A,by simpa using M.spec a⟩
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.Model.spec
#print axioms Green27.Repair.Robust.Coding.integer_lifts
end

/- LiftObstruction -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
open Layers
theorem signed_inclusion (A : Finset G) (h : ℕ) :
    ∀ x ∈ sumset A h, Word A h x := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  let t := (u : Multiset A)
  have f (s : Multiset A) : (∑ i : A, (s.count i:ℤ) • i.val) = (s.map Subtype.val).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons i s ih =>
      simp only [Multiset.count_cons,Nat.cast_add,add_smul,sum_add_distrib,ih,
        Multiset.map_cons,Multiset.sum_cons]
      simp [ite_smul,add_comm]
  refine ⟨fun i => (t.count i:ℤ),?_,f t⟩
  have k : ∑ i : A, t.count i = h := by
    rw [← sum_subset (subset_univ t.toFinset) (f:=fun i => t.count i) (fun i _ n =>
      Multiset.count_eq_zero.mpr (by simpa using n)),Multiset.toFinset_sum_count_eq]
    exact Sym.card_coe
  simpa using k.le

theorem finite_words (A : Finset G) (h : ℕ) : {x | Word A h x}.Finite := by
  let B := Set.Icc (-(h:ℤ)) (h:ℤ)
  haveI : Finite B := Set.finite_coe_iff.mpr (Set.finite_Icc _ _)
  let f (w : A → B) := ∑ i : A, (w i).val • i.val
  apply (Set.finite_range f).subset
  rintro _ ⟨w,t,rfl⟩
  have k (i : A) : w i ∈ B := by
    have e : (w i).natAbs ≤ h :=
      (single_le_sum (f:=fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans t
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast e
  exact ⟨fun i => ⟨w i,k i⟩,rfl⟩

variable {b θ ε C : ℝ} {d Q : ℕ}
theorem lower_transfer (big : 5 ≤ Q) (n : 2 ≤ d) (k : d ≤ Q) (tp : 0 < θ)
    (tu : θ ≤ 1) (l : 2/θ ≤ d) {A : Finset G} (h : specification A Q d)
    {S : Finset G} (sub : S ⊆ A) (dense : θ*A.card ≤ (S.card:ℝ)) :
    (θ/2)*d*Real.log Q ≤ Real.log ((sumset S A.card).card:ℝ) := by
  have dp : 0 < (d:ℝ) := by positivity
  let r := ⌈θ*d⌉₊
  have r1 : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have rd : r ≤ d := Nat.ceil_le.mpr (mul_le_of_le_one_left dp.le tu)
  have v := h.2.2.2.2.2 A.card (by rw [h.1];exact (show 0 < d*Q by positivity)) le_rfl θ tp tu _ sub dense
  have t := many_sums (Q:=Q) r1 rd
  rw [Nat.choose_symm_of_eq_add (show r+d*Q-1 = d*Q+(r-1) by omega),add_comm r] at t
  change (A.card+r-1).choose (r-1) ≤ _ at v
  rw [h.1] at v ⊢
  have e : (Q:ℝ)^(r-1) ≤ (sumset S (d*Q)).card := by exact_mod_cast t.trans v
  have m := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Nat.cast_sub r1,Nat.cast_one] at m
  rw [div_le_iff₀ tp] at l
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg
    (by exact_mod_cast (by omega : 1 ≤ Q)))) m
  unfold r;linarith [Nat.le_ceil (θ*d)]

def violation (A : Finset G) (d : ℕ) (θ ε C : ℝ) :=
  Additive.differences A d ∧ (d:ℝ) ≤ ε*Real.sqrt A.card ∧
  (∀ x ∈ A, A.card ≤ 1000*(A.filter (Additive.repeated A x)).card) ∧
  ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
    C*Real.sqrt A.card < Real.log ((sumset S A.card).card:ℝ) ∧
    (let Y := {x | Word S A.card x}; Y.Finite ∧ C*Real.sqrt A.card < Real.log (Y.ncard:ℝ))

theorem explicit_failure (p : 0 < b) (u : b < 1) (tp : 0 < θ) (tu : θ ≤ 1)
    (ep : 0 < ε) (cp : 0 < C) :
    ∀ N : ℕ, ∃ Q d : ℕ, Q.Prime ∧ N ≤ Q ∧ d=width b Q ∧
      (∃ A : Finset ℤ, specification A Q d ∧ violation A d θ ε C) ∧
      ∀ p : ℕ, p.Prime → (4*(d*Q)*Q+1)^(d+2) < p →
        ∃ A : Finset (ZMod p), specification A Q d ∧ violation A d θ ε C := by
  intro N
  obtain ⟨N₀,H⟩ := integer_lifts
  obtain ⟨N₁,J⟩ := width_large p u (2/θ)
  obtain ⟨N₂,L⟩ := eventual_power p (1/ε)
  obtain ⟨N₃,B⟩ := eventual_power (sub_pos.mpr u) (8*C/θ)
  obtain ⟨q,n,pr⟩ := Nat.exists_infinite_primes (N+N₀+N₁+N₂+N₃)
  letI : Fact q.Prime := ⟨pr⟩
  let d := width b q
  obtain ⟨a,l,r,t,y⟩ := J q (by omega)
  obtain ⟨lo,hi,_⟩ := width_scale p u a r rfl t y
  obtain ⟨m,k⟩ := H q (by omega) d r t
  have v (X : Type) [AddCommGroup X] [DecidableEq X] (A : Finset X) (w : specification A q d) :
      violation A d θ ε C := by
    refine ⟨w.2.2.2.1,?_,w.2.2.1,?_⟩
    · rw [w.1,Nat.cast_mul,mul_comm ε,← div_le_iff₀ ep,div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left (L q (by omega)) (Nat.cast_nonneg d (α:=ℝ))).trans lo
    intro S sub dense
    have a1 := lower_transfer a r (by omega) tp tu l w sub dense
    have a2 := B q (by omega)
    have q1 : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
    have lp := Real.log_pos q1
    have e : 8*C*(Real.log q)^b ≤ θ*Real.log q := by
      rw [Real.rpow_sub lp,Real.rpow_one,div_le_div_iff₀ tp (by positivity)] at a2
      linarith
    have sm : 2*C*Real.sqrt A.card ≤ (θ/2)*d*Real.log q := by
      rw [w.1,Nat.cast_mul]
      change Real.sqrt ((d:ℝ)*q) ≤ 2*d*Real.log q^b at hi
      linarith only [mul_le_mul_of_nonneg_left hi cp.le,mul_le_mul_of_nonneg_left e
        (Nat.cast_nonneg d (α:=ℝ))]
    have mp : 0 < A.card := by rw [w.1];unfold d;positivity
    have z := lt_of_lt_of_le (show C*Real.sqrt A.card < 2*C*Real.sqrt A.card by
      linarith [show 0 < C*Real.sqrt A.card by positivity]) (sm.trans a1)
    refine ⟨z,?_⟩
    have fin := finite_words S A.card
    refine ⟨fin,?_⟩
    have included : (↑(sumset S A.card) : Set X) ⊆ {x | Word S A.card x} :=
      fun x hx => signed_inclusion _ _ x hx
    have bnd := Set.ncard_le_ncard included fin
    rw [Set.ncard_coe_finset] at bnd
    have card : 0 < (sumset S A.card).card := by
      by_contra! h
      rw [show (sumset S A.card).card=0 by omega,Nat.cast_zero,Real.log_zero] at z
      exact z.not_ge (by positivity)
    have g1 := Real.log_le_log (by exact_mod_cast card : 0 < ((sumset S A.card).card:ℝ))
      (Nat.cast_le.mpr bnd)
    exact z.trans_le g1
  obtain ⟨A,w⟩ := m
  refine ⟨q,d,pr,by omega,rfl,⟨A,w,v _ _ w⟩,?_⟩
  intro P hp h
  letI : Fact P.Prime := ⟨hp⟩
  obtain ⟨U,g⟩ := k P h
  exact ⟨U,g,v _ _ g⟩
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.signed_inclusion
#print axioms Green27.Repair.Robust.Coding.explicit_failure
end

/- RobustConsequences -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
theorem power_packing (a : Parameters) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r → (∀ i, g.loss i=0) →
      ∀ (s : Signs V E) (w : Coeff V E) (ξ : ℝ), nV V^(-b) ≤ ξ → ξ ≤ 1 →
      ∀ S : Set (V → ℂ), (∀ z ∈ S, sparse g s w (c/Real.log (nV V)) z) →
        separated S ξ → S.Finite ∧ Real.log (S.ncard:ℝ) ≤ C*Real.sqrt (nV V) := by
  obtain ⟨N,c,C,u,v,h⟩ := robust_packing a
  refine ⟨max 1 N,c,u,fun b p => ?_⟩
  have hp := a.hb
  have sp : 0 < a.σ := lt_of_le_of_lt a.ht a.gap
  refine ⟨polyCost C (3^a.r*a.B) b a.σ,by unfold polyCost;positivity,?_⟩
  intro V E _ _ _ g n s loss q w ξ e l S sat sep
  obtain ⟨m,k⟩ := max_le_iff.mp n
  have mp : 1 ≤ nV V := by unfold nV;exact_mod_cast m
  have t := lt_of_lt_of_le (Real.rpow_pos_of_pos (show 0 < nV V by linarith) _) e
  obtain ⟨f,y⟩ := h V E g k s loss q w ξ t l S sat sep
  exact ⟨f,y.trans (polynomial mp sp p v (by positivity) (zero_le_one.trans (D_lower g q a.r))
    (D_spread a g q mp s) t l e)⟩

theorem power_maps (δ σ K : ℝ) (dp : 0 < δ) (du : δ < 1/2)
    (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → Additive.differences A R → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
      (∀ x : A, δ*A.card ≤ (partners A x:ℝ)) →
      ∀ (Q : ℕ) [NeZero Q], 2 ≤ Q → (Q:ℝ) ≤ (A.card:ℝ)^b →
      Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card := by
  obtain ⟨N,c,C,u,v,h⟩ := approx_maps δ σ K dp du sp su kp
  refine ⟨max 1 N,c,u,fun b p => ⟨polyCost C K b σ,by unfold polyCost;positivity,?_⟩⟩
  intro G _ _ A R n d t sat Q _ q e
  obtain ⟨m,k⟩ := max_le_iff.mp n
  exact poly_maps (by exact_mod_cast m) sp p v (by linarith) t q e (h G A R k d t sat Q q)

open Coding
theorem large_examples {b θ ε C : ℝ} (p : 0 < b) (u : b < 1) (tp : 0 < θ)
    (tu : θ ≤ 1) (ep : 0 < ε) (cp : 0 < C) (N : ℕ) :
    ∃ (Q d P : ℕ) (A : Finset ℤ) (B : Finset (ZMod P)),
      Q.Prime ∧ P.Prime ∧ N ≤ A.card ∧ N ≤ B.card ∧ d=width b Q ∧
      specification A Q d ∧ specification B Q d ∧
      violation A d θ ε C ∧ violation B d θ ε C := by
  obtain ⟨J,j⟩ := width_large p u 1
  obtain ⟨Q,d,q,n,e,⟨A,g,y⟩,h⟩ := explicit_failure p u tp tu ep cp (max J N)
  obtain ⟨P,l,t⟩ := Nat.exists_infinite_primes ((4*(d*Q)*Q+1)^(d+2)+1)
  obtain ⟨B,k,w⟩ := h P t l
  have dd : 1 ≤ d := by rw [e];exact Nat.le_of_succ_le (j Q (max_le_iff.mp n).1).2.2.1
  have m : N ≤ d*Q := (max_le_iff.mp n).2.trans (by simpa using Nat.mul_le_mul_right Q dd)
  exact ⟨Q,d,P,A,B,q,t,by rwa [g.1],by rwa [k.1],e,g,k,y,w⟩
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.power_packing
#print axioms Green27.Repair.Robust.power_maps
#print axioms Green27.Repair.Robust.large_examples
end
