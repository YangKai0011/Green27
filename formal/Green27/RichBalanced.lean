import Green27.RichProfile

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
def total (b : S → G) : (S → ℤ) →ₗ[ℤ] G where
  toFun w := ∑ i, w i • b i
  map_add' u v := by simp [add_smul,sum_add_distrib]
  map_smul' i u := by simp [Finset.smul_sum,mul_smul]
def evaluate (S : Finset G) : U₂ S →ₗ[ℤ] G :=
  (rel (freimanR S)).liftQ (total (S:=S) Subtype.val)
    (Submodule.span_le.mpr (fun i hi => LinearMap.mem_ker.mpr
      ((freiman_iff (b:=fun x : S => x.val)).mpr (fun _ _ _ _ e => e) i hi)))
theorem eval_gen (x : S) : evaluate S (gen (freimanR S) x) = x.val := by
  change total (S:=S) Subtype.val (pulse x 1) = x.val
  simp [total,pulse,ite_smul]

def balanced (D : Finset G) := D.Nonempty ∧
  ∀ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ x+x=y+z
def minimal (D : Finset G) := balanced D ∧ ∀ L ⊆ D, balanced L → L=D
def generated (D : Finset G) := AddSubgroup.closure {x | ∃ y ∈ D, ∃ z ∈ D, x=y-z}

theorem maximum_layer {D : Finset G} (h : minimal D)
    (f : G → ℤ) (lin : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x+x=y+z → f x+f x=f y+f z)
    {x y} (hx : x ∈ D) (hy : y ∈ D) : f x=f y := by
  obtain ⟨a,ha,m⟩ := D.exists_max_image f h.1.1
  let L := D.filter fun x => f x=f a
  have b : balanced L := by
    refine ⟨⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,?_⟩
    intro w hw
    obtain ⟨k,e⟩ := mem_filter.mp hw
    obtain ⟨i,p,j,q,n,t⟩ := h.1.2 w k
    have l := lin w k i p j q t
    have u := m i p
    have v := m j q
    exact ⟨i,mem_filter.mpr ⟨p,by omega⟩,j,mem_filter.mpr ⟨q,by omega⟩,n,t⟩
  have e := h.2 L (filter_subset _ _) b
  rw [← e] at hx hy
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem torsion_diff {D : Finset G} (h : minimal D) (sub : D ⊆ S)
    {x y : S} (hx : x.val ∈ D) (hy : y.val ∈ D) :
    gen (freimanR S) x - gen (freimanR S) y ∈ Submodule.torsion ℤ (U₂ S) := by
  let T := Submodule.torsion ℤ (U₂ S)
  letI : Module.Finite ℤ (U₂ S) := Module.Finite.of_surjective _ (rel (freimanR S)).mkQ_surjective
  letI : Module.Finite ℤ (U₂ S ⧸ T) := Module.Finite.of_surjective _ T.mkQ_surjective
  letI : Module.IsTorsionFree ℤ (U₂ S ⧸ T) := Submodule.QuotientTorsion.instIsTorsionFree
  letI : Module.Free ℤ (U₂ S ⧸ T) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (U₂ S ⧸ T)
  apply (Submodule.Quotient.mk_eq_zero T).mp
  rw [← Submodule.mkQ_apply,map_sub,sub_eq_zero]
  apply b.ext_elem
  intro i
  let g := (b.coord i).comp T.mkQ
  let f : G → ℤ := fun a => if k : a ∈ S then g (gen (freimanR S) ⟨a,k⟩) else 0
  have t (a : S) : f a.val = g (gen (freimanR S) a) := by simp [f,a.property]
  have lin (a) (ha : a ∈ D) (u) (hu : u ∈ D) (v) (hv : v ∈ D) (e : a+a=u+v) :
      f a+f a=f u+f v := by
    have k := freiman_iff.mp (valid (freimanR S)) ⟨a,sub ha⟩ ⟨a,sub ha⟩ ⟨u,sub hu⟩ ⟨v,sub hv⟩ e
    simp only [f,dif_pos (sub ha),dif_pos (sub hu),dif_pos (sub hv),← map_add]
    exact congrArg g k
  exact (t x).symm.trans ((maximum_layer h f lin hx hy).trans (t y))

theorem balanced_bound {D : Finset G} (h : minimal D) (sub : D ⊆ S)
    (q : simultaneous n R C S) :
    Finite (generated D) ∧ (Nat.card (generated D):ℝ) ≤ Real.exp (C*Real.sqrt n) := by
  let T := Submodule.torsion ℤ (U₂ S)
  letI : Finite T := q.2.2.1
  let I := T.toAddSubgroup.map (evaluate S).toAddMonoidHom
  have inc : generated D ≤ I := by
    apply (AddSubgroup.closure_le I).mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let a : S := ⟨x,sub hx⟩
    let b : S := ⟨y,sub hy⟩
    exact AddSubgroup.mem_map.mpr ⟨_,torsion_diff (x:=a) (y:=b) h sub hx hy,
      by simp [map_sub,eval_gen,a,b]⟩
  have t : (T : Set (U₂ S)).Finite := Set.finite_coe_iff.mp inferInstance
  have i : (I : Set G).Finite := t.image (evaluate S).toAddMonoidHom
  have card : Nat.card (generated D) ≤ Nat.card T := by
    have s := Set.ncard_le_ncard (show (generated D : Set G) ⊆ I from inc) i
    have r := s.trans (Set.ncard_image_le t)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at r
    exact r
  exact ⟨Set.finite_coe_iff.mpr (i.subset inc), (Nat.cast_le.mpr card).trans
    ((Real.log_le_iff_le_exp (by exact_mod_cast Nat.card_pos : 0 < (Nat.card T:ℝ))).mp q.2.2.2.1)⟩
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
theorem least_prime [Finite G] (b : balanced S) (q : simultaneous n R C S) :
    Real.log ((Nat.card G).minFac:ℝ) ≤ C*Real.sqrt n := by
  let F := S.powerset.filter balanced
  have k : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,b⟩
  obtain ⟨D,hD,u⟩ := exists_min_image F Finset.card ⟨_,k⟩
  obtain ⟨t,h⟩ := mem_filter.mp hD
  have sub := mem_powerset.mp t
  have l : minimal D := ⟨h,fun A a p => eq_of_subset_of_card_le a (u A
    (mem_filter.mpr ⟨mem_powerset.mpr (a.trans sub),p⟩))⟩
  have e : (Nat.card (generated D):ℝ) ≤ Real.exp (C*Real.sqrt n) := (balanced_bound l sub q).2
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,hy,z,hz,ne,_⟩ := h.2 x hx
  let a : generated D := ⟨y-z,AddSubgroup.subset_closure ⟨y,hy,z,hz,rfl⟩⟩
  have d : a ≠ 0 := fun p => sub_ne_zero.mpr ne (congrArg Subtype.val p)
  have p : 2 ≤ Nat.card (generated D) := by
    have t := Nat.card_pos (α:=generated D)
    by_contra! g
    have s := Nat.card_eq_one_iff_unique.mp (by omega : Nat.card (generated D)=1)
    exact d (s.1.elim _ _)
  have le := Nat.minFac_le_of_dvd p (generated D).card_addSubgroup_dvd_card
  have v := Nat.minFac_pos (Nat.card G)
  exact (Real.log_le_iff_le_exp (by exact_mod_cast v)).mpr ((Nat.cast_le.mpr le).trans e)

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}

theorem rectify (q : simultaneous n R C A) {h : ℕ} (hp : 1 ≤ h)
    (l : C*(Real.sqrt n+R*Real.log (2*h:ℝ)) < Real.log p) : rectified A h := by
  have u := q.2.2.2.2 p (fun i => i.val)
    (freiman_iff.mpr (fun _ _ _ _ e => e)) h hp l
  simpa only [univ_eq_attach,attach_image_val] using u

theorem growing_order (q : simultaneous n R C A) (cp : 0 < C) (m : 1 ≤ n)
    (s : 0 < σ) (k : 1 ≤ K) (up : (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ))
    (bound : C*(1+2*K)*Real.sqrt n < Real.log p) :
    rectified A ⌊Real.exp ((n:ℝ)^σ)⌋₊ := by
  let h := ⌊Real.exp ((n:ℝ)^σ)⌋₊
  have np : 0 < (n:ℝ) := by positivity
  have one : (1:ℝ) ≤ n := by exact_mod_cast m
  have b := Real.one_le_rpow one s.le
  have hh : 1 ≤ h := Nat.le_floor (by rw [Nat.cast_one];exact Real.one_le_exp (by positivity))
  apply rectify q hh
  have t : Real.log (2*h:ℝ) ≤ 2*(n:ℝ)^σ := by
    have a := Real.log_le_log (by positivity : 0 < (h:ℝ)) (Nat.floor_le (Real.exp_pos _).le)
    rw [Real.log_exp] at a
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have y := mul_le_mul up t (Real.log_nonneg (by linarith)) (by positivity)
  rw [mul_mul_mul_comm,← Real.rpow_add np,sub_add_cancel,← Real.sqrt_eq_rpow] at y
  linarith only [mul_le_mul_of_nonneg_left y cp.le,bound]
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
variable {n R : ℕ} {C : ℝ}
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
theorem midpoint (b : balanced A) (q : simultaneous n R C A) :
    Real.log p ≤ C*(Real.sqrt n + R*Real.log 4) := by
  by_contra! l
  have k : C*(Real.sqrt n+R*Real.log (2*(2:ℕ):ℝ)) < Real.log p := by norm_num; exact l
  obtain ⟨j,nj,_,inj,t⟩ := rectify (h:=2) q (by omega) k
  let L (x : A) := (j*x.val).valMinAbs
  letI : Nonempty A := b.1.to_subtype
  obtain ⟨x,_,m⟩ := exists_max_image univ L univ_nonempty
  obtain ⟨y,hy,z,hz,ne,e⟩ := b.2 _ x.property
  let u : A := ⟨y,hy⟩
  let v : A := ⟨z,hz⟩
  have g := (t (fun _ => x) ![u,v]).mp (by rw [Fin.sum_univ_two,Fin.sum_univ_two];exact e)
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at g
  change L x + L x = L u + L v at g
  have h : L u = L v := by linarith [m u (mem_univ _),m v (mem_univ _)]
  exact ne (congrArg Subtype.val (inj h))
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.torsion_diff
#print axioms Green27.Repair.Selected.balanced_bound
#print axioms Green27.Repair.Selected.least_prime
#print axioms Green27.Repair.Selected.rectify
#print axioms Green27.Repair.Selected.growing_order
#print axioms Green27.Repair.Selected.midpoint
