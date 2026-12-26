import Green27.LayerDeficit
import Green27.RichProfile
import Mathlib.Data.Sym.Card

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Layers
open Selected Module Geometry
variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G] {S : Finset G}
def sumset (S : Finset G) (h : ℕ) : Finset G :=
  univ.image fun t : Sym S h => ((t : Multiset S).map Subtype.val).sum

variable {J : Finset I} {b : G →+ (I → ℤ)} {w : J → S}

theorem record (e : ∀ i : J, b (w i).val=basis i.val)
    (t : Multiset J) (j : J) :
    b ((t.map (fun i => (w i).val)).sum) j.val = (t.count j:ℤ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,Pi.add_apply,e,ih,Multiset.count_cons]
    by_cases n : j=a
    · subst a;simp [basis,add_comm]
    simp [basis,n,show a.val ≠ j.val from fun k => n (Subtype.ext k.symm)]

theorem projections (e : ∀ i : J, b (w i).val=basis i.val) (h : ℕ) :
    (J.card+h-1).choose h ≤ (sumset S h).card := by
  let f (t : Sym J h) := (((t : Multiset J).map fun i => (w i).val).sum)
  have inj : Function.Injective f := by
    intro p q eq
    apply Sym.ext
    apply Multiset.ext.mpr
    intro j
    have v : b (f p) j.val = b (f q) j.val := by rw [eq]
    unfold f at v
    rw [record e,record e] at v
    exact_mod_cast v
  have s : univ.image f ⊆ sumset S h := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨Sym.map w t,mem_univ _,by rw [Sym.coe_map,Multiset.map_map];rfl⟩
  have k := card_le_card s
  rw [card_image_of_injective _ inj,card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] at k
  exact k

theorem projection_rank (e : ∀ i : J, b (w i).val=basis i.val) :
    J.card ≤ finrank ℤ (U₂ S) := by
  let L (v : J → ℝ) (x : S) := ∑ j : J, (b x.val j.val:ℝ)*v j
  have h (v : J → ℝ) : L v ∈ space (freimanR S) := by
    rintro a ⟨x,y,u,t,m,rfl⟩
    have eq := pulse_form (L v) x y u t
    simp only [zsmul_eq_mul] at eq
    rw [eq]
    have k := congrArg b m
    rw [map_add,map_add] at k
    have p (i : J) : (b x.val i.val:ℝ)+(b y.val i.val:ℝ) =
        (b u.val i.val:ℝ)+(b t.val i.val:ℝ) := by
      exact_mod_cast (show b x.val i.val + b y.val i.val = b u.val i.val + b t.val i.val
        from congrFun k i.val)
    have r : L v x + L v y = L v u + L v t := by
      unfold L; rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul,p,add_mul]
    rw [r];abel
  let T : (J → ℝ) →ₗ[ℝ] space (freimanR S) :=
    { toFun v := ⟨L v,h v⟩
      map_add' x y := by apply Subtype.ext;funext i;simp [L,mul_add,sum_add_distrib]
      map_smul' s v := by
        apply Subtype.ext;funext i
        simp [L,mul_sum,mul_left_comm] }
  have t (v : J → ℝ) (i : J) : (T v).val (w i) = v i := by
    change L v (w i) = _
    simp [L,e,basis,← Subtype.ext_iff,ite_mul]
  have inj : Function.Injective T := by
    intro v u a
    funext i
    rw [← t v,← t u,a]
  have k := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at k
  rw [Universal.rank_eq];exact k
end Layers

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
open Selected Module
variable [Fintype I] [Fintype K]
def met (c : I → K) (S : Finset ((I → ℤ) × K × K)) :=
  univ.filter fun i => ∃ x, point c (i,x) ∈ S

theorem projection_bounds {S : Finset ((I → ℤ) × K × K)} (sub : S ⊆ set c)
    {θ : ℝ} (pos : 0 < θ) (dense : θ*(set c).card ≤ (S.card:ℝ)) :
    let s := (met c S).card
    θ*Fintype.card I ≤ (s:ℝ) ∧ s ≤ finrank ℤ (U₂ S) ∧
    ∀ h : ℕ, (s+h-1).choose h ≤ (sumset S h).card := by
  intro s
  let J := met c S
  have a : S ⊆ (J ×ˢ (univ : Finset K)).image (point c) := by
    intro z hz
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp (sub hz)
    exact mem_image.mpr ⟨(i,x),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,x,hz⟩,mem_univ _⟩,rfl⟩
  have sz := (card_le_card a).trans card_image_le
  rw [card_product,card_univ] at sz
  have k : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have sel (i : J) : ∃ z : S, z.val.1=basis i.val := by
    obtain ⟨x,m⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨_,m⟩,rfl⟩
  choose w hw using sel
  let b := AddMonoidHom.fst (I → ℤ) (K × K)
  refine ⟨?_,projection_rank (b:=b) hw,projections (b:=b) hw⟩
  apply le_of_mul_le_mul_right _ k
  rw [size,Nat.cast_mul] at dense
  rw [mul_assoc]
  exact dense.trans (by exact_mod_cast sz)

theorem many_sums {d s Q : ℕ} (s1 : 1 ≤ s) (sd : s ≤ d) :
    Q^(s-1) ≤ (s+d*Q-1).choose (d*Q) := by
  rw [Nat.choose_symm_of_eq_add (show s+d*Q-1=d*Q+(s-1) by omega)]
  have k := Nat.pow_le_choose (α:=ℝ) (s-1) (s+d*Q-1)
  rw [show s+d*Q-1+1-(s-1) = d*Q+1 by omega] at k
  have a : (s-1).factorial ≤ d^(s-1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have m : Q^(s-1)*(s-1).factorial ≤ (d*Q+1)^(s-1) := by
    refine (Nat.mul_le_mul_left _ a).trans ?_
    rw [← mul_pow,mul_comm Q]
    exact Nat.pow_le_pow_left (by omega) _
  have u : (Q:ℝ)^(s-1) ≤ ((↑(d*Q+1:ℕ):ℝ)^(s-1))/(s-1).factorial :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast m)
  exact_mod_cast u.trans k

theorem log_obstruction {S : Finset ((I → ℤ) × K × K)} (sub : S ⊆ set c)
    {θ : ℝ} (pos : 0 < θ) (dense : θ*(set c).card ≤ (S.card:ℝ))
    (d : 1 ≤ Fintype.card I) :
    (θ*Fintype.card I-1)*Real.log (Fintype.card K) ≤
      Real.log ((sumset S (Fintype.card I * Fintype.card K)).card:ℝ) := by
  obtain ⟨a,_,h⟩ := projection_bounds sub pos dense
  let s := (met c S).card
  have y : 1 ≤ s := Nat.succ_le_of_lt (by
    exact_mod_cast (show (0:ℝ) < s from lt_of_lt_of_le (by positivity) a))
  have v := (many_sums (Q:=Fintype.card K) y (card_le_univ _)).trans (h _)
  have z : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have k := Real.log_le_log (show 0 < (Fintype.card K:ℝ)^(s-1) by positivity)
    (show (Fintype.card K:ℝ)^(s-1) ≤ ((sumset S (Fintype.card I * Fintype.card K)).card:ℝ)
      by exact_mod_cast v)
  rw [Real.log_pow,Nat.cast_sub y,Nat.cast_one] at k
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub a (le_refl (1:ℝ))) (Real.log_nonneg z)) k
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Layers.projections
#print axioms Green27.Repair.Layers.projection_rank
#print axioms Green27.Repair.Layers.projection_bounds
#print axioms Green27.Repair.Layers.many_sums
#print axioms Green27.Repair.Layers.log_obstruction
