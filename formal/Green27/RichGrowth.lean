import Green27.RichTable

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
def relations (S : Finset G) : Set (S → ℤ) :=
  {a | (∑ i, |(a i:ℝ)|) ≤ 4 ∧ ∑ i, a i • (i:G) = 0}
def signs (V E : Type) : Signs V E := ⟨fun _ _ => true,fun _ _ => false,fun _ _ => false⟩

theorem exact_rows {E : Type} [Fintype E] [DecidableEq E] (f : Frame S E)
    (eq : ∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) :
    includes (relations S) f.sys (signs S E) := by
  intro x e pe
  have a : e ∈ f.star x := by
    by_contra n
    exact pe (show f.prob x e=0 from if_neg n)
  let z (i : S) (d : ℤ) := pulse i d
  change (z x 1 - z (f.y x e) (-1) - z (f.u x e) 1 - z (f.v x e) 1) ∈ relations S
  constructor
  · have b (i : S) (d : ℤ) : ∑ j, |(z i d j:ℝ)| = |(d:ℝ)| := by
      simp [z,pulse,apply_ite abs]
    refine le_trans (sum_le_sum (s:=univ) (g:=fun j => |(z x 1 j:ℝ)| + |(z (f.y x e) (-1) j:ℝ)| + |(z (f.u x e) 1 j:ℝ)| + |(z (f.v x e) 1 j:ℝ)|) (fun j _ => ?_)) ?_
    · simp only [Pi.sub_apply,Int.cast_sub]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    simp only [sum_add_distrib,b]
    norm_num
  have k (i : S) (d : ℤ) : ∑ j : S, z i d j • (j:G) = d • (i:G) := by
    simp [z,pulse,ite_smul]
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,k,one_smul,neg_smul,sub_neg_eq_add]
  rw [eq x e a]
  abel

def param (δ σ K : ℝ) (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    Parameters :=
  have b : 3 ≤ 32*K/δ := (le_div_iff₀ dp).mpr (by linarith)
  have l : 0 < Real.log (32*K/δ+1) := Real.log_pos (by linarith)
  ⟨32*K/δ,σ,0,1,(σ/8)/Real.log (32*K/δ+1),b,le_rfl,le_rfl,sp,su,by positivity,
    by rw [div_mul_cancel₀ _ l.ne',sub_zero]⟩

def bigC (δ C : ℝ) := max C (96/δ*(2*C+1))

theorem absorb {m n C : ℝ} {d R h : ℕ} (cp : 3 ≤ C) (dp : 0 < δ) (mn : m ≤ n)
    (hp : 1 ≤ h) (dim : (d:ℝ) ≤ 96/δ*(R:ℝ)) :
    sumCost C m 0 d h ≤ bigC δ C*Real.sqrt n+bigC δ C*(R:ℝ)*Real.log (2*h:ℝ) := by
  have l : (1:ℝ) ≤ h := by exact_mod_cast hp
  have v : 1/2 ≤ Real.log (2*h:ℝ) := by
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at z
    exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  have e : Real.log (C*h) ≤ (2*C+1)*Real.log (2*h:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < C),
      Real.log_le_log (by linarith : (0:ℝ)<h) (show (h:ℝ) ≤ 2*h by linarith)]
  rw [sumCost,Nat.cast_zero,add_zero]
  apply add_le_add
  · exact mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt mn) (Real.sqrt_nonneg _) (by unfold bigC;positivity)
  refine (mul_le_mul dim e (Real.log_nonneg (by nlinarith)) (by positivity)).trans ?_
  rw [show 96/δ*R*((2*C+1)*Real.log (2*h:ℝ)) =
      (96/δ*(2*C+1))*R*Real.log (2*h:ℝ) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Nat.cast_nonneg _)) (by linarith)
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
/-- Uniform transfer. The bound depends on n and R, with the same S for every h. -/
def Transfer (δ σ K : ℝ) (N : ℕ) (C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (R : ℕ),
    N ≤ A.card → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
    S ⊆ A → δ*A.card/4 ≤ (S.card:ℝ) →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Frame S E),
      f.minimum (δ*A.card/4) → f.bounded R →
      (∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) →
      growth A.card R C S

theorem transfer (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ N C, 2 ≤ N ∧ 0 < C ∧ Transfer δ σ K N C := by
  let a := param δ σ K dp du sp su kp
  obtain ⟨M,c,p,u⟩ := signed_sumsets a
  let N := max 2 ⌈4*(M+1:ℝ)/δ⌉₊
  refine ⟨N,bigC δ c,le_max_left _ _,lt_of_lt_of_le (by linarith : (0:ℝ)<c)
    (le_max_left _ _),?_⟩
  intro G _ _ A S R n up sub sz E _ _ f l t eq
  have n2 := (max_le_iff.mp n).1
  have np : (0:ℝ) < A.card := by positivity
  have pp : 0 < δ*A.card/4 := by positivity
  have m1 : (M:ℝ)+1 ≤ (S.card:ℝ) := by
    have y := Nat.le_of_ceil_le (max_le_iff.mp n).2
    rw [div_le_iff₀ dp] at y
    linarith
  have m2 : M ≤ Fintype.card S := by rw [Fintype.card_coe];exact_mod_cast (by linarith : (M:ℝ) ≤ S.card)
  have sm : 1 ≤ nV S := by rw [nV,Fintype.card_coe];linarith [Nat.cast_nonneg M (α:=ℝ)]
  have mm : nV S ≤ (A.card:ℝ) := by rw [nV,Fintype.card_coe]; exact_mod_cast card_le_card sub
  have rs : 1 ≤ R := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast pp.trans_le sz)
    let y : S := ⟨x,hx⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (f.star y).card by exact_mod_cast pp.trans_le (l y))
    have k := t y (f.u y j)
    have w := card_pos.mpr (show ((f.star y).filter
      (fun e => f.u y e=f.u y j ∨ f.v y e=f.u y j)).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,Or.inl rfl⟩⟩)
    omega
  have s : f.sys.Spreading a.B a.σ a.τ a.r := f.spread dp kp sp su sm mm l t up
  have z := f.sys.all_roots (by linarith [a.hb]) s.cols a.r (a.L S) (f.no_loss pp l)
  have inc := exact_rows f eq
  have rank := f.rank dp (by linarith) mm l rs t _ (row_real inc)
  intro h hh Y
  have g := u S E f.sys m2 s (signs S E) (relations S) inc (fun _ b => b.1)
    G (fun i => i.val) (fun _ b => b.2) h hh
  simp only [univ_eq_attach S,attach_image_val] at g
  obtain ⟨fin,w⟩ := g
  have q : (univ \ f.sys.roots a.r (a.L S)).card = 0 := by rw [z];simp
  rw [← univ_eq_attach S,q] at w
  exact ⟨fin,w.trans (absorb p dp mm hh rank)⟩
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Table
theorem dense_chosen (dp : 0 < δ) {A : Finset G}
    (h : δ*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ)-(restricted A).card) :
    δ*(A.card:ℝ)^2 ≤ ((chosen A).card:ℝ) := by
  have k : ((A.card.choose 2:ℕ):ℝ) ≤ ((chosen A).card:ℝ)+(restricted A).card :=
    by exact_mod_cast chosen_count A
  linarith

theorem repeated_growth : GrowthTarget := by
  intro δ σ K dp du sp su kp
  obtain ⟨N,C,n2,cp,h⟩ := transfer dp du sp su kp
  refine ⟨N,C,cp,?_⟩
  intro G _ _ A R n hn freq up
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  have m : 2 ≤ A.card := n2.trans hn
  have ap := card_pos.mp (show 0 < A.card by omega)
  constructor
  · intro dense
    have e := dense_chosen dp dense
    obtain ⟨S,sub,sz,_,low⟩ := prune A (chosen A) (ends f) (inside H) (four H) (linear H)
      δ dp (by linarith) ap (by linarith [Nat.cast_nonneg (chosen A).card (α:=ℝ)])
    let T := retained (chosen A) (ends f) S
    have t : On A S f T := ⟨H,filter_subset _ _,fun _ ht => (mem_filter.mp ht).2⟩
    exact ⟨S,sub,sz,h G A S R hn up sub sz T t.frame (t.min_degree low)
      (t.bounded sub freq) t.additive⟩
  intro localDeg
  have t : On A A f (chosen A) := ⟨H,Subset.rfl,inside H⟩
  have low (x) (hx : x ∈ A) : δ*A.card/4 ≤ ((through (chosen A) (ends f) x).card:ℝ) := by
    have u : ((A.filter (repeated A x)).card:ℝ) ≤ (through (chosen A) (ends f) x).card :=
      Nat.cast_le.mpr (degree_full H x hx)
    have v : 0 ≤ δ*(A.card:ℝ) := by positivity
    have d : δ*A.card ≤ ((A.filter (repeated A x)).card:ℝ) := localDeg x hx
    linarith [localDeg x hx]
  have sz : δ*A.card/4 ≤ (A.card:ℝ) := by nlinarith [Nat.cast_nonneg A.card (α:=ℝ)]
  exact h G A A R hn up Subset.rfl sz (chosen A) t.frame (t.min_degree low)
    (t.bounded Subset.rfl freq) t.additive
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.exact_rows
#print axioms Green27.Repair.Selected.absorb
#print axioms Green27.Repair.Selected.transfer
#print axioms Green27.Repair.Selected.repeated_growth
