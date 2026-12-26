import Green27.ExactRows

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
def params : Data :=
  ⟨2,0.00000000001,0.0000001,0.00000001,0.000000001,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def μ : ℝ := beta/2
theorem μp : 0 < μ := by norm_num [μ,beta]
def plan := params.chosen μ μp

theorem convert_power {x y n m : ℝ} (p : 1 ≤ n)
    (l : n^(1-beta/2) ≤ m) (q : 0 ≤ y) (z : x ≤ (1-beta/2)*y) :
    n^x ≤ m^y := by
  have v : 0 < n := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le p z).trans ?_
  rw [Real.rpow_mul v.le]
  exact Real.rpow_le_rpow (by positivity) l q

theorem sz : nV w.T.D = (w.T.D.card:ℝ) := by rw [nV,Fintype.card_coe]
theorem upper (s : Scale A.card) : nV w.T.D ≤ (A.card:ℝ) := by
  rw [sz];exact_mod_cast (w.bounds s).2
theorem positive : 0 < nV w.T.D := by rw [sz];exact_mod_cast w.size_pos

structure TableBounds (T : Rows V E) : Prop where
  loss : T.missing ≤ 30*nV V^(2-beta/2)
  out : ∀ x z, number (T.output x z) ≤ 2
  crossing : ∀ x z, number (T.cross x z) ≤ nV V^(1/2+alpha)
  light : ∀ x z, number (T.light x z) ≤ nV V^(1/2-(0.0000001:ℝ))
  rect : ∀ Y W : Finset V, (Y.card:ℝ) ≤ nV V^(1/2+(0.000000001:ℝ)) →
    (W.card:ℝ) ≤ nV V^(1/2+(0.000000001:ℝ)) →
      T.records Y W < nV V^(3/2-(0.00000001:ℝ))

theorem data (s : Scale A.card) (l : (A.card:ℝ)^(1-beta/2) ≤ nV w.T.D) :
    TableBounds (rows w) := by
  have np : 1 ≤ (A.card:ℝ) := by exact_mod_cast (Nat.le_of_succ_le s.big)
  refine ⟨?_,output_two w,?_,?_,?_⟩
  · have t := (w.missing_sum s).trans (mul_le_mul_of_nonneg_left (convert_power np l
      (by norm_num [beta] : 0 ≤ 1-beta/2) (by norm_num [beta])) (by norm_num))
    rw [show 2-beta/2=1-beta/2+1 by ring,Real.rpow_add_one (positive w).ne',← mul_assoc]
    rw [sz] at t ⊢
    exact (missing w).trans ((div_le_iff₀ (by exact_mod_cast w.size_pos)).mp t)
  · intro x z
    exact (cross_size w s x z).trans (convert_power np l
      (by norm_num [alpha]) (by norm_num [alpha,beta,Strict.entryExp]))
  · intro x z
    exact (rare w s x z).trans (convert_power np l
      (by norm_num) (by norm_num [gap,beta]))
  intro Y W u v
  rw [show 1/2+(0.000000001:ℝ)=cutExp by norm_num [cutExp]] at u v
  refine lt_of_le_of_lt (rect w s Y W u v) ?_
  refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt
    (by norm_num [Strict.rectExp] : Strict.rectExp < 1.4999999895)) ?_
  exact convert_power np l (by norm_num) (by norm_num [beta])

theorem bounds {T : Rows V E} (h : TableBounds T) : T.Bounds params := by
  have e (x : ℝ) : nV V^x ≤ 2*nV V^x :=
    le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  refine ⟨h.out,?_,?_,?_⟩
  · intro i j
    have b : params.α=alpha := by norm_num [params,alpha]
    rw [b];exact (h.crossing _ _).trans (e _)
  · exact fun i j => (h.light _ _).trans (e _)
  exact fun Y W a b => (h.rect Y W a b).le.trans (e _)

def good := (rows w).sys.roots plan.r (plan.L w.T.D)
def reps : Finset (ZMod p) := (good w).image Subtype.val

theorem bad_reps (s : Scale A.card) (big : lossCost plan 30 μ ≤ (A.card:ℝ)^gap)
    (f : ((univ \ good w).card:ℝ) ≤ lossCost plan 30 μ*nV w.T.D^(1-μ/2)) :
    Cost A.card (w.T.D \ reps w).card badExp := by
  have v : w.T.D \ reps w ⊆ (univ \ good w).image Subtype.val := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_image.mpr ⟨⟨i,a⟩,mem_sdiff.mpr ⟨mem_univ _,fun h =>
      b (mem_image_of_mem _ h)⟩,rfl⟩
  have z : 0 ≤ lossCost plan 30 μ := by
    have b := plan.bp;have p := plan.pos;have q := μp
    unfold lossCost;positivity
  have k : Cost A.card (nV w.T.D^(1-μ/2)) (1-μ/2) :=
    ⟨Real.rpow_nonneg (positive w).le _,Real.rpow_le_rpow (positive w).le (upper w s) (by norm_num [μ,beta])⟩
  have c : Cost A.card (lossCost plan 30 μ) gap := ⟨z,big⟩
  exact ((c.prod k s).up s (b:=badExp) (by norm_num [μ,beta,gap,badExp])).smaller
    (Nat.cast_nonneg _) ((Nat.cast_le.mpr ((card_le_card v).trans card_image_le)).trans f)
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.data
#print axioms Green27.Repair.Rectangle.Exact.bad_reps
