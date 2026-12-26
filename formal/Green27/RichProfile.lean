import Green27.RichGrowth
import Green27.FinePrime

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
def freimanR (S : Finset G) : Set (S → ℤ) := {a | ∃ x y u v : S,
  x.val+y.val=u.val+v.val ∧ a=pulse x 1-pulse y (-1)-pulse u 1-pulse v 1}
abbrev U₂ (S : Finset G) := GroupOf (freimanR S)

theorem pulse_form {S : Finset G} {L : Type} [AddCommGroup L]
    (b : S → L) (x y u v : S) :
    (∑ i : S, (pulse x 1-pulse y (-1)-pulse u 1-pulse v 1) i • b i) =
      b x+b y-b u-b v := by
  have k (i : S) (d : ℤ) : ∑ j : S, pulse i d j • b j = d • b i := by
    simp [pulse,ite_smul]
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,k,one_smul,neg_smul,sub_neg_eq_add]

theorem freiman_iff {L : Type} [AddCommGroup L] {b : S → L} :
    respects (freimanR S) b ↔ ∀ x y u v : S, x.val+y.val=u.val+v.val → b x+b y=b u+b v := by
  constructor
  · intro e x y u v h
    have t := e _ ⟨x,y,u,v,h,rfl⟩
    rw [pulse_form] at t
    linear_combination (norm:=abel) t
  rintro h a ⟨x,y,u,v,e,rfl⟩
  rw [pulse_form,h x y u v e]
  abel

theorem freiman_short (S : Finset G) : short (freimanR S) := by
  rintro a ⟨x,y,u,v,_,rfl⟩
  have b (i : S) (d : ℤ) : ∑ j, |(pulse i d j:ℝ)| = |(d:ℝ)| := by
    simp [pulse,apply_ite abs]
  refine le_trans (sum_le_sum (s:=univ) (g:=fun j => |(pulse x 1 j:ℝ)| + |(pulse y (-1) j:ℝ)| +
    |(pulse u 1 j:ℝ)| + |(pulse v 1 j:ℝ)|) (fun j _ => ?_)) ?_
  · simp only [Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  simp only [sum_add_distrib,b]
  norm_num

theorem freiman_rows {E : Type} [Fintype E] [DecidableEq E] (f : Frame S E)
    (eq : ∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) :
    includes (freimanR S) f.sys (signs S E) := by
  intro x e pe
  have a : e ∈ f.star x := by
    by_contra n
    exact pe (show f.prob x e=0 from if_neg n)
  exact ⟨x,f.y x e,f.u x e,f.v x e,eq x e a,rfl⟩

def dissociated (D : Finset G) :=
  Set.InjOn (fun t : Finset G => ∑ x ∈ t, x) (D.powerset : Set (Finset G))

theorem subset_word {D : Finset G} (sub : D ⊆ S) (n : ℕ) (big : S.card ≤ n) :
    Word S n (∑ i ∈ D, i) := by
  refine ⟨fun x => if x.val ∈ D then 1 else 0,?_,?_⟩
  · apply le_trans _ big
    rw [← Fintype.card_coe S,← card_univ]
    convert (sum_le_sum (s:=(univ : Finset S))
      (fun x _ => show (if x.val ∈ D then (1:ℤ) else 0).natAbs ≤ 1 by split <;> simp)) using 1
    simp
  simp only [ite_smul,one_smul,zero_smul]
  rw [← sum_subtype S (fun i => Iff.rfl) (fun i => if i ∈ D then i else 0),← sum_filter]
  simp [filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem diss_bound {n R : ℕ} {C : ℝ} (p : 0 < C) (m : 1 ≤ n) (sz : S.card ≤ n)
    (h : growth n R C S) {D : Finset G} (d : D ⊆ S) (u : dissociated D) :
    D.card*Real.log 2 ≤ C*Real.sqrt n + C*R*Real.log (2*n:ℝ) := by
  let Y : Set G := {x | Word S n x}
  obtain ⟨fin,t⟩ := h n m
  let F := fun s : Finset G => ∑ x ∈ s, x
  have sub : (↑(D.powerset.image F) : Set G) ⊆ Y := by
    intro x hx
    obtain ⟨U,k,rfl⟩ := mem_image.mp hx
    exact subset_word ((mem_powerset.mp k).trans d) n sz
  have a := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset,card_image_of_injOn u,card_powerset] at a
  have b : (2:ℝ)^D.card ≤ Y.ncard := by exact_mod_cast a
  rw [← Real.log_pow]
  exact (Real.log_le_log (by positivity) b).trans t
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Universal
def simultaneous (n R : ℕ) (C : ℝ) (S : Finset G) : Prop :=
  growth n R C S ∧
  (finrank ℤ (U₂ S):ℝ) ≤ C*R ∧
  Finite (Submodule.torsion ℤ (U₂ S)) ∧
  Real.log (Nat.card (Submodule.torsion ℤ (U₂ S)):ℝ) ≤ C*Real.sqrt n ∧
  ∀ (p : ℕ) [Fact p.Prime] (b : S → ZMod p), respects (freimanR S) b →
    ∀ h : ℕ, 1 ≤ h → C*(Real.sqrt n+R*Real.log (2*h:ℝ)) < Real.log p →
      rectified (univ.image b) h

theorem combined {n R : ℕ} {C c : ℝ} {a : Parameters}
    {E : Type} [Fintype E] [DecidableEq E] (f : Frame S E)
    (p : 3 ≤ c) (dp : 0 < δ) (sm : 1 ≤ nV S) (mn : nV S ≤ n)
    (roots : f.sys.roots a.r (a.L S) = univ)
    (dim : (finrank ℝ (space (freimanR S)):ℝ) ≤ 96/δ*R)
    (B : Bound a c f.sys (freimanR S))
    (cc : bigC δ (c+3) ≤ C) (cR : 96/δ ≤ C) :
    simultaneous n R C S := by
  have cp : c+3 ≤ C := (le_max_left _ _).trans cc
  have pc : 0 < C := by linarith
  have q : (univ \ f.sys.roots a.r (a.L S)).card = 0 := by rw [roots];simp
  unfold Bound at B
  rw [q] at B
  obtain ⟨eq,_,ft,tor,P⟩ := B
  let d := finrank ℝ (space (freimanR S))
  have cov (h : ℕ) (hh : 1 ≤ h) :
      Cells (solutions (freimanR S)) (cost c (nV S) 0 d h) (fine (freimanR S) h) := by
    obtain ⟨m,k,w,l⟩ := P h hh
    let U (i : Fin m) := {x | ∃ y : solutions (freimanR S), w y=i ∧ y.val=x}
    refine ⟨univ.image U,?_,?_,?_⟩
    · exact (Nat.cast_le.mpr (card_image_le.trans (by simp : (univ : Finset (Fin m)).card ≤ m))).trans k
    · intro x hx
      let y : solutions (freimanR S) := ⟨x,hx⟩
      exact ⟨_,mem_image_of_mem U (mem_univ (w y)),y,rfl,rfl⟩
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    constructor
    · rintro x ⟨y,_,rfl⟩;exact y.property
    rintro x ⟨u,r,rfl⟩ y ⟨v,s,rfl⟩
    exact l u v (r.trans s.symm)
  have est (h : ℕ) (hh : 1 ≤ h) (y : ℝ) (yp : 0 ≤ y) (bd : y ≤ 4*cost c (nV S) 0 d h) :
      Real.log y ≤ C*Real.sqrt n+C*R*Real.log (2*h:ℝ) := by
    have z : 0 ≤ Real.log (2*h:ℝ) := Real.log_nonneg (by
      have l : (1:ℝ) ≤ h := by exact_mod_cast hh
      linarith)
    exact (log_bound p sm hh yp bd).trans ((absorb (by linarith) dp mn hh dim).trans
      (add_le_add (mul_le_mul_of_nonneg_right cc (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg _)) z)))
  refine ⟨?_,?_,ft,?_,?_⟩
  · intro h hh
    have v : respects (freimanR S) (fun i : S => i.val) := freiman_iff.mpr (fun _ _ _ _ e => e)
    have g := sumset_of_cover h hh (cov h hh) v
    simp only [univ_eq_attach S,attach_image_val] at g
    exact ⟨g.1,est h hh _ (Nat.cast_nonneg _) g.2⟩
  · rw [eq];exact dim.trans (mul_le_mul_of_nonneg_right cR (Nat.cast_nonneg _))
  · simp only [Nat.cast_zero,add_zero] at tor
    exact tor.trans (mul_le_mul (by linarith) (Real.sqrt_le_sqrt mn) (Real.sqrt_nonneg _) pc.le)
  intro z prime b rel h hh j
  let Q := cost c (nV S) 0 d h
  have pos : 0 < Q := by unfold Q cost;positivity
  have low := multiplier_count hh pos (cov h hh) rel
  have l : Real.log Q ≤ C*Real.sqrt n+C*R*Real.log (2*h:ℝ) :=
    est h hh Q pos.le (by change Q ≤ 4*Q;linarith)
  have t : 1 < (z:ℝ)/Q := (one_lt_div pos).mpr
    ((Real.log_lt_log_iff pos (by exact_mod_cast (Fact.out : z.Prime).pos)).mp (by linarith))
  let A := univ.image b
  have e : 1 < (multipliers A h).card := by exact_mod_cast t.trans_le low
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp e
  have useK (k : ZMod z) (hk : k ∈ multipliers A h) (n : k ≠ 0) : rectified A h :=
    ⟨k,n,(mem_filter.mp hk).2,freiman hh n (mem_filter.mp hk).2⟩
  by_cases zero : x=0
  · exact useK y hy (fun r => ne (zero.trans r.symm))
  exact useK x hx zero
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
def JointTransfer (δ σ K : ℝ) (N : ℕ) (C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (R : ℕ),
    N ≤ A.card → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
    S ⊆ A → δ*A.card/4 ≤ (S.card:ℝ) →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Frame S E),
      f.minimum (δ*A.card/4) → f.bounded R →
      (∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) →
      simultaneous A.card R C S

theorem joint_transfer (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ N C, 2 ≤ N ∧ 0 < C ∧ JointTransfer δ σ K N C := by
  let a := param δ σ K dp du sp su kp
  obtain ⟨M,c,p,u⟩ := Universal.fine_theorem a
  let N := max 2 ⌈4*(M+1:ℝ)/δ⌉₊
  refine ⟨N,max (bigC δ (c+3)) (96/δ),le_max_left _ _,
    lt_of_lt_of_le (by positivity : (0:ℝ)<96/δ) (le_max_right _ _),?_⟩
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
  have inc := freiman_rows f eq
  have rank := f.rank dp (by linarith) mm l rs t _ (row_real inc)
  exact combined f p dp sm mm z rank (u S E f.sys m2 s (signs S E) _ inc (freiman_short _))
    (le_max_left _ _) (le_max_right _ _)
open Table
def JointTarget : Prop :=
  ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      let n := A.card
      N ≤ n → differences A R → (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ) →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(restricted A).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ simultaneous n R C B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (repeated A x)).card:ℝ)) → simultaneous n R C A))

theorem joint : JointTarget := by
  intro δ σ K dp du sp su kp
  obtain ⟨N,C,n2,cp,h⟩ := joint_transfer dp du sp su kp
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
#print axioms Green27.Repair.Selected.freiman_iff
#print axioms Green27.Repair.Selected.freiman_short
#print axioms Green27.Repair.Selected.freiman_rows
#print axioms Green27.Repair.Selected.diss_bound
#print axioms Green27.Repair.Selected.combined
#print axioms Green27.Repair.Selected.joint_transfer
#print axioms Green27.Repair.Selected.joint
