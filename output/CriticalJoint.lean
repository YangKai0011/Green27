import CriticalPartition
set_option maxHeartbeats 1400000
namespace Green27.Repair.Endpoint
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
open Selected Additive Module Duality Universal
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {δ K : ℝ} {S : Finset G}
def Strong (δ : ℝ) (n R : ℕ) (C : ℝ) (A : Finset G) :=
  simultaneous n R C A ∧ (finrank ℤ (U₂ A):ℝ) ≤ 48/δ*R

theorem combined {n R : ℕ} {C c : ℝ}
    (p : 3 ≤ c) (dp : 0 < δ) (sm : 1 ≤ nV S) (mn : nV S ≤ n)
    (dim : (finrank ℝ (space (freimanR S)):ℝ) ≤ 96/δ*R)
    {d' : ℝ} (B : Partition (freimanR S) c d')
    (cc : bigC δ (c+3) ≤ C) (cR : 96/δ ≤ C) :
    simultaneous n R C S := by
  have cp : c+3 ≤ C := (le_max_left _ _).trans cc
  have pc : 0 < C := by linarith
  obtain ⟨eq,_,ft,tor,P⟩ := B
  let d := finrank ℝ (space (freimanR S))
  have cov (h : ℕ) (hh : 1 ≤ h) :
      Cells (solutions (freimanR S)) (cost c (nV S) 0 d h) (fine (freimanR S) h) := by
    obtain ⟨m,k,w,l⟩ := P h hh
    have b : (m:ℝ) ≤ cost c (nV S) 0 d h := by
      refine k.trans ?_
      unfold cost
      rw [Nat.cast_zero,add_zero]
      have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
        (Real.exp_pos _).le
    let U (i : Fin m) := {x | ∃ y : solutions (freimanR S), w y=i ∧ y.val=x}
    refine ⟨univ.image U,?_,?_,?_⟩
    · exact (Nat.cast_le.mpr (card_image_le.trans (by simp : (univ : Finset (Fin m)).card ≤ m))).trans b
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
  · exact tor.trans (mul_le_mul (by linarith) (Real.sqrt_le_sqrt mn) (Real.sqrt_nonneg _) pc.le)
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

open System Geometry Duality Module

def JointTransfer (δ K : ℝ) (N : ℕ) (C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (R : ℕ),
    N ≤ A.card → (R:ℝ)*Real.log A.card ≤ K*Real.sqrt A.card →
    S ⊆ A → δ*A.card/4 ≤ (S.card:ℝ) →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Frame S E),
      f.minimum (δ*A.card/4) → f.bounded R →
      (∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) →
      Strong δ A.card R C S

theorem joint_transfer (dp : 0 < δ) (du : δ < 1/2) (kp : 1 ≤ K) :
    ∃ N C, 2 ≤ N ∧ 0 < C ∧ JointTransfer δ K N C := by
  have bp : 3 ≤ 32/δ := (le_div_iff₀ dp).mpr (by linarith)
  have kp' : 1 ≤ 16*K/δ := (le_div_iff₀ dp).mpr (by linarith)
  obtain ⟨M,c,p,u⟩ := critical_partition bp kp'
  let N := max 2 ⌈4*(M+4:ℝ)/δ⌉₊
  refine ⟨N,max (bigC δ (c+3)) (96/δ),le_max_left _ _,
    lt_of_lt_of_le (by positivity : (0:ℝ)<96/δ) (le_max_right _ _),?_⟩
  intro G _ _ A S R n up sub sz E _ _ f l t eq
  have n2 := (max_le_iff.mp n).1
  have np : (0:ℝ) < A.card := by positivity
  have pp : 0 < δ*A.card/4 := by positivity
  have m1 : (M:ℝ)+4 ≤ (S.card:ℝ) := by
    have y := Nat.le_of_ceil_le (max_le_iff.mp n).2
    rw [div_le_iff₀ dp] at y
    linarith
  have m2 : M ≤ Fintype.card S := by rw [Fintype.card_coe];exact_mod_cast (by linarith : (M:ℝ) ≤ S.card)
  have sm : 4 ≤ nV S := by rw [nV,Fintype.card_coe];linarith [Nat.cast_nonneg M (α:=ℝ)]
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

  have f0 := Critical.frame_flat f dp du (by linarith) mm l t
  have up' := Critical.entry_crit dp sm mm rs up
  have cov := u S E f.sys _ m2 f0 up' _ (freiman_rows f eq) (freiman_short S)
  have r : (finrank ℝ (space (freimanR S)):ℝ) ≤ 48/δ*R := by
    refine cov.2.1.trans ?_
    have k := rate dp (by linarith : 0 < nV S) mm rs
    rw [show 48/δ*R=3*(16*(R:ℝ)/δ) by ring]
    linarith only [k]
  have b : (finrank ℝ (space (freimanR S)):ℝ) ≤ 96/δ*R :=
    r.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) dp.le) (by positivity))
  exact ⟨combined p dp (by linarith) mm b cov (le_max_left _ _) (le_max_right _ _),
    by unfold U₂;rw [rank_eq]; exact r⟩

open Selected.Table
/-- Uniform strengthening at the critical difference threshold. -/
def Joint : Prop :=
  ∀ δ K : ℝ, 0 < δ → δ < 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      let n := A.card
      N ≤ n → differences A R → (R:ℝ)*Real.log n ≤ K*Real.sqrt n →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(restricted A).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ Strong δ n R C B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (repeated A x)).card:ℝ)) → Strong δ n R C A))

theorem joint : Joint := by
  intro δ K dp du kp
  obtain ⟨N,C,n2,cp,h⟩ := joint_transfer dp du kp
  refine ⟨N,C,n2,cp,?_⟩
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

theorem difference_tail (dp : 0 < δ) (du : δ < 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → (R:ℝ)*Real.log A.card ≤ K*Real.sqrt A.card →
      δ*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ)-(restricted A).card →
      δ*(A.card:ℝ)^2/4 ≤ (↑(∑ d ∈ heavy A R, (freq A d).card^2):ℝ) ∨
        ∃ S ⊆ A, δ*A.card/4 ≤ (S.card:ℝ) ∧ growth A.card R C S := by
  obtain ⟨N,C,n2,cp,h⟩ := Critical.transfer dp du kp
  refine ⟨N,C,cp,?_⟩
  intro G _ _ A R hn up dense
  apply or_iff_not_imp_left.mpr
  intro tail
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  let E := chosen A \ bad A R f
  have inside' (p) (hp : p ∈ E) := inside H p (mem_sdiff.mp hp).1
  have four' (p) (hp : p ∈ E) := four H p (mem_sdiff.mp hp).1
  have lin (S) (sub : S ⊆ A) (x) (m : x ∈ S) :
      (through (retained E (ends f) S) (ends f) x).card ≤ 2*S.card := by
    refine (card_le_card ?_).trans (linear H S sub x m)
    intro p hp
    simp only [E,through,retained,mem_sdiff,mem_filter] at hp ⊢
    tauto
  have ed : δ*(A.card:ℝ)^2/2 ≤ (E.card:ℝ) := by
    have v := card_sdiff_add_card_eq_card (show bad A R f ⊆ chosen A from filter_subset _ _)
    have z : (E.card:ℝ)+(bad A R f).card = (chosen A).card := by exact_mod_cast v
    have d : ((bad A R f).card:ℝ) ≤ 2*↑(∑ d ∈ heavy A R, (freq A d).card^2) := by
      exact_mod_cast discard H R
    linarith only [z,d,tail,dense_chosen dp dense]
  obtain ⟨S,sub,sz,_,low⟩ := prune A E (ends f) inside' four' lin δ dp (by linarith)
    (card_pos.mp (by omega)) ed
  obtain ⟨t,b⟩ := safe (R:=R) H sub
  exact ⟨S,sub,sz,h G A S R hn up sub sz _ t.frame (t.min_degree low) b t.additive⟩


end
end Green27.Repair.Endpoint
#print axioms Green27.Repair.Endpoint.joint
#print axioms Green27.Repair.Endpoint.difference_tail
