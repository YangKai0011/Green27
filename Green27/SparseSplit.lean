import Green27.SparsePetals

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Turn
variable (t : Turn G)

theorem tri (std : t.Bounded) (x y : G) : |t.f (x+y)| ≤ |t.f x| + |t.f y| := by
  rcases lt_or_ge (|t.f x| + |t.f y|) (1/2) with e|e
  · exact t.short_add std le_rfl le_rfl e
  · exact (std _).trans e

theorem neg_le (std : t.Bounded) (x : G) : |t.f (-x)| ≤ |t.f x| := by
  rcases lt_or_ge |t.f x| (1/2) with e|e
  · obtain ⟨z,h⟩ := t.add (-x) x
    rw [neg_add_cancel,t.zero] at h
    obtain ⟨l,r⟩ := abs_le.mp (std (-x))
    obtain ⟨s,u⟩ := abs_lt.mp e
    have a : (-1:ℝ) < (z:ℝ) := by linarith
    have b : (z:ℝ) < 1 := by linarith
    have a' : (-1:ℤ) < z := by exact_mod_cast a
    have b' : z < (1:ℤ) := by exact_mod_cast b
    rw [show z=0 by omega, Int.cast_zero] at h
    rw [show t.f (-x) = -t.f x by linarith, abs_neg]
  · exact (std _).trans e

theorem sub (std : t.Bounded) (x y : G) : |t.f (x-y)| ≤ |t.f x| + |t.f y| := by
  rw [sub_eq_add_neg]
  exact (t.tri std _ _).trans (add_le_add le_rfl (t.neg_le std y))

theorem triangle_sum (std : t.Bounded) {I : Type*} (u : I → G) (T : Finset I) :
    |t.f (∑ i ∈ T, u i)| ≤ ∑ i ∈ T, |t.f (u i)| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [t.zero]
  | @insert a T h ih =>
    rw [sum_insert h,sum_insert h]
    exact (t.tri std _ _).trans (add_le_add le_rfl ih)

def Small (S : Finset G) (r : ℝ) : Prop := ∀ f ∈ S, |t.f f| ≤ r

end Turn

/-- Cut a finite set into a partition encoded by integer colours. -/
def Divides {I : Type*} (R : Finset I) (good : Finset I → Prop) :=
  ∃ tag : I → ℕ, ∀ k : ℕ, good (R.filter fun i => tag i = k)

namespace Divides
variable {I : Type*} [DecidableEq I] {R T : Finset I} {good : Finset I → Prop}

theorem single (g : good R) (z : good ∅) : Divides R good := by
  refine ⟨fun _ => 0,fun k => ?_⟩
  by_cases e : 0=k
  · simpa [e.symm] using g
  · simpa [e] using z

theorem glue (sub : T ⊆ R) (u : Divides T good) (v : Divides (R \ T) good) :
    Divides R good := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨r,hr⟩ := v
  let f (i : I) := if i ∈ T then 2*l i else 2*r i+1
  refine ⟨f,fun k => ?_⟩
  by_cases even : k%2 = 0
  · have eq : R.filter (fun i => f i=k) = T.filter (fun i => l i=k/2) := by
      ext i
      by_cases h : i ∈ T
      · simp [f,h,sub h]; omega
      · simp [f,h]; omega
    rw [eq]
    exact hl _
  · have eq : R.filter (fun i => f i=k) = (R \ T).filter (fun i => r i=k/2) := by
      ext i
      by_cases h : i ∈ T
      · simp [f,h]; omega
      · simp [f,h]; omega
    rw [eq]
    exact hr _

theorem weaken {g' : Finset I → Prop} (h : Divides R good)
    (incl : ∀ S, good S → g' S) : Divides R g' := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun k => incl _ (hf k)⟩
end Divides

namespace Split
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
open scoped Classical

def mass (w : I → V) (f : I → V → G) (T : Finset I) := ∑ i ∈ T, f i (w i)

variable (label : V → G) (f : I → V → G)

def Good (N : V → Finset V) (F : Finset G) (w : I → V) (T : Finset I) :=
  mass w f T ∈ F ∧ ∀ i ∈ T, ∀ j ∈ T, w j ∈ N (w i)

noncomputable def layer (F : Finset G) (R : Finset I) :=
  univ.filter (fun w : I → V => mass w f R ∈ F)

noncomputable def enlarge [Fintype G] (F : Finset G) (S : Finset V) :=
  univ.filter (fun x : G => ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ →
     t.Small F δ → (∀ v ∈ S, |t.f (label v)| ≤ δ) → |t.f x| ≤ 10*δ)

theorem sub_enlarge [Fintype G] (F : Finset G) (S : Finset V) :
    F ⊆ enlarge label F S := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,fun t _ δ hδ sm _ => (sm _ hz).trans (by linarith)⟩

theorem split_cost [Fintype G] (bound : ∀ i v, ∀ t : Turn G, t.Bounded →
    |t.f (f i v)| ≤ |t.f (label v)|)
    (n : Fintype.card I = 8) {F : Finset G} {S : Finset V}
    {w v : I → V} {T R : Finset I} (sub : T ⊆ R)
    (hw : mass w f R ∈ F) (hv : mass v f R ∈ F) (eq : Petal.agree T w v)
    (hit : ∀ i ∈ R \ T, v i ∈ S) :
    mass w f T ∈ enlarge label F S ∧ mass w f (R \ T) ∈ enlarge label F S := by
  have sums (a : I → V) : mass a f (R \ T) + mass a f T = mass a f R :=
    sum_sdiff sub
  have id : mass w f T = mass v f T :=
    sum_congr rfl fun i hi => by rw [eq i hi]
  have upper (t : Turn G) (std : t.Bounded) (δ : ℝ) (pos : 0 ≤ δ)
      (sm : t.Small F δ) (loc : ∀ a ∈ S, |t.f (label a)| ≤ δ) :
      |t.f (mass w f T)| ≤ 9*δ := by
    have h : |t.f (mass v f (R \ T))| ≤ 8*δ := by
      have hcard : ((R \ T).card:ℝ) ≤ 8 := by exact_mod_cast (card_le_univ _).trans_eq n
      refine (t.triangle_sum std (fun i => f i (v i)) _).trans ?_
      refine (sum_le_sum (g:=fun _ => δ)
        (fun i hi => (bound _ _ t std).trans (loc _ (hit i hi)))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard pos
    rw [id,show mass v f T = mass v f R - mass v f (R \ T) by rw [← sums v]; abel]
    exact (t.sub std _ _).trans (by linarith [sm _ hv])
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · intro t std δ pos sm loc
    linarith [upper t std δ pos sm loc]
  · intro t std δ pos sm loc
    rw [show mass w f (R \ T) = mass w f R - mass w f T by rw [← sums w]; abel]
    exact (t.sub std _ _).trans (by linarith [sm _ hw,upper t std δ pos sm loc])

end Split

namespace Split
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [Fintype G]
open scoped Classical

/-- The layer number bounds the number of positions, even with repetitions.
Eight levels suffice. The small set and graph work simultaneously for every
row with the indicated signed mass. -/
theorem split_all (label : V → G) (f : I → V → G)
    (bound : ∀ i v, ∀ t : Turn G, t.Bounded → |t.f (f i v)| ≤ |t.f (label v)|)
    (n : Fintype.card I = 8) {q r : ℕ} (pos : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    (d : ℕ) (F : Finset G) (zero : 0 ∈ F) :
    ∃ (S : Finset V) (N : V → Finset V) (E : Finset G),
      q*S.card ≤ d*Fintype.card V ∧ F ⊆ E ∧
      (∀ x, x ∈ N x ∧ (N x).card ≤ 1+d*Petal.dstep r) ∧
      (∀ x y, y ∈ N x → x ∈ N y) ∧
      (∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ → t.Small F δ →
        (∀ v ∈ S, |t.f (label v)| ≤ δ) → t.Small E (10^d*δ)) ∧
      ∀ w : I → V, ∀ R : Finset I, R.card ≤ d → mass w f R ∈ F →
        Divides R (Good f N E w) := by
  induction d generalizing F with
  | zero =>
    refine ⟨∅,fun x => {x},F,by simp,Subset.rfl,by simp,?_,?_,?_⟩
    · simp [eq_comm]
    · intro t std δ _ sm _
      simpa using sm
    · intro w R hR h
      have eq := card_eq_zero.mp (by omega : R.card = 0)
      subst R
      apply Divides.single <;> simp [Good,mass,zero]
  | succ d ih =>
    obtain ⟨B,hB,hit⟩ := Petal.sample (layer f F) n pos room
    let E₀ := enlarge label F B
    have incl : F ⊆ E₀ := sub_enlarge label F B
    obtain ⟨S,N,E,cost,sub,self,sym,estimate,rec⟩ := ih E₀ (incl zero)
    let V₀ := Petal.raw (layer f F) r
    let M := fun v => N v ∪ V₀ v
    refine ⟨B ∪ S,M,E,?_,incl.trans sub,?_,?_,?_,?_⟩
    · refine (Nat.mul_le_mul_left q (card_union_le _ _)).trans ?_
      rw [mul_add,add_mul,one_mul,add_comm (q*B.card)]
      exact Nat.add_le_add cost hB
    · intro x
      refine ⟨mem_union_left _ (self x).1,?_⟩
      refine (card_union_le _ _).trans ((Nat.add_le_add (self x).2
        (Petal.raw_bound (layer f F) rp n x)).trans ?_)
      rw [add_mul,one_mul,add_assoc]
    · intro x y hy
      rcases mem_union.mp hy with h|h
      · exact mem_union_left _ (sym x y h)
      · obtain ⟨R,w,a,b,c⟩ := (Petal.raw_spec _ _).mp h
        exact mem_union_right _ ((Petal.raw_spec _ _).mpr ⟨R,w,a,c,b⟩)
    · intro t std δ posδ sm loc
      have te : t.Small E₀ (10*δ) := by
        intro z hz
        exact (mem_filter.mp hz).2 t std δ posδ sm (fun v hv => loc _ (mem_union_left _ hv))
      rw [pow_succ,mul_assoc]
      exact estimate t std _ (by linarith) te (fun v hv =>
        (loc _ (mem_union_right _ hv)).trans (by linarith))
    · intro w R hR good
      have restart (T : Finset I) (small : T.card ≤ d) (cost : mass w f T ∈ E₀) :
          Divides T (Good f M E w) :=
        (rec w T small cost).weaken (fun _ h => ⟨h.1,fun i hi j hj =>
          mem_union_left _ (h.2 i hi j hj)⟩)
      by_cases packing : ∃ T, (T : Finset I).Nonempty ∧ T ⊂ R ∧
          Petal.packing (Petal.family (layer f F R) R T w) r
      · obtain ⟨T,ne,proper,hpack⟩ := packing
        obtain ⟨v,hv,eq,hits⟩ := hit R T w hpack
        obtain ⟨l,u⟩ := split_cost label f bound n proper.1 good (mem_filter.mp hv).2 eq hits
        have ht := card_lt_card proper
        have hp := card_pos.mpr ne
        have hs := card_sdiff_add_card_eq_card proper.1
        exact Divides.glue proper.1 (restart T (by omega) l) (restart _ (by omega) u)
      · have rem : w ∈ Petal.residual (layer f F R) R r := by
          simp only [Petal.residual,layer,mem_filter,mem_univ,true_and]
          exact ⟨good,fun T ne pr pack => packing ⟨T,ne,pr,pack⟩⟩
        apply Divides.single
        · refine ⟨sub (incl good),fun i hi j hj => mem_union_right _ ?_⟩
          exact (Petal.raw_spec _ _).mpr ⟨R,w,rem,mem_image_of_mem w hi,mem_image_of_mem w hj⟩
        · simp [Good,mass,sub (incl zero)]
end Split
#print axioms Split.split_all

end Green27.Sparse
