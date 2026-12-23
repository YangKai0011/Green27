import Green27.SparseHit
import Green27.SparseReduce

namespace Green27.Sparse
open Finset

namespace Petal

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def packing (F : Finset (Finset V)) (r : ℕ) :=
  ∃ P : Finset (Finset V), P ⊆ F ∧ r ≤ P.card ∧ Set.PairwiseDisjoint (P : Set (Finset V)) id

theorem transversal (F : Finset (Finset V)) {r b : ℕ}
    (ne : ∀ s ∈ F, s.Nonempty) (lim : ∀ s ∈ F, s.card ≤ b)
    (small : ¬packing F r) :
    ∃ D : Finset V, D.card ≤ r*b ∧ ∀ s ∈ F, ∃ v ∈ s, v ∈ D := by
  classical
  let cand := F.powerset.filter (fun t : Finset (Finset V) => Set.PairwiseDisjoint (↑t : Set (Finset V)) id)
  have ok : (∅ : Finset (Finset V)) ∈ cand := by simp [cand]
  obtain ⟨P,hp,top⟩ := cand.exists_max_image card ⟨_,ok⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hp
  rw [mem_powerset] at sub
  have low : P.card ≤ r := le_of_not_ge (fun h => small ⟨P,sub,h,dis⟩)
  refine ⟨P.biUnion id,(card_biUnion_le_card_mul P id b
    (fun s e => lim s (sub e))).trans (Nat.mul_le_mul_right b low),?_⟩
  intro s hs
  by_contra! h
  have out : s ∉ P := by
    intro hin
    obtain ⟨v,hv⟩ := ne s hs
    exact h v hv (mem_biUnion.mpr ⟨s,hin,hv⟩)
  have ds : ∀ a ∈ P, Disjoint s a := fun a ha =>
    disjoint_left.mpr fun v hv hw => h v hv (mem_biUnion.mpr ⟨a,ha,hw⟩)
  have mem : insert s P ∈ cand := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs sub),?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with ei|hi' <;> rcases mem_insert.mp hj with ej|hj'
    · exact (hij (ei.trans ej.symm)).elim
    · rw [ei]; exact ds _ hj'
    · rw [ej]; exact (ds _ hi').symm
    · exact dis hi' hj' hij
  have htop := top _ mem
  rw [card_insert_of_notMem out] at htop
  omega

open scoped Classical

def agree (T : Finset I) (w v : I → V) := ∀ i ∈ T, w i = v i

noncomputable def family (F : Finset (I → V)) (R T : Finset I) (w : I → V) :=
  (F.filter (agree T w)).image (fun v => (R \ T).image v)

noncomputable def residual (F : Finset (I → V)) (R : Finset I) (r : ℕ) :=
  F.filter fun w => ∀ T : Finset I, T.Nonempty → T ⊂ R → ¬packing (family F R T w) r

noncomputable def reachable (F : Finset (I → V)) (R T : Finset I) (r : ℕ) (w : I → V) :=
  ((residual F R r).filter (agree T w)).biUnion (fun v => R.image v)

theorem reachable_size (F : Finset (I → V)) (R : Finset I) (r : ℕ)
    (small : R.card ≤ 8) (T : Finset I) (w : I → V)
    (hne : T.Nonempty) (sub : T ⊆ R) (l : ℕ) (num : R.card ≤ T.card + l)
    (rp : 1 ≤ r) :
    (reachable F R T r w).card ≤ 8*(64*r)^l := by
  induction l generalizing T w with
  | zero =>
    have eq : T = R := eq_of_subset_of_card_le sub (by omega)
    subst T
    have incl : reachable F R R r w ⊆ R.image w := by
      intro x hx
      obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i,hi,(mem_filter.mp hv).2 i hi⟩
    simpa using (card_le_card incl).trans (card_image_le.trans small)
  | succ l ih =>
    by_cases h : T = R
    · have h' := ih T w hne sub (by rw [h]; omega)
      exact h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ l)))
    have proper : T ⊂ R := ⟨sub,fun rev => h (Subset.antisymm sub rev)⟩
    by_cases non : ((residual F R r).filter (agree T w)).Nonempty
    · obtain ⟨v,hv⟩ := non
      obtain ⟨hres,hagree⟩ := mem_filter.mp hv
      have lack := (mem_filter.mp hres).2 T hne proper
      have fl : family F R T w = family F R T v := by
        have eq : agree T w = agree T v := by
          funext u
          apply propext
          exact ⟨fun a i hi => (hagree i hi).symm.trans (a i hi),
            fun a i hi => (hagree i hi).trans (a i hi)⟩
        simp only [family,eq]
      rw [← fl] at lack
      have un : (R \ T).Nonempty := sdiff_nonempty.mpr proper.2
      have pos : ∀ s ∈ family F R T w, s.Nonempty := by
        intro s hs
        obtain ⟨z,_,rfl⟩ := mem_image.mp hs
        exact un.image z
      have bnd : ∀ s ∈ family F R T w, s.card ≤ 8 := by
        intro s hs
        obtain ⟨z,_,rfl⟩ := mem_image.mp hs
        exact card_image_le.trans ((card_le_card sdiff_subset).trans small)
      obtain ⟨D,hd,hit⟩ := transversal _ pos bnd lack
      let next := fun p : I × V =>
        reachable F R (insert p.1 T) r (Function.update w p.1 p.2)
      let J := (R \ T) ×ˢ D
      have incl : reachable F R T r w ⊆ J.biUnion next := by
        intro x hx
        obtain ⟨z,hz,hx'⟩ := mem_biUnion.mp hx
        obtain ⟨hr,ha⟩ := mem_filter.mp hz
        have mem : (R \ T).image z ∈ family F R T w :=
          mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp hr).1,ha⟩,rfl⟩
        obtain ⟨y,hy,hyD⟩ := hit _ mem
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        apply mem_biUnion.mpr
        refine ⟨(j,z j),mem_product.mpr ⟨hj,hyD⟩,?_⟩
        apply mem_biUnion.mpr
        refine ⟨z,mem_filter.mpr ⟨hr,?_⟩,hx'⟩
        intro i hi
        change Function.update w j (z j) i = z i
        by_cases e : i=j
        · simp [e]
        · rw [Function.update_of_ne e]
          exact ha i ((mem_insert.mp hi).resolve_left e)
      have hj : J.card ≤ 64*r := by
        rw [show J = _ from rfl, card_product]
        have fst : (R \ T).card ≤ 8 := (card_le_card sdiff_subset).trans small
        exact (Nat.mul_le_mul fst hd).trans (by omega)
      have step : ∀ p ∈ J, (next p).card ≤ 8*(64*r)^l := by
        intro p hp
        obtain ⟨hi,ho⟩ := mem_sdiff.mp (mem_product.mp hp).1
        apply ih _ _ (insert_nonempty _ _) (insert_subset hi sub)
        rw [card_insert_of_notMem ho]; omega
      exact (card_le_card incl).trans ((card_biUnion_le_card_mul J next _ step).trans
        ((Nat.mul_le_mul_right _ hj).trans (by rw [pow_succ]; exact le_of_eq (by ring))))
    · simp [reachable,not_nonempty_iff_eq_empty.mp non]

end Petal
#print axioms Petal.reachable_size

namespace Petal
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype I]
open scoped Classical

/-- All neighbours generated by a frozen collection of uncut rows. -/
noncomputable def raw (W : Finset I → Finset (I → V)) (r : ℕ) (x : V) : Finset V :=
  univ.biUnion (fun R : Finset I =>
    R.biUnion fun i => reachable (W R) R {i} r (fun _ => x))

theorem raw_spec (W : Finset I → Finset (I → V)) (r : ℕ) {x y : V} :
    y ∈ raw W r x ↔ ∃ R : Finset I, ∃ w ∈ residual (W R) R r,
     x ∈ R.image w ∧ y ∈ R.image w := by
  constructor
  · intro h
    obtain ⟨R,_,h⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,hy⟩ := mem_biUnion.mp h
    obtain ⟨res,e⟩ := mem_filter.mp hw
    exact ⟨R,w,res,mem_image.mpr ⟨i,hi,(e _ (mem_singleton_self i)).symm⟩,hy⟩
  · rintro ⟨R,w,res,hx,hy⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨R,mem_univ _,mem_biUnion.mpr
      ⟨i,hi,mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨res,?_⟩,hy⟩⟩⟩
    intro j hj
    rw [mem_singleton.mp hj]

def dstep (r : ℕ) := 256 * (8 * (8*(64*r)^7))

theorem raw_bound (w : Finset I → Finset (I → V)) {r : ℕ} (rp : 1 ≤ r)
    (n : Fintype.card I = 8) (x : V) : (raw w r x).card ≤ dstep r := by
  have h : (univ : Finset (Finset I)).card = 256 := by
    simp [Fintype.card_finset,n]
  let f := fun R : Finset I => R.biUnion fun i => reachable (w R) R {i} r (fun _ => x)
  refine (card_biUnion_le_card_mul univ f (8*(8*(64*r)^7)) ?_).trans (by rw [h]; exact le_rfl)
  intro R _
  have hR : R.card ≤ 8 := (card_le_univ R).trans_eq n
  refine (card_biUnion_le_card_mul R _ (8*(64*r)^7) ?_).trans (Nat.mul_le_mul_right _ hR)
  intro i hi
  apply reachable_size _ _ _ hR _ _ (singleton_nonempty i) (singleton_subset_iff.mpr hi) 7 _ rp
  simpa

def complexity (s : ℕ) := 256 * (256 * s^8)

/-- One simultaneous sample for every large packing and every word. -/
theorem sample (W : Finset I → Finset (I → V)) {r q : ℕ}
    (n : Fintype.card I = 8) (pos : 0 < q)
    (room : (complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8)) :
    ∃ B : Finset V, q*B.card ≤ Fintype.card V ∧
      ∀ R T : Finset I, ∀ w : I → V, packing (family (W R) R T w) r →
        ∃ v ∈ W R, agree T w v ∧ ∀ i ∈ R \ T, v i ∈ B := by
  classical
  let J := Finset I × Finset I × (I → V)
  let F := fun i : J => family (W i.1) i.1 i.2.1 i.2.2
  let active := (univ : Finset J).filter (fun i => packing (F i) r)
  have existsP : ∀ i ∈ active, ∃ P : Finset (Finset V), P ⊆ F i ∧ r ≤ P.card ∧
        Set.PairwiseDisjoint (P : Set (Finset V)) id := fun i hi => (mem_filter.mp hi).2
  choose! P hp using existsP
  have size : (active.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8) := by
    apply lt_of_le_of_lt _ room
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have eq : Fintype.card J = complexity (Fintype.card V) := by
      simp [J,complexity,Fintype.card_finset,Fintype.card_fun,n]
    exact_mod_cast (card_le_univ active).trans_eq eq
  have lim : ∀ i ∈ active, ∀ s ∈ P i, s.card ≤ 8 ∧ s ⊆ (univ : Finset V) := by
    intro i hi s hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp ((hp i hi).1 hs)
    exact ⟨card_image_le.trans ((card_le_univ _).trans_eq n),subset_univ _⟩
  obtain ⟨B,_,sB,hit⟩ := Selection.hit univ active P pos
    (fun i hi => (hp _ hi).2.1) (fun i hi => (hp _ hi).2.2) lim size
  refine ⟨B,by simpa using sB,?_⟩
  intro R T w packed
  let i : J := (R,T,w)
  have hi : i ∈ active := mem_filter.mpr ⟨mem_univ _,packed⟩
  obtain ⟨s,hs,sub⟩ := hit i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((hp i hi).1 hs)
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,
    fun j hj => sub (mem_image_of_mem v hj)⟩
end Petal
#print axioms Petal.raw_bound
#print axioms Petal.sample

end Green27.Sparse
