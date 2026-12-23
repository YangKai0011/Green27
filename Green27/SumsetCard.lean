import Green27.Transfer
import Mathlib.Data.Finset.Sym

namespace Green27
noncomputable section

def symmetricPairSum {G : Type*} [AddCommGroup G] : Sym2 G → G :=
  Sym2.lift ⟨fun a b => a+b,add_comm⟩

theorem sumset_eq_symmetric_image {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) : Sumset C=C.sym2.image symmetricPairSum := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sumset.mp hx
    exact Finset.mem_image.mpr ⟨s(a,b),Finset.mk_mem_sym2_iff.mpr ⟨ha,hb⟩,rfl⟩
  · intro hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    induction q using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb⟩ := Finset.mk_mem_sym2_iff.mp hq
      exact add_mem_sumset ha hb

theorem sumset_card_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) : (Sumset C).card ≤ Nat.choose (C.card+1) 2 := by
  rw [sumset_eq_symmetric_image]
  exact Finset.card_image_le.trans (Finset.card_sym2 C).le

theorem sumset_card_le_of_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) {n : ℕ} (hn : C.card ≤ n) :
    (Sumset C).card ≤ Nat.choose (n+1) 2 :=
  (sumset_card_le_choose C).trans (Nat.choose_le_choose 2 (by omega))

end
end Green27
