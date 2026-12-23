import Green27.WalkLaw

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def pick (x : ZMod p) : Law (ZMod p) where
  E := w.draw x
  add := w.draw_add x
  scale := w.draw_mul x
  mono := fun k => w.draw_mono (fun _ _ => k _)
  one := w.draw_one x

theorem pick_ok (x) : (w.pick x).Ensures fun j => (x,j) ∈ w.rows :=
  ⟨fun h => w.draw_mono h⟩

def path : ℕ → Page (ZMod p) → Bool → ZMod p → Law (Page (ZMod p))
  | 0, a, b, x => Law.single (stamp a b x)
  | k+1, a, b, x => (w.pick x).bind fun j =>
      if w.clash a.S x j then Law.dead else
      path k (w.ink a b x j) b (w.next x j)

theorem path_eval (k : ℕ) (a : Page (ZMod p)) (b : Bool) (x : ZMod p)
    (f : Page (ZMod p) → ℝ) :
    (w.path (k+1) a b x).E f =
      w.draw x (fun j => if w.clash a.S x j then 0 else
        (w.path k (w.ink a b x j) b (w.next x j)).E f) := by
  rw [path]
  change w.draw x _ = _
  congr 1
  funext j
  dsimp only
  split <;> rfl

theorem path_exact (k : ℕ) {a : Page (ZMod p)} (v : w.Valid a)
    (b : Bool) {x : ZMod p} (hx : x ∈ w.T.D) (free : k=0 → x ∉ a.S) :
    (w.path k a b x).Ensures fun c => w.Post a c b x (2*k+1) := by
  induction k generalizing a x with
  | zero =>
    rw [path]
    apply Law.single_aux
    exact (w.terminal v b hx (free rfl))
  | succ k ih =>
    rw [path]
    apply (w.pick_ok x).bind
    intro j r
    split
    · exact Law.dead_aux
    rename_i no
    have u := ih (w.ink_valid v b r) (w.labels r).2.2.1 (fun _ => (w.clear r no).2.2)
    rw [show 2*(k+1)+1=2*k+1+2 by omega]
    exact u.strengthen (fun _ e => w.path_step v r no e)

def tree (h : ℕ) : ℕ → Page (ZMod p) → Bool → ZMod p → Law (Page (ZMod p))
  | 0, a, b, x => w.path h a b x
  | d+1, a, b, x => (w.pick x).bind fun j =>
      (tree h d a b (w.next x j)).bind fun c =>
        (tree h d c b (w.leaf x j)).bind fun e =>
          tree h d e (!b) j

theorem tree_exact {h : ℕ} (pos : 0 < h) (d : ℕ) {a : Page (ZMod p)}
    (v : w.Valid a) (b : Bool) {x} (hx : x ∈ w.T.D) :
    (w.tree h d a b x).Ensures fun t => w.Post a t b x (slots h d) := by
  induction d generalizing a b x with
  | zero =>
    rw [tree,slots,pow_zero,one_mul]
    exact w.path_exact h v b hx (by omega)
  | succ d ih =>
    rw [tree,slots_succ]
    apply (w.pick_ok x).bind
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    apply (ih v b hn).bind
    intro c u
    apply (ih u.valid b hl).bind
    intro e t
    exact (ih t.valid (!b) hj).strengthen (fun _ f => w.tree_step r (slots_pos h d) u t f)

def sample (h : ℕ) (x : ZMod p) :=
  (w.tree h 3 blank false x).bind fun a =>
    if w.limited a then Law.single a else Law.dead

def Good (h : ℕ) (x : ZMod p) (a : Page (ZMod p)) :=
  a.S ⊆ w.T.D ∧ a.neg ⊆ a.S ∧ a.S.card ≤ slots h 3 ∧
    (∀ z, w.span z a.S ≤ edgeCap) ∧
    Word w.M (slots h 3*w.height) (x-a.val)

theorem sample_exact {h : ℕ} (pos : 0<h) {x : ZMod p} (hx : x ∈ w.T.D) :
    (w.sample h x).Ensures (w.Good h x) := by
  apply (w.tree_exact pos 3 w.init_valid false hx).bind
  intro a e
  split
  · rename_i l
    apply Law.single_aux
    refine ⟨e.valid.sub,e.valid.neg,by simpa [blank] using e.size,w.controlled e.valid l,?_⟩
    have b : (blank (p:=p)).val = 0 := by simp [blank,Page.val,sumSigns]
    simpa [b,sig] using e.exactness
  exact Law.dead_aux

end Tab.Residual
end
#print axioms Tab.Residual.tree_exact
#print axioms Tab.Residual.sample_exact

end Green27.Sparse
