import Green27.Transfer
import Mathlib.Data.Nat.Log

namespace Green27
noncomputable section

def binaryPrefix (p j : ℕ) : ℕ := p/2^j

theorem binaryPrefix_zero (p : ℕ) : binaryPrefix p 0=p := by simp [binaryPrefix]

theorem binaryPrefix_step (p j : ℕ) :
    binaryPrefix p j=2*binaryPrefix p (j+1)+binaryPrefix p j%2 := by
  have h := Nat.mod_add_div (binaryPrefix p j) 2
  have heq : binaryPrefix p (j+1)=binaryPrefix p j/2 := by
    simp only [binaryPrefix,pow_succ,Nat.div_div_eq_div_mul]
  rw [heq]
  omega

theorem binaryPrefix_pos {p j : ℕ} (hp : 0 < p) (hj : j ≤ Nat.log 2 p) : 0 < binaryPrefix p j := by
  apply Nat.div_pos
  · exact (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 (by omega))
  · positivity

theorem binaryPrefix_antitone (p : ℕ) : Antitone (binaryPrefix p) := by
  intro j k hjk
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hjk) (by positivity)

theorem binaryPrefix_strict {p j k : ℕ} (hp : 0 < p) (hjk : j < k) (hk : k ≤ Nat.log 2 p) :
    binaryPrefix p k < binaryPrefix p j := by
  have hpos := binaryPrefix_pos hp (show j+1 ≤ Nat.log 2 p by omega)
  have hstep := binaryPrefix_step p j
  have hmono := binaryPrefix_antitone p (show j+1 ≤ k by omega)
  omega

theorem binaryPrefix_last {p : ℕ} (hp : 0 < p) : binaryPrefix p (Nat.log 2 p)=1 := by
  have hlo := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  have hpow : 0 < (2 : ℕ)^(Nat.log 2 p) := by positivity
  have hpos := binaryPrefix_pos hp (le_refl (Nat.log 2 p))
  have hdiv : p/(2^Nat.log 2 p) < 2 := by
    apply (Nat.div_lt_iff_lt_mul hpow).mpr
    simpa only [pow_succ,mul_comm] using hhi
  change p/2^Nat.log 2 p=1
  change 0 < p/2^Nat.log 2 p at hpos
  omega

theorem binaryPrefix_le_half {p j : ℕ} (hj : 1 ≤ j) : binaryPrefix p j ≤ p/2 := by
  simpa [binaryPrefix] using binaryPrefix_antitone p hj

theorem binary_log_pos {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Nat.log 2 p := by
  apply Nat.le_log_of_pow_le (by norm_num)
  simpa using hp

end
end Green27
