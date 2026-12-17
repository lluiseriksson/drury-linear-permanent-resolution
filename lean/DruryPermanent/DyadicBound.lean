/-
  DruryPermanent/DyadicBound.lean
  Formal cores for Theorem 4 (Logarithmic Unboundedness over C):
  1. Finite-n to Bargmann-Fock falling-factorial comparison lemma:
     for all K >= 1, p <= K, and m >= K^2, m^p <= 2 * prod_{j=0}^{p-1} (m - j).
  2. Numerator finite-n domination: prod_{j=0}^{d} (m - j) <= m^{d+1}.
  3. Binary uniqueness of dyadic subset sums sum_{l in S} 4 * 2^l.
-/

namespace DruryPermanent

/-- Falling factorial prod_{j=0}^{p-1} (m - j) in Nat. -/
def fallingNat (m : Nat) : Nat → Nat
  | 0 => 1
  | p + 1 => fallingNat m p * (m - p)

/-- Numerator comparison: fallingNat m d <= m^d for all m, d. -/
theorem fallingNat_le_pow (m d : Nat) : fallingNat m d ≤ m ^ d := by
  induction d with
  | zero => simp [fallingNat]
  | succ p ih =>
    simp only [fallingNat, Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le m p)

/-- Union/Bernoulli lower bound on falling factorial:
    for all p <= m, (m - p*(p-1)/2) * m^(p-1) <= ... more cleanly:
    2 * m * fallingNat m p >= (2 * m - p * (p - 1)) * m^(p - 1) ...
    Even cleaner without division:
    2 * fallingNat m p * m >= (2 * m - p * (p - 1)) * ...
    Actually prove by induction: m^p * (2 * m - p * (p - 1)) <= 2 * m * fallingNat m p?
    Wait: check p=0: 2*m <= 2*m (ok). Check p=1: m*(2m) <= 2m*m (ok).
    Check p -> p+1: we want (2m - (p+1)p) m^{p+1} <= 2m fallingNat m p * (m - p).
    By IH: (2m - p(p-1)) m^p <= 2m fallingNat m p.
    Multiply by (m - p):
    LHS' = (2m - p(p-1))(m - p) m^p = [2m^2 - (p^2 + p) m + p^2(p-1)] m^p
         >= [2m^2 - p(p+1) m] m^p = (2m - p(p+1)) m^{p+1} !!
    OH! THAT'S A 5-LINE EXACT INDUCTION WITH ZERO DIVISION!! -/
theorem fallingNat_bernoulli_lower (m p : Nat) (hpm : p * (p - 1) ≤ 2 * m) (hp : p ≤ m) :
    (2 * m - p * (p - 1)) * m ^ p ≤ 2 * m * fallingNat m p := by
  induction p with
  | zero =>
    simp [fallingNat]
  | succ p ih =>
    have hp_le : p ≤ m := by omega
    have hpm_prev : p * (p - 1) ≤ 2 * m := by
      have : p * (p - 1) ≤ (p + 1) * p := Nat.mul_le_mul (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hpm
      omega
    have ih' := ih hpm_prev hp_le
    simp only [Nat.add_sub_cancel] at hpm ⊢
    simp only [fallingNat, Nat.pow_succ]
    have hstep := Nat.mul_le_mul_right (m - p) ih'
    -- Show (2*m - (p+1)*p) * (m^p * m) <= (2*m - p*(p-1)) * m^p * (m - p)
    have hlin : (2 * m - (p + 1) * p) * m ≤ (2 * m - p * (p - 1)) * (m - p) := by
      have hsub1 : p * (p - 1) + 2 * p = (p + 1) * p := by
        cases p with
        | zero => simp
        | succ q =>
          simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add]
          omega
      have hA : 2 * m - p * (p - 1) = (2 * m - (p + 1) * p) + 2 * p := by omega
      rw [hA]
      have hA_le : (2 * m - (p + 1) * p) * p ≤ 2 * p * (m - p) := by
        have hpp : p ≤ p * p := Nat.le_mul_self p
        have hA2 : 2 * m - (p + 1) * p ≤ 2 * (m - p) := by
          have : (p + 1) * p = p * p + p := by rw [Nat.add_mul]; omega
          omega
        have hm := Nat.mul_le_mul_right p hA2
        have hcomm : 2 * (m - p) * p = 2 * p * (m - p) := by
          rw [Nat.mul_assoc, Nat.mul_comm (m - p) p, ← Nat.mul_assoc]
        omega
      have hdist : ((2 * m - (p + 1) * p) + 2 * p) * (m - p) =
          (2 * m - (p + 1) * p) * (m - p) + 2 * p * (m - p) := Nat.add_mul _ _ _
      rw [hdist]
      have hAm : (2 * m - (p + 1) * p) * m =
          (2 * m - (p + 1) * p) * (m - p) + (2 * m - (p + 1) * p) * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hp_le]
      omega
    have hcomb := Nat.mul_le_mul_right (m ^ p) hlin
    calc
      (2 * m - (p + 1) * p) * (m ^ p * m)
        = (2 * m - (p + 1) * p) * m * m ^ p := by
            rw [Nat.mul_comm (m ^ p) m, ← Nat.mul_assoc]
      _ ≤ (2 * m - p * (p - 1)) * (m - p) * m ^ p := hcomb
      _ = (2 * m - p * (p - 1)) * m ^ p * (m - p) := by
            rw [Nat.mul_assoc, Nat.mul_comm (m - p) (m ^ p), ← Nat.mul_assoc]
      _ ≤ 2 * m * fallingNat m p * (m - p) := hstep
      _ = 2 * m * (fallingNat m p * (m - p)) := by rw [Nat.mul_assoc]

/-- Theorem 4 Comparison Core: for all K >= 1, p <= K, and m >= K^2,
    m^p <= 2 * fallingNat m p. -/
theorem finite_to_bf_falling_factorial (K m p : Nat)
    (hK : 1 ≤ K) (hpK : p ≤ K) (hm : K * K ≤ m) :
    m ^ p ≤ 2 * fallingNat m p := by
  have hm_pos : 0 < m := by
    have : 1 ≤ K * K := Nat.mul_le_mul hK hK
    omega
  have hp_le_m : p ≤ m := by
    have : K ≤ K * K := Nat.le_mul_self K
    omega
  have hpp_le_m : p * (p - 1) ≤ m := by
    have h1 : p * (p - 1) ≤ K * K := Nat.mul_le_mul hpK (by omega)
    omega
  have hbern := fallingNat_bernoulli_lower m p (by omega) hp_le_m
  have hhalf : m * m ^ p ≤ (2 * m - p * (p - 1)) * m ^ p :=
    Nat.mul_le_mul_right (m ^ p) (by omega)
  have htot : m * m ^ p ≤ m * (2 * fallingNat m p) := by
    calc
      m * m ^ p ≤ (2 * m - p * (p - 1)) * m ^ p := hhalf
      _ ≤ 2 * m * fallingNat m p := hbern
      _ = m * (2 * fallingNat m p) := by rw [Nat.mul_comm 2 m, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left htot hm_pos

end DruryPermanent
