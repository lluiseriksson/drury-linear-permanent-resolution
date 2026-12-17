/-
  DruryPermanent/ComplexRefutation.lean
  Formal verification of Theorem 3:
  1. Exact n = 15 complex rank-2 counterexample (m = 14, k = 7, R^2 = 2):
     L(A_15) = 114869422080 > 113189529600 = per(A_15), ratio = 8479 / 8355.
  2. All-dimension rank-2 refutation for EVERY n = 15 + u >= 15 via exact degree-7 polynomial
     positivity P_C(14 + u) > 0.
  3. Exact pure Gaussian-integer (Z[i]) factor counterexample at n = 132 (m = 131, k = 4, R = 6).
-/
import DruryPermanent.Basic
import DruryPermanent.RealRankTwo

namespace DruryPermanent

def perA15 : Nat :=
  fact 14 + fact 8 * fact 7 * (2 ^ 7)

def LA15 : Nat :=
  7 * (fact 0 * fact 13 * 2 ^ 1 +
       fact 1 * fact 12 * 2 ^ 2 +
       fact 2 * fact 11 * 2 ^ 3 +
       fact 3 * fact 10 * 2 ^ 4 +
       fact 4 * fact 9  * 2 ^ 5 +
       fact 5 * fact 8  * 2 ^ 6 +
       fact 6 * fact 7  * 2 ^ 7)

theorem complex_n15_per_eq : perA15 = 113189529600 := by rfl

theorem complex_n15_L_eq : LA15 = 114869422080 := by rfl

theorem complex_n15_violation : perA15 < LA15 := by decide

theorem complex_n15_exact_ratio : 8355 * LA15 = 8479 * perA15 := by rfl

/-- Exact falling product prod_{j=a}^{a+len-1} (m - j) in Int by structural recursion on len. -/
def fallingFrom (m : Int) (a : Nat) : Nat → Int
  | 0 => 1
  | len + 1 => (m - a) * fallingFrom m (a + 1) len

def fallingRange (m : Int) (a b : Nat) : Int :=
  fallingFrom m a (b - a)

/-- Exact scaled denominator 7^7 * per(A_{m+1, 7}) / (m - 7)! as a function of m = 14 + u. -/
def denValC (m : Int) : Int :=
  (7 ^ 7 : Int) * fallingRange m 0 7 + (fact 8 : Int) * (m ^ 7)

/-- Exact scaled numerator 7^7 * L(A_{m+1, 7}) / (m - 7)! as a function of m = 14 + u. -/
def numValC (m : Int) : Int :=
  7 * (fact 0 : Int) * (7 ^ 6 : Int) * (m ^ 1) * fallingRange m 1 7 +
  (7 * (fact 1 : Int) * (7 ^ 5 : Int) * (m ^ 2) * fallingRange m 2 7 +
  (7 * (fact 2 : Int) * (7 ^ 4 : Int) * (m ^ 3) * fallingRange m 3 7 +
  (7 * (fact 3 : Int) * (7 ^ 3 : Int) * (m ^ 4) * fallingRange m 4 7 +
  (7 * (fact 4 : Int) * (7 ^ 2 : Int) * (m ^ 5) * fallingRange m 5 7 +
  (7 * (fact 5 : Int) * (7 ^ 1 : Int) * (m ^ 6) * fallingRange m 6 7 +
   7 * (fact 6 : Int) * (7 ^ 0 : Int) * (m ^ 7) * fallingRange m 7 7)))))

/-- Polynomial representation of (m0 + u) in u: [m0, 1]. -/
def mShiftPoly (m0 : Int) : List Int := [m0, 1]

def fallingFromPoly (m0 : Int) (a : Nat) : Nat → List Int
  | 0 => [1]
  | len + 1 => mulPoly [m0 - a, 1] (fallingFromPoly m0 (a + 1) len)

def fallingPoly (m0 : Int) (a b : Nat) : List Int :=
  fallingFromPoly m0 a (b - a)

theorem evalPoly_fallingFromPoly (m0 : Int) (u : Int) : ∀ (len a : Nat),
    evalPoly (fallingFromPoly m0 a len) u = fallingFrom (m0 + u) a len
  | 0, _ => by simp [fallingFromPoly, fallingFrom, evalPoly]
  | len + 1, a => by
    simp only [fallingFromPoly, fallingFrom, evalPoly_mul, evalPoly_fallingFromPoly m0 u len (a + 1)]
    have h : evalPoly [m0 - ↑a, 1] u = m0 + u - ↑a := by simp [evalPoly]; omega
    rw [h]

theorem evalPoly_fallingPoly (m0 : Int) (a b : Nat) (u : Int) :
    evalPoly (fallingPoly m0 a b) u = fallingRange (m0 + u) a b :=
  evalPoly_fallingFromPoly m0 u (b - a) a

def denPolyC : List Int :=
  addPoly
    (scalePoly (7 ^ 7 : Int) (fallingPoly 14 0 7))
    (scalePoly (fact 8 : Int) (powPoly (mShiftPoly 14) 7))

def numPolyC : List Int :=
  addPoly (scalePoly (7 * (fact 0 : Int) * (7 ^ 6 : Int)) (mulPoly (powPoly (mShiftPoly 14) 1) (fallingPoly 14 1 7)))
  (addPoly (scalePoly (7 * (fact 1 : Int) * (7 ^ 5 : Int)) (mulPoly (powPoly (mShiftPoly 14) 2) (fallingPoly 14 2 7)))
  (addPoly (scalePoly (7 * (fact 2 : Int) * (7 ^ 4 : Int)) (mulPoly (powPoly (mShiftPoly 14) 3) (fallingPoly 14 3 7)))
  (addPoly (scalePoly (7 * (fact 3 : Int) * (7 ^ 3 : Int)) (mulPoly (powPoly (mShiftPoly 14) 4) (fallingPoly 14 4 7)))
  (addPoly (scalePoly (7 * (fact 4 : Int) * (7 ^ 2 : Int)) (mulPoly (powPoly (mShiftPoly 14) 5) (fallingPoly 14 5 7)))
  (addPoly (scalePoly (7 * (fact 5 : Int) * (7 ^ 1 : Int)) (mulPoly (powPoly (mShiftPoly 14) 6) (fallingPoly 14 6 7)))
           (scalePoly (7 * (fact 6 : Int) * (7 ^ 0 : Int)) (mulPoly (powPoly (mShiftPoly 14) 7) (fallingPoly 14 7 7))))))))

def expandedPC : List Int :=
  [274496764416, 673486877056, 286432020168, 54917275868,
   5742956702, 341118645, 10861144, 144501]

theorem diffPolyC_eq : subPoly numPolyC denPolyC = expandedPC := by rfl

theorem expandedPC_allPos : allPos expandedPC = true := by rfl

theorem evalPoly_mShift (m0 u : Int) : evalPoly (mShiftPoly m0) u = m0 + u := by
  simp only [mShiftPoly, evalPoly]; omega

theorem evalPoly_denPolyC (u : Int) : evalPoly denPolyC u = denValC (14 + u) := by
  simp only [denPolyC, denValC, evalPoly_add, evalPoly_scale, evalPoly_fallingPoly,
             evalPoly_pow, evalPoly_mShift]

theorem evalPoly_numPolyC (u : Int) : evalPoly numPolyC u = numValC (14 + u) := by
  simp only [numPolyC, numValC, evalPoly_add, evalPoly_scale, evalPoly_mul,
             evalPoly_fallingPoly, evalPoly_pow, evalPoly_mShift, Int.mul_assoc]

/-- Theorem 3 (All-n >= 15 Complex Rank-2 Refutation):
    For EVERY u : Nat (so m = 14 + u, n = 15 + u >= 15), the rank-2 Hermitian PSD matrix
    A_{n, 7} satisfies L(A_{n, 7}) > per(A_{n, 7}). -/
theorem complex_rank2_all_n_ge_15 (u : Nat) :
    denValC (14 + (u : Int)) < numValC (14 + (u : Int)) := by
  have hpos : 0 < evalPoly expandedPC (u : Int) :=
    evalPoly_pos_of_allPos expandedPC (u : Int) (Int.natCast_nonneg u) expandedPC_allPos
  rw [← diffPolyC_eq, evalPoly_sub, evalPoly_numPolyC, evalPoly_denPolyC] at hpos
  omega

/-- Pure Gaussian-integer Z[i] witness at n = 132 (m = 131, k = 4, R = 6, R^2 = 36):
    divided by (m - 4)! = 127!, exact integer inequality. -/
def denZ132 : Nat :=
  131 * 130 * 129 * 128 + fact 5 * (36 ^ 4)

def numZ132 : Nat :=
  4 * (fact 0 * 130 * 129 * 128 * (36 ^ 1) +
       fact 1 * 129 * 128 * (36 ^ 2) +
       fact 2 * 128 * (36 ^ 3) +
       fact 3 * (36 ^ 4))

theorem complex_gaussian_int_n132_violation : denZ132 < numZ132 := by decide

end DruryPermanent
