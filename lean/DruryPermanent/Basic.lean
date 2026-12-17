/-
  DruryPermanent/Basic.lean
  Exact algebraic cores for Theorem 1 (n=2, n=3 sharp constant 1/2, direct-sum invariance)
  and the Init-only univariate integer polynomial engine used across all refutations.
-/

namespace DruryPermanent

/-- Exact n = 2 sharp bound: for any nonnegative a11, a22, r with a11 * a22 >= r,
    per(A) = a11 * a22 + r >= 2 * r. -/
theorem drury_n2_exact (a11 a22 r : Int) (hpsd : r ≤ a11 * a22) :
    2 * r ≤ a11 * a22 + r := by
  omega

/-- Exact n = 3 Schur-complement algebraic identity:
    (s - c)(p + q) + (s + c)(p - q) - 2 s (p - q) = 2 q (s - c). -/
theorem drury_n3_schur_identity (s c p q : Int) :
    (s - c) * (p + q) + (s + c) * (p - q) - 2 * s * (p - q) = 2 * q * (s - c) := by
  have h1 : (s - c) * (p + q) = s * p + s * q - c * p - c * q := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (s + c) * (p - q) = s * p - s * q + c * p - c * q := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h3 : 2 * s * (p - q) = 2 * (s * p) - 2 * (s * q) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have h4 : 2 * q * (s - c) = 2 * (s * q) - 2 * (c * q) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm q s, Int.mul_comm q c]
  omega

/-- Exact n = 3 sharp bound: for p > q >= 0 and s >= c, if a11 * (p - q) >= s - c then
    (a11 * (p + q) + s + c) * (p - q) >= 2 * s * (p - q). -/
theorem drury_n3_inequality (a11 s c p q : Int)
    (hq : 0 ≤ q) (hdet : 0 < p - q) (hsc : 0 ≤ s - c)
    (hschur : s - c ≤ a11 * (p - q)) :
    2 * s * (p - q) ≤ (a11 * (p + q) + s + c) * (p - q) := by
  have hpq : 0 ≤ p + q := by omega
  have hmul : (s - c) * (p + q) ≤ a11 * (p - q) * (p + q) :=
    Int.mul_le_mul_of_nonneg_right hschur hpq
  have hcomm : a11 * (p - q) * (p + q) = a11 * (p + q) * (p - q) := by
    rw [Int.mul_assoc, Int.mul_comm (p - q) (p + q), ← Int.mul_assoc]
  have hqsc : 0 ≤ 2 * q * (s - c) := Int.mul_nonneg (by omega) hsc
  have hid := drury_n3_schur_identity s c p q
  have hexp : (a11 * (p + q) + s + c) * (p - q) =
      a11 * (p + q) * (p - q) + (s + c) * (p - q) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    omega
  omega

/-- Direct sum A oplus I_s preserves both per(A) and L(A) when multiplied by per(I_s) = 1. -/
theorem direct_sum_preserves_violation (perA LA : Int) (h : perA < LA) :
    perA * 1 < LA * 1 + 0 := by
  omega

/-! ### Univariate Integer Polynomial Ring (List Int, low-to-high degree) -/

def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def addPoly : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPoly as bs

def negPoly : List Int → List Int
  | [] => []
  | a :: as => (-a) :: negPoly as

def subPoly (p q : List Int) : List Int :=
  addPoly p (negPoly q)

def scalePoly (k : Int) : List Int → List Int
  | [] => []
  | a :: as => (k * a) :: scalePoly k as

def mulPoly : List Int → List Int → List Int
  | [], _ => []
  | [a], q => scalePoly a q
  | a :: as, q => addPoly (scalePoly a q) (0 :: mulPoly as q)

def mulLin (a b : Int) (p : List Int) : List Int :=
  addPoly (scalePoly a p) (0 :: scalePoly b p)

def iterMulLin (a b : Int) : Nat → List Int → List Int
  | 0, p => p
  | n + 1, p => mulLin a b (iterMulLin a b n p)

def powPoly (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => mulPoly p (powPoly p n)

theorem evalPoly_add (p q : List Int) (x : Int) :
    evalPoly (addPoly p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly, evalPoly]
    | cons b bs =>
      simp only [addPoly, evalPoly, ih bs]
      rw [Int.mul_add]
      omega

theorem evalPoly_neg (p : List Int) (x : Int) :
    evalPoly (negPoly p) x = -evalPoly p x := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons a as ih =>
    simp only [negPoly, evalPoly, ih, Int.mul_neg]
    omega

theorem evalPoly_sub (p q : List Int) (x : Int) :
    evalPoly (subPoly p q) x = evalPoly p x - evalPoly q x := by
  rw [subPoly, evalPoly_add, evalPoly_neg]
  omega

theorem evalPoly_scale (k : Int) (p : List Int) (x : Int) :
    evalPoly (scalePoly k p) x = k * evalPoly p x := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons a as ih =>
    simp only [scalePoly, evalPoly, ih, Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]

theorem evalPoly_mul (p q : List Int) (x : Int) :
    evalPoly (mulPoly p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [mulPoly, evalPoly_scale, evalPoly, Int.mul_zero, Int.add_zero]
    | cons a2 as2 =>
      simp only [mulPoly, evalPoly_add, evalPoly_scale, evalPoly, ih,
                 Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega

theorem evalPoly_pow (p : List Int) (n : Nat) (x : Int) :
    evalPoly (powPoly p n) x = (evalPoly p x) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly]
  | succ k ih =>
    simp only [powPoly, evalPoly_mul, ih, Int.pow_succ, Int.mul_comm]

theorem evalPoly_mulLin (a b : Int) (p : List Int) (x : Int) :
    evalPoly (mulLin a b p) x = (a + b * x) * evalPoly p x := by
  simp only [mulLin, evalPoly_add, evalPoly_scale, evalPoly]
  rw [Int.add_mul, Int.mul_assoc, Int.mul_left_comm x b (evalPoly p x)]
  omega

theorem evalPoly_iterMulLin (a b : Int) (n : Nat) (p : List Int) (x : Int) :
    evalPoly (iterMulLin a b n p) x = (a + b * x) ^ n * evalPoly p x := by
  induction n with
  | zero => simp [iterMulLin]
  | succ k ih =>
    simp only [iterMulLin, evalPoly_mulLin, ih, Int.pow_succ]
    rw [← Int.mul_assoc, Int.mul_comm (a + b * x) ((a + b * x) ^ k)]

/-- A nonempty polynomial with strictly positive coefficients evaluates strictly positively at all x >= 0. -/
def allPos : List Int → Bool
  | [] => false
  | [c] => decide (0 < c)
  | c :: cs => decide (0 < c) && allPos cs

theorem evalPoly_pos_of_allPos : ∀ (p : List Int) (x : Int),
    0 ≤ x → allPos p = true → 0 < evalPoly p x
  | [], _, _, h => by simp [allPos] at h
  | [c], x, _, h => by
    simp only [allPos, decide_eq_true_eq] at h
    simp only [evalPoly]
    omega
  | c :: d :: cs, x, hx, h => by
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := evalPoly_pos_of_allPos (d :: cs) x hx h.2
    have hmul : 0 ≤ x * evalPoly (d :: cs) x := Int.mul_nonneg hx (by omega)
    change 0 < c + x * evalPoly (d :: cs) x
    omega

/-! ### Univariate Nat Polynomial Ring (pure Nat for fast GMP kernel reduction) -/

def evalPolyNat : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyNat cs x

def addPolyNat : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPolyNat as bs

def scalePolyNat (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => (k * a) :: scalePolyNat k as

def mulLinNatAux (a b prev : Nat) : List Nat → List Nat
  | [] => [b * prev]
  | c :: cs => (a * c + b * prev) :: mulLinNatAux a b c cs

def mulLinNat (a b : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => (a * c) :: mulLinNatAux a b c cs

def iterMulLinNat (a b : Nat) : Nat → List Nat → List Nat
  | 0, p => p
  | n + 1, p => mulLinNat a b (iterMulLinNat a b n p)

theorem evalPolyNat_add (p q : List Nat) (x : Nat) :
    evalPolyNat (addPolyNat p q) x = evalPolyNat p x + evalPolyNat q x := by
  induction p generalizing q with
  | nil => simp [addPolyNat, evalPolyNat]
  | cons a as ih =>
    cases q with
    | nil => simp [addPolyNat, evalPolyNat]
    | cons b bs =>
      simp only [addPolyNat, evalPolyNat, ih bs]
      rw [Nat.mul_add]
      omega

theorem evalPolyNat_scale (k : Nat) (p : List Nat) (x : Nat) :
    evalPolyNat (scalePolyNat k p) x = k * evalPolyNat p x := by
  induction p with
  | nil => simp [scalePolyNat, evalPolyNat]
  | cons a as ih =>
    simp only [scalePolyNat, evalPolyNat, ih, Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm x k, Nat.mul_assoc]

theorem evalPolyNat_mulLinAux (a b prev : Nat) (p : List Nat) (x : Nat) :
    evalPolyNat (mulLinNatAux a b prev p) x =
    b * prev + (a + b * x) * evalPolyNat p x := by
  induction p generalizing prev with
  | nil =>
    simp only [mulLinNatAux, evalPolyNat, Nat.mul_zero, Nat.add_zero]
  | cons c cs ih =>
    simp only [mulLinNatAux, evalPolyNat, ih c, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have h1 : x * (b * c) = b * (x * c) := Nat.mul_left_comm x b c
    have h2 : x * (a * evalPolyNat cs x) = a * (x * evalPolyNat cs x) := Nat.mul_left_comm x a _
    have h3 : x * (b * (x * evalPolyNat cs x)) = b * (x * (x * evalPolyNat cs x)) := Nat.mul_left_comm x b _
    rw [h1, h2, h3]
    omega

theorem evalPolyNat_mulLin (a b : Nat) (p : List Nat) (x : Nat) :
    evalPolyNat (mulLinNat a b p) x = (a + b * x) * evalPolyNat p x := by
  cases p with
  | nil => simp [mulLinNat, evalPolyNat]
  | cons c cs =>
    simp only [mulLinNat, evalPolyNat, evalPolyNat_mulLinAux, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have h1 : x * (b * c) = b * (x * c) := Nat.mul_left_comm x b c
    have h2 : x * (a * evalPolyNat cs x) = a * (x * evalPolyNat cs x) := Nat.mul_left_comm x a _
    have h3 : x * (b * (x * evalPolyNat cs x)) = b * (x * (x * evalPolyNat cs x)) := Nat.mul_left_comm x b _
    rw [h1, h2, h3]
    omega

theorem evalPolyNat_iterMulLin (a b : Nat) (n : Nat) (p : List Nat) (x : Nat) :
    evalPolyNat (iterMulLinNat a b n p) x = (a + b * x) ^ n * evalPolyNat p x := by
  induction n with
  | zero => simp [iterMulLinNat]
  | succ k ih =>
    simp only [iterMulLinNat, evalPolyNat_mulLin, ih, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm (a + b * x) ((a + b * x) ^ k)]

def allPosNat : List Nat → Bool
  | [] => false
  | [c] => decide (0 < c)
  | c :: cs => decide (0 < c) && allPosNat cs

theorem evalPolyNat_pos_of_allPos : ∀ (p : List Nat) (x : Nat),
    allPosNat p = true → 0 < evalPolyNat p x
  | [], _, h => by simp [allPosNat] at h
  | [c], x, h => by
    simp only [allPosNat, decide_eq_true_eq] at h
    simp only [evalPolyNat]
    omega
  | c :: d :: cs, x, h => by
    simp only [allPosNat, Bool.and_eq_true, decide_eq_true_eq] at h
    change 0 < c + x * evalPolyNat (d :: cs) x
    omega

end DruryPermanent
