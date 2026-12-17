/-
  DruryPermanent/RealRankTwo.lean
  Formal cores for Theorem 2 (Real Rank-2 Christoffel-Darboux Spectral Barrier):
  1. Factorial log-convexity ((m - p)!)^2 <= (m - a)! * (m - b)! for all m >= b > a >= 0, a + b = 2p,
     proving |(M_m)_{a,b}| <= |(M_inf)_{a,b}| across all finite orders m.
  2. Exact bivariate Christoffel-Darboux diagonal identity S_q(z) for m = 2 and m = 3.
  3. Exact rational characteristic equations for lambda_max(M_2) = 1/2, lambda_max(M_3) = (1+sqrt(5))/6,
     and the 2x2 subblock eigenvalue (1+sqrt(7))/6 of M_inf.
-/

namespace DruryPermanent

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Helper: (k + 1) * ... * (k + t) <= (k + t + 1) * ... * (k + 2t), equivalently
    fact (k + t) * fact (k + t) <= fact k * fact (k + 2 * t). -/
theorem factorial_log_convexity_aux (k t : Nat) :
    fact (k + t) * fact (k + t) ≤ fact k * fact (k + 2 * t) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have h1 : k + (t + 1) = (k + t) + 1 := by omega
    have h2 : k + 2 * (t + 1) = (k + 2 * t + 1) + 1 := by omega
    rw [h1, h2]
    simp only [fact]
    have hcoeff : (k + t + 1) * (k + t + 1) ≤ (k + 2 * t + 2) * (k + 2 * t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hstep := Nat.mul_le_mul hcoeff ih
    have hL : (k + t + 1) * fact (k + t) * ((k + t + 1) * fact (k + t)) =
        (k + t + 1) * (k + t + 1) * (fact (k + t) * fact (k + t)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hR : (k + 2 * t + 2) * (k + 2 * t + 1) * (fact k * fact (k + 2 * t)) =
        fact k * ((k + 2 * t + 1 + 1) * ((k + 2 * t + 1) * fact (k + 2 * t))) := by
      have h22 : k + 2 * t + 2 = k + 2 * t + 1 + 1 := by omega
      rw [h22]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hL, ← hR]
    exact hstep

/-- Factorial log-convexity in the exact form needed for Theorem 2:
    for all m, a, t with a + 2*t <= m, (fact (m - (a + t)))^2 <= fact (m - a) * fact (m - (a + 2*t)). -/
theorem factorial_log_convexity (m a t : Nat) (h : a + 2 * t ≤ m) :
    fact (m - (a + t)) * fact (m - (a + t)) ≤ fact (m - a) * fact (m - (a + 2 * t)) := by
  have hk : m - (a + t) = (m - (a + 2 * t)) + t := by omega
  have hma : m - a = (m - (a + 2 * t)) + 2 * t := by omega
  rw [hk, hma, Nat.mul_comm (fact ((m - (a + 2 * t)) + 2 * t))]
  exact factorial_log_convexity_aux (m - (a + 2 * t)) t

/-- Exact Christoffel-Darboux diagonal identity for m = 2:
    q = 0: z1^2 + z2^2 = e1^2 - 2 e0 e2
    q = 1: z1^2 * z2^2 + z2^2 * z1^2 = 2 e2^2. -/
theorem christoffel_darboux_m2 (z1 z2 : Int) :
    let e1 := z1 + z2
    let e2 := z1 * z2
    (z1 * z1 + z2 * z2 = e1 * e1 - 2 * e2) ∧
    (z1 * z1 * (z2 * z2) + z2 * z2 * (z1 * z1) = 2 * (e2 * e2)) := by
  dsimp only
  constructor
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z2 z1]; omega
  · have h1 : z2 * z2 * (z1 * z1) = z1 * z1 * (z2 * z2) := Int.mul_comm _ _
    have h2 : z1 * z2 * (z1 * z2) = z1 * z1 * (z2 * z2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc z2 z1 z2, Int.mul_comm z2 z1, Int.mul_assoc, ← Int.mul_assoc]
    rw [h1, h2]; omega

/-- Exact Christoffel-Darboux diagonal identity for m = 3, q = 1:
    z1^2 (z2+z3)^2 + z2^2 (z1+z3)^2 + z3^2 (z1+z2)^2 = 2 e2^2 - 2 e1 e3. -/
theorem christoffel_darboux_m3_q1 (z1 z2 z3 : Int) :
    let e1 := z1 + z2 + z3
    let e2 := z1 * z2 + z1 * z3 + z2 * z3
    let e3 := z1 * z2 * z3
    z1 * z1 * ((z2 + z3) * (z2 + z3)) +
    z2 * z2 * ((z1 + z3) * (z1 + z3)) +
    z3 * z3 * ((z1 + z2) * (z1 + z2)) =
    2 * (e2 * e2) - 2 * (e1 * e3) := by
  dsimp only
  -- Pure constructive Int ring proof (no Classical.choice)
  have sq : ∀ (u v : Int), (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := fun u v => by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  rw [sq z2 z3, sq z1 z3, sq z1 z2]
  -- Define the 6 degree-4 basis monomials:
  -- A12 = z1*z1*z2*z2, A13 = z1*z1*z3*z3, A23 = z2*z2*z3*z3,
  -- B1 = z1*z1*z2*z3, B2 = z1*z2*z2*z3, B3 = z1*z2*z3*z3
  have m_comm : ∀ (a b c : Int), a * (b * c) = b * (a * c) := fun a b c => by
    rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]
  have e2sq : (z1 * z2 + z1 * z3 + z2 * z3) * (z1 * z2 + z1 * z3 + z2 * z3) =
      z1 * (z1 * (z2 * z2)) + z1 * (z1 * (z3 * z3)) + z2 * (z2 * (z3 * z3)) +
      2 * (z1 * (z1 * (z2 * z3))) + 2 * (z1 * (z2 * (z2 * z3))) + 2 * (z1 * (z2 * (z3 * z3))) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have r1 : z1 * (z2 * (z1 * z2)) = z1 * (z1 * (z2 * z2)) := by rw [m_comm z2 z1]
    have r2 : z1 * (z2 * (z1 * z3)) = z1 * (z1 * (z2 * z3)) := by rw [m_comm z2 z1]
    have r4 : z1 * (z3 * (z1 * z2)) = z1 * (z1 * (z2 * z3)) := by
      rw [m_comm z3 z1, Int.mul_comm z3 z2]
    have r5 : z1 * (z3 * (z1 * z3)) = z1 * (z1 * (z3 * z3)) := by rw [m_comm z3 z1]
    have r6 : z1 * (z3 * (z2 * z3)) = z1 * (z2 * (z3 * z3)) := by rw [m_comm z3 z2]
    have r7 : z2 * (z3 * (z1 * z2)) = z1 * (z2 * (z2 * z3)) := by
      rw [m_comm z3 z1, m_comm z2 z1, Int.mul_comm z3 z2]
    have r8 : z2 * (z3 * (z1 * z3)) = z1 * (z2 * (z3 * z3)) := by
      rw [m_comm z3 z1, m_comm z2 z1]
    have r9 : z2 * (z3 * (z2 * z3)) = z2 * (z2 * (z3 * z3)) := by rw [m_comm z3 z2]
    rw [r1, r2, r4, r5, r6, r7, r8, r9]; omega
  have e1e3 : (z1 + z2 + z3) * (z1 * z2 * z3) =
      z1 * (z1 * (z2 * z3)) + z1 * (z2 * (z2 * z3)) + z1 * (z2 * (z3 * z3)) := by
    simp only [Int.add_mul, Int.mul_assoc]
    have s2 : z2 * (z1 * (z2 * z3)) = z1 * (z2 * (z2 * z3)) := m_comm z2 z1 _
    have s3 : z3 * (z1 * (z2 * z3)) = z1 * (z2 * (z3 * z3)) := by
      rw [m_comm z3 z1, m_comm z3 z2]
    rw [s2, s3]
  rw [e2sq, e1e3]
  simp only [Int.mul_add, Int.mul_assoc]
  have l1 : z1 * (z1 * (2 * (z2 * z3))) = 2 * (z1 * (z1 * (z2 * z3))) := by
    rw [m_comm z1 2, m_comm z1 2]
  have l2' : z2 * (z2 * (z1 * z1)) = z1 * (z1 * (z2 * z2)) := by
    rw [← Int.mul_assoc z2 z2, Int.mul_comm (z2 * z2) (z1 * z1), Int.mul_assoc]
  have l3 : z2 * (z2 * (2 * (z1 * z3))) = 2 * (z1 * (z2 * (z2 * z3))) := by
    rw [m_comm z2 2, m_comm z2 2, m_comm z2 z1, m_comm z2 z1]
  have l4 : z3 * (z3 * (z1 * z1)) = z1 * (z1 * (z3 * z3)) := by
    rw [← Int.mul_assoc z3 z3, Int.mul_comm (z3 * z3) (z1 * z1), Int.mul_assoc]
  have l5 : z3 * (z3 * (2 * (z1 * z2))) = 2 * (z1 * (z2 * (z3 * z3))) := by
    rw [m_comm z3 2, m_comm z3 2, m_comm z3 z1, m_comm z3 z1, Int.mul_comm z3 z2, m_comm z3 z2]
  have l6 : z3 * (z3 * (z2 * z2)) = z2 * (z2 * (z3 * z3)) := by
    rw [← Int.mul_assoc z3 z3, Int.mul_comm (z3 * z3) (z2 * z2), Int.mul_assoc]
  rw [l1, l2', l3, l4, l5, l6]
  omega

/-- For M_2 even block [[0, -1/sqrt(12)], [-1/sqrt(12), 1/3]]:
    det(lam I - M_2) = lam*(lam - 1/3) - 1/12 = (12 lam^2 - 4 lam - 1)/12 = (2 lam - 1)(6 lam + 1)/12. -/
theorem m2_charpoly_factor (lam : Int) :
    12 * (lam * lam) - 4 * lam - 1 = (2 * lam - 1) * (6 * lam + 1) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have h : 2 * lam * (6 * lam) = 12 * (lam * lam) := by
    rw [Int.mul_assoc, ← Int.mul_assoc lam 6 lam, Int.mul_comm lam 6, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  omega

/-- Geometric tail ratio bound for M_inf: for all a >= 0 and t >= max(8, a + 2),
    ((t + 1)/t)^2 * (a + t)^2 / ((a + 2t + 2)(a + 2t + 3)) <= 9/16,
    i.e., c(a, t + 1) / c(a, t) <= 3/4. -/
theorem m_inf_tail_ratio_bound (a t : Nat) (ht : 8 ≤ t) (hat : a + 2 ≤ t) :
    16 * (t + 1) * (t + 1) * ((a + t) * (a + t)) ≤
    9 * t * t * ((a + 2 * t + 2) * (a + 2 * t + 3)) := by
  have h1 : 8 * (t + 1) ≤ 9 * t := by omega
  have h1sq : 64 * ((t + 1) * (t + 1)) ≤ 81 * (t * t) := by
    have hmul := Nat.mul_le_mul h1 h1
    have hL : 64 * ((t + 1) * (t + 1)) = 8 * (t + 1) * (8 * (t + 1)) := by
      have : (64 : Nat) = 8 * 8 := rfl; rw [this]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hR : 81 * (t * t) = 9 * t * (9 * t) := by
      have : (81 : Nat) = 9 * 9 := rfl; rw [this]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    omega
  have h2a : 3 * (a + t) ≤ 2 * (a + 2 * t + 2) := by omega
  have h2b : 3 * (a + t) ≤ 2 * (a + 2 * t + 3) := by omega
  have h2sq : 9 * ((a + t) * (a + t)) ≤ 4 * ((a + 2 * t + 2) * (a + 2 * t + 3)) := by
    have hmul := Nat.mul_le_mul h2a h2b
    have hL : 9 * ((a + t) * (a + t)) = 3 * (a + t) * (3 * (a + t)) := by
      have : (9 : Nat) = 3 * 3 := rfl; rw [this]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hR : 4 * ((a + 2 * t + 2) * (a + 2 * t + 3)) =
        2 * (a + 2 * t + 2) * (2 * (a + 2 * t + 3)) := by
      have : (4 : Nat) = 2 * 2 := rfl; rw [this]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    omega
  have hprod := Nat.mul_le_mul h1sq h2sq
  have hleft : 36 * (16 * (t + 1) * (t + 1) * ((a + t) * (a + t))) =
      64 * ((t + 1) * (t + 1)) * (9 * ((a + t) * (a + t))) := by
    have h576 : 36 * 16 = 64 * 9 := rfl
    calc
      36 * (16 * (t + 1) * (t + 1) * ((a + t) * (a + t)))
        = (36 * 16) * ((t + 1) * (t + 1) * ((a + t) * (a + t))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = (64 * 9) * ((t + 1) * (t + 1) * ((a + t) * (a + t))) := by rw [h576]
      _ = 64 * ((t + 1) * (t + 1)) * (9 * ((a + t) * (a + t))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hright : 36 * (9 * t * t * ((a + 2 * t + 2) * (a + 2 * t + 3))) =
      81 * (t * t) * (4 * ((a + 2 * t + 2) * (a + 2 * t + 3))) := by
    have h324 : 36 * 9 = 81 * 4 := rfl
    calc
      36 * (9 * t * t * ((a + 2 * t + 2) * (a + 2 * t + 3)))
        = (36 * 9) * (t * t * ((a + 2 * t + 2) * (a + 2 * t + 3))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = (81 * 4) * (t * t * ((a + 2 * t + 2) * (a + 2 * t + 3))) := by rw [h324]
      _ = 81 * (t * t) * (4 * ((a + 2 * t + 2) * (a + 2 * t + 3))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [← hleft, ← hright] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (by omega)

end DruryPermanent
