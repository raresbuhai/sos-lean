module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Univariate polynomials

General facts that the library uses and Mathlib lacks.

* `Polynomial.natDegree_sq_add_sq`: over a linearly ordered ring the leading coefficients of two
  squares do not cancel, `deg (a² + b²) = 2 max (deg a) (deg b)`.
* `Polynomial.derivative_hermite_succ`: the probabilists' Hermite polynomials satisfy
  `He_{n+1}' = (n + 1) He_n`.
-/

@[expose] public section

namespace Polynomial

/-- **The leading coefficients of two squares do not cancel**:
`deg (a² + b²) = 2 max (deg a) (deg b)`. -/
theorem natDegree_sq_add_sq {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R[X]) : (a ^ 2 + b ^ 2).natDegree = 2 * max a.natDegree b.natDegree := by
  wlog hab : b.natDegree ≤ a.natDegree generalizing a b
  · rw [add_comm, max_comm]
    exact this b a (le_of_not_ge hab)
  rw [max_eq_left hab]
  by_cases ha : a = 0
  · subst ha
    simp_all
  refine le_antisymm ((natDegree_add_le _ _).trans ?_) (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_pow, natDegree_pow]
    omega
  · rw [coeff_add, two_mul, sq, sq, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,
      coeff_mul_add_eq_of_natDegree_le hab hab]
    exact (add_pos_of_pos_of_nonneg (mul_self_pos.2 (leadingCoeff_ne_zero.2 ha))
      (mul_self_nonneg _)).ne'

/-- `He_{n+1}' = (n + 1) He_n` for the probabilists' Hermite polynomials. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1) • hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih, map_nsmul,
      mul_smul_comm, add_sub_assoc, ← smul_sub, ← hermite_succ, succ_nsmul _ (n + 1),
      add_comm (hermite (n + 1))]

end Polynomial
