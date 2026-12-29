import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring

namespace FaustOrigin

open Polynomial

noncomputable def pathPolynomial (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => X
  | n + 2 => X * pathPolynomial R (n + 1) - pathPolynomial R n

theorem pathPolynomial_step (R : Type*) [CommRing R] (n : ℕ) :
    pathPolynomial R (n + 2) = X * pathPolynomial R (n + 1) - pathPolynomial R n := rfl

theorem pathPolynomial_cross_difference (R : Type*) [CommRing R]
    (a b : ℕ) (h : a ≤ b) :
    pathPolynomial R (a + 1) * pathPolynomial R (b + 1) -
      pathPolynomial R a * pathPolynomial R (b + 2) = pathPolynomial R (b - a) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.sub_zero, pathPolynomial_step]
    change X * pathPolynomial R (b + 1) -
      1 * (X * pathPolynomial R (b + 1) - pathPolynomial R b) = pathPolynomial R b
    ring
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have h' : a ≤ b := by omega
      have hsub : b.succ - a.succ = b - a := by omega
      rw [hsub, ← ih b h']
      simp only [show a + 1 + 1 = a + 2 by omega,
        show b + 1 + 1 = b + 2 by omega, pathPolynomial_step R a,
        pathPolynomial_step R b, pathPolynomial_step R (b + 1)]
      ring

theorem cycleDeletion_difference (R : Type*) [CommRing R]
    (q d : ℕ) (hd : 2 ≤ d) (hq : 2 * d ≤ q) :
    pathPolynomial R (d - 1) * pathPolynomial R (q - d - 1) -
      pathPolynomial R (d - 2) * pathPolynomial R (q - d) =
      pathPolynomial R (q - 2 * d) := by
  have h : d - 2 ≤ q - d - 2 := by omega
  simpa only [show d - 2 + 1 = d - 1 by omega,
    show q - d - 2 + 1 = q - d - 1 by omega,
    show q - d - 2 + 2 = q - d by omega,
    show q - d - 2 - (d - 2) = q - 2*d by omega] using
    pathPolynomial_cross_difference R (d - 2) (q - d - 2) h

end FaustOrigin
