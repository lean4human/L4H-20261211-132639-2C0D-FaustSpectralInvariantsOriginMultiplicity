import FaustPathPolynomials
import Mathlib.Algebra.Polynomial.Monic

namespace FaustOrigin

open Polynomial

theorem pathPolynomial_monic_and_natDegree (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (pathPolynomial R n).Monic ∧ (pathPolynomial R n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathPolynomial]
  | one => simp [pathPolynomial]
  | more n h₀ h₁ =>
    have hX : (X * pathPolynomial R (n+1)).Monic := monic_X.mul h₁.1
    have hdeg : (X * pathPolynomial R (n+1)).natDegree = n+2 := by
      rw [natDegree_X_mul h₁.1.ne_zero, h₁.2]
    have hlt : (pathPolynomial R n).natDegree < (X * pathPolynomial R (n+1)).natDegree := by
      rw [h₀.2, hdeg]
      omega
    have hlt' : (pathPolynomial R n).degree < (X * pathPolynomial R (n+1)).degree := by
      rwa [degree_eq_natDegree h₀.1.ne_zero, degree_eq_natDegree hX.ne_zero, Nat.cast_lt]
    rw [pathPolynomial_step]
    exact ⟨hX.sub_of_left hlt', (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg⟩

theorem pathPolynomial_coeff_parity (R : Type*) [CommRing R] (n k : ℕ)
    (h : k % 2 ≠ n % 2) : (pathPolynomial R n).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    have hk : k ≠ 0 := by omega
    simp [pathPolynomial, coeff_one, hk]
  | one =>
    have hk : k ≠ 1 := by omega
    simp [pathPolynomial, coeff_X, Ne.symm hk]
  | more n h₀ h₁ =>
    rw [pathPolynomial_step, coeff_sub]
    cases k with
    | zero =>
      have hz : 0 % 2 ≠ n % 2 := by omega
      rw [coeff_X_mul_zero, h₀ 0 hz, sub_zero]
    | succ k =>
      have h0 : (k+1) % 2 ≠ n % 2 := by omega
      have h1 : k % 2 ≠ (n+1) % 2 := by omega
      rw [coeff_X_mul, h₀ _ h0, h₁ _ h1, sub_zero]

end FaustOrigin
