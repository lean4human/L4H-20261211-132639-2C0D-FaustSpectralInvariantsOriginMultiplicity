import FaustPathPolynomials
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FaustOrigin

open Polynomial Matrix

noncomputable def pathMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  fun i j => if i.val = j.val then X
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

private theorem pathMatrix_shift {R : Type*} [CommRing R] (n : ℕ) :
    (pathMatrix R (n + 1)).submatrix Fin.succ Fin.succ = pathMatrix R n := by
  ext i j
  simp [pathMatrix, Matrix.submatrix]

private theorem pathMatrix_row_zero_tail {R : Type*} [CommRing R]
    (n : ℕ) (j : Fin n) :
    pathMatrix R (n+2) 0 j.succ.succ = 0 := by
  change (if 0 = j.val + 1 + 1 then X
    else if 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = 0 then -1 else 0) = 0
  split
  · omega
  · split
    · omega
    · rfl

private theorem pathMatrix_first_minor {R : Type*} [CommRing R] (n : ℕ) :
    ((pathMatrix R (n+2)).submatrix Fin.succ ((0 : Fin (n+1)).succ.succAbove)).det =
      - (pathMatrix R n).det := by
  let B := (pathMatrix R (n+2)).submatrix Fin.succ ((0 : Fin (n+1)).succ.succAbove)
  have hB0 : B 0 0 = -1 := by
    simp [B, pathMatrix, Matrix.submatrix]
  have hBtail (i : Fin n) : B i.succ 0 = 0 := by
    change pathMatrix R (n+2) i.succ.succ ((0 : Fin (n+1)).succ.succAbove 0) = 0
    rw [Fin.succ_succAbove_zero]
    change (if i.val + 1 + 1 = 0 then X
      else if i.val + 1 + 1 + 1 = 0 ∨ 1 = i.val + 1 + 1 then -1 else 0) = 0
    split
    · omega
    · split
      · omega
      · rfl
  have hBminor : B.submatrix Fin.succ Fin.succ = pathMatrix R n := by
    apply Matrix.ext
    intro i j
    have hcol : ((0 : Fin (n+1)).succ.succAbove j.succ) = j.succ.succ := by
      apply Fin.succAbove_succ_of_lt
      exact Fin.succ_pos _
    change pathMatrix R (n+2) i.succ.succ ((0 : Fin (n+1)).succ.succAbove j.succ) =
      pathMatrix R n i j
    rw [hcol]
    simp [pathMatrix]
  change B.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, hB0, Fin.succAbove_zero,
    hBminor, hBtail, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul]

theorem pathMatrix_det (R : Type*) [CommRing R] (n : ℕ) :
    (pathMatrix R n).det = pathPolynomial R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathPolynomial]
  | one => simp [pathPolynomial, pathMatrix]
  | more n h₀ h₁ =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [pathMatrix_row_zero_tail, Fin.val_zero, pow_zero, one_mul, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, pathMatrix_shift,
      pathMatrix_first_minor, Fin.val_succ, zero_add, pow_one]
    have hdiag : pathMatrix R (n+2) 0 0 = X := by simp [pathMatrix]
    have hedge : pathMatrix R (n+2) 0 (0 : Fin (n+1)).succ = -1 := by simp [pathMatrix]
    rw [hdiag, hedge, h₀, h₁, pathPolynomial_step]
    ring

end FaustOrigin
