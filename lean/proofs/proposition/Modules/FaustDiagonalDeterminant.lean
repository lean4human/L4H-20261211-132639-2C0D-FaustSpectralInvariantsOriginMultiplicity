import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace FaustOrigin

open Matrix Polynomial
open scoped BigOperators

theorem det_add_diagonal_eq_sum_principal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (B : Matrix ι ι R) (u : ι → R) :
    (B + Matrix.diagonal u).det =
      ∑ s : Finset ι, (∏ i ∈ s, u i) *
        (B.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det := by
  classical
  let D := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  rw [add_comm]
  change D ((fun i => (diagonal u) i) + (fun i => B i)) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  let A : Matrix ι ι R := Matrix.of ((sᶜ : Finset ι).piecewise B.row (1 : Matrix ι ι R).row)
  have hshape : s.piecewise (fun i => (diagonal u) i) (fun i => B i) =
      fun i => (if i ∈ s then u i else 1) • A.row i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [A, Finset.piecewise, hi, Matrix.diagonal_apply, Matrix.one_apply]
    · simp [A, Finset.piecewise, hi]
  rw [hshape, D.map_smul_univ (fun i => if i ∈ s then u i else 1) A.row]
  simp only [Finset.prod_ite_mem, Finset.univ_inter, smul_eq_mul]
  change (∏ i ∈ s, u i) * A.det = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det]

theorem coeff_det_add_scaled_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (B : Matrix ι ι R) (u : ι → R) (k : ℕ) :
    ((B.map Polynomial.C + Matrix.diagonal (fun i => X * C (u i))).det).coeff k =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, (∏ i ∈ s, u i) *
        (B.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det := by
  classical
  rw [det_add_diagonal_eq_sum_principal]
  simp only [Polynomial.finsetSum_coeff, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  have hterm (s : Finset ι) :
      (X ^ s.card * C (∏ i ∈ s, u i) *
        ((B.map C).submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det).coeff k =
      if s.card = k then (∏ i ∈ s, u i) *
        (B.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det else 0 := by
    let M : Matrix (sᶜ : Finset ι) (sᶜ : Finset ι) R := B.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val
    have hdet : ((B.map C).submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det =
        C M.det := (RingHom.map_det C M).symm
    rw [hdet, mul_assoc, ← map_mul, mul_comm (X ^ _),
      C_mul_X_pow_eq_monomial, coeff_monomial]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.mem_powersetCard]

end FaustOrigin
