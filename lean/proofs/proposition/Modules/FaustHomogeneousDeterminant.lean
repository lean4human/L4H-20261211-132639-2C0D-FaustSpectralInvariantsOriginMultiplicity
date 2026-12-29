import FaustDiagonalDeterminant
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace FaustOrigin

open scoped BigOperators

theorem homogeneous_coeff_det_add_diagonal {ι σ R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι (Polynomial R)) (u : ι → MvPolynomial σ R) (k l : ℕ)
    (hu : ∀ i, (u i).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent l
      (((B.map (Polynomial.map (MvPolynomial.C : R →+* MvPolynomial σ R)) +
        Matrix.diagonal (fun i => Polynomial.C (u i))).det).coeff k) =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard l,
        MvPolynomial.C ((B.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det.coeff k) *
          ∏ i ∈ s, u i := by
  classical
  let lift : Polynomial R →+* Polynomial (MvPolynomial σ R) :=
    Polynomial.mapRingHom MvPolynomial.C
  change MvPolynomial.homogeneousComponent l
    (((B.map lift + Matrix.diagonal (fun i => Polynomial.C (u i))).det).coeff k) = _
  rw [det_add_diagonal_eq_sum_principal]
  simp only [Polynomial.finsetSum_coeff, ← map_prod, Polynomial.coeff_C_mul, map_sum]
  have hterm (s : Finset ι) :
      MvPolynomial.homogeneousComponent l
        ((∏ i ∈ s, u i) *
         ((B.map lift).submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det.coeff k) =
      if s.card = l then
        MvPolynomial.C ((B.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det.coeff k) *
          ∏ i ∈ s, u i
      else 0 := by
    let M : Matrix (sᶜ : Finset ι) (sᶜ : Finset ι) (Polynomial R) :=
      B.submatrix Subtype.val Subtype.val
    have hdet : ((B.map lift).submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det =
        lift M.det := (RingHom.map_det lift M).symm
    rw [hdet]
    change MvPolynomial.homogeneousComponent l
      ((∏ i ∈ s, u i) * (M.det.map MvPolynomial.C).coeff k) =
      if s.card = l then MvPolynomial.C (M.det.coeff k) * ∏ i ∈ s, u i else 0
    rw [Polynomial.coeff_map, mul_comm]
    have hprod : (∏ i ∈ s, u i).IsHomogeneous s.card := by
      simpa using (MvPolynomial.IsHomogeneous.prod s u (fun _ => 1) (fun i _ => hu i))
    rw [MvPolynomial.homogeneousComponent_of_mem (hprod.C_mul (M.det.coeff k))]
    simp [eq_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.mem_powersetCard]

end FaustOrigin
