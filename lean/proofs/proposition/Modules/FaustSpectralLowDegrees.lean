import FaustSpectralPairTerms
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

private theorem spectralPolynomialZMod_zero_coeff {σ : Type*} {q : ℕ} [NeZero q] (k : ℕ) :
    (spectralPolynomialZMod (0 : ZMod q → MvPolynomial σ ℂ)).coeff k =
      C ((cycleMatrixZMod ℂ q).det.coeff k) := by
  let B := cycleMatrixZMod ℂ q
  let f : Polynomial ℂ →+* Polynomial (MvPolynomial σ ℂ) :=
    Polynomial.mapRingHom C
  have he : (spectralPolynomialZMod (0 : ZMod q → MvPolynomial σ ℂ)) = f B.det := by
    simp only [spectralPolynomialZMod, Pi.zero_apply, map_zero, Matrix.diagonal_zero, add_zero]
    exact (RingHom.map_det f B).symm
  rw [he]
  exact Polynomial.coeff_map C k

theorem spectralPolynomialZMod_hc_zero {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (hu : ∀ i, (u i).IsHomogeneous 1) (k : ℕ) :
    homogeneousComponent 0 ((spectralPolynomialZMod u).coeff k) =
      (spectralPolynomialZMod (0 : ZMod q → MvPolynomial σ ℂ)).coeff k := by
  rw [spectralPolynomialZMod_zero_coeff]
  unfold spectralPolynomialZMod
  rw [homogeneous_coeff_det_add_diagonal _ u k 0 hu, Finset.powersetCard_zero]
  let B := cycleMatrixZMod ℂ q
  have h : (B.submatrix (Subtype.val : ((∅ : Finset (ZMod q))ᶜ : Finset (ZMod q)) → ZMod q)
      Subtype.val).det = B.det := by
    let e : ((∅ : Finset (ZMod q))ᶜ : Finset (ZMod q)) ≃ ZMod q :=
      { toFun := Subtype.val
        invFun := fun a => ⟨a, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Matrix.det_submatrix_equiv_self e B
  simp only [Finset.sum_singleton, Finset.prod_empty, mul_one]
  rw [show (cycleMatrixZMod ℂ q) = B from rfl, h]

theorem spectralPolynomialZMod_hc_one {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (hu : ∀ i, (u i).IsHomogeneous 1)
    (hsum : ∑ i, u i = 0) (k : ℕ) :
    homogeneousComponent 1 ((spectralPolynomialZMod u).coeff k) = 0 := by
  unfold spectralPolynomialZMod
  rw [homogeneous_coeff_det_add_diagonal _ u k 1 hu, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  simp_rw [zmodCycle_det_complement_singleton]
  rw [← Finset.mul_sum, hsum, mul_zero]

noncomputable def spectralDifferenceCoeff {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (k : ℕ) : MvPolynomial σ ℂ :=
  (spectralPolynomialZMod u - spectralPolynomialZMod (0 : ZMod q → MvPolynomial σ ℂ)).coeff k

theorem spectralDifferenceCoeff_mem_square {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (hu : ∀ i, (u i).IsHomogeneous 1)
    (hsum : ∑ i, u i = 0) (k : ℕ) :
    spectralDifferenceCoeff u k ∈ idealOfVars σ ℂ ^ 2 := by
  let z : ℂ := (cycleMatrixZMod ℂ q).det.coeff k
  have hz : (spectralPolynomialZMod (0 : ZMod q → MvPolynomial σ ℂ)).coeff k = C z :=
    spectralPolynomialZMod_zero_coeff k
  have hc0 : homogeneousComponent 0 (C z : MvPolynomial σ ℂ) = C z :=
    homogeneousComponent_eq_self (isHomogeneous_C _ _)
  have hzero : homogeneousComponent 0 (spectralDifferenceCoeff u k) = 0 := by
    rw [spectralDifferenceCoeff, Polynomial.coeff_sub, map_sub,
      spectralPolynomialZMod_hc_zero u hu, hz, hc0, sub_self]
  have hone : homogeneousComponent 1 (spectralDifferenceCoeff u k) = 0 := by
    rw [spectralDifferenceCoeff, Polynomial.coeff_sub, map_sub,
      spectralPolynomialZMod_hc_one u hu hsum, hz,
      homogeneousComponent_of_mem (isHomogeneous_C σ z)]
    simp
  apply (mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  have he : d.degree = 0 ∨ d.degree = 1 := by omega
  rcases he with h | h
  · have hc := congrArg (fun p : MvPolynomial σ ℂ => p.coeff d) hzero
    have hz : (0 : MvPolynomial σ ℂ).coeff d = 0 := by simp
    rwa [coeff_homogeneousComponent, ite_eq_left h, hz] at hc
  · have hc := congrArg (fun p : MvPolynomial σ ℂ => p.coeff d) hone
    have hz : (0 : MvPolynomial σ ℂ).coeff d = 0 := by simp
    rwa [coeff_homogeneousComponent, ite_eq_left h, hz] at hc

theorem spectralDifferenceCoeff_quadratic {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (k : ℕ) :
    homogeneousComponent 2 (spectralDifferenceCoeff u k) =
      homogeneousComponent 2 ((spectralPolynomialZMod u).coeff k) := by
  let z : ℂ := (cycleMatrixZMod ℂ q).det.coeff k
  have hz : (spectralPolynomialZMod (0 : ZMod q → MvPolynomial σ ℂ)).coeff k = C z :=
    spectralPolynomialZMod_zero_coeff k
  rw [spectralDifferenceCoeff, Polynomial.coeff_sub, map_sub, hz,
    homogeneousComponent_of_mem (isHomogeneous_C σ z)]
  simp

theorem spectralPolynomialZMod_neg_of_reflection {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (c : ZMod q) (hu : ∀ i,u (c-i) = -u i) :
    spectralPolynomialZMod (fun i => -u i) = spectralPolynomialZMod u := by
  let f : ZMod q ≃ ZMod q := {
    toFun := fun i => c-i
    invFun := fun i => c-i
    left_inv := fun i => sub_sub_cancel c i
    right_inv := fun i => sub_sub_cancel c i }
  let B := (cycleMatrixZMod ℂ q).map (Polynomial.map (C : ℂ →+* MvPolynomial σ ℂ)) +
    Matrix.diagonal (fun i => Polynomial.C (u i))
  let B' := (cycleMatrixZMod ℂ q).map (Polynomial.map (C : ℂ →+* MvPolynomial σ ℂ)) +
    Matrix.diagonal (fun i => Polynomial.C (-u i))
  have he : B.submatrix f f = B' := by
    apply Matrix.ext
    intro i j
    change Polynomial.map C (cycleMatrixZMod ℂ q (c-i) (c-j)) +
      Matrix.diagonal (fun l => Polynomial.C (u l)) (f i) (f j) =
      Polynomial.map C (cycleMatrixZMod ℂ q i j) +
      Matrix.diagonal (fun l => Polynomial.C (-u l)) i j
    rw [cycleMatrixZMod_reflect]
    congr 1
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact congrArg Polynomial.C (hu i)
    · rw [Matrix.diagonal_apply_ne _ (fun h => hij (f.injective h)), Matrix.diagonal_apply_ne _ hij]
  change B'.det = B.det
  rw [← he, Matrix.det_submatrix_equiv_self]

end FaustOrigin
