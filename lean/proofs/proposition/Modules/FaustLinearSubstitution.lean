import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

noncomputable def linearCoordinatePolynomial {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K]
    (L : (σ → K) →ₗ[K] (σ → K)) (i : σ) : MvPolynomial σ K :=
  ∑ j, C (L (Pi.single j 1) i) * X j

theorem linearCoordinatePolynomial_eval {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K]
    (L : (σ → K) →ₗ[K] (σ → K)) (i : σ) (x : σ → K) :
    eval x (linearCoordinatePolynomial L i) = L x i := by
  have hsum : ∑ j : σ, x j • Pi.single j (1 : K) = x := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
  conv_rhs => rw [← hsum, map_sum]
  simp only [linearCoordinatePolynomial, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem linearCoordinatePolynomial_homogeneous {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K]
    (L : (σ → K) →ₗ[K] (σ → K)) (i : σ) :
    (linearCoordinatePolynomial L i).IsHomogeneous 1 := by
  unfold linearCoordinatePolynomial
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _

noncomputable def linearSubstitution {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K]
    (L : (σ → K) →ₗ[K] (σ → K)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (linearCoordinatePolynomial L)

theorem linearSubstitution_eval {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K]
    (L : (σ → K) →ₗ[K] (σ → K)) (p : MvPolynomial σ K) (x : σ → K) :
    eval x (linearSubstitution L p) = eval (L x) p := by
  change eval x (eval₂ C (linearCoordinatePolynomial L) p) = _
  rw [eval₂_comp_left]
  have hc : (eval x).comp C = RingHom.id K := by ext k; simp
  rw [hc, eval₂_id]
  have he : (eval x) ∘ linearCoordinatePolynomial L = L x :=
    _root_.funext fun i => linearCoordinatePolynomial_eval L i x
  rw [he]

noncomputable def linearSubstitutionEquiv {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K] [Infinite K]
    (L : (σ → K) ≃ₗ[K] (σ → K)) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (linearSubstitution L.toLinearMap) (linearSubstitution L.symm.toLinearMap)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      apply MvPolynomial.funext
      intro x
      simp only [AlgHom.comp_apply, AlgHom.id_apply, linearSubstitution_eval,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      apply MvPolynomial.funext
      intro x
      simp only [AlgHom.comp_apply, AlgHom.id_apply, linearSubstitution_eval,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])

end FaustOrigin
