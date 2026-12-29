import FaustSquarefreeDimension
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

theorem quadraticSquareSpan_finrank {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K]
    (g : σ → MvPolynomial σ K) (e : ℕ) (he : Fintype.card σ < e)
    (hg₂ : ∀ i, g i ∈ idealOfVars σ K ^ 2)
    (hspan : ∀ i, X i^2 ∈ Submodule.span K (Set.range (fun j => homogeneousComponent 2 (g j)))) :
    Module.finrank K (MvPolynomial σ K ⧸ (Ideal.span (Set.range g) ⊔ idealOfVars σ K ^ e)) =
      2 ^ Fintype.card σ := by
  classical
  let H := homogeneousComponent (σ := σ) (R := K) 2
  let A := Submodule.span K (Set.range g)
  have hcoeff (i : σ) : ∃ c : σ → K, ∑ j, c j • H (g j) = X i^2 :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (hspan i)
  choose c hc using hcoeff
  let normalized : σ → MvPolynomial σ K := fun i => ∑ j, c i j • g j
  have hnorm_eq (i : σ) : H (normalized i) = X i^2 := by
    change H (∑ j, c i j • g j) = _
    simpa only [map_sum, LinearMap.map_smul] using hc i
  have hsquares : LinearIndependent K (fun i : σ => (X i : MvPolynomial σ K)^2) := by
    simp_rw [X_pow_eq_monomial]
    change LinearIndependent K ((fun m : σ →₀ ℕ => monomial m 1) ∘ fun i => Finsupp.single i 2)
    rw [← coe_basisMonomials]
    exact (basisMonomials σ K).linearIndependent.comp _
      (Finsupp.single_left_injective (by decide : (2 : ℕ) ≠ 0))
  have hnorm_ind : LinearIndependent K normalized := by
    apply LinearIndependent.of_comp H
    have he : H ∘ normalized = fun i => (X i : MvPolynomial σ K)^2 := funext hnorm_eq
    rw [he]
    exact hsquares
  have hsub : Submodule.span K (Set.range normalized) ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A.sum_mem fun j _ => A.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  let _ : FiniteDimensional K A := FiniteDimensional.span_of_finite K (Set.finite_range g)
  have hrank : Module.finrank K A ≤ Module.finrank K (Submodule.span K (Set.range normalized)) := by
    rw [finrank_span_eq_card hnorm_ind]
    exact finrank_range_le_card g
  have heq : Submodule.span K (Set.range normalized) = A :=
    Submodule.eq_of_le_of_finrank_le hsub hrank
  have hspanToIdeal (p : σ → MvPolynomial σ K) :
      Submodule.span K (Set.range p) ≤ (Ideal.span (Set.range p)).restrictScalars K :=
    Submodule.span_le.mpr fun _ h => Ideal.subset_span h
  have hI : Ideal.span (Set.range normalized) = Ideal.span (Set.range g) := by
    apply le_antisymm <;> apply Ideal.span_le.mpr
    · rintro _ ⟨i,rfl⟩
      exact hspanToIdeal g (hsub (Submodule.subset_span ⟨i,rfl⟩))
    · rintro _ ⟨i,rfl⟩
      apply hspanToIdeal normalized
      rw [heq]
      exact Submodule.subset_span ⟨i,rfl⟩
  have hnorm (i : σ) : normalized i - X i^2 ∈ idealOfVars σ K ^ 3 := by
    let Q := (idealOfVars σ K ^ 2).restrictScalars K
    have hQ : normalized i ∈ Q :=
      Q.sum_mem fun j _ => Q.smul_mem _ (hg₂ j)
    have hX : (X i : MvPolynomial σ K)^2 ∈ idealOfVars σ K ^ 2 := by
      rw [X_pow_eq_monomial]
      exact (monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).mpr (Finsupp.degree_single i 2).ge
    apply (mem_pow_idealOfVars_iff' _ _).mpr
    intro d hd
    by_cases hd₂ : d.degree = 2
    · have hcx := congrArg (fun p : MvPolynomial σ K => p.coeff d) (hnorm_eq i)
      have hform : (homogeneousComponent 2 (normalized i)).coeff d =
          ((X i : MvPolynomial σ K)^2).coeff d := hcx
      rw [coeff_homogeneousComponent, ite_eq_left hd₂] at hform
      rw [coeff_sub, hform, sub_self]
    · have hl : d.degree < 2 := by omega
      rw [coeff_sub, (mem_pow_idealOfVars_iff' _ _).mp hQ d hl,
        (mem_pow_idealOfVars_iff' _ _).mp hX d hl, sub_zero]
  rw [← hI]
  exact squarefree_perturbation_quotient_finrank normalized e hnorm he

end FaustOrigin
