import FaustLinearSubstitution
import FaustQuadraticNormalization

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

theorem linearSubstitution_vars_le {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K]
    (L : (σ → K) →ₗ[K] (σ → K)) :
    (idealOfVars σ K).map (linearSubstitution L).toRingHom ≤ idealOfVars σ K := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change linearSubstitution L (X i) ∈ idealOfVars σ K
  rw [linearSubstitution, aeval_X]
  unfold linearCoordinatePolynomial
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨j,rfl⟩)

theorem linearSubstitutionEquiv_vars {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K] [Infinite K] (L : (σ → K) ≃ₗ[K] (σ → K)) :
    (idealOfVars σ K).map (linearSubstitutionEquiv L).toRingEquiv.toRingHom = idealOfVars σ K := by
  let F := linearSubstitutionEquiv L
  change (idealOfVars σ K).map F.toRingEquiv.toRingHom = idealOfVars σ K
  apply le_antisymm
  · exact linearSubstitution_vars_le L.toLinearMap
  · have h : (idealOfVars σ K).map F.symm.toRingEquiv.toRingHom ≤ idealOfVars σ K :=
      linearSubstitution_vars_le L.symm.toLinearMap
    intro x hx
    have hpre : F.symm x ∈ idealOfVars σ K := h (Ideal.mem_map_of_mem _ hx)
    have hpost : F (F.symm x) ∈ (idealOfVars σ K).map F.toRingEquiv.toRingHom :=
      Ideal.mem_map_of_mem _ hpre
    rwa [F.apply_symm_apply] at hpost

theorem linearSubstitutionEquiv_quadratic {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K] [Infinite K] (L : (σ → K) ≃ₗ[K] (σ → K))
    {p : MvPolynomial σ K} (hp : p ∈ idealOfVars σ K ^ 2) :
    homogeneousComponent 2 (linearSubstitutionEquiv L p) =
      linearSubstitutionEquiv L (homogeneousComponent 2 p) := by
  let F := linearSubstitutionEquiv L
  have hhigh : p - homogeneousComponent 2 p ∈ idealOfVars σ K ^ 3 := by
    apply (mem_pow_idealOfVars_iff' _ _).mpr
    intro d hd
    rw [coeff_sub, coeff_homogeneousComponent]
    by_cases h : d.degree = 2
    · rw [ite_eq_left h, sub_self]
    · rw [ite_eq_right h, (mem_pow_idealOfVars_iff' _ _).mp hp d (by omega), sub_zero]
  have hmap (n : ℕ) : (idealOfVars σ K ^ n).map F.toRingEquiv.toRingHom = idealOfVars σ K ^ n := by
    rw [Ideal.map_pow, linearSubstitutionEquiv_vars]
  have hFhigh : F (p - homogeneousComponent 2 p) ∈ idealOfVars σ K ^ 3 := by
    rw [← hmap 3]
    exact Ideal.mem_map_of_mem _ hhigh
  have hFzero : homogeneousComponent 2 (F (p - homogeneousComponent 2 p)) = 0 := by
    apply MvPolynomial.ext
    intro d
    have hz : (0 : MvPolynomial σ K).coeff d = 0 := by simp
    rw [coeff_homogeneousComponent, hz]
    by_cases h : d.degree = 2
    · rw [ite_eq_left h, (mem_pow_idealOfVars_iff' _ _).mp hFhigh d (by omega)]
    · rw [ite_eq_right h]
  have hhom : (F (homogeneousComponent 2 p)).IsHomogeneous 2 := by
    change (eval₂ C (linearCoordinatePolynomial L.toLinearMap) (homogeneousComponent 2 p)).IsHomogeneous 2
    simpa using (homogeneousComponent_isHomogeneous (n := 2) (φ := p)).eval₂ C
      (linearCoordinatePolynomial L.toLinearMap) (isHomogeneous_C _) (linearCoordinatePolynomial_homogeneous L.toLinearMap)
  rw [map_sub, map_sub, homogeneousComponent_eq_self hhom, sub_eq_zero] at hFzero
  exact hFzero

theorem linearSubstitutionEquiv_flip_coordinate {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K] [Infinite K]
    (L : (σ → K) ≃ₗ[K] (σ → K)) (i : σ) :
    linearSubstitutionEquiv L.symm (linearCoordinatePolynomial L.toLinearMap i) = X i := by
  apply MvPolynomial.funext
  intro x
  change eval x (linearSubstitution L.symm.toLinearMap (linearCoordinatePolynomial L.toLinearMap i)) =
    eval x (X i)
  rw [linearSubstitution_eval, linearCoordinatePolynomial_eval, eval_X]
  exact congrFun (L.apply_symm_apply x) i

theorem linearSquaresSpan_finrank {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K] [Infinite K]
    (L : (σ → K) ≃ₗ[K] (σ → K)) (g : σ → MvPolynomial σ K)
    (e : ℕ) (he : Fintype.card σ < e)
    (hg₂ : ∀ i, g i ∈ idealOfVars σ K ^ 2)
    (hs : ∀ i, linearCoordinatePolynomial L.toLinearMap i ^ 2 ∈
      Submodule.span K (Set.range (fun j => homogeneousComponent 2 (g j)))) :
    Module.finrank K (MvPolynomial σ K ⧸ (Ideal.span (Set.range g) ⊔ idealOfVars σ K ^ e)) =
      2 ^ Fintype.card σ := by
  let F := linearSubstitutionEquiv L.symm
  let gf : σ → MvPolynomial σ K := fun i => F (g i)
  have hmap (n : ℕ) : (idealOfVars σ K ^ n).map F.toRingEquiv.toRingHom = idealOfVars σ K ^ n := by
    rw [Ideal.map_pow, linearSubstitutionEquiv_vars]
  have hg' (i : σ) : gf i ∈ idealOfVars σ K ^ 2 := by
    rw [← hmap 2]
    exact Ideal.mem_map_of_mem _ (hg₂ i)
  have hs' (i : σ) : (X i : MvPolynomial σ K)^2 ∈
      Submodule.span K (Set.range (fun j => homogeneousComponent 2 (gf j))) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hs i)
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨c, ?_⟩
    have h := congrArg F.toLinearEquiv.toLinearMap hc
    simp only [map_sum, LinearMap.map_smul, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply] at h
    have hright : F (linearCoordinatePolynomial L.toLinearMap i ^ 2) = (X i)^2 := by
      rw [map_pow, linearSubstitutionEquiv_flip_coordinate]
    have hleft (j : σ) : F (homogeneousComponent 2 (g j)) = homogeneousComponent 2 (gf j) :=
      (linearSubstitutionEquiv_quadratic L.symm (hg₂ j)).symm
    simpa only [hleft, hright] using h
  let J := Ideal.span (Set.range g) ⊔ idealOfVars σ K ^ e
  let J' := Ideal.span (Set.range gf) ⊔ idealOfVars σ K ^ e
  have hJ : J.map F.toRingEquiv.toRingHom = J' := by
    change (Ideal.span (Set.range g) ⊔ (idealOfVars σ K)^e).map F.toRingEquiv.toRingHom = _
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, hmap]
    rfl
  let E := Ideal.quotientEquivAlg J J' F hJ.symm
  exact E.toLinearEquiv.finrank_eq.trans (quadraticSquareSpan_finrank gf e he hg' hs')

end FaustOrigin
