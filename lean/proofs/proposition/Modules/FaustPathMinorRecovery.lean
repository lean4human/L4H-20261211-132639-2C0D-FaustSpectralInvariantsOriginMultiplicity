import FaustPathCoefficientBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Quotient.Basic

namespace FaustOrigin

open Polynomial
open scoped BigOperators

noncomputable def pathMinorPolynomial (K : Type*) [CommRing K] (q d : ℕ) : K[X] :=
  pathPolynomial K d * pathPolynomial K (q-d-2)

theorem pathMinor_eq_sum (K : Type*) [CommRing K] (q d : ℕ) (h : 2*(d+1) ≤ q) :
    pathMinorPolynomial K q d = ∑ i ∈ Finset.range (d+1), pathPolynomial K (q-2*(i+1)) := by
  induction d with
  | zero => simp [pathMinorPolynomial, pathPolynomial]
  | succ d ih =>
    have hprev : 2*(d+1) ≤ q := by omega
    have hdiff : pathMinorPolynomial K q (d+1) - pathMinorPolynomial K q d =
        pathPolynomial K (q-2*(d+2)) := by
      have hraw := cycleDeletion_difference K q (d+2) (by omega) h
      rw [show q-(d+2)-1 = q-(d+1)-2 by omega,
        show q-(d+2) = q-d-2 by omega,
        show d+2-1 = d+1 by omega,
        show d+2-2 = d by omega] at hraw
      exact hraw
    rw [Finset.sum_range_succ, ← ih hprev, ← hdiff, add_sub_cancel]

private theorem coefficient_recovery_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (q m : ℕ) (hq : 2*m ≤ q)
    (w : ℕ → V) (h : ∀ i < m, ∑ d ∈ Finset.range m,
      (pathMinorPolynomial K q d).coeff (q-2*(i+1)) • w d = 0) :
    ∀ d < m, w d = 0 := by
  let a := fun r : ℕ => ∑ d ∈ Finset.range m, if r ≤ d then w d else 0
  have hsum (i : ℕ) (hi : i < m) :
      ∑ r ∈ Finset.range m, (pathPolynomial K (q-2*(r+1))).coeff (q-2*(i+1)) • a r = 0 := by
    calc
      _ = ∑ r ∈ Finset.range m, ∑ d ∈ Finset.range m,
          if r ≤ d then (pathPolynomial K (q-2*(r+1))).coeff (q-2*(i+1)) • w d else 0 := by
        simp only [a, Finset.smul_sum, smul_ite, smul_zero]
      _ = ∑ d ∈ Finset.range m, ∑ r ∈ Finset.range m,
          if r ≤ d then (pathPolynomial K (q-2*(r+1))).coeff (q-2*(i+1)) • w d else 0 :=
        Finset.sum_comm
      _ = ∑ d ∈ Finset.range m,
          (pathMinorPolynomial K q d).coeff (q-2*(i+1)) • w d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' := Finset.mem_range.mp hd
        have hfilter : (Finset.range m).filter (fun r => r ≤ d) = Finset.range (d+1) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [← Finset.sum_filter, hfilter, pathMinor_eq_sum K q d (by omega), finsetSum_coeff,
          Finset.sum_smul]
      _ = 0 := h i hi
  have ha : ∀ i < m, a i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hs := hsum i hi
      rw [Finset.sum_eq_single i] at hs
      · have hp := pathPolynomial_monic_and_natDegree K (q-2*(i+1))
        have hc : (pathPolynomial K (q-2*(i+1))).coeff (q-2*(i+1)) = 1 :=
          (congrArg (pathPolynomial K (q-2*(i+1))).coeff hp.2.symm).trans hp.1.coeff_natDegree
        rw [hc, one_smul] at hs
        exact hs
      · intro r hr hne
        have hr' := Finset.mem_range.mp hr
        by_cases hri : r < i
        · rw [ih r hri hr', smul_zero]
        · have hlt : (pathPolynomial K (q-2*(r+1))).natDegree < q-2*(i+1) := by
            rw [(pathPolynomial_monic_and_natDegree K _).2]
            omega
          rw [coeff_eq_zero_of_natDegree_lt hlt, zero_smul]
      · exact fun hbad => (hbad (Finset.mem_range.mpr hi)).elim
  intro d hd
  have hsplit : a d = w d + a (d+1) := by
    change (∑ r ∈ Finset.range m, if d ≤ r then w r else 0) =
      w d + ∑ r ∈ Finset.range m, if d+1 ≤ r then w r else 0
    calc
      _ = ∑ r ∈ Finset.range m,
          ((if r = d then w d else 0) + (if d+1 ≤ r then w r else 0)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r = d
        · subst r; simp
        · by_cases h' : d+1 ≤ r
          · simp [hr, h', show d ≤ r by omega]
          · simp [hr, h', show ¬ d ≤ r by omega]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hd)]
  have hnext : a (d+1) = 0 := by
    by_cases hlt : d+1 < m
    · exact ha _ hlt
    · change (∑ r ∈ Finset.range m, if d+1 ≤ r then w r else 0) = 0
      apply Finset.sum_eq_zero
      intro r hr
      have hr' := Finset.mem_range.mp hr
      simp [show ¬ d+1 ≤ r by omega]
  simpa only [ha d hd, hnext, add_zero] using hsplit.symm

theorem pathMinor_recover_weight_span {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (q m : ℕ) (hq : 2*m ≤ q)
    (w : ℕ → V) (W : Submodule K V)
    (h : ∀ i < m, (∑ d ∈ Finset.range m,
      (pathMinorPolynomial K q d).coeff (q-2*(i+1)) • w d) ∈ W) :
    ∀ d < m, w d ∈ W := by
  have hzero (i : ℕ) (hi : i < m) : ∑ d ∈ Finset.range m,
      (pathMinorPolynomial K q d).coeff (q-2*(i+1)) • W.mkQ (w d) = 0 := by
    have hz : W.mkQ (∑ d ∈ Finset.range m,
        (pathMinorPolynomial K q d).coeff (q-2*(i+1)) • w d) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (h i hi)
    simpa only [map_sum, LinearMap.map_smul] using hz
  intro d hd
  exact (Submodule.Quotient.mk_eq_zero W).mp
    (coefficient_recovery_zero q m hq (fun d => W.mkQ (w d)) hzero d hd)

end FaustOrigin
