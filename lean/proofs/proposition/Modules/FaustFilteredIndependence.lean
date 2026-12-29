import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

theorem truncated_triangular_linearIndependent {σ ι K : Type*} [DecidableEq σ] [Field K]
    (e : ℕ) (a : ι → (σ →₀ ℕ)) (p : ι → MvPolynomial σ K)
    (hinj : Function.Injective a) (hsize : ∀ i, (a i).degree < e)
    (hp : ∀ i, p i - monomial (a i) 1 ∈ idealOfVars σ K ^ ((a i).degree+1)) :
    LinearIndependent K (fun i => Ideal.Quotient.mk (idealOfVars σ K ^ e) (p i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra hci
  let sp := s.filter fun j => c j ≠ 0
  have hsp : sp.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image sp (fun i => (a i).degree) hsp
  have hj' : j ∈ s := (Finset.mem_filter.mp hj).1
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hmem : (∑ l ∈ s, c l • p l) ∈ idealOfVars σ K ^ e := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sum]
    have hm (l : ι) : Ideal.Quotient.mk (idealOfVars σ K ^ e) (c l • p l) =
        c l • Ideal.Quotient.mk (idealOfVars σ K ^ e) (p l) :=
      (Ideal.Quotient.mkₐ K (idealOfVars σ K ^ e)).toLinearMap.map_smul (c l) (p l)
    simpa only [hm] using h
  have hvanishes := (mem_pow_idealOfVars_iff' e _).mp hmem (a j) (hsize j)
  have hterm (l : ι) (hl : l ∈ s) :
      c l * (p l).coeff (a j) = if l = j then c j else 0 := by
    by_cases hcl : c l = 0
    · by_cases hl' : l = j
      · subst l; simp [hcl]
      · simp [hcl, hl']
    · have hld : (a j).degree ≤ (a l).degree := hmin l (Finset.mem_filter.mpr ⟨hl, hcl⟩)
      have hcoeff := (mem_pow_idealOfVars_iff' _ _).mp (hp l) (a j) (by omega)
      rw [coeff_sub] at hcoeff
      rw [sub_eq_zero.mp hcoeff, coeff_monomial]
      by_cases hlj : l = j
      · subst l; simp
      · have hneq : a l ≠ a j := fun hbad => hlj (hinj hbad)
        simp [hlj, hneq]
  have hcalc : (∑ l ∈ s, c l • p l).coeff (a j) = c j := by
    rw [coeff_sum]
    calc
      _ = ∑ l ∈ s, if l = j then c j else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simpa only [coeff_smul, smul_eq_mul] using hterm l hl
      _ = _ := by simp [hj']
  exact hcj (hcalc.symm.trans hvanishes)

end FaustOrigin
