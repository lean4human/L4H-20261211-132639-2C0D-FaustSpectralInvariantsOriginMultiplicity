import FaustFilteredIndependence

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

noncomputable def canonicalReductionPolynomial {σ K : Type*} [DecidableEq σ] [Field K]
    (g : σ → MvPolynomial σ K) (n : σ →₀ ℕ) : MvPolynomial σ K := by
  classical
  exact if h : ∃ i, 2 ≤ n i then
    monomial (n - Finsupp.single h.choose 2) 1 * g h.choose
  else monomial n 1

theorem square_subtract_exp {σ : Type*} [DecidableEq σ] (n : σ →₀ ℕ)
    (i : σ) (hi : 2 ≤ n i) :
    n - Finsupp.single i 2 + Finsupp.single i 2 = n := by
  apply tsub_add_cancel_of_le
  intro j
  by_cases hj : j = i
  · subst j; simpa using hi
  · simp [Finsupp.single_eq_of_ne hj]

theorem square_subtract_degree {σ : Type*} [DecidableEq σ] (n : σ →₀ ℕ)
    (i : σ) (hi : 2 ≤ n i) :
    (n - Finsupp.single i 2).degree + 2 = n.degree := by
  calc
    _ = (n - Finsupp.single i 2 + Finsupp.single i 2).degree := by
      rw [map_add, Finsupp.degree_single]
    _ = _ := congrArg Finsupp.degree (square_subtract_exp n i hi)

theorem canonicalReduction_approximation {σ K : Type*} [DecidableEq σ] [Field K]
    (g : σ → MvPolynomial σ K) (n : σ →₀ ℕ)
    (hg : ∀ i, g i - X i^2 ∈ idealOfVars σ K ^ 3) :
    canonicalReductionPolynomial g n - monomial n 1 ∈ idealOfVars σ K ^ (n.degree+1) := by
  classical
  by_cases h : ∃ i, 2 ≤ n i
  · let i := h.choose
    let m := n - Finsupp.single i 2
    have hi : 2 ≤ n i := h.choose_spec
    have hdeg : m.degree + 3 = n.degree + 1 := by
      have hm : m.degree + 2 = n.degree := square_subtract_degree n i hi
      omega
    have heq : monomial m (1 : K) * X i^2 = monomial n 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, square_subtract_exp n i hi]
    rw [canonicalReductionPolynomial, dite_eq_left h]
    change monomial m 1 * g i - monomial n 1 ∈ _
    rw [← heq, ← mul_sub, ← hdeg, pow_add]
    exact Ideal.mul_mem_mul ((monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).mpr le_rfl) (hg i)
  · rw [canonicalReductionPolynomial, dite_eq_right h, sub_self]
    exact Ideal.zero_mem _

theorem canonicalReduction_linearIndependent {σ K : Type*} [DecidableEq σ] [Fintype σ] [Field K]
    (g : σ → MvPolynomial σ K) (e : ℕ)
    (hg : ∀ i, g i - X i^2 ∈ idealOfVars σ K ^ 3) :
    LinearIndependent K (fun n : {n : σ →₀ ℕ // n.degree < e} =>
      Ideal.Quotient.mk (idealOfVars σ K ^ e) (canonicalReductionPolynomial g n.val)) := by
  exact truncated_triangular_linearIndependent e Subtype.val
    (fun n => canonicalReductionPolynomial g n.val)
    Subtype.val_injective Subtype.prop (fun n => canonicalReduction_approximation g n.val hg)

end FaustOrigin
