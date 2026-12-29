import FaustCanonicalReduction
import Mathlib.Tactic.Ring

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

theorem canonicalBadFamily_spans_generator_ideal {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K]
    (g : σ → MvPolynomial σ K) (e : ℕ)
    (hg : ∀ i, g i - X i^2 ∈ idealOfVars σ K ^ 3)
    (p : MvPolynomial σ K) (hp : p ∈ Ideal.span (Set.range g)) :
    let T := idealOfVars σ K ^ e
    Ideal.Quotient.mk T p ∈ Submodule.span K {x : MvPolynomial σ K ⧸ T |
      ∃ n : σ →₀ ℕ, n.degree < e ∧ (∃ i, 2 ≤ n i) ∧
        x = Ideal.Quotient.mk T (canonicalReductionPolynomial g n)} := by
  classical
  let M := idealOfVars σ K
  let T := M ^ e
  let mk := Ideal.Quotient.mk T
  let W := Submodule.span K {x : MvPolynomial σ K ⧸ T |
    ∃ n : σ →₀ ℕ, n.degree < e ∧ (∃ i, 2 ≤ n i) ∧
        x = mk (canonicalReductionPolynomial g n)}
  have hmono (n : σ →₀ ℕ) : monomial n (1 : K) ∈ M ^ n.degree :=
    (monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).mpr le_rfl
  have hgen (i : σ) : g i ∈ M^2 := by
    have hsq : X i^2 ∈ M^2 := by
      rw [X_pow_eq_monomial]
      exact (monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).mpr (Finsupp.degree_single i 2).ge
    have hrem : g i - X i^2 ∈ M^2 := (Ideal.pow_le_pow_right (by decide : 2 ≤ 3)) (hg i)
    simpa only [sub_add_cancel] using Ideal.add_mem (M^2) hrem hsq
  have hscale (n : σ →₀ ℕ) (c : K) (i : σ)
      (hn : mk (monomial n 1 * g i) ∈ W) : mk (monomial n c * g i) ∈ W := by
    have hs : monomial n c * g i = c • (monomial n (1 : K) * g i) := by
      rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    rw [hs]
    exact W.smul_mem c hn
  have hmonoGen (n : σ →₀ ℕ) (i : σ) : mk (monomial n 1 * g i) ∈ W := by
    generalize hcost : e-(n.degree+2) = t
    induction t using Nat.strong_induction_on generalizing n i with
    | h t ih =>
      by_cases hlong : e ≤ n.degree+2
      · have hh : monomial n 1 * g i ∈ M^(n.degree+2) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul (hmono n) (hgen i)
        have hh' : monomial n 1 * g i ∈ T := (Ideal.pow_le_pow_right hlong) hh
        change Ideal.Quotient.mk T (monomial n 1 * g i) ∈ W
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh']
        exact W.zero_mem
      · let a := n + Finsupp.single i 2
        have had : a.degree = n.degree+2 := by
          change (n+Finsupp.single i 2).degree = _
          rw [map_add, Finsupp.degree_single]
        have hbad : ∃ j, 2 ≤ a j := by
          refine ⟨i, ?_⟩
          change 2 ≤ ((n + Finsupp.single i 2 : σ →₀ ℕ) : σ → ℕ) i
          simp
        let j := hbad.choose
        have hj : 2 ≤ a j := hbad.choose_spec
        have hcan : mk (canonicalReductionPolynomial g a) ∈ W :=
          Submodule.subset_span ⟨a, by omega, hbad, rfl⟩
        have hmcan : canonicalReductionPolynomial g a =
            monomial (a-Finsupp.single j 2) 1 * g j := by
          rw [canonicalReductionPolynomial, dite_eq_left hbad]
        by_cases hji : j = i
        · have hni : a - Finsupp.single i 2 = n := add_tsub_cancel_right n _
          rwa [hmcan, hji, hni] at hcan
        · have hnj : 2 ≤ n j := by
            change 2 ≤ ((n + Finsupp.single i 2 : σ →₀ ℕ) : σ → ℕ) j at hj
            simpa [Finsupp.single_eq_of_ne hji] using hj
          let b := n-Finsupp.single j 2
          have hnb : b+Finsupp.single j 2 = n := square_subtract_exp n j hnj
          have hdb : b.degree+2 = n.degree := square_subtract_degree n j hnj
          have hab : a - Finsupp.single j 2 = b + Finsupp.single i 2 := by
            apply add_right_cancel (b := Finsupp.single j 2)
            rw [square_subtract_exp a j hj, add_right_comm b, hnb]
          have hbX (k : σ) : monomial b (1 : K) * X k^2 =
              monomial (b+Finsupp.single k 2) 1 := by
            rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
          have hbXj : monomial b (1 : K) * X j^2 = monomial n 1 := (hbX j).trans (congrArg (fun k => monomial k 1) hnb)
          have hrel : monomial n 1 * g i = canonicalReductionPolynomial g a +
              (monomial b 1 * (g i - X i^2)) * g j -
              (monomial b 1 * (g j - X j^2)) * g i := by
            rw [hmcan, hab, ← hbX i, ← hbXj]
            ring
          have htail (k l : σ) : mk ((monomial b 1 * (g k-X k^2)) * g l) ∈ W := by
            let f := g k-X k^2
            change mk ((monomial b 1 * f) * g l) ∈ W
            conv in (mk ((monomial b 1 * f) * g l)) => rw [f.as_sum]
            simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
            apply W.sum_mem
            intro v hv
            rw [monomial_mul_monomial, one_mul]
            apply hscale
            have hhigh := (mem_pow_idealOfVars_iff 3 f).mp (hg k) v hv
            have hbd : (b+v).degree = b.degree+v.degree := map_add _ _ _
            have hcost' : e-((b+v).degree+2) < t := by omega
            exact ih (e-((b+v).degree+2)) hcost' (b+v) l rfl
          rw [hrel, map_sub, map_add]
          exact W.sub_mem (W.add_mem hcan (htail i j)) (htail j i)
  change mk p ∈ W
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  apply W.sum_mem
  intro i _
  conv in (mk (c i * g i)) => rw [(c i).as_sum]
  simp only [Finset.sum_mul, map_sum]
  apply W.sum_mem
  intro n _
  exact hscale n ((c i).coeff n) i (hmonoGen n i)

end FaustOrigin
