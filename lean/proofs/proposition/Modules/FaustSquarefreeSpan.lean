import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

theorem squarefree_spans_truncated_quotient {σ K : Type*} [DecidableEq σ] [Field K]
    (g : σ → MvPolynomial σ K) (e : ℕ)
    (hg : ∀ i, g i - X i ^ 2 ∈ idealOfVars σ K ^ 3) :
    let J := Ideal.span (Set.range g) ⊔ idealOfVars σ K ^ e
    Submodule.span K {x : MvPolynomial σ K ⧸ J |
      ∃ d : σ →₀ ℕ, (∀ i, d i ≤ 1) ∧ x = Ideal.Quotient.mk J (monomial d 1)} = ⊤ := by
  classical
  let J := Ideal.span (Set.range g) ⊔ idealOfVars σ K ^ e
  let mk := Ideal.Quotient.mk J
  let S := Submodule.span K {x : MvPolynomial σ K ⧸ J |
    ∃ d : σ →₀ ℕ, (∀ i, d i ≤ 1) ∧ x = mk (monomial d 1)}
  have hscale (n : σ →₀ ℕ) (a : K) (hn : mk (monomial n 1) ∈ S) :
      mk (monomial n a) ∈ S := by
    have he : monomial n a = a • monomial n (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [he]
    exact S.smul_mem a hn
  have hm (n : σ →₀ ℕ) : mk (monomial n 1) ∈ S := by
    generalize hcost : e-n.degree = t
    induction t using Nat.strong_induction_on generalizing n with
    | h t ih =>
      by_cases hn₀ : e ≤ n.degree
      · have hpow : idealOfVars σ K ^ e ≤ J := le_sup_right
        have hmem : monomial n (1 : K) ∈ J :=
          hpow ((monomial_mem_pow_idealOfVars_iff e n one_ne_zero).mpr hn₀)
        change Ideal.Quotient.mk J (monomial n 1) ∈ S
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
        exact S.zero_mem
      · by_cases hn₁ : ∀ i, n i ≤ 1
        · exact Submodule.subset_span ⟨n, hn₁, rfl⟩
        · push Not at hn₁
          obtain ⟨i, hi⟩ := hn₁
          let m := n - Finsupp.single i 2
          have hs : Finsupp.single i 2 ≤ n := by
            intro j
            by_cases hj : j = i
            · subst j; simpa using (show 2 ≤ n i by omega)
            · simp [Finsupp.single_eq_of_ne hj]
          have hmn : m + Finsupp.single i 2 = n := tsub_add_cancel_of_le hs
          have hdeg : m.degree + 2 = n.degree := by
            rw [← Finsupp.degree_single i (2 : ℕ), ← map_add, hmn]
          let f := g i - (X i : MvPolynomial σ K)^2
          have hsplit : monomial n (1 : K) = monomial m 1 * X i ^ 2 := by
            rw [X_pow_eq_monomial, monomial_mul_monomial, hmn, one_mul]
          have hincl : Ideal.span (Set.range g) ≤ J := le_sup_left
          have hmem : g i ∈ J := hincl (Ideal.subset_span ⟨i, rfl⟩)
          have hz : mk (monomial m 1 * g i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left _ hmem)
          have hneg : mk (monomial n 1) = -mk (monomial m 1 * f) := by
            have he : monomial m 1 * f = monomial m 1 * g i - monomial n 1 := by
              change monomial m 1 * (g i - X i ^ 2) =
                monomial m 1 * g i - monomial n 1
              rw [mul_sub, ← hsplit]
            rw [he, map_sub, hz, zero_sub, neg_neg]
          rw [hneg]
          apply S.neg_mem
          conv in (mk (monomial m 1 * f)) => rw [f.as_sum]
          simp only [Finset.mul_sum, map_sum]
          apply S.sum_mem
          intro v hv
          rw [monomial_mul_monomial, one_mul]
          apply hscale
          have hhigh : 3 ≤ v.degree := (mem_pow_idealOfVars_iff 3 f).mp (hg i) v hv
          have hsum : (m+v).degree = m.degree+v.degree := map_add _ _ _
          have hcost' : e-(m+v).degree < t := by omega
          exact ih (e-(m+v).degree) hcost' (m+v) rfl
  change S = ⊤
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change mk p ∈ S
  conv in (mk p) => rw [p.as_sum]
  rw [map_sum]
  exact S.sum_mem fun n _ => hscale n (p.coeff n) (hm n)

end FaustOrigin
