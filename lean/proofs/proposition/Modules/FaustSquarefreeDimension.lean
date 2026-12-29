import FaustCanonicalIdealSpan
import FaustSquarefreeSpan
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

abbrev SquarefreeExponent (σ : Type*) := {n : σ →₀ ℕ // ∀ i, n i ≤ 1}

noncomputable def squarefreeExponentEquiv (σ : Type*) [Fintype σ] :
    SquarefreeExponent σ ≃ (σ → Fin 2) where
  toFun n i := ⟨n.val i, by have := n.prop i; omega⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val), by
    intro i
    simpa using (show (f i).val ≤ 1 by have := (f i).isLt; omega)⟩
  left_inv n := by
    apply Subtype.ext
    exact Finsupp.equivFunOnFinite.symm_apply_apply n.val
  right_inv f := by
    funext i
    apply Fin.ext
    simp

theorem squarefreeExponent_degree_le {σ : Type*} [Fintype σ]
    (n : SquarefreeExponent σ) : n.val.degree ≤ Fintype.card σ := by
  rw [Finsupp.degree_eq_sum]
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset σ)) => n.prop i)

theorem squarefree_perturbation_quotient_finrank {σ K : Type*}
    [DecidableEq σ] [Fintype σ] [Field K]
    (g : σ → MvPolynomial σ K) (e : ℕ)
    (hg : ∀ i, g i - X i^2 ∈ idealOfVars σ K ^ 3) (he : Fintype.card σ < e) :
    Module.finrank K (MvPolynomial σ K ⧸ (Ideal.span (Set.range g) ⊔ idealOfVars σ K ^ e)) =
      2 ^ Fintype.card σ := by
  classical
  let T := idealOfVars σ K ^ e
  let J := Ideal.span (Set.range g) ⊔ T
  let E := {n : σ →₀ ℕ // n.degree < e}
  let f : E → MvPolynomial σ K ⧸ T :=
    fun n => Ideal.Quotient.mk T (canonicalReductionPolynomial g n.val)
  let good : Set E := {n | ∀ i, n.val i ≤ 1}
  let bad : Set E := {n | ∃ i, 2 ≤ n.val i}
  have hf : LinearIndependent K f := canonicalReduction_linearIndependent g e hg
  have hdisj : Disjoint good bad := by
    apply Set.disjoint_left.mpr
    intro n hn hb
    obtain ⟨i, hi⟩ := hb
    have h := hn i
    omega
  have hspan_disj := hf.disjoint_span_image hdisj
  let emb : SquarefreeExponent σ → E := fun n =>
    ⟨n.val, lt_of_le_of_lt (squarefreeExponent_degree_le n) he⟩
  have hemb : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (fun n : E => n.val) h)
  let fv : SquarefreeExponent σ → MvPolynomial σ K ⧸ T :=
    fun n => Ideal.Quotient.mk T (monomial n.val 1)
  have hfv (n : SquarefreeExponent σ) : f (emb n) = fv n := by
    have hn : ¬ ∃ i, 2 ≤ n.val i := by
      rintro ⟨i, hi⟩
      have h := n.prop i
      omega
    change Ideal.Quotient.mk T (canonicalReductionPolynomial g n.val) =
      Ideal.Quotient.mk T (monomial n.val 1)
    rw [canonicalReductionPolynomial, dite_eq_right hn]
  have hfv_independent : LinearIndependent K fv := by
    have hh : f ∘ emb = fv := funext hfv
    exact hh ▸ hf.comp emb hemb
  let v : SquarefreeExponent σ → MvPolynomial σ K ⧸ J :=
    fun n => Ideal.Quotient.mk J (monomial n.val 1)
  let _ : Fintype (SquarefreeExponent σ) :=
    Fintype.ofEquiv (σ → Fin 2) (squarefreeExponentEquiv σ).symm
  have hv_independent : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let p : MvPolynomial σ K := ∑ n, c n • monomial n.val 1
    have hpJ : p ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mk J (∑ n, c n • monomial n.val 1) = 0
      rw [map_sum]
      have hs (n : SquarefreeExponent σ) : Ideal.Quotient.mk J (c n • monomial n.val 1) =
          c n • Ideal.Quotient.mk J (monomial n.val 1) :=
        (Ideal.Quotient.mkₐ K J).toLinearMap.map_smul _ _
      simpa only [hs] using hc
    obtain ⟨pI, hpI, pT, hpT, heq⟩ := Submodule.mem_sup.mp hpJ
    have hbad (x : MvPolynomial σ K ⧸ T)
        (hx : ∃ n : σ →₀ ℕ, n.degree<e ∧ (∃ i, 2 ≤ n i) ∧
            x = Ideal.Quotient.mk T (canonicalReductionPolynomial g n)) :
        x ∈ f '' bad := by
      obtain ⟨n, hn, hh, rfl⟩ := hx
      exact ⟨⟨n, hn⟩, hh, rfl⟩
    have hpbad : Ideal.Quotient.mk T p ∈ Submodule.span K (f '' bad) := by
      rw [← heq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hpT, add_zero]
      exact Submodule.span_mono hbad (canonicalBadFamily_spans_generator_ideal g e hg pI hpI)
    have hlin : Ideal.Quotient.mk T p = ∑ n, c n • fv n := by
      change Ideal.Quotient.mk T (∑ n, c n • monomial n.val 1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact (Ideal.Quotient.mkₐ K T).toLinearMap.map_smul _ _
    have hpgood : Ideal.Quotient.mk T p ∈ Submodule.span K (f '' good) := by
      rw [hlin]
      exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ <|
        Submodule.subset_span ⟨emb n, n.prop, hfv n⟩
    have hpzero := Submodule.disjoint_def.mp hspan_disj _ hpgood hpbad
    exact Fintype.linearIndependent_iff.mp hfv_independent c (hlin.symm.trans hpzero)
  have hv_span : Submodule.span K (Set.range v) = ⊤ := by
    have hh : Set.range v = {x : MvPolynomial σ K ⧸ J |
        ∃ n : σ →₀ ℕ, (∀ i, n i ≤ 1) ∧ x = Ideal.Quotient.mk J (monomial n 1)} := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨n.val, n.prop, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hn⟩, rfl⟩
    rw [hh]
    exact squarefree_spans_truncated_quotient g e hg
  let b := Module.Basis.mk hv_independent hv_span.ge
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr (squarefreeExponentEquiv σ)]
  simp

end FaustOrigin
