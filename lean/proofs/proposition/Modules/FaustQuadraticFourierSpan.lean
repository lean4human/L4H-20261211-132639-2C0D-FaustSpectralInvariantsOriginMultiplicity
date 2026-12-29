import FaustSpectralCorrelations
import FaustFourierCoordinates
import FaustLinearSubstitution

namespace FaustOrigin

open MvPolynomial
open scoped BigOperators

noncomputable def formalCyclePotential (q : ℕ) [NeZero q] (k : ZMod q) :
    MvPolynomial (Fin (q/2)) ℂ :=
  ∑ i, C (potentialOnZMod q (Pi.single i 1) k) * X i

theorem formalCyclePotential_eval {q : ℕ} [NeZero q]
    (x : Fin (q/2) → ℂ) (k : ZMod q) :
    eval x (formalCyclePotential q k) = potentialOnZMod q x k := by
  have hx : ∑ i, x i • Pi.single i (1 : ℂ) = x := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
  conv_rhs => rw [← hx, map_sum]
  simp only [formalCyclePotential, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem formalCyclePotential_homogeneous {q : ℕ} [NeZero q] (k : ZMod q) :
    (formalCyclePotential q k).IsHomogeneous 1 := by
  unfold formalCyclePotential
  exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem formalCyclePotential_reflection {q : ℕ} [NeZero q] (hq : 1 < q) (k : ZMod q) :
    formalCyclePotential q (-1-k) = -formalCyclePotential q k := by
  apply MvPolynomial.funext
  intro x
  rw [map_neg, formalCyclePotential_eval, formalCyclePotential_eval, potentialOnZMod_reflection hq]

theorem formalCyclePotential_sum_zero {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ i, formalCyclePotential q i = 0 := by
  let u := formalCyclePotential q
  have hreflection : (∑ i : ZMod q, u (-1-i)) = ∑ i : ZMod q, u i := by
    refine Fintype.sum_equiv ((Equiv.neg (ZMod q)).trans (Equiv.addLeft (-1)))
      (fun i => u (-1-i)) u ?_
    intro i
    change u (-1-i) = u (-1 + -i)
    rw [sub_eq_add_neg]
  have hn : (∑ i, u i) = -∑ i, u i := by
    calc
      _ = ∑ i : ZMod q, u (-1-i) := hreflection.symm
      _ = ∑ i : ZMod q, -u i :=
        Finset.sum_congr rfl fun i _ => formalCyclePotential_reflection hq i
      _ = _ := Finset.sum_neg_distrib u
  have h2 : (2 : MvPolynomial (Fin (q/2)) ℂ) * (∑ i, u i) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hn
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem sum_autocorrelation {G R : Type*} [AddCommGroup G] [Fintype G] [CommSemiring R]
    (u : G → R) :
    (∑ d, cyclicAutocorrelation u d) = (∑ x, u x) * ∑ y, u y := by
  simp only [cyclicAutocorrelation]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)

private noncomputable def frequencyCharacter {q : ℕ} [NeZero q] (r : ZMod q) : AddChar (ZMod q) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom {
    toFun := fun x => -(x*r)
    map_zero' := by simp
    map_add' x y := by simp [add_mul, add_comm] }

private theorem frequencyCharacter_apply {q : ℕ} [NeZero q] (r x : ZMod q) :
    frequencyCharacter r x = ZMod.stdAddChar (-(x*r)) := rfl

private theorem formalCycleFourier {q : ℕ} [NeZero q] (hq : 1 < q) (i : Fin (q/2)) :
    (∑ k : ZMod q, formalCyclePotential q k * C (frequencyCharacter (↑(i.val+1)) k)) =
    linearCoordinatePolynomial (positiveFourierEquiv q hq).toLinearMap i := by
  apply MvPolynomial.funext
  intro x
  simp only [map_sum, map_mul, eval_C, formalCyclePotential_eval, frequencyCharacter_apply,
    linearCoordinatePolynomial_eval]
  change (∑ k : ZMod q, potentialOnZMod q x k * ZMod.stdAddChar (-(k * (↑(i.val+1) : ZMod q)))) =
    ZMod.dft (potentialOnZMod q x) (↑(i.val+1) : ZMod q)
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, mul_comm]

theorem spectral_contains_fourier_squares {q : ℕ} [NeZero q] (hq : 1 < q) (i : Fin (q/2)) :
    linearCoordinatePolynomial (positiveFourierEquiv q hq).toLinearMap i ^ 2 ∈
      Submodule.span ℂ (Set.range (fun j : Fin (q/2) =>
        homogeneousComponent 2 ((spectralPolynomialZMod (formalCyclePotential q)).coeff
          (q-2*(j.val+1))))) := by
  classical
  let u := formalCyclePotential q
  let W := Submodule.span ℂ (Set.range (fun j : Fin (q/2) =>
    homogeneousComponent 2 ((spectralPolynomialZMod u).coeff (q-2*(j.val+1)))))
  have hc (d : ZMod q) (hd : d ≠ 0) : cyclicAutocorrelation u d ∈ W :=
    spectral_nonzero_correlation_mem_span hq u formalCyclePotential_homogeneous hd
  have hcz : cyclicAutocorrelation u 0 ∈ W := by
    have hsum : (∑ r : ZMod q, cyclicAutocorrelation u r) = 0 := by
      rw [sum_autocorrelation, formalCyclePotential_sum_zero hq, zero_mul]
    have he : cyclicAutocorrelation u 0 =
        -∑ r ∈ (Finset.univ : Finset (ZMod q)).erase 0, cyclicAutocorrelation u r := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      exact hsum
    rw [he]
    exact W.neg_mem (W.sum_mem fun r hr => hc r (Finset.ne_of_mem_erase hr))
  let χ₀ := frequencyCharacter (q := q) (↑(i.val+1) : ZMod q)
  let χ := (C : ℂ →+* MvPolynomial (Fin (q/2)) ℂ).toMonoidHom.compAddChar χ₀
  have hsum : (∑ d : ZMod q, cyclicAutocorrelation u d * χ d) ∈ W := by
    apply W.sum_mem
    intro d _
    have hd : cyclicAutocorrelation u d ∈ W := by
      by_cases h : d = 0
      · simpa [h] using hcz
      · exact hc d h
    change cyclicAutocorrelation u d * C (χ₀ d) ∈ W
    rw [mul_comm]
    change algebraMap ℂ (MvPolynomial (Fin (q/2)) ℂ) (χ₀ d) * cyclicAutocorrelation u d ∈ W
    rw [← Algebra.smul_def]
    exact W.smul_mem _ hd
  have hpartner := reflection_character_relation u χ (-1) (formalCyclePotential_reflection hq)
  let b := linearCoordinatePolynomial (positiveFourierEquiv q hq).toLinearMap i
  have hb : ∑ j, u j * χ j = b := formalCycleFourier hq i
  have hcomb : (∑ d, cyclicAutocorrelation u d * χ d) = -χ 1 * b^2 := by
    rw [autocorrelation_transform, hpartner, neg_neg, hb, pow_two, mul_assoc]
  rw [hcomb] at hsum
  have hn : χ₀ 1 ≠ 0 := by
    have h1 : χ₀ 1 * χ₀ (-1) = 1 := by rw [← χ₀.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact left_ne_zero_of_mul (h1 ▸ one_ne_zero)
  have hx : (-χ₀ 1) • b^2 ∈ W := by
    rw [Algebra.smul_def]
    change C (-χ₀ 1) * b^2 ∈ W
    rw [map_neg]
    exact hsum
  exact (W.smul_mem_iff (neg_ne_zero.mpr hn)).mp hx

end FaustOrigin
