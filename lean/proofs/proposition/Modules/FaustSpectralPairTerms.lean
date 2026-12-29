import FaustCycleMinors
import FaustHomogeneousDeterminant
import FaustPathMinorRecovery
import FaustUnorderedPairs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

namespace FaustOrigin

open scoped BigOperators

def shortDistance {q : ℕ} (k : ZMod q) : ℕ := min k.val (q-k.val)

theorem shortDistance_pos {q : ℕ} [NeZero q] {k : ZMod q} (hk : k ≠ 0) :
    0 < shortDistance k := by
  have hval := ZMod.val_lt k
  have hn : k.val ≠ 0 := (ZMod.val_eq_zero k).not.mpr hk
  unfold shortDistance
  omega

theorem shortDistance_le_half {q : ℕ} (k : ZMod q) :
    shortDistance k ≤ q/2 := by
  unfold shortDistance
  omega

theorem cycleMinor_shortDistance {R : Type*} [CommRing R] {q : ℕ} [NeZero q]
    (hq : 1 < q) (a b : ZMod q) (hab : a ≠ b) :
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : ({a,b}ᶜ : Finset (ZMod q)) → ZMod q) Subtype.val).det =
      pathMinorPolynomial R q (shortDistance (b-a)-1) := by
  let d := (b-a).val
  have hpos : 0 < d := Nat.pos_of_ne_zero
    ((ZMod.val_eq_zero (b-a)).not.mpr (sub_ne_zero.mpr hab.symm))
  have hlt : d < q := ZMod.val_lt _
  change _ = pathMinorPolynomial R q (min d (q-d)-1)
  rw [zmodCycleMatrix_det_complement_pair hq a b hab]
  change pathPolynomial R (d-1) * pathPolynomial R (q-d-1) =
    pathPolynomial R (min d (q-d)-1) * pathPolynomial R (q-(min d (q-d)-1)-2)
  by_cases h : d ≤ q-d
  · rw [min_eq_left h, show q-(d-1)-2 = q-d-1 by omega]
  · rw [min_eq_right (by omega : q-d ≤ d), show q-(q-d-1)-2 = d-1 by omega, mul_comm]

noncomputable def spectralPolynomialZMod {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) : Polynomial (MvPolynomial σ ℂ) :=
  ((cycleMatrixZMod ℂ q).map (Polynomial.map MvPolynomial.C) +
    Matrix.diagonal (fun i => Polynomial.C (u i))).det

theorem spectral_quadratic_eq_ordered_sum {σ : Type*} {q : ℕ} [NeZero q] (hq : 1 < q)
    (u : ZMod q → MvPolynomial σ ℂ) (hu : ∀ i, (u i).IsHomogeneous 1) (k : ℕ) :
    MvPolynomial.homogeneousComponent 2 ((spectralPolynomialZMod u).coeff k) =
    (1/2 : ℂ) • ∑ p ∈ (Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 ≠ p.2),
      (pathMinorPolynomial ℂ q (shortDistance (p.2-p.1)-1)).coeff k • (u p.1 * u p.2) := by
  classical
  let B := cycleMatrixZMod ℂ q
  let f (s : Finset (ZMod q)) :=
    MvPolynomial.C ((B.submatrix (Subtype.val : (sᶜ : Finset (ZMod q)) → ZMod q)
      Subtype.val).det.coeff k) * ∏ i ∈ s, u i
  let S := (Finset.univ : Finset (ZMod q × ZMod q)).filter fun p => p.1 ≠ p.2
  let U := (Finset.univ : Finset (ZMod q)).powersetCard 2
  have hcoef : MvPolynomial.homogeneousComponent 2 ((spectralPolynomialZMod u).coeff k) =
      ∑ s ∈ U, f s := homogeneous_coeff_det_add_diagonal B u k 2 hu
  have hpair (p : ZMod q × ZMod q) (hp : p ∈ S) :
      f {p.1,p.2} =
        (pathMinorPolynomial ℂ q (shortDistance (p.2-p.1)-1)).coeff k • (u p.1*u p.2) := by
    have hn : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    dsimp [f, B]
    rw [cycleMinor_shortDistance hq p.1 p.2 hn, Finset.prod_pair hn]
    rw [Algebra.smul_def]
    rfl
  have hdouble : (∑ p ∈ S, f {p.1,p.2}) = (2 : ℂ) • ∑ s ∈ U, f s := by
    rw [Finset.smul_sum]
    simpa only [two_nsmul, two_smul] using sum_ordered_distinct_eq_double_unordered f
  rw [hcoef]
  change (∑ s ∈ U, f s) = (1/2 : ℂ) • ∑ p ∈ S, _
  rw [← Finset.sum_congr rfl hpair, hdouble, smul_smul]
  norm_num

end FaustOrigin
