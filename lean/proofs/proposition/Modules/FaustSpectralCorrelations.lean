import FaustSpectralPairTerms
import FaustAutocorrelation

namespace FaustOrigin

open scoped BigOperators

noncomputable def distanceBucket (q : ℕ) [NeZero q] (r : ℕ) : Finset (ZMod q) :=
  Finset.univ.filter fun k => k ≠ 0 ∧ shortDistance k = r+1

noncomputable def spectralWeight {σ : Type*} {q : ℕ} [NeZero q]
    (u : ZMod q → MvPolynomial σ ℂ) (r : ℕ) : MvPolynomial σ ℂ :=
  ∑ k ∈ distanceBucket q r, (1/2 : ℂ) • cyclicAutocorrelation u k

theorem spectral_quadratic_eq_weighted_coefficients {σ : Type*}
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (u : ZMod q → MvPolynomial σ ℂ) (hu : ∀ i, (u i).IsHomogeneous 1) (k : ℕ) :
    MvPolynomial.homogeneousComponent 2 ((spectralPolynomialZMod u).coeff k) =
      ∑ r ∈ Finset.range (q/2), (pathMinorPolynomial ℂ q r).coeff k • spectralWeight u r := by
  classical
  let D := fun r => (pathMinorPolynomial ℂ q r).coeff k
  let S := (Finset.univ : Finset (ZMod q)).filter fun d => d ≠ 0
  let idx := fun d : ZMod q => shortDistance d-1
  have hchange (i : ZMod q) :
      (∑ j : ZMod q, if i ≠ j then D (idx (j-i)) • (u i*u j) else 0) =
      ∑ r : ZMod q, if r ≠ 0 then D (idx r) • (u i*u (i+r)) else 0 := by
    symm
    apply Fintype.sum_equiv (Equiv.addLeft i)
    intro r
    have he : i ≠ i+r ↔ r ≠ 0 := by
      constructor
      · intro h hr
        apply h
        simp [hr]
      · intro h he
        apply h
        exact add_left_cancel (by simpa only [add_zero] using he.symm)
    change (if r ≠ 0 then D (idx r) • (u i*u (i+r)) else 0) =
      if i ≠ i+r then D (idx (i+r-i)) • (u i*u (i+r)) else 0
    by_cases hr : r ≠ 0
    · rw [ite_eq_left hr, ite_eq_left (he.mpr hr), add_sub_cancel_left]
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr (he.mp h))]
  have hrow (r : ZMod q) :
      (∑ i : ZMod q, if r ≠ 0 then D (idx r) • (u i*u (i+r)) else 0) =
      if r ≠ 0 then D (idx r) • cyclicAutocorrelation u r else 0 := by
    by_cases hr : r ≠ 0
    · simp [hr, cyclicAutocorrelation, Finset.smul_sum]
    · simp [hr]
  have hordered :
      MvPolynomial.homogeneousComponent 2 ((spectralPolynomialZMod u).coeff k) =
      (1/2 : ℂ) • ∑ r ∈ S, D (idx r) • cyclicAutocorrelation u r := by
    rw [spectral_quadratic_eq_ordered_sum hq u hu k, Finset.sum_filter, Fintype.sum_prod_type]
    change _ • (∑ i : ZMod q, ∑ j : ZMod q, if i ≠ j then D (idx (j-i)) • (u i*u j) else 0) = _
    simp_rw [hchange]
    rw [Finset.sum_comm]
    simp_rw [hrow]
    rw [← Finset.sum_filter]
  have hmap : ∀ r ∈ S, idx r ∈ Finset.range (q/2) := by
    intro r hr
    have hp := shortDistance_pos ((Finset.mem_filter.mp hr).2)
    have hle := shortDistance_le_half r
    apply Finset.mem_range.mpr
    change shortDistance r-1 < q/2
    omega
  rw [hordered, Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hf : S.filter (fun d => idx d = r) = distanceBucket q r := by
    ext d
    simp only [S, idx, distanceBucket, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hn, he⟩
      have hp := shortDistance_pos hn
      exact ⟨hn, by omega⟩
    · intro ⟨hn, he⟩
      exact ⟨hn, by omega⟩
  rw [hf]
  unfold spectralWeight
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ∈ S.filter (fun x => idx x = r) := hf.symm ▸ hd
  have hidx : idx d = r := (Finset.mem_filter.mp hd').2
  rw [hidx, smul_comm]

private theorem shortDistance_fiber {q : ℕ} [NeZero q] {d k : ZMod q}
    (_hd : d ≠ 0) (hk : k ≠ 0) (h : shortDistance d = shortDistance k) :
    d = k ∨ d = -k := by
  have hdl := ZMod.val_lt d
  have hkl := ZMod.val_lt k
  have hv : (-k).val = q-k.val := @ZMod.val_neg_of_ne_zero q ‹NeZero q› k ⟨hk⟩
  by_cases he : d.val = k.val
  · exact Or.inl (ZMod.val_injective q he)
  · apply Or.inr
    apply ZMod.val_injective q
    unfold shortDistance at h
    omega

theorem cyclicAutocorrelation_neg {G R : Type*} [AddCommGroup G] [Fintype G] [CommSemiring R]
    (u : G → R) (d : G) : cyclicAutocorrelation u (-d) = cyclicAutocorrelation u d := by
  unfold cyclicAutocorrelation
  symm
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun i => ?_
  change u i * u (i+d) = u (i+d) * u (i+d + -d)
  rw [add_neg_cancel_right, mul_comm]

theorem spectral_nonzero_correlation_mem_span {σ : Type*} {q : ℕ} [NeZero q] (hq : 1 < q)
    (u : ZMod q → MvPolynomial σ ℂ) (hu : ∀ i, (u i).IsHomogeneous 1)
    {k : ZMod q} (hk : k ≠ 0) :
    cyclicAutocorrelation u k ∈ Submodule.span ℂ (Set.range
      (fun i : Fin (q/2) =>
        MvPolynomial.homogeneousComponent 2 ((spectralPolynomialZMod u).coeff (q-2*(i.val+1))))) := by
  let W := Submodule.span ℂ (Set.range
      (fun i : Fin (q/2) =>
        MvPolynomial.homogeneousComponent 2 ((spectralPolynomialZMod u).coeff (q-2*(i.val+1)))))
  have hrec (i : ℕ) (hi : i < q/2) :
      (∑ d ∈ Finset.range (q/2), (pathMinorPolynomial ℂ q d).coeff (q-2*(i+1)) •
        spectralWeight u d) ∈ W := by
    rw [← spectral_quadratic_eq_weighted_coefficients hq u hu]
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  let r := shortDistance k-1
  have hr : r < q/2 := by
    have hp := shortDistance_pos hk
    have hle := shortDistance_le_half k
    dsimp [r]
    omega
  have hweight : spectralWeight u r ∈ W :=
    pathMinor_recover_weight_span q (q/2) (by omega) (spectralWeight u) W hrec r hr
  have hrk : shortDistance k = r+1 := by
    have hp := shortDistance_pos hk
    dsimp [r]
    omega
  have hkmem : k ∈ distanceBucket q r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hrk⟩
  have hconst : spectralWeight u r =
      (((distanceBucket q r).card : ℂ) * (1/2 : ℂ)) • cyclicAutocorrelation u k := by
    unfold spectralWeight
    calc
      _ = ∑ _d ∈ distanceBucket q r, (1/2 : ℂ) • cyclicAutocorrelation u k := by
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hd0, he⟩ := (Finset.mem_filter.mp hd).2
        obtain rfl | rfl := shortDistance_fiber hd0 hk (he.trans hrk.symm)
        · rfl
        · rw [cyclicAutocorrelation_neg]
      _ = _ := by rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hc : (((distanceBucket q r).card : ℂ) * (1/2 : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨k,hkmem⟩)) (by norm_num)
  rw [hconst] at hweight
  exact (W.smul_mem_iff hc).mp hweight

end FaustOrigin
