import FaustQuadraticFourierSpan
import FaustSpectralLowDegrees
import FaustLinearSubstitutionIdeal

namespace FaustOrigin

open Matrix

abbrev FaustVars (q : ℕ) := MvPolynomial (Fin (q/2)) ℂ

noncomputable def frozenPotential (q : ℕ) (i : Fin q) : FaustVars q :=
  if h : i.val < q/2 then
    MvPolynomial.X ⟨i.val, h⟩
  else if hRev : q-1-i.val < q/2 then
    -MvPolynomial.X ⟨q-1-i.val, hRev⟩
  else 0

noncomputable def frozenShiftedMatrix (q : ℕ) (values : Fin q → FaustVars q) :
    Matrix (Fin q) (Fin q) (Polynomial (FaustVars q)) :=
  fun i j => if i = j then Polynomial.C (values i) - Polynomial.X
    else if (i.val+1)%q = j.val ∨ (j.val+1)%q = i.val then 1 else 0

noncomputable def frozenCharacteristic (q : ℕ) (values : Fin q → FaustVars q) :
    Polynomial (FaustVars q) :=
  (frozenShiftedMatrix q values).det

noncomputable def frozenSpectralGenerators (q : ℕ) (i : Fin (q/2)) : FaustVars q :=
  (-1)^(q+(i.val+1)) *
    (frozenCharacteristic q (frozenPotential q) - frozenCharacteristic q 0).coeff
      (q-2*(i.val+1))

private theorem formalPotential_eq_frozen {q : ℕ} [NeZero q] (i : Fin q) :
    formalCyclePotential q (ZMod.finEquiv q i) = frozenPotential q i := by
  apply MvPolynomial.funext
  intro x
  rw [formalCyclePotential_eval]
  change antisymmetricPotential x ((ZMod.finEquiv q).symm (ZMod.finEquiv q i)) =
    MvPolynomial.eval x (frozenPotential q i)
  rw [RingEquiv.symm_apply_apply]
  have hr : i.rev.val = q-1-i.val := by rw [Fin.val_rev]; omega
  by_cases h : i.val < q/2
  · simp [antisymmetricPotential, frozenPotential, h]
  · by_cases h' : q-1-i.val < q/2
    · simp [antisymmetricPotential, frozenPotential, h, h', hr, -Fin.val_rev]
    · simp [antisymmetricPotential, frozenPotential, h, h', hr, -Fin.val_rev]

private theorem frozenCharacteristic_bridge {q : ℕ} [NeZero q] (hq : 1 < q)
    (u : ZMod q → FaustVars q) (values : Fin q → FaustVars q)
    (he : ∀ i, values i = u (ZMod.finEquiv q i)) :
    frozenCharacteristic q values = (-1 : Polynomial (FaustVars q)) ^ q *
      spectralPolynomialZMod (fun i => -u i) := by
  let f := (ZMod.finEquiv q).toEquiv
  let A : Matrix (ZMod q) (ZMod q) (Polynomial (FaustVars q)) :=
    (cycleMatrixZMod ℂ q).map (Polynomial.map MvPolynomial.C) +
      Matrix.diagonal (fun i => Polynomial.C (-u i))
  have hm : frozenShiftedMatrix q values = -A.submatrix f f := by
    apply Matrix.ext
    intro i j
    rw [Matrix.neg_apply]
    have hentry : A.submatrix f f i j =
        (cycleMatrixZMod ℂ q (f i) (f j)).map (MvPolynomial.C : ℂ →+* FaustVars q) +
          Matrix.diagonal (fun i : ZMod q => Polynomial.C (-u i)) (f i) (f j) := rfl
    have hbase : cycleMatrixZMod ℂ q (f i) (f j) = cycleMatrix ℂ q i j :=
      finCycle_to_zmod hq i j
    rw [hentry, hbase]
    by_cases hij : i = j
    · subst j
      simp [frozenShiftedMatrix, cycleMatrix, he, f, sub_eq_add_neg, add_comm]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hfij : f i ≠ f j := fun h => hij (f.injective h)
      by_cases hadj : (i.val+1)%q = j.val ∨ (j.val+1)%q = i.val
      · simp [frozenShiftedMatrix, cycleMatrix, hij, hv, hfij, hadj, Matrix.diagonal_apply_ne]
      · simp [frozenShiftedMatrix, cycleMatrix, hij, hv, hfij, hadj, Matrix.diagonal_apply_ne]
  unfold frozenCharacteristic
  rw [hm, Matrix.det_neg, Matrix.det_submatrix_equiv_self, Fintype.card_fin]
  rfl

noncomputable def spectralGeneratorUnscaled (q : ℕ) [NeZero q] (i : Fin (q/2)) : FaustVars q :=
  spectralDifferenceCoeff (formalCyclePotential q) (q-2*(i.val+1))

theorem frozenGenerators_bridge {q : ℕ} [NeZero q] (hq : 1 < q) (i : Fin (q/2)) :
    frozenSpectralGenerators q i = (-1)^(q+(i.val+1)+q) * spectralGeneratorUnscaled q i := by
  have hp := frozenCharacteristic_bridge hq (formalCyclePotential q)
    (frozenPotential q) (fun j => (formalPotential_eq_frozen j).symm)
  have hz := frozenCharacteristic_bridge hq (0 : ZMod q → FaustVars q) 0 (fun _ => rfl)
  have hn := spectralPolynomialZMod_neg_of_reflection (formalCyclePotential q) (-1)
    (formalCyclePotential_reflection hq)
  have hz0 : (fun j : ZMod q => -(0 : ZMod q → FaustVars q) j) = 0 := by
    funext j
    simp
  rw [hn] at hp
  rw [hz0] at hz
  unfold frozenSpectralGenerators spectralGeneratorUnscaled spectralDifferenceCoeff
  rw [hp, hz, ← mul_sub]
  have hc : (-1 : Polynomial (FaustVars q))^q = Polynomial.C ((-1 : FaustVars q)^q) := by
    simp
  rw [hc, Polynomial.coeff_C_mul]
  simp only [pow_add, mul_assoc]

theorem frozenSpectralIdeal_bridge {q : ℕ} [NeZero q] (hq : 1 < q) :
    Ideal.span (Set.range (frozenSpectralGenerators q)) =
      Ideal.span (Set.range (spectralGeneratorUnscaled q)) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    rw [frozenGenerators_bridge hq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    let s : FaustVars q := (-1)^(q+(i.val+1)+q)
    have hs : s*s = 1 := by
      dsimp [s]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    let I : Ideal (FaustVars q) := Ideal.span (Set.range (frozenSpectralGenerators q))
    have hgf : frozenSpectralGenerators q i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    have hm : s * frozenSpectralGenerators q i ∈ I := I.mul_mem_left s hgf
    rw [frozenGenerators_bridge hq] at hm
    change s * (s * spectralGeneratorUnscaled q i) ∈ I at hm
    rwa [← mul_assoc, hs, one_mul] at hm

theorem frozenSpectral_finrank {q : ℕ} [NeZero q] (hq : 1 < q)
    (e : ℕ) (he : q/2 < e) :
    Module.finrank ℂ (FaustVars q ⧸
      (Ideal.span (Set.range (frozenSpectralGenerators q)) ⊔ MvPolynomial.idealOfVars (Fin (q/2)) ℂ ^ e)) =
      2 ^ (q/2) := by
  rw [frozenSpectralIdeal_bridge hq]
  have hs (i : Fin (q/2)) :
      linearCoordinatePolynomial (positiveFourierEquiv q hq).toLinearMap i ^ 2 ∈
        Submodule.span ℂ (Set.range (fun j =>
          MvPolynomial.homogeneousComponent 2 (spectralGeneratorUnscaled q j))) := by
    simpa only [spectralGeneratorUnscaled, spectralDifferenceCoeff_quadratic] using
      spectral_contains_fourier_squares hq i
  have hu (i : Fin (q/2)) : spectralGeneratorUnscaled q i ∈ MvPolynomial.idealOfVars (Fin (q/2)) ℂ ^ 2 :=
    spectralDifferenceCoeff_mem_square (formalCyclePotential q)
      formalCyclePotential_homogeneous (formalCyclePotential_sum_zero hq) _
  simpa using linearSquaresSpan_finrank (positiveFourierEquiv q hq) (spectralGeneratorUnscaled q)
    e (by simpa using he) hu hs

end FaustOrigin
