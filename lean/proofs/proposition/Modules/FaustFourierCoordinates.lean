import FaustAntisymmetricPotential

namespace FaustOrigin

private theorem finEquiv_val {q : ℕ} [NeZero q] (i : Fin q) :
    (ZMod.finEquiv q i).val = i.val := by
  cases q with
  | zero => exact i.elim0
  | succ q => rfl

private theorem finEquiv_rev {q : ℕ} [NeZero q] (hq : 1 < q) (i : Fin q) :
    ZMod.finEquiv q i.rev = -(1 : ZMod q) - ZMod.finEquiv q i := by
  have hzero : ZMod.finEquiv q i.rev + ZMod.finEquiv q i + 1 = 0 := by
    apply (ZMod.val_eq_zero _).mp
    have hsum : i.rev.val + i.val = q-1 := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    rw [ZMod.val_add, ZMod.val_add, finEquiv_val, finEquiv_val, hsum,
      Nat.mod_eq_of_lt (by omega : q-1 < q), ZMod.val_one'' (by omega : q ≠ 1)]
    rw [show q-1+1 = q by omega, Nat.mod_self]
  apply eq_sub_iff_add_eq.mpr
  apply eq_neg_iff_add_eq_zero.mpr
  exact hzero

noncomputable def potentialOnZMod (q : ℕ) [NeZero q] :
    (Fin (q/2) → ℂ) →ₗ[ℂ] (ZMod q → ℂ) where
  toFun u r := antisymmetricPotential u ((ZMod.finEquiv q).symm r)
  map_add' u v := by
    funext r
    exact congrFun ((antisymmetricPotentialLinear q).map_add u v) _
  map_smul' c u := by
    funext r
    exact congrFun ((antisymmetricPotentialLinear q).map_smul c u) _

theorem potentialOnZMod_reflection {q : ℕ} [NeZero q] (hq : 1 < q)
    (u : Fin (q/2) → ℂ) (r : ZMod q) :
    potentialOnZMod q u (-1-r) = -potentialOnZMod q u r := by
  have he : (ZMod.finEquiv q).symm (-1-r) = ((ZMod.finEquiv q).symm r).rev := by
    apply (ZMod.finEquiv q).injective
    rw [RingEquiv.apply_symm_apply, finEquiv_rev hq, RingEquiv.apply_symm_apply]
  change antisymmetricPotential u ((ZMod.finEquiv q).symm (-1-r)) =
    -antisymmetricPotential u ((ZMod.finEquiv q).symm r)
  rw [he, antisymmetricPotential_rev]

private theorem potentialOnZMod_injective (q : ℕ) [NeZero q] :
    Function.Injective (potentialOnZMod q) := by
  intro u v huv
  apply antisymmetricPotential_injective q
  funext i
  have h := congrFun huv (ZMod.finEquiv q i)
  change antisymmetricPotential u ((ZMod.finEquiv q).symm (ZMod.finEquiv q i)) =
    antisymmetricPotential v ((ZMod.finEquiv q).symm (ZMod.finEquiv q i)) at h
  simpa only [RingEquiv.symm_apply_apply] using h

noncomputable def positiveFourierModes (q : ℕ) [NeZero q] :
    (Fin (q/2) → ℂ) →ₗ[ℂ] (Fin (q/2) → ℂ) where
  toFun u i := ZMod.dft (potentialOnZMod q u) (↑(i.val+1) : ZMod q)
  map_add' u v := by
    funext i
    change ZMod.dft (potentialOnZMod q (u+v)) (↑(i.val+1) : ZMod q) = _
    rw [map_add, map_add]
    rfl
  map_smul' c u := by
    funext i
    change ZMod.dft (potentialOnZMod q (c • u)) (↑(i.val+1) : ZMod q) = _
    rw [map_smul, map_smul]
    rfl

theorem positiveFourierModes_injective (q : ℕ) [NeZero q] (hq : 1 < q) :
    Function.Injective (positiveFourierModes q) := by
  apply (injective_iff_map_eq_zero (positiveFourierModes q)).mpr
  intro u hu
  apply potentialOnZMod_injective q
  rw [map_zero]
  apply antisymmetric_dft_positive_injective (potentialOnZMod q u) (-1)
    (potentialOnZMod_reflection hq u)
  intro r hr0 hr
  let i : Fin (q/2) := ⟨r.val-1, by omega⟩
  have hi : (↑(i.val+1) : ZMod q) = r := by
    apply ZMod.val_injective q
    have hi' : i.val+1 = r.val := by dsimp [i]; omega
    rw [hi', ZMod.val_natCast_of_lt (ZMod.val_lt r)]
  have hv := congrFun hu i
  change ZMod.dft (potentialOnZMod q u) (↑(i.val+1) : ZMod q) = 0 at hv
  rwa [hi] at hv

noncomputable def positiveFourierEquiv (q : ℕ) [NeZero q] (hq : 1 < q) :
    (Fin (q/2) → ℂ) ≃ₗ[ℂ] (Fin (q/2) → ℂ) :=
  LinearEquiv.ofBijective (positiveFourierModes q)
    ⟨positiveFourierModes_injective q hq,
      LinearMap.injective_iff_surjective.mp (positiveFourierModes_injective q hq)⟩

end FaustOrigin
