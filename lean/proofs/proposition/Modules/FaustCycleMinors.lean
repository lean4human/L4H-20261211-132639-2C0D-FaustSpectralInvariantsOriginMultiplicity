import FaustCycleRotation

namespace FaustOrigin

open Polynomial Matrix

abbrev DeletedPair (q : ℕ) (i j : Fin q) := {a : Fin q // a ≠ i ∧ a ≠ j}

private theorem deletedPair_det_to_zmod {R : Type*} [CommRing R] {q : ℕ} [NeZero q]
    (hq : 1 < q) (i j : Fin q) :
    ((cycleMatrix R q).submatrix (Subtype.val : DeletedPair q i j → Fin q) Subtype.val).det =
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : RemainingVerticesZMod q (ZMod.finEquiv q i) (ZMod.finEquiv q j) → ZMod q)
      Subtype.val).det := by
  let e : DeletedPair q i j ≃ RemainingVerticesZMod q (ZMod.finEquiv q i) (ZMod.finEquiv q j) :=
    Equiv.subtypeEquiv (ZMod.finEquiv q).toEquiv fun a =>
      and_congr (not_congr (ZMod.finEquiv q).injective.eq_iff.symm)
        (not_congr (ZMod.finEquiv q).injective.eq_iff.symm)
  let B : Matrix (RemainingVerticesZMod q (ZMod.finEquiv q i) (ZMod.finEquiv q j))
      (RemainingVerticesZMod q (ZMod.finEquiv q i) (ZMod.finEquiv q j)) (Polynomial R) :=
    (cycleMatrixZMod R q).submatrix Subtype.val Subtype.val
  change _ = B.det
  rw [← Matrix.det_submatrix_equiv_self e B]
  congr 1
  apply Matrix.ext
  intro a b
  exact (finCycle_to_zmod hq a.val b.val).symm

private theorem finEquiv_preserves_value {q : ℕ} [NeZero q] (i : Fin q) :
    (ZMod.finEquiv q i).val = i.val := by
  cases q with
  | zero => exact i.elim0
  | succ _ => rfl

theorem cycleMatrix_det_delete_pair {R : Type*} [CommRing R]
    {q : ℕ} [NeZero q] (hq : 1 < q) (i j : Fin q) (hij : i ≠ j) :
    let d := (ZMod.finEquiv q j - ZMod.finEquiv q i).val
    ((cycleMatrix R q).submatrix (Subtype.val : DeletedPair q i j → Fin q) Subtype.val).det =
      pathPolynomial R (d-1) * pathPolynomial R (q-d-1) := by
  let a : ZMod q := ZMod.finEquiv q i
  let b : ZMod q := ZMod.finEquiv q j
  let d : ℕ := (b-a).val
  have hd0 : d ≠ 0 := by
    intro h
    have hz : b-a = 0 := (ZMod.val_eq_zero _).mp h
    exact hij ((ZMod.finEquiv q).injective (sub_eq_zero.mp hz).symm)
  have hdq : d < q := ZMod.val_lt _
  let t : Fin q := ⟨d, hdq⟩
  have htd : ZMod.finEquiv q t = b-a := by
    apply ZMod.val_injective q
    exact finEquiv_preserves_value t
  let e : DeletedPair q 0 t ≃ RemainingVertices q d :=
    Equiv.subtypeEquiv (Equiv.refl (Fin q)) fun x => by
      change (x ≠ 0 ∧ x ≠ t) ↔ (x.val ≠ 0 ∧ x.val ≠ d)
      have h0 : x.val = 0 ↔ x = 0 := Fin.val_eq_zero_iff
      have ht : x.val = d ↔ x = t := by
        change x.val = t.val ↔ x = t
        exact Fin.val_injective.eq_iff
      exact and_congr (not_congr h0.symm) (not_congr ht.symm)
  let B : Matrix (RemainingVertices q d) (RemainingVertices q d) (Polynomial R) :=
    (cycleMatrix R q).submatrix Subtype.val Subtype.val
  have hprincipal :
      ((cycleMatrix R q).submatrix (Subtype.val : DeletedPair q 0 t → Fin q) Subtype.val).det =
        B.det :=
    Matrix.det_submatrix_equiv_self e B
  change _ = pathPolynomial R (d-1) * pathPolynomial R (q-d-1)
  rw [deletedPair_det_to_zmod hq, zmodCycle_delete_rotate]
  rw [← htd, ← (ZMod.finEquiv q).map_zero, ← deletedPair_det_to_zmod hq, hprincipal]
  exact cycleMatrix_det_delete_zero_and (Nat.pos_of_ne_zero hd0) hdq

theorem zmodCycleMatrix_det_delete_pair {R : Type*} [CommRing R]
    {q : ℕ} [NeZero q] (hq : 1 < q) (a b : ZMod q) (hab : a ≠ b) :
    let d := (b-a).val
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : RemainingVerticesZMod q a b → ZMod q) Subtype.val).det =
      pathPolynomial R (d-1) * pathPolynomial R (q-d-1) := by
  let i := (ZMod.finEquiv q).symm a
  let j := (ZMod.finEquiv q).symm b
  have hij : i ≠ j := fun h => hab ((ZMod.finEquiv q).symm.injective h)
  have he := deletedPair_det_to_zmod (R := R) hq i j
  have ha : ZMod.finEquiv q i = a := (ZMod.finEquiv q).apply_symm_apply a
  have hb : ZMod.finEquiv q j = b := (ZMod.finEquiv q).apply_symm_apply b
  rw [ha, hb] at he
  rw [← he]
  simpa only [ha, hb] using cycleMatrix_det_delete_pair (R := R) hq i j hij

theorem zmodCycleMatrix_det_complement_pair {R : Type*} [CommRing R]
    {q : ℕ} [NeZero q] (hq : 1 < q) (a b : ZMod q) (hab : a ≠ b) :
    let d := (b-a).val
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : ({a,b}ᶜ : Finset (ZMod q)) → ZMod q) Subtype.val).det =
      pathPolynomial R (d-1) * pathPolynomial R (q-d-1) := by
  let e : ({a,b}ᶜ : Finset (ZMod q)) ≃ RemainingVerticesZMod q a b :=
    Equiv.subtypeEquiv (Equiv.refl (ZMod q)) (by simp)
  let B : Matrix (RemainingVerticesZMod q a b) (RemainingVerticesZMod q a b) (Polynomial R) :=
    (cycleMatrixZMod R q).submatrix Subtype.val Subtype.val
  change (B.submatrix e e).det = _
  exact (Matrix.det_submatrix_equiv_self e B).trans
    (zmodCycleMatrix_det_delete_pair hq a b hab)

end FaustOrigin
