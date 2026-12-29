import FaustPathDeterminant
import Mathlib.LinearAlgebra.Matrix.Block

namespace FaustOrigin

open Polynomial Matrix

noncomputable def cycleMatrix (R : Type*) [CommRing R] (q : ℕ) :
    Matrix (Fin q) (Fin q) (Polynomial R) :=
  fun i j => if i.val = j.val then X
    else if (i.val + 1) % q = j.val ∨ (j.val + 1) % q = i.val then -1 else 0

abbrev RemainingVertices (q d : ℕ) := {i : Fin q // i.val ≠ 0 ∧ i.val ≠ d}

private def deletionEquiv {q d : ℕ} (hd : 0 < d) (hq : d < q) :
    Fin (d-1) ⊕ Fin (q-d-1) ≃ RemainingVertices q d where
  toFun
    | Sum.inl i => ⟨⟨i.val+1, by have := i.isLt; omega⟩, by
        have hi := i.isLt
        change i.val+1 ≠ 0 ∧ i.val+1 ≠ d
        omega⟩
    | Sum.inr j => ⟨⟨d+j.val+1, by have := j.isLt; omega⟩, by
        change d+j.val+1 ≠ 0 ∧ d+j.val+1 ≠ d
        omega⟩
  invFun i := if h : i.val.val < d then
      Sum.inl ⟨i.val.val-1, by
        have hi := i.prop.1
        change i.val.val-1 < d-1
        omega⟩
    else Sum.inr ⟨i.val.val-d-1, by
      have hi : i.val.val < q := i.val.isLt
      have hne : i.val.val ≠ d := i.prop.2
      have hlo : d ≤ i.val.val := Nat.le_of_not_gt h
      change i.val.val-d-1 < q-d-1
      omega⟩
  left_inv := by
    intro i
    cases i with
    | inl i =>
      have h : i.val+1 < d := by have := i.isLt; omega
      simp [h]
    | inr j =>
      have h : ¬ d+j.val+1 < d := by omega
      simp [h, Fin.ext_iff]
      omega
  right_inv := by
    intro i
    have hi0 := i.prop.1
    have hid := i.prop.2
    by_cases h : i.val.val < d
    · simp only [dite_eq_left h]
      apply Subtype.ext
      apply Fin.ext
      change i.val.val-1+1 = i.val.val
      omega
    · simp only [dite_eq_right h]
      apply Subtype.ext
      apply Fin.ext
      change d+(i.val.val-d-1)+1 = i.val.val
      omega

private theorem cycle_eq_path_off_zero {R : Type*} [CommRing R] {q : ℕ}
    (i j : Fin q) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    cycleMatrix R q i j = pathMatrix R q i j := by
  have adjacency (x y : Fin q) (hy : y.val ≠ 0) : (x.val+1)%q = y.val ↔ x.val+1 = y.val := by
    by_cases h : x.val+1<q
    · rw [Nat.mod_eq_of_lt h]
    · have he : x.val+1 = q := by have := x.isLt; omega
      rw [he, Nat.mod_self]
      exact iff_of_false (Ne.symm hy) (by have := y.isLt; omega)
  change (if i.val = j.val then X else
    if (i.val+1)%q = j.val ∨ (j.val+1)%q = i.val then -1 else 0) =
    (if i.val = j.val then X else
      if i.val+1 = j.val ∨ j.val+1 = i.val then -1 else 0)
  have he := or_congr (adjacency i j hj) (adjacency j i hi)
  by_cases h : i.val = j.val
  · simp only [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h' : i.val+1 = j.val ∨ j.val+1 = i.val
    · rw [ite_eq_left (he.mpr h'), ite_eq_left h']
    · rw [ite_eq_right (fun hp => h' (he.mp hp)), ite_eq_right h']

theorem cycleMatrix_det_delete_zero_and {R : Type*} [CommRing R]
    {q d : ℕ} (hd : 0 < d) (hq : d < q) :
    ((cycleMatrix R q).submatrix (Subtype.val : RemainingVertices q d → Fin q)
      Subtype.val).det = pathPolynomial R (d-1) * pathPolynomial R (q-d-1) := by
  let e := deletionEquiv hd hq
  let B : Matrix (RemainingVertices q d) (RemainingVertices q d) (Polynomial R) :=
    (cycleMatrix R q).submatrix Subtype.val Subtype.val
  have hB : B.submatrix e e = Matrix.fromBlocks
      (pathMatrix R (d-1)) 0 0 (pathMatrix R (q-d-1)) := by
    apply Matrix.ext
    intro i j
    change cycleMatrix R q (e i).val (e j).val = _
    rw [cycle_eq_path_off_zero _ _ (e i).prop.1 (e j).prop.1]
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [e, deletionEquiv, pathMatrix]
      | inr j =>
        have hi := i.isLt
        change (if i.val+1 = d+j.val+1 then X else
          if i.val+1+1 = d+j.val+1 ∨ d+j.val+1+1 = i.val+1 then -1 else 0) = 0
        split
        · omega
        · split
          · omega
          · rfl
    | inr i =>
      cases j with
      | inl j =>
        have hj := j.isLt
        change (if d+i.val+1 = j.val+1 then X else
          if d+i.val+1+1 = j.val+1 ∨ j.val+1+1 = d+i.val+1 then -1 else 0) = 0
        split
        · omega
        · split
          · omega
          · rfl
      | inr j =>
        have heq : d+i.val+1 = d+j.val+1 ↔ i.val = j.val := by omega
        have ha : d+i.val+1+1 = d+j.val+1 ↔ i.val+1 = j.val := by omega
        have hb : d+j.val+1+1 = d+i.val+1 ↔ j.val+1 = i.val := by omega
        change (if d+i.val+1 = d+j.val+1 then X else
          if d+i.val+1+1 = d+j.val+1 ∨ d+j.val+1+1 = d+i.val+1 then -1 else 0) =
          pathMatrix R (q-d-1) i j
        simp only [heq, ha, hb, pathMatrix]
  change B.det = _
  calc
    B.det = (B.submatrix e e).det := (Matrix.det_submatrix_equiv_self e B).symm
    _ = (Matrix.fromBlocks (pathMatrix R (d-1)) 0 0 (pathMatrix R (q-d-1))).det :=
      congrArg Matrix.det hB
    _ = (pathMatrix R (d-1)).det * (pathMatrix R (q-d-1)).det :=
      Matrix.det_fromBlocks_zero₂₁ _ _ _
    _ = _ := by rw [pathMatrix_det, pathMatrix_det]

end FaustOrigin
