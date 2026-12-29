import FaustCycleDeletion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace FaustOrigin

open Polynomial Matrix

noncomputable def cycleMatrixZMod (R : Type*) [CommRing R] (q : ℕ) :
    Matrix (ZMod q) (ZMod q) (Polynomial R) :=
  fun i j => if i = j then X else if i+1 = j ∨ j+1 = i then -1 else 0

private theorem cycleMatrixZMod_shift {R : Type*} [CommRing R]
    (q : ℕ) (s i j : ZMod q) :
    cycleMatrixZMod R q (i+s) (j+s) = cycleMatrixZMod R q i j := by
  have h0 : i+s = j+s ↔ i = j := add_right_cancel_iff
  have h1 : i+s+1 = j+s ↔ i+1 = j := by
    rw [add_right_comm i s 1, add_right_cancel_iff]
  have h2 : j+s+1 = i+s ↔ j+1 = i := by
    rw [add_right_comm j s 1, add_right_cancel_iff]
  simp only [cycleMatrixZMod, h0, h1, h2]

theorem finCycle_to_zmod {R : Type*} [CommRing R] {q : ℕ} [NeZero q] (hq : 1 < q)
    (i j : Fin q) :
    cycleMatrixZMod R q (ZMod.finEquiv q i) (ZMod.finEquiv q j) = cycleMatrix R q i j := by
  have hv (r : Fin q) : (ZMod.finEquiv q r).val = r.val := by
    cases q with
    | zero => exact r.elim0
    | succ _ => rfl
  have h0 : ZMod.finEquiv q i = ZMod.finEquiv q j ↔ i.val = j.val := by
    calc
      _ ↔ (ZMod.finEquiv q i).val = (ZMod.finEquiv q j).val :=
        (ZMod.val_injective q).eq_iff.symm
      _ ↔ _ := by rw [hv, hv]
  have h1 (a b : Fin q) : ZMod.finEquiv q a + 1 = ZMod.finEquiv q b ↔
      (a.val+1)%q = b.val := by
    calc
      _ ↔ (ZMod.finEquiv q a + 1).val = (ZMod.finEquiv q b).val :=
        (ZMod.val_injective q).eq_iff.symm
      _ ↔ _ := by rw [ZMod.val_add, hv, hv, ZMod.val_one'' (by omega : q ≠ 1)]
  simp only [cycleMatrixZMod, cycleMatrix, h0, h1]

abbrev RemainingVerticesZMod (q : ℕ) (a b : ZMod q) := {i : ZMod q // i ≠ a ∧ i ≠ b}

private def rotateDeletedVertices {q : ℕ} (a b : ZMod q) :
    RemainingVerticesZMod q 0 (b-a) ≃ RemainingVerticesZMod q a b :=
  Equiv.subtypeEquiv (Equiv.addRight a) fun i => by
    change (i ≠ 0 ∧ i ≠ b-a) ↔ (i+a ≠ a ∧ i+a ≠ b)
    have h0 : i+a = a ↔ i = 0 := by simpa only [zero_add] using
      (add_right_cancel_iff : i+a = 0+a ↔ i=0)
    exact and_congr (not_congr h0.symm) (not_congr eq_sub_iff_add_eq)

theorem zmodCycle_delete_rotate {R : Type*} [CommRing R] {q : ℕ} [NeZero q] (a b : ZMod q) :
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : RemainingVerticesZMod q a b → ZMod q) Subtype.val).det =
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : RemainingVerticesZMod q 0 (b-a) → ZMod q) Subtype.val).det := by
  let e := rotateDeletedVertices a b
  let B : Matrix (RemainingVerticesZMod q a b) (RemainingVerticesZMod q a b) (Polynomial R) :=
    (cycleMatrixZMod R q).submatrix Subtype.val Subtype.val
  rw [← Matrix.det_submatrix_equiv_self e B]
  congr 1
  apply Matrix.ext
  intro i j
  exact cycleMatrixZMod_shift q a i.val j.val

theorem zmodCycle_det_complement_singleton {R : Type*} [CommRing R]
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : ({a}ᶜ : Finset (ZMod q)) → ZMod q) Subtype.val).det =
    ((cycleMatrixZMod R q).submatrix
      (Subtype.val : ({(0 : ZMod q)}ᶜ : Finset (ZMod q)) → ZMod q) Subtype.val).det := by
  let e : ({(0 : ZMod q)}ᶜ : Finset (ZMod q)) ≃ ({a}ᶜ : Finset (ZMod q)) :=
    Equiv.subtypeEquiv (Equiv.addRight a) fun i => by
      simp only [Finset.mem_compl, Finset.mem_singleton]
      change i ≠ 0 ↔ i+a ≠ a
      have h : i+a = a ↔ i=0 := by simpa only [zero_add] using
        (add_right_cancel_iff : i+a = 0+a ↔ i=0)
      exact not_congr h.symm
  let B : Matrix ({a}ᶜ : Finset (ZMod q)) ({a}ᶜ : Finset (ZMod q)) (Polynomial R) :=
    (cycleMatrixZMod R q).submatrix Subtype.val Subtype.val
  rw [← Matrix.det_submatrix_equiv_self e B]
  congr 1
  apply Matrix.ext
  intro i j
  exact cycleMatrixZMod_shift q a i.val j.val

theorem cycleMatrixZMod_reflect {R : Type*} [CommRing R] {q : ℕ} (c i j : ZMod q) :
    cycleMatrixZMod R q (c-i) (c-j) = cycleMatrixZMod R q i j := by
  have h0 : c-i = c-j ↔ i = j := sub_right_inj
  have h1 : c-i+1 = c-j ↔ j+1 = i := by
    constructor <;> intro h <;> linear_combination h
  have h2 : c-j+1 = c-i ↔ i+1 = j := by
    constructor <;> intro h <;> linear_combination h
  simp only [cycleMatrixZMod, h0, h1, h2, or_comm]

end FaustOrigin
