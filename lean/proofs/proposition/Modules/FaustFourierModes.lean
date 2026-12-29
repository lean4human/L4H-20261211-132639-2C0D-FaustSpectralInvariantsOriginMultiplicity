import FaustAutocorrelation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.LinearCombination

namespace FaustOrigin

open scoped BigOperators

private def negFrequencyHom {q : ℕ} (r : ZMod q) : ZMod q →+ ZMod q where
  toFun i := -(i*r)
  map_zero' := by simp
  map_add' i j := by simp [add_mul, add_comm]

theorem dft_reflection_relation {q : ℕ} [NeZero q] (u : ZMod q → ℂ) (c : ZMod q)
    (hu : ∀ i, u (c-i) = -u i) (r : ZMod q) :
    ZMod.dft u (-r) = -ZMod.stdAddChar ((-c)*(-r)) * ZMod.dft u r := by
  let χ := ZMod.stdAddChar.compAddMonoidHom (negFrequencyHom r)
  have h := reflection_character_relation u χ c hu
  simp only [χ, AddChar.compAddMonoidHom_apply, negFrequencyHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, ZMod.dft_apply, smul_eq_mul, mul_neg, neg_mul, neg_neg] at h ⊢
  convert h using 1 <;> simp [mul_comm]

theorem antisymmetric_dft_positive_injective {q : ℕ} [NeZero q]
    (u : ZMod q → ℂ) (c : ZMod q) (hu : ∀ i, u (c-i) = -u i)
    (hpositive : ∀ r : ZMod q, 0 < r.val → r.val ≤ q / 2 → ZMod.dft u r = 0) :
    u = 0 := by
  apply ZMod.dft.injective
  rw [map_zero]
  funext r
  change ZMod.dft u r = 0
  by_cases hr : r = 0
  · subst r
    have h := dft_reflection_relation u c hu 0
    simp only [neg_zero, mul_zero, AddChar.map_zero_eq_one, neg_one_mul] at h
    linear_combination h / 2
  · have hval : 0 < r.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero r).not.mpr hr)
    by_cases hle : r.val ≤ q / 2
    · exact hpositive r hval hle
    · have hn : -r ≠ 0 := neg_ne_zero.mpr hr
      have hnegpos : 0 < (-r).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero (-r)).not.mpr hn)
      have hnegle : (-r).val ≤ q / 2 := by
        rw [@ZMod.val_neg_of_ne_zero q ‹NeZero q› r ⟨hr⟩]
        omega
      have h := dft_reflection_relation u c hu (-r)
      simpa only [neg_neg, hpositive (-r) hnegpos hnegle, mul_zero] using h

end FaustOrigin
