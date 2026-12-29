import FaustFourierModes
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace FaustOrigin

noncomputable def antisymmetricPotential {q : ℕ} (u : Fin (q/2) → ℂ) (i : Fin q) : ℂ :=
  if hi : i.val < q/2 then u ⟨i.val, hi⟩
  else if hr : i.rev.val < q/2 then -u ⟨i.rev.val, hr⟩
  else 0

theorem antisymmetricPotential_rev {q : ℕ} (u : Fin (q/2) → ℂ) (i : Fin q) :
    antisymmetricPotential u i.rev = -antisymmetricPotential u i := by
  have hival := i.isLt
  have hrval := Fin.val_rev i
  by_cases h₁ : i.val < q/2
  · have h₂ : ¬ i.rev.val < q/2 := by omega
    simp [antisymmetricPotential, h₁, h₂, -Fin.val_rev]
  · by_cases h₂ : i.rev.val < q/2
    · simp [antisymmetricPotential, h₁, h₂, -Fin.val_rev]
    · simp [antisymmetricPotential, h₁, h₂, -Fin.val_rev]

noncomputable def antisymmetricPotentialLinear (q : ℕ) :
    (Fin (q/2) → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun := antisymmetricPotential
  map_add' u v := by
    funext i
    by_cases h : i.val < q/2
    · simp [antisymmetricPotential, h]
    · by_cases hr : i.rev.val < q/2
      · simp [antisymmetricPotential, h, hr, -Fin.val_rev, Pi.add_apply, add_comm]
      · simp [antisymmetricPotential, h, hr, -Fin.val_rev]
  map_smul' c u := by
    funext i
    by_cases h : i.val < q/2
    · simp [antisymmetricPotential, h]
    · by_cases hr : i.rev.val < q/2
      · simp [antisymmetricPotential, h, hr, -Fin.val_rev, Pi.smul_apply]
      · simp [antisymmetricPotential, h, hr, -Fin.val_rev]

theorem antisymmetricPotential_injective (q : ℕ) :
    Function.Injective (antisymmetricPotential (q := q)) := by
  intro u v h
  funext i
  have hiq : i.val < q := lt_of_lt_of_le i.isLt (Nat.div_le_self _ _)
  have hval := congrFun h (⟨i.val, hiq⟩ : Fin q)
  simpa [antisymmetricPotential, i.isLt] using hval

end FaustOrigin
