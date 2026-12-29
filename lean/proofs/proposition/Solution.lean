import Target
import FaustFrozenBridge

open FaustOrigin

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq
  let _ : NeZero q := ⟨by omega⟩
  change ∃ threshold : ℕ, ∀ exponent : ℕ, threshold ≤ exponent →
    Module.finrank ℂ
      (FaustVars q ⧸ (Ideal.span (Set.range (frozenSpectralGenerators q)) ⊔
        MvPolynomial.idealOfVars (Fin (q/2)) ℂ ^ exponent)) = 2 ^ (q/2)
  exact ⟨q/2+1, fun exponent he => frozenSpectral_finrank (by omega) exponent (Nat.lt_of_succ_le he)⟩
