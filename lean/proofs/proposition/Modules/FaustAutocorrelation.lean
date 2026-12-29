import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

namespace FaustOrigin

open scoped BigOperators

noncomputable def cyclicAutocorrelation {G R : Type*} [Add G] [Fintype G] [Semiring R]
    (u : G → R) (d : G) : R :=
  ∑ i : G, u i * u (i+d)

theorem autocorrelation_transform {G R : Type*} [AddCommGroup G] [Fintype G] [CommSemiring R]
    (u : G → R) (χ : AddChar G R) :
    ∑ d : G, cyclicAutocorrelation u d * χ d =
      (∑ i : G, u i * χ (-i)) * ∑ j : G, u j * χ j := by
  simp only [cyclicAutocorrelation, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun d => ?_
  change u i * u (i + d) * χ d = (u i * χ (-i)) * (u (i+d) * χ (i+d))
  have hχ : χ (-i) * χ (i+d) = χ d := by
    rw [← χ.map_add_eq_mul, neg_add_cancel_left]
  calc
    _ = u i * u (i+d) * (χ (-i) * χ (i+d)) := by rw [hχ]
    _ = _ := by ring

theorem reflection_character_relation {G R : Type*} [AddCommGroup G] [Fintype G] [CommRing R]
    (u : G → R) (χ : AddChar G R) (c : G) (hu : ∀ i, u (c-i) = -u i) :
    ∑ i : G, u i * χ (-i) = -χ (-c) * ∑ i : G, u i * χ i := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addLeft c)) _ _ fun i => ?_
  change u i * χ (-i) = -χ (-c) * (u (c + -i) * χ (c + -i))
  rw [← sub_eq_add_neg, hu i]
  have hχ : χ (-c) * χ (c-i) = χ (-i) := by
    rw [← χ.map_add_eq_mul, sub_eq_add_neg, neg_add_cancel_left]
  calc
    _ = u i * (χ (-c) * χ (c-i)) := by rw [hχ]
    _ = _ := by ring

end FaustOrigin
