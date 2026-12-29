import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

namespace FaustOrigin

open scoped BigOperators

theorem sum_ordered_distinct_eq_double_unordered {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid A] (f : Finset ι → A) :
    ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2), f {p.1,p.2} =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard 2, 2 • f s := by
  let S := (Finset.univ : Finset (ι × ι)).filter fun p => p.1 ≠ p.2
  let U := (Finset.univ : Finset ι).powersetCard 2
  let pair (p : ι × ι) : Finset ι := {p.1,p.2}
  have hmap : ∀ p ∈ S, pair p ∈ U := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    simp [U, pair, Finset.mem_powersetCard, Finset.card_pair hne]
  have hc (s : Finset ι) (hs : s ∈ U) : (S.filter fun p => pair p = s).card = 2 := by
    have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have hpair : S.filter (fun p => pair p = {a,b}) = {(a,b),(b,a)} := by
      ext p
      rcases p with ⟨i,j⟩
      constructor
      · intro hp
        obtain ⟨hij, he⟩ := Finset.mem_filter.mp hp
        have hn : i ≠ j := (Finset.mem_filter.mp hij).2
        have hi : i = a ∨ i = b := by
          have hm : i ∈ pair (i,j) := by simp [pair]
          rw [he] at hm
          simpa using hm
        have hj : j = a ∨ j = b := by
          have hm : j ∈ pair (i,j) := by simp [pair]
          rw [he] at hm
          simpa using hm
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact (hn rfl).elim
        · simp
        · simp
        · exact (hn rfl).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · simp [S, pair, hab]
        · simp [S, pair, Ne.symm hab, Finset.pair_comm]
    rw [hpair, Finset.card_pair]
    exact fun h => hab (congrArg Prod.fst h)
  change (∑ p ∈ S, f (pair p)) = ∑ s ∈ U, 2 • f s
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 (p : ι × ι) (hp : p ∈ S.filter fun p => pair p = s) :
      f (pair p) = f s := congrArg f (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl hs0, Finset.sum_const, hc s hs]

end FaustOrigin
