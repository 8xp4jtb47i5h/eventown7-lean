module

public import Mathlib

@[expose] public section

/-!
# The Sylow 2-subgroups are not the largest even-cycle-intersecting families of `S_7`

N. Lindzey, *An Eventown Result for Permutations*, arXiv:2601.12613. A family `F ⊆ S_n` is
*even-cycle-intersecting* if `σ π⁻¹` has a cycle of even length for all distinct `σ, π ∈ F`. The
paper proves `|F| ≤ 2^(n-1)`, with equality for Sylow 2-subgroups when `n` is a power of two, and
conjectures (Conjecture `con:main`) that the Sylow 2-subgroups and their double translates are the
extremal even-cycle-intersecting families of `S_n` for all `n ≥ 2`.

In `S_7` a Sylow 2-subgroup has order 16, but there is an even-cycle-intersecting family of 32
permutations.
-/

namespace Eventown

/-- `F` is even-cycle-intersecting: for distinct `σ, π ∈ F`, `σ * π⁻¹` has a cycle of even length. -/
def EvenCycleIntersecting {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ F, ∀ π ∈ F, σ ≠ π → ∃ k ∈ (σ * π⁻¹).cycleType, Even k


/-- An even-cycle-intersecting family of 32 permutations in `S_7`. -/
theorem exists_family_32 :
    ∃ F : Finset (Equiv.Perm (Fin 7)), EvenCycleIntersecting F ∧ F.card = 32 := by
  sorry

/-- The Sylow 2-subgroups of `S_7` have order `16`. -/
theorem sylow_two_card : ∀ P : Sylow 2 (Equiv.Perm (Fin 7)), Nat.card P = 16 := by
  sorry

/-- The conjecture of arXiv:2601.12613 (Conjecture `con:main`), that the Sylow 2-subgroups and
their double translates are the extremal even-cycle-intersecting families of `S_n` for all
`n ≥ 2`, implies that no even-cycle-intersecting family is larger than a Sylow 2-subgroup. This
fails for `n = 7`. -/
theorem sylow_not_extremal :
    ¬ ∀ n ≥ 2, ∀ F : Finset (Equiv.Perm (Fin n)), EvenCycleIntersecting F →
      ∀ P : Sylow 2 (Equiv.Perm (Fin n)), F.card ≤ Nat.card P := by
  sorry

end Eventown
