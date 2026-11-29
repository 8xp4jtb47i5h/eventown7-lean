module

public import Mathlib

@[expose] public section

/-!
# Even-cycle-intersecting families of permutations: definitions

From N. Lindzey, *An Eventown Result for Permutations*, arXiv:2601.12613: a family
`F ⊆ S_n` is *even-cycle-intersecting* if `σ π⁻¹` has a cycle of even length for all distinct
`σ, π ∈ F`. Cycle lengths are read off Mathlib's `Equiv.Perm.cycleType` (the multiset of lengths of
the non-trivial cycles; fixed points are cycles of length one, which is odd).
-/

namespace Eventown

/-- `F` is even-cycle-intersecting: for distinct `σ, π ∈ F`, `σ * π⁻¹` has a cycle of even length. -/
def EvenCycleIntersecting {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ F, ∀ π ∈ F, σ ≠ π → ∃ k ∈ (σ * π⁻¹).cycleType, Even k

end Eventown
