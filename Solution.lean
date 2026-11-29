module

public import Eventown7

@[expose] public section

/-! # Proved solution

The statements of `Challenge.lean`, proved from the explicit family in `Eventown7/Witness.lean`. -/

namespace Eventown

/-- An even-cycle-intersecting family of 32 permutations in `S_7`. -/
theorem exists_family_32 :
    ∃ F : Finset (Equiv.Perm (Fin 7)), EvenCycleIntersecting F ∧ F.card = 32 :=
  ⟨family, family_evenCycleIntersecting, family_card⟩

/-- The Sylow 2-subgroups of `S_7` have order `16`. -/
theorem sylow_two_card : ∀ P : Sylow 2 (Equiv.Perm (Fin 7)), Nat.card P = 16 :=
  sylow_two_card'

/-- The conjecture of arXiv:2601.12613 (Conjecture `con:main`), that the Sylow 2-subgroups and
their double translates are the extremal even-cycle-intersecting families of `S_n` for all
`n ≥ 2`, implies that no even-cycle-intersecting family is larger than a Sylow 2-subgroup. This
fails for `n = 7`. -/
theorem sylow_not_extremal :
    ¬ ∀ n ≥ 2, ∀ F : Finset (Equiv.Perm (Fin n)), EvenCycleIntersecting F →
      ∀ P : Sylow 2 (Equiv.Perm (Fin n)), F.card ≤ Nat.card P := by
  intro h
  have := h 7 (by norm_num) family family_evenCycleIntersecting default
  rw [family_card, sylow_two_card' default] at this
  norm_num at this

end Eventown
