module

public import Eventown7.Defs

@[expose] public section

/-! # The Sylow 2-subgroups of `S_7` have order 16 -/

namespace Eventown

theorem card_perm_fin_seven : Nat.card (Equiv.Perm (Fin 7)) = 5040 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

theorem factorization_5040_two : (5040 : ℕ).factorization 2 = 4 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have : (5040 : ℕ) = 2 ^ 4 * 315 := by norm_num
  rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem sylow_two_card' (P : Sylow 2 (Equiv.Perm (Fin 7))) : Nat.card P = 16 := by
  rw [Sylow.card_eq_multiplicity, card_perm_fin_seven, factorization_5040_two]; norm_num

end Eventown
