module

public import Eventown7.Defs

@[expose] public section

/-! # A computable criterion for an even cycle in `S_7`

If every cycle of `g ∈ S_7` has odd length, the lengths lie in `{3, 5, 7}`, so the order of `g`
divides `105` and `g ^ 105 = 1`. Hence `g ^ 105 ≠ 1` certifies an even cycle. -/

namespace Eventown

theorem exists_even_of_pow_ne_one (g : Equiv.Perm (Fin 7)) (h : g ^ 105 ≠ 1) :
    ∃ k ∈ g.cycleType, Even k := by
  by_contra hne
  push Not at hne
  apply h
  rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
  intro k hk
  have h2 : 2 ≤ k := Equiv.Perm.two_le_of_mem_cycleType hk
  have h7 : k ≤ 7 := by
    have := Multiset.le_sum_of_mem hk
    rw [Equiv.Perm.sum_cycleType] at this
    exact this.trans ((Finset.card_le_univ _).trans (by simp))
  have hodd : ¬ Even k := hne k hk
  interval_cases k <;> first | exact absurd (by decide) hodd | decide

/-- A cheap certificate that `g ^ 105 ≠ 1`: a point `x` and an even `c ∈ {2, 4, 6}` with
`g ^ c` fixing `x` but `g ^ (105 % c)` moving it. -/
def HasEvenCert (g : Equiv.Perm (Fin 7)) : Prop :=
  ∃ x : Fin 7, ∃ c ∈ ([2, 4, 6] : List ℕ), (g ^ c) x = x ∧ (g ^ (105 % c)) x ≠ x

instance (g : Equiv.Perm (Fin 7)) : Decidable (HasEvenCert g) :=
  inferInstanceAs (Decidable (∃ _x : Fin 7, ∃ c ∈ ([2, 4, 6] : List ℕ), _))

theorem pow_mul_apply_of_pow_apply {g : Equiv.Perm (Fin 7)} {x : Fin 7} {c : ℕ}
    (hc : (g ^ c) x = x) : ∀ k, (g ^ (c * k)) x = x
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hc, pow_mul_apply_of_pow_apply hc k]

theorem pow_ne_one_of_cert (g : Equiv.Perm (Fin 7)) (h : HasEvenCert g) : g ^ 105 ≠ 1 := by
  obtain ⟨x, c, -, hc, hne⟩ := h
  intro h1
  apply hne
  have key : (g ^ 105) x = (g ^ (105 % c)) x := by
    conv_lhs => rw [← Nat.mod_add_div 105 c, pow_add, Equiv.Perm.mul_apply,
      pow_mul_apply_of_pow_apply hc]
  rw [← key, h1, Equiv.Perm.one_apply]

theorem exists_even_of_cert (g : Equiv.Perm (Fin 7)) (h : HasEvenCert g) :
    ∃ k ∈ g.cycleType, Even k :=
  exists_even_of_pow_ne_one g (pow_ne_one_of_cert g h)

end Eventown
