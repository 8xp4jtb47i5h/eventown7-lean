module

public import Eventown7.Bridge

@[expose] public section

/-!
# A 32-element even-cycle-intersecting family in `S_7`

Found by an exact maximum-clique search over the Cayley graph of `S_7` whose connection set is
the permutations with an even cycle. Each permutation is given in one-line notation together with
its inverse.
-/

namespace Eventown

/-- A permutation of `Fin 7` from a function and its inverse. -/
def mkPerm (f g : Fin 7 → Fin 7) (h₁ : ∀ x, g (f x) = x) (h₂ : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 7) :=
  ⟨f, g, h₁, h₂⟩

/-- `0123456` in one-line notation. -/
def p0 : Equiv.Perm (Fin 7) :=
  mkPerm ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)

/-- `6531402` in one-line notation. -/
def p1 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 5, 3, 1, 4, 0, 2] ![5, 3, 6, 2, 4, 1, 0] (by decide) (by decide)

/-- `6520413` in one-line notation. -/
def p2 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 5, 2, 0, 4, 1, 3] ![3, 5, 2, 6, 4, 1, 0] (by decide) (by decide)

/-- `6543120` in one-line notation. -/
def p3 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 5, 4, 3, 1, 2, 0] ![6, 4, 5, 3, 2, 1, 0] (by decide) (by decide)

/-- `6142530` in one-line notation. -/
def p4 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 1, 4, 2, 5, 3, 0] ![6, 1, 3, 5, 2, 4, 0] (by decide) (by decide)

/-- `6204531` in one-line notation. -/
def p5 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 2, 0, 4, 5, 3, 1] ![2, 6, 1, 5, 3, 4, 0] (by decide) (by decide)

/-- `6241350` in one-line notation. -/
def p6 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 2, 4, 1, 3, 5, 0] ![6, 3, 1, 4, 2, 5, 0] (by decide) (by decide)

/-- `6513420` in one-line notation. -/
def p7 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 5, 1, 3, 4, 2, 0] ![6, 2, 5, 3, 4, 1, 0] (by decide) (by decide)

/-- `2601354` in one-line notation. -/
def p8 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 6, 0, 1, 3, 5, 4] ![2, 3, 0, 4, 6, 5, 1] (by decide) (by decide)

/-- `5402631` in one-line notation. -/
def p9 : Equiv.Perm (Fin 7) :=
  mkPerm ![5, 4, 0, 2, 6, 3, 1] ![2, 6, 3, 5, 1, 0, 4] (by decide) (by decide)

/-- `6345210` in one-line notation. -/
def p10 : Equiv.Perm (Fin 7) :=
  mkPerm ![6, 3, 4, 5, 2, 1, 0] ![6, 5, 4, 1, 2, 3, 0] (by decide) (by decide)

/-- `2413560` in one-line notation. -/
def p11 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 4, 1, 3, 5, 6, 0] ![6, 2, 0, 3, 1, 4, 5] (by decide) (by decide)

/-- `4365012` in one-line notation. -/
def p12 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 3, 6, 5, 0, 1, 2] ![4, 5, 6, 1, 0, 3, 2] (by decide) (by decide)

/-- `5640213` in one-line notation. -/
def p13 : Equiv.Perm (Fin 7) :=
  mkPerm ![5, 6, 4, 0, 2, 1, 3] ![3, 5, 4, 6, 2, 0, 1] (by decide) (by decide)

/-- `4160532` in one-line notation. -/
def p14 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 1, 6, 0, 5, 3, 2] ![3, 1, 6, 5, 0, 4, 2] (by decide) (by decide)

/-- `5613240` in one-line notation. -/
def p15 : Equiv.Perm (Fin 7) :=
  mkPerm ![5, 6, 1, 3, 2, 4, 0] ![6, 2, 4, 3, 5, 0, 1] (by decide) (by decide)

/-- `4563102` in one-line notation. -/
def p16 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 5, 6, 3, 1, 0, 2] ![5, 4, 6, 3, 0, 1, 2] (by decide) (by decide)

/-- `4061352` in one-line notation. -/
def p17 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 0, 6, 1, 3, 5, 2] ![1, 3, 6, 4, 0, 5, 2] (by decide) (by decide)

/-- `4250613` in one-line notation. -/
def p18 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 2, 5, 0, 6, 1, 3] ![3, 5, 1, 6, 0, 2, 4] (by decide) (by decide)

/-- `5631204` in one-line notation. -/
def p19 : Equiv.Perm (Fin 7) :=
  mkPerm ![5, 6, 3, 1, 2, 0, 4] ![5, 3, 4, 2, 6, 0, 1] (by decide) (by decide)

/-- `2305614` in one-line notation. -/
def p20 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 3, 0, 5, 6, 1, 4] ![2, 5, 0, 1, 6, 3, 4] (by decide) (by decide)

/-- `4231605` in one-line notation. -/
def p21 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 2, 3, 1, 6, 0, 5] ![5, 3, 1, 2, 0, 6, 4] (by decide) (by decide)

/-- `0524316` in one-line notation. -/
def p22 : Equiv.Perm (Fin 7) :=
  mkPerm ![0, 5, 2, 4, 3, 1, 6] ![0, 5, 2, 4, 3, 1, 6] (by decide) (by decide)

/-- `2106534` in one-line notation. -/
def p23 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 1, 0, 6, 5, 3, 4] ![2, 1, 0, 5, 6, 4, 3] (by decide) (by decide)

/-- `4506231` in one-line notation. -/
def p24 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 5, 0, 6, 2, 3, 1] ![2, 6, 4, 5, 0, 1, 3] (by decide) (by decide)

/-- `2460513` in one-line notation. -/
def p25 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 4, 6, 0, 5, 1, 3] ![3, 5, 0, 6, 1, 4, 2] (by decide) (by decide)

/-- `4213650` in one-line notation. -/
def p26 : Equiv.Perm (Fin 7) :=
  mkPerm ![4, 2, 1, 3, 6, 5, 0] ![6, 2, 1, 3, 0, 5, 4] (by decide) (by decide)

/-- `2503164` in one-line notation. -/
def p27 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 5, 0, 3, 1, 6, 4] ![2, 4, 0, 3, 6, 1, 5] (by decide) (by decide)

/-- `0321546` in one-line notation. -/
def p28 : Equiv.Perm (Fin 7) :=
  mkPerm ![0, 3, 2, 1, 5, 4, 6] ![0, 3, 2, 1, 5, 4, 6] (by decide) (by decide)

/-- `0425136` in one-line notation. -/
def p29 : Equiv.Perm (Fin 7) :=
  mkPerm ![0, 4, 2, 5, 1, 3, 6] ![0, 4, 2, 5, 1, 3, 6] (by decide) (by decide)

/-- `2605431` in one-line notation. -/
def p30 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 6, 0, 5, 4, 3, 1] ![2, 6, 0, 5, 4, 3, 1] (by decide) (by decide)

/-- `2431506` in one-line notation. -/
def p31 : Equiv.Perm (Fin 7) :=
  mkPerm ![2, 4, 3, 1, 5, 0, 6] ![5, 3, 0, 2, 1, 4, 6] (by decide) (by decide)

/-- The family. -/
def family : Finset (Equiv.Perm (Fin 7)) :=
  ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] : List (Equiv.Perm (Fin 7))).toFinset

theorem family_card : family.card = 32 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem family_cert :
    ∀ σ ∈ family, ∀ π ∈ family, σ ≠ π → HasEvenCert (σ * π⁻¹) := by
  decide +kernel

theorem family_evenCycleIntersecting : EvenCycleIntersecting family := fun σ hσ π hπ hne =>
  exists_even_of_cert _ (family_cert σ hσ π hπ hne)

end Eventown
