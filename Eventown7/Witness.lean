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

/-- The family as a list. -/
def familyList : List (Equiv.Perm (Fin 7)) :=
  [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]

/-- The family. -/
def family : Finset (Equiv.Perm (Fin 7)) :=
  familyList.toFinset

theorem family_card : family.card = 32 := by
  decide +kernel

/-! ### One certificate per ordered pair of distinct members -/

theorem c0_1 : HasEvenCert (p0 * p1⁻¹) := by decide +kernel
theorem c0_2 : HasEvenCert (p0 * p2⁻¹) := by decide +kernel
theorem c0_3 : HasEvenCert (p0 * p3⁻¹) := by decide +kernel
theorem c0_4 : HasEvenCert (p0 * p4⁻¹) := by decide +kernel
theorem c0_5 : HasEvenCert (p0 * p5⁻¹) := by decide +kernel
theorem c0_6 : HasEvenCert (p0 * p6⁻¹) := by decide +kernel
theorem c0_7 : HasEvenCert (p0 * p7⁻¹) := by decide +kernel
theorem c0_8 : HasEvenCert (p0 * p8⁻¹) := by decide +kernel
theorem c0_9 : HasEvenCert (p0 * p9⁻¹) := by decide +kernel
theorem c0_10 : HasEvenCert (p0 * p10⁻¹) := by decide +kernel
theorem c0_11 : HasEvenCert (p0 * p11⁻¹) := by decide +kernel
theorem c0_12 : HasEvenCert (p0 * p12⁻¹) := by decide +kernel
theorem c0_13 : HasEvenCert (p0 * p13⁻¹) := by decide +kernel
theorem c0_14 : HasEvenCert (p0 * p14⁻¹) := by decide +kernel
theorem c0_15 : HasEvenCert (p0 * p15⁻¹) := by decide +kernel
theorem c0_16 : HasEvenCert (p0 * p16⁻¹) := by decide +kernel
theorem c0_17 : HasEvenCert (p0 * p17⁻¹) := by decide +kernel
theorem c0_18 : HasEvenCert (p0 * p18⁻¹) := by decide +kernel
theorem c0_19 : HasEvenCert (p0 * p19⁻¹) := by decide +kernel
theorem c0_20 : HasEvenCert (p0 * p20⁻¹) := by decide +kernel
theorem c0_21 : HasEvenCert (p0 * p21⁻¹) := by decide +kernel
theorem c0_22 : HasEvenCert (p0 * p22⁻¹) := by decide +kernel
theorem c0_23 : HasEvenCert (p0 * p23⁻¹) := by decide +kernel
theorem c0_24 : HasEvenCert (p0 * p24⁻¹) := by decide +kernel
theorem c0_25 : HasEvenCert (p0 * p25⁻¹) := by decide +kernel
theorem c0_26 : HasEvenCert (p0 * p26⁻¹) := by decide +kernel
theorem c0_27 : HasEvenCert (p0 * p27⁻¹) := by decide +kernel
theorem c0_28 : HasEvenCert (p0 * p28⁻¹) := by decide +kernel
theorem c0_29 : HasEvenCert (p0 * p29⁻¹) := by decide +kernel
theorem c0_30 : HasEvenCert (p0 * p30⁻¹) := by decide +kernel
theorem c0_31 : HasEvenCert (p0 * p31⁻¹) := by decide +kernel
theorem c1_0 : HasEvenCert (p1 * p0⁻¹) := by decide +kernel
theorem c1_2 : HasEvenCert (p1 * p2⁻¹) := by decide +kernel
theorem c1_3 : HasEvenCert (p1 * p3⁻¹) := by decide +kernel
theorem c1_4 : HasEvenCert (p1 * p4⁻¹) := by decide +kernel
theorem c1_5 : HasEvenCert (p1 * p5⁻¹) := by decide +kernel
theorem c1_6 : HasEvenCert (p1 * p6⁻¹) := by decide +kernel
theorem c1_7 : HasEvenCert (p1 * p7⁻¹) := by decide +kernel
theorem c1_8 : HasEvenCert (p1 * p8⁻¹) := by decide +kernel
theorem c1_9 : HasEvenCert (p1 * p9⁻¹) := by decide +kernel
theorem c1_10 : HasEvenCert (p1 * p10⁻¹) := by decide +kernel
theorem c1_11 : HasEvenCert (p1 * p11⁻¹) := by decide +kernel
theorem c1_12 : HasEvenCert (p1 * p12⁻¹) := by decide +kernel
theorem c1_13 : HasEvenCert (p1 * p13⁻¹) := by decide +kernel
theorem c1_14 : HasEvenCert (p1 * p14⁻¹) := by decide +kernel
theorem c1_15 : HasEvenCert (p1 * p15⁻¹) := by decide +kernel
theorem c1_16 : HasEvenCert (p1 * p16⁻¹) := by decide +kernel
theorem c1_17 : HasEvenCert (p1 * p17⁻¹) := by decide +kernel
theorem c1_18 : HasEvenCert (p1 * p18⁻¹) := by decide +kernel
theorem c1_19 : HasEvenCert (p1 * p19⁻¹) := by decide +kernel
theorem c1_20 : HasEvenCert (p1 * p20⁻¹) := by decide +kernel
theorem c1_21 : HasEvenCert (p1 * p21⁻¹) := by decide +kernel
theorem c1_22 : HasEvenCert (p1 * p22⁻¹) := by decide +kernel
theorem c1_23 : HasEvenCert (p1 * p23⁻¹) := by decide +kernel
theorem c1_24 : HasEvenCert (p1 * p24⁻¹) := by decide +kernel
theorem c1_25 : HasEvenCert (p1 * p25⁻¹) := by decide +kernel
theorem c1_26 : HasEvenCert (p1 * p26⁻¹) := by decide +kernel
theorem c1_27 : HasEvenCert (p1 * p27⁻¹) := by decide +kernel
theorem c1_28 : HasEvenCert (p1 * p28⁻¹) := by decide +kernel
theorem c1_29 : HasEvenCert (p1 * p29⁻¹) := by decide +kernel
theorem c1_30 : HasEvenCert (p1 * p30⁻¹) := by decide +kernel
theorem c1_31 : HasEvenCert (p1 * p31⁻¹) := by decide +kernel
theorem c2_0 : HasEvenCert (p2 * p0⁻¹) := by decide +kernel
theorem c2_1 : HasEvenCert (p2 * p1⁻¹) := by decide +kernel
theorem c2_3 : HasEvenCert (p2 * p3⁻¹) := by decide +kernel
theorem c2_4 : HasEvenCert (p2 * p4⁻¹) := by decide +kernel
theorem c2_5 : HasEvenCert (p2 * p5⁻¹) := by decide +kernel
theorem c2_6 : HasEvenCert (p2 * p6⁻¹) := by decide +kernel
theorem c2_7 : HasEvenCert (p2 * p7⁻¹) := by decide +kernel
theorem c2_8 : HasEvenCert (p2 * p8⁻¹) := by decide +kernel
theorem c2_9 : HasEvenCert (p2 * p9⁻¹) := by decide +kernel
theorem c2_10 : HasEvenCert (p2 * p10⁻¹) := by decide +kernel
theorem c2_11 : HasEvenCert (p2 * p11⁻¹) := by decide +kernel
theorem c2_12 : HasEvenCert (p2 * p12⁻¹) := by decide +kernel
theorem c2_13 : HasEvenCert (p2 * p13⁻¹) := by decide +kernel
theorem c2_14 : HasEvenCert (p2 * p14⁻¹) := by decide +kernel
theorem c2_15 : HasEvenCert (p2 * p15⁻¹) := by decide +kernel
theorem c2_16 : HasEvenCert (p2 * p16⁻¹) := by decide +kernel
theorem c2_17 : HasEvenCert (p2 * p17⁻¹) := by decide +kernel
theorem c2_18 : HasEvenCert (p2 * p18⁻¹) := by decide +kernel
theorem c2_19 : HasEvenCert (p2 * p19⁻¹) := by decide +kernel
theorem c2_20 : HasEvenCert (p2 * p20⁻¹) := by decide +kernel
theorem c2_21 : HasEvenCert (p2 * p21⁻¹) := by decide +kernel
theorem c2_22 : HasEvenCert (p2 * p22⁻¹) := by decide +kernel
theorem c2_23 : HasEvenCert (p2 * p23⁻¹) := by decide +kernel
theorem c2_24 : HasEvenCert (p2 * p24⁻¹) := by decide +kernel
theorem c2_25 : HasEvenCert (p2 * p25⁻¹) := by decide +kernel
theorem c2_26 : HasEvenCert (p2 * p26⁻¹) := by decide +kernel
theorem c2_27 : HasEvenCert (p2 * p27⁻¹) := by decide +kernel
theorem c2_28 : HasEvenCert (p2 * p28⁻¹) := by decide +kernel
theorem c2_29 : HasEvenCert (p2 * p29⁻¹) := by decide +kernel
theorem c2_30 : HasEvenCert (p2 * p30⁻¹) := by decide +kernel
theorem c2_31 : HasEvenCert (p2 * p31⁻¹) := by decide +kernel
theorem c3_0 : HasEvenCert (p3 * p0⁻¹) := by decide +kernel
theorem c3_1 : HasEvenCert (p3 * p1⁻¹) := by decide +kernel
theorem c3_2 : HasEvenCert (p3 * p2⁻¹) := by decide +kernel
theorem c3_4 : HasEvenCert (p3 * p4⁻¹) := by decide +kernel
theorem c3_5 : HasEvenCert (p3 * p5⁻¹) := by decide +kernel
theorem c3_6 : HasEvenCert (p3 * p6⁻¹) := by decide +kernel
theorem c3_7 : HasEvenCert (p3 * p7⁻¹) := by decide +kernel
theorem c3_8 : HasEvenCert (p3 * p8⁻¹) := by decide +kernel
theorem c3_9 : HasEvenCert (p3 * p9⁻¹) := by decide +kernel
theorem c3_10 : HasEvenCert (p3 * p10⁻¹) := by decide +kernel
theorem c3_11 : HasEvenCert (p3 * p11⁻¹) := by decide +kernel
theorem c3_12 : HasEvenCert (p3 * p12⁻¹) := by decide +kernel
theorem c3_13 : HasEvenCert (p3 * p13⁻¹) := by decide +kernel
theorem c3_14 : HasEvenCert (p3 * p14⁻¹) := by decide +kernel
theorem c3_15 : HasEvenCert (p3 * p15⁻¹) := by decide +kernel
theorem c3_16 : HasEvenCert (p3 * p16⁻¹) := by decide +kernel
theorem c3_17 : HasEvenCert (p3 * p17⁻¹) := by decide +kernel
theorem c3_18 : HasEvenCert (p3 * p18⁻¹) := by decide +kernel
theorem c3_19 : HasEvenCert (p3 * p19⁻¹) := by decide +kernel
theorem c3_20 : HasEvenCert (p3 * p20⁻¹) := by decide +kernel
theorem c3_21 : HasEvenCert (p3 * p21⁻¹) := by decide +kernel
theorem c3_22 : HasEvenCert (p3 * p22⁻¹) := by decide +kernel
theorem c3_23 : HasEvenCert (p3 * p23⁻¹) := by decide +kernel
theorem c3_24 : HasEvenCert (p3 * p24⁻¹) := by decide +kernel
theorem c3_25 : HasEvenCert (p3 * p25⁻¹) := by decide +kernel
theorem c3_26 : HasEvenCert (p3 * p26⁻¹) := by decide +kernel
theorem c3_27 : HasEvenCert (p3 * p27⁻¹) := by decide +kernel
theorem c3_28 : HasEvenCert (p3 * p28⁻¹) := by decide +kernel
theorem c3_29 : HasEvenCert (p3 * p29⁻¹) := by decide +kernel
theorem c3_30 : HasEvenCert (p3 * p30⁻¹) := by decide +kernel
theorem c3_31 : HasEvenCert (p3 * p31⁻¹) := by decide +kernel
theorem c4_0 : HasEvenCert (p4 * p0⁻¹) := by decide +kernel
theorem c4_1 : HasEvenCert (p4 * p1⁻¹) := by decide +kernel
theorem c4_2 : HasEvenCert (p4 * p2⁻¹) := by decide +kernel
theorem c4_3 : HasEvenCert (p4 * p3⁻¹) := by decide +kernel
theorem c4_5 : HasEvenCert (p4 * p5⁻¹) := by decide +kernel
theorem c4_6 : HasEvenCert (p4 * p6⁻¹) := by decide +kernel
theorem c4_7 : HasEvenCert (p4 * p7⁻¹) := by decide +kernel
theorem c4_8 : HasEvenCert (p4 * p8⁻¹) := by decide +kernel
theorem c4_9 : HasEvenCert (p4 * p9⁻¹) := by decide +kernel
theorem c4_10 : HasEvenCert (p4 * p10⁻¹) := by decide +kernel
theorem c4_11 : HasEvenCert (p4 * p11⁻¹) := by decide +kernel
theorem c4_12 : HasEvenCert (p4 * p12⁻¹) := by decide +kernel
theorem c4_13 : HasEvenCert (p4 * p13⁻¹) := by decide +kernel
theorem c4_14 : HasEvenCert (p4 * p14⁻¹) := by decide +kernel
theorem c4_15 : HasEvenCert (p4 * p15⁻¹) := by decide +kernel
theorem c4_16 : HasEvenCert (p4 * p16⁻¹) := by decide +kernel
theorem c4_17 : HasEvenCert (p4 * p17⁻¹) := by decide +kernel
theorem c4_18 : HasEvenCert (p4 * p18⁻¹) := by decide +kernel
theorem c4_19 : HasEvenCert (p4 * p19⁻¹) := by decide +kernel
theorem c4_20 : HasEvenCert (p4 * p20⁻¹) := by decide +kernel
theorem c4_21 : HasEvenCert (p4 * p21⁻¹) := by decide +kernel
theorem c4_22 : HasEvenCert (p4 * p22⁻¹) := by decide +kernel
theorem c4_23 : HasEvenCert (p4 * p23⁻¹) := by decide +kernel
theorem c4_24 : HasEvenCert (p4 * p24⁻¹) := by decide +kernel
theorem c4_25 : HasEvenCert (p4 * p25⁻¹) := by decide +kernel
theorem c4_26 : HasEvenCert (p4 * p26⁻¹) := by decide +kernel
theorem c4_27 : HasEvenCert (p4 * p27⁻¹) := by decide +kernel
theorem c4_28 : HasEvenCert (p4 * p28⁻¹) := by decide +kernel
theorem c4_29 : HasEvenCert (p4 * p29⁻¹) := by decide +kernel
theorem c4_30 : HasEvenCert (p4 * p30⁻¹) := by decide +kernel
theorem c4_31 : HasEvenCert (p4 * p31⁻¹) := by decide +kernel
theorem c5_0 : HasEvenCert (p5 * p0⁻¹) := by decide +kernel
theorem c5_1 : HasEvenCert (p5 * p1⁻¹) := by decide +kernel
theorem c5_2 : HasEvenCert (p5 * p2⁻¹) := by decide +kernel
theorem c5_3 : HasEvenCert (p5 * p3⁻¹) := by decide +kernel
theorem c5_4 : HasEvenCert (p5 * p4⁻¹) := by decide +kernel
theorem c5_6 : HasEvenCert (p5 * p6⁻¹) := by decide +kernel
theorem c5_7 : HasEvenCert (p5 * p7⁻¹) := by decide +kernel
theorem c5_8 : HasEvenCert (p5 * p8⁻¹) := by decide +kernel
theorem c5_9 : HasEvenCert (p5 * p9⁻¹) := by decide +kernel
theorem c5_10 : HasEvenCert (p5 * p10⁻¹) := by decide +kernel
theorem c5_11 : HasEvenCert (p5 * p11⁻¹) := by decide +kernel
theorem c5_12 : HasEvenCert (p5 * p12⁻¹) := by decide +kernel
theorem c5_13 : HasEvenCert (p5 * p13⁻¹) := by decide +kernel
theorem c5_14 : HasEvenCert (p5 * p14⁻¹) := by decide +kernel
theorem c5_15 : HasEvenCert (p5 * p15⁻¹) := by decide +kernel
theorem c5_16 : HasEvenCert (p5 * p16⁻¹) := by decide +kernel
theorem c5_17 : HasEvenCert (p5 * p17⁻¹) := by decide +kernel
theorem c5_18 : HasEvenCert (p5 * p18⁻¹) := by decide +kernel
theorem c5_19 : HasEvenCert (p5 * p19⁻¹) := by decide +kernel
theorem c5_20 : HasEvenCert (p5 * p20⁻¹) := by decide +kernel
theorem c5_21 : HasEvenCert (p5 * p21⁻¹) := by decide +kernel
theorem c5_22 : HasEvenCert (p5 * p22⁻¹) := by decide +kernel
theorem c5_23 : HasEvenCert (p5 * p23⁻¹) := by decide +kernel
theorem c5_24 : HasEvenCert (p5 * p24⁻¹) := by decide +kernel
theorem c5_25 : HasEvenCert (p5 * p25⁻¹) := by decide +kernel
theorem c5_26 : HasEvenCert (p5 * p26⁻¹) := by decide +kernel
theorem c5_27 : HasEvenCert (p5 * p27⁻¹) := by decide +kernel
theorem c5_28 : HasEvenCert (p5 * p28⁻¹) := by decide +kernel
theorem c5_29 : HasEvenCert (p5 * p29⁻¹) := by decide +kernel
theorem c5_30 : HasEvenCert (p5 * p30⁻¹) := by decide +kernel
theorem c5_31 : HasEvenCert (p5 * p31⁻¹) := by decide +kernel
theorem c6_0 : HasEvenCert (p6 * p0⁻¹) := by decide +kernel
theorem c6_1 : HasEvenCert (p6 * p1⁻¹) := by decide +kernel
theorem c6_2 : HasEvenCert (p6 * p2⁻¹) := by decide +kernel
theorem c6_3 : HasEvenCert (p6 * p3⁻¹) := by decide +kernel
theorem c6_4 : HasEvenCert (p6 * p4⁻¹) := by decide +kernel
theorem c6_5 : HasEvenCert (p6 * p5⁻¹) := by decide +kernel
theorem c6_7 : HasEvenCert (p6 * p7⁻¹) := by decide +kernel
theorem c6_8 : HasEvenCert (p6 * p8⁻¹) := by decide +kernel
theorem c6_9 : HasEvenCert (p6 * p9⁻¹) := by decide +kernel
theorem c6_10 : HasEvenCert (p6 * p10⁻¹) := by decide +kernel
theorem c6_11 : HasEvenCert (p6 * p11⁻¹) := by decide +kernel
theorem c6_12 : HasEvenCert (p6 * p12⁻¹) := by decide +kernel
theorem c6_13 : HasEvenCert (p6 * p13⁻¹) := by decide +kernel
theorem c6_14 : HasEvenCert (p6 * p14⁻¹) := by decide +kernel
theorem c6_15 : HasEvenCert (p6 * p15⁻¹) := by decide +kernel
theorem c6_16 : HasEvenCert (p6 * p16⁻¹) := by decide +kernel
theorem c6_17 : HasEvenCert (p6 * p17⁻¹) := by decide +kernel
theorem c6_18 : HasEvenCert (p6 * p18⁻¹) := by decide +kernel
theorem c6_19 : HasEvenCert (p6 * p19⁻¹) := by decide +kernel
theorem c6_20 : HasEvenCert (p6 * p20⁻¹) := by decide +kernel
theorem c6_21 : HasEvenCert (p6 * p21⁻¹) := by decide +kernel
theorem c6_22 : HasEvenCert (p6 * p22⁻¹) := by decide +kernel
theorem c6_23 : HasEvenCert (p6 * p23⁻¹) := by decide +kernel
theorem c6_24 : HasEvenCert (p6 * p24⁻¹) := by decide +kernel
theorem c6_25 : HasEvenCert (p6 * p25⁻¹) := by decide +kernel
theorem c6_26 : HasEvenCert (p6 * p26⁻¹) := by decide +kernel
theorem c6_27 : HasEvenCert (p6 * p27⁻¹) := by decide +kernel
theorem c6_28 : HasEvenCert (p6 * p28⁻¹) := by decide +kernel
theorem c6_29 : HasEvenCert (p6 * p29⁻¹) := by decide +kernel
theorem c6_30 : HasEvenCert (p6 * p30⁻¹) := by decide +kernel
theorem c6_31 : HasEvenCert (p6 * p31⁻¹) := by decide +kernel
theorem c7_0 : HasEvenCert (p7 * p0⁻¹) := by decide +kernel
theorem c7_1 : HasEvenCert (p7 * p1⁻¹) := by decide +kernel
theorem c7_2 : HasEvenCert (p7 * p2⁻¹) := by decide +kernel
theorem c7_3 : HasEvenCert (p7 * p3⁻¹) := by decide +kernel
theorem c7_4 : HasEvenCert (p7 * p4⁻¹) := by decide +kernel
theorem c7_5 : HasEvenCert (p7 * p5⁻¹) := by decide +kernel
theorem c7_6 : HasEvenCert (p7 * p6⁻¹) := by decide +kernel
theorem c7_8 : HasEvenCert (p7 * p8⁻¹) := by decide +kernel
theorem c7_9 : HasEvenCert (p7 * p9⁻¹) := by decide +kernel
theorem c7_10 : HasEvenCert (p7 * p10⁻¹) := by decide +kernel
theorem c7_11 : HasEvenCert (p7 * p11⁻¹) := by decide +kernel
theorem c7_12 : HasEvenCert (p7 * p12⁻¹) := by decide +kernel
theorem c7_13 : HasEvenCert (p7 * p13⁻¹) := by decide +kernel
theorem c7_14 : HasEvenCert (p7 * p14⁻¹) := by decide +kernel
theorem c7_15 : HasEvenCert (p7 * p15⁻¹) := by decide +kernel
theorem c7_16 : HasEvenCert (p7 * p16⁻¹) := by decide +kernel
theorem c7_17 : HasEvenCert (p7 * p17⁻¹) := by decide +kernel
theorem c7_18 : HasEvenCert (p7 * p18⁻¹) := by decide +kernel
theorem c7_19 : HasEvenCert (p7 * p19⁻¹) := by decide +kernel
theorem c7_20 : HasEvenCert (p7 * p20⁻¹) := by decide +kernel
theorem c7_21 : HasEvenCert (p7 * p21⁻¹) := by decide +kernel
theorem c7_22 : HasEvenCert (p7 * p22⁻¹) := by decide +kernel
theorem c7_23 : HasEvenCert (p7 * p23⁻¹) := by decide +kernel
theorem c7_24 : HasEvenCert (p7 * p24⁻¹) := by decide +kernel
theorem c7_25 : HasEvenCert (p7 * p25⁻¹) := by decide +kernel
theorem c7_26 : HasEvenCert (p7 * p26⁻¹) := by decide +kernel
theorem c7_27 : HasEvenCert (p7 * p27⁻¹) := by decide +kernel
theorem c7_28 : HasEvenCert (p7 * p28⁻¹) := by decide +kernel
theorem c7_29 : HasEvenCert (p7 * p29⁻¹) := by decide +kernel
theorem c7_30 : HasEvenCert (p7 * p30⁻¹) := by decide +kernel
theorem c7_31 : HasEvenCert (p7 * p31⁻¹) := by decide +kernel
theorem c8_0 : HasEvenCert (p8 * p0⁻¹) := by decide +kernel
theorem c8_1 : HasEvenCert (p8 * p1⁻¹) := by decide +kernel
theorem c8_2 : HasEvenCert (p8 * p2⁻¹) := by decide +kernel
theorem c8_3 : HasEvenCert (p8 * p3⁻¹) := by decide +kernel
theorem c8_4 : HasEvenCert (p8 * p4⁻¹) := by decide +kernel
theorem c8_5 : HasEvenCert (p8 * p5⁻¹) := by decide +kernel
theorem c8_6 : HasEvenCert (p8 * p6⁻¹) := by decide +kernel
theorem c8_7 : HasEvenCert (p8 * p7⁻¹) := by decide +kernel
theorem c8_9 : HasEvenCert (p8 * p9⁻¹) := by decide +kernel
theorem c8_10 : HasEvenCert (p8 * p10⁻¹) := by decide +kernel
theorem c8_11 : HasEvenCert (p8 * p11⁻¹) := by decide +kernel
theorem c8_12 : HasEvenCert (p8 * p12⁻¹) := by decide +kernel
theorem c8_13 : HasEvenCert (p8 * p13⁻¹) := by decide +kernel
theorem c8_14 : HasEvenCert (p8 * p14⁻¹) := by decide +kernel
theorem c8_15 : HasEvenCert (p8 * p15⁻¹) := by decide +kernel
theorem c8_16 : HasEvenCert (p8 * p16⁻¹) := by decide +kernel
theorem c8_17 : HasEvenCert (p8 * p17⁻¹) := by decide +kernel
theorem c8_18 : HasEvenCert (p8 * p18⁻¹) := by decide +kernel
theorem c8_19 : HasEvenCert (p8 * p19⁻¹) := by decide +kernel
theorem c8_20 : HasEvenCert (p8 * p20⁻¹) := by decide +kernel
theorem c8_21 : HasEvenCert (p8 * p21⁻¹) := by decide +kernel
theorem c8_22 : HasEvenCert (p8 * p22⁻¹) := by decide +kernel
theorem c8_23 : HasEvenCert (p8 * p23⁻¹) := by decide +kernel
theorem c8_24 : HasEvenCert (p8 * p24⁻¹) := by decide +kernel
theorem c8_25 : HasEvenCert (p8 * p25⁻¹) := by decide +kernel
theorem c8_26 : HasEvenCert (p8 * p26⁻¹) := by decide +kernel
theorem c8_27 : HasEvenCert (p8 * p27⁻¹) := by decide +kernel
theorem c8_28 : HasEvenCert (p8 * p28⁻¹) := by decide +kernel
theorem c8_29 : HasEvenCert (p8 * p29⁻¹) := by decide +kernel
theorem c8_30 : HasEvenCert (p8 * p30⁻¹) := by decide +kernel
theorem c8_31 : HasEvenCert (p8 * p31⁻¹) := by decide +kernel
theorem c9_0 : HasEvenCert (p9 * p0⁻¹) := by decide +kernel
theorem c9_1 : HasEvenCert (p9 * p1⁻¹) := by decide +kernel
theorem c9_2 : HasEvenCert (p9 * p2⁻¹) := by decide +kernel
theorem c9_3 : HasEvenCert (p9 * p3⁻¹) := by decide +kernel
theorem c9_4 : HasEvenCert (p9 * p4⁻¹) := by decide +kernel
theorem c9_5 : HasEvenCert (p9 * p5⁻¹) := by decide +kernel
theorem c9_6 : HasEvenCert (p9 * p6⁻¹) := by decide +kernel
theorem c9_7 : HasEvenCert (p9 * p7⁻¹) := by decide +kernel
theorem c9_8 : HasEvenCert (p9 * p8⁻¹) := by decide +kernel
theorem c9_10 : HasEvenCert (p9 * p10⁻¹) := by decide +kernel
theorem c9_11 : HasEvenCert (p9 * p11⁻¹) := by decide +kernel
theorem c9_12 : HasEvenCert (p9 * p12⁻¹) := by decide +kernel
theorem c9_13 : HasEvenCert (p9 * p13⁻¹) := by decide +kernel
theorem c9_14 : HasEvenCert (p9 * p14⁻¹) := by decide +kernel
theorem c9_15 : HasEvenCert (p9 * p15⁻¹) := by decide +kernel
theorem c9_16 : HasEvenCert (p9 * p16⁻¹) := by decide +kernel
theorem c9_17 : HasEvenCert (p9 * p17⁻¹) := by decide +kernel
theorem c9_18 : HasEvenCert (p9 * p18⁻¹) := by decide +kernel
theorem c9_19 : HasEvenCert (p9 * p19⁻¹) := by decide +kernel
theorem c9_20 : HasEvenCert (p9 * p20⁻¹) := by decide +kernel
theorem c9_21 : HasEvenCert (p9 * p21⁻¹) := by decide +kernel
theorem c9_22 : HasEvenCert (p9 * p22⁻¹) := by decide +kernel
theorem c9_23 : HasEvenCert (p9 * p23⁻¹) := by decide +kernel
theorem c9_24 : HasEvenCert (p9 * p24⁻¹) := by decide +kernel
theorem c9_25 : HasEvenCert (p9 * p25⁻¹) := by decide +kernel
theorem c9_26 : HasEvenCert (p9 * p26⁻¹) := by decide +kernel
theorem c9_27 : HasEvenCert (p9 * p27⁻¹) := by decide +kernel
theorem c9_28 : HasEvenCert (p9 * p28⁻¹) := by decide +kernel
theorem c9_29 : HasEvenCert (p9 * p29⁻¹) := by decide +kernel
theorem c9_30 : HasEvenCert (p9 * p30⁻¹) := by decide +kernel
theorem c9_31 : HasEvenCert (p9 * p31⁻¹) := by decide +kernel
theorem c10_0 : HasEvenCert (p10 * p0⁻¹) := by decide +kernel
theorem c10_1 : HasEvenCert (p10 * p1⁻¹) := by decide +kernel
theorem c10_2 : HasEvenCert (p10 * p2⁻¹) := by decide +kernel
theorem c10_3 : HasEvenCert (p10 * p3⁻¹) := by decide +kernel
theorem c10_4 : HasEvenCert (p10 * p4⁻¹) := by decide +kernel
theorem c10_5 : HasEvenCert (p10 * p5⁻¹) := by decide +kernel
theorem c10_6 : HasEvenCert (p10 * p6⁻¹) := by decide +kernel
theorem c10_7 : HasEvenCert (p10 * p7⁻¹) := by decide +kernel
theorem c10_8 : HasEvenCert (p10 * p8⁻¹) := by decide +kernel
theorem c10_9 : HasEvenCert (p10 * p9⁻¹) := by decide +kernel
theorem c10_11 : HasEvenCert (p10 * p11⁻¹) := by decide +kernel
theorem c10_12 : HasEvenCert (p10 * p12⁻¹) := by decide +kernel
theorem c10_13 : HasEvenCert (p10 * p13⁻¹) := by decide +kernel
theorem c10_14 : HasEvenCert (p10 * p14⁻¹) := by decide +kernel
theorem c10_15 : HasEvenCert (p10 * p15⁻¹) := by decide +kernel
theorem c10_16 : HasEvenCert (p10 * p16⁻¹) := by decide +kernel
theorem c10_17 : HasEvenCert (p10 * p17⁻¹) := by decide +kernel
theorem c10_18 : HasEvenCert (p10 * p18⁻¹) := by decide +kernel
theorem c10_19 : HasEvenCert (p10 * p19⁻¹) := by decide +kernel
theorem c10_20 : HasEvenCert (p10 * p20⁻¹) := by decide +kernel
theorem c10_21 : HasEvenCert (p10 * p21⁻¹) := by decide +kernel
theorem c10_22 : HasEvenCert (p10 * p22⁻¹) := by decide +kernel
theorem c10_23 : HasEvenCert (p10 * p23⁻¹) := by decide +kernel
theorem c10_24 : HasEvenCert (p10 * p24⁻¹) := by decide +kernel
theorem c10_25 : HasEvenCert (p10 * p25⁻¹) := by decide +kernel
theorem c10_26 : HasEvenCert (p10 * p26⁻¹) := by decide +kernel
theorem c10_27 : HasEvenCert (p10 * p27⁻¹) := by decide +kernel
theorem c10_28 : HasEvenCert (p10 * p28⁻¹) := by decide +kernel
theorem c10_29 : HasEvenCert (p10 * p29⁻¹) := by decide +kernel
theorem c10_30 : HasEvenCert (p10 * p30⁻¹) := by decide +kernel
theorem c10_31 : HasEvenCert (p10 * p31⁻¹) := by decide +kernel
theorem c11_0 : HasEvenCert (p11 * p0⁻¹) := by decide +kernel
theorem c11_1 : HasEvenCert (p11 * p1⁻¹) := by decide +kernel
theorem c11_2 : HasEvenCert (p11 * p2⁻¹) := by decide +kernel
theorem c11_3 : HasEvenCert (p11 * p3⁻¹) := by decide +kernel
theorem c11_4 : HasEvenCert (p11 * p4⁻¹) := by decide +kernel
theorem c11_5 : HasEvenCert (p11 * p5⁻¹) := by decide +kernel
theorem c11_6 : HasEvenCert (p11 * p6⁻¹) := by decide +kernel
theorem c11_7 : HasEvenCert (p11 * p7⁻¹) := by decide +kernel
theorem c11_8 : HasEvenCert (p11 * p8⁻¹) := by decide +kernel
theorem c11_9 : HasEvenCert (p11 * p9⁻¹) := by decide +kernel
theorem c11_10 : HasEvenCert (p11 * p10⁻¹) := by decide +kernel
theorem c11_12 : HasEvenCert (p11 * p12⁻¹) := by decide +kernel
theorem c11_13 : HasEvenCert (p11 * p13⁻¹) := by decide +kernel
theorem c11_14 : HasEvenCert (p11 * p14⁻¹) := by decide +kernel
theorem c11_15 : HasEvenCert (p11 * p15⁻¹) := by decide +kernel
theorem c11_16 : HasEvenCert (p11 * p16⁻¹) := by decide +kernel
theorem c11_17 : HasEvenCert (p11 * p17⁻¹) := by decide +kernel
theorem c11_18 : HasEvenCert (p11 * p18⁻¹) := by decide +kernel
theorem c11_19 : HasEvenCert (p11 * p19⁻¹) := by decide +kernel
theorem c11_20 : HasEvenCert (p11 * p20⁻¹) := by decide +kernel
theorem c11_21 : HasEvenCert (p11 * p21⁻¹) := by decide +kernel
theorem c11_22 : HasEvenCert (p11 * p22⁻¹) := by decide +kernel
theorem c11_23 : HasEvenCert (p11 * p23⁻¹) := by decide +kernel
theorem c11_24 : HasEvenCert (p11 * p24⁻¹) := by decide +kernel
theorem c11_25 : HasEvenCert (p11 * p25⁻¹) := by decide +kernel
theorem c11_26 : HasEvenCert (p11 * p26⁻¹) := by decide +kernel
theorem c11_27 : HasEvenCert (p11 * p27⁻¹) := by decide +kernel
theorem c11_28 : HasEvenCert (p11 * p28⁻¹) := by decide +kernel
theorem c11_29 : HasEvenCert (p11 * p29⁻¹) := by decide +kernel
theorem c11_30 : HasEvenCert (p11 * p30⁻¹) := by decide +kernel
theorem c11_31 : HasEvenCert (p11 * p31⁻¹) := by decide +kernel
theorem c12_0 : HasEvenCert (p12 * p0⁻¹) := by decide +kernel
theorem c12_1 : HasEvenCert (p12 * p1⁻¹) := by decide +kernel
theorem c12_2 : HasEvenCert (p12 * p2⁻¹) := by decide +kernel
theorem c12_3 : HasEvenCert (p12 * p3⁻¹) := by decide +kernel
theorem c12_4 : HasEvenCert (p12 * p4⁻¹) := by decide +kernel
theorem c12_5 : HasEvenCert (p12 * p5⁻¹) := by decide +kernel
theorem c12_6 : HasEvenCert (p12 * p6⁻¹) := by decide +kernel
theorem c12_7 : HasEvenCert (p12 * p7⁻¹) := by decide +kernel
theorem c12_8 : HasEvenCert (p12 * p8⁻¹) := by decide +kernel
theorem c12_9 : HasEvenCert (p12 * p9⁻¹) := by decide +kernel
theorem c12_10 : HasEvenCert (p12 * p10⁻¹) := by decide +kernel
theorem c12_11 : HasEvenCert (p12 * p11⁻¹) := by decide +kernel
theorem c12_13 : HasEvenCert (p12 * p13⁻¹) := by decide +kernel
theorem c12_14 : HasEvenCert (p12 * p14⁻¹) := by decide +kernel
theorem c12_15 : HasEvenCert (p12 * p15⁻¹) := by decide +kernel
theorem c12_16 : HasEvenCert (p12 * p16⁻¹) := by decide +kernel
theorem c12_17 : HasEvenCert (p12 * p17⁻¹) := by decide +kernel
theorem c12_18 : HasEvenCert (p12 * p18⁻¹) := by decide +kernel
theorem c12_19 : HasEvenCert (p12 * p19⁻¹) := by decide +kernel
theorem c12_20 : HasEvenCert (p12 * p20⁻¹) := by decide +kernel
theorem c12_21 : HasEvenCert (p12 * p21⁻¹) := by decide +kernel
theorem c12_22 : HasEvenCert (p12 * p22⁻¹) := by decide +kernel
theorem c12_23 : HasEvenCert (p12 * p23⁻¹) := by decide +kernel
theorem c12_24 : HasEvenCert (p12 * p24⁻¹) := by decide +kernel
theorem c12_25 : HasEvenCert (p12 * p25⁻¹) := by decide +kernel
theorem c12_26 : HasEvenCert (p12 * p26⁻¹) := by decide +kernel
theorem c12_27 : HasEvenCert (p12 * p27⁻¹) := by decide +kernel
theorem c12_28 : HasEvenCert (p12 * p28⁻¹) := by decide +kernel
theorem c12_29 : HasEvenCert (p12 * p29⁻¹) := by decide +kernel
theorem c12_30 : HasEvenCert (p12 * p30⁻¹) := by decide +kernel
theorem c12_31 : HasEvenCert (p12 * p31⁻¹) := by decide +kernel
theorem c13_0 : HasEvenCert (p13 * p0⁻¹) := by decide +kernel
theorem c13_1 : HasEvenCert (p13 * p1⁻¹) := by decide +kernel
theorem c13_2 : HasEvenCert (p13 * p2⁻¹) := by decide +kernel
theorem c13_3 : HasEvenCert (p13 * p3⁻¹) := by decide +kernel
theorem c13_4 : HasEvenCert (p13 * p4⁻¹) := by decide +kernel
theorem c13_5 : HasEvenCert (p13 * p5⁻¹) := by decide +kernel
theorem c13_6 : HasEvenCert (p13 * p6⁻¹) := by decide +kernel
theorem c13_7 : HasEvenCert (p13 * p7⁻¹) := by decide +kernel
theorem c13_8 : HasEvenCert (p13 * p8⁻¹) := by decide +kernel
theorem c13_9 : HasEvenCert (p13 * p9⁻¹) := by decide +kernel
theorem c13_10 : HasEvenCert (p13 * p10⁻¹) := by decide +kernel
theorem c13_11 : HasEvenCert (p13 * p11⁻¹) := by decide +kernel
theorem c13_12 : HasEvenCert (p13 * p12⁻¹) := by decide +kernel
theorem c13_14 : HasEvenCert (p13 * p14⁻¹) := by decide +kernel
theorem c13_15 : HasEvenCert (p13 * p15⁻¹) := by decide +kernel
theorem c13_16 : HasEvenCert (p13 * p16⁻¹) := by decide +kernel
theorem c13_17 : HasEvenCert (p13 * p17⁻¹) := by decide +kernel
theorem c13_18 : HasEvenCert (p13 * p18⁻¹) := by decide +kernel
theorem c13_19 : HasEvenCert (p13 * p19⁻¹) := by decide +kernel
theorem c13_20 : HasEvenCert (p13 * p20⁻¹) := by decide +kernel
theorem c13_21 : HasEvenCert (p13 * p21⁻¹) := by decide +kernel
theorem c13_22 : HasEvenCert (p13 * p22⁻¹) := by decide +kernel
theorem c13_23 : HasEvenCert (p13 * p23⁻¹) := by decide +kernel
theorem c13_24 : HasEvenCert (p13 * p24⁻¹) := by decide +kernel
theorem c13_25 : HasEvenCert (p13 * p25⁻¹) := by decide +kernel
theorem c13_26 : HasEvenCert (p13 * p26⁻¹) := by decide +kernel
theorem c13_27 : HasEvenCert (p13 * p27⁻¹) := by decide +kernel
theorem c13_28 : HasEvenCert (p13 * p28⁻¹) := by decide +kernel
theorem c13_29 : HasEvenCert (p13 * p29⁻¹) := by decide +kernel
theorem c13_30 : HasEvenCert (p13 * p30⁻¹) := by decide +kernel
theorem c13_31 : HasEvenCert (p13 * p31⁻¹) := by decide +kernel
theorem c14_0 : HasEvenCert (p14 * p0⁻¹) := by decide +kernel
theorem c14_1 : HasEvenCert (p14 * p1⁻¹) := by decide +kernel
theorem c14_2 : HasEvenCert (p14 * p2⁻¹) := by decide +kernel
theorem c14_3 : HasEvenCert (p14 * p3⁻¹) := by decide +kernel
theorem c14_4 : HasEvenCert (p14 * p4⁻¹) := by decide +kernel
theorem c14_5 : HasEvenCert (p14 * p5⁻¹) := by decide +kernel
theorem c14_6 : HasEvenCert (p14 * p6⁻¹) := by decide +kernel
theorem c14_7 : HasEvenCert (p14 * p7⁻¹) := by decide +kernel
theorem c14_8 : HasEvenCert (p14 * p8⁻¹) := by decide +kernel
theorem c14_9 : HasEvenCert (p14 * p9⁻¹) := by decide +kernel
theorem c14_10 : HasEvenCert (p14 * p10⁻¹) := by decide +kernel
theorem c14_11 : HasEvenCert (p14 * p11⁻¹) := by decide +kernel
theorem c14_12 : HasEvenCert (p14 * p12⁻¹) := by decide +kernel
theorem c14_13 : HasEvenCert (p14 * p13⁻¹) := by decide +kernel
theorem c14_15 : HasEvenCert (p14 * p15⁻¹) := by decide +kernel
theorem c14_16 : HasEvenCert (p14 * p16⁻¹) := by decide +kernel
theorem c14_17 : HasEvenCert (p14 * p17⁻¹) := by decide +kernel
theorem c14_18 : HasEvenCert (p14 * p18⁻¹) := by decide +kernel
theorem c14_19 : HasEvenCert (p14 * p19⁻¹) := by decide +kernel
theorem c14_20 : HasEvenCert (p14 * p20⁻¹) := by decide +kernel
theorem c14_21 : HasEvenCert (p14 * p21⁻¹) := by decide +kernel
theorem c14_22 : HasEvenCert (p14 * p22⁻¹) := by decide +kernel
theorem c14_23 : HasEvenCert (p14 * p23⁻¹) := by decide +kernel
theorem c14_24 : HasEvenCert (p14 * p24⁻¹) := by decide +kernel
theorem c14_25 : HasEvenCert (p14 * p25⁻¹) := by decide +kernel
theorem c14_26 : HasEvenCert (p14 * p26⁻¹) := by decide +kernel
theorem c14_27 : HasEvenCert (p14 * p27⁻¹) := by decide +kernel
theorem c14_28 : HasEvenCert (p14 * p28⁻¹) := by decide +kernel
theorem c14_29 : HasEvenCert (p14 * p29⁻¹) := by decide +kernel
theorem c14_30 : HasEvenCert (p14 * p30⁻¹) := by decide +kernel
theorem c14_31 : HasEvenCert (p14 * p31⁻¹) := by decide +kernel
theorem c15_0 : HasEvenCert (p15 * p0⁻¹) := by decide +kernel
theorem c15_1 : HasEvenCert (p15 * p1⁻¹) := by decide +kernel
theorem c15_2 : HasEvenCert (p15 * p2⁻¹) := by decide +kernel
theorem c15_3 : HasEvenCert (p15 * p3⁻¹) := by decide +kernel
theorem c15_4 : HasEvenCert (p15 * p4⁻¹) := by decide +kernel
theorem c15_5 : HasEvenCert (p15 * p5⁻¹) := by decide +kernel
theorem c15_6 : HasEvenCert (p15 * p6⁻¹) := by decide +kernel
theorem c15_7 : HasEvenCert (p15 * p7⁻¹) := by decide +kernel
theorem c15_8 : HasEvenCert (p15 * p8⁻¹) := by decide +kernel
theorem c15_9 : HasEvenCert (p15 * p9⁻¹) := by decide +kernel
theorem c15_10 : HasEvenCert (p15 * p10⁻¹) := by decide +kernel
theorem c15_11 : HasEvenCert (p15 * p11⁻¹) := by decide +kernel
theorem c15_12 : HasEvenCert (p15 * p12⁻¹) := by decide +kernel
theorem c15_13 : HasEvenCert (p15 * p13⁻¹) := by decide +kernel
theorem c15_14 : HasEvenCert (p15 * p14⁻¹) := by decide +kernel
theorem c15_16 : HasEvenCert (p15 * p16⁻¹) := by decide +kernel
theorem c15_17 : HasEvenCert (p15 * p17⁻¹) := by decide +kernel
theorem c15_18 : HasEvenCert (p15 * p18⁻¹) := by decide +kernel
theorem c15_19 : HasEvenCert (p15 * p19⁻¹) := by decide +kernel
theorem c15_20 : HasEvenCert (p15 * p20⁻¹) := by decide +kernel
theorem c15_21 : HasEvenCert (p15 * p21⁻¹) := by decide +kernel
theorem c15_22 : HasEvenCert (p15 * p22⁻¹) := by decide +kernel
theorem c15_23 : HasEvenCert (p15 * p23⁻¹) := by decide +kernel
theorem c15_24 : HasEvenCert (p15 * p24⁻¹) := by decide +kernel
theorem c15_25 : HasEvenCert (p15 * p25⁻¹) := by decide +kernel
theorem c15_26 : HasEvenCert (p15 * p26⁻¹) := by decide +kernel
theorem c15_27 : HasEvenCert (p15 * p27⁻¹) := by decide +kernel
theorem c15_28 : HasEvenCert (p15 * p28⁻¹) := by decide +kernel
theorem c15_29 : HasEvenCert (p15 * p29⁻¹) := by decide +kernel
theorem c15_30 : HasEvenCert (p15 * p30⁻¹) := by decide +kernel
theorem c15_31 : HasEvenCert (p15 * p31⁻¹) := by decide +kernel
theorem c16_0 : HasEvenCert (p16 * p0⁻¹) := by decide +kernel
theorem c16_1 : HasEvenCert (p16 * p1⁻¹) := by decide +kernel
theorem c16_2 : HasEvenCert (p16 * p2⁻¹) := by decide +kernel
theorem c16_3 : HasEvenCert (p16 * p3⁻¹) := by decide +kernel
theorem c16_4 : HasEvenCert (p16 * p4⁻¹) := by decide +kernel
theorem c16_5 : HasEvenCert (p16 * p5⁻¹) := by decide +kernel
theorem c16_6 : HasEvenCert (p16 * p6⁻¹) := by decide +kernel
theorem c16_7 : HasEvenCert (p16 * p7⁻¹) := by decide +kernel
theorem c16_8 : HasEvenCert (p16 * p8⁻¹) := by decide +kernel
theorem c16_9 : HasEvenCert (p16 * p9⁻¹) := by decide +kernel
theorem c16_10 : HasEvenCert (p16 * p10⁻¹) := by decide +kernel
theorem c16_11 : HasEvenCert (p16 * p11⁻¹) := by decide +kernel
theorem c16_12 : HasEvenCert (p16 * p12⁻¹) := by decide +kernel
theorem c16_13 : HasEvenCert (p16 * p13⁻¹) := by decide +kernel
theorem c16_14 : HasEvenCert (p16 * p14⁻¹) := by decide +kernel
theorem c16_15 : HasEvenCert (p16 * p15⁻¹) := by decide +kernel
theorem c16_17 : HasEvenCert (p16 * p17⁻¹) := by decide +kernel
theorem c16_18 : HasEvenCert (p16 * p18⁻¹) := by decide +kernel
theorem c16_19 : HasEvenCert (p16 * p19⁻¹) := by decide +kernel
theorem c16_20 : HasEvenCert (p16 * p20⁻¹) := by decide +kernel
theorem c16_21 : HasEvenCert (p16 * p21⁻¹) := by decide +kernel
theorem c16_22 : HasEvenCert (p16 * p22⁻¹) := by decide +kernel
theorem c16_23 : HasEvenCert (p16 * p23⁻¹) := by decide +kernel
theorem c16_24 : HasEvenCert (p16 * p24⁻¹) := by decide +kernel
theorem c16_25 : HasEvenCert (p16 * p25⁻¹) := by decide +kernel
theorem c16_26 : HasEvenCert (p16 * p26⁻¹) := by decide +kernel
theorem c16_27 : HasEvenCert (p16 * p27⁻¹) := by decide +kernel
theorem c16_28 : HasEvenCert (p16 * p28⁻¹) := by decide +kernel
theorem c16_29 : HasEvenCert (p16 * p29⁻¹) := by decide +kernel
theorem c16_30 : HasEvenCert (p16 * p30⁻¹) := by decide +kernel
theorem c16_31 : HasEvenCert (p16 * p31⁻¹) := by decide +kernel
theorem c17_0 : HasEvenCert (p17 * p0⁻¹) := by decide +kernel
theorem c17_1 : HasEvenCert (p17 * p1⁻¹) := by decide +kernel
theorem c17_2 : HasEvenCert (p17 * p2⁻¹) := by decide +kernel
theorem c17_3 : HasEvenCert (p17 * p3⁻¹) := by decide +kernel
theorem c17_4 : HasEvenCert (p17 * p4⁻¹) := by decide +kernel
theorem c17_5 : HasEvenCert (p17 * p5⁻¹) := by decide +kernel
theorem c17_6 : HasEvenCert (p17 * p6⁻¹) := by decide +kernel
theorem c17_7 : HasEvenCert (p17 * p7⁻¹) := by decide +kernel
theorem c17_8 : HasEvenCert (p17 * p8⁻¹) := by decide +kernel
theorem c17_9 : HasEvenCert (p17 * p9⁻¹) := by decide +kernel
theorem c17_10 : HasEvenCert (p17 * p10⁻¹) := by decide +kernel
theorem c17_11 : HasEvenCert (p17 * p11⁻¹) := by decide +kernel
theorem c17_12 : HasEvenCert (p17 * p12⁻¹) := by decide +kernel
theorem c17_13 : HasEvenCert (p17 * p13⁻¹) := by decide +kernel
theorem c17_14 : HasEvenCert (p17 * p14⁻¹) := by decide +kernel
theorem c17_15 : HasEvenCert (p17 * p15⁻¹) := by decide +kernel
theorem c17_16 : HasEvenCert (p17 * p16⁻¹) := by decide +kernel
theorem c17_18 : HasEvenCert (p17 * p18⁻¹) := by decide +kernel
theorem c17_19 : HasEvenCert (p17 * p19⁻¹) := by decide +kernel
theorem c17_20 : HasEvenCert (p17 * p20⁻¹) := by decide +kernel
theorem c17_21 : HasEvenCert (p17 * p21⁻¹) := by decide +kernel
theorem c17_22 : HasEvenCert (p17 * p22⁻¹) := by decide +kernel
theorem c17_23 : HasEvenCert (p17 * p23⁻¹) := by decide +kernel
theorem c17_24 : HasEvenCert (p17 * p24⁻¹) := by decide +kernel
theorem c17_25 : HasEvenCert (p17 * p25⁻¹) := by decide +kernel
theorem c17_26 : HasEvenCert (p17 * p26⁻¹) := by decide +kernel
theorem c17_27 : HasEvenCert (p17 * p27⁻¹) := by decide +kernel
theorem c17_28 : HasEvenCert (p17 * p28⁻¹) := by decide +kernel
theorem c17_29 : HasEvenCert (p17 * p29⁻¹) := by decide +kernel
theorem c17_30 : HasEvenCert (p17 * p30⁻¹) := by decide +kernel
theorem c17_31 : HasEvenCert (p17 * p31⁻¹) := by decide +kernel
theorem c18_0 : HasEvenCert (p18 * p0⁻¹) := by decide +kernel
theorem c18_1 : HasEvenCert (p18 * p1⁻¹) := by decide +kernel
theorem c18_2 : HasEvenCert (p18 * p2⁻¹) := by decide +kernel
theorem c18_3 : HasEvenCert (p18 * p3⁻¹) := by decide +kernel
theorem c18_4 : HasEvenCert (p18 * p4⁻¹) := by decide +kernel
theorem c18_5 : HasEvenCert (p18 * p5⁻¹) := by decide +kernel
theorem c18_6 : HasEvenCert (p18 * p6⁻¹) := by decide +kernel
theorem c18_7 : HasEvenCert (p18 * p7⁻¹) := by decide +kernel
theorem c18_8 : HasEvenCert (p18 * p8⁻¹) := by decide +kernel
theorem c18_9 : HasEvenCert (p18 * p9⁻¹) := by decide +kernel
theorem c18_10 : HasEvenCert (p18 * p10⁻¹) := by decide +kernel
theorem c18_11 : HasEvenCert (p18 * p11⁻¹) := by decide +kernel
theorem c18_12 : HasEvenCert (p18 * p12⁻¹) := by decide +kernel
theorem c18_13 : HasEvenCert (p18 * p13⁻¹) := by decide +kernel
theorem c18_14 : HasEvenCert (p18 * p14⁻¹) := by decide +kernel
theorem c18_15 : HasEvenCert (p18 * p15⁻¹) := by decide +kernel
theorem c18_16 : HasEvenCert (p18 * p16⁻¹) := by decide +kernel
theorem c18_17 : HasEvenCert (p18 * p17⁻¹) := by decide +kernel
theorem c18_19 : HasEvenCert (p18 * p19⁻¹) := by decide +kernel
theorem c18_20 : HasEvenCert (p18 * p20⁻¹) := by decide +kernel
theorem c18_21 : HasEvenCert (p18 * p21⁻¹) := by decide +kernel
theorem c18_22 : HasEvenCert (p18 * p22⁻¹) := by decide +kernel
theorem c18_23 : HasEvenCert (p18 * p23⁻¹) := by decide +kernel
theorem c18_24 : HasEvenCert (p18 * p24⁻¹) := by decide +kernel
theorem c18_25 : HasEvenCert (p18 * p25⁻¹) := by decide +kernel
theorem c18_26 : HasEvenCert (p18 * p26⁻¹) := by decide +kernel
theorem c18_27 : HasEvenCert (p18 * p27⁻¹) := by decide +kernel
theorem c18_28 : HasEvenCert (p18 * p28⁻¹) := by decide +kernel
theorem c18_29 : HasEvenCert (p18 * p29⁻¹) := by decide +kernel
theorem c18_30 : HasEvenCert (p18 * p30⁻¹) := by decide +kernel
theorem c18_31 : HasEvenCert (p18 * p31⁻¹) := by decide +kernel
theorem c19_0 : HasEvenCert (p19 * p0⁻¹) := by decide +kernel
theorem c19_1 : HasEvenCert (p19 * p1⁻¹) := by decide +kernel
theorem c19_2 : HasEvenCert (p19 * p2⁻¹) := by decide +kernel
theorem c19_3 : HasEvenCert (p19 * p3⁻¹) := by decide +kernel
theorem c19_4 : HasEvenCert (p19 * p4⁻¹) := by decide +kernel
theorem c19_5 : HasEvenCert (p19 * p5⁻¹) := by decide +kernel
theorem c19_6 : HasEvenCert (p19 * p6⁻¹) := by decide +kernel
theorem c19_7 : HasEvenCert (p19 * p7⁻¹) := by decide +kernel
theorem c19_8 : HasEvenCert (p19 * p8⁻¹) := by decide +kernel
theorem c19_9 : HasEvenCert (p19 * p9⁻¹) := by decide +kernel
theorem c19_10 : HasEvenCert (p19 * p10⁻¹) := by decide +kernel
theorem c19_11 : HasEvenCert (p19 * p11⁻¹) := by decide +kernel
theorem c19_12 : HasEvenCert (p19 * p12⁻¹) := by decide +kernel
theorem c19_13 : HasEvenCert (p19 * p13⁻¹) := by decide +kernel
theorem c19_14 : HasEvenCert (p19 * p14⁻¹) := by decide +kernel
theorem c19_15 : HasEvenCert (p19 * p15⁻¹) := by decide +kernel
theorem c19_16 : HasEvenCert (p19 * p16⁻¹) := by decide +kernel
theorem c19_17 : HasEvenCert (p19 * p17⁻¹) := by decide +kernel
theorem c19_18 : HasEvenCert (p19 * p18⁻¹) := by decide +kernel
theorem c19_20 : HasEvenCert (p19 * p20⁻¹) := by decide +kernel
theorem c19_21 : HasEvenCert (p19 * p21⁻¹) := by decide +kernel
theorem c19_22 : HasEvenCert (p19 * p22⁻¹) := by decide +kernel
theorem c19_23 : HasEvenCert (p19 * p23⁻¹) := by decide +kernel
theorem c19_24 : HasEvenCert (p19 * p24⁻¹) := by decide +kernel
theorem c19_25 : HasEvenCert (p19 * p25⁻¹) := by decide +kernel
theorem c19_26 : HasEvenCert (p19 * p26⁻¹) := by decide +kernel
theorem c19_27 : HasEvenCert (p19 * p27⁻¹) := by decide +kernel
theorem c19_28 : HasEvenCert (p19 * p28⁻¹) := by decide +kernel
theorem c19_29 : HasEvenCert (p19 * p29⁻¹) := by decide +kernel
theorem c19_30 : HasEvenCert (p19 * p30⁻¹) := by decide +kernel
theorem c19_31 : HasEvenCert (p19 * p31⁻¹) := by decide +kernel
theorem c20_0 : HasEvenCert (p20 * p0⁻¹) := by decide +kernel
theorem c20_1 : HasEvenCert (p20 * p1⁻¹) := by decide +kernel
theorem c20_2 : HasEvenCert (p20 * p2⁻¹) := by decide +kernel
theorem c20_3 : HasEvenCert (p20 * p3⁻¹) := by decide +kernel
theorem c20_4 : HasEvenCert (p20 * p4⁻¹) := by decide +kernel
theorem c20_5 : HasEvenCert (p20 * p5⁻¹) := by decide +kernel
theorem c20_6 : HasEvenCert (p20 * p6⁻¹) := by decide +kernel
theorem c20_7 : HasEvenCert (p20 * p7⁻¹) := by decide +kernel
theorem c20_8 : HasEvenCert (p20 * p8⁻¹) := by decide +kernel
theorem c20_9 : HasEvenCert (p20 * p9⁻¹) := by decide +kernel
theorem c20_10 : HasEvenCert (p20 * p10⁻¹) := by decide +kernel
theorem c20_11 : HasEvenCert (p20 * p11⁻¹) := by decide +kernel
theorem c20_12 : HasEvenCert (p20 * p12⁻¹) := by decide +kernel
theorem c20_13 : HasEvenCert (p20 * p13⁻¹) := by decide +kernel
theorem c20_14 : HasEvenCert (p20 * p14⁻¹) := by decide +kernel
theorem c20_15 : HasEvenCert (p20 * p15⁻¹) := by decide +kernel
theorem c20_16 : HasEvenCert (p20 * p16⁻¹) := by decide +kernel
theorem c20_17 : HasEvenCert (p20 * p17⁻¹) := by decide +kernel
theorem c20_18 : HasEvenCert (p20 * p18⁻¹) := by decide +kernel
theorem c20_19 : HasEvenCert (p20 * p19⁻¹) := by decide +kernel
theorem c20_21 : HasEvenCert (p20 * p21⁻¹) := by decide +kernel
theorem c20_22 : HasEvenCert (p20 * p22⁻¹) := by decide +kernel
theorem c20_23 : HasEvenCert (p20 * p23⁻¹) := by decide +kernel
theorem c20_24 : HasEvenCert (p20 * p24⁻¹) := by decide +kernel
theorem c20_25 : HasEvenCert (p20 * p25⁻¹) := by decide +kernel
theorem c20_26 : HasEvenCert (p20 * p26⁻¹) := by decide +kernel
theorem c20_27 : HasEvenCert (p20 * p27⁻¹) := by decide +kernel
theorem c20_28 : HasEvenCert (p20 * p28⁻¹) := by decide +kernel
theorem c20_29 : HasEvenCert (p20 * p29⁻¹) := by decide +kernel
theorem c20_30 : HasEvenCert (p20 * p30⁻¹) := by decide +kernel
theorem c20_31 : HasEvenCert (p20 * p31⁻¹) := by decide +kernel
theorem c21_0 : HasEvenCert (p21 * p0⁻¹) := by decide +kernel
theorem c21_1 : HasEvenCert (p21 * p1⁻¹) := by decide +kernel
theorem c21_2 : HasEvenCert (p21 * p2⁻¹) := by decide +kernel
theorem c21_3 : HasEvenCert (p21 * p3⁻¹) := by decide +kernel
theorem c21_4 : HasEvenCert (p21 * p4⁻¹) := by decide +kernel
theorem c21_5 : HasEvenCert (p21 * p5⁻¹) := by decide +kernel
theorem c21_6 : HasEvenCert (p21 * p6⁻¹) := by decide +kernel
theorem c21_7 : HasEvenCert (p21 * p7⁻¹) := by decide +kernel
theorem c21_8 : HasEvenCert (p21 * p8⁻¹) := by decide +kernel
theorem c21_9 : HasEvenCert (p21 * p9⁻¹) := by decide +kernel
theorem c21_10 : HasEvenCert (p21 * p10⁻¹) := by decide +kernel
theorem c21_11 : HasEvenCert (p21 * p11⁻¹) := by decide +kernel
theorem c21_12 : HasEvenCert (p21 * p12⁻¹) := by decide +kernel
theorem c21_13 : HasEvenCert (p21 * p13⁻¹) := by decide +kernel
theorem c21_14 : HasEvenCert (p21 * p14⁻¹) := by decide +kernel
theorem c21_15 : HasEvenCert (p21 * p15⁻¹) := by decide +kernel
theorem c21_16 : HasEvenCert (p21 * p16⁻¹) := by decide +kernel
theorem c21_17 : HasEvenCert (p21 * p17⁻¹) := by decide +kernel
theorem c21_18 : HasEvenCert (p21 * p18⁻¹) := by decide +kernel
theorem c21_19 : HasEvenCert (p21 * p19⁻¹) := by decide +kernel
theorem c21_20 : HasEvenCert (p21 * p20⁻¹) := by decide +kernel
theorem c21_22 : HasEvenCert (p21 * p22⁻¹) := by decide +kernel
theorem c21_23 : HasEvenCert (p21 * p23⁻¹) := by decide +kernel
theorem c21_24 : HasEvenCert (p21 * p24⁻¹) := by decide +kernel
theorem c21_25 : HasEvenCert (p21 * p25⁻¹) := by decide +kernel
theorem c21_26 : HasEvenCert (p21 * p26⁻¹) := by decide +kernel
theorem c21_27 : HasEvenCert (p21 * p27⁻¹) := by decide +kernel
theorem c21_28 : HasEvenCert (p21 * p28⁻¹) := by decide +kernel
theorem c21_29 : HasEvenCert (p21 * p29⁻¹) := by decide +kernel
theorem c21_30 : HasEvenCert (p21 * p30⁻¹) := by decide +kernel
theorem c21_31 : HasEvenCert (p21 * p31⁻¹) := by decide +kernel
theorem c22_0 : HasEvenCert (p22 * p0⁻¹) := by decide +kernel
theorem c22_1 : HasEvenCert (p22 * p1⁻¹) := by decide +kernel
theorem c22_2 : HasEvenCert (p22 * p2⁻¹) := by decide +kernel
theorem c22_3 : HasEvenCert (p22 * p3⁻¹) := by decide +kernel
theorem c22_4 : HasEvenCert (p22 * p4⁻¹) := by decide +kernel
theorem c22_5 : HasEvenCert (p22 * p5⁻¹) := by decide +kernel
theorem c22_6 : HasEvenCert (p22 * p6⁻¹) := by decide +kernel
theorem c22_7 : HasEvenCert (p22 * p7⁻¹) := by decide +kernel
theorem c22_8 : HasEvenCert (p22 * p8⁻¹) := by decide +kernel
theorem c22_9 : HasEvenCert (p22 * p9⁻¹) := by decide +kernel
theorem c22_10 : HasEvenCert (p22 * p10⁻¹) := by decide +kernel
theorem c22_11 : HasEvenCert (p22 * p11⁻¹) := by decide +kernel
theorem c22_12 : HasEvenCert (p22 * p12⁻¹) := by decide +kernel
theorem c22_13 : HasEvenCert (p22 * p13⁻¹) := by decide +kernel
theorem c22_14 : HasEvenCert (p22 * p14⁻¹) := by decide +kernel
theorem c22_15 : HasEvenCert (p22 * p15⁻¹) := by decide +kernel
theorem c22_16 : HasEvenCert (p22 * p16⁻¹) := by decide +kernel
theorem c22_17 : HasEvenCert (p22 * p17⁻¹) := by decide +kernel
theorem c22_18 : HasEvenCert (p22 * p18⁻¹) := by decide +kernel
theorem c22_19 : HasEvenCert (p22 * p19⁻¹) := by decide +kernel
theorem c22_20 : HasEvenCert (p22 * p20⁻¹) := by decide +kernel
theorem c22_21 : HasEvenCert (p22 * p21⁻¹) := by decide +kernel
theorem c22_23 : HasEvenCert (p22 * p23⁻¹) := by decide +kernel
theorem c22_24 : HasEvenCert (p22 * p24⁻¹) := by decide +kernel
theorem c22_25 : HasEvenCert (p22 * p25⁻¹) := by decide +kernel
theorem c22_26 : HasEvenCert (p22 * p26⁻¹) := by decide +kernel
theorem c22_27 : HasEvenCert (p22 * p27⁻¹) := by decide +kernel
theorem c22_28 : HasEvenCert (p22 * p28⁻¹) := by decide +kernel
theorem c22_29 : HasEvenCert (p22 * p29⁻¹) := by decide +kernel
theorem c22_30 : HasEvenCert (p22 * p30⁻¹) := by decide +kernel
theorem c22_31 : HasEvenCert (p22 * p31⁻¹) := by decide +kernel
theorem c23_0 : HasEvenCert (p23 * p0⁻¹) := by decide +kernel
theorem c23_1 : HasEvenCert (p23 * p1⁻¹) := by decide +kernel
theorem c23_2 : HasEvenCert (p23 * p2⁻¹) := by decide +kernel
theorem c23_3 : HasEvenCert (p23 * p3⁻¹) := by decide +kernel
theorem c23_4 : HasEvenCert (p23 * p4⁻¹) := by decide +kernel
theorem c23_5 : HasEvenCert (p23 * p5⁻¹) := by decide +kernel
theorem c23_6 : HasEvenCert (p23 * p6⁻¹) := by decide +kernel
theorem c23_7 : HasEvenCert (p23 * p7⁻¹) := by decide +kernel
theorem c23_8 : HasEvenCert (p23 * p8⁻¹) := by decide +kernel
theorem c23_9 : HasEvenCert (p23 * p9⁻¹) := by decide +kernel
theorem c23_10 : HasEvenCert (p23 * p10⁻¹) := by decide +kernel
theorem c23_11 : HasEvenCert (p23 * p11⁻¹) := by decide +kernel
theorem c23_12 : HasEvenCert (p23 * p12⁻¹) := by decide +kernel
theorem c23_13 : HasEvenCert (p23 * p13⁻¹) := by decide +kernel
theorem c23_14 : HasEvenCert (p23 * p14⁻¹) := by decide +kernel
theorem c23_15 : HasEvenCert (p23 * p15⁻¹) := by decide +kernel
theorem c23_16 : HasEvenCert (p23 * p16⁻¹) := by decide +kernel
theorem c23_17 : HasEvenCert (p23 * p17⁻¹) := by decide +kernel
theorem c23_18 : HasEvenCert (p23 * p18⁻¹) := by decide +kernel
theorem c23_19 : HasEvenCert (p23 * p19⁻¹) := by decide +kernel
theorem c23_20 : HasEvenCert (p23 * p20⁻¹) := by decide +kernel
theorem c23_21 : HasEvenCert (p23 * p21⁻¹) := by decide +kernel
theorem c23_22 : HasEvenCert (p23 * p22⁻¹) := by decide +kernel
theorem c23_24 : HasEvenCert (p23 * p24⁻¹) := by decide +kernel
theorem c23_25 : HasEvenCert (p23 * p25⁻¹) := by decide +kernel
theorem c23_26 : HasEvenCert (p23 * p26⁻¹) := by decide +kernel
theorem c23_27 : HasEvenCert (p23 * p27⁻¹) := by decide +kernel
theorem c23_28 : HasEvenCert (p23 * p28⁻¹) := by decide +kernel
theorem c23_29 : HasEvenCert (p23 * p29⁻¹) := by decide +kernel
theorem c23_30 : HasEvenCert (p23 * p30⁻¹) := by decide +kernel
theorem c23_31 : HasEvenCert (p23 * p31⁻¹) := by decide +kernel
theorem c24_0 : HasEvenCert (p24 * p0⁻¹) := by decide +kernel
theorem c24_1 : HasEvenCert (p24 * p1⁻¹) := by decide +kernel
theorem c24_2 : HasEvenCert (p24 * p2⁻¹) := by decide +kernel
theorem c24_3 : HasEvenCert (p24 * p3⁻¹) := by decide +kernel
theorem c24_4 : HasEvenCert (p24 * p4⁻¹) := by decide +kernel
theorem c24_5 : HasEvenCert (p24 * p5⁻¹) := by decide +kernel
theorem c24_6 : HasEvenCert (p24 * p6⁻¹) := by decide +kernel
theorem c24_7 : HasEvenCert (p24 * p7⁻¹) := by decide +kernel
theorem c24_8 : HasEvenCert (p24 * p8⁻¹) := by decide +kernel
theorem c24_9 : HasEvenCert (p24 * p9⁻¹) := by decide +kernel
theorem c24_10 : HasEvenCert (p24 * p10⁻¹) := by decide +kernel
theorem c24_11 : HasEvenCert (p24 * p11⁻¹) := by decide +kernel
theorem c24_12 : HasEvenCert (p24 * p12⁻¹) := by decide +kernel
theorem c24_13 : HasEvenCert (p24 * p13⁻¹) := by decide +kernel
theorem c24_14 : HasEvenCert (p24 * p14⁻¹) := by decide +kernel
theorem c24_15 : HasEvenCert (p24 * p15⁻¹) := by decide +kernel
theorem c24_16 : HasEvenCert (p24 * p16⁻¹) := by decide +kernel
theorem c24_17 : HasEvenCert (p24 * p17⁻¹) := by decide +kernel
theorem c24_18 : HasEvenCert (p24 * p18⁻¹) := by decide +kernel
theorem c24_19 : HasEvenCert (p24 * p19⁻¹) := by decide +kernel
theorem c24_20 : HasEvenCert (p24 * p20⁻¹) := by decide +kernel
theorem c24_21 : HasEvenCert (p24 * p21⁻¹) := by decide +kernel
theorem c24_22 : HasEvenCert (p24 * p22⁻¹) := by decide +kernel
theorem c24_23 : HasEvenCert (p24 * p23⁻¹) := by decide +kernel
theorem c24_25 : HasEvenCert (p24 * p25⁻¹) := by decide +kernel
theorem c24_26 : HasEvenCert (p24 * p26⁻¹) := by decide +kernel
theorem c24_27 : HasEvenCert (p24 * p27⁻¹) := by decide +kernel
theorem c24_28 : HasEvenCert (p24 * p28⁻¹) := by decide +kernel
theorem c24_29 : HasEvenCert (p24 * p29⁻¹) := by decide +kernel
theorem c24_30 : HasEvenCert (p24 * p30⁻¹) := by decide +kernel
theorem c24_31 : HasEvenCert (p24 * p31⁻¹) := by decide +kernel
theorem c25_0 : HasEvenCert (p25 * p0⁻¹) := by decide +kernel
theorem c25_1 : HasEvenCert (p25 * p1⁻¹) := by decide +kernel
theorem c25_2 : HasEvenCert (p25 * p2⁻¹) := by decide +kernel
theorem c25_3 : HasEvenCert (p25 * p3⁻¹) := by decide +kernel
theorem c25_4 : HasEvenCert (p25 * p4⁻¹) := by decide +kernel
theorem c25_5 : HasEvenCert (p25 * p5⁻¹) := by decide +kernel
theorem c25_6 : HasEvenCert (p25 * p6⁻¹) := by decide +kernel
theorem c25_7 : HasEvenCert (p25 * p7⁻¹) := by decide +kernel
theorem c25_8 : HasEvenCert (p25 * p8⁻¹) := by decide +kernel
theorem c25_9 : HasEvenCert (p25 * p9⁻¹) := by decide +kernel
theorem c25_10 : HasEvenCert (p25 * p10⁻¹) := by decide +kernel
theorem c25_11 : HasEvenCert (p25 * p11⁻¹) := by decide +kernel
theorem c25_12 : HasEvenCert (p25 * p12⁻¹) := by decide +kernel
theorem c25_13 : HasEvenCert (p25 * p13⁻¹) := by decide +kernel
theorem c25_14 : HasEvenCert (p25 * p14⁻¹) := by decide +kernel
theorem c25_15 : HasEvenCert (p25 * p15⁻¹) := by decide +kernel
theorem c25_16 : HasEvenCert (p25 * p16⁻¹) := by decide +kernel
theorem c25_17 : HasEvenCert (p25 * p17⁻¹) := by decide +kernel
theorem c25_18 : HasEvenCert (p25 * p18⁻¹) := by decide +kernel
theorem c25_19 : HasEvenCert (p25 * p19⁻¹) := by decide +kernel
theorem c25_20 : HasEvenCert (p25 * p20⁻¹) := by decide +kernel
theorem c25_21 : HasEvenCert (p25 * p21⁻¹) := by decide +kernel
theorem c25_22 : HasEvenCert (p25 * p22⁻¹) := by decide +kernel
theorem c25_23 : HasEvenCert (p25 * p23⁻¹) := by decide +kernel
theorem c25_24 : HasEvenCert (p25 * p24⁻¹) := by decide +kernel
theorem c25_26 : HasEvenCert (p25 * p26⁻¹) := by decide +kernel
theorem c25_27 : HasEvenCert (p25 * p27⁻¹) := by decide +kernel
theorem c25_28 : HasEvenCert (p25 * p28⁻¹) := by decide +kernel
theorem c25_29 : HasEvenCert (p25 * p29⁻¹) := by decide +kernel
theorem c25_30 : HasEvenCert (p25 * p30⁻¹) := by decide +kernel
theorem c25_31 : HasEvenCert (p25 * p31⁻¹) := by decide +kernel
theorem c26_0 : HasEvenCert (p26 * p0⁻¹) := by decide +kernel
theorem c26_1 : HasEvenCert (p26 * p1⁻¹) := by decide +kernel
theorem c26_2 : HasEvenCert (p26 * p2⁻¹) := by decide +kernel
theorem c26_3 : HasEvenCert (p26 * p3⁻¹) := by decide +kernel
theorem c26_4 : HasEvenCert (p26 * p4⁻¹) := by decide +kernel
theorem c26_5 : HasEvenCert (p26 * p5⁻¹) := by decide +kernel
theorem c26_6 : HasEvenCert (p26 * p6⁻¹) := by decide +kernel
theorem c26_7 : HasEvenCert (p26 * p7⁻¹) := by decide +kernel
theorem c26_8 : HasEvenCert (p26 * p8⁻¹) := by decide +kernel
theorem c26_9 : HasEvenCert (p26 * p9⁻¹) := by decide +kernel
theorem c26_10 : HasEvenCert (p26 * p10⁻¹) := by decide +kernel
theorem c26_11 : HasEvenCert (p26 * p11⁻¹) := by decide +kernel
theorem c26_12 : HasEvenCert (p26 * p12⁻¹) := by decide +kernel
theorem c26_13 : HasEvenCert (p26 * p13⁻¹) := by decide +kernel
theorem c26_14 : HasEvenCert (p26 * p14⁻¹) := by decide +kernel
theorem c26_15 : HasEvenCert (p26 * p15⁻¹) := by decide +kernel
theorem c26_16 : HasEvenCert (p26 * p16⁻¹) := by decide +kernel
theorem c26_17 : HasEvenCert (p26 * p17⁻¹) := by decide +kernel
theorem c26_18 : HasEvenCert (p26 * p18⁻¹) := by decide +kernel
theorem c26_19 : HasEvenCert (p26 * p19⁻¹) := by decide +kernel
theorem c26_20 : HasEvenCert (p26 * p20⁻¹) := by decide +kernel
theorem c26_21 : HasEvenCert (p26 * p21⁻¹) := by decide +kernel
theorem c26_22 : HasEvenCert (p26 * p22⁻¹) := by decide +kernel
theorem c26_23 : HasEvenCert (p26 * p23⁻¹) := by decide +kernel
theorem c26_24 : HasEvenCert (p26 * p24⁻¹) := by decide +kernel
theorem c26_25 : HasEvenCert (p26 * p25⁻¹) := by decide +kernel
theorem c26_27 : HasEvenCert (p26 * p27⁻¹) := by decide +kernel
theorem c26_28 : HasEvenCert (p26 * p28⁻¹) := by decide +kernel
theorem c26_29 : HasEvenCert (p26 * p29⁻¹) := by decide +kernel
theorem c26_30 : HasEvenCert (p26 * p30⁻¹) := by decide +kernel
theorem c26_31 : HasEvenCert (p26 * p31⁻¹) := by decide +kernel
theorem c27_0 : HasEvenCert (p27 * p0⁻¹) := by decide +kernel
theorem c27_1 : HasEvenCert (p27 * p1⁻¹) := by decide +kernel
theorem c27_2 : HasEvenCert (p27 * p2⁻¹) := by decide +kernel
theorem c27_3 : HasEvenCert (p27 * p3⁻¹) := by decide +kernel
theorem c27_4 : HasEvenCert (p27 * p4⁻¹) := by decide +kernel
theorem c27_5 : HasEvenCert (p27 * p5⁻¹) := by decide +kernel
theorem c27_6 : HasEvenCert (p27 * p6⁻¹) := by decide +kernel
theorem c27_7 : HasEvenCert (p27 * p7⁻¹) := by decide +kernel
theorem c27_8 : HasEvenCert (p27 * p8⁻¹) := by decide +kernel
theorem c27_9 : HasEvenCert (p27 * p9⁻¹) := by decide +kernel
theorem c27_10 : HasEvenCert (p27 * p10⁻¹) := by decide +kernel
theorem c27_11 : HasEvenCert (p27 * p11⁻¹) := by decide +kernel
theorem c27_12 : HasEvenCert (p27 * p12⁻¹) := by decide +kernel
theorem c27_13 : HasEvenCert (p27 * p13⁻¹) := by decide +kernel
theorem c27_14 : HasEvenCert (p27 * p14⁻¹) := by decide +kernel
theorem c27_15 : HasEvenCert (p27 * p15⁻¹) := by decide +kernel
theorem c27_16 : HasEvenCert (p27 * p16⁻¹) := by decide +kernel
theorem c27_17 : HasEvenCert (p27 * p17⁻¹) := by decide +kernel
theorem c27_18 : HasEvenCert (p27 * p18⁻¹) := by decide +kernel
theorem c27_19 : HasEvenCert (p27 * p19⁻¹) := by decide +kernel
theorem c27_20 : HasEvenCert (p27 * p20⁻¹) := by decide +kernel
theorem c27_21 : HasEvenCert (p27 * p21⁻¹) := by decide +kernel
theorem c27_22 : HasEvenCert (p27 * p22⁻¹) := by decide +kernel
theorem c27_23 : HasEvenCert (p27 * p23⁻¹) := by decide +kernel
theorem c27_24 : HasEvenCert (p27 * p24⁻¹) := by decide +kernel
theorem c27_25 : HasEvenCert (p27 * p25⁻¹) := by decide +kernel
theorem c27_26 : HasEvenCert (p27 * p26⁻¹) := by decide +kernel
theorem c27_28 : HasEvenCert (p27 * p28⁻¹) := by decide +kernel
theorem c27_29 : HasEvenCert (p27 * p29⁻¹) := by decide +kernel
theorem c27_30 : HasEvenCert (p27 * p30⁻¹) := by decide +kernel
theorem c27_31 : HasEvenCert (p27 * p31⁻¹) := by decide +kernel
theorem c28_0 : HasEvenCert (p28 * p0⁻¹) := by decide +kernel
theorem c28_1 : HasEvenCert (p28 * p1⁻¹) := by decide +kernel
theorem c28_2 : HasEvenCert (p28 * p2⁻¹) := by decide +kernel
theorem c28_3 : HasEvenCert (p28 * p3⁻¹) := by decide +kernel
theorem c28_4 : HasEvenCert (p28 * p4⁻¹) := by decide +kernel
theorem c28_5 : HasEvenCert (p28 * p5⁻¹) := by decide +kernel
theorem c28_6 : HasEvenCert (p28 * p6⁻¹) := by decide +kernel
theorem c28_7 : HasEvenCert (p28 * p7⁻¹) := by decide +kernel
theorem c28_8 : HasEvenCert (p28 * p8⁻¹) := by decide +kernel
theorem c28_9 : HasEvenCert (p28 * p9⁻¹) := by decide +kernel
theorem c28_10 : HasEvenCert (p28 * p10⁻¹) := by decide +kernel
theorem c28_11 : HasEvenCert (p28 * p11⁻¹) := by decide +kernel
theorem c28_12 : HasEvenCert (p28 * p12⁻¹) := by decide +kernel
theorem c28_13 : HasEvenCert (p28 * p13⁻¹) := by decide +kernel
theorem c28_14 : HasEvenCert (p28 * p14⁻¹) := by decide +kernel
theorem c28_15 : HasEvenCert (p28 * p15⁻¹) := by decide +kernel
theorem c28_16 : HasEvenCert (p28 * p16⁻¹) := by decide +kernel
theorem c28_17 : HasEvenCert (p28 * p17⁻¹) := by decide +kernel
theorem c28_18 : HasEvenCert (p28 * p18⁻¹) := by decide +kernel
theorem c28_19 : HasEvenCert (p28 * p19⁻¹) := by decide +kernel
theorem c28_20 : HasEvenCert (p28 * p20⁻¹) := by decide +kernel
theorem c28_21 : HasEvenCert (p28 * p21⁻¹) := by decide +kernel
theorem c28_22 : HasEvenCert (p28 * p22⁻¹) := by decide +kernel
theorem c28_23 : HasEvenCert (p28 * p23⁻¹) := by decide +kernel
theorem c28_24 : HasEvenCert (p28 * p24⁻¹) := by decide +kernel
theorem c28_25 : HasEvenCert (p28 * p25⁻¹) := by decide +kernel
theorem c28_26 : HasEvenCert (p28 * p26⁻¹) := by decide +kernel
theorem c28_27 : HasEvenCert (p28 * p27⁻¹) := by decide +kernel
theorem c28_29 : HasEvenCert (p28 * p29⁻¹) := by decide +kernel
theorem c28_30 : HasEvenCert (p28 * p30⁻¹) := by decide +kernel
theorem c28_31 : HasEvenCert (p28 * p31⁻¹) := by decide +kernel
theorem c29_0 : HasEvenCert (p29 * p0⁻¹) := by decide +kernel
theorem c29_1 : HasEvenCert (p29 * p1⁻¹) := by decide +kernel
theorem c29_2 : HasEvenCert (p29 * p2⁻¹) := by decide +kernel
theorem c29_3 : HasEvenCert (p29 * p3⁻¹) := by decide +kernel
theorem c29_4 : HasEvenCert (p29 * p4⁻¹) := by decide +kernel
theorem c29_5 : HasEvenCert (p29 * p5⁻¹) := by decide +kernel
theorem c29_6 : HasEvenCert (p29 * p6⁻¹) := by decide +kernel
theorem c29_7 : HasEvenCert (p29 * p7⁻¹) := by decide +kernel
theorem c29_8 : HasEvenCert (p29 * p8⁻¹) := by decide +kernel
theorem c29_9 : HasEvenCert (p29 * p9⁻¹) := by decide +kernel
theorem c29_10 : HasEvenCert (p29 * p10⁻¹) := by decide +kernel
theorem c29_11 : HasEvenCert (p29 * p11⁻¹) := by decide +kernel
theorem c29_12 : HasEvenCert (p29 * p12⁻¹) := by decide +kernel
theorem c29_13 : HasEvenCert (p29 * p13⁻¹) := by decide +kernel
theorem c29_14 : HasEvenCert (p29 * p14⁻¹) := by decide +kernel
theorem c29_15 : HasEvenCert (p29 * p15⁻¹) := by decide +kernel
theorem c29_16 : HasEvenCert (p29 * p16⁻¹) := by decide +kernel
theorem c29_17 : HasEvenCert (p29 * p17⁻¹) := by decide +kernel
theorem c29_18 : HasEvenCert (p29 * p18⁻¹) := by decide +kernel
theorem c29_19 : HasEvenCert (p29 * p19⁻¹) := by decide +kernel
theorem c29_20 : HasEvenCert (p29 * p20⁻¹) := by decide +kernel
theorem c29_21 : HasEvenCert (p29 * p21⁻¹) := by decide +kernel
theorem c29_22 : HasEvenCert (p29 * p22⁻¹) := by decide +kernel
theorem c29_23 : HasEvenCert (p29 * p23⁻¹) := by decide +kernel
theorem c29_24 : HasEvenCert (p29 * p24⁻¹) := by decide +kernel
theorem c29_25 : HasEvenCert (p29 * p25⁻¹) := by decide +kernel
theorem c29_26 : HasEvenCert (p29 * p26⁻¹) := by decide +kernel
theorem c29_27 : HasEvenCert (p29 * p27⁻¹) := by decide +kernel
theorem c29_28 : HasEvenCert (p29 * p28⁻¹) := by decide +kernel
theorem c29_30 : HasEvenCert (p29 * p30⁻¹) := by decide +kernel
theorem c29_31 : HasEvenCert (p29 * p31⁻¹) := by decide +kernel
theorem c30_0 : HasEvenCert (p30 * p0⁻¹) := by decide +kernel
theorem c30_1 : HasEvenCert (p30 * p1⁻¹) := by decide +kernel
theorem c30_2 : HasEvenCert (p30 * p2⁻¹) := by decide +kernel
theorem c30_3 : HasEvenCert (p30 * p3⁻¹) := by decide +kernel
theorem c30_4 : HasEvenCert (p30 * p4⁻¹) := by decide +kernel
theorem c30_5 : HasEvenCert (p30 * p5⁻¹) := by decide +kernel
theorem c30_6 : HasEvenCert (p30 * p6⁻¹) := by decide +kernel
theorem c30_7 : HasEvenCert (p30 * p7⁻¹) := by decide +kernel
theorem c30_8 : HasEvenCert (p30 * p8⁻¹) := by decide +kernel
theorem c30_9 : HasEvenCert (p30 * p9⁻¹) := by decide +kernel
theorem c30_10 : HasEvenCert (p30 * p10⁻¹) := by decide +kernel
theorem c30_11 : HasEvenCert (p30 * p11⁻¹) := by decide +kernel
theorem c30_12 : HasEvenCert (p30 * p12⁻¹) := by decide +kernel
theorem c30_13 : HasEvenCert (p30 * p13⁻¹) := by decide +kernel
theorem c30_14 : HasEvenCert (p30 * p14⁻¹) := by decide +kernel
theorem c30_15 : HasEvenCert (p30 * p15⁻¹) := by decide +kernel
theorem c30_16 : HasEvenCert (p30 * p16⁻¹) := by decide +kernel
theorem c30_17 : HasEvenCert (p30 * p17⁻¹) := by decide +kernel
theorem c30_18 : HasEvenCert (p30 * p18⁻¹) := by decide +kernel
theorem c30_19 : HasEvenCert (p30 * p19⁻¹) := by decide +kernel
theorem c30_20 : HasEvenCert (p30 * p20⁻¹) := by decide +kernel
theorem c30_21 : HasEvenCert (p30 * p21⁻¹) := by decide +kernel
theorem c30_22 : HasEvenCert (p30 * p22⁻¹) := by decide +kernel
theorem c30_23 : HasEvenCert (p30 * p23⁻¹) := by decide +kernel
theorem c30_24 : HasEvenCert (p30 * p24⁻¹) := by decide +kernel
theorem c30_25 : HasEvenCert (p30 * p25⁻¹) := by decide +kernel
theorem c30_26 : HasEvenCert (p30 * p26⁻¹) := by decide +kernel
theorem c30_27 : HasEvenCert (p30 * p27⁻¹) := by decide +kernel
theorem c30_28 : HasEvenCert (p30 * p28⁻¹) := by decide +kernel
theorem c30_29 : HasEvenCert (p30 * p29⁻¹) := by decide +kernel
theorem c30_31 : HasEvenCert (p30 * p31⁻¹) := by decide +kernel
theorem c31_0 : HasEvenCert (p31 * p0⁻¹) := by decide +kernel
theorem c31_1 : HasEvenCert (p31 * p1⁻¹) := by decide +kernel
theorem c31_2 : HasEvenCert (p31 * p2⁻¹) := by decide +kernel
theorem c31_3 : HasEvenCert (p31 * p3⁻¹) := by decide +kernel
theorem c31_4 : HasEvenCert (p31 * p4⁻¹) := by decide +kernel
theorem c31_5 : HasEvenCert (p31 * p5⁻¹) := by decide +kernel
theorem c31_6 : HasEvenCert (p31 * p6⁻¹) := by decide +kernel
theorem c31_7 : HasEvenCert (p31 * p7⁻¹) := by decide +kernel
theorem c31_8 : HasEvenCert (p31 * p8⁻¹) := by decide +kernel
theorem c31_9 : HasEvenCert (p31 * p9⁻¹) := by decide +kernel
theorem c31_10 : HasEvenCert (p31 * p10⁻¹) := by decide +kernel
theorem c31_11 : HasEvenCert (p31 * p11⁻¹) := by decide +kernel
theorem c31_12 : HasEvenCert (p31 * p12⁻¹) := by decide +kernel
theorem c31_13 : HasEvenCert (p31 * p13⁻¹) := by decide +kernel
theorem c31_14 : HasEvenCert (p31 * p14⁻¹) := by decide +kernel
theorem c31_15 : HasEvenCert (p31 * p15⁻¹) := by decide +kernel
theorem c31_16 : HasEvenCert (p31 * p16⁻¹) := by decide +kernel
theorem c31_17 : HasEvenCert (p31 * p17⁻¹) := by decide +kernel
theorem c31_18 : HasEvenCert (p31 * p18⁻¹) := by decide +kernel
theorem c31_19 : HasEvenCert (p31 * p19⁻¹) := by decide +kernel
theorem c31_20 : HasEvenCert (p31 * p20⁻¹) := by decide +kernel
theorem c31_21 : HasEvenCert (p31 * p21⁻¹) := by decide +kernel
theorem c31_22 : HasEvenCert (p31 * p22⁻¹) := by decide +kernel
theorem c31_23 : HasEvenCert (p31 * p23⁻¹) := by decide +kernel
theorem c31_24 : HasEvenCert (p31 * p24⁻¹) := by decide +kernel
theorem c31_25 : HasEvenCert (p31 * p25⁻¹) := by decide +kernel
theorem c31_26 : HasEvenCert (p31 * p26⁻¹) := by decide +kernel
theorem c31_27 : HasEvenCert (p31 * p27⁻¹) := by decide +kernel
theorem c31_28 : HasEvenCert (p31 * p28⁻¹) := by decide +kernel
theorem c31_29 : HasEvenCert (p31 * p29⁻¹) := by decide +kernel
theorem c31_30 : HasEvenCert (p31 * p30⁻¹) := by decide +kernel

theorem row0 : ∀ π ∈ familyList, p0 ≠ π → HasEvenCert (p0 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c0_1,
    List.forall_mem_cons.2 ⟨fun _ => c0_2,
    List.forall_mem_cons.2 ⟨fun _ => c0_3,
    List.forall_mem_cons.2 ⟨fun _ => c0_4,
    List.forall_mem_cons.2 ⟨fun _ => c0_5,
    List.forall_mem_cons.2 ⟨fun _ => c0_6,
    List.forall_mem_cons.2 ⟨fun _ => c0_7,
    List.forall_mem_cons.2 ⟨fun _ => c0_8,
    List.forall_mem_cons.2 ⟨fun _ => c0_9,
    List.forall_mem_cons.2 ⟨fun _ => c0_10,
    List.forall_mem_cons.2 ⟨fun _ => c0_11,
    List.forall_mem_cons.2 ⟨fun _ => c0_12,
    List.forall_mem_cons.2 ⟨fun _ => c0_13,
    List.forall_mem_cons.2 ⟨fun _ => c0_14,
    List.forall_mem_cons.2 ⟨fun _ => c0_15,
    List.forall_mem_cons.2 ⟨fun _ => c0_16,
    List.forall_mem_cons.2 ⟨fun _ => c0_17,
    List.forall_mem_cons.2 ⟨fun _ => c0_18,
    List.forall_mem_cons.2 ⟨fun _ => c0_19,
    List.forall_mem_cons.2 ⟨fun _ => c0_20,
    List.forall_mem_cons.2 ⟨fun _ => c0_21,
    List.forall_mem_cons.2 ⟨fun _ => c0_22,
    List.forall_mem_cons.2 ⟨fun _ => c0_23,
    List.forall_mem_cons.2 ⟨fun _ => c0_24,
    List.forall_mem_cons.2 ⟨fun _ => c0_25,
    List.forall_mem_cons.2 ⟨fun _ => c0_26,
    List.forall_mem_cons.2 ⟨fun _ => c0_27,
    List.forall_mem_cons.2 ⟨fun _ => c0_28,
    List.forall_mem_cons.2 ⟨fun _ => c0_29,
    List.forall_mem_cons.2 ⟨fun _ => c0_30,
    List.forall_mem_cons.2 ⟨fun _ => c0_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row1 : ∀ π ∈ familyList, p1 ≠ π → HasEvenCert (p1 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c1_0,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c1_2,
    List.forall_mem_cons.2 ⟨fun _ => c1_3,
    List.forall_mem_cons.2 ⟨fun _ => c1_4,
    List.forall_mem_cons.2 ⟨fun _ => c1_5,
    List.forall_mem_cons.2 ⟨fun _ => c1_6,
    List.forall_mem_cons.2 ⟨fun _ => c1_7,
    List.forall_mem_cons.2 ⟨fun _ => c1_8,
    List.forall_mem_cons.2 ⟨fun _ => c1_9,
    List.forall_mem_cons.2 ⟨fun _ => c1_10,
    List.forall_mem_cons.2 ⟨fun _ => c1_11,
    List.forall_mem_cons.2 ⟨fun _ => c1_12,
    List.forall_mem_cons.2 ⟨fun _ => c1_13,
    List.forall_mem_cons.2 ⟨fun _ => c1_14,
    List.forall_mem_cons.2 ⟨fun _ => c1_15,
    List.forall_mem_cons.2 ⟨fun _ => c1_16,
    List.forall_mem_cons.2 ⟨fun _ => c1_17,
    List.forall_mem_cons.2 ⟨fun _ => c1_18,
    List.forall_mem_cons.2 ⟨fun _ => c1_19,
    List.forall_mem_cons.2 ⟨fun _ => c1_20,
    List.forall_mem_cons.2 ⟨fun _ => c1_21,
    List.forall_mem_cons.2 ⟨fun _ => c1_22,
    List.forall_mem_cons.2 ⟨fun _ => c1_23,
    List.forall_mem_cons.2 ⟨fun _ => c1_24,
    List.forall_mem_cons.2 ⟨fun _ => c1_25,
    List.forall_mem_cons.2 ⟨fun _ => c1_26,
    List.forall_mem_cons.2 ⟨fun _ => c1_27,
    List.forall_mem_cons.2 ⟨fun _ => c1_28,
    List.forall_mem_cons.2 ⟨fun _ => c1_29,
    List.forall_mem_cons.2 ⟨fun _ => c1_30,
    List.forall_mem_cons.2 ⟨fun _ => c1_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row2 : ∀ π ∈ familyList, p2 ≠ π → HasEvenCert (p2 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c2_0,
    List.forall_mem_cons.2 ⟨fun _ => c2_1,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c2_3,
    List.forall_mem_cons.2 ⟨fun _ => c2_4,
    List.forall_mem_cons.2 ⟨fun _ => c2_5,
    List.forall_mem_cons.2 ⟨fun _ => c2_6,
    List.forall_mem_cons.2 ⟨fun _ => c2_7,
    List.forall_mem_cons.2 ⟨fun _ => c2_8,
    List.forall_mem_cons.2 ⟨fun _ => c2_9,
    List.forall_mem_cons.2 ⟨fun _ => c2_10,
    List.forall_mem_cons.2 ⟨fun _ => c2_11,
    List.forall_mem_cons.2 ⟨fun _ => c2_12,
    List.forall_mem_cons.2 ⟨fun _ => c2_13,
    List.forall_mem_cons.2 ⟨fun _ => c2_14,
    List.forall_mem_cons.2 ⟨fun _ => c2_15,
    List.forall_mem_cons.2 ⟨fun _ => c2_16,
    List.forall_mem_cons.2 ⟨fun _ => c2_17,
    List.forall_mem_cons.2 ⟨fun _ => c2_18,
    List.forall_mem_cons.2 ⟨fun _ => c2_19,
    List.forall_mem_cons.2 ⟨fun _ => c2_20,
    List.forall_mem_cons.2 ⟨fun _ => c2_21,
    List.forall_mem_cons.2 ⟨fun _ => c2_22,
    List.forall_mem_cons.2 ⟨fun _ => c2_23,
    List.forall_mem_cons.2 ⟨fun _ => c2_24,
    List.forall_mem_cons.2 ⟨fun _ => c2_25,
    List.forall_mem_cons.2 ⟨fun _ => c2_26,
    List.forall_mem_cons.2 ⟨fun _ => c2_27,
    List.forall_mem_cons.2 ⟨fun _ => c2_28,
    List.forall_mem_cons.2 ⟨fun _ => c2_29,
    List.forall_mem_cons.2 ⟨fun _ => c2_30,
    List.forall_mem_cons.2 ⟨fun _ => c2_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row3 : ∀ π ∈ familyList, p3 ≠ π → HasEvenCert (p3 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c3_0,
    List.forall_mem_cons.2 ⟨fun _ => c3_1,
    List.forall_mem_cons.2 ⟨fun _ => c3_2,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c3_4,
    List.forall_mem_cons.2 ⟨fun _ => c3_5,
    List.forall_mem_cons.2 ⟨fun _ => c3_6,
    List.forall_mem_cons.2 ⟨fun _ => c3_7,
    List.forall_mem_cons.2 ⟨fun _ => c3_8,
    List.forall_mem_cons.2 ⟨fun _ => c3_9,
    List.forall_mem_cons.2 ⟨fun _ => c3_10,
    List.forall_mem_cons.2 ⟨fun _ => c3_11,
    List.forall_mem_cons.2 ⟨fun _ => c3_12,
    List.forall_mem_cons.2 ⟨fun _ => c3_13,
    List.forall_mem_cons.2 ⟨fun _ => c3_14,
    List.forall_mem_cons.2 ⟨fun _ => c3_15,
    List.forall_mem_cons.2 ⟨fun _ => c3_16,
    List.forall_mem_cons.2 ⟨fun _ => c3_17,
    List.forall_mem_cons.2 ⟨fun _ => c3_18,
    List.forall_mem_cons.2 ⟨fun _ => c3_19,
    List.forall_mem_cons.2 ⟨fun _ => c3_20,
    List.forall_mem_cons.2 ⟨fun _ => c3_21,
    List.forall_mem_cons.2 ⟨fun _ => c3_22,
    List.forall_mem_cons.2 ⟨fun _ => c3_23,
    List.forall_mem_cons.2 ⟨fun _ => c3_24,
    List.forall_mem_cons.2 ⟨fun _ => c3_25,
    List.forall_mem_cons.2 ⟨fun _ => c3_26,
    List.forall_mem_cons.2 ⟨fun _ => c3_27,
    List.forall_mem_cons.2 ⟨fun _ => c3_28,
    List.forall_mem_cons.2 ⟨fun _ => c3_29,
    List.forall_mem_cons.2 ⟨fun _ => c3_30,
    List.forall_mem_cons.2 ⟨fun _ => c3_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row4 : ∀ π ∈ familyList, p4 ≠ π → HasEvenCert (p4 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c4_0,
    List.forall_mem_cons.2 ⟨fun _ => c4_1,
    List.forall_mem_cons.2 ⟨fun _ => c4_2,
    List.forall_mem_cons.2 ⟨fun _ => c4_3,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c4_5,
    List.forall_mem_cons.2 ⟨fun _ => c4_6,
    List.forall_mem_cons.2 ⟨fun _ => c4_7,
    List.forall_mem_cons.2 ⟨fun _ => c4_8,
    List.forall_mem_cons.2 ⟨fun _ => c4_9,
    List.forall_mem_cons.2 ⟨fun _ => c4_10,
    List.forall_mem_cons.2 ⟨fun _ => c4_11,
    List.forall_mem_cons.2 ⟨fun _ => c4_12,
    List.forall_mem_cons.2 ⟨fun _ => c4_13,
    List.forall_mem_cons.2 ⟨fun _ => c4_14,
    List.forall_mem_cons.2 ⟨fun _ => c4_15,
    List.forall_mem_cons.2 ⟨fun _ => c4_16,
    List.forall_mem_cons.2 ⟨fun _ => c4_17,
    List.forall_mem_cons.2 ⟨fun _ => c4_18,
    List.forall_mem_cons.2 ⟨fun _ => c4_19,
    List.forall_mem_cons.2 ⟨fun _ => c4_20,
    List.forall_mem_cons.2 ⟨fun _ => c4_21,
    List.forall_mem_cons.2 ⟨fun _ => c4_22,
    List.forall_mem_cons.2 ⟨fun _ => c4_23,
    List.forall_mem_cons.2 ⟨fun _ => c4_24,
    List.forall_mem_cons.2 ⟨fun _ => c4_25,
    List.forall_mem_cons.2 ⟨fun _ => c4_26,
    List.forall_mem_cons.2 ⟨fun _ => c4_27,
    List.forall_mem_cons.2 ⟨fun _ => c4_28,
    List.forall_mem_cons.2 ⟨fun _ => c4_29,
    List.forall_mem_cons.2 ⟨fun _ => c4_30,
    List.forall_mem_cons.2 ⟨fun _ => c4_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row5 : ∀ π ∈ familyList, p5 ≠ π → HasEvenCert (p5 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c5_0,
    List.forall_mem_cons.2 ⟨fun _ => c5_1,
    List.forall_mem_cons.2 ⟨fun _ => c5_2,
    List.forall_mem_cons.2 ⟨fun _ => c5_3,
    List.forall_mem_cons.2 ⟨fun _ => c5_4,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c5_6,
    List.forall_mem_cons.2 ⟨fun _ => c5_7,
    List.forall_mem_cons.2 ⟨fun _ => c5_8,
    List.forall_mem_cons.2 ⟨fun _ => c5_9,
    List.forall_mem_cons.2 ⟨fun _ => c5_10,
    List.forall_mem_cons.2 ⟨fun _ => c5_11,
    List.forall_mem_cons.2 ⟨fun _ => c5_12,
    List.forall_mem_cons.2 ⟨fun _ => c5_13,
    List.forall_mem_cons.2 ⟨fun _ => c5_14,
    List.forall_mem_cons.2 ⟨fun _ => c5_15,
    List.forall_mem_cons.2 ⟨fun _ => c5_16,
    List.forall_mem_cons.2 ⟨fun _ => c5_17,
    List.forall_mem_cons.2 ⟨fun _ => c5_18,
    List.forall_mem_cons.2 ⟨fun _ => c5_19,
    List.forall_mem_cons.2 ⟨fun _ => c5_20,
    List.forall_mem_cons.2 ⟨fun _ => c5_21,
    List.forall_mem_cons.2 ⟨fun _ => c5_22,
    List.forall_mem_cons.2 ⟨fun _ => c5_23,
    List.forall_mem_cons.2 ⟨fun _ => c5_24,
    List.forall_mem_cons.2 ⟨fun _ => c5_25,
    List.forall_mem_cons.2 ⟨fun _ => c5_26,
    List.forall_mem_cons.2 ⟨fun _ => c5_27,
    List.forall_mem_cons.2 ⟨fun _ => c5_28,
    List.forall_mem_cons.2 ⟨fun _ => c5_29,
    List.forall_mem_cons.2 ⟨fun _ => c5_30,
    List.forall_mem_cons.2 ⟨fun _ => c5_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row6 : ∀ π ∈ familyList, p6 ≠ π → HasEvenCert (p6 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c6_0,
    List.forall_mem_cons.2 ⟨fun _ => c6_1,
    List.forall_mem_cons.2 ⟨fun _ => c6_2,
    List.forall_mem_cons.2 ⟨fun _ => c6_3,
    List.forall_mem_cons.2 ⟨fun _ => c6_4,
    List.forall_mem_cons.2 ⟨fun _ => c6_5,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c6_7,
    List.forall_mem_cons.2 ⟨fun _ => c6_8,
    List.forall_mem_cons.2 ⟨fun _ => c6_9,
    List.forall_mem_cons.2 ⟨fun _ => c6_10,
    List.forall_mem_cons.2 ⟨fun _ => c6_11,
    List.forall_mem_cons.2 ⟨fun _ => c6_12,
    List.forall_mem_cons.2 ⟨fun _ => c6_13,
    List.forall_mem_cons.2 ⟨fun _ => c6_14,
    List.forall_mem_cons.2 ⟨fun _ => c6_15,
    List.forall_mem_cons.2 ⟨fun _ => c6_16,
    List.forall_mem_cons.2 ⟨fun _ => c6_17,
    List.forall_mem_cons.2 ⟨fun _ => c6_18,
    List.forall_mem_cons.2 ⟨fun _ => c6_19,
    List.forall_mem_cons.2 ⟨fun _ => c6_20,
    List.forall_mem_cons.2 ⟨fun _ => c6_21,
    List.forall_mem_cons.2 ⟨fun _ => c6_22,
    List.forall_mem_cons.2 ⟨fun _ => c6_23,
    List.forall_mem_cons.2 ⟨fun _ => c6_24,
    List.forall_mem_cons.2 ⟨fun _ => c6_25,
    List.forall_mem_cons.2 ⟨fun _ => c6_26,
    List.forall_mem_cons.2 ⟨fun _ => c6_27,
    List.forall_mem_cons.2 ⟨fun _ => c6_28,
    List.forall_mem_cons.2 ⟨fun _ => c6_29,
    List.forall_mem_cons.2 ⟨fun _ => c6_30,
    List.forall_mem_cons.2 ⟨fun _ => c6_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row7 : ∀ π ∈ familyList, p7 ≠ π → HasEvenCert (p7 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c7_0,
    List.forall_mem_cons.2 ⟨fun _ => c7_1,
    List.forall_mem_cons.2 ⟨fun _ => c7_2,
    List.forall_mem_cons.2 ⟨fun _ => c7_3,
    List.forall_mem_cons.2 ⟨fun _ => c7_4,
    List.forall_mem_cons.2 ⟨fun _ => c7_5,
    List.forall_mem_cons.2 ⟨fun _ => c7_6,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c7_8,
    List.forall_mem_cons.2 ⟨fun _ => c7_9,
    List.forall_mem_cons.2 ⟨fun _ => c7_10,
    List.forall_mem_cons.2 ⟨fun _ => c7_11,
    List.forall_mem_cons.2 ⟨fun _ => c7_12,
    List.forall_mem_cons.2 ⟨fun _ => c7_13,
    List.forall_mem_cons.2 ⟨fun _ => c7_14,
    List.forall_mem_cons.2 ⟨fun _ => c7_15,
    List.forall_mem_cons.2 ⟨fun _ => c7_16,
    List.forall_mem_cons.2 ⟨fun _ => c7_17,
    List.forall_mem_cons.2 ⟨fun _ => c7_18,
    List.forall_mem_cons.2 ⟨fun _ => c7_19,
    List.forall_mem_cons.2 ⟨fun _ => c7_20,
    List.forall_mem_cons.2 ⟨fun _ => c7_21,
    List.forall_mem_cons.2 ⟨fun _ => c7_22,
    List.forall_mem_cons.2 ⟨fun _ => c7_23,
    List.forall_mem_cons.2 ⟨fun _ => c7_24,
    List.forall_mem_cons.2 ⟨fun _ => c7_25,
    List.forall_mem_cons.2 ⟨fun _ => c7_26,
    List.forall_mem_cons.2 ⟨fun _ => c7_27,
    List.forall_mem_cons.2 ⟨fun _ => c7_28,
    List.forall_mem_cons.2 ⟨fun _ => c7_29,
    List.forall_mem_cons.2 ⟨fun _ => c7_30,
    List.forall_mem_cons.2 ⟨fun _ => c7_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row8 : ∀ π ∈ familyList, p8 ≠ π → HasEvenCert (p8 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c8_0,
    List.forall_mem_cons.2 ⟨fun _ => c8_1,
    List.forall_mem_cons.2 ⟨fun _ => c8_2,
    List.forall_mem_cons.2 ⟨fun _ => c8_3,
    List.forall_mem_cons.2 ⟨fun _ => c8_4,
    List.forall_mem_cons.2 ⟨fun _ => c8_5,
    List.forall_mem_cons.2 ⟨fun _ => c8_6,
    List.forall_mem_cons.2 ⟨fun _ => c8_7,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c8_9,
    List.forall_mem_cons.2 ⟨fun _ => c8_10,
    List.forall_mem_cons.2 ⟨fun _ => c8_11,
    List.forall_mem_cons.2 ⟨fun _ => c8_12,
    List.forall_mem_cons.2 ⟨fun _ => c8_13,
    List.forall_mem_cons.2 ⟨fun _ => c8_14,
    List.forall_mem_cons.2 ⟨fun _ => c8_15,
    List.forall_mem_cons.2 ⟨fun _ => c8_16,
    List.forall_mem_cons.2 ⟨fun _ => c8_17,
    List.forall_mem_cons.2 ⟨fun _ => c8_18,
    List.forall_mem_cons.2 ⟨fun _ => c8_19,
    List.forall_mem_cons.2 ⟨fun _ => c8_20,
    List.forall_mem_cons.2 ⟨fun _ => c8_21,
    List.forall_mem_cons.2 ⟨fun _ => c8_22,
    List.forall_mem_cons.2 ⟨fun _ => c8_23,
    List.forall_mem_cons.2 ⟨fun _ => c8_24,
    List.forall_mem_cons.2 ⟨fun _ => c8_25,
    List.forall_mem_cons.2 ⟨fun _ => c8_26,
    List.forall_mem_cons.2 ⟨fun _ => c8_27,
    List.forall_mem_cons.2 ⟨fun _ => c8_28,
    List.forall_mem_cons.2 ⟨fun _ => c8_29,
    List.forall_mem_cons.2 ⟨fun _ => c8_30,
    List.forall_mem_cons.2 ⟨fun _ => c8_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row9 : ∀ π ∈ familyList, p9 ≠ π → HasEvenCert (p9 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c9_0,
    List.forall_mem_cons.2 ⟨fun _ => c9_1,
    List.forall_mem_cons.2 ⟨fun _ => c9_2,
    List.forall_mem_cons.2 ⟨fun _ => c9_3,
    List.forall_mem_cons.2 ⟨fun _ => c9_4,
    List.forall_mem_cons.2 ⟨fun _ => c9_5,
    List.forall_mem_cons.2 ⟨fun _ => c9_6,
    List.forall_mem_cons.2 ⟨fun _ => c9_7,
    List.forall_mem_cons.2 ⟨fun _ => c9_8,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c9_10,
    List.forall_mem_cons.2 ⟨fun _ => c9_11,
    List.forall_mem_cons.2 ⟨fun _ => c9_12,
    List.forall_mem_cons.2 ⟨fun _ => c9_13,
    List.forall_mem_cons.2 ⟨fun _ => c9_14,
    List.forall_mem_cons.2 ⟨fun _ => c9_15,
    List.forall_mem_cons.2 ⟨fun _ => c9_16,
    List.forall_mem_cons.2 ⟨fun _ => c9_17,
    List.forall_mem_cons.2 ⟨fun _ => c9_18,
    List.forall_mem_cons.2 ⟨fun _ => c9_19,
    List.forall_mem_cons.2 ⟨fun _ => c9_20,
    List.forall_mem_cons.2 ⟨fun _ => c9_21,
    List.forall_mem_cons.2 ⟨fun _ => c9_22,
    List.forall_mem_cons.2 ⟨fun _ => c9_23,
    List.forall_mem_cons.2 ⟨fun _ => c9_24,
    List.forall_mem_cons.2 ⟨fun _ => c9_25,
    List.forall_mem_cons.2 ⟨fun _ => c9_26,
    List.forall_mem_cons.2 ⟨fun _ => c9_27,
    List.forall_mem_cons.2 ⟨fun _ => c9_28,
    List.forall_mem_cons.2 ⟨fun _ => c9_29,
    List.forall_mem_cons.2 ⟨fun _ => c9_30,
    List.forall_mem_cons.2 ⟨fun _ => c9_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row10 : ∀ π ∈ familyList, p10 ≠ π → HasEvenCert (p10 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c10_0,
    List.forall_mem_cons.2 ⟨fun _ => c10_1,
    List.forall_mem_cons.2 ⟨fun _ => c10_2,
    List.forall_mem_cons.2 ⟨fun _ => c10_3,
    List.forall_mem_cons.2 ⟨fun _ => c10_4,
    List.forall_mem_cons.2 ⟨fun _ => c10_5,
    List.forall_mem_cons.2 ⟨fun _ => c10_6,
    List.forall_mem_cons.2 ⟨fun _ => c10_7,
    List.forall_mem_cons.2 ⟨fun _ => c10_8,
    List.forall_mem_cons.2 ⟨fun _ => c10_9,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c10_11,
    List.forall_mem_cons.2 ⟨fun _ => c10_12,
    List.forall_mem_cons.2 ⟨fun _ => c10_13,
    List.forall_mem_cons.2 ⟨fun _ => c10_14,
    List.forall_mem_cons.2 ⟨fun _ => c10_15,
    List.forall_mem_cons.2 ⟨fun _ => c10_16,
    List.forall_mem_cons.2 ⟨fun _ => c10_17,
    List.forall_mem_cons.2 ⟨fun _ => c10_18,
    List.forall_mem_cons.2 ⟨fun _ => c10_19,
    List.forall_mem_cons.2 ⟨fun _ => c10_20,
    List.forall_mem_cons.2 ⟨fun _ => c10_21,
    List.forall_mem_cons.2 ⟨fun _ => c10_22,
    List.forall_mem_cons.2 ⟨fun _ => c10_23,
    List.forall_mem_cons.2 ⟨fun _ => c10_24,
    List.forall_mem_cons.2 ⟨fun _ => c10_25,
    List.forall_mem_cons.2 ⟨fun _ => c10_26,
    List.forall_mem_cons.2 ⟨fun _ => c10_27,
    List.forall_mem_cons.2 ⟨fun _ => c10_28,
    List.forall_mem_cons.2 ⟨fun _ => c10_29,
    List.forall_mem_cons.2 ⟨fun _ => c10_30,
    List.forall_mem_cons.2 ⟨fun _ => c10_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row11 : ∀ π ∈ familyList, p11 ≠ π → HasEvenCert (p11 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c11_0,
    List.forall_mem_cons.2 ⟨fun _ => c11_1,
    List.forall_mem_cons.2 ⟨fun _ => c11_2,
    List.forall_mem_cons.2 ⟨fun _ => c11_3,
    List.forall_mem_cons.2 ⟨fun _ => c11_4,
    List.forall_mem_cons.2 ⟨fun _ => c11_5,
    List.forall_mem_cons.2 ⟨fun _ => c11_6,
    List.forall_mem_cons.2 ⟨fun _ => c11_7,
    List.forall_mem_cons.2 ⟨fun _ => c11_8,
    List.forall_mem_cons.2 ⟨fun _ => c11_9,
    List.forall_mem_cons.2 ⟨fun _ => c11_10,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c11_12,
    List.forall_mem_cons.2 ⟨fun _ => c11_13,
    List.forall_mem_cons.2 ⟨fun _ => c11_14,
    List.forall_mem_cons.2 ⟨fun _ => c11_15,
    List.forall_mem_cons.2 ⟨fun _ => c11_16,
    List.forall_mem_cons.2 ⟨fun _ => c11_17,
    List.forall_mem_cons.2 ⟨fun _ => c11_18,
    List.forall_mem_cons.2 ⟨fun _ => c11_19,
    List.forall_mem_cons.2 ⟨fun _ => c11_20,
    List.forall_mem_cons.2 ⟨fun _ => c11_21,
    List.forall_mem_cons.2 ⟨fun _ => c11_22,
    List.forall_mem_cons.2 ⟨fun _ => c11_23,
    List.forall_mem_cons.2 ⟨fun _ => c11_24,
    List.forall_mem_cons.2 ⟨fun _ => c11_25,
    List.forall_mem_cons.2 ⟨fun _ => c11_26,
    List.forall_mem_cons.2 ⟨fun _ => c11_27,
    List.forall_mem_cons.2 ⟨fun _ => c11_28,
    List.forall_mem_cons.2 ⟨fun _ => c11_29,
    List.forall_mem_cons.2 ⟨fun _ => c11_30,
    List.forall_mem_cons.2 ⟨fun _ => c11_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row12 : ∀ π ∈ familyList, p12 ≠ π → HasEvenCert (p12 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c12_0,
    List.forall_mem_cons.2 ⟨fun _ => c12_1,
    List.forall_mem_cons.2 ⟨fun _ => c12_2,
    List.forall_mem_cons.2 ⟨fun _ => c12_3,
    List.forall_mem_cons.2 ⟨fun _ => c12_4,
    List.forall_mem_cons.2 ⟨fun _ => c12_5,
    List.forall_mem_cons.2 ⟨fun _ => c12_6,
    List.forall_mem_cons.2 ⟨fun _ => c12_7,
    List.forall_mem_cons.2 ⟨fun _ => c12_8,
    List.forall_mem_cons.2 ⟨fun _ => c12_9,
    List.forall_mem_cons.2 ⟨fun _ => c12_10,
    List.forall_mem_cons.2 ⟨fun _ => c12_11,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c12_13,
    List.forall_mem_cons.2 ⟨fun _ => c12_14,
    List.forall_mem_cons.2 ⟨fun _ => c12_15,
    List.forall_mem_cons.2 ⟨fun _ => c12_16,
    List.forall_mem_cons.2 ⟨fun _ => c12_17,
    List.forall_mem_cons.2 ⟨fun _ => c12_18,
    List.forall_mem_cons.2 ⟨fun _ => c12_19,
    List.forall_mem_cons.2 ⟨fun _ => c12_20,
    List.forall_mem_cons.2 ⟨fun _ => c12_21,
    List.forall_mem_cons.2 ⟨fun _ => c12_22,
    List.forall_mem_cons.2 ⟨fun _ => c12_23,
    List.forall_mem_cons.2 ⟨fun _ => c12_24,
    List.forall_mem_cons.2 ⟨fun _ => c12_25,
    List.forall_mem_cons.2 ⟨fun _ => c12_26,
    List.forall_mem_cons.2 ⟨fun _ => c12_27,
    List.forall_mem_cons.2 ⟨fun _ => c12_28,
    List.forall_mem_cons.2 ⟨fun _ => c12_29,
    List.forall_mem_cons.2 ⟨fun _ => c12_30,
    List.forall_mem_cons.2 ⟨fun _ => c12_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row13 : ∀ π ∈ familyList, p13 ≠ π → HasEvenCert (p13 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c13_0,
    List.forall_mem_cons.2 ⟨fun _ => c13_1,
    List.forall_mem_cons.2 ⟨fun _ => c13_2,
    List.forall_mem_cons.2 ⟨fun _ => c13_3,
    List.forall_mem_cons.2 ⟨fun _ => c13_4,
    List.forall_mem_cons.2 ⟨fun _ => c13_5,
    List.forall_mem_cons.2 ⟨fun _ => c13_6,
    List.forall_mem_cons.2 ⟨fun _ => c13_7,
    List.forall_mem_cons.2 ⟨fun _ => c13_8,
    List.forall_mem_cons.2 ⟨fun _ => c13_9,
    List.forall_mem_cons.2 ⟨fun _ => c13_10,
    List.forall_mem_cons.2 ⟨fun _ => c13_11,
    List.forall_mem_cons.2 ⟨fun _ => c13_12,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c13_14,
    List.forall_mem_cons.2 ⟨fun _ => c13_15,
    List.forall_mem_cons.2 ⟨fun _ => c13_16,
    List.forall_mem_cons.2 ⟨fun _ => c13_17,
    List.forall_mem_cons.2 ⟨fun _ => c13_18,
    List.forall_mem_cons.2 ⟨fun _ => c13_19,
    List.forall_mem_cons.2 ⟨fun _ => c13_20,
    List.forall_mem_cons.2 ⟨fun _ => c13_21,
    List.forall_mem_cons.2 ⟨fun _ => c13_22,
    List.forall_mem_cons.2 ⟨fun _ => c13_23,
    List.forall_mem_cons.2 ⟨fun _ => c13_24,
    List.forall_mem_cons.2 ⟨fun _ => c13_25,
    List.forall_mem_cons.2 ⟨fun _ => c13_26,
    List.forall_mem_cons.2 ⟨fun _ => c13_27,
    List.forall_mem_cons.2 ⟨fun _ => c13_28,
    List.forall_mem_cons.2 ⟨fun _ => c13_29,
    List.forall_mem_cons.2 ⟨fun _ => c13_30,
    List.forall_mem_cons.2 ⟨fun _ => c13_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row14 : ∀ π ∈ familyList, p14 ≠ π → HasEvenCert (p14 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c14_0,
    List.forall_mem_cons.2 ⟨fun _ => c14_1,
    List.forall_mem_cons.2 ⟨fun _ => c14_2,
    List.forall_mem_cons.2 ⟨fun _ => c14_3,
    List.forall_mem_cons.2 ⟨fun _ => c14_4,
    List.forall_mem_cons.2 ⟨fun _ => c14_5,
    List.forall_mem_cons.2 ⟨fun _ => c14_6,
    List.forall_mem_cons.2 ⟨fun _ => c14_7,
    List.forall_mem_cons.2 ⟨fun _ => c14_8,
    List.forall_mem_cons.2 ⟨fun _ => c14_9,
    List.forall_mem_cons.2 ⟨fun _ => c14_10,
    List.forall_mem_cons.2 ⟨fun _ => c14_11,
    List.forall_mem_cons.2 ⟨fun _ => c14_12,
    List.forall_mem_cons.2 ⟨fun _ => c14_13,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c14_15,
    List.forall_mem_cons.2 ⟨fun _ => c14_16,
    List.forall_mem_cons.2 ⟨fun _ => c14_17,
    List.forall_mem_cons.2 ⟨fun _ => c14_18,
    List.forall_mem_cons.2 ⟨fun _ => c14_19,
    List.forall_mem_cons.2 ⟨fun _ => c14_20,
    List.forall_mem_cons.2 ⟨fun _ => c14_21,
    List.forall_mem_cons.2 ⟨fun _ => c14_22,
    List.forall_mem_cons.2 ⟨fun _ => c14_23,
    List.forall_mem_cons.2 ⟨fun _ => c14_24,
    List.forall_mem_cons.2 ⟨fun _ => c14_25,
    List.forall_mem_cons.2 ⟨fun _ => c14_26,
    List.forall_mem_cons.2 ⟨fun _ => c14_27,
    List.forall_mem_cons.2 ⟨fun _ => c14_28,
    List.forall_mem_cons.2 ⟨fun _ => c14_29,
    List.forall_mem_cons.2 ⟨fun _ => c14_30,
    List.forall_mem_cons.2 ⟨fun _ => c14_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row15 : ∀ π ∈ familyList, p15 ≠ π → HasEvenCert (p15 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c15_0,
    List.forall_mem_cons.2 ⟨fun _ => c15_1,
    List.forall_mem_cons.2 ⟨fun _ => c15_2,
    List.forall_mem_cons.2 ⟨fun _ => c15_3,
    List.forall_mem_cons.2 ⟨fun _ => c15_4,
    List.forall_mem_cons.2 ⟨fun _ => c15_5,
    List.forall_mem_cons.2 ⟨fun _ => c15_6,
    List.forall_mem_cons.2 ⟨fun _ => c15_7,
    List.forall_mem_cons.2 ⟨fun _ => c15_8,
    List.forall_mem_cons.2 ⟨fun _ => c15_9,
    List.forall_mem_cons.2 ⟨fun _ => c15_10,
    List.forall_mem_cons.2 ⟨fun _ => c15_11,
    List.forall_mem_cons.2 ⟨fun _ => c15_12,
    List.forall_mem_cons.2 ⟨fun _ => c15_13,
    List.forall_mem_cons.2 ⟨fun _ => c15_14,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c15_16,
    List.forall_mem_cons.2 ⟨fun _ => c15_17,
    List.forall_mem_cons.2 ⟨fun _ => c15_18,
    List.forall_mem_cons.2 ⟨fun _ => c15_19,
    List.forall_mem_cons.2 ⟨fun _ => c15_20,
    List.forall_mem_cons.2 ⟨fun _ => c15_21,
    List.forall_mem_cons.2 ⟨fun _ => c15_22,
    List.forall_mem_cons.2 ⟨fun _ => c15_23,
    List.forall_mem_cons.2 ⟨fun _ => c15_24,
    List.forall_mem_cons.2 ⟨fun _ => c15_25,
    List.forall_mem_cons.2 ⟨fun _ => c15_26,
    List.forall_mem_cons.2 ⟨fun _ => c15_27,
    List.forall_mem_cons.2 ⟨fun _ => c15_28,
    List.forall_mem_cons.2 ⟨fun _ => c15_29,
    List.forall_mem_cons.2 ⟨fun _ => c15_30,
    List.forall_mem_cons.2 ⟨fun _ => c15_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row16 : ∀ π ∈ familyList, p16 ≠ π → HasEvenCert (p16 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c16_0,
    List.forall_mem_cons.2 ⟨fun _ => c16_1,
    List.forall_mem_cons.2 ⟨fun _ => c16_2,
    List.forall_mem_cons.2 ⟨fun _ => c16_3,
    List.forall_mem_cons.2 ⟨fun _ => c16_4,
    List.forall_mem_cons.2 ⟨fun _ => c16_5,
    List.forall_mem_cons.2 ⟨fun _ => c16_6,
    List.forall_mem_cons.2 ⟨fun _ => c16_7,
    List.forall_mem_cons.2 ⟨fun _ => c16_8,
    List.forall_mem_cons.2 ⟨fun _ => c16_9,
    List.forall_mem_cons.2 ⟨fun _ => c16_10,
    List.forall_mem_cons.2 ⟨fun _ => c16_11,
    List.forall_mem_cons.2 ⟨fun _ => c16_12,
    List.forall_mem_cons.2 ⟨fun _ => c16_13,
    List.forall_mem_cons.2 ⟨fun _ => c16_14,
    List.forall_mem_cons.2 ⟨fun _ => c16_15,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c16_17,
    List.forall_mem_cons.2 ⟨fun _ => c16_18,
    List.forall_mem_cons.2 ⟨fun _ => c16_19,
    List.forall_mem_cons.2 ⟨fun _ => c16_20,
    List.forall_mem_cons.2 ⟨fun _ => c16_21,
    List.forall_mem_cons.2 ⟨fun _ => c16_22,
    List.forall_mem_cons.2 ⟨fun _ => c16_23,
    List.forall_mem_cons.2 ⟨fun _ => c16_24,
    List.forall_mem_cons.2 ⟨fun _ => c16_25,
    List.forall_mem_cons.2 ⟨fun _ => c16_26,
    List.forall_mem_cons.2 ⟨fun _ => c16_27,
    List.forall_mem_cons.2 ⟨fun _ => c16_28,
    List.forall_mem_cons.2 ⟨fun _ => c16_29,
    List.forall_mem_cons.2 ⟨fun _ => c16_30,
    List.forall_mem_cons.2 ⟨fun _ => c16_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row17 : ∀ π ∈ familyList, p17 ≠ π → HasEvenCert (p17 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c17_0,
    List.forall_mem_cons.2 ⟨fun _ => c17_1,
    List.forall_mem_cons.2 ⟨fun _ => c17_2,
    List.forall_mem_cons.2 ⟨fun _ => c17_3,
    List.forall_mem_cons.2 ⟨fun _ => c17_4,
    List.forall_mem_cons.2 ⟨fun _ => c17_5,
    List.forall_mem_cons.2 ⟨fun _ => c17_6,
    List.forall_mem_cons.2 ⟨fun _ => c17_7,
    List.forall_mem_cons.2 ⟨fun _ => c17_8,
    List.forall_mem_cons.2 ⟨fun _ => c17_9,
    List.forall_mem_cons.2 ⟨fun _ => c17_10,
    List.forall_mem_cons.2 ⟨fun _ => c17_11,
    List.forall_mem_cons.2 ⟨fun _ => c17_12,
    List.forall_mem_cons.2 ⟨fun _ => c17_13,
    List.forall_mem_cons.2 ⟨fun _ => c17_14,
    List.forall_mem_cons.2 ⟨fun _ => c17_15,
    List.forall_mem_cons.2 ⟨fun _ => c17_16,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c17_18,
    List.forall_mem_cons.2 ⟨fun _ => c17_19,
    List.forall_mem_cons.2 ⟨fun _ => c17_20,
    List.forall_mem_cons.2 ⟨fun _ => c17_21,
    List.forall_mem_cons.2 ⟨fun _ => c17_22,
    List.forall_mem_cons.2 ⟨fun _ => c17_23,
    List.forall_mem_cons.2 ⟨fun _ => c17_24,
    List.forall_mem_cons.2 ⟨fun _ => c17_25,
    List.forall_mem_cons.2 ⟨fun _ => c17_26,
    List.forall_mem_cons.2 ⟨fun _ => c17_27,
    List.forall_mem_cons.2 ⟨fun _ => c17_28,
    List.forall_mem_cons.2 ⟨fun _ => c17_29,
    List.forall_mem_cons.2 ⟨fun _ => c17_30,
    List.forall_mem_cons.2 ⟨fun _ => c17_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row18 : ∀ π ∈ familyList, p18 ≠ π → HasEvenCert (p18 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c18_0,
    List.forall_mem_cons.2 ⟨fun _ => c18_1,
    List.forall_mem_cons.2 ⟨fun _ => c18_2,
    List.forall_mem_cons.2 ⟨fun _ => c18_3,
    List.forall_mem_cons.2 ⟨fun _ => c18_4,
    List.forall_mem_cons.2 ⟨fun _ => c18_5,
    List.forall_mem_cons.2 ⟨fun _ => c18_6,
    List.forall_mem_cons.2 ⟨fun _ => c18_7,
    List.forall_mem_cons.2 ⟨fun _ => c18_8,
    List.forall_mem_cons.2 ⟨fun _ => c18_9,
    List.forall_mem_cons.2 ⟨fun _ => c18_10,
    List.forall_mem_cons.2 ⟨fun _ => c18_11,
    List.forall_mem_cons.2 ⟨fun _ => c18_12,
    List.forall_mem_cons.2 ⟨fun _ => c18_13,
    List.forall_mem_cons.2 ⟨fun _ => c18_14,
    List.forall_mem_cons.2 ⟨fun _ => c18_15,
    List.forall_mem_cons.2 ⟨fun _ => c18_16,
    List.forall_mem_cons.2 ⟨fun _ => c18_17,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c18_19,
    List.forall_mem_cons.2 ⟨fun _ => c18_20,
    List.forall_mem_cons.2 ⟨fun _ => c18_21,
    List.forall_mem_cons.2 ⟨fun _ => c18_22,
    List.forall_mem_cons.2 ⟨fun _ => c18_23,
    List.forall_mem_cons.2 ⟨fun _ => c18_24,
    List.forall_mem_cons.2 ⟨fun _ => c18_25,
    List.forall_mem_cons.2 ⟨fun _ => c18_26,
    List.forall_mem_cons.2 ⟨fun _ => c18_27,
    List.forall_mem_cons.2 ⟨fun _ => c18_28,
    List.forall_mem_cons.2 ⟨fun _ => c18_29,
    List.forall_mem_cons.2 ⟨fun _ => c18_30,
    List.forall_mem_cons.2 ⟨fun _ => c18_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row19 : ∀ π ∈ familyList, p19 ≠ π → HasEvenCert (p19 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c19_0,
    List.forall_mem_cons.2 ⟨fun _ => c19_1,
    List.forall_mem_cons.2 ⟨fun _ => c19_2,
    List.forall_mem_cons.2 ⟨fun _ => c19_3,
    List.forall_mem_cons.2 ⟨fun _ => c19_4,
    List.forall_mem_cons.2 ⟨fun _ => c19_5,
    List.forall_mem_cons.2 ⟨fun _ => c19_6,
    List.forall_mem_cons.2 ⟨fun _ => c19_7,
    List.forall_mem_cons.2 ⟨fun _ => c19_8,
    List.forall_mem_cons.2 ⟨fun _ => c19_9,
    List.forall_mem_cons.2 ⟨fun _ => c19_10,
    List.forall_mem_cons.2 ⟨fun _ => c19_11,
    List.forall_mem_cons.2 ⟨fun _ => c19_12,
    List.forall_mem_cons.2 ⟨fun _ => c19_13,
    List.forall_mem_cons.2 ⟨fun _ => c19_14,
    List.forall_mem_cons.2 ⟨fun _ => c19_15,
    List.forall_mem_cons.2 ⟨fun _ => c19_16,
    List.forall_mem_cons.2 ⟨fun _ => c19_17,
    List.forall_mem_cons.2 ⟨fun _ => c19_18,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c19_20,
    List.forall_mem_cons.2 ⟨fun _ => c19_21,
    List.forall_mem_cons.2 ⟨fun _ => c19_22,
    List.forall_mem_cons.2 ⟨fun _ => c19_23,
    List.forall_mem_cons.2 ⟨fun _ => c19_24,
    List.forall_mem_cons.2 ⟨fun _ => c19_25,
    List.forall_mem_cons.2 ⟨fun _ => c19_26,
    List.forall_mem_cons.2 ⟨fun _ => c19_27,
    List.forall_mem_cons.2 ⟨fun _ => c19_28,
    List.forall_mem_cons.2 ⟨fun _ => c19_29,
    List.forall_mem_cons.2 ⟨fun _ => c19_30,
    List.forall_mem_cons.2 ⟨fun _ => c19_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row20 : ∀ π ∈ familyList, p20 ≠ π → HasEvenCert (p20 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c20_0,
    List.forall_mem_cons.2 ⟨fun _ => c20_1,
    List.forall_mem_cons.2 ⟨fun _ => c20_2,
    List.forall_mem_cons.2 ⟨fun _ => c20_3,
    List.forall_mem_cons.2 ⟨fun _ => c20_4,
    List.forall_mem_cons.2 ⟨fun _ => c20_5,
    List.forall_mem_cons.2 ⟨fun _ => c20_6,
    List.forall_mem_cons.2 ⟨fun _ => c20_7,
    List.forall_mem_cons.2 ⟨fun _ => c20_8,
    List.forall_mem_cons.2 ⟨fun _ => c20_9,
    List.forall_mem_cons.2 ⟨fun _ => c20_10,
    List.forall_mem_cons.2 ⟨fun _ => c20_11,
    List.forall_mem_cons.2 ⟨fun _ => c20_12,
    List.forall_mem_cons.2 ⟨fun _ => c20_13,
    List.forall_mem_cons.2 ⟨fun _ => c20_14,
    List.forall_mem_cons.2 ⟨fun _ => c20_15,
    List.forall_mem_cons.2 ⟨fun _ => c20_16,
    List.forall_mem_cons.2 ⟨fun _ => c20_17,
    List.forall_mem_cons.2 ⟨fun _ => c20_18,
    List.forall_mem_cons.2 ⟨fun _ => c20_19,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c20_21,
    List.forall_mem_cons.2 ⟨fun _ => c20_22,
    List.forall_mem_cons.2 ⟨fun _ => c20_23,
    List.forall_mem_cons.2 ⟨fun _ => c20_24,
    List.forall_mem_cons.2 ⟨fun _ => c20_25,
    List.forall_mem_cons.2 ⟨fun _ => c20_26,
    List.forall_mem_cons.2 ⟨fun _ => c20_27,
    List.forall_mem_cons.2 ⟨fun _ => c20_28,
    List.forall_mem_cons.2 ⟨fun _ => c20_29,
    List.forall_mem_cons.2 ⟨fun _ => c20_30,
    List.forall_mem_cons.2 ⟨fun _ => c20_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row21 : ∀ π ∈ familyList, p21 ≠ π → HasEvenCert (p21 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c21_0,
    List.forall_mem_cons.2 ⟨fun _ => c21_1,
    List.forall_mem_cons.2 ⟨fun _ => c21_2,
    List.forall_mem_cons.2 ⟨fun _ => c21_3,
    List.forall_mem_cons.2 ⟨fun _ => c21_4,
    List.forall_mem_cons.2 ⟨fun _ => c21_5,
    List.forall_mem_cons.2 ⟨fun _ => c21_6,
    List.forall_mem_cons.2 ⟨fun _ => c21_7,
    List.forall_mem_cons.2 ⟨fun _ => c21_8,
    List.forall_mem_cons.2 ⟨fun _ => c21_9,
    List.forall_mem_cons.2 ⟨fun _ => c21_10,
    List.forall_mem_cons.2 ⟨fun _ => c21_11,
    List.forall_mem_cons.2 ⟨fun _ => c21_12,
    List.forall_mem_cons.2 ⟨fun _ => c21_13,
    List.forall_mem_cons.2 ⟨fun _ => c21_14,
    List.forall_mem_cons.2 ⟨fun _ => c21_15,
    List.forall_mem_cons.2 ⟨fun _ => c21_16,
    List.forall_mem_cons.2 ⟨fun _ => c21_17,
    List.forall_mem_cons.2 ⟨fun _ => c21_18,
    List.forall_mem_cons.2 ⟨fun _ => c21_19,
    List.forall_mem_cons.2 ⟨fun _ => c21_20,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c21_22,
    List.forall_mem_cons.2 ⟨fun _ => c21_23,
    List.forall_mem_cons.2 ⟨fun _ => c21_24,
    List.forall_mem_cons.2 ⟨fun _ => c21_25,
    List.forall_mem_cons.2 ⟨fun _ => c21_26,
    List.forall_mem_cons.2 ⟨fun _ => c21_27,
    List.forall_mem_cons.2 ⟨fun _ => c21_28,
    List.forall_mem_cons.2 ⟨fun _ => c21_29,
    List.forall_mem_cons.2 ⟨fun _ => c21_30,
    List.forall_mem_cons.2 ⟨fun _ => c21_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row22 : ∀ π ∈ familyList, p22 ≠ π → HasEvenCert (p22 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c22_0,
    List.forall_mem_cons.2 ⟨fun _ => c22_1,
    List.forall_mem_cons.2 ⟨fun _ => c22_2,
    List.forall_mem_cons.2 ⟨fun _ => c22_3,
    List.forall_mem_cons.2 ⟨fun _ => c22_4,
    List.forall_mem_cons.2 ⟨fun _ => c22_5,
    List.forall_mem_cons.2 ⟨fun _ => c22_6,
    List.forall_mem_cons.2 ⟨fun _ => c22_7,
    List.forall_mem_cons.2 ⟨fun _ => c22_8,
    List.forall_mem_cons.2 ⟨fun _ => c22_9,
    List.forall_mem_cons.2 ⟨fun _ => c22_10,
    List.forall_mem_cons.2 ⟨fun _ => c22_11,
    List.forall_mem_cons.2 ⟨fun _ => c22_12,
    List.forall_mem_cons.2 ⟨fun _ => c22_13,
    List.forall_mem_cons.2 ⟨fun _ => c22_14,
    List.forall_mem_cons.2 ⟨fun _ => c22_15,
    List.forall_mem_cons.2 ⟨fun _ => c22_16,
    List.forall_mem_cons.2 ⟨fun _ => c22_17,
    List.forall_mem_cons.2 ⟨fun _ => c22_18,
    List.forall_mem_cons.2 ⟨fun _ => c22_19,
    List.forall_mem_cons.2 ⟨fun _ => c22_20,
    List.forall_mem_cons.2 ⟨fun _ => c22_21,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c22_23,
    List.forall_mem_cons.2 ⟨fun _ => c22_24,
    List.forall_mem_cons.2 ⟨fun _ => c22_25,
    List.forall_mem_cons.2 ⟨fun _ => c22_26,
    List.forall_mem_cons.2 ⟨fun _ => c22_27,
    List.forall_mem_cons.2 ⟨fun _ => c22_28,
    List.forall_mem_cons.2 ⟨fun _ => c22_29,
    List.forall_mem_cons.2 ⟨fun _ => c22_30,
    List.forall_mem_cons.2 ⟨fun _ => c22_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row23 : ∀ π ∈ familyList, p23 ≠ π → HasEvenCert (p23 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c23_0,
    List.forall_mem_cons.2 ⟨fun _ => c23_1,
    List.forall_mem_cons.2 ⟨fun _ => c23_2,
    List.forall_mem_cons.2 ⟨fun _ => c23_3,
    List.forall_mem_cons.2 ⟨fun _ => c23_4,
    List.forall_mem_cons.2 ⟨fun _ => c23_5,
    List.forall_mem_cons.2 ⟨fun _ => c23_6,
    List.forall_mem_cons.2 ⟨fun _ => c23_7,
    List.forall_mem_cons.2 ⟨fun _ => c23_8,
    List.forall_mem_cons.2 ⟨fun _ => c23_9,
    List.forall_mem_cons.2 ⟨fun _ => c23_10,
    List.forall_mem_cons.2 ⟨fun _ => c23_11,
    List.forall_mem_cons.2 ⟨fun _ => c23_12,
    List.forall_mem_cons.2 ⟨fun _ => c23_13,
    List.forall_mem_cons.2 ⟨fun _ => c23_14,
    List.forall_mem_cons.2 ⟨fun _ => c23_15,
    List.forall_mem_cons.2 ⟨fun _ => c23_16,
    List.forall_mem_cons.2 ⟨fun _ => c23_17,
    List.forall_mem_cons.2 ⟨fun _ => c23_18,
    List.forall_mem_cons.2 ⟨fun _ => c23_19,
    List.forall_mem_cons.2 ⟨fun _ => c23_20,
    List.forall_mem_cons.2 ⟨fun _ => c23_21,
    List.forall_mem_cons.2 ⟨fun _ => c23_22,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c23_24,
    List.forall_mem_cons.2 ⟨fun _ => c23_25,
    List.forall_mem_cons.2 ⟨fun _ => c23_26,
    List.forall_mem_cons.2 ⟨fun _ => c23_27,
    List.forall_mem_cons.2 ⟨fun _ => c23_28,
    List.forall_mem_cons.2 ⟨fun _ => c23_29,
    List.forall_mem_cons.2 ⟨fun _ => c23_30,
    List.forall_mem_cons.2 ⟨fun _ => c23_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row24 : ∀ π ∈ familyList, p24 ≠ π → HasEvenCert (p24 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c24_0,
    List.forall_mem_cons.2 ⟨fun _ => c24_1,
    List.forall_mem_cons.2 ⟨fun _ => c24_2,
    List.forall_mem_cons.2 ⟨fun _ => c24_3,
    List.forall_mem_cons.2 ⟨fun _ => c24_4,
    List.forall_mem_cons.2 ⟨fun _ => c24_5,
    List.forall_mem_cons.2 ⟨fun _ => c24_6,
    List.forall_mem_cons.2 ⟨fun _ => c24_7,
    List.forall_mem_cons.2 ⟨fun _ => c24_8,
    List.forall_mem_cons.2 ⟨fun _ => c24_9,
    List.forall_mem_cons.2 ⟨fun _ => c24_10,
    List.forall_mem_cons.2 ⟨fun _ => c24_11,
    List.forall_mem_cons.2 ⟨fun _ => c24_12,
    List.forall_mem_cons.2 ⟨fun _ => c24_13,
    List.forall_mem_cons.2 ⟨fun _ => c24_14,
    List.forall_mem_cons.2 ⟨fun _ => c24_15,
    List.forall_mem_cons.2 ⟨fun _ => c24_16,
    List.forall_mem_cons.2 ⟨fun _ => c24_17,
    List.forall_mem_cons.2 ⟨fun _ => c24_18,
    List.forall_mem_cons.2 ⟨fun _ => c24_19,
    List.forall_mem_cons.2 ⟨fun _ => c24_20,
    List.forall_mem_cons.2 ⟨fun _ => c24_21,
    List.forall_mem_cons.2 ⟨fun _ => c24_22,
    List.forall_mem_cons.2 ⟨fun _ => c24_23,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c24_25,
    List.forall_mem_cons.2 ⟨fun _ => c24_26,
    List.forall_mem_cons.2 ⟨fun _ => c24_27,
    List.forall_mem_cons.2 ⟨fun _ => c24_28,
    List.forall_mem_cons.2 ⟨fun _ => c24_29,
    List.forall_mem_cons.2 ⟨fun _ => c24_30,
    List.forall_mem_cons.2 ⟨fun _ => c24_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row25 : ∀ π ∈ familyList, p25 ≠ π → HasEvenCert (p25 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c25_0,
    List.forall_mem_cons.2 ⟨fun _ => c25_1,
    List.forall_mem_cons.2 ⟨fun _ => c25_2,
    List.forall_mem_cons.2 ⟨fun _ => c25_3,
    List.forall_mem_cons.2 ⟨fun _ => c25_4,
    List.forall_mem_cons.2 ⟨fun _ => c25_5,
    List.forall_mem_cons.2 ⟨fun _ => c25_6,
    List.forall_mem_cons.2 ⟨fun _ => c25_7,
    List.forall_mem_cons.2 ⟨fun _ => c25_8,
    List.forall_mem_cons.2 ⟨fun _ => c25_9,
    List.forall_mem_cons.2 ⟨fun _ => c25_10,
    List.forall_mem_cons.2 ⟨fun _ => c25_11,
    List.forall_mem_cons.2 ⟨fun _ => c25_12,
    List.forall_mem_cons.2 ⟨fun _ => c25_13,
    List.forall_mem_cons.2 ⟨fun _ => c25_14,
    List.forall_mem_cons.2 ⟨fun _ => c25_15,
    List.forall_mem_cons.2 ⟨fun _ => c25_16,
    List.forall_mem_cons.2 ⟨fun _ => c25_17,
    List.forall_mem_cons.2 ⟨fun _ => c25_18,
    List.forall_mem_cons.2 ⟨fun _ => c25_19,
    List.forall_mem_cons.2 ⟨fun _ => c25_20,
    List.forall_mem_cons.2 ⟨fun _ => c25_21,
    List.forall_mem_cons.2 ⟨fun _ => c25_22,
    List.forall_mem_cons.2 ⟨fun _ => c25_23,
    List.forall_mem_cons.2 ⟨fun _ => c25_24,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c25_26,
    List.forall_mem_cons.2 ⟨fun _ => c25_27,
    List.forall_mem_cons.2 ⟨fun _ => c25_28,
    List.forall_mem_cons.2 ⟨fun _ => c25_29,
    List.forall_mem_cons.2 ⟨fun _ => c25_30,
    List.forall_mem_cons.2 ⟨fun _ => c25_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row26 : ∀ π ∈ familyList, p26 ≠ π → HasEvenCert (p26 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c26_0,
    List.forall_mem_cons.2 ⟨fun _ => c26_1,
    List.forall_mem_cons.2 ⟨fun _ => c26_2,
    List.forall_mem_cons.2 ⟨fun _ => c26_3,
    List.forall_mem_cons.2 ⟨fun _ => c26_4,
    List.forall_mem_cons.2 ⟨fun _ => c26_5,
    List.forall_mem_cons.2 ⟨fun _ => c26_6,
    List.forall_mem_cons.2 ⟨fun _ => c26_7,
    List.forall_mem_cons.2 ⟨fun _ => c26_8,
    List.forall_mem_cons.2 ⟨fun _ => c26_9,
    List.forall_mem_cons.2 ⟨fun _ => c26_10,
    List.forall_mem_cons.2 ⟨fun _ => c26_11,
    List.forall_mem_cons.2 ⟨fun _ => c26_12,
    List.forall_mem_cons.2 ⟨fun _ => c26_13,
    List.forall_mem_cons.2 ⟨fun _ => c26_14,
    List.forall_mem_cons.2 ⟨fun _ => c26_15,
    List.forall_mem_cons.2 ⟨fun _ => c26_16,
    List.forall_mem_cons.2 ⟨fun _ => c26_17,
    List.forall_mem_cons.2 ⟨fun _ => c26_18,
    List.forall_mem_cons.2 ⟨fun _ => c26_19,
    List.forall_mem_cons.2 ⟨fun _ => c26_20,
    List.forall_mem_cons.2 ⟨fun _ => c26_21,
    List.forall_mem_cons.2 ⟨fun _ => c26_22,
    List.forall_mem_cons.2 ⟨fun _ => c26_23,
    List.forall_mem_cons.2 ⟨fun _ => c26_24,
    List.forall_mem_cons.2 ⟨fun _ => c26_25,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c26_27,
    List.forall_mem_cons.2 ⟨fun _ => c26_28,
    List.forall_mem_cons.2 ⟨fun _ => c26_29,
    List.forall_mem_cons.2 ⟨fun _ => c26_30,
    List.forall_mem_cons.2 ⟨fun _ => c26_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row27 : ∀ π ∈ familyList, p27 ≠ π → HasEvenCert (p27 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c27_0,
    List.forall_mem_cons.2 ⟨fun _ => c27_1,
    List.forall_mem_cons.2 ⟨fun _ => c27_2,
    List.forall_mem_cons.2 ⟨fun _ => c27_3,
    List.forall_mem_cons.2 ⟨fun _ => c27_4,
    List.forall_mem_cons.2 ⟨fun _ => c27_5,
    List.forall_mem_cons.2 ⟨fun _ => c27_6,
    List.forall_mem_cons.2 ⟨fun _ => c27_7,
    List.forall_mem_cons.2 ⟨fun _ => c27_8,
    List.forall_mem_cons.2 ⟨fun _ => c27_9,
    List.forall_mem_cons.2 ⟨fun _ => c27_10,
    List.forall_mem_cons.2 ⟨fun _ => c27_11,
    List.forall_mem_cons.2 ⟨fun _ => c27_12,
    List.forall_mem_cons.2 ⟨fun _ => c27_13,
    List.forall_mem_cons.2 ⟨fun _ => c27_14,
    List.forall_mem_cons.2 ⟨fun _ => c27_15,
    List.forall_mem_cons.2 ⟨fun _ => c27_16,
    List.forall_mem_cons.2 ⟨fun _ => c27_17,
    List.forall_mem_cons.2 ⟨fun _ => c27_18,
    List.forall_mem_cons.2 ⟨fun _ => c27_19,
    List.forall_mem_cons.2 ⟨fun _ => c27_20,
    List.forall_mem_cons.2 ⟨fun _ => c27_21,
    List.forall_mem_cons.2 ⟨fun _ => c27_22,
    List.forall_mem_cons.2 ⟨fun _ => c27_23,
    List.forall_mem_cons.2 ⟨fun _ => c27_24,
    List.forall_mem_cons.2 ⟨fun _ => c27_25,
    List.forall_mem_cons.2 ⟨fun _ => c27_26,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c27_28,
    List.forall_mem_cons.2 ⟨fun _ => c27_29,
    List.forall_mem_cons.2 ⟨fun _ => c27_30,
    List.forall_mem_cons.2 ⟨fun _ => c27_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row28 : ∀ π ∈ familyList, p28 ≠ π → HasEvenCert (p28 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c28_0,
    List.forall_mem_cons.2 ⟨fun _ => c28_1,
    List.forall_mem_cons.2 ⟨fun _ => c28_2,
    List.forall_mem_cons.2 ⟨fun _ => c28_3,
    List.forall_mem_cons.2 ⟨fun _ => c28_4,
    List.forall_mem_cons.2 ⟨fun _ => c28_5,
    List.forall_mem_cons.2 ⟨fun _ => c28_6,
    List.forall_mem_cons.2 ⟨fun _ => c28_7,
    List.forall_mem_cons.2 ⟨fun _ => c28_8,
    List.forall_mem_cons.2 ⟨fun _ => c28_9,
    List.forall_mem_cons.2 ⟨fun _ => c28_10,
    List.forall_mem_cons.2 ⟨fun _ => c28_11,
    List.forall_mem_cons.2 ⟨fun _ => c28_12,
    List.forall_mem_cons.2 ⟨fun _ => c28_13,
    List.forall_mem_cons.2 ⟨fun _ => c28_14,
    List.forall_mem_cons.2 ⟨fun _ => c28_15,
    List.forall_mem_cons.2 ⟨fun _ => c28_16,
    List.forall_mem_cons.2 ⟨fun _ => c28_17,
    List.forall_mem_cons.2 ⟨fun _ => c28_18,
    List.forall_mem_cons.2 ⟨fun _ => c28_19,
    List.forall_mem_cons.2 ⟨fun _ => c28_20,
    List.forall_mem_cons.2 ⟨fun _ => c28_21,
    List.forall_mem_cons.2 ⟨fun _ => c28_22,
    List.forall_mem_cons.2 ⟨fun _ => c28_23,
    List.forall_mem_cons.2 ⟨fun _ => c28_24,
    List.forall_mem_cons.2 ⟨fun _ => c28_25,
    List.forall_mem_cons.2 ⟨fun _ => c28_26,
    List.forall_mem_cons.2 ⟨fun _ => c28_27,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c28_29,
    List.forall_mem_cons.2 ⟨fun _ => c28_30,
    List.forall_mem_cons.2 ⟨fun _ => c28_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row29 : ∀ π ∈ familyList, p29 ≠ π → HasEvenCert (p29 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c29_0,
    List.forall_mem_cons.2 ⟨fun _ => c29_1,
    List.forall_mem_cons.2 ⟨fun _ => c29_2,
    List.forall_mem_cons.2 ⟨fun _ => c29_3,
    List.forall_mem_cons.2 ⟨fun _ => c29_4,
    List.forall_mem_cons.2 ⟨fun _ => c29_5,
    List.forall_mem_cons.2 ⟨fun _ => c29_6,
    List.forall_mem_cons.2 ⟨fun _ => c29_7,
    List.forall_mem_cons.2 ⟨fun _ => c29_8,
    List.forall_mem_cons.2 ⟨fun _ => c29_9,
    List.forall_mem_cons.2 ⟨fun _ => c29_10,
    List.forall_mem_cons.2 ⟨fun _ => c29_11,
    List.forall_mem_cons.2 ⟨fun _ => c29_12,
    List.forall_mem_cons.2 ⟨fun _ => c29_13,
    List.forall_mem_cons.2 ⟨fun _ => c29_14,
    List.forall_mem_cons.2 ⟨fun _ => c29_15,
    List.forall_mem_cons.2 ⟨fun _ => c29_16,
    List.forall_mem_cons.2 ⟨fun _ => c29_17,
    List.forall_mem_cons.2 ⟨fun _ => c29_18,
    List.forall_mem_cons.2 ⟨fun _ => c29_19,
    List.forall_mem_cons.2 ⟨fun _ => c29_20,
    List.forall_mem_cons.2 ⟨fun _ => c29_21,
    List.forall_mem_cons.2 ⟨fun _ => c29_22,
    List.forall_mem_cons.2 ⟨fun _ => c29_23,
    List.forall_mem_cons.2 ⟨fun _ => c29_24,
    List.forall_mem_cons.2 ⟨fun _ => c29_25,
    List.forall_mem_cons.2 ⟨fun _ => c29_26,
    List.forall_mem_cons.2 ⟨fun _ => c29_27,
    List.forall_mem_cons.2 ⟨fun _ => c29_28,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c29_30,
    List.forall_mem_cons.2 ⟨fun _ => c29_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row30 : ∀ π ∈ familyList, p30 ≠ π → HasEvenCert (p30 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c30_0,
    List.forall_mem_cons.2 ⟨fun _ => c30_1,
    List.forall_mem_cons.2 ⟨fun _ => c30_2,
    List.forall_mem_cons.2 ⟨fun _ => c30_3,
    List.forall_mem_cons.2 ⟨fun _ => c30_4,
    List.forall_mem_cons.2 ⟨fun _ => c30_5,
    List.forall_mem_cons.2 ⟨fun _ => c30_6,
    List.forall_mem_cons.2 ⟨fun _ => c30_7,
    List.forall_mem_cons.2 ⟨fun _ => c30_8,
    List.forall_mem_cons.2 ⟨fun _ => c30_9,
    List.forall_mem_cons.2 ⟨fun _ => c30_10,
    List.forall_mem_cons.2 ⟨fun _ => c30_11,
    List.forall_mem_cons.2 ⟨fun _ => c30_12,
    List.forall_mem_cons.2 ⟨fun _ => c30_13,
    List.forall_mem_cons.2 ⟨fun _ => c30_14,
    List.forall_mem_cons.2 ⟨fun _ => c30_15,
    List.forall_mem_cons.2 ⟨fun _ => c30_16,
    List.forall_mem_cons.2 ⟨fun _ => c30_17,
    List.forall_mem_cons.2 ⟨fun _ => c30_18,
    List.forall_mem_cons.2 ⟨fun _ => c30_19,
    List.forall_mem_cons.2 ⟨fun _ => c30_20,
    List.forall_mem_cons.2 ⟨fun _ => c30_21,
    List.forall_mem_cons.2 ⟨fun _ => c30_22,
    List.forall_mem_cons.2 ⟨fun _ => c30_23,
    List.forall_mem_cons.2 ⟨fun _ => c30_24,
    List.forall_mem_cons.2 ⟨fun _ => c30_25,
    List.forall_mem_cons.2 ⟨fun _ => c30_26,
    List.forall_mem_cons.2 ⟨fun _ => c30_27,
    List.forall_mem_cons.2 ⟨fun _ => c30_28,
    List.forall_mem_cons.2 ⟨fun _ => c30_29,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_cons.2 ⟨fun _ => c30_31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row31 : ∀ π ∈ familyList, p31 ≠ π → HasEvenCert (p31 * π⁻¹) :=
  List.forall_mem_cons.2 ⟨fun _ => c31_0,
    List.forall_mem_cons.2 ⟨fun _ => c31_1,
    List.forall_mem_cons.2 ⟨fun _ => c31_2,
    List.forall_mem_cons.2 ⟨fun _ => c31_3,
    List.forall_mem_cons.2 ⟨fun _ => c31_4,
    List.forall_mem_cons.2 ⟨fun _ => c31_5,
    List.forall_mem_cons.2 ⟨fun _ => c31_6,
    List.forall_mem_cons.2 ⟨fun _ => c31_7,
    List.forall_mem_cons.2 ⟨fun _ => c31_8,
    List.forall_mem_cons.2 ⟨fun _ => c31_9,
    List.forall_mem_cons.2 ⟨fun _ => c31_10,
    List.forall_mem_cons.2 ⟨fun _ => c31_11,
    List.forall_mem_cons.2 ⟨fun _ => c31_12,
    List.forall_mem_cons.2 ⟨fun _ => c31_13,
    List.forall_mem_cons.2 ⟨fun _ => c31_14,
    List.forall_mem_cons.2 ⟨fun _ => c31_15,
    List.forall_mem_cons.2 ⟨fun _ => c31_16,
    List.forall_mem_cons.2 ⟨fun _ => c31_17,
    List.forall_mem_cons.2 ⟨fun _ => c31_18,
    List.forall_mem_cons.2 ⟨fun _ => c31_19,
    List.forall_mem_cons.2 ⟨fun _ => c31_20,
    List.forall_mem_cons.2 ⟨fun _ => c31_21,
    List.forall_mem_cons.2 ⟨fun _ => c31_22,
    List.forall_mem_cons.2 ⟨fun _ => c31_23,
    List.forall_mem_cons.2 ⟨fun _ => c31_24,
    List.forall_mem_cons.2 ⟨fun _ => c31_25,
    List.forall_mem_cons.2 ⟨fun _ => c31_26,
    List.forall_mem_cons.2 ⟨fun _ => c31_27,
    List.forall_mem_cons.2 ⟨fun _ => c31_28,
    List.forall_mem_cons.2 ⟨fun _ => c31_29,
    List.forall_mem_cons.2 ⟨fun _ => c31_30,
    List.forall_mem_cons.2 ⟨fun h => absurd rfl h,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem familyList_cert :
    ∀ σ ∈ familyList, ∀ π ∈ familyList, σ ≠ π → HasEvenCert (σ * π⁻¹) :=
  List.forall_mem_cons.2 ⟨row0,
    List.forall_mem_cons.2 ⟨row1,
    List.forall_mem_cons.2 ⟨row2,
    List.forall_mem_cons.2 ⟨row3,
    List.forall_mem_cons.2 ⟨row4,
    List.forall_mem_cons.2 ⟨row5,
    List.forall_mem_cons.2 ⟨row6,
    List.forall_mem_cons.2 ⟨row7,
    List.forall_mem_cons.2 ⟨row8,
    List.forall_mem_cons.2 ⟨row9,
    List.forall_mem_cons.2 ⟨row10,
    List.forall_mem_cons.2 ⟨row11,
    List.forall_mem_cons.2 ⟨row12,
    List.forall_mem_cons.2 ⟨row13,
    List.forall_mem_cons.2 ⟨row14,
    List.forall_mem_cons.2 ⟨row15,
    List.forall_mem_cons.2 ⟨row16,
    List.forall_mem_cons.2 ⟨row17,
    List.forall_mem_cons.2 ⟨row18,
    List.forall_mem_cons.2 ⟨row19,
    List.forall_mem_cons.2 ⟨row20,
    List.forall_mem_cons.2 ⟨row21,
    List.forall_mem_cons.2 ⟨row22,
    List.forall_mem_cons.2 ⟨row23,
    List.forall_mem_cons.2 ⟨row24,
    List.forall_mem_cons.2 ⟨row25,
    List.forall_mem_cons.2 ⟨row26,
    List.forall_mem_cons.2 ⟨row27,
    List.forall_mem_cons.2 ⟨row28,
    List.forall_mem_cons.2 ⟨row29,
    List.forall_mem_cons.2 ⟨row30,
    List.forall_mem_cons.2 ⟨row31,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem family_evenCycleIntersecting : EvenCycleIntersecting family := fun σ hσ π hπ hne =>
  exists_even_of_cert _ (familyList_cert σ (List.mem_toFinset.1 hσ) π (List.mem_toFinset.1 hπ) hne)

end Eventown
