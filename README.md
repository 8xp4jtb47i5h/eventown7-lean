# Sylow 2-subgroups are not the largest even-cycle-intersecting families of S₇, in Lean 4

A family `F ⊆ S_n` is *even-cycle-intersecting* if `σπ⁻¹` has a cycle of even length for all
distinct `σ, π ∈ F`. N. Lindzey, [*An Eventown Result for Permutations*](https://arxiv.org/abs/2601.12613)
(arXiv:2601.12613), proves `|F| ≤ 2^(n-1)`, with equality for Sylow 2-subgroups when `n` is a
power of two, and conjectures:

> The Sylow 2-subgroups and their double-translates are the extremal even-cycle-intersecting
> families of `S_n` for all `n ≥ 2`.

This fails for `n = 7`. The Sylow 2-subgroups of `S₇` have order 16, but there is an
even-cycle-intersecting family of 32 permutations. Since 32 does not divide `7! = 5040`, the family
is not a coset of a subgroup.

- `Eventown.exists_family_32`: an even-cycle-intersecting family `F ⊆ S₇` with `|F| = 32`.
- `Eventown.sylow_two_card`: every Sylow 2-subgroup of `S₇` has order 16.
- `Eventown.sylow_not_extremal`: it is not true that, for all `n ≥ 2`, every even-cycle-intersecting
  family of `S_n` is at most as large as a Sylow 2-subgroup. The conjecture implies this bound,
  because a Sylow 2-subgroup is itself even-cycle-intersecting.

## The family

In one-line notation on `{0,…,6}` (the permutation maps `i` to the `i`-th digit):

```
0123456 6531402 6520413 6543120 6142530 6204531 6241350 6513420 2601354 5402631 6345210 2413560 4365012 5640213 4160532 5613240 4563102 4061352 4250613 5631204 2305614 4231605 0524316 2106534 4506231 2460513 4213650 2503164 0321546 0425136 2605431 2431506
```

It was found by an exact branch-and-bound maximum-clique search in the Cayley graph of `S₇` whose
connection set is the permutations with an even cycle, and re-checked by an independent script. The
same search gives maximum family sizes 8, 8 and 16 for `n = 4, 5, 6`, matching the Sylow orders
there; whether 32 is the maximum for `n = 7` (the paper's bound is 64) is not settled here.

## The proof

- `Eventown7/Bridge.lean`: if every cycle of `g ∈ S₇` has odd length, the lengths lie in
  `{3, 5, 7}`, so `g¹⁰⁵ = 1`. A point `x` and an even `c ∈ {2, 4, 6}` with `gᶜ x = x` but
  `g^(105 mod c) x ≠ x` therefore certify an even cycle.
- `Eventown7/Witness.lean`: the family, and `decide +kernel` checks of its size and of the
  certificate for every ordered pair of distinct members.
- `Eventown7/Sylow.lean`: `|S₇| = 5040 = 2⁴ · 315`, so Sylow 2-subgroups have order 16.

## Repository map

- `Challenge.lean`: the definition and statements. This is the file to audit.
- `Solution.lean`: the same statements, proved.
- `Eventown7/Defs.lean`: the definition again, for the proof to import.
- `comparator.json`, `formalization.yaml`: Comparator configuration and metadata.

## Build and check

```
lake exe cache get
lake build
scripts/verify-comparator.sh
```

Toolchain: Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.
