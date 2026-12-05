# ramanujan-congruence

A formally verified proof, in Lean 4, of Ramanujan's 1919 congruence

```
p(5n + 4) ≡ 0 (mod 5)   for every n ≥ 0
```

where `p(n)` is the number of integer partitions of `n`.

```lean
theorem ramanujan_partition_five_unconditional (k : ℕ) :
    ((Fintype.card (Nat.Partition (5 * k + 4)) : ℤ) : ZMod 5) = 0
```

Unconditional. `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]`;
there are no `sorry`s, no custom axioms, and no `native_decide`.

Verified against Lean `v4.36.0` and Mathlib `v4.36.0`.

## Why a separate repository

Mathlib's contribution guidance suggests a standalone repository, with Mathlib as a
dependency, for material outside the maintainers' areas of expertise. This development
also depends on [`RogersRamanujan`](https://github.com/AxiomMath/RogersRamanujan) for the
q-series facts about `(q; q)_∞`; Mathlib does not accept code that depends on non-Mathlib
packages, so this cannot be upstreamed as-is.

## Proof outline

Let `E = (q; q)_∞` be the Euler function.

1. **Euler's pentagonal theorem** (from Mathlib):
   `E = ∑_{j∈ℤ} (−1)^j q^{j(3j−1)/2}`
2. **Jacobi's identity** (from `RogersRamanujan`):
   `E^3 = ∑_{k≥0} (−1)^k (2k+1) q^{k(k+1)/2}`
3. Multiply: `E^4 = E · E^3`, a double sum indexed by `ℤ × ℕ`.
4. **Residue count modulo 5.** With `pent(j) = j(3j−1)/2` and `tri(k) = k(k+1)/2`,
   modulo 5 one has `pent(j) ∈ {0,1,2}` and `tri(k) ∈ {0,1,3}`. So `pent + tri ≡ 4`
   forces `tri(k) ≡ 3`, i.e. `k ≡ 2 (mod 5)`, hence `2k+1 ≡ 0 (mod 5)`. Every term of
   `E^4` at an exponent `≡ 4 (mod 5)` therefore has coefficient divisible by 5, so the
   whole coefficient vanishes in `ZMod 5`.
5. Convert `E^4` vanishing at `n ≡ 4` into `p(n) ≡ 0 (mod 5)` via
   `pSeries * eulerPhi = 1` and `E^5 = E(X^5)`.

## Files

| File | Contents |
|---|---|
| `RamanujanCongruence/Basic.lean` | `substFive` (the substitution `X ↦ X^5`) |
| `RamanujanCongruence/PartitionGen.lean` | generating-function facts for `Nat.Partition` |
| `RamanujanCongruence/EulerPhi.lean` | `eulerPhi`, Euler's function mod 5 |
| `RamanujanCongruence/FifthPower.lean` | `E^5 = E(X^5)` in characteristic 5 |
| `RamanujanCongruence/Congruence.lean` | the strong induction turning vanishing of `E^4` at `n ≡ 4` into the partition congruence |
| `RamanujanCongruence/PartitionSeries.lean` | `pSeries`, `pSeries * eulerPhi = 1`, `coeff_pSeries` |
| `RamanujanCongruence/JacobiRoute.lean` | the main theorem |

## Build

```
lake exe cache get
lake build
```

First build fetches Mathlib, which is large.

## Status and caveats

**This code has not been reviewed by anyone.** It was written with substantial AI
assistance, and the author made at least two substantive mistakes during development
that the axiom audit could not catch (a sign error in a related statement, and a wrong
conclusion drawn from grepping for invented lemma names). Treat it accordingly:

- `#print axioms` shows which axioms are used; it says nothing about whether the
  *statement* is the intended one.
- The statement has not been independently reviewed. Mathlib contains no partition
  congruence to compare against, so there is no pre-existing proposition to match.
- Only Lean's own kernel was used. No independent kernel (nanoda, lean4checker,
  con-leche, con-ron) has checked the export.

## References

- S. Ramanujan, *Some properties of `p(n)`, the number of partitions of `n`*,
  Proc. Cambridge Philos. Soc. 19 (1919), 207–210.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*,
  Theorem 359.
- B. C. Berndt, *Number Theory in the Spirit of Ramanujan*, Chapter 4.
## How this was made

| Role | Who |
|---|---|
| Model | **DeepSeek `deepseek-v4.1-flash`** |
| Agent harness | **DeepSeek Harness (DSH)** desktop |
| Human | set the goal, chose the direction each round, rejected wrong paths, and supplied the methodology ("look at the statement first") |

The full trajectory, **including every dead end and mistake**, is in
[`docs/ai-trajectory.md`](docs/ai-trajectory.md). It records the five failed routes for
transferring the two-variable identity to `Z[X]`, the wrong turn that cost the most time
(concluding a route was unavailable by grepping for lemma names that were invented), and
two verification scripts that were silently skipping work while printing PASS.

If you are using AI to formalise something, the section worth reading is the pitfall
inventory: it is organised by cost, not by success.
