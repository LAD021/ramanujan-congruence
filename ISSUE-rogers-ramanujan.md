# Draft: issue for AxiomMath/RogersRamanujan (pre-approval, not a PR yet)

Title: Would you consider adding a formalised Ramanujan partition congruence?

Body:

```
Hello,

I have a Lean 4 development that proves Ramanujan's 1919 congruence

    p(5n + 4) ≡ 0 (mod 5)

for every n, where p(n) counts the integer partitions of n.

Statement:

    theorem ramanujan_partition_five_unconditional (k : Nat) :
        ((Fintype.card (Nat.Partition (5 * k + 4)) : Int) : ZMod 5) = 0

It is unconditional, has no sorry, and #print axioms gives exactly
[propext, Classical.choice, Quot.sound].

The proof uses this library rather than re-deriving q-series facts: it needs

  - hasSum_qPochhammerInf_self        (Euler's pentagonal theorem), and
  - hasSum_qPochhammerInf_self_pow_three  (Jacobi's E^3 identity).

Route: E^4 = E * E^3, then a residue count mod 5 on pent(j) + tri(k) shows every
term of E^4 at an exponent ≡ 4 (mod 5) has coefficient divisible by 5.

Before opening a PR I would like to ask:

  1. Is this in scope for the library?
  2. Where would it belong in the directory layout?
  3. Do you have a preference among (a) a new file for the congruence,
     or (b) splitting it into the pieces it needs (partition generating
     function, E^5 = E(X^5), the strong induction)?
  4. Do you have a contributing guide or conventions I should follow?

Disclosure: this development was written with substantial AI assistance, and the
present author has not reviewed every line. I am asking before opening a PR because
I do not want to waste reviewers' time. If the answer is that this is better kept in
a standalone repository, that is completely fine - I will do that instead.

The code is about 550 lines across 7 files and depends only on Mathlib plus this
library. I am happy to share it first as a branch or a fork if that helps.

Thank you.
```

## Notes for the human before posting

- 上游地址：https://github.com/AxiomMath/RogersRamanujan
- **先发 Issue，不发 PR。** mathlib 的贡献指南明确说「先在讨论中说明价值再开 PR」会让 reviewer 更愿意看；
  对没有 CONTRIBUTING 的库更是如此。
- 如果对方说欢迎：把 `RamanujanCongruence/` 里那 7 个文件改成对方的命名空间，按他们的目录放，再开 PR。
- 如果对方说不合适：直接走独立仓库（已备好）。
- **不要**把这个 Issue 写成 PR 描述；先把「要不要」问清楚。
