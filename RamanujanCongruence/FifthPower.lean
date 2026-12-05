import Mathlib
import RamanujanCongruence.Basic

/-!
# 模 5 的「新生儿梦想」：E(X)^5 = E(X^5)

设 `E = ∑_n (pentagonalSeries).coeff n • X^n`（欧拉函数 `∏_{m≥1}(1 - X^m)` 的幂级数版）。
在特征 5 的环里 `(1 - X^m)^5 = 1 - X^{5m}`（二项式展开的中间项系数 C(5,k) 都被 5 整除），于是

  `E(X)^5 = ∏_m (1 - X^{5m}) = E(X^5)`。

本文件在 `ZMod 5` 上证明它，而且证的是更强的一般事实：

  **对任意幂级数 `f : (ZMod 5)⟦X⟧`，都有 `f ^ 5 = substFive f`**

即幂级数环上的 Frobenius 映射：`(∑ aₙ X^n)^5 = ∑ aₙ X^{5n}`，因为 `aₙ^5 = aₙ` in `ZMod 5`。
把 `f` 取成 `E` 就得到 `E(X)^5 = E(X^5)`。

## 引用来源（全部来自本项目已 pin 的 mathlib）

* `PowerSeries.pentagonalSeries R`：`Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`；
  它与无穷乘积相等由同文件的 `PowerSeries.WithPiTopology.tprod_one_sub_X_pow` 给出
  （本文件不需要无穷乘积，只把 `pentagonalSeries` 当作 E 的载体）。
* `PowerSeries.expand p hp : PowerSeries R →ₐ[R] PowerSeries R`（`X ↦ X^p`）与
  `PowerSeries.coeff_expand : (φ.expand p hp).coeff n = if p ∣ n then φ.coeff (n / p) else 0`：
  `Mathlib.RingTheory.PowerSeries.Expand`。
* `PowerSeries.map_frobenius_expand [ExpChar R p] : (f.expand p hp).map (frobenius R p) = f ^ p`：
  同上文件。
* `ZMod.frobenius_zmod [Fact p.Prime] : frobenius (ZMod p) p = RingHom.id _`（由 Fermat 小定理
  `ZMod.pow_card`）：`Mathlib.FieldTheory.Finite.Basic`。
* `def frobenius [ExpChar R p] : R →+* R`：`Mathlib.Algebra.CharP.Lemmas`。

## 数学背景

"新生儿梦想" (freshman's dream) 在特征 p 的交换环里成立：`(x+y)^p = x^p + y^p`。
它是 Ramanujan 同余 `p(5n+4) ≡ 0 (mod 5)` 证明的起点：
E(X)^5 = E(X^5) 说明 `p(5n+4)` 只可能来自 E(X^5) 的系数，从而落回低一次的方程。
-/

namespace RamanujanCongruence

open PowerSeries

/-- 5 是素数（局部 instance，仅本文件使用），它让 `ZMod 5` 成为特征 5 的域，
从而 `frobenius (ZMod 5) 5` 与 `ExpChar (ZMod 5) 5` 可以自动合成。 -/
local instance instFactFivePrime : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `substFive` 就是变量替换 `X ↦ X^5`，即 `PowerSeries.expand 5`。

两者都由同一个系数公式 `coeff n ↦ if 5 ∣ n then f.coeff (n / 5) else 0` 决定。 -/
theorem substFive_eq_expand (f : (ZMod 5)⟦X⟧) (hp : (5 : ℕ) ≠ 0) :
    substFive f = f.expand 5 hp := by
  ext n
  rw [coeff_substFive, PowerSeries.coeff_expand]

/-- 模 5 的 Frobenius 映射 `x ↦ x^5` 在 `ZMod 5` 上是恒等（Fermat 小定理），
所以按系数作用在幂级数上也不改变任何幂级数。 -/
theorem map_frobenius_five (g : (ZMod 5)⟦X⟧) :
    g.map (frobenius (ZMod 5) 5) = g := by
  rw [ZMod.frobenius_zmod 5, PowerSeries.map_id]
  rfl

/-- **模 5 的新生儿梦想（幂级数版）**：在 `(ZMod 5)⟦X⟧` 里对任意 `f` 有
`f ^ 5 = substFive f`，即 `(∑ aₙ X^n)^5 = ∑ aₙ X^{5n}`。 -/
theorem pow_five_eq_substFive (f : (ZMod 5)⟦X⟧) : f ^ 5 = substFive f := by
  have hp : (5 : ℕ) ≠ 0 := by norm_num
  rw [substFive_eq_expand f hp, ← PowerSeries.map_frobenius_expand (p := 5) (hp := hp),
    map_frobenius_five]

/-- 单个欧拉因子的新生儿梦想：`(1 - X^k)^5 = 1 - X^{5k}` in `(ZMod 5)⟦X⟧`。 -/
theorem pow_five_one_sub_X_pow (k : ℕ) :
    ((1 : (ZMod 5)⟦X⟧) - X ^ k) ^ 5 = 1 - X ^ (5 * k) := by
  have hp : (5 : ℕ) ≠ 0 := by norm_num
  rw [pow_five_eq_substFive, substFive_eq_expand _ hp, map_sub, map_one, map_pow,
    PowerSeries.expand_X, ← pow_mul]

/-- **E(X)^5 = E(X^5)（模 5）**，其中 E 是欧拉函数 `∏_m (1 - X^m)`
（mathlib 中的载体是 `PowerSeries.pentagonalSeries (ZMod 5)`，由五边形数定理与乘积相等）。 -/
theorem euler_pow_five :
    (PowerSeries.pentagonalSeries (ZMod 5)) ^ 5 =
      substFive (PowerSeries.pentagonalSeries (ZMod 5)) :=
  pow_five_eq_substFive _

/-- 系数形式的推论（组装 Ramanujan 同余 `p(5n+4) ≡ 0 (mod 5)` 时最好用）：
`E^5` 的 n 次系数只在 `5 ∣ n` 时可能非零，且等于 `E` 的 `n/5` 次系数。 -/
theorem coeff_euler_pow_five (n : ℕ) :
    ((PowerSeries.pentagonalSeries (ZMod 5)) ^ 5).coeff n =
      if 5 ∣ n then (PowerSeries.pentagonalSeries (ZMod 5)).coeff (n / 5) else 0 := by
  rw [euler_pow_five, coeff_substFive]

end RamanujanCongruence
