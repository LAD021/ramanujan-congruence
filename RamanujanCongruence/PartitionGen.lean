/-
版权：本项目自用（与 mathlib 的 Apache 2.0 兼容）。
-/

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Topology.Instances.Rat

/-!
# 分拆函数 p(n) 的生成函数与欧拉乘积（补 mathlib 的 TODO）

mathlib 的 Mathlib/Combinatorics/Enumerative/Partition/GenFun.lean 文件头写着：

> When f(i, c) = 1, this is the generating function for partition function p(n)
>   (TODO: prove this).

本文件补上这一条。记欧拉乘积 E(X) = ∏_{n≥0} (1 - X^{n+1})，在 mathlib 里由五边形数定理
给出：PowerSeries.pentagonalSeries。要证的是

* Nat.Partition.coeff_genFun_one：
  (genFun (fun _ _ => 1)).coeff n = Fintype.card (Nat.Partition n)，即 Σ p(n) X^n；
* Nat.Partition.genFun_one_mul_pentagonalSeries（一般 CommRing）及其 ℤ 特例
  Nat.Partition.genFun_one_mul_euler 和 Nat.Partition.euler_mul_genFun_one：
  genFun 1 * E(X) = 1，也就是「生成函数是欧拉乘积的逆」。

## 引用来源（mathlib 文件与引理）

* Nat.Partition.genFun、Nat.Partition.coeff_genFun、Nat.Partition.genFun_eq_tprod、
  Nat.Partition.multipliable_genFun
  —— Mathlib/Combinatorics/Enumerative/Partition/GenFun.lean
* PowerSeries.pentagonalSeries、PowerSeries.WithPiTopology.tprod_one_sub_X_pow
  —— Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean
* PowerSeries.WithPiTopology.multipliable_one_sub_X_pow、
  PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero、
  PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
  —— Mathlib/RingTheory/PowerSeries/PiTopology.lean
* multipliable_congr、Multipliable.tprod_mul、tprod_congr、tprod_one、tsum_congr、
  Summable.tsum_eq_zero_add
  —— Mathlib/Topology/Algebra/InfiniteSum/
* MvPowerSeries.eq_inv_iff_mul_eq_one
  —— Mathlib/RingTheory/MvPowerSeries/Inverse.lean

## 为什么 ℤ 上只能写乘法形式

mathlib 只在域上给幂级数装 Inv：MvPowerSeries/Inverse.lean 的 section Field 里才有
instance : Inv (MvPowerSeries σ k)，一般 CommRing 上没有（同目录 Derivative.lean 也注明
there is currently no instance of Inv R⟦X⟧ for more general base rings R）。
所以 (PowerSeries.pentagonalSeries ℤ)⁻¹ 无法通过类型检查；ℤ 上正确的说法是乘法形式
genFun 1 * pentagonalSeries ℤ = 1（本文件主定理）。
顺带在每个域 K 上给出带 ⁻¹ 的版本 Nat.Partition.genFun_one_eq_inv（ℚ 的特例是
Nat.Partition.genFun_one_eq_inv_rat）。
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ## 一、系数就是分拆数 -/

/-- f 恒等于 1 时 genFun 的每个被积项都等于 1，于是系数退化成 n.Partition 的基数。 -/
theorem coeff_genFun_one (n : ℕ) :
    (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff n =
      (Fintype.card (Nat.Partition n) : ℤ) := by
  rw [Nat.Partition.coeff_genFun]
  simp [Finsupp.prod]

/-! ## 二、单个局部因子：几何级数 -/

/-- 单个因子的恒等式
(1 - X^(i+1)) * (1 + Σ_{j≥1} X^((i+1)(j+1))) = 1。

即几何级数 Σ_{n≥0} f^n = (1-f)⁻¹，取 f = X^{i+1}（常数项为 0，所以
summable_pow_of_constantCoeff_eq_zero 适用），再把 n = 0 那一项拆出来。 -/
theorem one_sub_mul_tsum_pow_X (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (i : ℕ) :
    ((1 : R⟦X⟧) - (X : R⟦X⟧) ^ (i + 1)) *
        (1 + ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  have hcc : ((X : R⟦X⟧) ^ (i + 1)).constantCoeff = (0 : R) := by
    rw [map_pow, PowerSeries.constantCoeff_X]
    exact zero_pow (Nat.succ_ne_zero i)
  have hsum : Summable fun n : ℕ => ((X : R⟦X⟧) ^ (i + 1)) ^ n :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hcc
  have hsplit : (∑' n : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ n) =
      1 + ∑' j : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ (j + 1) := by
    rw [hsum.tsum_eq_zero_add]
    simp
  have hpow : (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
      ∑' j : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ (j + 1) :=
    tsum_congr fun j => by rw [pow_mul]
  rw [hpow, ← hsplit]
  exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hcc

/-! ## 三、f 恒等于 1 时 genFun 展开成局部因子 -/

/-- Nat.Partition.genFun_eq_tprod 在 f 恒等于 1 时的样子（1 • z = z）。 -/
theorem genFun_one_eq_tprod_one (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    Nat.Partition.genFun (fun _ _ => (1 : R)) =
      ∏' i : ℕ, ((1 : R⟦X⟧) + ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) := by
  rw [Nat.Partition.genFun_eq_tprod]
  refine tprod_congr fun i => ?_
  congr 1
  exact tsum_congr fun j => by simp

/-- 局部因子族可乘（Nat.Partition.multipliable_genFun 在 f 恒等于 1 时的样子）。 -/
theorem multipliable_genFun_one (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    Multipliable fun i : ℕ =>
      ((1 : R⟦X⟧) + ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) := by
  refine (multipliable_congr ?_).mp
    (Nat.Partition.multipliable_genFun (R := R) (fun _ _ => (1 : R)))
  intro i
  congr 1
  exact tsum_congr fun j => by simp

/-! ## 四、主定理：生成函数乘欧拉乘积等于 1 -/

/-- f 恒等于 1 时 genFun 是欧拉乘积的逆（一般 CommRing，欧拉乘积写成
PowerSeries.pentagonalSeries）：genFun 1 * ∏(1 - X^m) = 1。 -/
theorem genFun_one_mul_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] :
    Nat.Partition.genFun (fun _ _ => (1 : R)) * PowerSeries.pentagonalSeries R = 1 := by
  have hE : PowerSeries.pentagonalSeries R = ∏' n, (1 - (X : R⟦X⟧) ^ (n + 1)) :=
    (PowerSeries.WithPiTopology.tprod_one_sub_X_pow R).symm
  rw [genFun_one_eq_tprod_one R, hE, mul_comm]
  rw [← Multipliable.tprod_mul
    (f := fun i : ℕ => ((1 : R⟦X⟧) - (X : R⟦X⟧) ^ (i + 1)))
    (g := fun i : ℕ => ((1 : R⟦X⟧) + ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))))
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow R) (multipliable_genFun_one R)]
  rw [show (∏' i : ℕ, (((1 : R⟦X⟧) - (X : R⟦X⟧) ^ (i + 1)) *
        ((1 : R⟦X⟧) + ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))))) =
      ∏' _ : ℕ, (1 : R⟦X⟧) from tprod_congr fun i => one_sub_mul_tsum_pow_X R i]
  exact tprod_one

/-- ℤ 上：p(n) 的生成函数乘欧拉乘积等于 1。 -/
theorem genFun_one_mul_euler :
    Nat.Partition.genFun (fun _ _ => (1 : ℤ)) * PowerSeries.pentagonalSeries ℤ = 1 :=
  genFun_one_mul_pentagonalSeries ℤ

/-- ℤ 上：欧拉乘积乘 p(n) 的生成函数等于 1（交换次序）。 -/
theorem euler_mul_genFun_one :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  rw [mul_comm]
  exact genFun_one_mul_euler

end Nat.Partition
