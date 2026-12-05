import Mathlib
import RamanujanCongruence.Basic
import RamanujanCongruence.PartitionGen
import RamanujanCongruence.FifthPower
import RamanujanCongruence.EulerPhi

/-!
# 模 5 的划分生成函数与欧拉函数的六条基本事实

从 `Ramanujan/Qs/Five.lean` 拆出来：那边混着条件式定理（依赖五重积链），
投稿只需要这里这几条。

依赖：`Defs`（`substFive`）、`PartitionGen`、`FifthPower`、`EulerPhi` —— 全部洁净。
-/

namespace RamanujanCongruence

open PowerSeries

/-- 模 5 的 p(n) 生成函数：genFun 取 f ≡ 1，再打到 ZMod 5。 -/
noncomputable def pSeries : (ZMod 5)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod 5)) (Nat.Partition.genFun (fun _ _ => (1 : ℤ)))

/-- ℤ 上欧拉级数的常数项是 1。 -/
theorem pentagonalSeries_coeff_zero (R : Type*) [CommRing R] :
    (PowerSeries.pentagonalSeries R).coeff 0 = 1 := by
  have h0 : pentagonal (0 : ℤ) = 0 := by decide
  rw [← h0]
  simpa using (PowerSeries.coeff_pentagonalSeries_pentagonal (R := R) (0 : ℤ))

/-- p(n) 的生成函数（模 5）的系数就是分拆数。 -/
theorem coeff_pSeries (n : ℕ) :
    pSeries.coeff n = ((Fintype.card (Nat.Partition n) : ℤ) : ZMod 5) := by
  rw [pSeries, PowerSeries.coeff_map, Nat.Partition.coeff_genFun_one]
  simp

/-- E · P = 1（模 5），由 ℤ 上的恒等式取模得到。 -/
theorem pSeries_mul_euler : pSeries * eulerPhi = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 5)))
    Nat.Partition.genFun_one_mul_euler
  simpa [pSeries, eulerPhi] using h

/-- E 的常数项为 1。 -/
theorem eulerPhi_coeff_zero : eulerPhi.coeff 0 = 1 := by
  rw [eulerPhi, PowerSeries.coeff_map, pentagonalSeries_coeff_zero ℤ]
  simp

/-- E^5 = E(X^5)（模 5）。 -/
theorem eulerPhi_pow_five : eulerPhi ^ 5 = substFive eulerPhi := pow_five_eq_substFive _

end RamanujanCongruence