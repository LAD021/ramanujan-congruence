import Mathlib

/-!
# 模 5 的公共定义

Ramanujan 分拆同余 p(5n+4) ≡ 0 (mod 5) 的形式化底座。

- E = 欧拉函数 ∏(1-X^m)（mathlib 里是 PowerSeries.pentagonalSeries）；
- substFive f = 把 f 的变量换成 X^5，即系数只留在 5 的倍数位置。
-/

namespace RamanujanCongruence

open PowerSeries

/-- 变量替换 X ↦ X^5：substFive f 的 n 次系数在 5 ∣ n 时等于 f 的 (n/5) 次系数，否则 0。 -/
noncomputable def substFive (f : (ZMod 5)⟦X⟧) : (ZMod 5)⟦X⟧ :=
  PowerSeries.mk fun n => if 5 ∣ n then f.coeff (n / 5) else 0

@[simp]
theorem coeff_substFive (f : (ZMod 5)⟦X⟧) (n : ℕ) :
    (substFive f).coeff n = if 5 ∣ n then f.coeff (n / 5) else 0 := by
  simp [substFive]

theorem coeff_substFive_eq_zero {f : (ZMod 5)⟦X⟧} {n : ℕ} (h : ¬ 5 ∣ n) :
    (substFive f).coeff n = 0 := by
  simp [h]

theorem coeff_substFive_of_dvd {f : (ZMod 5)⟦X⟧} {n : ℕ} (h : 5 ∣ n) :
    (substFive f).coeff n = f.coeff (n / 5) := by
  simp [h]

end RamanujanCongruence
