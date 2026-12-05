import Mathlib

/-!
# 欧拉函数 `E(X) = ∏(1-X^m)` 模 5

只依赖 Mathlib，没有任何本项目/第三方依赖。
（原在 `Ramanujan/Qs/Axioms.lean` 里；为了投稿拆分出来——那个文件名有误导性。）
-/

open PowerSeries

namespace RamanujanCongruence

noncomputable section

/-- 欧拉函数 E(X) = ∏(1-X^m) 取模 5：直接由 ℤ 上的五边形级数模 5 得到。 -/
noncomputable abbrev eulerPhi : (ZMod 5)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod 5)) (PowerSeries.pentagonalSeries ℤ)

end

end RamanujanCongruence