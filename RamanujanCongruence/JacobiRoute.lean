import RamanujanCongruence.Congruence
import RamanujanCongruence.PartitionSeries
import RogersRamanujan.NumberTheory.QTheory.JacobiTriangular
import RogersRamanujan.NumberTheory.QTheory.Pentagonal

/-!
# 走 Jacobi E³ 的路线：无条件 `p(5n+4) ≡ 0 (mod 5)`

五重积那条链（`Axioms.ramanujan_five_dissection_of_quintuple`）需要两条五重积假设。
本文件走一条**完全独立**的路：

* 欧拉乘积 `E = (X;X)_∞ = pentagonalSeries`（五边形数定理，RR 库 `QTheory/Pentagonal.lean`）；
* Jacobi 恒等式 `E³ = Σ_{k≥0} (-1)^k (2k+1) X^{k(k+1)/2}`
  （RR 库 `QTheory/JacobiTriangular.lean` 的 `hasSum_qPochhammerInf_self_pow_three`）；
* 于是 `E⁴ = E · E³` 的 `n` 次系数是 `Σ_{pent(j)+tri(k)=n} (-1)^{j+k}(2k+1)`。

模 5 的算术：`pent(j) mod 5 ∈ {0,1,2}`，`tri(k) mod 5 ∈ {0,1,3}`，且
`tri(k) ≡ 3 ⟺ k ≡ 2 (mod 5)`。所以 `n ≡ 4 (mod 5)` 时每一项都有 `k ≡ 2 (mod 5)`，
从而 `2k+1 ≡ 0 (mod 5)`——**每一项都被 5 整除**，故 `(E⁴).coeff n = 0`。

这条正是 `Congruence.coeff_eq_zero_of_five` 唯一缺的假设 `hVanish`，
于是主定理变成**无条件**的。

无 sorry、无 axiom、无 native_decide。
-/

namespace RamanujanCongruence

open PowerSeries
open scoped QTheory DiscreteTopology PowerSeries.WithPiTopology

noncomputable section

/-! ## 一、模 5 的算术 -/

/-- `2·pentagonal j = j(3j-1)` 取模 5：`pentagonal j = 3·j·(3j-1)`。 -/
theorem pentagonal_zmod5 (j : ℤ) :
    ((pentagonal j : ℕ) : ZMod 5) = 3 * (j : ZMod 5) * (3 * (j : ZMod 5) - 1) := by
  have h := congrArg (fun z : ℤ => (z : ZMod 5)) (two_mul_natCast_pentagonal j)
  push_cast at h
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  have h1 : (3 : ZMod 5) * (2 * ((pentagonal j : ℕ) : ZMod 5))
      = ((pentagonal j : ℕ) : ZMod 5) := by
    rw [← mul_assoc, h32, one_mul]
  rw [← h1, h]
  ring

/-- `2·C(k+1,2) = k(k+1)` 取模 5：`C(k+1,2) = 3·k·(k+1)`。 -/
theorem choose_two_zmod5 (k : ℕ) :
    (((k + 1).choose 2 : ℕ) : ZMod 5) = 3 * (k : ZMod 5) * ((k : ZMod 5) + 1) := by
  have hmain : ∀ m : ℕ, 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hchoose : (Nat.succ m).choose 2 = m + m.choose 2 := by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
        simp only [hchoose, Int.natCast_add, Int.natCast_succ]
        rw [mul_add, ih]
        ring
  have h2' : 2 * (((k + 1).choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    have hsucc : (((k + 1).choose 2 : ℕ) : ℤ) = (k : ℤ) + (k.choose 2 : ℤ) := by
      have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
        simpa only [Nat.choose_one_right] using Nat.choose_succ_succ k 1
      rw [hchoose]
      push_cast
      ring
    have hk := hmain k
    rw [hsucc, mul_add, hk]
    ring
  have h := congrArg (fun z : ℤ => (z : ZMod 5)) h2'
  push_cast at h
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  have h1 : (3 : ZMod 5) * (2 * ((((k + 1).choose 2 : ℕ)) : ZMod 5))
      = ((((k + 1).choose 2 : ℕ)) : ZMod 5) := by
    rw [← mul_assoc, h32, one_mul]
  rw [← h1, h]
  ring

/-- **关键残数检查**（25 种情形，内核 `decide`）：
若 `3a(3a-1) + 3b(b+1) = 4`（模 5），则 `2b+1 = 0`。 -/
theorem key_residue (a b : ZMod 5) :
    3 * a * (3 * a - 1) + 3 * b * (b + 1) = 4 → 2 * b + 1 = 0 := by
  revert a b
  decide

/-- 残数论证的组合形式：`n ≡ 4` 时 `k ≡ 2 (mod 5)`，故 `2k+1 ≡ 0`。 -/
theorem two_mul_add_one_eq_zero {n : ℕ} (hn : n % 5 = 4) (j : ℤ) (k : ℕ)
    (h : pentagonal j + (k + 1).choose 2 = n) :
    ((2 * (k : ZMod 5)) + 1) = 0 := by
  have hn4 : ((n : ℕ) : ZMod 5) = 4 := by
    rw [← ZMod.natCast_mod n 5, hn]
    norm_num
  have hcast : ((pentagonal j : ℕ) : ZMod 5) + (((k + 1).choose 2 : ℕ) : ZMod 5) = 4 := by
    rw [← Nat.cast_add, h]
    exact hn4
  rw [pentagonal_zmod5, choose_two_zmod5] at hcast
  exact key_residue (j : ZMod 5) (k : ZMod 5) hcast

/-! ## 二、`eulerPhi` 与它的两个 HasSum -/

/-- `X` 在 `(ZMod 5)⟦X⟧` 里拓扑幂零。 -/
theorem isTopologicallyNilpotent_X_zmod5 : IsTopologicallyNilpotent (X : (ZMod 5)⟦X⟧) := by
  refine PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_isNilpotent ?_
  have h0 : PowerSeries.constantCoeff (X : (ZMod 5)⟦X⟧) = 0 := by simp
  rw [h0]
  exact ⟨1, by simp⟩

/-- `eulerPhi = (X; X)_∞`。 -/
theorem eulerPhi_eq_qPochhammerInf : eulerPhi = (X; X)_∞ := by
  have h1 : (X; X)_∞ = PowerSeries.pentagonalSeries (ZMod 5) := by
    rw [qPochhammerInf_eq_tprod (a := (X : (ZMod 5)⟦X⟧)) (q := (X : (ZMod 5)⟦X⟧))
        isTopologicallyNilpotent_X_zmod5,
      ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow (R := ZMod 5)]
    exact tprod_congr (fun i => by rw [← pow_succ'])
  have h2 : eulerPhi = PowerSeries.pentagonalSeries (ZMod 5) := by
    ext n
    rw [eulerPhi, PowerSeries.coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
        PowerSeries.coeff_pentagonalSeries_pentagonal]
      simp
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn,
        PowerSeries.coeff_pentagonalSeries_eq_zero _ hn]
      simp
  rw [h2, h1]

/-- 整数的两种 `cast` 一致：`((n : ℤ) : R⟦X⟧) = C ((n : ℤ) : R)`。 -/
theorem intCast_eq_C (n : ℤ) :
    ((n : ℤ) : (ZMod 5)⟦X⟧) = PowerSeries.C ((n : ℤ) : ZMod 5) := by
  rw [PowerSeries.C_eq_algebraMap,
    ← map_intCast (algebraMap (ZMod 5) ((ZMod 5)⟦X⟧))]

/-- `k.negOnePow • X^m` 就是单项式 `X^m` 乘以符号。 -/
theorem smul_X_pow_eq_monomial (j : ℤ) :
    ((Int.negOnePow j : ℤˣ) • (X : (ZMod 5)⟦X⟧) ^ pentagonal j)
      = PowerSeries.monomial (pentagonal j) ((Int.negOnePow j : ℤ) : ZMod 5) := by
  rw [Units.smul_def, zsmul_eq_mul, intCast_eq_C, PowerSeries.monomial_eq_C_mul_X_pow]

/-- `E` 的五边形数 HasSum，写成单项式形式（ℤ 索引）。 -/
theorem hasSum_eulerPhi_mono :
    HasSum (fun j : ℤ => PowerSeries.monomial (pentagonal j) ((Int.negOnePow j : ℤ) : ZMod 5))
      eulerPhi := by
  have h := hasSum_qPochhammerInf_self (R := (ZMod 5)⟦X⟧) (q := (X : (ZMod 5)⟦X⟧))
    isTopologicallyNilpotent_X_zmod5
  rw [← eulerPhi_eq_qPochhammerInf] at h
  refine h.congr_fun (fun j => ?_)
  exact (smul_X_pow_eq_monomial j).symm

/-- Jacobi：`E³` 的 HasSum，写成单项式形式（ℕ 索引）。 -/
theorem hasSum_eulerPhi_cube_mono :
    HasSum (fun k : ℕ => PowerSeries.monomial ((k + 1).choose 2)
        ((-1 : ZMod 5) ^ k * ((2 * k + 1 : ℕ) : ZMod 5))) (eulerPhi ^ 3) := by
  have h := hasSum_qPochhammerInf_self_pow_three (R := (ZMod 5)⟦X⟧)
    (q := (X : (ZMod 5)⟦X⟧)) isTopologicallyNilpotent_X_zmod5
  rw [← eulerPhi_eq_qPochhammerInf] at h
  refine h.congr_fun (fun k => ?_)
  rw [PowerSeries.monomial_eq_C_mul_X_pow]
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
  push_cast
  ring

/-! ## 三、`E⁴` 的 HasSum 与系数 -/

/-- `E⁴ = E · E³` 展开成 `ℤ × ℕ` 上的单项式和。 -/
theorem hasSum_eulerPhi_four_mono :
    HasSum (fun p : ℤ × ℕ => PowerSeries.monomial (pentagonal p.1 + (p.2 + 1).choose 2)
        (((Int.negOnePow p.1 : ℤ) : ZMod 5) * ((-1 : ZMod 5) ^ p.2 * ((2 * p.2 + 1 : ℕ) : ZMod 5))))
      (eulerPhi ^ 4) := by
  have h := hasSum_eulerPhi_mono.mul_of_nonarchimedean' hasSum_eulerPhi_cube_mono
  rw [show eulerPhi * eulerPhi ^ 3 = eulerPhi ^ 4 from by ring] at h
  refine h.congr_fun (fun p => ?_)
  rw [PowerSeries.monomial_mul_monomial]

/-- **每一项在 `n ≡ 4 (mod 5)` 处的系数都是 0。** -/
theorem coeff_monomial_term_eq_zero {n : ℕ} (hn : n % 5 = 4) (j : ℤ) (k : ℕ) :
    ((PowerSeries.monomial (pentagonal j + (k + 1).choose 2)
        (((Int.negOnePow j : ℤ) : ZMod 5) *
          ((-1 : ZMod 5) ^ k * ((2 * k + 1 : ℕ) : ZMod 5))) : (ZMod 5)⟦X⟧).coeff n) = 0 := by
  rw [PowerSeries.coeff_monomial]
  split_ifs with hmn
  · -- 次数相等：由残数论证，(2k+1) = 0
    have hzero : ((2 * (k : ZMod 5)) + 1) = 0 := by
      apply two_mul_add_one_eq_zero hn j k
      omega
    have hc : ((2 * k + 1 : ℕ) : ZMod 5) = 0 := by
      push_cast
      exact hzero
    rw [hc, mul_zero, mul_zero]
  · rfl

/-- **`hVanish`**：`E⁴` 在指数 `≡ 4 (mod 5)` 处的系数模 5 全为 0。 -/
theorem eulerPhi_pow_four_coeff_eq_zero {n : ℕ} (hn : n % 5 = 4) :
    (eulerPhi ^ 4).coeff n = 0 := by
  let φ : (ZMod 5)⟦X⟧ →+ ZMod 5 :=
    { toFun := fun f => f.coeff n
      map_zero' := by simp
      map_add' := by intro a b; simp }
  have hφ : Continuous φ := by
    simpa [φ] using PowerSeries.WithPiTopology.continuous_coeff (R := ZMod 5) n
  have hcoeff : HasSum
      (fun p : ℤ × ℕ => φ (PowerSeries.monomial (pentagonal p.1 + (p.2 + 1).choose 2)
        (((Int.negOnePow p.1 : ℤ) : ZMod 5) *
          ((-1 : ZMod 5) ^ p.2 * ((2 * p.2 + 1 : ℕ) : ZMod 5)))))
      ((eulerPhi ^ 4).coeff n) :=
    hasSum_eulerPhi_four_mono.map φ hφ
  refine hcoeff.unique ?_
  exact hasSum_zero.congr_fun (fun p => coeff_monomial_term_eq_zero hn p.1 p.2)

/-! ## 四、无条件主定理 -/

/-- **`p(5k+4) ≡ 0 (mod 5)`，无条件。** -/
theorem pSeries_coeff_eq_zero_unconditional {n : ℕ} (h : n % 5 = 4) :
    pSeries.coeff n = 0 :=
  coeff_eq_zero_of_five eulerPhi pSeries (by rw [mul_comm]; exact pSeries_mul_euler)
    eulerPhi_pow_five eulerPhi_coeff_zero
    (fun n hn => eulerPhi_pow_four_coeff_eq_zero hn) n h

/-- **Ramanujan 1919，无条件形式**：对所有 `k`，`p(5k+4) ≡ 0 (mod 5)`。 -/
theorem ramanujan_partition_five_unconditional (k : ℕ) :
    ((Fintype.card (Nat.Partition (5 * k + 4)) : ℤ) : ZMod 5) = 0 := by
  have h : pSeries.coeff (5 * k + 4) = 0 := by
    apply pSeries_coeff_eq_zero_unconditional
    omega
  rwa [coeff_pSeries] at h

end

end RamanujanCongruence
