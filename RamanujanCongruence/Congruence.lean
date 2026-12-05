import RamanujanCongruence.Basic

/-!
# p(5n+4) ≡ 0 (mod 5) 的核心组装引理

本文件把 Ramanujan 1919 年的 5-分拆同余 `∀ n, n % 5 = 4 → p(n) ≡ 0 (mod 5)`
归结为三条关于形式幂级数 `E, P : (ZMod 5)⟦X⟧` 的假设：

1. `E * P = 1`：E 与 P 互为乘法逆元（E = ∏(1−X^m)，P = Σ p(n)X^n 的生成函数恒等式）；
2. `E ^ 5 = substFive E`：特征 5 的"新生儿梦想" E(X)^5 = E(X^5)；
3. `E ^ 4` 在指数 ≡ 4 (mod 5) 处的系数全为 0：Ramanujan 的 5-分拆恒等式。

另加一条常数项假设 `E.coeff 0 = 1`（E 的常数项为 1，来自 E = ∏(1−X^m)）。

结论：`P.coeff n = 0`（n ≡ 4 (mod 5)），即 p(n) ≡ 0 (mod 5)。

证明只用形式幂级数的系数运算与强归纳，**不依赖任何其它未完成文件**。
推导主线：由 `E * P = 1` 得

  `E^4 = E^4 * 1 = E^4 * (E * P) = (E^4 * E) * P = E^5 * P = substFive E * P`，

于是对 `n`（n ≡ 4 mod 5）强归纳：把 `(substFive E * P).coeff n = (E^4).coeff n = 0`
按 `PowerSeries.coeff_mul` 展开成反角线 `Finset.HasAntidiagonal.antidiagonal n` 上的和，逐项分析：

- `x.1 = 0` 时只剩 `(0, n)` 这一项，贡献 `(substFive E).coeff 0 * P.coeff n = 1 * P.coeff n`；
- `0 < x.1` 且 `5 ∣ x.1` 时，`x.2 ≡ 4 (mod 5)` 且 `x.2 < n`，归纳假设给出 `P.coeff x.2 = 0`；
- `¬ 5 ∣ x.1` 时 `(substFive E).coeff x.1 = 0`。

所以 `0 = 1 * P.coeff n`，即 `P.coeff n = 0`。
-/

namespace RamanujanCongruence

open PowerSeries

/-- 核心引理：若 `E * P = 1`、`E ^ 5 = substFive E`、`E.coeff 0 = 1`，
且 `E ^ 4` 在指数 ≡ 4 (mod 5) 处系数为 0，则 `P` 在指数 ≡ 4 (mod 5) 处系数为 0。

对 `E = eulerPhi`、`P = partitionGen` 代入这三条已证/已承认的假设，
即得 `p(5n+4) ≡ 0 (mod 5)`。 -/
theorem coeff_eq_zero_of_five (E P : (ZMod 5)⟦X⟧)
    (hEP : E * P = 1)
    (hE5 : E ^ 5 = substFive E)
    (hE0 : E.coeff 0 = 1)
    (hVanish : ∀ n : ℕ, n % 5 = 4 → (E ^ 4).coeff n = 0) :
    ∀ n : ℕ, n % 5 = 4 → P.coeff n = 0 := by
  -- 第一步：由 E * P = 1 推出 E^4 = substFive E * P。
  have h4 : E ^ 4 = substFive E * P := by
    have hpow : E ^ 4 * E = E ^ 5 := (pow_succ E 4).symm
    calc
      E ^ 4 = E ^ 4 * 1 := (mul_one _).symm
      _ = E ^ 4 * (E * P) := by rw [← hEP]
      _ = (E ^ 4 * E) * P := by rw [mul_assoc]
      _ = E ^ 5 * P := by rw [hpow]
      _ = substFive E * P := by rw [hE5]
  -- 第二步：对 n 强归纳（n % 5 = 4）。
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    -- (E^4).coeff m = 0 按 coeff_mul 展开成反角线上的和。
    have hcoeff : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        (substFive E).coeff x.1 * P.coeff x.2) = 0 := by
      have h := hVanish m hm
      rw [h4, PowerSeries.coeff_mul] at h
      simpa using h
    -- 除 (0, m) 外的每一项都是 0。
    have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m, x ≠ (0, m) →
        (substFive E).coeff x.1 * P.coeff x.2 = 0 := by
      rintro ⟨a, b⟩ hx hne
      have hab : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      -- 若 a = 0，则 (a, b) = (0, m)，与 x ≠ (0, m) 矛盾。
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hne
        have hb : b = m := by omega
        simp [hb]
      -- 因此 b < m。
      have hb_lt : b < m := by omega
      by_cases hdvd : 5 ∣ a
      · -- 5 ∣ a：此时 b ≡ m ≡ 4 (mod 5)，用归纳假设。
        have hbmod : b % 5 = 4 := by
          have h : (a + b) % 5 = 4 := by
            rw [hab]
            exact hm
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add] at h
          rwa [Nat.mod_eq_of_lt (Nat.mod_lt b (by norm_num : 0 < 5))] at h
        rw [coeff_substFive_of_dvd hdvd, ih b hb_lt hbmod, mul_zero]
      · -- 5 ∤ a：substFive 的系数直接为 0。
        rw [coeff_substFive_eq_zero hdvd, zero_mul]
    -- 求和只剩 (0, m) 这一项。
    have hsum : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        (substFive E).coeff x.1 * P.coeff x.2) = P.coeff m := by
      have hsingle : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
          (substFive E).coeff x.1 * P.coeff x.2)
            = (substFive E).coeff 0 * P.coeff m := by
        have h := Finset.sum_eq_single (0, m) hterm (fun hmem =>
          absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) hmem)
        simpa using h
      rw [hsingle]
      have h0 : (substFive E).coeff 0 = 1 := by
        rw [coeff_substFive_of_dvd (dvd_zero 5)]
        simpa using hE0
      rw [h0, one_mul]
    exact hsum.symm.trans hcoeff

end RamanujanCongruence
