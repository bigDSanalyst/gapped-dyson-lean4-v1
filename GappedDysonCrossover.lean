import GappedDyson

open scoped BigOperators
open Real

namespace GappedDyson

/-! ### 5. Nat-only coefficient and factorial bounds -/

lemma nat_choose_le_two_pow (a b : ℕ) : Nat.choose a b ≤ 2 ^ a := by
  by_cases h : b ≤ a
  · calc Nat.choose a b
        ≤ ∑ k ∈ Finset.range (a + 1), Nat.choose a k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ a := Nat.sum_range_choose a
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

lemma nat_factorial_le_mul_pow (m n : ℕ) (h : n ≤ m) :
    Nat.factorial m ≤ Nat.factorial n * m ^ (m - n) := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; simp
  | succ k ih =>
    by_cases hnk : n ≤ k
    · have hk := ih hnk
      have e : k + 1 - n = (k - n) + 1 := by omega
      rw [e, Nat.factorial_succ, pow_succ]
      calc (k + 1) * k.factorial
          ≤ (k + 1) * (n.factorial * k ^ (k - n)) := Nat.mul_le_mul_left _ hk
        _ ≤ (k + 1) * (n.factorial * (k + 1) ^ (k - n)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = n.factorial * ((k + 1) ^ (k - n) * (k + 1)) := by ring
    · have : n = k + 1 := by omega
      subst this; simp

lemma coeffEven_le (m n : ℕ) : coeffEven m n ≤ 2 * Nat.choose (m - n) n := by
  unfold coeffEven
  split_ifs with hm hn
  · subst hm; subst hn; simp
  · exact Nat.zero_le _
  · have h : Nat.choose (m - n - 1) n ≤ Nat.choose (m - n) n :=
      Nat.choose_le_choose n (Nat.sub_le _ _)
    omega

lemma coeffOdd_le (m n : ℕ) : coeffOdd m n ≤ Nat.choose (m - n) (n - 1) := by
  unfold coeffOdd
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-! ### 6. Finite geometric tail and linear-in-m crossover theorem -/

lemma geom_sum_mul_sub (K : ℕ) (r : ℝ) :
    (1 - r) * (∑ k ∈ Finset.range K, r ^ (k + 1)) = r - r ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma geom_sum_le_div (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r, mul_comm, geom_sum_mul_sub]
  have hp : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
  linarith

lemma term_le_ratio {m n : ℕ} (hn : n < m) {ε lam : ℝ}
    (hε0 : 0 < ε) (hlam0 : 0 < lam) :
    Pcoeff m n ε * ((ε * lam) ^ n / (Nat.factorial n : ℝ)) ≤
      (2 + ε) * ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by
  have hm0 : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hn0 : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
  have hfac : (Nat.factorial m : ℝ) ≤ (Nat.factorial n : ℝ) * (m : ℝ) ^ (m - n) := by
    exact_mod_cast nat_factorial_le_mul_pow m n (le_of_lt hn)
  have hfac_div : (1 : ℝ) / (Nat.factorial n : ℝ) ≤ (m : ℝ) ^ (m - n) / (Nat.factorial m : ℝ) := by
    rw [div_le_div_iff₀ hn0 hm0]
    linarith
  have hpow_lam : lam ^ n * lam ^ (m - n) = lam ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hn)]
  have hscale :
      (2 : ℝ) ^ (m - n) * ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ)) ≤
        ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by
    have hlam_pow_pos : 0 < lam ^ (m - n) := pow_pos hlam0 _
    have hrewrite :
        ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) =
          (2 : ℝ) ^ (m - n) * ε ^ (m - n) * lam ^ n * ((m : ℝ) ^ (m - n) / (Nat.factorial m : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, ← hpow_lam]
      field_simp [ne_of_gt hlam_pow_pos, ne_of_gt hm0]
    rw [hrewrite]
    have h1 : (2 : ℝ) ^ (m - n) * ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ)) =
              (2 : ℝ) ^ (m - n) * ε ^ (m - n) * lam ^ n * (1 / (Nat.factorial n : ℝ)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hfac_div (by positivity)
  unfold Pcoeff
  rw [add_mul]
  have hEven : (coeffEven m n : ℝ) * ε ^ (m - 2 * n) * ((ε * lam) ^ n / (Nat.factorial n : ℝ)) ≤
      2 * ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by
    by_cases h2n : 2 * n ≤ m
    · have hce : (coeffEven m n : ℝ) ≤ 2 * (2 : ℝ) ^ (m - n) := by
        have h1 := le_trans (coeffEven_le m n) (Nat.mul_le_mul_left 2 (nat_choose_le_two_pow (m - n) n))
        exact_mod_cast h1
      have hε_pow : ε ^ (m - 2 * n) * (ε * lam) ^ n = ε ^ (m - n) * lam ^ n := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
        have e : m - 2 * n + n = m - n := by omega
        rw [e]
      calc (coeffEven m n : ℝ) * ε ^ (m - 2 * n) * ((ε * lam) ^ n / (Nat.factorial n : ℝ))
          = (coeffEven m n : ℝ) * (ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ))) := by
              rw [mul_div_assoc', mul_assoc, ← mul_div_assoc, hε_pow]; ring
        _ ≤ (2 * (2 : ℝ) ^ (m - n)) * (ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ))) := by
              exact mul_le_mul_of_nonneg_right hce (by positivity)
        _ = 2 * ((2 : ℝ) ^ (m - n) * ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ))) := by ring
        _ ≤ 2 * (((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hscale (by norm_num)
        _ = 2 * ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by ring
    · rw [coeffEven_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hOdd : (coeffOdd m n : ℝ) * ε ^ (m + 1 - 2 * n) * ((ε * lam) ^ n / (Nat.factorial n : ℝ)) ≤
      ε * ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by
    by_cases h2n : 2 * n ≤ m + 1
    · have hco : (coeffOdd m n : ℝ) ≤ (2 : ℝ) ^ (m - n) := by
        have h1 := le_trans (coeffOdd_le m n) (nat_choose_le_two_pow (m - n) (n - 1))
        exact_mod_cast h1
      have hε_pow : ε ^ (m + 1 - 2 * n) * (ε * lam) ^ n = ε * (ε ^ (m - n) * lam ^ n) := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
        have e : m + 1 - 2 * n + n = (m - n) + 1 := by omega
        rw [e, pow_succ']
        ring
      calc (coeffOdd m n : ℝ) * ε ^ (m + 1 - 2 * n) * ((ε * lam) ^ n / (Nat.factorial n : ℝ))
          = (coeffOdd m n : ℝ) * (ε * (ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ)))) := by
              rw [mul_div_assoc', mul_assoc, ← mul_div_assoc, hε_pow]; ring
        _ ≤ (2 : ℝ) ^ (m - n) * (ε * (ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ)))) := by
              exact mul_le_mul_of_nonneg_right hco (by positivity)
        _ = ε * ((2 : ℝ) ^ (m - n) * ε ^ (m - n) * (lam ^ n / (Nat.factorial n : ℝ))) := by ring
        _ ≤ ε * (((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hscale (le_of_lt hε0)
        _ = ε * ((2 * (m : ℝ) * ε / lam) ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by ring
    · rw [coeffOdd_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  linarith

/-- Sharp linear-in-m crossover theorem:
    For all m ≥ 2, gapped coupling 0 < ε ≤ 1, and λ ≥ 14 m ε (i.e. t ≥ 14 m ħ / Δ),
    the oscillatory bound bDyson(m, ε, ελ) is at most half the standard Duhamel bound λ^m / m!. -/
theorem bDyson_crossover (m : ℕ) (hm : 2 ≤ m) {ε lam : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 14 * (m : ℝ) * ε ≤ lam) :
    bDyson m ε (ε * lam) ≤ (1 / 2 : ℝ) * (lam ^ m / (Nat.factorial m : ℝ)) := by
  rw [bDyson_eq_bCF]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlam0 : 0 < lam := by nlinarith
  set r : ℝ := 2 * (m : ℝ) * ε / lam with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 7 := by
    rw [hr_def, div_le_iff₀ hlam0]
    linarith
  have hr1 : r < 1 := by linarith
  have hdrop : bCF m ε (ε * lam) =
      ∑ n ∈ Finset.range m, Pcoeff m n ε * ((ε * lam) ^ n / (Nat.factorial n : ℝ)) := by
    unfold bCF
    rw [Finset.sum_range_succ, Pcoeff_eq_zero_of_lt (by omega), zero_mul, add_zero]
  rw [hdrop]
  have hsum_le :
      ∑ n ∈ Finset.range m, Pcoeff m n ε * ((ε * lam) ^ n / (Nat.factorial n : ℝ)) ≤
        ∑ n ∈ Finset.range m, (2 + ε) * r ^ (m - n) * (lam ^ m / (Nat.factorial m : ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact term_le_ratio (Finset.mem_range.mp hn) hε0 hlam0
  have hrefl : ∑ n ∈ Finset.range m, r ^ (m - n) = ∑ k ∈ Finset.range m, r ^ (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => r ^ (k + 1)) m]
    apply Finset.sum_congr rfl
    intro n hn
    have hlt : n < m := Finset.mem_range.mp hn
    have e : m - 1 - n + 1 = m - n := by omega
    rw [e]
  have hgeom : ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ 1 / 6 := by
    have h1 := geom_sum_le_div m hr0 hr1
    have h2 : r / (1 - r) ≤ 1 / 6 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact le_trans h1 h2
  have hfactor :
      ∑ n ∈ Finset.range m, (2 + ε) * r ^ (m - n) * (lam ^ m / (Nat.factorial m : ℝ)) =
        (2 + ε) * (∑ n ∈ Finset.range m, r ^ (m - n)) * (lam ^ m / (Nat.factorial m : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ n ∈ Finset.range m, Pcoeff m n ε * ((ε * lam) ^ n / (Nat.factorial n : ℝ))
      ≤ (2 + ε) * (∑ k ∈ Finset.range m, r ^ (k + 1)) * (lam ^ m / (Nat.factorial m : ℝ)) := by
          rw [← hrefl, ← hfactor]; exact hsum_le
    _ ≤ 3 * (1 / 6) * (lam ^ m / (Nat.factorial m : ℝ)) := by
          have h1 : (2 + ε) * (∑ k ∈ Finset.range m, r ^ (k + 1)) ≤ 3 * (1 / 6) := by
            have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, r ^ (k + 1) :=
              Finset.sum_nonneg (fun _ _ => pow_nonneg hr0 _)
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 / 2 : ℝ) * (lam ^ m / (Nat.factorial m : ℝ)) := by ring

#print axioms bDyson_crossover

end GappedDyson
