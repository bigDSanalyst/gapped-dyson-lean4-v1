import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open scoped BigOperators
open Real MeasureTheory

namespace GappedDyson

/-! ### 1. Nat-only coefficients and Pascal identities -/

/-- Even-parity coefficient: 2 * C(m - n, n) - C(m - n - 1, n - 1) = C(m - n, n) + C(m - n - 1, n). -/
def coeffEven (m n : ℕ) : ℕ :=
  if m = 0 then (if n = 0 then 1 else 0)
  else Nat.choose (m - n) n + Nat.choose (m - n - 1) n

/-- Odd-parity coefficient: C(m - n, n - 1) for m ≥ 1, n ≥ 1. -/
def coeffOdd (m n : ℕ) : ℕ :=
  if m = 0 ∨ n = 0 then 0
  else Nat.choose (m - n) (n - 1)

lemma coeffEven_eq_zero_of_lt {m n : ℕ} (h : m < 2 * n) : coeffEven m n = 0 := by
  unfold coeffEven
  split_ifs with hm hn
  · omega
  · rfl
  · have h1 : m - n < n := by omega
    have h2 : m - n - 1 < n := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

lemma coeffOdd_eq_zero_of_lt {m n : ℕ} (h : m + 1 < 2 * n) : coeffOdd m n = 0 := by
  unfold coeffOdd
  split_ifs with hmn
  · rfl
  · have h1 : m - n < n - 1 := by omega
    exact Nat.choose_eq_zero_of_lt h1

lemma coeffEven_rec (m n : ℕ) (hn : 1 ≤ n) :
    coeffEven (m + 2) n = coeffEven (m + 1) n + coeffEven m (n - 1) := by
  rcases m with _ | k
  · rcases n with _ | _ | r
    · omega
    · simp [coeffEven]
    · simp [coeffEven]
  · simp only [coeffEven, Nat.succ_ne_zero, ↓reduceIte]
    rcases n with _ | r
    · omega
    · simp only [Nat.add_sub_cancel]
      by_cases h1 : r + 1 ≤ k + 1
      · have e1 : k + 1 + 2 - (r + 1) = (k + 1 + 1 - (r + 1)) + 1 := by omega
        have e2 : k + 1 + 2 - (r + 1) - 1 = (k + 1 + 1 - (r + 1) - 1) + 1 := by omega
        have e3 : k + 1 - r = k + 1 + 1 - (r + 1) := by omega
        rw [e2, e1, e3, Nat.choose_succ_succ, Nat.choose_succ_succ]
        ring
      · have ha : k + 1 + 2 - (r + 1) < r + 1 := by omega
        have hb : k + 1 + 2 - (r + 1) - 1 < r + 1 := by omega
        have hc : k + 1 + 1 - (r + 1) < r + 1 := by omega
        have hd : k + 1 + 1 - (r + 1) - 1 < r + 1 := by omega
        have he : k + 1 - r < r := by omega
        have hf : k + 1 - r - 1 < r := by omega
        rw [Nat.choose_eq_zero_of_lt ha, Nat.choose_eq_zero_of_lt hb,
            Nat.choose_eq_zero_of_lt hc, Nat.choose_eq_zero_of_lt hd,
            Nat.choose_eq_zero_of_lt he, Nat.choose_eq_zero_of_lt hf]

lemma coeffOdd_rec (m n : ℕ) (hn : 1 ≤ n) :
    coeffOdd (m + 2) n = coeffOdd (m + 1) n + coeffOdd m (n - 1) := by
  rcases n with _ | _ | r
  · omega
  · simp [coeffOdd]
  · rcases m with _ | k
    · simp [coeffOdd]
    · simp only [coeffOdd, Nat.succ_ne_zero, or_self, ↓reduceIte, Nat.add_sub_cancel]
      by_cases h1 : r + 1 ≤ k + 1
      · have e1 : k + 1 + 2 - (r + 2) = (k + 1 + 1 - (r + 2)) + 1 := by omega
        have e2 : k + 1 - (r + 1) = k + 1 + 1 - (r + 2) := by omega
        rw [e1, e2, Nat.choose_succ_succ]
        ring
      · have ha : k + 1 + 2 - (r + 2) < r + 1 := by omega
        have hb : k + 1 + 1 - (r + 2) < r + 1 := by omega
        have hc : k + 1 - (r + 1) < r := by omega
        rw [Nat.choose_eq_zero_of_lt ha, Nat.choose_eq_zero_of_lt hb, Nat.choose_eq_zero_of_lt hc]

/-! ### 2. Polynomial coefficients in ε and Finset.range collapse -/

/-- Coefficient of τ^n / n! in bCF m, as a polynomial in ε. -/
noncomputable def Pcoeff (m n : ℕ) (ε : ℝ) : ℝ :=
  (coeffEven m n : ℝ) * ε ^ (m - 2 * n) +
  (coeffOdd m n : ℝ) * ε ^ (m + 1 - 2 * n)

lemma Pcoeff_eq_zero_of_lt {m n : ℕ} (h : m + 1 < 2 * n) (ε : ℝ) :
    Pcoeff m n ε = 0 := by
  unfold Pcoeff
  rw [coeffEven_eq_zero_of_lt (by omega), coeffOdd_eq_zero_of_lt h]
  simp

lemma Pcoeff_zero_rec (m : ℕ) (ε : ℝ) :
    Pcoeff (m + 2) 0 ε = ε * Pcoeff (m + 1) 0 ε := by
  simp only [Pcoeff, coeffEven, coeffOdd, Nat.succ_ne_zero, or_true, ↓reduceIte,
             Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one,
             Nat.cast_zero, zero_mul, add_zero]
  rw [pow_succ']
  ring

lemma Pcoeff_rec (m n : ℕ) (hn : 1 ≤ n) (ε : ℝ) :
    Pcoeff (m + 2) n ε = ε * Pcoeff (m + 1) n ε + Pcoeff m (n - 1) ε := by
  unfold Pcoeff
  rw [coeffEven_rec m n hn, coeffOdd_rec m n hn, Nat.cast_add, Nat.cast_add]
  have hEven : (coeffEven (m + 1) n : ℝ) * ε ^ (m + 2 - 2 * n) =
               ε * ((coeffEven (m + 1) n : ℝ) * ε ^ (m + 1 - 2 * n)) := by
    by_cases h : 2 * n ≤ m + 1
    · have e : m + 2 - 2 * n = (m + 1 - 2 * n) + 1 := by omega
      rw [e, pow_succ']
      ring
    · rw [coeffEven_eq_zero_of_lt (by omega)]
      simp
  have hOdd : (coeffOdd (m + 1) n : ℝ) * ε ^ (m + 2 + 1 - 2 * n) =
              ε * ((coeffOdd (m + 1) n : ℝ) * ε ^ (m + 1 + 1 - 2 * n)) := by
    by_cases h : 2 * n ≤ m + 2
    · have e : m + 2 + 1 - 2 * n = (m + 1 + 1 - 2 * n) + 1 := by omega
      rw [e, pow_succ']
      ring
    · rw [coeffOdd_eq_zero_of_lt (by omega)]
      simp
  have eEven : m + 2 - 2 * n = m - 2 * (n - 1) := by omega
  have eOdd : m + 2 + 1 - 2 * n = m + 1 - 2 * (n - 1) := by omega
  calc ((coeffEven (m + 1) n : ℝ) + (coeffEven m (n - 1) : ℝ)) * ε ^ (m + 2 - 2 * n) +
       ((coeffOdd (m + 1) n : ℝ) + (coeffOdd m (n - 1) : ℝ)) * ε ^ (m + 2 + 1 - 2 * n)
      = (coeffEven (m + 1) n : ℝ) * ε ^ (m + 2 - 2 * n) +
        (coeffEven m (n - 1) : ℝ) * ε ^ (m - 2 * (n - 1)) +
        (coeffOdd (m + 1) n : ℝ) * ε ^ (m + 2 + 1 - 2 * n) +
        (coeffOdd m (n - 1) : ℝ) * ε ^ (m + 1 - 2 * (n - 1)) := by
          rw [← eEven, ← eOdd]; ring
    _ = ε * ((coeffEven (m + 1) n : ℝ) * ε ^ (m + 1 - 2 * n) +
             (coeffOdd (m + 1) n : ℝ) * ε ^ (m + 1 + 1 - 2 * n)) +
        ((coeffEven m (n - 1) : ℝ) * ε ^ (m - 2 * (n - 1)) +
         (coeffOdd m (n - 1) : ℝ) * ε ^ (m + 1 - 2 * (n - 1))) := by
          rw [hEven, hOdd]; ring

/-! ### 3. Closed-form bCF, formal antiderivative intBCF, and exact integral -/

/-- Closed-form gapped-Dyson polynomial b_m(ε, τ). -/
noncomputable def bCF (m : ℕ) (ε τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), Pcoeff m n ε * (τ ^ n / (Nat.factorial n : ℝ))

/-- Formal antiderivative ∫_0^τ bCF m ε u du. -/
noncomputable def intBCF (m : ℕ) (ε τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), Pcoeff m n ε * (τ ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))

lemma bCF_eq_sum_of_le {m N : ℕ} (hN : m + 1 ≤ N) (ε τ : ℝ) :
    bCF m ε τ = ∑ n ∈ Finset.range N, Pcoeff m n ε * (τ ^ n / (Nat.factorial n : ℝ)) := by
  unfold bCF
  apply Finset.sum_subset (Finset.range_mono hN)
  intro n _ hn
  rw [Finset.mem_range] at hn
  rw [Pcoeff_eq_zero_of_lt (by omega), zero_mul]

lemma bCF_zero (ε τ : ℝ) : bCF 0 ε τ = 1 := by
  simp [bCF, Pcoeff, coeffEven, coeffOdd]

lemma bCF_one (ε τ : ℝ) : bCF 1 ε τ = 2 * ε + τ := by
  simp [bCF, Finset.sum_range_succ, Pcoeff, coeffEven, coeffOdd]
  left; norm_num

lemma bCF_recurrence (m : ℕ) (ε τ : ℝ) :
    bCF (m + 2) ε τ = ε * bCF (m + 1) ε τ + intBCF m ε τ := by
  rw [bCF_eq_sum_of_le (N := m + 3) (by omega) ε τ,
      bCF_eq_sum_of_le (N := m + 3) (by omega) ε τ]
  rw [Finset.mul_sum]
  have hInt : intBCF m ε τ =
      ∑ n ∈ Finset.range (m + 3),
        (if n = 0 then 0 else Pcoeff m (n - 1) ε * (τ ^ n / (Nat.factorial n : ℝ))) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    unfold intBCF
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    rw [Finset.mem_range] at hn
    rw [Pcoeff_eq_zero_of_lt (by omega), zero_mul]
  rw [hInt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rcases n with _ | k
  · simp [Pcoeff_zero_rec]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Pcoeff_rec m (k + 1) (by omega) ε]
    simp only [Nat.add_sub_cancel]
    ring

lemma cont_range_sum (K : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) :
    Continuous (fun u => ∑ n ∈ Finset.range K, f n u) := by
  induction K with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf k)

lemma int_range_sum (K : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (τ : ℝ) :
    ∫ u in (0 : ℝ)..τ, ∑ n ∈ Finset.range K, f n u =
      ∑ n ∈ Finset.range K, ∫ u in (0 : ℝ)..τ, f n u := by
  induction K with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add, ih]
    · exact (cont_range_sum k f hf).intervalIntegrable 0 τ
    · exact (hf k).intervalIntegrable 0 τ

lemma intBCF_eq_integral (m : ℕ) (ε τ : ℝ) :
    intBCF m ε τ = ∫ u in (0 : ℝ)..τ, bCF m ε u := by
  unfold intBCF bCF
  rw [int_range_sum (m + 1) (fun n u => Pcoeff m n ε * (u ^ n / (Nat.factorial n : ℝ)))
      (fun n => continuous_const.mul ((continuous_pow n).div_const _)) τ]
  apply Finset.sum_congr rfl
  intro n _
  have hpow : ∫ u in (0 : ℝ)..τ, u ^ n = τ ^ (n + 1) / (n + 1 : ℝ) := by
    simp [integral_pow]
  calc Pcoeff m n ε * (τ ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
      = Pcoeff m n ε * ((τ ^ (n + 1) / (n + 1 : ℝ)) / (Nat.factorial n : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]
    _ = Pcoeff m n ε * ((∫ u in (0 : ℝ)..τ, u ^ n) / (Nat.factorial n : ℝ)) := by
          rw [hpow]
    _ = ∫ u in (0 : ℝ)..τ, Pcoeff m n ε * (u ^ n / (Nat.factorial n : ℝ)) := by
          rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]

/-! ### 4. Main theorem: exact equality with the integral recurrence `bDyson` -/

/-- The gapped-Dyson remainder bound defined by the integration-by-parts recurrence. -/
noncomputable def bDyson : ℕ → ℝ → ℝ → ℝ
  | 0,     _, _ => 1
  | 1,     ε, τ => 2 * ε + τ
  | m + 2, ε, τ => ε * bDyson (m + 1) ε τ + ∫ u in (0 : ℝ)..τ, bDyson m ε u

theorem bDyson_eq_bCF (m : ℕ) (ε τ : ℝ) : bDyson m ε τ = bCF m ε τ := by
  induction m using Nat.strong_induction_on generalizing τ with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [bDyson, bCF_zero]
    · simp [bDyson, bCF_one]
    · simp only [bDyson]
      rw [ih (k + 1) (by omega) τ]
      have hInt : ∫ u in (0 : ℝ)..τ, bDyson k ε u = ∫ u in (0 : ℝ)..τ, bCF k ε u := by
        apply intervalIntegral.integral_congr
        intro u _
        exact ih k (by omega) u
      rw [hInt, ← intBCF_eq_integral, ← bCF_recurrence]

#print axioms bDyson_eq_bCF

end GappedDyson
