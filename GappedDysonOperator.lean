import GappedDyson
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real MeasureTheory

namespace GappedDyson

/-- Abstract normed-algebra data for a gapped Dyson remainder sequence `R m t`. -/
structure GappedDysonData (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] where
  V_I : ℝ → A
  W_I : ℝ → A
  R   : ℕ → ℝ → A
  g : ℝ
  ε : ℝ
  hg  : 0 ≤ g
  hε  : 0 ≤ ε
  hV  : ∀ s, ‖V_I s‖ ≤ g
  hW  : ∀ s, ‖W_I s‖ ≤ ε
  hR0 : ∀ s, ‖R 0 s‖ ≤ 1
  hV_cont : Continuous V_I
  hW_cont : Continuous W_I
  hR_cont : ∀ m, Continuous (R m)
  hR_zero : ∀ m, R (m + 1) 0 = 0
  /-- Schrödinger equation for R 0 = U_I. -/
  hR0_deriv : ∀ s, HasDerivAt (R 0) ((-Complex.I) • (V_I s * R 0 s)) s
  /-- Duhamel differential recurrence for R (m + 1). -/
  hR_deriv  : ∀ m s, HasDerivAt (R (m + 1)) ((-Complex.I) • (V_I s * R m s)) s
  /-- Sylvester identity differentiated in the interaction picture: W_I' = i V_I. -/
  hSylvester : ∀ s, HasDerivAt W_I (Complex.I • V_I s) s

section OperatorIBP

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable (D : GappedDysonData A)

lemma dyson_int_eq (m : ℕ) (t : ℝ) :
    D.R (m + 1) t = ∫ s in (0 : ℝ)..t, (-Complex.I) • (D.V_I s * D.R m s) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := D.R (m + 1)) (f' := fun s => (-Complex.I) • (D.V_I s * D.R m s))
    (a := 0) (b := t)
    (fun s _ => D.hR_deriv m s)
    ((continuous_const.smul (D.hV_cont.mul (D.hR_cont m))).intervalIntegrable 0 t)
  rw [D.hR_zero m, sub_zero] at hftc
  exact hftc.symm

/-- Exact operator-IBP identity for m = 1. -/
lemma opIBP_one_eq (t : ℝ) :
    D.R 1 t = -(D.W_I t * D.R 0 t - D.W_I 0 * D.R 0 0)
      - ∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R 0 s)) := by
  have hprod : ∀ s, HasDerivAt (fun u => D.W_I u * D.R 0 u)
      ((Complex.I • D.V_I s) * D.R 0 s + D.W_I s * ((-Complex.I) • (D.V_I s * D.R 0 s))) s :=
    fun s => (D.hSylvester s).mul (D.hR0_deriv s)
  have hcont1 : Continuous (fun s => (Complex.I • D.V_I s) * D.R 0 s) :=
    (continuous_const.smul D.hV_cont).mul (D.hR_cont 0)
  have hcont2 : Continuous (fun s => D.W_I s * ((-Complex.I) • (D.V_I s * D.R 0 s))) :=
    D.hW_cont.mul (continuous_const.smul (D.hV_cont.mul (D.hR_cont 0)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hprod s) ((hcont1.add hcont2).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 t) (hcont2.intervalIntegrable 0 t)] at hftc
  have h1 : ∫ s in (0 : ℝ)..t, (Complex.I • D.V_I s) * D.R 0 s = -D.R 1 t := by
    rw [dyson_int_eq D 0 t, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp
  have h2 : ∫ s in (0 : ℝ)..t, D.W_I s * ((-Complex.I) • (D.V_I s * D.R 0 s)) =
      -∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R 0 s)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp
  rw [h1, h2] at hftc
  rw [← hftc]
  abel

/-- Exact operator-IBP identity for m + 2. -/
lemma opIBP_succ_succ_eq (m : ℕ) (t : ℝ) :
    D.R (m + 2) t = -(D.W_I t * D.R (m + 1) t)
      - ∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R m s)) := by
  have hprod : ∀ s, HasDerivAt (fun u => D.W_I u * D.R (m + 1) u)
      ((Complex.I • D.V_I s) * D.R (m + 1) s + D.W_I s * ((-Complex.I) • (D.V_I s * D.R m s))) s :=
    fun s => (D.hSylvester s).mul (D.hR_deriv m s)
  have hcont1 : Continuous (fun s => (Complex.I • D.V_I s) * D.R (m + 1) s) :=
    (continuous_const.smul D.hV_cont).mul (D.hR_cont (m + 1))
  have hcont2 : Continuous (fun s => D.W_I s * ((-Complex.I) • (D.V_I s * D.R m s))) :=
    D.hW_cont.mul (continuous_const.smul (D.hV_cont.mul (D.hR_cont m)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hprod s) ((hcont1.add hcont2).intervalIntegrable 0 t)
  rw [D.hR_zero m, mul_zero, sub_zero,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 t) (hcont2.intervalIntegrable 0 t)] at hftc
  have h1 : ∫ s in (0 : ℝ)..t, (Complex.I • D.V_I s) * D.R (m + 1) s = -D.R (m + 2) t := by
    rw [dyson_int_eq D (m + 1) t, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp
  have h2 : ∫ s in (0 : ℝ)..t, D.W_I s * ((-Complex.I) • (D.V_I s * D.R m s)) =
      -∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R m s)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp
  rw [h1, h2] at hftc
  rw [← hftc]
  abel

lemma norm_integrand_le (m : ℕ) (s : ℝ) :
    ‖Complex.I • (D.W_I s * (D.V_I s * D.R m s))‖ ≤ (D.ε * D.g) * ‖D.R m s‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]
  calc ‖D.W_I s * (D.V_I s * D.R m s)‖
      ≤ ‖D.W_I s‖ * ‖D.V_I s * D.R m s‖ := norm_mul_le _ _
    _ ≤ ‖D.W_I s‖ * (‖D.V_I s‖ * ‖D.R m s‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ D.ε * (D.g * ‖D.R m s‖) := by
        have h1 : ‖D.V_I s‖ * ‖D.R m s‖ ≤ D.g * ‖D.R m s‖ :=
          mul_le_mul_of_nonneg_right (D.hV s) (norm_nonneg _)
        exact mul_le_mul (D.hW s) h1 (by positivity) D.hε
    _ = (D.ε * D.g) * ‖D.R m s‖ := by ring

/-- Norm recurrence for m = 1: ‖R_1(t)‖ ≤ 2ε + ε g t. -/
theorem opIBP_one_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖D.R 1 t‖ ≤ 2 * D.ε + D.ε * D.g * t := by
  rw [opIBP_one_eq D t]
  have h1 : ‖-(D.W_I t * D.R 0 t - D.W_I 0 * D.R 0 0)‖ ≤ 2 * D.ε := by
    rw [norm_neg]
    calc ‖D.W_I t * D.R 0 t - D.W_I 0 * D.R 0 0‖
        ≤ ‖D.W_I t * D.R 0 t‖ + ‖D.W_I 0 * D.R 0 0‖ := norm_sub_le _ _
      _ ≤ ‖D.W_I t‖ * ‖D.R 0 t‖ + ‖D.W_I 0‖ * ‖D.R 0 0‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ D.ε * 1 + D.ε * 1 :=
          add_le_add (mul_le_mul (D.hW t) (D.hR0 t) (norm_nonneg _) D.hε)
                     (mul_le_mul (D.hW 0) (D.hR0 0) (norm_nonneg _) D.hε)
      _ = 2 * D.ε := by ring
  have h2 : ‖∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R 0 s))‖ ≤ D.ε * D.g * t := by
    calc ‖∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R 0 s))‖
        ≤ ∫ s in (0 : ℝ)..t, ‖Complex.I • (D.W_I s * (D.V_I s * D.R 0 s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (D.ε * D.g) := by
          apply intervalIntegral.integral_mono_on ht
          · exact ((continuous_const.smul (D.hW_cont.mul (D.hV_cont.mul (D.hR_cont 0)))).norm).intervalIntegrable 0 t
          · exact continuous_const.intervalIntegrable 0 t
          · intro s _
            calc ‖Complex.I • (D.W_I s * (D.V_I s * D.R 0 s))‖
                ≤ (D.ε * D.g) * ‖D.R 0 s‖ := norm_integrand_le D 0 s
              _ ≤ (D.ε * D.g) * 1 := mul_le_mul_of_nonneg_left (D.hR0 s) (mul_nonneg D.hε D.hg)
              _ = D.ε * D.g := mul_one _
      _ = D.ε * D.g * t := by simp; ring
  calc ‖-(D.W_I t * D.R 0 t - D.W_I 0 * D.R 0 0) -
        ∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R 0 s))‖
      ≤ ‖-(D.W_I t * D.R 0 t - D.W_I 0 * D.R 0 0)‖ +
        ‖∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R 0 s))‖ := norm_sub_le _ _
    _ ≤ 2 * D.ε + D.ε * D.g * t := add_le_add h1 h2

/-- Norm recurrence for m + 2: ‖R_{m+2}(t)‖ ≤ ε ‖R_{m+1}(t)‖ + ∫_0^t (ε g) ‖R_m(s)‖ ds. -/
theorem opIBP_recurrence (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.R (m + 2) t‖ ≤ D.ε * ‖D.R (m + 1) t‖ + ∫ s in (0 : ℝ)..t, (D.ε * D.g) * ‖D.R m s‖ := by
  rw [opIBP_succ_succ_eq D m t]
  have h1 : ‖-(D.W_I t * D.R (m + 1) t)‖ ≤ D.ε * ‖D.R (m + 1) t‖ := by
    rw [norm_neg]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (D.hW t) (norm_nonneg _))
  have h2 : ‖∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R m s))‖ ≤
      ∫ s in (0 : ℝ)..t, (D.ε * D.g) * ‖D.R m s‖ := by
    calc ‖∫ s in (0 : ℝ)..t, Complex.I • (D.W_I s * (D.V_I s * D.R m s))‖
        ≤ ∫ s in (0 : ℝ)..t, ‖Complex.I • (D.W_I s * (D.V_I s * D.R m s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (D.ε * D.g) * ‖D.R m s‖ := by
          apply intervalIntegral.integral_mono_on ht
          · exact ((continuous_const.smul (D.hW_cont.mul (D.hV_cont.mul (D.hR_cont m)))).norm).intervalIntegrable 0 t
          · exact (continuous_const.mul (D.hR_cont m).norm).intervalIntegrable 0 t
          · intro s _
            exact norm_integrand_le D m s
  exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)

lemma continuous_bCF_tau (m : ℕ) (ε : ℝ) : Continuous (fun τ => bCF m ε τ) := by
  unfold bCF
  apply cont_range_sum (m + 1) (fun n τ => Pcoeff m n ε * (τ ^ n / (Nat.factorial n : ℝ)))
  intro n
  exact continuous_const.mul ((continuous_pow n).div_const _)

/-- End-to-end operator bound: ‖R_m(t)‖ ≤ bDyson m ε (ε g t) for all m and t ≥ 0. -/
theorem opDyson_norm_bound (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.R m t‖ ≤ bDyson m D.ε (D.ε * D.g * t) := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    rcases m with _ | _ | k
    · simpa [bDyson] using D.hR0 t
    · simpa [bDyson] using opIBP_one_bound D t ht
    · simp only [bDyson]
      have h1 : D.ε * ‖D.R (k + 1) t‖ ≤ D.ε * bDyson (k + 1) D.ε (D.ε * D.g * t) :=
        mul_le_mul_of_nonneg_left (ih (k + 1) (by omega) t ht) D.hε
      have h2 : ∫ s in (0 : ℝ)..t, (D.ε * D.g) * ‖D.R k s‖ ≤
          ∫ u in (0 : ℝ)..(D.ε * D.g * t), bDyson k D.ε u := by
        have hmono : ∫ s in (0 : ℝ)..t, (D.ε * D.g) * ‖D.R k s‖ ≤
            ∫ s in (0 : ℝ)..t, (D.ε * D.g) * bDyson k D.ε (D.ε * D.g * s) := by
          apply intervalIntegral.integral_mono_on ht
          · exact (continuous_const.mul (D.hR_cont k).norm).intervalIntegrable 0 t
          · simp_rw [bDyson_eq_bCF]
            exact (continuous_const.mul ((continuous_bCF_tau k D.ε).comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
          · intro s hs
            exact mul_le_mul_of_nonneg_left (ih k (by omega) s hs.1) (mul_nonneg D.hε D.hg)
        have hchg : ∫ s in (0 : ℝ)..t, (D.ε * D.g) * bDyson k D.ε (D.ε * D.g * s) =
            ∫ u in (0 : ℝ)..(D.ε * D.g * t), bDyson k D.ε u := by
          by_cases h0 : D.ε * D.g = 0
          · simp [h0]
          · rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_mul_left (fun u => bDyson k D.ε u) h0]
            have hε0 : D.ε ≠ 0 := left_ne_zero_of_mul h0
            have hg0 : D.g ≠ 0 := right_ne_zero_of_mul h0
            simp only [mul_zero, smul_eq_mul]
            field_simp
        exact hchg ▸ hmono
      exact le_trans (opIBP_recurrence D k t ht) (add_le_add h1 h2)

#print axioms opIBP_recurrence
#print axioms opDyson_norm_bound

end OperatorIBP

end GappedDyson
