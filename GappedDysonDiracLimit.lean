import GappedDysonDirac
import Mathlib.LinearAlgebra.Matrix.Trace

open Complex Matrix Filter

namespace GappedDyson

lemma continuous_diracOmega : Continuous diracOmega := by
  unfold diracOmega
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))

lemma diracOmega_zero : diracOmega 0 = 1 / 2 := by
  unfold diracOmega
  rw [show (1 / 4 : ℝ) + 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma diracOmega_tendsto :
    Tendsto diracOmega (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  rw [← diracOmega_zero]
  exact (continuous_diracOmega.tendsto 0).mono_left nhdsWithin_le_nhds

lemma diracOmega_sub_half_mul (ε τ : ℝ) (hε : ε ≠ 0) :
    (diracOmega ε - 1 / 2) * (τ / ε ^ 2) = τ / (diracOmega ε + 1 / 2) := by
  have hΩ2 : (diracOmega ε) ^ 2 = 1 / 4 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hne : diracOmega ε + 1 / 2 ≠ 0 := by linarith [diracOmega_pos ε]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  rw [mul_div_assoc', div_eq_div_iff hε2 hne]
  linear_combination τ * hΩ2

lemma norm_cexp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

lemma norm_csin_real (x : ℝ) : ‖Complex.sin (x : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_sin, Complex.norm_real]
  exact Real.abs_sin_le_one x

lemma diracUI_00_decomp (ε t : ℝ) :
    diracUI ε t 0 0 =
      Complex.exp (-Complex.I * (((diracOmega ε - 1 / 2) * t : ℝ) : ℂ)) +
      Complex.exp ((Complex.I / 2) * (t : ℂ)) *
        (Complex.I * (1 - 1 / (2 * (diracOmega ε : ℂ))) * Complex.sin ((diracOmega ε : ℂ) * (t : ℂ))) := by
  have hΩ : (diracOmega ε : ℂ) ≠ 0 := diracOmega_ne_zero ε
  have hexp : Complex.exp (-(Complex.I * ((diracOmega ε : ℂ) * (t : ℂ)))) =
      Complex.cos ((diracOmega ε : ℂ) * (t : ℂ)) - Complex.I * Complex.sin ((diracOmega ε : ℂ) * (t : ℂ)) := by
    have h := Complex.exp_mul_I (-((diracOmega ε : ℂ) * (t : ℂ)))
    rw [Complex.cos_neg, Complex.sin_neg] at h
    convert h using 1
    · congr 1; ring
    · ring
  have hcomb : Complex.exp ((Complex.I / 2) * (t : ℂ)) *
      Complex.exp (-(Complex.I * ((diracOmega ε : ℂ) * (t : ℂ)))) =
      Complex.exp (-Complex.I * (((diracOmega ε - 1 / 2) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [diracUI, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [← hcomb, hexp]
  field_simp [hΩ]
  ring

lemma diracUI_11_decomp (ε t : ℝ) :
    diracUI ε t 1 1 =
      Complex.exp (Complex.I * (((diracOmega ε - 1 / 2) * t : ℝ) : ℂ)) -
      Complex.exp (-(Complex.I / 2) * (t : ℂ)) *
        (Complex.I * (1 - 1 / (2 * (diracOmega ε : ℂ))) * Complex.sin ((diracOmega ε : ℂ) * (t : ℂ))) := by
  have hΩ : (diracOmega ε : ℂ) ≠ 0 := diracOmega_ne_zero ε
  have hexp : Complex.exp (Complex.I * ((diracOmega ε : ℂ) * (t : ℂ))) =
      Complex.cos ((diracOmega ε : ℂ) * (t : ℂ)) + Complex.I * Complex.sin ((diracOmega ε : ℂ) * (t : ℂ)) := by
    have h := Complex.exp_mul_I ((diracOmega ε : ℂ) * (t : ℂ))
    convert h using 1
    · congr 1; ring
    · ring
  have hcomb : Complex.exp (-(Complex.I / 2) * (t : ℂ)) *
      Complex.exp (Complex.I * ((diracOmega ε : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (((diracOmega ε - 1 / 2) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [diracUI, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [← hcomb, hexp]
  field_simp [hΩ]
  ring

lemma tendsto_tau_div_diracOmega_add_half (τ : ℝ) :
    Tendsto (fun ε => τ / (diracOmega ε + 1 / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds τ) := by
  have hden : Tendsto (fun ε => diracOmega ε + 1 / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := diracOmega_tendsto.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    norm_num at h
    exact h
  have h := (tendsto_const_nhds (x := τ)).div hden one_ne_zero
  rw [div_one] at h
  exact h

lemma tendsto_abs_one_sub_inv_two_diracOmega :
    Tendsto (fun ε => |1 - 1 / (2 * diracOmega ε)|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hden : Tendsto (fun ε => 2 * diracOmega ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul diracOmega_tendsto
    norm_num at h
    exact h
  have h1 : Tendsto (fun ε => 1 - 1 / (2 * diracOmega ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero)
    rw [show (1 : ℝ) - 1 / 1 = 0 by norm_num] at h
    exact h
  have h2 := (continuous_abs.continuousAt.tendsto).comp h1
  rw [abs_zero] at h2
  exact h2

/-- Secular limit of the (0, 0) entry: U_I(τ/ε²)_{00} → e^{-iτ} as ε → 0⁺. -/
theorem diracUI_00_tendsto (τ : ℝ) :
    Tendsto (fun ε => diracUI ε (τ / ε ^ 2) 0 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (-Complex.I * (τ : ℂ)))) := by
  have hmain : Tendsto (fun ε => Complex.exp (-Complex.I * ((τ / (diracOmega ε + 1 / 2) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (-Complex.I * (τ : ℂ)))) := by
    have hargC : Tendsto (fun ε => -Complex.I * ((τ / (diracOmega ε + 1 / 2) : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I * (τ : ℂ))) :=
      (tendsto_const_nhds (x := -Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_tau_div_diracOmega_add_half τ))
    exact Complex.continuous_exp.continuousAt.tendsto.comp hargC
  have herr : Tendsto (fun ε =>
      Complex.exp ((Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ)) *
        (Complex.I * (1 - 1 / (2 * (diracOmega ε : ℂ))) *
          Complex.sin ((diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) tendsto_abs_one_sub_inv_two_diracOmega
    have he1 : ‖Complex.exp ((Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ = 1 := by
      rw [show (Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ) = Complex.I * (((τ / ε ^ 2 / 2 : ℝ) : ℂ)) by push_cast; ring]
      exact norm_cexp_I_mul_real _
    have hs1 : ‖Complex.sin ((diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
      rw [show (diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ) = ((diracOmega ε * (τ / ε ^ 2) : ℝ) : ℂ) by push_cast; rfl]
      exact norm_csin_real _
    have hcoeff : ‖(1 : ℂ) - 1 / (2 * (diracOmega ε : ℂ))‖ = |1 - 1 / (2 * diracOmega ε)| := by
      rw [show (1 : ℂ) - 1 / (2 * (diracOmega ε : ℂ)) = ((1 - 1 / (2 * diracOmega ε) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, he1, Complex.norm_I, hcoeff, one_mul, one_mul]
    nlinarith [abs_nonneg (1 - 1 / (2 * diracOmega ε))]
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [diracUI_00_decomp, diracOmega_sub_half_mul ε τ (ne_of_gt hε)]

/-- Secular limit of the (1, 1) entry: U_I(τ/ε²)_{11} → e^{iτ} as ε → 0⁺. -/
theorem diracUI_11_tendsto (τ : ℝ) :
    Tendsto (fun ε => diracUI ε (τ / ε ^ 2) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (Complex.I * (τ : ℂ)))) := by
  have hmain : Tendsto (fun ε => Complex.exp (Complex.I * ((τ / (diracOmega ε + 1 / 2) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (Complex.I * (τ : ℂ)))) := by
    have hargC : Tendsto (fun ε => Complex.I * ((τ / (diracOmega ε + 1 / 2) : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * (τ : ℂ))) :=
      (tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_tau_div_diracOmega_add_half τ))
    exact Complex.continuous_exp.continuousAt.tendsto.comp hargC
  have herr : Tendsto (fun ε =>
      Complex.exp (-(Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ)) *
        (Complex.I * (1 - 1 / (2 * (diracOmega ε : ℂ))) *
          Complex.sin ((diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) tendsto_abs_one_sub_inv_two_diracOmega
    have he1 : ‖Complex.exp (-(Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ = 1 := by
      rw [show -(Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ) = Complex.I * (((-(τ / ε ^ 2 / 2) : ℝ) : ℂ)) by push_cast; ring]
      exact norm_cexp_I_mul_real _
    have hs1 : ‖Complex.sin ((diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
      rw [show (diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ) = ((diracOmega ε * (τ / ε ^ 2) : ℝ) : ℂ) by push_cast; rfl]
      exact norm_csin_real _
    have hcoeff : ‖(1 : ℂ) - 1 / (2 * (diracOmega ε : ℂ))‖ = |1 - 1 / (2 * diracOmega ε)| := by
      rw [show (1 : ℂ) - 1 / (2 * (diracOmega ε : ℂ)) = ((1 - 1 / (2 * diracOmega ε) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, he1, Complex.norm_I, hcoeff, one_mul, one_mul]
    nlinarith [abs_nonneg (1 - 1 / (2 * diracOmega ε))]
  have hsub := hmain.sub herr
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [diracUI_11_decomp, diracOmega_sub_half_mul ε τ (ne_of_gt hε)]

/-- Secular limit of the off-diagonal (0, 1) entry: U_I(τ/ε²)_{01} → 0 as ε → 0⁺. -/
theorem diracUI_01_tendsto (τ : ℝ) :
    Tendsto (fun ε => diracUI ε (τ / ε ^ 2) 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun ε => |ε| / diracOmega ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hnum : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds |0|) :=
        (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rw [abs_zero] at h
      exact h
    have h := hnum.div diracOmega_tendsto (by norm_num)
    rw [zero_div] at h
    exact h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hlim
  simp only [diracUI, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have he1 : ‖Complex.exp ((Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show (Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ) = Complex.I * (((τ / ε ^ 2 / 2 : ℝ) : ℂ)) by push_cast; ring]
    exact norm_cexp_I_mul_real _
  have hs1 : ‖Complex.sin ((diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [show (diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ) = ((diracOmega ε * (τ / ε ^ 2) : ℝ) : ℂ) by push_cast; rfl]
    exact norm_csin_real _
  have hΩpos : 0 < diracOmega ε := diracOmega_pos ε
  rw [norm_mul, norm_mul, norm_neg, norm_div, norm_mul, he1, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΩpos,
    one_mul, one_mul]
  have hnonneg : 0 ≤ |ε| / diracOmega ε := by positivity
  nlinarith

/-- Secular limit of the off-diagonal (1, 0) entry: U_I(τ/ε²)_{10} → 0 as ε → 0⁺. -/
theorem diracUI_10_tendsto (τ : ℝ) :
    Tendsto (fun ε => diracUI ε (τ / ε ^ 2) 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun ε => |ε| / diracOmega ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hnum : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds |0|) :=
        (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rw [abs_zero] at h
      exact h
    have h := hnum.div diracOmega_tendsto (by norm_num)
    rw [zero_div] at h
    exact h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hlim
  simp only [diracUI, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have he1 : ‖Complex.exp (-(Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show -(Complex.I / 2) * ((τ / ε ^ 2 : ℝ) : ℂ) = Complex.I * (((-(τ / ε ^ 2 / 2) : ℝ) : ℂ)) by push_cast; ring]
    exact norm_cexp_I_mul_real _
  have hs1 : ‖Complex.sin ((diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [show (diracOmega ε : ℂ) * ((τ / ε ^ 2 : ℝ) : ℂ) = ((diracOmega ε * (τ / ε ^ 2) : ℝ) : ℂ) by push_cast; rfl]
    exact norm_csin_real _
  have hΩpos : 0 < diracOmega ε := diracOmega_pos ε
  rw [norm_mul, norm_mul, norm_neg, norm_div, norm_mul, he1, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΩpos,
    one_mul, one_mul]
  have hnonneg : 0 ≤ |ε| / diracOmega ε := by positivity
  nlinarith

/-- Sub-goal 2a: tr(U_I(τ/ε²)) → 2 cos(τ) as ε → 0⁺. -/
theorem tendsto_trace_diracUI (τ : ℝ) :
    Tendsto (fun ε => Matrix.trace (diracUI ε (τ / ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.cos τ : ℝ) : ℂ)) := by
  have hsum := (diracUI_00_tendsto τ).add (diracUI_11_tendsto τ)
  have hcos : Complex.exp (-Complex.I * (τ : ℂ)) + Complex.exp (Complex.I * (τ : ℂ)) =
      ((2 * Real.cos τ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have h1 : -Complex.I * (τ : ℂ) = -(τ : ℂ) * Complex.I := by ring
    have h2 : Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I := by ring
    rw [h1, h2]
    ring
  rw [hcos] at hsum
  refine hsum.congr (fun ε => ?_)
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

#print axioms diracUI_00_tendsto
#print axioms diracUI_11_tendsto
#print axioms diracUI_01_tendsto
#print axioms diracUI_10_tendsto
#print axioms tendsto_trace_diracUI

end GappedDyson
