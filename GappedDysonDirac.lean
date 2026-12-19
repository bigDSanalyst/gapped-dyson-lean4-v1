import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

open Complex Matrix

namespace GappedDyson

/-- Eigenfrequency Ω(ε) = √(1/4 + ε²) for H₀ = (1/2)σ_z, V = ε σ_x. -/
noncomputable def diracOmega (ε : ℝ) : ℝ :=
  Real.sqrt (1 / 4 + ε ^ 2)

lemma diracOmega_pos (ε : ℝ) : 0 < diracOmega ε := by
  unfold diracOmega
  exact Real.sqrt_pos.mpr (by positivity)

lemma diracOmega_ne_zero (ε : ℝ) : (diracOmega ε : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (diracOmega_pos ε))

lemma diracOmega_sq_complex (ε : ℝ) :
    (diracOmega ε : ℂ) ^ 2 = (1 / 4 : ℂ) + (ε : ℂ) ^ 2 := by
  have h : (diracOmega ε) ^ 2 = 1 / 4 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc (diracOmega ε : ℂ) ^ 2
      = (((diracOmega ε) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = ((1 / 4 + ε ^ 2 : ℝ) : ℂ) := by rw [h]
    _ = (1 / 4 : ℂ) + (ε : ℂ) ^ 2 := by push_cast; ring

/-- Interaction-picture perturbation V_I(t) = e^{i H₀ t} (ε σ_x) e^{-i H₀ t}. -/
noncomputable def diracVI (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (ε : ℂ) * Complex.exp (Complex.I * (t : ℂ));
     (ε : ℂ) * Complex.exp (-Complex.I * (t : ℂ)), 0]

/-- Interaction-picture Sylvester antiderivative W_I(t) with W_I'(t) = i V_I(t). -/
noncomputable def diracWI (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (ε : ℂ) * Complex.exp (Complex.I * (t : ℂ));
     -(ε : ℂ) * Complex.exp (-Complex.I * (t : ℂ)), 0]

/-- Exact closed-form interaction-picture propagator U_I(t) for the 2×2 Dirac/Rabi model. -/
noncomputable def diracUI (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Ω : ℂ := diracOmega ε
  let ep : ℂ := Complex.exp ((Complex.I / 2) * (t : ℂ))
  let em : ℂ := Complex.exp (-(Complex.I / 2) * (t : ℂ))
  let c : ℂ := Complex.cos (Ω * (t : ℂ))
  let s : ℂ := Complex.sin (Ω * (t : ℂ))
  !![ep * (c - (Complex.I / (2 * Ω)) * s),
     ep * (-(Complex.I * (ε : ℂ) / Ω) * s);
     em * (-(Complex.I * (ε : ℂ) / Ω) * s),
     em * (c + (Complex.I / (2 * Ω)) * s)]

lemma hasDerivAt_matrix {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun u => f u i j) (f' i j) t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun u (i j : Fin 2) => f u i j)
      (ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.pi fun j => ContinuousLinearMap.toSpanSingleton ℝ (f' i j)) t := by
    rw [hasFDerivAt_pi]
    intro i
    rw [hasFDerivAt_pi]
    intro j
    exact (h i j).hasFDerivAt
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ f' : ℝ →L[ℝ] Fin 2 → Fin 2 → ℂ) =
      ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.pi fun j => ContinuousLinearMap.toSpanSingleton ℝ (f' i j) := by
    ext i j
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact one_smul ℝ (f' i j)
  exact heq.symm ▸ hpi

lemma hasDerivAt_cexp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (a * (u : ℂ))) (a * Complex.exp (a * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun u : ℝ => a * (u : ℂ)) (a * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
  convert (Complex.hasDerivAt_exp (a * (t : ℂ))).scomp t h1 using 1
  · rfl
  · simp

lemma hasDerivAt_ccos_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.cos (a * (u : ℂ))) (-a * Complex.sin (a * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun u : ℝ => a * (u : ℂ)) (a * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
  convert (Complex.hasDerivAt_cos (a * (t : ℂ))).scomp t h1 using 1
  · rfl
  · simp

lemma hasDerivAt_csin_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.sin (a * (u : ℂ))) (a * Complex.cos (a * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun u : ℝ => a * (u : ℂ)) (a * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
  convert (Complex.hasDerivAt_sin (a * (t : ℂ))).scomp t h1 using 1
  · rfl
  · simp

/-- Initial condition: U_I(0) = 1. -/
theorem diracUI_zero (ε : ℝ) : diracUI ε 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracUI]

/-- Exact Sylvester derivative: W_I'(t) = i V_I(t). -/
theorem hasDerivAt_diracWI (ε t : ℝ) :
    HasDerivAt (diracWI ε) (Complex.I • diracVI ε t) t := by
  apply hasDerivAt_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [diracWI, diracVI] using hasDerivAt_const t (0 : ℂ)
  · have h := (hasDerivAt_cexp_mul Complex.I t).const_mul (ε : ℂ)
    convert h using 1
    · funext u; simp [diracWI]
    · simp [diracVI]; ring
  · have h := (hasDerivAt_cexp_mul (-Complex.I) t).const_mul (-(ε : ℂ))
    convert h using 1
    · funext u; simp [diracWI]
    · simp [diracVI]; ring
  · simpa [diracWI, diracVI] using hasDerivAt_const t (0 : ℂ)

/-- Exact interaction-picture Schrödinger ODE: U_I'(t) = -i V_I(t) U_I(t). -/
theorem hasDerivAt_diracUI (ε t : ℝ) :
    HasDerivAt (diracUI ε) ((-Complex.I) • (diracVI ε t * diracUI ε t)) t := by
  have hΩ : (diracOmega ε : ℂ) ≠ 0 := diracOmega_ne_zero ε
  have hΩ2 : (diracOmega ε : ℂ) ^ 2 = (1 / 4 : ℂ) + (ε : ℂ) ^ 2 := diracOmega_sq_complex ε
  have hexp_p : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-(Complex.I / 2 * (t : ℂ))) =
      Complex.exp (Complex.I / 2 * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_m : Complex.exp (-(Complex.I * (t : ℂ))) * Complex.exp (Complex.I / 2 * (t : ℂ)) =
      Complex.exp (-(Complex.I / 2 * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  apply hasDerivAt_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · -- (0, 0) entry
    have h := (hasDerivAt_cexp_mul (Complex.I / 2) t).mul
      ((hasDerivAt_ccos_mul (diracOmega ε : ℂ) t).sub
        ((hasDerivAt_csin_mul (diracOmega ε : ℂ) t).const_mul (Complex.I / (2 * (diracOmega ε : ℂ)))))
    convert h using 1
    · funext u; simp [diracUI]
    · simp [diracUI, diracVI]
      rw [show Complex.I * ((ε : ℂ) * Complex.exp (Complex.I * ↑t) *
          (Complex.exp (-(Complex.I / 2 * ↑t)) * (Complex.I * ↑ε / ↑(diracOmega ε) * Complex.sin (↑(diracOmega ε) * ↑t)))) =
          Complex.I * (ε : ℂ) * (Complex.exp (Complex.I * ↑t) * Complex.exp (-(Complex.I / 2 * ↑t))) *
          (Complex.I * ↑ε / ↑(diracOmega ε) * Complex.sin (↑(diracOmega ε) * ↑t)) by ring, hexp_p]
      field_simp [hΩ]
      ring_nf
      rw [hΩ2, Complex.I_sq]
      ring
  · -- (0, 1) entry
    have h := (hasDerivAt_cexp_mul (Complex.I / 2) t).mul
      ((hasDerivAt_csin_mul (diracOmega ε : ℂ) t).const_mul (-(Complex.I * (ε : ℂ) / (diracOmega ε : ℂ))))
    convert h using 1
    · funext u; simp [diracUI]
    · simp [diracUI, diracVI]
      rw [show Complex.I * ((ε : ℂ) * Complex.exp (Complex.I * ↑t) *
          (Complex.exp (-(Complex.I / 2 * ↑t)) * (Complex.cos (↑(diracOmega ε) * ↑t) +
            Complex.I / (2 * ↑(diracOmega ε)) * Complex.sin (↑(diracOmega ε) * ↑t)))) =
          Complex.I * (ε : ℂ) * (Complex.exp (Complex.I * ↑t) * Complex.exp (-(Complex.I / 2 * ↑t))) *
          (Complex.cos (↑(diracOmega ε) * ↑t) +
            Complex.I / (2 * ↑(diracOmega ε)) * Complex.sin (↑(diracOmega ε) * ↑t)) by ring, hexp_p]
      field_simp [hΩ]
      ring
  · -- (1, 0) entry
    have h := (hasDerivAt_cexp_mul (-(Complex.I / 2)) t).mul
      ((hasDerivAt_csin_mul (diracOmega ε : ℂ) t).const_mul (-(Complex.I * (ε : ℂ) / (diracOmega ε : ℂ))))
    convert h using 1
    · funext u; simp [diracUI]
    · simp [diracUI, diracVI]
      rw [show Complex.I * ((ε : ℂ) * Complex.exp (-(Complex.I * ↑t)) *
          (Complex.exp (Complex.I / 2 * ↑t) * (Complex.cos (↑(diracOmega ε) * ↑t) -
            Complex.I / (2 * ↑(diracOmega ε)) * Complex.sin (↑(diracOmega ε) * ↑t)))) =
          Complex.I * (ε : ℂ) * (Complex.exp (-(Complex.I * ↑t)) * Complex.exp (Complex.I / 2 * ↑t)) *
          (Complex.cos (↑(diracOmega ε) * ↑t) -
            Complex.I / (2 * ↑(diracOmega ε)) * Complex.sin (↑(diracOmega ε) * ↑t)) by ring, hexp_m]
      field_simp [hΩ]
      ring
  · -- (1, 1) entry
    have h := (hasDerivAt_cexp_mul (-(Complex.I / 2)) t).mul
      ((hasDerivAt_ccos_mul (diracOmega ε : ℂ) t).add
        ((hasDerivAt_csin_mul (diracOmega ε : ℂ) t).const_mul (Complex.I / (2 * (diracOmega ε : ℂ)))))
    convert h using 1
    · funext u; simp [diracUI]
    · simp [diracUI, diracVI]
      rw [show Complex.I * ((ε : ℂ) * Complex.exp (-(Complex.I * ↑t)) *
          (Complex.exp (Complex.I / 2 * ↑t) * (Complex.I * ↑ε / ↑(diracOmega ε) * Complex.sin (↑(diracOmega ε) * ↑t)))) =
          Complex.I * (ε : ℂ) * (Complex.exp (-(Complex.I * ↑t)) * Complex.exp (Complex.I / 2 * ↑t)) *
          (Complex.I * ↑ε / ↑(diracOmega ε) * Complex.sin (↑(diracOmega ε) * ↑t)) by ring, hexp_m]
      field_simp [hΩ]
      ring_nf
      rw [hΩ2, Complex.I_sq]
      ring

#print axioms diracUI_zero
#print axioms hasDerivAt_diracWI
#print axioms hasDerivAt_diracUI

end GappedDyson
