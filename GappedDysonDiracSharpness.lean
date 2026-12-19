import GappedDysonDiracLimit
import GappedDysonSharpness
import Mathlib.Analysis.InnerProductSpace.PiL2

open Complex Matrix Filter

namespace GappedDyson

/-- The 2×2 matrix `M` viewed as a linear map on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def diracLin (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * v j)
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Fin.sum_univ_two]
    ring

/-- The 2×2 matrix `M` as a bounded linear operator on `EuclideanSpace ℂ (Fin 2)`.
Its `ContinuousLinearMap` operator norm `‖diracOp M‖` is the exact spectral 2-norm. -/
noncomputable def diracOp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (diracLin M).toContinuousLinearMap

lemma diracOp_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    diracOp (A - B) = diracOp A - diracOp B := by
  ext v i
  simp [diracOp, diracLin, sub_mul, Finset.sum_sub_distrib]

lemma euclidean_norm_sq_fin2 (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]

/-- Frobenius upper bound: `‖diracOp M‖ ≤ √(∑ᵢⱼ ‖M i j‖²)`. -/
lemma opNorm_diracOp_le_frob (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖diracOp M‖ ≤ Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hsq : ‖diracOp M v‖ ^ 2 ≤
      (Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), euclidean_norm_sq_fin2, euclidean_norm_sq_fin2]
    have h0 : ‖diracOp M v 0‖ ≤ ‖M 0 0‖ * ‖v 0‖ + ‖M 0 1‖ * ‖v 1‖ := by
      simpa [diracOp, diracLin, Fin.sum_univ_two, norm_mul] using
        norm_add_le (M 0 0 * v 0) (M 0 1 * v 1)
    have h1 : ‖diracOp M v 1‖ ≤ ‖M 1 0‖ * ‖v 0‖ + ‖M 1 1‖ * ‖v 1‖ := by
      simpa [diracOp, diracLin, Fin.sum_univ_two, norm_mul] using
        norm_add_le (M 1 0 * v 0) (M 1 1 * v 1)
    have h0sq : ‖diracOp M v 0‖ ^ 2 ≤ (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      have hcs : (‖M 0 0‖ * ‖v 0‖ + ‖M 0 1‖ * ‖v 1‖) ^ 2 ≤
          (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖M 0 0‖ * ‖v 1‖ - ‖M 0 1‖ * ‖v 0‖)]
      have hle : ‖diracOp M v 0‖ ^ 2 ≤ (‖M 0 0‖ * ‖v 0‖ + ‖M 0 1‖ * ‖v 1‖) ^ 2 := by
        nlinarith [norm_nonneg (diracOp M v 0)]
      linarith
    have h1sq : ‖diracOp M v 1‖ ^ 2 ≤ (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      have hcs : (‖M 1 0‖ * ‖v 0‖ + ‖M 1 1‖ * ‖v 1‖) ^ 2 ≤
          (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖M 1 0‖ * ‖v 1‖ - ‖M 1 1‖ * ‖v 0‖)]
      have hle : ‖diracOp M v 1‖ ^ 2 ≤ (‖M 1 0‖ * ‖v 0‖ + ‖M 1 1‖ * ‖v 1‖) ^ 2 := by
        nlinarith [norm_nonneg (diracOp M v 1)]
      linarith
    have hdistrib :
        (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) +
        (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) =
        (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      ring
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (diracOp M v)),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))]
  exact Real.sqrt_le_sqrt hsq

/-- Exact spectral norm of `diag(z, conj z)`: `‖diracOp !![z, 0; 0, conj z]‖ = ‖z‖`. -/
lemma opNorm_diracOp_diag_conj (z : ℂ) :
    ‖diracOp !![z, 0; 0, starRingEnd ℂ z]‖ = ‖z‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
    intro v
    have hsq : ‖diracOp !![z, 0; 0, starRingEnd ℂ z] v‖ ^ 2 = (‖z‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, euclidean_norm_sq_fin2, euclidean_norm_sq_fin2]
      simp [diracOp, diracLin, Fin.sum_univ_two]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_sq (mul_nonneg (norm_nonneg z) (norm_nonneg v))]
  · let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq_fin2]
        simp [e0]
      nlinarith [norm_nonneg e0]
    have hval : ‖diracOp !![z, 0; 0, starRingEnd ℂ z] e0‖ = ‖z‖ := by
      have hsq : ‖diracOp !![z, 0; 0, starRingEnd ℂ z] e0‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [euclidean_norm_sq_fin2]
        simp [diracOp, diracLin, Fin.sum_univ_two, e0]
      nlinarith [norm_nonneg (diracOp !![z, 0; 0, starRingEnd ℂ z] e0), norm_nonneg z]
    have hle := ContinuousLinearMap.le_opNorm (diracOp !![z, 0; 0, starRingEnd ℂ z]) e0
    rw [he0, mul_one, hval] at hle
    exact hle

/-- Reusable spectral-norm transfer: if `M ε → diag(z, conj z)` entrywise,
then `‖diracOp (M ε)‖ → ‖z‖`. -/
theorem tendsto_opNorm_diracOp_diag_conj {l : Filter ℝ}
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h00 : Tendsto (fun ε => M ε 0 0) l (nhds z))
    (h11 : Tendsto (fun ε => M ε 1 1) l (nhds (starRingEnd ℂ z)))
    (h01 : Tendsto (fun ε => M ε 0 1) l (nhds 0))
    (h10 : Tendsto (fun ε => M ε 1 0) l (nhds 0)) :
    Tendsto (fun ε => ‖diracOp (M ε)‖) l (nhds ‖z‖) := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![z, 0; 0, starRingEnd ℂ z]
  have hdiff : Tendsto (fun ε => ‖diracOp (M ε) - diracOp D‖) l (nhds 0) := by
    have h00' : Tendsto (fun ε => ‖M ε 0 0 - z‖ ^ 2) l (nhds 0) := by
      have h := ((h00.sub (tendsto_const_nhds (x := z))).norm).pow 2
      simpa using h
    have h11' : Tendsto (fun ε => ‖M ε 1 1 - starRingEnd ℂ z‖ ^ 2) l (nhds 0) := by
      have h := ((h11.sub (tendsto_const_nhds (x := starRingEnd ℂ z))).norm).pow 2
      simpa using h
    have h01' : Tendsto (fun ε => ‖M ε 0 1‖ ^ 2) l (nhds 0) := by
      have h := (h01.norm).pow 2
      simpa using h
    have h10' : Tendsto (fun ε => ‖M ε 1 0‖ ^ 2) l (nhds 0) := by
      have h := (h10.norm).pow 2
      simpa using h
    have hfrob : Tendsto (fun ε => Real.sqrt
        (‖M ε 0 0 - z‖ ^ 2 + ‖M ε 0 1‖ ^ 2 + ‖M ε 1 0‖ ^ 2 + ‖M ε 1 1 - starRingEnd ℂ z‖ ^ 2))
        l (nhds 0) := by
      have hsum := ((h00'.add h01').add h10').add h11'
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto).comp hsum
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hfrob
    rw [← diracOp_sub]
    simpa [D] using opNorm_diracOp_le_frob (M ε - D)
  have hop : Tendsto (fun ε => diracOp (M ε)) l (nhds (diracOp D)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hdiff
  have hnorm := hop.norm
  rw [opNorm_diracOp_diag_conj] at hnorm
  exact hnorm

/-- Sub-goal 2b (norm): `‖R₁(τ/ε²)‖₂ = ‖U_I(τ/ε²) - I‖₂ → ‖e^{-iτ} - 1‖` as `ε → 0⁺`. -/
theorem diracR1_opNorm_tendsto (τ : ℝ) :
    Tendsto (fun ε => ‖diracOp (diracUI ε (τ / ε ^ 2) - 1)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖Complex.exp (-Complex.I * (τ : ℂ)) - 1‖) := by
  have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (τ : ℂ)) - 1) =
      Complex.exp (Complex.I * (τ : ℂ)) - 1 := by
    rw [map_sub, map_one, ← Complex.exp_conj]
    simp
  apply tendsto_opNorm_diracOp_diag_conj
  · simpa using (diracUI_00_tendsto τ).sub (tendsto_const_nhds (x := (1 : ℂ)))
  · rw [hconj]
    simpa using (diracUI_11_tendsto τ).sub (tendsto_const_nhds (x := (1 : ℂ)))
  · simpa using diracUI_01_tendsto τ
  · simpa using diracUI_10_tendsto τ

/-- Sub-goal 2b (sharpness ratio): `‖R₁(τ/ε²)‖₂ / b₁(ε, τ) → ρ₁(τ)` as `ε → 0⁺` for `τ > 0`. -/
theorem diracR1_ratio_tendsto (τ : ℝ) (hτ : 0 < τ) :
    Tendsto (fun ε => ‖diracOp (diracUI ε (τ / ε ^ 2) - 1)‖ / bDyson 1 ε τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoSharp 1 τ)) := by
  have hnum := diracR1_opNorm_tendsto τ
  have hden : Tendsto (fun ε => bDyson 1 ε τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds τ) := by
    have h := bDyson_tendsto_secular 1 (by norm_num) τ
    simpa using h
  have hdiv := hnum.div hden (ne_of_gt hτ)
  have hrho : ‖Complex.exp (-Complex.I * (τ : ℂ)) - 1‖ / τ = rhoSharp 1 τ := by
    simp [rhoSharp, expTaylorRem]
  rw [hrho] at hdiv
  exact hdiv

#print axioms opNorm_diracOp_le_frob
#print axioms opNorm_diracOp_diag_conj
#print axioms tendsto_opNorm_diracOp_diag_conj
#print axioms diracR1_opNorm_tendsto
#print axioms diracR1_ratio_tendsto

end GappedDyson
