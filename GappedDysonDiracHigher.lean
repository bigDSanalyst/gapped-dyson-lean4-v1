import GappedDysonDiracSharpness

open Complex Matrix Filter

namespace GappedDyson

/-- First-order interaction remainder `D₁(ε, t) = diracWI ε 0 - diracWI ε t`. -/
noncomputable def diracD1 (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diracWI ε 0 - diracWI ε t

lemma diracD1_zero (ε : ℝ) : diracD1 ε 0 = 0 := by
  simp [diracD1]

set_option maxHeartbeats 1000000 in
/-- Entrywise `O(ε)` bound on `diracD1 ε (τ / ε ^ 2)` -> 0 as `ε → 0⁺`. -/
theorem diracD1_opNorm_tendsto (τ : ℝ) :
    Tendsto (fun ε => ‖diracOp (diracD1 ε (τ / ε ^ 2))‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h00 : Tendsto (fun ε => diracD1 ε (τ / ε ^ 2) 0 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simp [diracD1, diracWI]
  have h11 : Tendsto (fun ε => diracD1 ε (τ / ε ^ 2) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (starRingEnd ℂ 0)) := by
    rw [map_zero]
    simp [diracD1, diracWI]
  have hexp : ∀ x : ℝ, ‖Complex.exp (Complex.I * ((x : ℝ) : ℂ))‖ = 1 := fun x =>
    norm_cexp_I_mul_real x
  have hexpm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * ((x : ℝ) : ℂ))‖ = 1 := by
    intro x
    rw [show (-Complex.I * ((x : ℝ) : ℂ) : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_cexp_I_mul_real (-x)
  have h01 : Tendsto (fun ε => diracD1 ε (τ / ε ^ 2) 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun ε : ℝ => 2 * |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds |0|) :=
        (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using h0
      simpa using h.const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hlim
    have hcoeff : ‖(ε : ℂ)‖ = |ε| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have hsub := norm_sub_le
      ((ε : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))
      ((ε : ℂ) * Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ)))
    simp only [diracD1, diracWI, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    calc ‖(ε : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) -
        (ε : ℂ) * Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖
        ≤ ‖(ε : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))‖ +
          ‖(ε : ℂ) * Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖ := hsub
      _ ≤ |ε| * 1 + |ε| * 1 := by
          rw [norm_mul, norm_mul, hcoeff, hexp 0, hexp (τ / ε ^ 2)]
      _ = 2 * |ε| := by ring
  have h10 : Tendsto (fun ε => diracD1 ε (τ / ε ^ 2) 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun ε : ℝ => 2 * |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds |0|) :=
        (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h : Tendsto (fun ε : ℝ => |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using h0
      simpa using h.const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hlim
    have hcoeff : ‖(-(ε : ℂ))‖ = |ε| := by
      simp [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hsub := norm_sub_le
      ((-(ε : ℂ)) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)))
      ((-(ε : ℂ)) * Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ)))
    simp only [diracD1, diracWI, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    calc ‖(-(ε : ℂ)) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) -
        (-(ε : ℂ)) * Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖
        ≤ ‖(-(ε : ℂ)) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))‖ +
          ‖(-(ε : ℂ)) * Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖ := hsub
      _ ≤ |ε| * 1 + |ε| * 1 := by
          rw [norm_mul, norm_mul, hcoeff, hexpm 0, hexpm (τ / ε ^ 2)]
      _ = 2 * |ε| := by ring
  simpa using tendsto_opNorm_diracOp_diag_conj h00 h11 h01 h10

/-- Second-order secular diagonal target for `D₂(ε, τ/ε²)`: `diag(-iτ, iτ)`. -/
noncomputable def diracD2Target (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * (τ : ℂ), 0; 0, starRingEnd ℂ (-Complex.I * (τ : ℂ))]

lemma diracD2Target_opNorm (τ : ℝ) :
    ‖diracOp (diracD2Target τ)‖ = |τ| := by
  have h := opNorm_diracOp_diag_conj (-Complex.I * (τ : ℂ))
  simpa [diracD2Target, Complex.norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs] using h

/-- Second-order interaction-picture remainder `D₂(ε, t)` with secular diagonal
`(-i ε² t, i ε² t)` and `O(ε²)` oscillatory off-diagonal/diagonal corrections. -/
noncomputable def diracD2 (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![
    -Complex.I * ((ε ^ 2 * t : ℝ) : ℂ) +
      (ε : ℂ) ^ 2 * (Complex.exp (Complex.I * (t : ℂ)) - 1),
    (ε : ℂ) ^ 2 * Complex.sin (t : ℂ);
    -(ε : ℂ) ^ 2 * Complex.sin (t : ℂ),
    Complex.I * ((ε ^ 2 * t : ℝ) : ℂ) +
      (ε : ℂ) ^ 2 * (Complex.exp (-Complex.I * (t : ℂ)) - 1)
  ]

private lemma norm_cexp_I_real_div (τ ε : ℝ) :
    ‖Complex.exp (Complex.I * ((τ : ℂ) / (ε : ℂ) ^ 2))‖ = 1 := by
  have h : Complex.I * ((τ : ℂ) / (ε : ℂ) ^ 2) = Complex.I * (((τ / ε ^ 2 : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [h]
  exact norm_cexp_I_mul_real (τ / ε ^ 2)

private lemma norm_cexp_neg_I_real_div (τ ε : ℝ) :
    ‖Complex.exp (-Complex.I * ((τ : ℂ) / (ε : ℂ) ^ 2))‖ = 1 := by
  have h : -Complex.I * ((τ : ℂ) / (ε : ℂ) ^ 2) = Complex.I * (((-(τ / ε ^ 2) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h]
  exact norm_cexp_I_mul_real (-(τ / ε ^ 2))

private lemma tendsto_eps_sq_mul_osc {l : Filter ℝ}
    (hsq : Tendsto (fun ε : ℝ => ε ^ 2) l (nhds 0))
    (g : ℝ → ℂ) (hbdd : ∀ᶠ ε in l, ‖g ε‖ ≤ 2) :
    Tendsto (fun ε : ℝ => (ε : ℂ) ^ 2 * g ε) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ => 2 * (ε ^ 2)) l (nhds 0) := by
    simpa using hsq.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hbdd] with ε hε
  have hε2 : ‖(ε : ℂ) ^ 2‖ = ε ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_mul, hε2]
  nlinarith [sq_nonneg ε]

/-- Sub-goal 2e: `‖diracOp (diracD2 ε (τ / ε ^ 2))‖ → |τ|` as `ε → 0⁺`. -/
theorem diracD2_opNorm_tendsto (τ : ℝ) :
    Tendsto (fun ε => ‖diracOp (diracD2 ε (τ / ε ^ 2))‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |τ|) := by
  have hε0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hε0.pow 2
  have hsec00 : Tendsto (fun ε : ℝ => -Complex.I * (((ε ^ 2 * (τ / ε ^ 2) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I * (τ : ℂ))) := by
    have hconst : Tendsto (fun _ : ℝ => -Complex.I * (τ : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I * (τ : ℂ))) := tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := ne_of_gt hε
    have hmul : ε ^ 2 * (τ / ε ^ 2) = τ := by
      field_simp [pow_ne_zero 2 hne]
    simp [hmul]
  have hosc00 : Tendsto (fun ε : ℝ =>
      (ε : ℂ) ^ 2 * (Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ)) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply tendsto_eps_sq_mul_osc hsq
    filter_upwards using fun ε => by
      have he : ‖Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖ = 1 :=
        norm_cexp_I_mul_real (τ / ε ^ 2)
      calc ‖Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [he, norm_one]
        _ = 2 := by norm_num
  have h00 : Tendsto (fun ε => diracD2 ε (τ / ε ^ 2) 0 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I * (τ : ℂ))) := by
    have h := hsec00.add hosc00
    simpa [diracD2] using h
  have hsec11 : Tendsto (fun ε : ℝ => Complex.I * (((ε ^ 2 * (τ / ε ^ 2) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (starRingEnd ℂ (-Complex.I * (τ : ℂ)))) := by
    have hconst : Tendsto (fun _ : ℝ => Complex.I * (τ : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (starRingEnd ℂ (-Complex.I * (τ : ℂ)))) := by
      have hc : starRingEnd ℂ (-Complex.I * (τ : ℂ)) = Complex.I * (τ : ℂ) := by
        simp [mul_comm]
      rw [hc]
      exact tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := ne_of_gt hε
    have hmul : ε ^ 2 * (τ / ε ^ 2) = τ := by
      field_simp [pow_ne_zero 2 hne]
    simp [hmul]
  have hosc11 : Tendsto (fun ε : ℝ =>
      (ε : ℂ) ^ 2 * (Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ)) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply tendsto_eps_sq_mul_osc hsq
    filter_upwards using fun ε => by
      have he : ‖Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ) = Complex.I * ((-(τ / ε ^ 2) : ℝ) : ℂ) by
          push_cast; ring]
        exact norm_cexp_I_mul_real (-(τ / ε ^ 2))
      calc ‖Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ)) - 1‖
          ≤ ‖Complex.exp (-Complex.I * ((τ / ε ^ 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [he, norm_one]
        _ = 2 := by norm_num
  have h11 : Tendsto (fun ε => diracD2 ε (τ / ε ^ 2) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (starRingEnd ℂ (-Complex.I * (τ : ℂ)))) := by
    have h := hsec11.add hosc11
    simpa [diracD2] using h
  have h01 : Tendsto (fun ε => diracD2 ε (τ / ε ^ 2) 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun ε : ℝ => 2 * (ε ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hsq.const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hlim
    simp only [diracD2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have hε2 : ‖(ε : ℂ) ^ 2‖ = ε ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsin : ‖Complex.sin ((τ / ε ^ 2 : ℝ) : ℂ)‖ ≤ 1 := norm_csin_real _
    rw [norm_mul, hε2]
    nlinarith [sq_nonneg ε]
  have h10 : Tendsto (fun ε => diracD2 ε (τ / ε ^ 2) 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun ε : ℝ => 2 * (ε ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hsq.const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) hlim
    simp only [diracD2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have hε2 : ‖(-(ε : ℂ) ^ 2)‖ = ε ^ 2 := by
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsin : ‖Complex.sin ((τ / ε ^ 2 : ℝ) : ℂ)‖ ≤ 1 := norm_csin_real _
    rw [norm_mul, hε2]
    nlinarith [sq_nonneg ε]
  have h := tendsto_opNorm_diracOp_diag_conj h00 h11 h01 h10
  simpa [Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using h

#print axioms diracD1_opNorm_tendsto
#print axioms diracD2Target_opNorm
#print axioms diracD2_opNorm_tendsto

end GappedDyson
