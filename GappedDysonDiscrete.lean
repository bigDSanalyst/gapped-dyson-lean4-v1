import Mathlib

/-!
# Discrete-Step Secular Renormalization for the Gapped Dyson-Dirac Model

Formalizes the exact 2x2 discrete-time monodromy secular phase-shift factors
for the gapped Dirac Hamiltonian `H = (Δ/2) σ_z + ε σ_x` (`Δ > 0`, step `h > 0`):

- **Cayley propagator (Turn 5 + Turn 7):**
  `κ_Cayley(ξ) = 1 / (1 + ξ^2 / 16)`, globally resonance-free (`0 < κ_Cayley(ξ) < 1` for `ξ ≠ 0`).
- **Strang splitting (Turn 8 + Turn 7):**
  `κ_Strang(ξ) = (ξ / 2) * cos(ξ / 2) / sin(ξ / 2)` (`= (ξ / 2) / tan(ξ / 2)`),
  which vanishes at `ξ = π` (antiresonance) and diverges as `ξ → 2π⁻` (Floquet resonance).
-/

namespace GappedDyson

open Filter Topology

/-- Exact Dirac eigenfrequency `Ω(Δ, ε) = √((Δ/2)^2 + ε^2)`. -/
noncomputable def diracOmega (Δ ε : ℝ) : ℝ :=
  Real.sqrt ((Δ / 2) ^ 2 + ε ^ 2)

/-- Exact SU(2) monodromy half-angle for the Cayley propagator `C(h) = (I + i h H/2)⁻¹(I - i h H/2)`. -/
noncomputable def cayleyPhase (Δ h ε : ℝ) : ℝ :=
  2 * Real.arctan (h * diracOmega Δ ε / 2)

/-- Exact SU(2) monodromy half-angle for Strang splitting `e^{-i h H_0/2} e^{-i h ε V} e^{-i h H_0/2}`. -/
noncomputable def strangPhase (Δ h ε : ℝ) : ℝ :=
  Real.arccos (Real.cos (h * Δ / 2) * Real.cos (h * ε))

/-- Cayley secular renormalization factor `κ_Cayley(ξ) = 1 / (1 + ξ^2 / 16)`. -/
noncomputable def kappaCayley (ξ : ℝ) : ℝ :=
  1 / (1 + ξ ^ 2 / 16)

/-- Strang secular renormalization factor `κ_Strang(ξ) = (ξ / 2) * cos(ξ / 2) / sin(ξ / 2)`. -/
noncomputable def kappaStrang (ξ : ℝ) : ℝ :=
  (ξ / 2) * Real.cos (ξ / 2) / Real.sin (ξ / 2)

theorem kappaCayley_pos (ξ : ℝ) : 0 < kappaCayley ξ := by
  unfold kappaCayley
  positivity

theorem kappaCayley_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) : kappaCayley ξ < 1 := by
  unfold kappaCayley
  have hpos : 0 < ξ ^ 2 / 16 := by positivity
  rw [div_lt_one (by linarith)]
  linarith

theorem kappaStrang_pi : kappaStrang Real.pi = 0 := by
  unfold kappaStrang
  simp [Real.cos_pi_div_two]

theorem kappaStrang_eq_div_tan (ξ : ℝ) :
    kappaStrang ξ = (ξ / 2) / Real.tan (ξ / 2) := by
  unfold kappaStrang
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]

/-- Exact Cayley secular renormalization limit as `ε → 0⁺`:
`(θ_Cayley(ε) - θ_Cayley(0)) / (h ε^2 / Δ) → κ_Cayley(h Δ)`. -/
theorem diracCayley_secular_kappa {Δ h : ℝ} (hΔ : 0 < Δ) (hh : 0 < h) :
    Tendsto (fun ε : ℝ => (cayleyPhase Δ h ε - cayleyPhase Δ h 0) / (h * ε ^ 2 / Δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (kappaCayley (h * Δ))) := by
  have h0_pos : 0 < (Δ / 2) ^ 2 := by positivity
  have h0_ne : (Δ / 2) ^ 2 + 0 ≠ 0 := by linarith
  have hsqrt0 : Real.sqrt ((Δ / 2) ^ 2 + 0) = Δ / 2 := by
    rw [add_zero, Real.sqrt_sq (by linarith)]
  have h_inner : HasDerivAt (fun u : ℝ => (Δ / 2) ^ 2 + u) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add ((Δ / 2) ^ 2)
  have h_sqrt := (Real.hasDerivAt_sqrt h0_ne).comp 0 h_inner
  have h_scaled := (h_sqrt.const_mul h).div_const 2
  have h_atan := (Real.hasDerivAt_arctan _).comp 0 h_scaled
  have hg_raw := h_atan.const_mul 2
  have hg : HasDerivAt (fun u : ℝ => 2 * Real.arctan (h * Real.sqrt ((Δ / 2) ^ 2 + u) / 2))
      (h / Δ * kappaCayley (h * Δ)) 0 := by
    refine hg_raw.congr_deriv ?_
    simp only [Function.comp_apply]
    rw [hsqrt0]
    unfold kappaCayley
    field_simp [ne_of_gt hΔ]
    ring
  have hslope := hg.tendsto_slope_zero_right
  have hsq_tendsto : Tendsto (fun ε : ℝ => ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hε : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hε.pow 2
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact sq_pos_of_pos (Set.mem_Ioi.mp hε)
  have hcomp := (hslope.comp hsq_tendsto).const_mul (Δ / h)
  have hlim : Δ / h * (h / Δ * kappaCayley (h * Δ)) = kappaCayley (h * Δ) := by
    field_simp [ne_of_gt hΔ, ne_of_gt hh]
  rw [hlim] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_ne : ε ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hε)
  simp only [Function.comp_apply, smul_eq_mul, zero_add, cayleyPhase, diracOmega]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
  field_simp [ne_of_gt hΔ, ne_of_gt hh, hε_ne]

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

private lemma tendsto_one_sub_cos_div_sq {h : ℝ} (hh : 0 < h) :
    Tendsto (fun ε : ℝ => (1 - Real.cos (h * ε)) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h ^ 2 / 2)) := by
  have hsin0 : Tendsto (fun x : ℝ => x⁻¹ * Real.sin x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [Real.sin_zero, Real.cos_zero, zero_add, smul_eq_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have harg : Tendsto (fun ε : ℝ => h * ε / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hε : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hε.const_mul h).div_const 2
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      exact Set.mem_Ioi.mpr (by positivity)
  have hcomp_sin := hsin0.comp harg
  have hsq_lim : Tendsto (fun ε : ℝ => 2 * (h / 2) ^ 2 * ((h * ε / 2)⁻¹ * Real.sin (h * ε / 2)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h ^ 2 / 2)) := by
    have h1 := (hcomp_sin.pow 2).const_mul (2 * (h / 2) ^ 2)
    have hval : 2 * (h / 2) ^ 2 * (1 : ℝ) ^ 2 = h ^ 2 / 2 := by ring
    rwa [hval] at h1
  refine hsq_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_ne : ε ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hε)
  rw [one_sub_cos_eq (h * ε)]
  field_simp [ne_of_gt hh, hε_ne]

/-- Exact Strang splitting secular renormalization limit as `ε → 0⁺` for `0 < h Δ / 2 < π`:
`(θ_Strang(ε) - θ_Strang(0)) / (h ε^2 / Δ) → κ_Strang(h Δ)`. -/
theorem diracStrang_secular_kappa {Δ h : ℝ} (hΔ : 0 < Δ) (hh : 0 < h)
    (hlo : 0 < h * Δ / 2) (hhi : h * Δ / 2 < Real.pi) :
    Tendsto (fun ε : ℝ => (strangPhase Δ h ε - strangPhase Δ h 0) / (h * ε ^ 2 / Δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (kappaStrang (h * Δ))) := by
  let ξ := h * Δ
  by_cases hcos0 : Real.cos (ξ / 2) = 0
  · have hzero : kappaStrang (h * Δ) = 0 := by
      unfold kappaStrang; rw [show h * Δ / 2 = ξ / 2 from rfl, hcos0]; ring
    rw [hzero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with ε
    simp [strangPhase, show h * Δ / 2 = ξ / 2 from rfl, hcos0]
  · have hsin_pos : 0 < Real.sin (ξ / 2) := Real.sin_pos_of_pos_of_lt_pi hlo hhi
    have hθ0 : strangPhase Δ h 0 = ξ / 2 := by
      simp only [strangPhase, mul_zero, Real.cos_zero, mul_one]
      exact Real.arccos_cos (le_of_lt hlo) (le_of_lt hhi)
    have hcos_θ : ∀ ε : ℝ, Real.cos (strangPhase Δ h ε) = Real.cos (ξ / 2) * Real.cos (h * ε) := by
      intro ε
      unfold strangPhase
      have habs : |Real.cos (ξ / 2) * Real.cos (h * ε)| ≤ 1 := by
        rw [abs_mul]
        calc |Real.cos (ξ / 2)| * |Real.cos (h * ε)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
    have hθ_tendsto : Tendsto (fun ε : ℝ => strangPhase Δ h ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (ξ / 2) {ξ / 2}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ => strangPhase Δ h ε) := by
          unfold strangPhase; fun_prop
        have h0 := hcont.tendsto 0
        rw [hθ0] at h0
        exact tendsto_nhdsWithin_of_tendsto_nhds h0
      · have hmem : Set.Ioo (0 : ℝ) (Real.pi / h) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Ioo_mem_nhdsGT (by positivity)
        filter_upwards [hmem] with ε hε
        rw [Set.mem_compl_singleton_iff]
        intro heq
        have h1 := congrArg Real.cos heq
        rw [hcos_θ ε] at h1
        have hcos_lt : Real.cos (h * ε) < 1 := by
          have hsin_e : 0 < Real.sin (h * ε / 2) := by
            apply Real.sin_pos_of_pos_of_lt_pi
            · have := hε.1; positivity
            · have h2 : h * ε < Real.pi := by
                have := (lt_div_iff₀ hh).mp hε.2
                linarith
              linarith
          linarith [one_sub_cos_eq (h * ε), sq_pos_of_pos hsin_e]
        have hmul : Real.cos (ξ / 2) * (Real.cos (h * ε) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hc | hc
        · exact hcos0 hc
        · linarith
    have hslope_cos : Tendsto (slope Real.cos (ξ / 2))
        (nhdsWithin (ξ / 2) {ξ / 2}ᶜ) (nhds (-Real.sin (ξ / 2))) :=
      hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos (ξ / 2))
    have hcomp_inv : Tendsto (fun ε : ℝ => (slope Real.cos (ξ / 2) (strangPhase Δ h ε))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.sin (ξ / 2))⁻¹) :=
      (hslope_cos.comp hθ_tendsto).inv₀ (neg_ne_zero.mpr (ne_of_gt hsin_pos))
    have hcos_quad := tendsto_one_sub_cos_div_sq hh
    have hprod := (hcomp_inv.mul hcos_quad).const_mul (-(Δ / h * Real.cos (ξ / 2)))
    have hlim : -(Δ / h * Real.cos (ξ / 2)) * ((-Real.sin (ξ / 2))⁻¹ * (h ^ 2 / 2)) =
        kappaStrang (h * Δ) := by
      unfold kappaStrang
      dsimp only [ξ]
      field_simp [ne_of_gt hΔ, ne_of_gt hh, ne_of_gt hsin_pos]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) (Real.pi / h) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with ε hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε.1
    have hu_ne : 1 - Real.cos (h * ε) ≠ 0 := by
      have hsin_e : 0 < Real.sin (h * ε / 2) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have := hε.1; positivity
        · have h2 : h * ε < Real.pi := by
            have := (lt_div_iff₀ hh).mp hε.2
            linarith
          linarith
      rw [one_sub_cos_eq (h * ε)]
      positivity
    rw [hθ0, slope_def_field, hcos_θ ε]
    have hnum : Real.cos (ξ / 2) * Real.cos (h * ε) - Real.cos (ξ / 2) =
        -(Real.cos (ξ / 2) * (1 - Real.cos (h * ε))) := by ring
    rw [hnum]
    field_simp [ne_of_gt hΔ, ne_of_gt hh, hε_ne, hcos0, hu_ne]

#print axioms kappaCayley_pos
#print axioms kappaCayley_lt_one
#print axioms kappaStrang_pi
#print axioms kappaStrang_eq_div_tan
#print axioms diracCayley_secular_kappa
#print axioms diracStrang_secular_kappa

end GappedDyson
