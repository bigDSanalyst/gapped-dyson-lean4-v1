import GappedDyson

open scoped BigOperators
open Real

namespace GappedDyson

lemma Pcoeff_zero_eps_eq_zero {m n : ℕ} (hne : n ≠ (m + 1) / 2) :
    Pcoeff m n 0 = 0 := by
  by_cases hlt : n < (m + 1) / 2
  · unfold Pcoeff
    have h1 : m - 2 * n ≠ 0 := by omega
    have h2 : m + 1 - 2 * n ≠ 0 := by omega
    rw [zero_pow h1, zero_pow h2]
    ring
  · exact Pcoeff_eq_zero_of_lt (by omega) 0

lemma Pcoeff_zero_eps_secular {m : ℕ} (hm : 1 ≤ m) :
    Pcoeff m ((m + 1) / 2) 0 = 1 := by
  set k := (m + 1) / 2 with hk_def
  unfold Pcoeff
  by_cases hpar : m = 2 * k
  · have h1 : m - 2 * k = 0 := by omega
    have h2 : m + 1 - 2 * k = 1 := by omega
    rw [h1, h2, pow_zero, pow_one, mul_zero, add_zero, mul_one]
    unfold coeffEven
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    have e1 : m - k = k := by omega
    have e2 : k - 1 < k := by omega
    rw [e1, Nat.choose_self, Nat.choose_eq_zero_of_lt e2]
    norm_num
  · have hlt : m < 2 * k := by omega
    have h1 : m + 1 - 2 * k = 0 := by omega
    rw [coeffEven_eq_zero_of_lt hlt, h1, pow_zero, Nat.cast_zero, zero_mul, zero_add, mul_one]
    unfold coeffOdd
    have hmk : ¬ (m = 0 ∨ k = 0) := by omega
    simp only [hmk, ↓reduceIte]
    have e1 : m - k = k - 1 := by omega
    rw [e1, Nat.choose_self]
    norm_num

lemma bCF_zero_eps (m : ℕ) (hm : 1 ≤ m) (τ : ℝ) :
    bCF m 0 τ = τ ^ ((m + 1) / 2) / (Nat.factorial ((m + 1) / 2) : ℝ) := by
  unfold bCF
  rw [Finset.sum_eq_single ((m + 1) / 2)]
  · rw [Pcoeff_zero_eps_secular hm, one_mul]
  · intro n _ hne
    rw [Pcoeff_zero_eps_eq_zero hne, zero_mul]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

lemma continuous_bCF_eps (m : ℕ) (τ : ℝ) : Continuous (fun ε => bCF m ε τ) := by
  unfold bCF
  apply cont_range_sum (m + 1) (fun n ε => Pcoeff m n ε * (τ ^ n / (Nat.factorial n : ℝ)))
  intro n
  unfold Pcoeff
  exact (((continuous_const.mul (continuous_pow _)).add
    (continuous_const.mul (continuous_pow _))).mul continuous_const)

/-- Exact secular limit of the closed-form polynomial bCF as ε → 0⁺. -/
theorem bCF_tendsto_secular (m : ℕ) (hm : 1 ≤ m) (τ : ℝ) :
    Filter.Tendsto (fun ε => bCF m ε τ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (τ ^ ((m + 1) / 2) / (Nat.factorial ((m + 1) / 2) : ℝ))) := by
  rw [← bCF_zero_eps m hm τ]
  exact ((continuous_bCF_eps m τ).tendsto 0).mono_left nhdsWithin_le_nhds

/-- Exact secular limit of the integral recurrence bDyson as ε → 0⁺. -/
theorem bDyson_tendsto_secular (m : ℕ) (hm : 1 ≤ m) (τ : ℝ) :
    Filter.Tendsto (fun ε => bDyson m ε τ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (τ ^ ((m + 1) / 2) / (Nat.factorial ((m + 1) / 2) : ℝ))) := by
  simp_rw [bDyson_eq_bCF]
  exact bCF_tendsto_secular m hm τ

/-! ### Part A: Secular sharpness ratio ρ_m(τ) → 1 as τ → 0⁺ -/

/-- Taylor remainder of e^z at order k. -/
noncomputable def expTaylorRem (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z - ∑ j ∈ Finset.range k, z ^ j / (Nat.factorial j : ℂ)

/-- Secular sharpness ratio ρ_m(τ). -/
noncomputable def rhoSharp (m : ℕ) (τ : ℝ) : ℝ :=
  ‖expTaylorRem ((m + 1) / 2) (-Complex.I * τ)‖
    / (τ ^ ((m + 1) / 2) / (Nat.factorial ((m + 1) / 2) : ℝ))

/-- As τ → 0⁺, ρ_m(τ) → 1 (no universal constant c < 1 can replace 1 in b_m). -/
theorem rhoSharp_tendsto_one (m : ℕ) (_hm : 1 ≤ m) :
    Filter.Tendsto (rhoSharp m) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set k := (m + 1) / 2 with hk_def
  set C : ℝ := ((k + 1).succ : ℝ) / ((Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (Nat.factorial k : ℝ)
  have hlo : Filter.Tendsto (fun τ : ℝ => 1 - τ * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h : Continuous (fun τ : ℝ => 1 - τ * C) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhi : Filter.Tendsto (fun τ : ℝ => 1 + τ * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h : Continuous (fun τ : ℝ => 1 + τ * C) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |rhoSharp m τ - 1| ≤ τ * C := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : τ ≤ 1 := le_of_lt hτ.2
    set z : ℂ := -Complex.I * (τ : ℂ)
    have hz_norm : ‖z‖ = τ := by
      simp [z, abs_of_pos hτ0]
    have hD_pos : 0 < τ ^ k / (Nat.factorial k : ℝ) := by positivity
    have hlead : ‖z ^ k / (Nat.factorial k : ℂ)‖ = τ ^ k / (Nat.factorial k : ℝ) := by
      rw [norm_div, norm_pow, hz_norm, Complex.norm_natCast]
    have hdiff : expTaylorRem k z - z ^ k / (Nat.factorial k : ℂ) = expTaylorRem (k + 1) z := by
      unfold expTaylorRem
      rw [Finset.sum_range_succ]
      ring
    have hexp : ‖expTaylorRem (k + 1) z‖ ≤
        τ ^ (k + 1) * (((k + 1).succ : ℝ) / ((Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
      have hb := Complex.exp_bound (x := z) (n := k + 1) (by rw [hz_norm]; exact hτ1) (Nat.succ_pos k)
      simpa [expTaylorRem, hz_norm, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hb
    have habs : |‖expTaylorRem k z‖ - (τ ^ k / (Nat.factorial k : ℝ))| ≤
        τ ^ (k + 1) * (((k + 1).succ : ℝ) / ((Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
      calc |‖expTaylorRem k z‖ - (τ ^ k / (Nat.factorial k : ℝ))|
          = |‖expTaylorRem k z‖ - ‖z ^ k / (Nat.factorial k : ℂ)‖| := by rw [hlead]
        _ ≤ ‖expTaylorRem k z - z ^ k / (Nat.factorial k : ℂ)‖ := abs_norm_sub_norm_le _ _
        _ = ‖expTaylorRem (k + 1) z‖ := by rw [hdiff]
        _ ≤ τ ^ (k + 1) * (((k + 1).succ : ℝ) / ((Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))) := hexp
    have hsub : rhoSharp m τ - 1 =
        (‖expTaylorRem k z‖ - (τ ^ k / (Nat.factorial k : ℝ))) / (τ ^ k / (Nat.factorial k : ℝ)) := by
      unfold rhoSharp
      rw [← hk_def, div_sub_one (ne_of_gt hD_pos)]
    have hquot : |rhoSharp m τ - 1| =
        |‖expTaylorRem k z‖ - (τ ^ k / (Nat.factorial k : ℝ))| / (τ ^ k / (Nat.factorial k : ℝ)) := by
      rw [hsub, abs_div, abs_of_pos hD_pos]
    rw [hquot, div_le_iff₀ hD_pos]
    calc |‖expTaylorRem k z‖ - (τ ^ k / (Nat.factorial k : ℝ))|
        ≤ τ ^ (k + 1) * (((k + 1).succ : ℝ) / ((Nat.factorial (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))) := habs
      _ = τ * C * (τ ^ k / (Nat.factorial k : ℝ)) := by
          have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
          have hfac1_ne : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only [C]
          rw [pow_succ']
          field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbound.mono fun τ h => by linarith [(abs_le.mp h).1])
    (hbound.mono fun τ h => by linarith [(abs_le.mp h).2])

#print axioms bCF_tendsto_secular
#print axioms bDyson_tendsto_secular
#print axioms rhoSharp_tendsto_one

end GappedDyson
