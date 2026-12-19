import GappedDysonCrossover
import GappedDysonOperator

namespace GappedDyson

/-- End-to-end gapped Dyson theorem: in any complete normed ℂ-algebra, for m ≥ 2,
    0 < ε ≤ 1, and t ≥ 0 with g * t ≥ 14 * m * ε, the m-th Dyson remainder is
    at most half the standard Duhamel bound (g * t)^m / m!. -/
theorem opDyson_beats_duhamel
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (D : GappedDysonData A) (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : 0 ≤ t)
    (hε0 : 0 < D.ε) (hε1 : D.ε ≤ 1) (ht_cross : 14 * (m : ℝ) * D.ε ≤ D.g * t) :
    ‖D.R m t‖ ≤ (1 / 2 : ℝ) * ((D.g * t) ^ m / (Nat.factorial m : ℝ)) := by
  calc ‖D.R m t‖
      ≤ bDyson m D.ε (D.ε * D.g * t) := opDyson_norm_bound D m t ht
    _ = bDyson m D.ε (D.ε * (D.g * t)) := by ring_nf
    _ ≤ (1 / 2 : ℝ) * ((D.g * t) ^ m / (Nat.factorial m : ℝ)) :=
        bDyson_crossover m hm hε0 hε1 ht_cross

#print axioms opDyson_beats_duhamel

end GappedDyson
