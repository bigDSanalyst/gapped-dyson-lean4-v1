# Gapped Dyson-Dirac Formalization (Lean 4)

Kernel-verified Lean 4 formalization of gapped Dyson expansions, operator-norm remainder bounds, sharp $2\times 2$ Dirac secular limits, and discrete-time numerical propagator renormalization (Cayley and Strang splitting).

All 10 modules (30 theorems) are verified under the standard Lean axioms `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`.

## Modules & Verified Theorems

| Module | Key Results | File |
| :--- | :--- | :--- |
| `GappedDyson` | Exact Dyson-continued-fraction identity (`bDyson_eq_bCF`) | `GappedDyson.lean` |
| `GappedDysonCrossover` | Crossover regime bound (`bDyson_crossover`) | `GappedDysonCrossover.lean` |
| `GappedDysonSharpness` | Secular limits and sharp ratio $\rho \to 1$ (`bCF_tendsto_secular`, `bDyson_tendsto_secular`, `rhoSharp_tendsto_one`) | `GappedDysonSharpness.lean` |
| `GappedDysonOperator` | Operator integration-by-parts recurrence and Dyson norm bound (`opIBP_recurrence`, `opDyson_norm_bound`) | `GappedDysonOperator.lean` |
| `GappedDysonMain` | Gapped Dyson bound strictly improves on Duhamel (`opDyson_beats_duhamel`) | `GappedDysonMain.lean` |
| `GappedDysonDirac` | Exact $2\times 2$ Dirac interaction-picture propagator ODE (`diracUI_zero`, `hasDerivAt_diracWI`, `hasDerivAt_diracUI`) | `GappedDysonDirac.lean` |
| `GappedDysonDiracLimit` | Entrywise and trace secular limits of $U_I(\tau/\varepsilon^2)$ (`diracUI_*_tendsto`, `tendsto_trace_diracUI`) | `GappedDysonDiracLimit.lean` |
| `GappedDysonDiracSharpness` | Operator-norm sharpness of first-order remainder $R_1$ (`opNorm_diracOp_le_frob`, `diracR1_opNorm_tendsto`, `diracR1_ratio_tendsto`) | `GappedDysonDiracSharpness.lean` |
| `GappedDysonDiracHigher` | Vanishing first-order defect $\|D_1(\tau/\varepsilon^2)\|_2 \to 0$ and exact second-order limit $D_2$ (`diracD1_opNorm_tendsto`, `diracD2Target_opNorm`, `diracD2_opNorm_tendsto`) | `GappedDysonDiracHigher.lean` |
| `GappedDysonDiscrete` | Discrete-time secular renormalization: Cayley $\kappa_{\text{Cayley}}(\xi) = (1 + \xi^2/16)^{-1}$ and Strang $\kappa_{\text{Strang}}(\xi) = (\xi/2)/\tan(\xi/2)$ (`kappaCayley_pos`, `kappaCayley_lt_one`, `kappaStrang_pi`, `kappaStrang_eq_div_tan`, `diracCayley_secular_kappa`, `diracStrang_secular_kappa`) | `GappedDysonDiscrete.lean` |

## Discrete-Step Companion

For the $2\times 2$ gapped Dirac Hamiltonian $H = (\Delta/2)\sigma_z + \varepsilon\sigma_x$ with step size $h > 0$ and $\xi = h\Delta$:

* **Cayley propagator:** $\kappa_{\text{Cayley}}(\xi) = \frac{1}{1 + \xi^2/16}$ satisfies $0 < \kappa_{\text{Cayley}}(\xi) < 1$ for all $\xi \neq 0$ (globally resonance-free).
* **Strang splitting:** $\kappa_{\text{Strang}}(\xi) = \frac{\xi/2}{\tan(\xi/2)}$ exhibits exact antiresonance at $\xi = \pi$ and Floquet resonance as $\xi \to 2\pi^-$.

## Verification

```bash
./verify_all.sh
sha256sum -c SHA256SUMS
```

Expected result: `OK: 10 modules verified` with zero `sorryAx` and all checksums passing.
