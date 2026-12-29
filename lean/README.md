<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial Lean 4 formalization of Lemma 2.2 and Theorems 3.1, 4.1, 5.1, 6.1, and 7.1 (26 declarations: 16 direct algebraic/spectral-measure declarations and 10 conditional declarations on explicit named typed hypotheses covering both cited PDE/spectral/isoperimetric results from the literature and unformalized 3D Sobolev PDE steps of this paper's own proof, listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs type-check in Lean 4's kernel with no placeholders and no custom axioms | passed |
| nanoda | an independent proof checker re-checked the exported proofs | passed |
| Comparator | the 26 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thermoelastic_damping_five_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Five Exact 3D Laws Break Zener's (1937) Thin-Body Barrier in Thermoelastic Damping

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_thermoelastic_damping_five_laws).

## Scope and Coverage

This Lean 4 package provides a **partial formalization** of all six main analytical results of version 1 of the paper—Lemma 2.2 (`lem:schur`) and Theorems 3.1, 4.1, 5.1, 6.1, and 7.1 (Laws 1–5)—across 26 top-level theorem declarations in [`ThermoelasticDamping/Paper/Statements.lean`](ThermoelasticDamping/Paper/Statements.lean). All 26 declarations are proved with zero `sorry` placeholders and zero custom axioms, using only Lean's three standard logical foundations; it is a partial formalization because unformalized 3D Sobolev PDE steps of this paper's own proof enter as explicit named hypotheses and five specific sub-part PDE/sharpness arguments listed below are not formalized.

- **16 of 26 declarations** are proved **directly** from Mathlib and Lean's foundations with no external PDE/spectral structures:
  - **9 completely self-contained analytical/algebraic declarations** (`lem_schur_material_ceiling`, `thm_law1_aniso_free_and_obstruction`, `thm_law1_cubic_sos`, `thm_law1_isotropic`, `thm_law2_pointwise_young`, `thm_law3_free_vs_driven`, `thm_law3_delta8_sharpness`, `thm_law4_coercive_and_bl_1d`, `thm_law4_kapitza`).
  - **7 direct abstract-operator / spectral-measure declarations** (`lem_schur_elim`, `thm_law1_ceiling`, `thm_law1_sum_rules_fixed`, `thm_law1_invisibility`, `thm_law3_modes`, `thm_law4_finite_limit_iff`, `thm_law5_spectral_gap`), proved directly for any abstract operator `T` on `Dom(T)` with kernel projection `P0` and two-sided resolvent `R_s` on `(I - P0) H` (for `lem_schur_elim`), or for any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` with `0 < lamPlus` and `0 < K0` (and scalar dispersion equation `heig` in `thm_law3_modes`); instantiating `(R_s, μ, lamPlus > 0)` from a concrete 3D thermoelastic body passes through unformalized Lemma 2.2(2) and conditional Lemma 2.2(4).
- **10 of 26 declarations** are **conditional** on explicit named typed hypotheses encoding cited PDE/spectral/isoperimetric theorems together with unformalized 3D Sobolev PDE steps of this paper's own proof (detailed below and in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv)): `lem_schur_coercivity_and_spectral`, `thm_law1_sum_rules_coupled`, `thm_law1_aniso_clamped_and_cubic`, `thm_law2A`, `thm_law2B`, `thm_law4_ideal_contact`, `thm_law5_matrix_loewner`, `thm_law5_matrix_logdet`, `thm_law5_coherence_cancellation`, and `thm_law5_isoperimetric`.
- **Not formalized (specific sub-part omissions & Section 8):**
  - **Theorem 3.1(4a):** clamped high-frequency plane-wave sharpness (`Δ_diss(u_m) → Δ_clamped`) and the distributional Saint-Venant PDE step (`ε(u) = p I ⇒ p` affine) of the 8-octant obstruction are not formalized (Lean proves `symGrad (uAniso α) x = x₁ α`, the `3 × 3` trace step, and the 8-octant affine system).
  - **Theorem 3.1(4a) Cubic SOS:** proves the Born-stable cubic crystal sum-of-squares identity (`A ≥ 1`), Christoffel lower bound, and scalar inequality `(C₁₁ + 2 C₁₂)² α_L² T₀ / (c_ε C₁₁) < 3 (C₁₁ + 2 C₁₂) α_L² T₀ / c_ε` (`α_L ≠ 0`); identifying that expression with the Christoffel supremum `Δ_clamped` and constructing an `ElasticityTensor3D` instance for `cubicElasticityMap` are not formalized.
  - **Theorem 3.1(4b):** proves the scalar `Δ_mat` formula, `symGrad uConf x = x₁ I`, and `((1 + ν)/(3(1 - ν))) Δ_mat < Δ_mat` (`α_L ≠ 0`); the clamped `H₀¹` bound `Δ_diss(u) ≤ ((1 + ν)/(3(1 - ν))) Δ_mat`, free zero-mean attainment, and `ElasticityTensor3D` instance for `isoElasticityMap` are not formalized.
  - **Theorem 4.1(1):** complex-displacement additivity `W_diss(ω; u_R + i u_I) = W_diss(ω; u_R) + W_diss(ω; u_I)` is not formalized (`thm_law2A_complex_additivity` in `Law2Variational.lean` proves only real bilinear cross-term cancellation given symmetry).
  - **Theorem 5.1(4):** the uniform Korn–Poincaré lower bound `ω_{0,n} ≥ ω_min > 0` and the full 3D weak coupled PDE verification of `(cubeU, cubeTheta)` producing `cubeCharPoly` are not formalized (Lean proves the cube field `x₁`-derivatives and Dirichlet boundary values alongside the exact discriminant and cubic root structure).
  - **Theorem 6.1(1):** the PDE equivalence `Integrable id μ ↔ θ_ad ∈ V_θ^ℝ` and `(1/2) ∫ λ dμ = (1/(2 T₀)) E_primal(θ_ad)` pass through the unformalized Lemma 2.2(2) Kato form-domain identification.
  - **Theorem 7.1(2b–2c):** the 3D rod/ball PDE realization `u(x) = (∫₀^{x₁} ψ₁) e₁` for geometric sharpness is not formalized (Lean proves single-mode low-frequency sharpness `Q_TED⁻¹ / (ω Δ_diss) → 1/λ₊`).
  - **Section 8 (outside Lean scope):** finite-element/finite-volume numerical verification tests and experimental benchmark comparisons are computational and experimental illustrations and are not formalized in Lean; no formalized theorem depends on Section 8.

## Results Summary

| Paper result | Lean declaration(s) | Status | Explicit hypotheses (cited inputs and/or assumed paper PDE steps) |
| --- | --- | --- | --- |
| Lemma 2.2(1) | `lem_schur_material_ceiling` | Direct | None (covers complex symmetric strain fields) |
| Lemma 2.2(3) | `lem_schur_elim` | Direct (operator level) | Eliminates `θ ∈ Dom(T)` directly from `s(θ + B u) + T θ = 0` with no coercivity on `K_iso`, taking kernel projection `P0` and bounded resolvent `R_s` of `s + T` on `(I - P0)H` as hypotheses (constructed in unformalized Lemma 2.2(2)) |
| Lemma 2.2(4) | `lem_schur_coercivity_and_spectral` | Conditional | `CoupledThermoelasticSystem` (cited: Korn, Kato/Rellich–Kondrachov, Spectral Theorem; paper steps: Lemma 2.2(2) broken-`H¹` spectral gap `λ₊ > 0` & kernel, operator-level Lemma 2.2(1)/(3)); complex Lax–Milgram proved directly |
| Theorem 3.1(1) | `thm_law1_ceiling` | Direct (measure level) | Proved directly for any finite positive Borel measure `μ` on `[lamPlus, ∞)` (`0 < lamPlus`, `0 < K0`, `Δ_diss ≤ Δ_mat`); 3D body instantiation uses Lemma 2.2(2)/(4) |
| Theorem 3.1(2a) | `thm_law1_sum_rules_fixed` | Direct (measure level) | Proved directly for any finite positive Borel measure `μ` on `[lamPlus, ∞)` (`0 < lamPlus`, `0 < K0`); 3D body instantiation uses Lemma 2.2(2)/(4) |
| Theorem 3.1(2b) | `thm_law1_sum_rules_coupled` | Conditional | `CoupledThermoelasticSystem` + Levin FDT PSD formula, for nonzero `f ≠ 0` with real-force conjugate symmetry `hreal_symm` and `kB, T₀, F₀ > 0` |
| Theorem 3.1(3) | `thm_law1_invisibility` | Direct (measure level) | Proved directly for any finite positive Borel measure `μ` on `[lamPlus, ∞)` (`0 < lamPlus`, `0 < K0`); 3D body instantiation uses Lemma 2.2(2)/(4) |
| Theorem 3.1(4a) Free & Obstruction | `thm_law1_aniso_free_and_obstruction` | Direct | None |
| Theorem 3.1(4a) Clamped Christoffel | `thm_law1_aniso_clamped_and_cubic` | Conditional | `ClampedFourierData` (paper step: zero-extension + Plancherel Fourier energy identities on `H₀¹(Ω; ℂ³)` in Section 3, proof of Theorem 3.1(4)) for the clamped-mode energy bound; Christoffel PD and strict-gap rank-`≤ 2` iff (for `α ≠ 0`) proved directly |
| Theorem 3.1(4a) Cubic SOS | `thm_law1_cubic_sos` | Direct (algebraic core) | None (`α_L ≠ 0` for strict scalar inequality; identification with Christoffel maximum `Δ_clamped` not formalized) |
| Theorem 3.1(4b) | `thm_law1_isotropic` | Direct (algebraic core) | None (`α_L ≠ 0` for strict inequality; clamped `Δ_diss(u)` bound and free zero-mean attainment not formalized) |
| Theorem 4.1 Young Core | `thm_law2_pointwise_young` | Direct | None |
| Theorem 4.1(1) Law 2A | `thm_law2A` | Conditional | `RealVariationalThermalData` (paper step: Theorem 4.1 Step 1 integrated broken-`H(div)` Green–Young `eq:green_young`) and physical-flux membership & broken divergence identities `hqR_flux`/`hqI_flux`/`hqR_div`/`hqI_div` (paper step: Theorem 4.1 Step 2) |
| Theorem 4.1(2) Law 2B | `thm_law2B` | Conditional | `RealVariationalThermalData` (paper step: Theorem 4.1 Step 1 `eq:green_young` + cited Korn coercivity `hK_pos` on `V_u^{ℝ,⊥}`) and physical-flux membership & broken divergence identities (paper steps: Theorem 4.1 Steps 2–3) |
| Theorem 5.1(1)–(3) | `thm_law3_modes` | Direct (measure level) | Proved directly from `0 < K0`, finite measure `μ` on `[lamPlus, ∞)` (`0 < lamPlus`), `Δ_diss ≤ Δ_mat`, and scalar dispersion equation `heig` (which for a 3D body come from Lemma 2.2(1),(2),(4) and Theorem 5.1(1)) |
| Theorem 5.1(3c) | `thm_law3_free_vs_driven` | Direct | None |
| Theorem 5.1(4) | `thm_law3_delta8_sharpness` | Direct | None |
| Theorem 6.1(1) | `thm_law4_finite_limit_iff` | Direct (measure level) | Proved directly for any finite positive Borel measure `μ` on `[lamPlus, ∞)` (`0 < lamPlus`, `0 < K0`); connecting a 3D body's `W_diss(ω; u)` to `μ` uses Lemma 2.2(2)/(4) |
| Theorem 6.1(2) Coercive & 1D BL | `thm_law4_coercive_and_bl_1d` | Direct | None |
| Theorem 6.1(2) 3D Ideal Contact | `thm_law4_ideal_contact` | Conditional | `TubularBoundaryLayerData` (paper step: Theorem 6.1(2) 3D PDE boundary-layer proof — seminorm triangle inequality `htri`, Step A edge-remainder bound `hedge`, Step B `C^{1,1}`/`W^{1,∞}` interior limit `hint_lim`, and `η → 0⁺` cutoff limit `hcutoff_lim`); cancellation iff proved directly |
| Theorem 6.1(3) | `thm_law4_kapitza` | Direct | None (for nonzero jump `J ≠ 0`) |
| Theorem 7.1(1a) | `thm_law5_matrix_loewner` | Conditional | `CoupledThermoelasticSystem` |
| Theorem 7.1(1b) | `thm_law5_matrix_logdet` | Conditional | `CoupledThermoelasticSystem` given `(S.K0Mat u).PosDef` |
| Theorem 7.1(1c) | `thm_law5_coherence_cancellation` | Conditional | `CoupledThermoelasticSystem` + Levin cross-spectral FDT PSD formula (with real-force hypotheses `hreal_symm`, `hreal_0` and `kB, T₀, F₀ > 0`) |
| Theorem 7.1(2a) | `thm_law5_spectral_gap` | Direct (measure level) | Proved directly for any finite positive Borel measure `μ` on `[lamPlus, ∞)` (`0 < lamPlus`, `0 < K0`); 3D body instantiation uses Lemma 2.2(2)/(4) |
| Theorem 7.1(2b)–(2c) | `thm_law5_isoperimetric` | Conditional | `PayneWeinbergerInput` (Payne–Weinberger 1960; Bebendorf 2003), `FaberKrahnInput` (Faber 1923; Krahn 1925; Henrot 2006), paper's Rayleigh-quotient eigenvalue comparison `D_th * λ₁ ≤ λ₊`, and spectral-measure support `μ (Iio lamPlus) = 0`; standalone `c_ε`-weighted `L²` variance inequality and single-mode sharpness proved directly |

## Explicit Hypotheses: Cited Literature Inputs and Unformalized Paper PDE Steps

No custom `axiom` declarations appear anywhere in this repository. Both cited classical theorems and unformalized 3D Sobolev PDE steps of this paper's own proof are passed explicitly as typed structures or hypotheses, and five concrete non-vacuous witnesses (`unitElasticityTensor`, `singleModeCoupledSystem`, `scalarVariationalThermalData`, `unitCubePayneWeinberger`, `unitBallFaberKrahn`) are compiled in [`ThermoelasticDamping/Witnesses.lean`](ThermoelasticDamping/Witnesses.lean).

### A. Unformalized 3D Sobolev PDE Steps of This Paper (Encoded in Typed Structures / Hypotheses)

1. **`CoupledThermoelasticSystem`** (`ThermoelasticDamping/Defs.lean`; used by `lem_schur_coercivity_and_spectral`, `thm_law1_sum_rules_coupled`, `thm_law5_matrix_loewner`, `thm_law5_matrix_logdet`, `thm_law5_coherence_cancellation`): in addition to the cited literature inputs in B.1 below, this structure encodes the paper's unformalized **Lemma 2.2(2)** (broken-`H¹` norm equivalence of `a_κ` and finite-dimensional kernel characterization on thermally isolated components yielding the spectral gap `λ₊ > 0` and spectral-measure support `[λ₊, ∞)`), operator-level instantiation of Lemma 2.2(1) (`hB_ceiling`), and holomorphic extension across `s = 0` (`hR_limit_zero` from Lemma 2.2(3)). The same Lemma 2.2(2)/(4) step connects a concrete 3D body to the abstract operator/measure inputs of `lem_schur_elim`, `thm_law1_ceiling`, `thm_law1_sum_rules_fixed`, `thm_law1_invisibility`, `thm_law3_modes`, `thm_law4_finite_limit_iff`, and `thm_law5_spectral_gap`.
2. **`ClampedFourierData`** (`ThermoelasticDamping/Defs.lean`; used by `thm_law1_aniso_clamped_and_cubic`): encodes the paper's zero-extension + Plancherel Fourier energy representation of `⟨u, K_iso u⟩` and `‖B u‖²` on `H₀¹(Ω; ℂ³)` (Section 3, proof of Theorem 3.1(4)).
3. **`RealVariationalThermalData` + physical-flux hypotheses** (`ThermoelasticDamping/Defs.lean`; used by `thm_law2A`, `thm_law2B`): encodes the paper's **Theorem 4.1 Step 1** (integrated multi-subdomain broken-`H(div)` Green–Young inequality `eq:green_young` with equality iff `IsGradFlux χ w`, alongside Korn coercivity `hK_pos` on `V_u^{ℝ,⊥}`) and **Theorem 4.1 Steps 2–3** (membership of physical fluxes `q_R, q_I` in `W_q` and their broken divergence identities from the weak heat equation). Because `IsGradFlux` is a relation rather than a total function, trial temperatures range over all of `Vth = V_θ^ℝ` (including `θ_ad ∈ V_θ^ℝ \ D(T_κ)`). The pointwise `3 × 3` symmetric PD and scalar boundary/Kapitza cores of `eq:green_young` are proved directly in `thm_law2_pointwise_young`.
4. **`TubularBoundaryLayerData`** (`ThermoelasticDamping/Defs.lean`; used by `thm_law4_ideal_contact`): encodes the paper's **Theorem 6.1(2)** 3D PDE boundary-layer proof (Hilbert-seminorm triangle inequality `htri`, Step A Minkowski-content edge-remainder bound `hedge`, Step B `C^{1,1}` tubular-neighborhood / `W^{1,∞}` divergence-theorem interior limit `hint_lim`, and `η → 0⁺` cutoff convergence `hcutoff_lim`). The coercive resolvent estimate and exact 1D boundary-layer `t`-integral are proved directly in `thm_law4_coercive_and_bl_1d`, and the `C(u) = 0` cancellation iff is proved directly inside `thm_law4_ideal_contact`.
5. **Rayleigh-quotient eigenvalue comparison `D_th * λ₁ ≤ λ₊`** (in `thm_law5_isoperimetric`): bridges the Neumann/Dirichlet Laplacian gap `λ₁` to the thermal operator gap `λ₊(T_κ)` (Section 7, proof of Theorem 7.1(2)); conjunct 3 proves the standalone `c_ε`-weighted `L²` variance inequality directly.

### B. Cited Literature Inputs

1. **Korn coercivity, Kato/Rellich–Kondrachov compactness, and unbounded self-adjoint Spectral Theorem** (inside `CoupledThermoelasticSystem` and `RealVariationalThermalData.hK_pos`): Korn's inequality on bounded Lipschitz domains (Ciarlet 1988; Nitsche 1981; Duvaut & Lions 1976), Kato's First Representation Theorem & Rellich–Kondrachov compactness (Kato 1995; Adams & Fournier 2003), and the Spectral Theorem resolvent-measure representation (Reed & Simon, Vol. I, Thm. VIII.6; Schmüdgen 2012).
2. **`PayneWeinbergerInput` and `FaberKrahnInput`** (`ThermoelasticDamping/Defs.lean`; used by `thm_law5_isoperimetric`): encode the convex Neumann Payne–Weinberger inequality (Payne & Weinberger 1960, Thm. 1; Bebendorf 2003) and the 3D Dirichlet Faber–Krahn inequality (Faber 1923; Krahn 1925; Henrot 2006, Thm. 3.2.1).
3. **Levin FDT PSD formula** (Levin 1998, *Phys. Rev. D* 57, 659): enters as the explicit PSD definitions `SxTE` and `STE` in `thm_law1_sum_rules_coupled` and `thm_law5_coherence_cancellation`.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a detailed guide to the file structure, proof strategies, and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the line-by-line claim table.

## How to Verify

Install Lean 4 via [`elan`](https://github.com/leanprover/elan) (this project pins Lean `v4.37.1` in `lean-toolchain`), then from inside `lean/` run:

```sh
lake build ThermoelasticDamping RegistrySolution && lake env lean PrintAxioms.lean
```

Expected result: the build exits with code `0` with zero errors and zero `sorry` warnings, and `PrintAxioms.lean` reports only Lean's standard logical foundations for all 26 top-level theorem declarations and the two `_nontrivial` witness theorems in `Witnesses.lean`.

To run the standalone statement-to-solution comparison via Comparator (with `comparator` configured for `comparator.json`):

```sh
lake --no-cache comparator --config=comparator.json
```

Expected final line: `Your solution is okay!`

## Rights

Copyright © Dave Goel 2026–now. All rights reserved. See [../LICENSE](../LICENSE).
