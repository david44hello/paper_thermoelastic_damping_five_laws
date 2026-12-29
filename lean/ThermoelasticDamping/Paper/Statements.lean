-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import ThermoelasticDamping.Proofs.LaxMilgramAndSchur
public import ThermoelasticDamping.Proofs.Law1Core
public import ThermoelasticDamping.Proofs.ContourSumRules
public import ThermoelasticDamping.Proofs.Law2Variational
public import ThermoelasticDamping.Proofs.Law3Modes
public import ThermoelasticDamping.Proofs.Law4HighFreq
public import ThermoelasticDamping.Proofs.Law5MatrixAndGeom

/-!
# Paper Statements for Paper S110 (version 1)

*Five Exact 3D Laws Break Zener's (1937) Thin-Body Barrier in Thermoelastic Damping* (version 1).

One-to-one index of every numbered lemma and main theorem in version 1:
- **Lemma 2.2 (`lem:schur`)**: `lem_schur_material_ceiling`, `lem_schur_elim`,
  `lem_schur_coercivity_and_spectral` (plus `complex_lax_milgram`).
- **Theorem 3.1 (`thm:law1` — Law 1)**: `thm_law1_ceiling`, `thm_law1_sum_rules_fixed`,
  `thm_law1_sum_rules_coupled`, `thm_law1_invisibility`, `thm_law1_aniso_free_and_obstruction`,
  `thm_law1_aniso_clamped_and_cubic`, `thm_law1_isotropic`.
- **Theorem 4.1 (`thm:law2` — Law 2)**: `thm_law2_pointwise_young`, `thm_law2A`, `thm_law2B`.
- **Theorem 5.1 (`thm:law3` — Law 3)**: `thm_law3_modes`, `thm_law3_free_vs_driven`,
  `thm_law3_delta8_sharpness`.
- **Theorem 6.1 (`thm:law4` — Law 4)**: `thm_law4_finite_limit_iff`,
  `thm_law4_coercive_and_bl_1d`, `thm_law4_ideal_contact`, `thm_law4_kapitza`.
- **Theorem 7.1 (`thm:law5` — Law 5)**: `thm_law5_matrix_loewner`, `thm_law5_matrix_logdet`,
  `thm_law5_coherence_cancellation`, `thm_law5_spectral_gap`, `thm_law5_isoperimetric`.

Every declaration uses strictly Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — zero custom axioms.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder Topology
open MeasureTheory Filter

namespace ThermoelasticDamping.Paper

/-! ## Lemma 2.2 (`lem:schur`) -/

/-- **Lemma 2.2(1) (`lem:schur`, pointwise & integrated complex material ceiling, Direct):**
Cauchy–Schwarz in the `ℂ_iso`-inner product gives the universal material coupling ceiling
`‖𝓑 u‖_{L²}² ≤ Δ_mat ⟨u, 𝒦_iso u⟩` for all complex symmetric strain fields (and hence real
symmetric strain fields). -/
theorem lem_schur_material_ceiling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Et : Ω → ElasticityTensor3D)
    (β α : Ω → Matrix (Fin 3) (Fin 3) ℝ)
    (eps : Ω → Matrix (Fin 3) (Fin 3) ℂ)
    (T₀ Δ_mat : ℝ) (c_ε : Ω → ℝ) (hT₀ : 0 < T₀)
    (hc : ∀ x, 0 < c_ε x)
    (hα_symm : ∀ x, (α x).IsSymm) (heps_symm : ∀ x, (eps x).IsSymm)
    (hβα : ∀ x, (Et x).C (α x) = β x)
    (hΔ : ∀ x, pointwiseCoupling T₀ (c_ε x) (β x) (α x) ≤ Δ_mat)
    (hintL : Integrable (fun x =>
      (T₀ / c_ε x) * ‖∑ i : Fin 3, ∑ j : Fin 3, ((β x i j : ℝ) : ℂ) * eps x i j‖ ^ 2) μ)
    (hintR : Integrable (fun x =>
      frobInner ((eps x).map Complex.re) ((Et x).C ((eps x).map Complex.re)) +
      frobInner ((eps x).map Complex.im) ((Et x).C ((eps x).map Complex.im))) μ) :
    ∫ x, (T₀ / c_ε x) * ‖∑ i : Fin 3, ∑ j : Fin 3, ((β x i j : ℝ) : ℂ) * eps x i j‖ ^ 2 ∂μ ≤
      Δ_mat * ∫ x, (frobInner ((eps x).map Complex.re) ((Et x).C ((eps x).map Complex.re)) +
        frobInner ((eps x).map Complex.im) ((Et x).C ((eps x).map Complex.im))) ∂μ :=
  Proofs.lem_schur_part1_integral μ Et β α eps T₀ Δ_mat c_ε hT₀ hc hα_symm heps_symm hβα hΔ
    hintL hintR

/-- **Lemma 2.2(3) (`lem:schur`, exact Schur–Stieltjes elimination, Direct):**
Eliminates `θ ∈ Dom(T)` directly from the coupled operator system
`s² M u + K_iso u - B* θ = f`, `s (θ + B u) + T θ = 0` (for `s ≠ 0`) and at `s = 0` under
conserved entropy `P₀(θ + B u) = 0`, requiring no coercivity hypothesis on `K_iso` (so
mechanically free bodies with rigid motions are included). Hypotheses: `P₀` is idempotent onto
`ker T`, `P₀ ∘ T = 0`, and `R_s` is the two-sided inverse of `s + T` on `(I - P₀) H`. -/
theorem lem_schur_elim {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M K_iso : Vu →L[ℂ] Vu) (B : Vu →L[ℂ] H)
    (P0 : H →L[ℂ] H) (hP0_idem : ∀ x, P0 (P0 x) = P0 x)
    (Dom : Submodule ℂ H) (T : Dom →ₗ[ℂ] H)
    (hP0_mem : ∀ x, P0 x ∈ Dom)
    (hT_P0 : ∀ x, T ⟨P0 x, hP0_mem x⟩ = 0)
    (hker_T : ∀ x : Dom, T x = 0 → P0 x = x)
    (hP0_T : ∀ x : Dom, P0 (T x) = 0)
    (s : ℂ) (hs : s ≠ 0) (R_s : H →L[ℂ] H)
    (hR_mem : ∀ y, R_s y ∈ Dom)
    (hR_P0 : ∀ y, R_s (P0 y) = 0)
    (hR_right : ∀ y, s • R_s y + T ⟨R_s y, hR_mem y⟩ = y - P0 y)
    (hR_left : ∀ x : Dom, P0 x = 0 → R_s (s • (x : H) + T x) = x)
    (u f : Vu) (θ : Dom) :
    let K0plus : Vu →L[ℂ] Vu := K_iso + B.adjoint.comp (P0.comp B)
    let Leff_s : Vu →L[ℂ] Vu := K0plus + s • B.adjoint.comp (R_s.comp B)
    (((s ^ 2 • M u + K_iso u - B.adjoint (θ : H) = f) ∧
        s • ((θ : H) + B u) + T θ = 0) ↔
      ((θ : H) = -P0 (B u) - s • R_s (B u) ∧
        s ^ 2 • M u + Leff_s u = f)) ∧
    (((K_iso u - B.adjoint (θ : H) = f) ∧
        T θ = 0 ∧ P0 ((θ : H) + B u) = 0) ↔
      ((θ : H) = -P0 (B u) ∧ K0plus u = f)) :=
  Proofs.lem_schur_part3_elim M K_iso B P0 hP0_idem Dom T hP0_mem hT_P0 hker_T hP0_T
    s hs R_s hR_mem hR_P0 hR_right hR_left u f θ

/-- **Lemma 2.2(4) (`lem:schur`, three-region coercivity, invertibility & spectral measure;
Conditional on `CoupledThermoelasticSystem`):**
`ℒ_eff(s)` is boundedly invertible on `ℂ \ (-∞, -λ₊/(1 + Δ_mat)]` (proved via internal
complex Lax–Milgram) and admits the exact Stieltjes spectral-measure representation.
Assumes `CoupledThermoelasticSystem` (which encodes Korn coercivity, the unbounded self-adjoint
Spectral Theorem resolvent measure, and the paper's Lemma 2.2(2) broken-`H¹` spectral gap
`λ₊ > 0` and Lemma 2.2(1)/(3) operator properties). -/
theorem lem_schur_coercivity_and_spectral {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (s : ℂ)
    (hs : s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) (u : Vu) :
    Function.Bijective (S.Leff s) ∧
      (0 ≤ s.re → S.c0 * ‖u‖ ^ 2 ≤ (inner ℂ u (S.Leff s u)).re) ∧
      (s.im ≠ 0 →
        S.c0 * ‖u‖ ^ 2 ≤ (((1 : ℂ) + Complex.I * (s.re / s.im)) * inner ℂ u (S.Leff s u)).re) ∧
      (s.im = 0 → s.re < 0 →
        (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * S.c0 * ‖u‖ ^ 2 ≤
          (inner ℂ u (S.Leff s u)).re) ∧
      inner ℂ u (S.Leff s u) =
        stieltjesEff (inner ℂ u (S.K0plus u)).re (S.modeMeas u) s ∧
      ((S.modeMeas u) Set.univ).toReal =
        (inner ℂ u (S.Kad u - S.K0plus u)).re := by
  have h1 := Proofs.lem_schur_part4_coercivity S s hs
  have hs' : s.im ≠ 0 ∨ -S.lamPlus < s.re := by
    rcases hs with h | h
    · exact Or.inl h
    · right
      have h1d : (1 : ℝ) ≤ 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
      have hdiv : S.lamPlus / (1 + S.Δ_mat) ≤ S.lamPlus :=
        div_le_self S.hlam_pos.le h1d
      linarith
  have h2 := Proofs.lem_schur_part4_spectral S s hs' u
  exact ⟨h1.1, fun hr => h1.2.1 hr u, fun hi => h1.2.2.1 hi u,
    fun hi hr => h1.2.2.2 hi hr u, h2.1, h2.2⟩

/-! ## Theorem 3.1 (`thm:law1` — Law 1) -/

/-- **Theorem 3.1(1) (`thm:law1`, universal finite-coupling ceiling & equality iff; Direct on
spectral measures):**
For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`),
`Q_TED⁻¹(ω) ≤ Δ_diss / (2√(1+Δ_diss)) ≤ Δ_mat / (2√(1+Δ_mat))` with exact single-eigenmode
equality characterization. (Instantiating `μ` and `0 < lamPlus` for a 3D body uses Lemma 2.2(2)/(4).) -/
theorem thm_law1_ceiling (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 Δ_mat ω : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0) (hω : 0 < ω)
    (hsupp : μ (Set.Iio lamPlus) = 0) (hΔ_le : relaxStrength K0 μ ≤ Δ_mat) :
    lossModulus μ ω ≤ peakCeiling Δ_mat * storageModulus K0 μ ω ∧
    lossTangent K0 μ ω ≤ peakCeiling (relaxStrength K0 μ) ∧
    peakCeiling (relaxStrength K0 μ) ≤ peakCeiling Δ_mat ∧
    (lossTangent K0 μ ω = peakCeiling (relaxStrength K0 μ) ↔
      μ = 0 ∨ μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + relaxStrength K0 μ)} = 0) ∧
    (lossTangent K0 μ ω = peakCeiling Δ_mat ↔
      (μ = 0 ∧ Δ_mat = 0) ∨
        (relaxStrength K0 μ = Δ_mat ∧
          μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + Δ_mat)} = 0)) :=
  Proofs.thm_law1_part1_ceiling μ lamPlus K0 Δ_mat ω hlam hK0 hω hsupp hΔ_le

/-- **Theorem 3.1(2a) (`thm:law1`, fixed-displacement logarithmic & linear sum rules; Direct on
spectral measures):**
For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`),
`(2/π) ∫_{ω > 0} arctan(Q_TED⁻¹(ω))/ω dω = log(1 + Δ_diss)` and
`(2/π) ∫_{ω > 0} K''(ω)/ω dω = μ(univ)`. (Instantiating `μ` for a 3D body uses Lemma 2.2(2)/(4).) -/
theorem thm_law1_sum_rules_fixed (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    IntegrableOn (fun ω : ℝ => Real.arctan (lossTangent K0 μ ω) / ω) (Set.Ioi 0) ∧
    (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), Real.arctan (lossTangent K0 μ ω) / ω =
      Real.log (1 + relaxStrength K0 μ) ∧
    IntegrableOn (fun ω : ℝ => lossModulus μ ω / ω) (Set.Ioi 0) ∧
    (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), lossModulus μ ω / ω = (μ Set.univ).toReal := by
  have h1 := Proofs.thm_law1_part2a_log μ lamPlus K0 hlam hK0 hsupp
  have h2 := Proofs.thm_law1_part2a_linear μ lamPlus hlam hsupp
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **Theorem 3.1(2b) (`thm:law1`, fully coupled compliance & Levin mirror-variance sum rules;
Conditional on `CoupledThermoelasticSystem` and Levin FDT PSD formula):**
Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem
resolvent measure, and Lemma 2.2(2) spectral gap `λ₊ > 0` / Lemma 2.2(1),(3) operator properties)
and takes the Levin FDT PSD expression for `SxTE`. Proves the compliance log-phase sum rule and
conductivity/Kapitza-invariant total mirror variance `∫_0^∞ S_x^{TE}(f) df = (k_B T₀ / F₀²) (J₀ - J_ad)`. -/
theorem thm_law1_sum_rules_coupled {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (f : Vu) (hf : f ≠ 0)
    (u_of : ℂ → Vu)
    (hu_sol : ∀ s : ℂ, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      S.Leff s (u_of s) = f)
    (u_ad : Vu) (hu_ad : S.Kad u_ad = f)
    (hreal_symm : ∀ s : ℂ, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      inner ℂ f (u_of (star s)) = star (inner ℂ f (u_of s)))
    (kB T₀ F₀ : ℝ) (hkB : 0 < kB) (hT₀ : 0 < T₀) (hF₀ : 0 < F₀) :
    let J : ℂ → ℂ := fun s => inner ℂ f (u_of s)
    let J0 : ℝ := (J 0).re
    let Jad : ℝ := (inner ℂ f u_ad).re
    let δf : ℝ → ℝ := fun ω => -Complex.arg (J (Complex.I * (ω : ℂ)))
    let SxTE : ℝ → ℝ := fun f_hz =>
      (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) * (-(J (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ))).im)
    (0 < Jad ∧ Jad ≤ J0) ∧
    (∀ ω > 0, 0 ≤ δf ω ∧ δf ω < Real.pi / 2) ∧
    (IntegrableOn (fun ω : ℝ => δf ω / ω) (Set.Ioi 0) ∧
      (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), δf ω / ω = Real.log (J0 / Jad)) ∧
    (IntegrableOn SxTE (Set.Ioi 0) ∧
      ∫ f_hz in Set.Ioi (0 : ℝ), SxTE f_hz = (kB * T₀ / F₀ ^ 2) * (J0 - Jad)) :=
  Proofs.thm_law1_part2b_compliance_and_variance S f hf u_of hu_sol u_ad hu_ad hreal_symm
    kB T₀ F₀ hkB hT₀ hF₀

/-- **Theorem 3.1(3) (`thm:law1`, zero-TED invisibility iff; Direct on spectral measures):**
For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`),
`Q_TED⁻¹(ω) = 0` at some `ω > 0` iff for all `ω > 0` iff `μ = 0`. (Instantiating `μ` for a 3D
body uses Lemma 2.2(2)/(4).) -/
theorem thm_law1_invisibility (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    ((∃ ω > 0, lossTangent K0 μ ω = 0) ↔ (∀ ω > 0, lossTangent K0 μ ω = 0)) ∧
    ((∀ ω > 0, lossTangent K0 μ ω = 0) ↔ μ = 0) :=
  Proofs.thm_law1_part3_invisibility μ lamPlus K0 hlam hK0 hsupp

/-- **Theorem 3.1(4a) (`thm:law1`, free 21-constant quadratic attainment & 8-octant obstruction,
UNCONDITIONAL):** -/
theorem thm_law1_aniso_free_and_obstruction :
    (∀ (α : Matrix (Fin 3) (Fin 3) ℝ), α.IsSymm → ∀ x : Fin 3 → ℝ,
      symGrad (uAniso α) x = x 0 • α) ∧
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j : Fin 3, (if i = j then Matrix.trace H else 0) - H i j = 0) → H = 0) ∧
    (∀ (a : ℝ) (b : Fin 3 → ℝ),
      (∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
        a + (1 / 2) * vecDot s b = 0) → a = 0 ∧ b = 0) :=
  ⟨Proofs.thm_law1_part4a_uAniso, Proofs.thm_law1_part4a_eightOctant.1,
   Proofs.thm_law1_part4a_eightOctant.2⟩

/-- **Theorem 3.1(4a) (`thm:law1`, clamped Christoffel ceiling & strict-gap rank-≤2 iff;
Conditional on `ClampedFourierData` for the clamped-mode energy bound):**
Proves Christoffel positive definiteness, `Δ_clamped ≤ Δ_mat`, and exact strict-gap rank-`≤ 2`
iff (`det α ≠ 0 → Δ_clamped < Δ_mat`) directly; the clamped-mode energy inequality assumes
`ClampedFourierData` (encoding the paper's zero-extension + Plancherel Fourier energy derivation
on `H₀¹(Ω; ℂ³)` in Section 3, proof of Theorem 3.1(4)). -/
theorem thm_law1_aniso_clamped_and_cubic (E : ElasticityTensor3D)
    (β α : Matrix (Fin 3) (Fin 3) ℝ) (hα_symm : α.IsSymm) (hβα : E.C α = β)
    (T₀ c_ε : ℝ) (hT₀ : 0 < T₀) (hc : 0 < c_ε) :
    let Δ_mat := pointwiseCoupling T₀ c_ε β α
    let q : (Fin 3 → ℝ) → ℝ := fun k =>
      vecDot (β.mulVec k) ((christoffel E k)⁻¹.mulVec (β.mulVec k))
    let Δ_clamped := (T₀ / c_ε) * sSup (q '' {k : Fin 3 → ℝ | vecNormSq k = 1})
    (∀ k : Fin 3 → ℝ, k ≠ 0 → (christoffel E k).IsSymm ∧
      ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < vecDot v ((christoffel E k).mulVec v)) ∧
    (Δ_clamped ≤ Δ_mat) ∧
    (∀ F : ClampedFourierData E β T₀ c_ε,
      (F.B_norm_sq - F.P0B_norm_sq) / (F.K_iso_val + F.P0B_norm_sq) ≤ Δ_clamped) ∧
    (α ≠ 0 →
      (Δ_clamped < Δ_mat ↔ ¬ ∃ (v k : Fin 3 → ℝ), vecNormSq k = 1 ∧ α = symOuter v k)) ∧
    (α.det ≠ 0 → Δ_clamped < Δ_mat) :=
  Proofs.thm_law1_part4a_christoffel E β α hα_symm hβα T₀ c_ε hT₀ hc

/-- **Theorem 3.1(4a) (`thm:law1`, cubic crystal SOS identity & clamped ceiling, UNCONDITIONAL):** -/
theorem thm_law1_cubic_sos (C11 C12 C44 α_L T₀ c_ε : ℝ)
    (h1 : |C12| < C11) (h2 : 0 < C11 + 2 * C12) (h3 : 0 < C44)
    (hA : C11 - C12 ≤ 2 * C44) (hT₀ : 0 < T₀) (hc : 0 < c_ε) :
    (∀ (v k : Fin 3 → ℝ), vecNormSq k = 1 →
      frobInner (symOuter v k) (cubicElasticityMap C11 C12 C44 (symOuter v k)) -
          C11 * (vecDot v k) ^ 2 =
        ((C11 - C12) / 2) * (vecNormSq v - (vecDot v k) ^ 2) +
        ((2 * C44 - (C11 - C12)) / 2) *
          ((v 0 * k 1 + v 1 * k 0) ^ 2 + (v 0 * k 2 + v 2 * k 0) ^ 2 +
            (v 1 * k 2 + v 2 * k 1) ^ 2)) ∧
    (∀ (v k : Fin 3 → ℝ), vecNormSq k = 1 →
      C11 * (vecDot v k) ^ 2 ≤
        frobInner (symOuter v k) (cubicElasticityMap C11 C12 C44 (symOuter v k))) ∧
    (α_L ≠ 0 →
      (C11 + 2 * C12) ^ 2 * α_L ^ 2 * T₀ / (c_ε * C11) <
        3 * (C11 + 2 * C12) * α_L ^ 2 * T₀ / c_ε) :=
  Proofs.thm_law1_part4a_cubic C11 C12 C44 α_L T₀ c_ε h1 h2 h3 hA hT₀ hc

/-- **Theorem 3.1(4b) (`thm:law1`, homogeneous isotropic corollary, UNCONDITIONAL):** -/
theorem thm_law1_isotropic (E ν α_L T₀ c_ε : ℝ)
    (hE : 0 < E) (hν_lo : -1 < ν) (hν_hi : ν < 1 / 2) (hT₀ : 0 < T₀) (hc : 0 < c_ε) :
    let β := isoElasticityMap E ν (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let Δ_mat := pointwiseCoupling T₀ c_ε β (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let Δ_E := zenerDeltaE E α_L T₀ c_ε
    Δ_mat = (3 / (1 - 2 * ν)) * Δ_E ∧
    (∀ x : Fin 3 → ℝ, symGrad uConf x = x 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    ((1 + ν) / ((1 - ν) * (1 - 2 * ν)) * Δ_E = (1 + ν) / (3 * (1 - ν)) * Δ_mat) ∧
    (α_L ≠ 0 → (1 + ν) / (3 * (1 - ν)) * Δ_mat < Δ_mat) :=
  Proofs.thm_law1_part4b_isotropic E ν α_L T₀ c_ε hE hν_lo hν_hi hT₀ hc

/-! ## Theorem 4.1 (`thm:law2` — Law 2A & Law 2B) -/

/-- **Theorem 4.1 (`thm:law2`, pointwise Young core for `eq:green_young`, UNCONDITIONAL):** -/
theorem thm_law2_pointwise_young (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hK_symm : K.IsSymm) (hK_pos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < vecDot v (K.mulVec v))
    (G : ℝ) (hG : 0 < G) :
    (∀ a b : Fin 3 → ℝ,
      vecDot a b ≤ (1 / 2) * vecDot a (K.mulVec a) + (1 / 2) * vecDot b (K⁻¹.mulVec b) ∧
      ((1 / 2) * vecDot a (K.mulVec a) + (1 / 2) * vecDot b (K⁻¹.mulVec b) = vecDot a b ↔
        b = K.mulVec a)) ∧
    (∀ x y : ℝ,
      -(x * y) ≤ (1 / 2) * G * x ^ 2 + (1 / 2) * G⁻¹ * y ^ 2 ∧
      ((1 / 2) * G * x ^ 2 + (1 / 2) * G⁻¹ * y ^ 2 = -(x * y) ↔ y = -(G * x))) :=
  Proofs.pointwise_young_core K hK_symm hK_pos G hG

/-- **Theorem 4.1(1) (`thm:law2`, Law 2A — Fixed-displacement zero-duality-gap minimax & uniqueness;
Conditional on `RealVariationalThermalData` and physical-flux membership in `W_q`):**
Assumes `RealVariationalThermalData` (encoding the integrated broken-divergence Green–Young
inequality `eq:green_young` proved in Theorem 4.1 Step 1) and the physical fluxes `q_R, q_I ∈ W_q`
satisfying `IsGradFlux (-θ_R) q_R`, `IsGradFlux (-θ_I) q_I`, and the broken divergence identities
(proved in Theorem 4.1 Step 2 from the weak heat equation). Because `IsGradFlux` is a relation,
trial fields `ψ, φ` range over the full broken-`H¹` space `Vth = V_θ^ℝ`. -/
theorem thm_law2A {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2)
    (ω : ℝ) (hω : 0 < ω) (s_u : L2) (θ_R θ_I : Vth) (q_R q_I : Wq)
    (hqR_flux : D.IsGradFlux (-θ_R) q_R)
    (hqI_flux : D.IsGradFlux (-θ_I) q_I)
    (hqR_div : D.div_b q_R = ω • D.emb θ_I)
    (hqI_div : D.div_b q_I = -(ω • (D.emb θ_R + s_u))) :
    let W_star := (1 / 2) * D.E_primal θ_R θ_R + (1 / 2) * D.E_primal θ_I θ_I
    (D.div_b q_I = ω • (D.emb (-θ_R) - s_u)) ∧
    (D.div_b q_R = -(ω • D.emb (-θ_I))) ∧
    (law2Upper D (-θ_R) q_I = W_star) ∧
    (law2ALower D ω s_u (-θ_I) q_R = W_star) ∧
    (∀ (ψ : Vth) (q : Wq), D.div_b q = ω • (D.emb ψ - s_u) → W_star ≤ law2Upper D ψ q) ∧
    (∀ (φ : Vth) (p : Wq), D.div_b p = -(ω • D.emb φ) → law2ALower D ω s_u φ p ≤ W_star) ∧
    (∀ (ψ : Vth) (q : Wq), D.div_b q = ω • (D.emb ψ - s_u) →
      law2Upper D ψ q = W_star → ψ = -θ_R ∧ q = q_I) ∧
    (∀ (φ : Vth) (p : Wq), D.div_b p = -(ω • D.emb φ) →
      law2ALower D ω s_u φ p = W_star → φ = -θ_I ∧ p = q_R) :=
  Proofs.thm_law2A_fixed_displacement D ω hω s_u θ_R θ_I q_R q_I hqR_flux hqI_flux hqR_div hqI_div

/-- **Theorem 4.1(2) (`thm:law2`, Law 2B — Fully coupled force-driven zero-duality-gap minimax,
uniqueness & all-frequency adiabatic ceiling; Conditional on `RealVariationalThermalData` and
physical-flux membership in `W_q`):**
Assumes `RealVariationalThermalData` (encoding eq. `(4.1)` proved in Theorem 4.1 Step 1 and Korn
coercivity `hK_pos` on `V_u^{ℝ,⊥}`) together with the physical fluxes `q_R, q_I ∈ W_q` satisfying
`IsGradFlux` and the broken divergence identities (Theorem 4.1 Steps 2–3). Trial temperatures
`ψ, φ` and `θ_ad` range over all of `Vth = V_θ^ℝ`. -/
theorem thm_law2B {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2)
    (ω : ℝ) (hω : 0 < ω) (f : Vu →L[ℝ] ℝ)
    (u_R u_I : Vu) (θ_R θ_I : Vth) (q_R q_I : Wq)
    (hmech_R : ∀ v : Vu, D.K_iso u_R v - inner ℝ (D.B_op v) (D.emb θ_R) = f v)
    (hmech_I : ∀ v : Vu, D.K_iso u_I v - inner ℝ (D.B_op v) (D.emb θ_I) = 0)
    (hqR_flux : D.IsGradFlux (-θ_R) q_R)
    (hqI_flux : D.IsGradFlux (-θ_I) q_I)
    (hqR_div : D.div_b q_R = ω • (D.emb θ_I + D.T₀ • D.B_op u_I))
    (hqI_div : D.div_b q_I = -(ω • (D.emb θ_R + D.T₀ • D.B_op u_R))) :
    let W_full := (1 / 2) * D.E_primal θ_R θ_R + (1 / 2) * D.E_primal θ_I θ_I
    (W_full = (1 / 2) * ω * D.T₀ * f (-u_I)) ∧
    (law2Upper D (-θ_R) q_I = W_full) ∧
    (law2BLower D ω f (-u_I) (-θ_I) q_R = W_full) ∧
    (∀ (u₁ : Vu) (ψ : Vth) (q : Wq),
      (∀ v : Vu, D.K_iso u₁ v + inner ℝ (D.B_op v) (D.emb ψ) = f v) →
      D.div_b q = ω • (D.emb ψ - D.T₀ • D.B_op u₁) →
      W_full ≤ law2Upper D ψ q) ∧
    (∀ (u₂ : Vu) (φ : Vth) (p : Wq),
      (∀ v : Vu, D.K_iso u₂ v - inner ℝ (D.B_op v) (D.emb φ) = 0) →
      D.div_b p = -(ω • (D.emb φ + D.T₀ • D.B_op u₂)) →
      law2BLower D ω f u₂ φ p ≤ W_full) ∧
    (∀ (u₁ : Vu) (ψ : Vth) (q : Wq),
      (∀ v : Vu, D.K_iso u₁ v + inner ℝ (D.B_op v) (D.emb ψ) = f v) →
      D.div_b q = ω • (D.emb ψ - D.T₀ • D.B_op u₁) →
      law2Upper D ψ q = W_full → u₁ = u_R ∧ ψ = -θ_R ∧ q = q_I) ∧
    (∀ (u₂ : Vu) (φ : Vth) (p : Wq),
      (∀ v : Vu, D.K_iso u₂ v - inner ℝ (D.B_op v) (D.emb φ) = 0) →
      D.div_b p = -(ω • (D.emb φ + D.T₀ • D.B_op u₂)) →
      law2BLower D ω f u₂ φ p = W_full → u₂ = -u_I ∧ φ = -θ_I ∧ p = q_R) ∧
    (∀ (u_ad : Vu) (θ_ad : Vth),
      (∀ v : Vu, D.K_iso u_ad v - inner ℝ (D.B_op v) (D.emb θ_ad) = f v) →
      D.emb θ_ad = -(D.T₀ • D.B_op u_ad) →
      W_full ≤ (1 / 2) * D.E_primal θ_ad θ_ad) :=
  Proofs.thm_law2B_fully_coupled D ω hω f u_R u_I θ_R θ_I q_R q_I hmech_R hmech_I
    hqR_flux hqI_flux hqR_div hqI_div

/-! ## Theorem 5.1 (`thm:law3` — Law 3) -/

/-- **Theorem 5.1(1)–(3) (`thm:law3`, passivity, semicircle enclosure & ceilings; Direct on
spectral-measure dispersion equation):**
Assumes `0 < K0`, a finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`),
`relaxStrength K0 μ ≤ Δ_mat`, and the scalar dispersion equation `heig` (which for a 3D body are
derived from the coupled operator pencil via Lemma 2.2(1),(2),(4) and Theorem 5.1(1)). -/
theorem thm_law3_modes (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus ω₀ γ ω_r K0 Δ_mat : ℝ)
    (hlam : 0 < lamPlus) (hω₀_nn : 0 ≤ ω₀) (hωr_pos : 0 < ω_r)
    (hK0_pos : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0)
    (hΔ_le : relaxStrength K0 μ ≤ Δ_mat)
    (heig : let s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
      s ^ 2 + ((ω₀ ^ 2 : ℝ) : ℂ) * (1 + ((1 / K0 : ℝ) : ℂ) * ∫ lam, s / (s + (lam : ℂ)) ∂μ) = 0) :
    let s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
    let Δ := relaxStrength K0 μ
    (0 < ω₀ ∧ 0 ≤ γ ∧ (γ = 0 ↔ Δ = 0) ∧ (Δ = 0 → ω_r = ω₀)) ∧
    (4 * γ ^ 2 * ω₀ ^ 2 ≤ (‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2)) ∧
    (4 * γ ^ 2 * ω₀ ^ 2 = (‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2) ↔
      μ = 0 ∨ ∃ lamStar : ℝ, lamPlus ≤ lamStar ∧ μ {lam : ℝ | lam ≠ lamStar} = 0) ∧
    (ω₀ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ (1 + Δ) * ω₀ ^ 2 ∧ (1 + Δ) * ω₀ ^ 2 ≤ (1 + Δ_mat) * ω₀ ^ 2) ∧
    (γ ≤ (1 / 4) * Δ * ω₀ ∧ (1 / 4) * Δ * ω₀ ≤ (1 / 4) * Δ_mat * ω₀) ∧
    (2 * γ / ‖s‖ ≤ Real.sqrt (1 + Δ) - 1 ∧ Real.sqrt (1 + Δ) - 1 ≤ Real.sqrt (1 + Δ_mat) - 1) ∧
    (Δ < 8 → 2 * γ / ω_r ≤ eigQCeiling Δ) ∧
    (Δ_mat < 8 → 2 * γ / ω_r ≤ eigQCeiling Δ_mat) :=
  Proofs.thm_law3_oscillatory_enclosure μ lamPlus ω₀ γ ω_r K0 Δ_mat hlam hω₀_nn hωr_pos hK0_pos
    hsupp hΔ_le heig

/-- **Theorem 5.1(3c) (`thm:law3`, strict free-vs-driven `Q⁻¹` separation, UNCONDITIONAL):** -/
theorem thm_law3_free_vs_driven (Δ : ℝ) (h0 : 0 < Δ) (h8 : Δ < 8) :
    peakCeiling Δ < eigQCeiling Δ :=
  Proofs.thm_law3_free_vs_driven_separation Δ h0 h8

/-- **Theorem 5.1(4) (`thm:law3`, universal 3D `Δ = 8` threshold & 3D cube sharpness,
UNCONDITIONAL):** -/
theorem thm_law3_delta8_sharpness :
    (∀ Δ_mat : ℝ, 0 ≤ Δ_mat → Δ_mat < 8 → (1 / 2) * (Real.sqrt (1 + Δ_mat) - 1) < 1) ∧
    (∀ (ω₀ Δ lam : ℝ), ω₀ ≠ 0 →
      monicCubicDisc lam ((1 + Δ) * ω₀ ^ 2) (lam * ω₀ ^ 2) =
        ω₀ ^ 6 * (-4 * (lam / ω₀) ^ 4 + (Δ ^ 2 + 20 * Δ - 8) * (lam / ω₀) ^ 2 -
          4 * (1 + Δ) ^ 3)) ∧
    (∀ (ω₀ Δ lam : ℝ), 0 < ω₀ → 0 ≤ Δ → Δ < 8 → 0 < lam →
      monicCubicDisc lam ((1 + Δ) * ω₀ ^ 2) (lam * ω₀ ^ 2) < 0) ∧
    (∀ (ω₀ s : ℝ), 0 < ω₀ →
      cubeCharPoly ω₀ 8 (3 * Real.sqrt 3 * ω₀) s = (s + Real.sqrt 3 * ω₀) ^ 3) ∧
    (∀ (ω₀ Δ : ℝ), 0 < ω₀ → 8 < Δ →
      let lamStar := ω₀ * Real.sqrt ((Δ ^ 2 + 20 * Δ - 8) / 8)
      0 < lamStar ∧
      monicCubicDisc lamStar ((1 + Δ) * ω₀ ^ 2) (lamStar * ω₀ ^ 2) =
        (1 / 16) * ω₀ ^ 6 * Δ * (Δ - 8) ^ 3 ∧
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < 0 ∧
        cubeCharPoly ω₀ Δ lamStar r₁ = 0 ∧
        cubeCharPoly ω₀ Δ lamStar r₂ = 0 ∧
        cubeCharPoly ω₀ Δ lamStar r₃ = 0) ∧
    (∀ (U Θ : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun t => cubeU U (Function.update x 0 t) 0) (-U * Real.sin (x 0)) (x 0) ∧
      HasDerivAt (fun t => cubeTheta Θ (Function.update x 0 t)) (Θ * Real.cos (x 0)) (x 0) ∧
      cubeTheta Θ (Function.update x 0 0) = 0 ∧
      cubeTheta Θ (Function.update x 0 Real.pi) = 0) :=
  Proofs.thm_law3_part4_delta8_threshold

/-! ## Theorem 6.1 (`thm:law4` — Law 4) -/

/-- **Theorem 6.1(1) (`thm:law4`, exact iff finite-limit regularization; Direct on spectral
measures):**
For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`) and `0 < K0`,
proves monotonicity, finite-limit iff `Integrable id μ`, `O(ω⁻¹)` loss-tangent tail, and `O(f⁻²)`
fixed-field PSD bound. (Connecting a 3D body's `W_diss(ω; u)` to `μ` uses Lemma 2.2(2)/(4).) -/
theorem thm_law4_finite_limit_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    MonotoneOn (dissipatedPower μ) (Set.Ioi 0) ∧
    ((∃ M : ℝ, ∀ ω > 0, dissipatedPower μ ω ≤ M) ↔ Integrable (fun lam : ℝ => lam) μ) ∧
    (Integrable (fun lam : ℝ => lam) μ →
      Tendsto (dissipatedPower μ) atTop (nhds ((1 / 2) * ∫ lam, lam ∂μ))) ∧
    (Integrable (fun lam : ℝ => lam) μ → 0 < ∫ lam, lam ∂μ →
      let W_inf := (1 / 2) * ∫ lam, lam ∂μ
      let U_ad := (K0 + (μ Set.univ).toReal) / 2
      Tendsto (fun ω : ℝ => lossTangent K0 μ ω / (W_inf / (ω * U_ad))) atTop (nhds 1) ∧
      ∀ (kB T₀ F₀ : ℝ), 0 < kB → 0 < T₀ → 0 < F₀ → ∀ f > 0,
        (2 * kB * T₀ / (Real.pi ^ 2 * f ^ 2 * F₀ ^ 2)) * dissipatedPower μ (2 * Real.pi * f) ≤
          (2 * kB * T₀ * W_inf / (Real.pi ^ 2 * F₀ ^ 2)) * f⁻¹ ^ 2) :=
  Proofs.thm_law4_part1_monotone_iff μ lamPlus K0 hlam hK0 hsupp

/-- **Theorem 6.1(2) (`thm:law4`, coercive resolvent estimate & 1D boundary-layer core,
UNCONDITIONAL):** -/
theorem thm_law4_coercive_and_bl_1d :
    (∀ (Ep Cn : ℝ), 0 ≤ Ep → 0 ≤ Cn → ∀ (ell : ℝ), 0 < ell →
      let z : ℂ := ((ell ^ 2 * Ep : ℝ) : ℂ) + Complex.I * (Cn : ℂ)
      (((1 : ℂ) - Complex.I) * z).re = ell ^ 2 * Ep + Cn ∧
      ell ^ 2 * Ep + Cn ≤ Real.sqrt 2 * ‖z‖) ∧
    (∀ (e1 e2 J : ℝ), 0 < e1 → 0 < e2 →
      let A1 := -(e2 / (e1 + e2)) * J
      let A2 := (e1 / (e1 + e2)) * J
      A1 - A2 = -J ∧ e1 * A1 + e2 * A2 = 0 ∧
        e1 * A1 ^ 2 + e2 * A2 ^ 2 = seriesEffusivity e1 e2 * J ^ 2) ∧
    (∀ (κ c_ε A ell : ℝ), 0 < κ → 0 < c_ε → 0 < ell →
      let α := Real.sqrt (c_ε / (2 * κ))
      let e := Real.sqrt (κ * c_ε)
      ell * ∫ t in Set.Ioi (0 : ℝ), κ * ‖deriv (blProfile A α ell) t‖ ^ 2 =
        (1 / Real.sqrt 2) * e * A ^ 2) :=
  Proofs.thm_law4_part2_coercive_and_1d

/-- **Theorem 6.1(2) (`thm:law4`, 3D ideal-contact `ω^{+1/2}` effusivity law & cancellation iff;
Conditional on `TubularBoundaryLayerData`):**
Assumes `TubularBoundaryLayerData`, which encodes the paper's 3D PDE boundary-layer proof of
Theorem 6.1(2) (Hilbert-seminorm triangle inequality `htri`, Step A edge-remainder bound `hedge`,
Step B interior `C^{1,1}`/`W^{1,∞}` boundary-layer limit `hint_lim`, and `η → 0⁺` cutoff
convergence `hcutoff_lim`); deduces `lim_{ω→∞} ω^{-1/2} W_diss(ω) = C(u)` and proves the exact
a.e. cancellation iff directly. -/
theorem thm_law4_ideal_contact {Γint ΓD : Type*}
    [MeasurableSpace Γint] [MeasurableSpace ΓD]
    (μint : Measure Γint) (μD : Measure ΓD)
    (T₀ : ℝ) (hT₀ : 0 < T₀)
    (e1 e2 jumpInt : Γint → ℝ) (ePerp valD : ΓD → ℝ)
    (he1 : ∀ y, 0 < e1 y) (he2 : ∀ y, 0 < e2 y) (heP : ∀ y, 0 < ePerp y)
    (hint1 : Integrable (fun y => seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2) μint)
    (hint2 : Integrable (fun y => ePerp y * (valD y) ^ 2) μD)
    (W_diss : ℝ → ℝ)
    (hBL : TubularBoundaryLayerData μint μD T₀ e1 e2 jumpInt ePerp valD W_diss) :
    let C_u := idealContactCoeff μint μD T₀ e1 e2 jumpInt ePerp valD
    Tendsto (fun ω : ℝ => ω ^ (-(1 / 2 : ℝ)) * W_diss ω) atTop (nhds C_u) ∧
    (C_u = 0 ↔ (jumpInt =ᵐ[μint] 0) ∧ (valD =ᵐ[μD] 0)) :=
  Proofs.thm_law4_part2_ideal_contact μint μD T₀ hT₀ e1 e2 jumpInt ePerp valD he1 he2 heP
    hint1 hint2 W_diss hBL

/-- **Theorem 6.1(3) (`thm:law4`, planar semi-infinite Kapitza crossover & strict suppression,
UNCONDITIONAL):** -/
theorem thm_law4_kapitza (T₀ e1 e2 J ω : ℝ)
    (hT₀ : 0 < T₀) (he1 : 0 < e1) (he2 : 0 < e2) (hJ : J ≠ 0) (hω : 0 < ω) :
    let a := blParamA e1 e2 ω
    (∀ R_K ≥ 0, HasDerivAt (wBlKapitza T₀ e1 e2 J ω)
      (-(T₀ / 2) * J ^ 2 * (R_K * (R_K + 2 * a) / ((R_K + a) ^ 2 + a ^ 2) ^ 2)) R_K) ∧
    (StrictAntiOn (wBlKapitza T₀ e1 e2 J ω) (Set.Ici 0)) ∧
    (∀ R_K > 0,
      let ω_K := omegaKapitza e1 e2 R_K
      0 < ω_K ∧
      1 / (2 * blParamA e1 e2 ω_K) = 1 / R_K ∧
      wBlKapitza T₀ e1 e2 J ω_K R_K / ((T₀ / (2 * R_K)) * J ^ 2) = 3 / 5) :=
  Proofs.thm_law4_part3_kapitza T₀ e1 e2 J ω hT₀ he1 he2 hJ hω

/-! ## Theorem 7.1 (`thm:law5` — Law 5) -/

/-- **Theorem 7.1(1a) (`thm:law5`, exact `N × N` Loewner sum rule & ceiling; Conditional on
`CoupledThermoelasticSystem`):**
Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem
resolvent measure, and Lemma 2.2(2)'s spectral gap `λ₊ > 0` and Lemma 2.2(1)/(3) operator
properties). -/
theorem thm_law5_matrix_loewner {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) {N : ℕ} (u : Fin N → Vu) :
    (∀ j k : Fin N,
      IntegrableOn (fun ω : ℝ => S.DMat u ω j k / (ω : ℂ)) (Set.Ioi 0) ∧
      ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), S.DMat u ω j k / (ω : ℂ) =
        S.KadMat u j k - S.K0Mat u j k) ∧
    (∀ ω : ℝ, 0 < ω →
      (S.DMat u ω).PosSemidef ∧
      (((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)) - S.DMat u ω).PosSemidef) :=
  Proofs.thm_law5_part1a_loewner S u

/-- **Theorem 7.1(1b) (`thm:law5`, non-commuting log-determinant matrix sum rule; Conditional on
`CoupledThermoelasticSystem`):**
Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem
resolvent measure, and Lemma 2.2(2)'s spectral gap `λ₊ > 0` and Lemma 2.2(1)/(3) operator
properties). -/
theorem thm_law5_matrix_logdet {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) {N : ℕ} (u : Fin N → Vu)
    (hK0_pd : (S.K0Mat u).PosDef) :
    (∀ ω > 0, (S.KPrimeMat u ω).PosDef) ∧
    (0 < (S.K0Mat u).det.re ∧ 0 < (S.KadMat u).det.re) ∧
    (∃ (Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (hQ : ∀ ω > 0, (Q ω).IsHermitian),
      (∀ ω > 0,
        ∃ hKp_herm : (S.KPrimeMat u ω).IsHermitian,
          Q ω = hermitianInvSqrt (S.KPrimeMat u ω) hKp_herm * S.DMat u ω *
                hermitianInvSqrt (S.KPrimeMat u ω) hKp_herm ∧
          (Q ω).PosSemidef) ∧
      IntegrableOn (fun ω : ℝ =>
        if h : 0 < ω then trArctan (Q ω) (hQ ω h) / ω else 0) (Set.Ioi 0) ∧
      (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ),
        (if h : 0 < ω then trArctan (Q ω) (hQ ω h) / ω else 0) =
          Real.log ((S.KadMat u).det.re / (S.K0Mat u).det.re)) :=
  Proofs.thm_law5_part1b_logdet S u hK0_pd

/-- **Theorem 7.1(1c) (`thm:law5`, multi-channel Levin coherence & broadband cancellation iff;
Conditional on `CoupledThermoelasticSystem` and Levin cross-spectral FDT PSD formula):**
Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem
resolvent measure, and Lemma 2.2(2) spectral gap `λ₊ > 0` / Lemma 2.2(1),(3) operator properties)
and takes the Levin FDT cross-spectral PSD expression for `STE`. -/
theorem thm_law5_coherence_cancellation {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) {N : ℕ} (f : Fin N → Vu)
    (u_of : Fin N → ℂ → Vu)
    (hu_sol : ∀ j s, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      S.Leff s (u_of j s) = f j)
    (u_ad : Fin N → Vu) (hu_ad : ∀ j, S.Kad (u_ad j) = f j)
    (hreal_symm : ∀ j k s, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      inner ℂ (f j) (u_of k (star s)) = star (inner ℂ (f j) (u_of k s)))
    (hreal_0 : ∀ j k, (inner ℂ (f j) (u_of k 0)).im = 0 ∧ (inner ℂ (f j) (u_ad k)).im = 0)
    (kB T₀ F₀ : ℝ) (hkB : 0 < kB) (hT₀ : 0 < T₀) (hF₀ : 0 < F₀) :
    let JMat : ℂ → Matrix (Fin N) (Fin N) ℂ := fun s =>
      Matrix.of fun j k => inner ℂ (f j) (u_of k s)
    let Ypp : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ω =>
      (Complex.I / 2) • (JMat (Complex.I * ω) - (JMat (Complex.I * ω)).conjTranspose)
    let STE : ℝ → Matrix (Fin N) (Fin N) ℂ := fun f_hz =>
      (((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) : ℝ) : ℂ) • Ypp (2 * Real.pi * f_hz)
    let HMat : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun j k => (inner ℂ (f j) (u_of k 0)).re - (inner ℂ (f j) (u_ad k)).re
    (∀ j k : Fin N,
      IntegrableOn (fun f_hz : ℝ => STE f_hz j k) (Set.Ioi 0) ∧
      ∫ f_hz in Set.Ioi (0 : ℝ), STE f_hz j k =
        (((kB * T₀ / F₀ ^ 2) * HMat j k : ℝ) : ℂ)) ∧
    (∀ f_hz > 0, ∀ j k : Fin N,
      ‖STE f_hz j k‖ ^ 2 ≤ (STE f_hz j j).re * (STE f_hz k k).re) ∧
    (HMat.PosSemidef ∧
      ((∃ c : Fin N → ℝ, c ≠ 0 ∧ ∑ j, ∑ k, c j * HMat j k * c k = 0) ↔ HMat.det = 0) ∧
      ((∃ c : Fin N → ℝ, c ≠ 0 ∧ ∑ j, ∑ k, c j * HMat j k * c k = 0) ↔
        ∃ c : Fin N → ℝ, c ≠ 0 ∧
          S.B (∑ j, (c j : ℂ) • u_of j 0) - S.P0 (S.B (∑ j, (c j : ℂ) • u_of j 0)) = 0)) ∧
    (∀ j₁ j₂ : Fin N,
      (∃ α ∈ Set.Ico (0 : ℝ) Real.pi,
        (Real.cos α) ^ 2 * HMat j₁ j₁ + 2 * Real.cos α * Real.sin α * HMat j₁ j₂ +
          (Real.sin α) ^ 2 * HMat j₂ j₂ = 0) ↔
        HMat j₁ j₁ * HMat j₂ j₂ - HMat j₁ j₂ ^ 2 = 0) :=
  Proofs.thm_law5_part1c_coherence_cancel S f u_of hu_sol u_ad hu_ad hreal_symm hreal_0
    kB T₀ F₀ hkB hT₀ hF₀

/-- **Theorem 7.1(2a) (`thm:law5`, general spectral-gap low-frequency ceiling; Direct on spectral
measures):**
For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`) and `0 < K0`,
`Q_TED⁻¹(ω) ≤ min(g(Δ_diss), (ω / λ₊) Δ_diss)`. (Instantiating `μ` and `λ₊ > 0` for a 3D body uses
Lemma 2.2(2)/(4).) -/
theorem thm_law5_spectral_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 ω : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0) (hω : 0 < ω)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    lossTangent K0 μ ω ≤
      min (peakCeiling (relaxStrength K0 μ)) ((ω / lamPlus) * relaxStrength K0 μ) :=
  Proofs.thm_law5_part2a_spectral_gap μ lamPlus K0 ω hlam hK0 hω hsupp

/-- **Theorem 7.1(2b–2c) (`thm:law5`, Payne–Weinberger & Faber–Krahn isoperimetric ceilings,
`c_ε`-weighted `L²` variance inequality & low-frequency sharpness; Conditional on
`PayneWeinbergerInput`, `FaberKrahnInput`, and Rayleigh comparison `D_th * λ₁ ≤ λ₊`):**
Assumes `PayneWeinbergerInput` (Payne & Weinberger 1960; Bebendorf 2003), `FaberKrahnInput`
(Faber 1923; Krahn 1925; Henrot 2006), the paper's Rayleigh-quotient eigenvalue comparison
`D_th * λ₁ ≤ λ₊`, and a spectral measure `μ` supported on `[lamPlus, ∞)`. Proves the standalone
`c_ε`-weighted `L²` variance inequality (conjunct 3) and single-mode low-frequency sharpness
(conjunct 4) directly. -/
theorem thm_law5_isoperimetric :
    (∀ (PW : PayneWeinbergerInput) (D_th lamPlus K0 ω : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ],
      0 < D_th → 0 < K0 → 0 < ω →
      D_th * PW.lam1N ≤ lamPlus → μ (Set.Iio lamPlus) = 0 →
      payneWeinbergerBound D_th PW.d ≤ lamPlus ∧
      lossTangent K0 μ ω ≤ (ω * PW.d ^ 2 / (Real.pi ^ 2 * D_th)) * relaxStrength K0 μ) ∧
    (∀ (FK : FaberKrahnInput) (D_th lamPlus K0 ω : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ],
      0 < D_th → 0 < K0 → 0 < ω →
      D_th * FK.lam1D ≤ lamPlus → μ (Set.Iio lamPlus) = 0 →
      faberKrahnBound D_th FK.vol ≤ lamPlus ∧
      lossTangent K0 μ ω ≤
        (ω / (Real.pi ^ 2 * D_th)) * (3 * FK.vol / (4 * Real.pi)) ^ ((2 : ℝ) / 3) *
          relaxStrength K0 μ) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) (c_eps θ : Ω → ℝ) (c_max θbar : ℝ),
      (∀ x, 0 ≤ c_eps x ∧ c_eps x ≤ c_max) →
      Integrable (fun x => c_eps x * θ x) m →
      Integrable (fun x => c_eps x * (θ x) ^ 2) m →
      Integrable (fun x => c_eps x) m →
      Integrable (fun x => (θ x - θbar) ^ 2) m →
      (∫ x, c_eps x * θ x ∂m = 0) →
      (∫ x, c_eps x * (θ x) ^ 2 ∂m ≤ ∫ x, c_eps x * (θ x - θbar) ^ 2 ∂m) ∧
      (∫ x, c_eps x * (θ x - θbar) ^ 2 ∂m ≤ c_max * ∫ x, (θ x - θbar) ^ 2 ∂m)) ∧
    (∀ (lamPlus K0 mass : ℝ), 0 < lamPlus → 0 < K0 → 0 < mass →
      let μ := ENNReal.ofReal mass • Measure.dirac lamPlus
      Tendsto (fun ω : ℝ => lossTangent K0 μ ω / (ω * relaxStrength K0 μ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds lamPlus⁻¹)) :=
  Proofs.thm_law5_part2bc_isoperimetric

end ThermoelasticDamping.Paper

end
