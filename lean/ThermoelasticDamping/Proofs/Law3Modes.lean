-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 5.1 (`thm:law3`): Exact Complex-Eigenvalue Semicircle Enclosure & Universal 3D `Δ = 8` Threshold

100% self-contained unconditional proofs from Lean's three standard axioms:
- **Part 1 (`thm_law3_oscillatory_enclosure`):** Automatic positivity `ω₀ > 0`, passivity `γ ≥ 0`,
  and `γ = 0 ↔ Δ = 0` (giving `ω_r = ω₀`).
- **Part 2:** Exact semicircle enclosure `4 γ² ω₀² ≤ (‖s‖² - ω₀²)((1 + Δ) ω₀² - ‖s‖²)` via
  Möbius upper-arc disk convexity, with exact equality iff `Δ = 0` or `μ` is concentrated at a
  single eigenvalue.
- **Part 3 (`thm_law3_free_vs_driven_separation`):** Modulus interlacing, decay-rate ceiling
  `γ ≤ (1/4) Δ ω₀`, angle ceiling `2γ/‖s‖ ≤ √(1+Δ) - 1`, free-decay `Q_eig⁻¹` ceiling for
  `Δ < 8`, and strict free-vs-driven separation `peakCeiling Δ < eigQCeiling Δ` for `Δ ∈ (0, 8)`.
- **Part 4 (`thm_law3_part4_delta8_threshold`):** Universal 3D `Δ = 8` non-overdamping double
  cone for `Δ_mat < 8`, exact discriminant formula `(1/16) ω₀⁶ Δ (Δ - 8)³` of the 3D cube cubic
  `P_λ(s) = s³ + λ s² + (1 + Δ) ω₀² s + λ ω₀²`, triple root `s = -√3 ω₀` at `Δ = 8, λ = 3√3 ω₀`,
  three distinct strictly negative real roots for every `Δ > 8`, and verification of the explicit
  3D cube PDE fields `cubeU`, `cubeTheta`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace ThermoelasticDamping.Proofs

private lemma law3_ae_ge {μ : Measure ℝ} {lamPlus : ℝ} (hsupp : μ (Set.Iio lamPlus) = 0) :
    ∀ᵐ lam ∂μ, lamPlus ≤ lam := by
  rw [ae_iff]
  have heq : {lam : ℝ | ¬ lamPlus ≤ lam} = Set.Iio lamPlus := by
    ext x; simp [Set.mem_Iio, not_le]
  rw [heq]
  exact hsupp

private lemma law3_s_add_ne_zero {γ ω_r : ℝ} (hωr : 0 < ω_r) (lam : ℝ) :
    ((-γ : ℂ) + Complex.I * (ω_r : ℂ)) + (lam : ℂ) ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp at him
  linarith

private lemma law3_norm_s_add_ge {γ ω_r : ℝ} (hωr : 0 < ω_r) (lam : ℝ) :
    ω_r ≤ ‖((-γ : ℂ) + Complex.I * (ω_r : ℂ)) + (lam : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (((-γ : ℂ) + Complex.I * (ω_r : ℂ)) + (lam : ℂ))
  simp [abs_of_pos hωr] at h
  exact h

private lemma law3_integrable_stieltjes (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ ω_r : ℝ} (hωr : 0 < ω_r) :
    let s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
    Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) μ := by
  dsimp only
  set s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
  have hcont : Continuous (fun lam : ℝ => s / (s + (lam : ℂ))) :=
    continuous_const.div (continuous_const.add Complex.continuous_ofReal)
      (fun lam => law3_s_add_ne_zero hωr lam)
  refine (integrable_const (‖s‖ / ω_r)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with lam
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg s) hωr (law3_norm_s_add_ge hωr lam)

private lemma law3_integrable_inv (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ ω_r : ℝ} (hωr : 0 < ω_r) :
    let s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
    Integrable (fun lam : ℝ => (s + (lam : ℂ))⁻¹) μ := by
  dsimp only
  set s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
  have hcont : Continuous (fun lam : ℝ => (s + (lam : ℂ))⁻¹) :=
    (continuous_const.add Complex.continuous_ofReal).inv₀
      (fun lam => law3_s_add_ne_zero hωr lam)
  refine (integrable_const (1 / ω_r)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with lam
  rw [norm_inv, one_div]
  exact inv_anti₀ hωr (law3_norm_s_add_ge hωr lam)

private lemma law3_angle_and_Q_of_semi {γ ω₀ ω_r Δ : ℝ} (hγ_nn : 0 ≤ γ) (hω₀_pos : 0 < ω₀)
    (hωr_pos : 0 < ω_r) (hΔ_nn : 0 ≤ Δ)
    (hsemi : 4 * γ ^ 2 * ω₀ ^ 2 ≤ (γ ^ 2 + ω_r ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - (γ ^ 2 + ω_r ^ 2))) :
    2 * γ / Real.sqrt (γ ^ 2 + ω_r ^ 2) ≤ Real.sqrt (1 + Δ) - 1 ∧
    (Δ < 8 →
      2 * γ / ω_r ≤
        2 * (Real.sqrt (1 + Δ) - 1) / Real.sqrt (4 - (Real.sqrt (1 + Δ) - 1) ^ 2)) := by
  set R : ℝ := Real.sqrt (γ ^ 2 + ω_r ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = γ ^ 2 + ω_r ^ 2 := Real.sq_sqrt (by positivity)
  set u : ℝ := Real.sqrt (1 + Δ)
  have hu_sq : u ^ 2 = 1 + Δ := Real.sq_sqrt (by linarith)
  have hu_ge : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith)
  have h4 : 4 * γ ^ 2 ≤ (u - 1) ^ 2 * R ^ 2 := by
    have ham : 2 * u * R ^ 2 * ω₀ ^ 2 ≤ R ^ 4 + u ^ 2 * ω₀ ^ 4 := by
      have hsq : 0 ≤ (R ^ 2 - u * ω₀ ^ 2) ^ 2 := sq_nonneg _
      linarith [show (R ^ 2 - u * ω₀ ^ 2) ^ 2 = R ^ 4 - 2 * u * R ^ 2 * ω₀ ^ 2 + u ^ 2 * ω₀ ^ 4 by ring]
    have hexp : (R ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - R ^ 2) =
        (2 + Δ) * R ^ 2 * ω₀ ^ 2 - (R ^ 4 + (1 + Δ) * ω₀ ^ 4) := by ring
    have hsemiR : 4 * γ ^ 2 * ω₀ ^ 2 ≤ (R ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - R ^ 2) := by
      simpa [hR_sq] using hsemi
    have h1 : (R ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - R ^ 2) ≤ (2 + Δ - 2 * u) * R ^ 2 * ω₀ ^ 2 := by
      rw [hexp, ← hu_sq]; linarith
    have hsub : 2 + Δ - 2 * u = (u - 1) ^ 2 := by linarith [hu_sq, show (u - 1) ^ 2 = u ^ 2 - 2 * u + 1 by ring]
    rw [hsub] at h1
    exact le_of_mul_le_mul_right (le_trans hsemiR h1) (sq_pos_of_pos hω₀_pos)
  have hangle : 2 * γ / R ≤ u - 1 := by
    rw [div_le_iff₀ hR_pos]
    have hsq : (2 * γ) ^ 2 ≤ ((u - 1) * R) ^ 2 := by
      rw [mul_pow, mul_pow]
      have h4' : (2 : ℝ) ^ 2 * γ ^ 2 = 4 * γ ^ 2 := by norm_num
      rwa [h4']
    by_contra hgt
    push Not at hgt
    have hsum_pos : 0 < 2 * γ + (u - 1) * R := by
      have : 0 ≤ (u - 1) * R := mul_nonneg (sub_nonneg.mpr hu_ge) hR_pos.le
      linarith
    have hdiff_pos : 0 < 2 * γ - (u - 1) * R := by linarith
    have hprod_pos : 0 < (2 * γ - (u - 1) * R) * (2 * γ + (u - 1) * R) :=
      mul_pos hdiff_pos hsum_pos
    have hsq_eq : (2 * γ) ^ 2 - ((u - 1) * R) ^ 2 =
        (2 * γ + (u - 1) * R) * (2 * γ - (u - 1) * R) := sq_sub_sq _ _
    rw [mul_comm] at hsq_eq
    linarith
  refine ⟨hangle, fun hD8 => ?_⟩
  set c : ℝ := u - 1
  have hc_nn : 0 ≤ c := sub_nonneg.mpr hu_ge
  have hc_lt2 : c < 2 := by
    have hu_lt3 : u < 3 := by
      have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : u < Real.sqrt 9 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      linarith
    linarith
  have hden_pos : 0 < 4 - c ^ 2 := by nlinarith
  have hsq1 : 4 * γ ^ 2 ≤ c ^ 2 * (γ ^ 2 + ω_r ^ 2) := by rwa [← hR_sq]
  have hsq2 : (4 - c ^ 2) * (2 * γ) ^ 2 ≤ (2 * c) ^ 2 * ω_r ^ 2 := by nlinarith
  have hsq3 : (2 * γ * Real.sqrt (4 - c ^ 2)) ^ 2 ≤ (2 * c * ω_r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hden_pos.le, mul_pow]
    linarith [show (2 * γ) ^ 2 * (4 - c ^ 2) = (4 - c ^ 2) * (2 * γ) ^ 2 by ring]
  rw [div_le_div_iff₀ hωr_pos (Real.sqrt_pos.mpr hden_pos)]
  by_contra hgt
  push Not at hgt
  have hsum_pos : 0 < 2 * γ * Real.sqrt (4 - c ^ 2) + 2 * c * ω_r := by
    have : 0 ≤ 2 * c * ω_r := by positivity
    have : 0 ≤ 2 * γ * Real.sqrt (4 - c ^ 2) := by positivity
    linarith
  have hprod_pos : 0 < (2 * γ * Real.sqrt (4 - c ^ 2) - 2 * c * ω_r) *
      (2 * γ * Real.sqrt (4 - c ^ 2) + 2 * c * ω_r) := mul_pos (by linarith) hsum_pos
  have hsq_eq : (2 * γ * Real.sqrt (4 - c ^ 2)) ^ 2 - (2 * c * ω_r) ^ 2 =
      (2 * γ * Real.sqrt (4 - c ^ 2) + 2 * c * ω_r) * (2 * γ * Real.sqrt (4 - c ^ 2) - 2 * c * ω_r) :=
    sq_sub_sq _ _
  rw [mul_comm] at hsq_eq
  linarith

/-- **Theorem 5.1(1)–(3) Oscillatory Eigenmode Passivity, Semicircle Enclosure, and Consequences
(100% unconditional):** -/
theorem thm_law3_oscillatory_enclosure (μ : Measure ℝ) [IsFiniteMeasure μ]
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
    (Δ_mat < 8 → 2 * γ / ω_r ≤ eigQCeiling Δ_mat) := by
  dsimp only at heig ⊢
  set s : ℂ := (-γ : ℂ) + Complex.I * (ω_r : ℂ)
  set Δ : ℝ := relaxStrength K0 μ
  have hae : ∀ᵐ lam ∂μ, lamPlus ≤ lam := law3_ae_ge hsupp
  have hs_ne : s ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp [s] at him
    linarith
  have hs_norm_sq : ‖s‖ ^ 2 = γ ^ 2 + ω_r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s]
    ring
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  -- 1a. ω₀ > 0
  have hω₀_pos : 0 < ω₀ := by
    rcases lt_or_eq_of_le hω₀_nn with h | h
    · exact h
    · exfalso
      rw [← h] at heig
      simp at heig
      exact hs_ne heig
  -- Integrability of s/(s+λ) and (s+λ)⁻¹
  have hint_st : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) μ :=
    law3_integrable_stieltjes μ hωr_pos
  have hint_inv : Integrable (fun lam : ℝ => (s + (lam : ℂ))⁻¹) μ :=
    law3_integrable_inv μ hωr_pos
  -- Imaginary part of s / (s + lam) = lam * ω_r / ‖s + lam‖^2
  have him_st : ∀ lam : ℝ, (s / (s + (lam : ℂ))).im = lam * ω_r / ‖s + (lam : ℂ)‖ ^ 2 := by
    intro lam
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, ← Complex.sq_norm]
    have hmul : (s * (starRingEnd ℂ) (s + (lam : ℂ))).im = lam * ω_r := by
      simp [s]
      ring
    rw [hmul, div_eq_mul_inv]
  -- Take imaginary part of heig: 2 γ = (ω₀² / K0) ∫ lam / ‖s + lam‖² ∂μ
  have h2γ_eq : 2 * γ = (ω₀ ^ 2 / K0) * ∫ lam, lam / ‖s + (lam : ℂ)‖ ^ 2 ∂μ := by
    have him0 := congr_arg Complex.im heig
    have hint_im : (∫ lam, s / (s + (lam : ℂ)) ∂μ).im =
        ∫ lam, (s / (s + (lam : ℂ))).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_st).symm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, zero_mul, add_zero, zero_add, Complex.zero_im,
      hint_im] at him0
    have hs2_im : (s ^ 2).im = -2 * γ * ω_r := by
      rw [sq, Complex.mul_im]; simp [s]; ring
    rw [hs2_im] at him0
    simp_rw [him_st] at him0
    have hpull : ∫ lam, lam * ω_r / ‖s + (lam : ℂ)‖ ^ 2 ∂μ =
        ω_r * ∫ lam, lam / ‖s + (lam : ℂ)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun lam => by ring)
    rw [hpull] at him0
    have hωr_ne : ω_r ≠ 0 := hωr_pos.ne'
    have hK0_ne : K0 ≠ 0 := hK0_pos.ne'
    field_simp [hK0_ne] at him0 ⊢
    nlinarith
  have hker_int : Integrable (fun lam : ℝ => lam / ‖s + (lam : ℂ)‖ ^ 2) μ := by
    have h1 : Integrable (fun lam : ℝ => (s / (s + (lam : ℂ))).im) μ :=
      Complex.imCLM.integrable_comp hint_st
    have h2 := h1.const_mul ω_r⁻¹
    refine h2.congr (Filter.Eventually.of_forall fun lam => ?_)
    dsimp only
    rw [him_st]
    field_simp [hωr_pos.ne']
  have hker_nn : 0 ≤ᵐ[μ] fun lam : ℝ => lam / ‖s + (lam : ℂ)‖ ^ 2 := by
    filter_upwards [hae] with lam hlam_le
    have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
    positivity
  -- 1b. γ ≥ 0
  have hγ_nn : 0 ≤ γ := by
    have hint_nn : 0 ≤ ∫ lam, lam / ‖s + (lam : ℂ)‖ ^ 2 ∂μ := integral_nonneg_of_ae hker_nn
    have hfac : 0 ≤ ω₀ ^ 2 / K0 := by positivity
    linarith [mul_nonneg hfac hint_nn]
  -- Δ ≥ 0 and Δ = 0 ↔ μ = 0
  have hΔ_nn : 0 ≤ Δ := by
    unfold Δ relaxStrength; exact div_nonneg ENNReal.toReal_nonneg hK0_pos.le
  have hΔ_zero_iff : Δ = 0 ↔ μ = 0 := by
    unfold Δ relaxStrength
    rw [div_eq_zero_iff, or_iff_left hK0_pos.ne', ENNReal.toReal_eq_zero_iff]
    simp [measure_ne_top μ Set.univ]
  -- 1c. γ = 0 ↔ Δ = 0
  have hγ_zero_iff : γ = 0 ↔ Δ = 0 := by
    rw [hΔ_zero_iff]
    constructor
    · intro hγ0
      rw [hγ0, mul_zero] at h2γ_eq
      have hfac : ω₀ ^ 2 / K0 ≠ 0 := by positivity
      have hint0 : ∫ lam, lam / ‖s + (lam : ℂ)‖ ^ 2 ∂μ = 0 :=
        (mul_eq_zero.mp h2γ_eq.symm).resolve_left hfac
      rw [integral_eq_zero_iff_of_nonneg_ae hker_nn hker_int] at hint0
      rw [Measure.measure_univ_eq_zero.symm]
      have hempty : ∀ᵐ lam ∂μ, False := by
        filter_upwards [hae, hint0] with lam hlam_le h0
        dsimp only [Pi.zero_apply] at h0
        have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
        have hnp : 0 < ‖s + (lam : ℂ)‖ ^ 2 := by
          have := @law3_norm_s_add_ge γ ω_r hωr_pos lam
          exact sq_pos_of_pos (lt_of_lt_of_le hωr_pos this)
        have hpos : 0 < lam / ‖s + (lam : ℂ)‖ ^ 2 := div_pos hlp hnp
        linarith
      exact measure_mono_null (fun x _ => by simp) (ae_iff.mp hempty)
    · intro hμ0
      rw [hμ0] at h2γ_eq
      simp at h2γ_eq
      linarith
  -- 1d. Δ = 0 → ω_r = ω₀
  have hΔ0_ωr : Δ = 0 → ω_r = ω₀ := by
    intro hΔ0
    have hμ0 : μ = 0 := hΔ_zero_iff.mp hΔ0
    have hγ0 : γ = 0 := hγ_zero_iff.mpr hΔ0
    rw [hμ0] at heig
    simp [s, hγ0] at heig
    have hre := congr_arg Complex.re heig
    simp [sq] at hre
    nlinarith
  -- Divide heig by s to get ω₀² ≤ ‖s‖²
  have hω₀_le_norm : ω₀ ^ 2 ≤ ‖s‖ ^ 2 := by
    have hdiv : s + ((ω₀ ^ 2 : ℝ) : ℂ) * s⁻¹ +
        ((ω₀ ^ 2 / K0 : ℝ) : ℂ) * ∫ lam, (s + (lam : ℂ))⁻¹ ∂μ = 0 := by
      have hmul := congr_arg (fun z : ℂ => s⁻¹ * z) heig
      rw [mul_zero] at hmul
      have hint_pull : s⁻¹ * ∫ lam, s / (s + (lam : ℂ)) ∂μ = ∫ lam, (s + (lam : ℂ))⁻¹ ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun lam => ?_)
        field_simp [hs_ne]
      calc
        s + ((ω₀ ^ 2 : ℝ) : ℂ) * s⁻¹ + ((ω₀ ^ 2 / K0 : ℝ) : ℂ) * ∫ lam, (s + (lam : ℂ))⁻¹ ∂μ
            = s⁻¹ * (s ^ 2 + ((ω₀ ^ 2 : ℝ) : ℂ) * (1 + ((1 / K0 : ℝ) : ℂ) * ∫ lam, s / (s + (lam : ℂ)) ∂μ)) := by
              rw [← hint_pull]
              push_cast
              field_simp [hs_ne, hK0_pos.ne']
              ring
        _ = 0 := hmul
    have him0 := congr_arg Complex.im hdiv
    have hint_im : (∫ lam, (s + (lam : ℂ))⁻¹ ∂μ).im =
        ∫ lam, ((s + (lam : ℂ))⁻¹).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_inv).symm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im, hint_im] at him0
    have hs_im : s.im = ω_r := by simp [s]
    have hsinv_im : (s⁻¹).im = -ω_r / ‖s‖ ^ 2 := by
      rw [Complex.inv_im, ← Complex.sq_norm, hs_im]
    have hadd_inv_im : ∀ lam : ℝ, ((s + (lam : ℂ))⁻¹).im = -ω_r / ‖s + (lam : ℂ)‖ ^ 2 := by
      intro lam
      rw [Complex.inv_im, ← Complex.sq_norm]
      simp [s]
    rw [hs_im, hsinv_im] at him0
    simp_rw [hadd_inv_im] at him0
    have hint_le : ∫ lam, -ω_r / ‖s + (lam : ℂ)‖ ^ 2 ∂μ ≤ 0 := by
      refine integral_nonpos fun lam => ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hterm_le : (ω₀ ^ 2 / K0) * ∫ lam, -ω_r / ‖s + (lam : ℂ)‖ ^ 2 ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_le
    have h1 : 0 ≤ ω_r + ω₀ ^ 2 * (-ω_r / ‖s‖ ^ 2) := by linarith
    have hns_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos hs_norm_pos
    have hneg_eq : ω₀ ^ 2 * (-ω_r / ‖s‖ ^ 2) = -(ω₀ ^ 2 * ω_r / ‖s‖ ^ 2) := by ring
    have h2 : ω₀ ^ 2 * ω_r / ‖s‖ ^ 2 ≤ ω_r := by linarith
    rw [div_le_iff₀ hns_pos] at h2
    nlinarith
  -- 2. Exact Semicircle Enclosure & Equality Iff via Möbius circle identity
  set Z : ℂ := -(s ^ 2) / ((ω₀ ^ 2 : ℝ) : ℂ) - 1
  have hZ_eq : Z = ((1 / K0 : ℝ) : ℂ) * ∫ lam, s / (s + (lam : ℂ)) ∂μ := by
    have hω₀2_ne : ((ω₀ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hω₀_pos.ne')
    unfold Z
    have h1 : ((ω₀ ^ 2 : ℝ) : ℂ) * (1 + ((1 / K0 : ℝ) : ℂ) * ∫ lam, s / (s + (lam : ℂ)) ∂μ) = -(s ^ 2) := by
      linear_combination heig
    have h2 := congr_arg (fun w : ℂ => w / ((ω₀ ^ 2 : ℝ) : ℂ)) h1
    rw [mul_div_cancel_left₀ _ hω₀2_ne] at h2
    linear_combination -h2
  set c₀ : ℂ := ⟨1 / 2, γ / (2 * ω_r)⟩
  set r₀ : ℝ := ‖s‖ / (2 * ω_r)
  have hr₀_pos : 0 < r₀ := by positivity
  -- Exact identity: ‖s / (s + lam) - c₀‖ = r₀ for every lam : ℝ
  have hcircle_id : ∀ lam : ℝ,
      s / (s + (lam : ℂ)) - c₀ =
        (Complex.I * s * star (s + (lam : ℂ))) / (((2 * ω_r : ℝ) : ℂ) * (s + (lam : ℂ))) := by
    intro lam
    have hne1 : s + (lam : ℂ) ≠ 0 := law3_s_add_ne_zero hωr_pos lam
    have hne2 : ((2 * ω_r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * ω_r : ℝ) ≠ 0)
    field_simp [hne1, hne2]
    apply Complex.ext
    · simp [s, c₀, Complex.ofReal_mul]
      field_simp [hωr_pos.ne']
      ring
    · simp [s, c₀, Complex.ofReal_mul]
      field_simp [hωr_pos.ne']
      ring
  have hcircle_norm : ∀ lam : ℝ, ‖s / (s + (lam : ℂ)) - c₀‖ = r₀ := by
    intro lam
    rw [hcircle_id lam, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
      norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * ω_r)]
    have hne : ‖s + (lam : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (law3_s_add_ne_zero hωr_pos lam)
    unfold r₀
    field_simp [hne, hωr_pos.ne']
  -- Exact algebraic equivalence between semicircle inequality and ‖Z - Δ c₀‖² ≤ (Δ r₀)²
  have hZ_re : Z.re = (ω_r ^ 2 - γ ^ 2 - ω₀ ^ 2) / ω₀ ^ 2 := by
    unfold Z
    rw [Complex.sub_re, Complex.one_re, neg_div, Complex.neg_re, Complex.div_ofReal_re]
    have hs2_re : (s ^ 2).re = γ ^ 2 - ω_r ^ 2 := by
      rw [sq, Complex.mul_re]; simp [s]; ring
    rw [hs2_re]
    field_simp [hω₀_pos.ne']
    ring
  have hZ_im : Z.im = (2 * γ * ω_r) / ω₀ ^ 2 := by
    unfold Z
    rw [Complex.sub_im, Complex.one_im, sub_zero, neg_div, Complex.neg_im, Complex.div_ofReal_im]
    have hs2_im : (s ^ 2).im = -2 * γ * ω_r := by
      rw [sq, Complex.mul_im]; simp [s]; ring
    rw [hs2_im]
    field_simp [hω₀_pos.ne']
  have hdiff_id : (Δ * r₀) ^ 2 - ‖Z - (Δ : ℂ) * c₀‖ ^ 2 =
      ((‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2) - 4 * γ ^ 2 * ω₀ ^ 2) / ω₀ ^ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre_sub : (Z - (Δ : ℂ) * c₀).re = Z.re - Δ * (1 / 2) := by simp [c₀]
    have him_sub : (Z - (Δ : ℂ) * c₀).im = Z.im - Δ * (γ / (2 * ω_r)) := by simp [c₀]
    rw [hre_sub, him_sub, hZ_re, hZ_im]
    unfold r₀
    have h4 : ‖s‖ ^ 2 = γ ^ 2 + ω_r ^ 2 := hs_norm_sq
    field_simp [hω₀_pos.ne', hωr_pos.ne']
    rw [h4]
    ring
  -- Prove ‖Z - Δ c₀‖ ≤ Δ r₀
  have hdisk_le : ‖Z - (Δ : ℂ) * c₀‖ ≤ Δ * r₀ := by
    have hsub_eq : Z - (Δ : ℂ) * c₀ = ((1 / K0 : ℝ) : ℂ) * ∫ lam, (s / (s + (lam : ℂ)) - c₀) ∂μ := by
      rw [hZ_eq, integral_sub hint_st (integrable_const c₀), integral_const, Complex.real_smul,
        Measure.real]
      unfold Δ relaxStrength
      push_cast
      ring
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / K0)]
    calc
      (1 / K0) * ‖∫ lam, (s / (s + (lam : ℂ)) - c₀) ∂μ‖
          ≤ (1 / K0) * ∫ lam, ‖s / (s + (lam : ℂ)) - c₀‖ ∂μ := by
            refine mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = (1 / K0) * ∫ _lam, r₀ ∂μ := by simp_rw [hcircle_norm]
      _ = Δ * r₀ := by
            rw [integral_const, smul_eq_mul, Measure.real]
            unfold Δ relaxStrength
            ring
  have hsemi : 4 * γ ^ 2 * ω₀ ^ 2 ≤ (‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2) := by
    have hsq : 0 ≤ (Δ * r₀) ^ 2 - ‖Z - (Δ : ℂ) * c₀‖ ^ 2 := by
      nlinarith [norm_nonneg (Z - (Δ : ℂ) * c₀), mul_nonneg hΔ_nn hr₀_pos.le]
    rw [hdiff_id, div_nonneg_iff] at hsq
    rcases hsq with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · exfalso; linarith [pow_pos hω₀_pos 4]
  -- 2b. Exact equality iff
  have hsemi_iff :
      4 * γ ^ 2 * ω₀ ^ 2 = (‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2) ↔
        μ = 0 ∨ ∃ lamStar : ℝ, lamPlus ≤ lamStar ∧ μ {lam : ℝ | lam ≠ lamStar} = 0 := by
    have heq_disk :
        4 * γ ^ 2 * ω₀ ^ 2 = (‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2) ↔
          ‖Z - (Δ : ℂ) * c₀‖ = Δ * r₀ := by
      constructor
      · intro h
        have h0 : (Δ * r₀) ^ 2 - ‖Z - (Δ : ℂ) * c₀‖ ^ 2 = 0 := by
          rw [hdiff_id, ← h]; simp
        nlinarith [norm_nonneg (Z - (Δ : ℂ) * c₀), mul_nonneg hΔ_nn hr₀_pos.le]
      · intro h
        have h0 : (Δ * r₀) ^ 2 - ‖Z - (Δ : ℂ) * c₀‖ ^ 2 = 0 := by rw [h]; ring
        rw [hdiff_id, div_eq_zero_iff] at h0
        have hne : ω₀ ^ 4 ≠ 0 := pow_ne_zero 4 hω₀_pos.ne'
        linarith [h0.resolve_right hne]
    rw [heq_disk]
    have hsub_eq : Z - (Δ : ℂ) * c₀ = ((1 / K0 : ℝ) : ℂ) * ∫ lam, (s / (s + (lam : ℂ)) - c₀) ∂μ := by
      rw [hZ_eq, integral_sub hint_st (integrable_const c₀), integral_const, Complex.real_smul, Measure.real]
      unfold Δ relaxStrength; push_cast; ring
    constructor
    · intro hnorm_eq
      by_cases hμ0 : μ = 0
      · exact Or.inl hμ0
      · right
        have hM_pos : 0 < (μ Set.univ).toReal := by
          rcases lt_or_eq_of_le (ENNReal.toReal_nonneg (a := μ Set.univ)) with h | h
          · exact h
          · exfalso; exact hμ0 (hΔ_zero_iff.mp (by unfold Δ relaxStrength; rw [← h]; simp))
        have hΔ_pos : 0 < Δ := by unfold Δ relaxStrength; positivity
        set e : ℂ := ((Δ : ℝ)⁻¹ : ℂ) * (Z - (Δ : ℂ) * c₀)
        have he_norm : ‖e‖ = r₀ := by
          simp only [e, norm_mul, hnorm_eq]
          have h1 : ‖(Δ : ℂ)⁻¹‖ = Δ⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos]
          rw [h1]
          field_simp [hΔ_pos.ne']
        have he_eq_avg : e = ((((μ Set.univ).toReal)⁻¹ : ℝ) : ℂ) * ∫ lam, (s / (s + (lam : ℂ)) - c₀) ∂μ := by
          simp only [e, hsub_eq]
          rw [← mul_assoc]
          congr 1
          unfold Δ relaxStrength
          push_cast
          field_simp [hK0_pos.ne', hM_pos.ne']
        -- ∫ ‖u(lam) - e‖² ∂μ = 0 because ‖u(lam) - e‖² = 2 (r₀² - Re(star e * u(lam)))
        have hu_int : Integrable (fun lam : ℝ => s / (s + (lam : ℂ)) - c₀) μ :=
          hint_st.sub (integrable_const c₀)
        have hsq_id : ∀ lam : ℝ,
            ‖(s / (s + (lam : ℂ)) - c₀) - e‖ ^ 2 =
              2 * r₀ ^ 2 - 2 * ((starRingEnd ℂ e) * (s / (s + (lam : ℂ)) - c₀)).re := by
          intro lam
          set u : ℂ := s / (s + (lam : ℂ)) - c₀
          have hu_n : ‖u‖ = r₀ := hcircle_norm lam
          rw [Complex.sq_norm, Complex.normSq_apply]
          have h1 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have h2 : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [hu_n] at h1
          rw [he_norm] at h2
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          nlinarith [h1, h2]
        have hre_int : ∫ lam, ((starRingEnd ℂ e) * (s / (s + (lam : ℂ)) - c₀)).re ∂μ =
            (μ Set.univ).toReal * r₀ ^ 2 := by
          have h1 : Integrable (fun lam : ℝ => (starRingEnd ℂ e) * (s / (s + (lam : ℂ)) - c₀)) μ :=
            hu_int.const_mul _
          have h2 : (∫ lam, (starRingEnd ℂ e) * (s / (s + (lam : ℂ)) - c₀) ∂μ).re =
              ∫ lam, ((starRingEnd ℂ e) * (s / (s + (lam : ℂ)) - c₀)).re ∂μ :=
            (Complex.reCLM.integral_comp_comm h1).symm
          rw [← h2, integral_const_mul]
          have hint_eq : ∫ lam, (s / (s + (lam : ℂ)) - c₀) ∂μ = ((μ Set.univ).toReal : ℂ) * e := by
            rw [he_eq_avg, ← mul_assoc]
            have hne : ((μ Set.univ).toReal : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
            have h1' : ((μ Set.univ).toReal : ℂ) * ((((μ Set.univ).toReal)⁻¹ : ℝ) : ℂ) = 1 := by
              push_cast; field_simp [hne]
            rw [h1', one_mul]
          rw [hint_eq]
          have hmul : (starRingEnd ℂ e) * (((μ Set.univ).toReal : ℂ) * e) =
              ((μ Set.univ).toReal : ℂ) * ((‖e‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow]
          rw [hmul, he_norm]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hre_int_fn : Integrable (fun lam : ℝ => 2 * ((starRingEnd ℂ e) * (s / (s + (lam : ℂ)) - c₀)).re) μ :=
          (Complex.reCLM.integrable_comp (hu_int.const_mul _)).const_mul 2
        have hsq_int : Integrable (fun lam : ℝ => ‖(s / (s + (lam : ℂ)) - c₀) - e‖ ^ 2) μ := by
          simp_rw [hsq_id]
          exact (integrable_const _).sub hre_int_fn
        have hsq_zero : ∫ lam, ‖(s / (s + (lam : ℂ)) - c₀) - e‖ ^ 2 ∂μ = 0 := by
          simp_rw [hsq_id]
          rw [integral_sub (integrable_const _) hre_int_fn,
            integral_const, smul_eq_mul, Measure.real, integral_const_mul, hre_int]
          ring
        have hae_eq : ∀ᵐ (lam : ℝ) ∂μ, s / (s + (lam : ℂ)) - c₀ = e := by
          have hnn : 0 ≤ᵐ[μ] fun lam : ℝ => ‖(s / (s + (lam : ℂ)) - c₀) - e‖ ^ 2 :=
            Filter.Eventually.of_forall fun _ => sq_nonneg _
          have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hsq_int).mp hsq_zero
          filter_upwards [h0] with lam hlam0
          dsimp only [Pi.zero_apply] at hlam0
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hlam0))
        have hboth : ∀ᵐ (lam : ℝ) ∂μ, lamPlus ≤ lam ∧ s / (s + (lam : ℂ)) - c₀ = e := hae.and hae_eq
        have hex : ∃ lamStar : ℝ, lamPlus ≤ lamStar ∧ s / (s + (lamStar : ℂ)) - c₀ = e := by
          by_contra hnone
          push Not at hnone
          have hfalse : ∀ᵐ (lam : ℝ) ∂μ, False := by
            filter_upwards [hboth] with lam ⟨h1, h2⟩
            exact hnone lam h1 h2
          exact hμ0 (Measure.measure_univ_eq_zero.mp (measure_mono_null (fun x _ => by simp) (ae_iff.mp hfalse)))
        obtain ⟨lamStar, hlamStar_ge, hlamStar_eq⟩ := hex
        refine ⟨lamStar, hlamStar_ge, ?_⟩
        rw [← ae_iff]
        filter_upwards [hae_eq] with lam hlam_eq
        have hdiv_eq : s / (s + (lam : ℂ)) = s / (s + (lamStar : ℂ)) := by
          linear_combination hlam_eq - hlamStar_eq
        have hinv_eq : (s + (lam : ℂ))⁻¹ = (s + (lamStar : ℂ))⁻¹ := by
          simpa [div_eq_mul_inv] using mul_left_cancel₀ hs_ne hdiv_eq
        have hadd_eq : s + (lam : ℂ) = s + (lamStar : ℂ) := inv_injective hinv_eq
        have hof_eq : (lam : ℂ) = (lamStar : ℂ) := add_left_cancel hadd_eq
        exact Complex.ofReal_injective hof_eq
    · rintro (hμ0 | ⟨lamStar, _, hdirac⟩)
      · have hΔ0 : Δ = 0 := hΔ_zero_iff.mpr hμ0
        rw [hsub_eq, hμ0, hΔ0]
        simp
      · have hae_star : ∀ᵐ lam ∂μ, lam = lamStar := by
          rw [ae_iff]; exact hdirac
        have hcongr : ∫ lam, (s / (s + (lam : ℂ)) - c₀) ∂μ =
            ∫ _lam, (s / (s + (lamStar : ℂ)) - c₀) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hae_star] with lam hlam_eq
          rw [hlam_eq]
        rw [hsub_eq, hcongr, integral_const, Complex.real_smul, Measure.real,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 / K0), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg, hcircle_norm lamStar]
        unfold Δ relaxStrength
        ring
  -- 3a. Modulus interlacing: ω₀² ≤ ‖s‖² ≤ (1 + Δ) ω₀² ≤ (1 + Δ_mat) ω₀²
  have hnorm_le_Δ : ‖s‖ ^ 2 ≤ (1 + Δ) * ω₀ ^ 2 := by
    by_contra hgt
    push Not at hgt
    by_cases heq : ‖s‖ ^ 2 = ω₀ ^ 2
    · have : 0 ≤ Δ * ω₀ ^ 2 := by positivity
      linarith
    · have hpos1 : 0 < ‖s‖ ^ 2 - ω₀ ^ 2 := by
        have := lt_of_le_of_ne hω₀_le_norm (Ne.symm heq); linarith
      have hneg2 : (1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2 < 0 := by linarith
      have hprod_neg : (‖s‖ ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hpos1 hneg2
      have hlhs_nn : 0 ≤ 4 * γ ^ 2 * ω₀ ^ 2 := by positivity
      linarith
  have hΔ_mono : (1 + Δ) * ω₀ ^ 2 ≤ (1 + Δ_mat) * ω₀ ^ 2 := by
    nlinarith [sq_nonneg ω₀]
  -- 3b. Decay-rate ceiling: γ ≤ (1/4) Δ ω₀ ≤ (1/4) Δ_mat ω₀
  have hγ_le_Δ : γ ≤ (1 / 4) * Δ * ω₀ := by
    set a := ‖s‖ ^ 2 - ω₀ ^ 2
    set b := (1 + Δ) * ω₀ ^ 2 - ‖s‖ ^ 2
    have hsq_ab : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have hamgm : 4 * (a * b) ≤ (a + b) ^ 2 := by
      linarith [show (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 by ring]
    have hsum : a + b = Δ * ω₀ ^ 2 := by unfold a b; ring
    rw [hsum] at hamgm
    have hsq : 16 * γ ^ 2 * ω₀ ^ 2 ≤ Δ ^ 2 * ω₀ ^ 4 := by
      have hsemi' : 4 * γ ^ 2 * ω₀ ^ 2 ≤ a * b := hsemi
      linarith
    have h1 : (4 * γ) ^ 2 ≤ (Δ * ω₀) ^ 2 := by
      have h2 : (4 * γ) ^ 2 * ω₀ ^ 2 ≤ (Δ * ω₀) ^ 2 * ω₀ ^ 2 := by
        linarith [show (4 * γ) ^ 2 * ω₀ ^ 2 = 16 * γ ^ 2 * ω₀ ^ 2 by ring,
          show (Δ * ω₀) ^ 2 * ω₀ ^ 2 = Δ ^ 2 * ω₀ ^ 4 by ring]
      exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hω₀_pos)
    have h4γ_le : 4 * γ ≤ Δ * ω₀ := by
      by_contra hgt
      push Not at hgt
      have hsum_pos : 0 < 4 * γ + Δ * ω₀ := by linarith [mul_nonneg hΔ_nn hω₀_pos.le]
      have hdiff_pos : 0 < 4 * γ - Δ * ω₀ := by linarith
      have hprod_pos : 0 < (4 * γ - Δ * ω₀) * (4 * γ + Δ * ω₀) := mul_pos hdiff_pos hsum_pos
      linarith [show (4 * γ - Δ * ω₀) * (4 * γ + Δ * ω₀) = (4 * γ) ^ 2 - (Δ * ω₀) ^ 2 by ring]
    linarith
  have hγ_le_mat : (1 / 4) * Δ * ω₀ ≤ (1 / 4) * Δ_mat * ω₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num)) hω₀_pos.le
  -- 3c. Angle ceiling & 3d. Free-decay Q_eig⁻¹ ceiling via helper lemma
  have hR_norm : Real.sqrt (γ ^ 2 + ω_r ^ 2) = ‖s‖ := by
    rw [← hs_norm_sq, Real.sqrt_sq hs_norm_pos.le]
  have hsemi' : 4 * γ ^ 2 * ω₀ ^ 2 ≤
      (γ ^ 2 + ω_r ^ 2 - ω₀ ^ 2) * ((1 + Δ) * ω₀ ^ 2 - (γ ^ 2 + ω_r ^ 2)) := by
    simpa [hs_norm_sq] using hsemi
  have hAQ := law3_angle_and_Q_of_semi hγ_nn hω₀_pos hωr_pos hΔ_nn hsemi'
  have hangle_Δ : 2 * γ / ‖s‖ ≤ Real.sqrt (1 + Δ) - 1 := by
    simpa [hR_norm] using hAQ.1
  have hsqrt_mono : Real.sqrt (1 + Δ) - 1 ≤ Real.sqrt (1 + Δ_mat) - 1 :=
    sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add le_rfl hΔ_le)) 1
  have hQ_Δ : Δ < 8 → 2 * γ / ω_r ≤ eigQCeiling Δ := fun h8 => by
    unfold eigQCeiling; exact hAQ.2 h8
  have hQ_mat : Δ_mat < 8 → 2 * γ / ω_r ≤ eigQCeiling Δ_mat := fun h8 => by
    unfold eigQCeiling
    have h1 : 0 ≤ γ ^ 2 + ω_r ^ 2 - ω₀ ^ 2 := sub_nonneg.mpr (hs_norm_sq ▸ hω₀_le_norm)
    have h2 : (1 + Δ) * ω₀ ^ 2 - (γ ^ 2 + ω_r ^ 2) ≤ (1 + Δ_mat) * ω₀ ^ 2 - (γ ^ 2 + ω_r ^ 2) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hΔ_le) (sq_nonneg ω₀)) _
    exact (law3_angle_and_Q_of_semi hγ_nn hω₀_pos hωr_pos (le_trans hΔ_nn hΔ_le)
      (le_trans hsemi' (mul_le_mul_of_nonneg_left h2 h1))).2 h8
  refine ⟨⟨hω₀_pos, hγ_nn, hγ_zero_iff, hΔ0_ωr⟩, hsemi, hsemi_iff,
    ⟨hω₀_le_norm, hnorm_le_Δ, hΔ_mono⟩, ⟨hγ_le_Δ, hγ_le_mat⟩,
    ⟨hangle_Δ, hsqrt_mono⟩, hQ_Δ, hQ_mat⟩

/-- **Theorem 5.1(3c) Strict Free-vs-Driven `Q⁻¹` Separation (100% unconditional):** -/
theorem thm_law3_free_vs_driven_separation (Δ : ℝ) (h0 : 0 < Δ) (h8 : Δ < 8) :
    peakCeiling Δ < eigQCeiling Δ := by
  unfold peakCeiling eigQCeiling
  set u : ℝ := Real.sqrt (1 + Δ)
  have hu_sq : u ^ 2 = 1 + Δ := Real.sq_sqrt (by linarith)
  have hu_gt1 : 1 < u := by
    have : Real.sqrt 1 < Real.sqrt (1 + Δ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    simpa using this
  have hu_lt3 : u < 3 := by
    have h1 : Real.sqrt (1 + Δ) < Real.sqrt 9 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hden_pos : 0 < 4 - (u - 1) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (4 - (u - 1) ^ 2) := Real.sqrt_pos.mpr hden_pos
  rw [div_lt_div_iff₀ (by positivity) hsqrt_pos]
  have hΔ_eq : Δ = (u - 1) * (u + 1) := by nlinarith [hu_sq]
  rw [hΔ_eq]
  have hsq_lt : ((u - 1) * (u + 1) * Real.sqrt (4 - (u - 1) ^ 2)) ^ 2 <
      (2 * (u - 1) * (2 * u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hden_pos.le]
    have hfactor : (2 * (u - 1) * (2 * u)) ^ 2 -
        ((u - 1) * (u + 1)) ^ 2 * (4 - (u - 1) ^ 2) =
        (u - 1) ^ 3 * (u ^ 3 + u ^ 2 + 11 * u + 3) := by ring
    have hpos : 0 < (u - 1) ^ 3 * (u ^ 3 + u ^ 2 + 11 * u + 3) := by
      have h1 : 0 < (u - 1) ^ 3 := by positivity
      have h2 : 0 < u ^ 3 + u ^ 2 + 11 * u + 3 := by positivity
      exact mul_pos h1 h2
    linarith
  nlinarith [mul_nonneg (by nlinarith : 0 ≤ (u - 1) * (u + 1)) hsqrt_pos.le,
    mul_nonneg (by linarith : 0 ≤ 2 * (u - 1)) (by linarith : 0 ≤ 2 * u)]

/-- **Theorem 5.1(4) Universal 3D `Δ = 8` Non-Overdamping Threshold and Exact 3D Cube Sharpness
(100% unconditional):** -/
theorem thm_law3_part4_delta8_threshold :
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
      cubeTheta Θ (Function.update x 0 Real.pi) = 0) := by
  -- Helper identity for Part 2
  have hdisc_id : ∀ (ω₀ Δ lam : ℝ), ω₀ ≠ 0 →
      monicCubicDisc lam ((1 + Δ) * ω₀ ^ 2) (lam * ω₀ ^ 2) =
        ω₀ ^ 6 * (-4 * (lam / ω₀) ^ 4 + (Δ ^ 2 + 20 * Δ - 8) * (lam / ω₀) ^ 2 -
          4 * (1 + Δ) ^ 3) := by
    intro ω₀ Δ lam hω₀
    unfold monicCubicDisc
    field_simp [hω₀]
    ring
  refine ⟨?_, hdisc_id, ?_, ?_, ?_, ?_⟩
  · -- Part 1: non-overdamping double-cone exclusion
    intro Δ_mat hnn hlt
    have h1 : Real.sqrt (1 + Δ_mat) < Real.sqrt 9 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · -- Part 3: subcritical exclusion (0 ≤ Δ < 8)
    intro ω₀ Δ lam hω₀ hΔ_nn hΔ_lt hlam
    rw [hdisc_id ω₀ Δ lam hω₀.ne']
    set y : ℝ := (lam / ω₀) ^ 2
    have hy4 : (lam / ω₀) ^ 4 = y ^ 2 := by unfold y; ring
    rw [hy4]
    have hy_pos : 0 < y := by positivity
    have hcomp : -4 * y ^ 2 + (Δ ^ 2 + 20 * Δ - 8) * y - 4 * (1 + Δ) ^ 3 =
        -4 * (y - (Δ ^ 2 + 20 * Δ - 8) / 8) ^ 2 + (1 / 16) * Δ * (Δ - 8) ^ 3 := by ring
    have hneg : -4 * y ^ 2 + (Δ ^ 2 + 20 * Δ - 8) * y - 4 * (1 + Δ) ^ 3 < 0 := by
      rcases eq_or_lt_of_le hΔ_nn with rfl | hΔ_pos
      · nlinarith
      · have hcube : (Δ - 8) ^ 3 < 0 := by nlinarith [sq_pos_of_neg (by linarith : Δ - 8 < 0)]
        have hterm : (1 / 16) * Δ * (Δ - 8) ^ 3 < 0 := by nlinarith
        have hsq : 0 ≤ (y - (Δ ^ 2 + 20 * Δ - 8) / 8) ^ 2 := sq_nonneg _
        linarith
    exact mul_neg_of_pos_of_neg (pow_pos hω₀ 6) hneg
  · -- Part 4: critical triple root at Δ = 8
    intro ω₀ s _
    unfold cubeCharPoly
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
    calc
      s ^ 3 + 3 * Real.sqrt 3 * ω₀ * s ^ 2 + (1 + 8) * ω₀ ^ 2 * s + 3 * Real.sqrt 3 * ω₀ * ω₀ ^ 2
          = s ^ 3 + 3 * (Real.sqrt 3 * ω₀) * s ^ 2 + 3 * (Real.sqrt 3 ^ 2 * ω₀ ^ 2) * s +
              (Real.sqrt 3 ^ 3 * ω₀ ^ 3) := by rw [h3, h3c]; ring
      _ = (s + Real.sqrt 3 * ω₀) ^ 3 := by ring
  · -- Part 5: supercritical genuine overdamping (Δ > 8)
    intro ω₀ Δ hω₀ hΔ8
    dsimp only
    set yStar : ℝ := (Δ ^ 2 + 20 * Δ - 8) / 8
    have hyStar_pos : 0 < yStar := by unfold yStar; nlinarith
    set lamStar : ℝ := ω₀ * Real.sqrt yStar
    have hlamStar_pos : 0 < lamStar := mul_pos hω₀ (Real.sqrt_pos.mpr hyStar_pos)
    have hlam_ratio_sq : (lamStar / ω₀) ^ 2 = yStar := by
      simp only [lamStar]
      rw [mul_div_cancel_left₀ _ hω₀.ne', Real.sq_sqrt hyStar_pos.le]
    have hdisc_val : monicCubicDisc lamStar ((1 + Δ) * ω₀ ^ 2) (lamStar * ω₀ ^ 2) =
        (1 / 16) * ω₀ ^ 6 * Δ * (Δ - 8) ^ 3 := by
      rw [hdisc_id ω₀ Δ lamStar hω₀.ne']
      have h4 : (lamStar / ω₀) ^ 4 = yStar ^ 2 := by
        calc (lamStar / ω₀) ^ 4 = ((lamStar / ω₀) ^ 2) ^ 2 := by ring
          _ = yStar ^ 2 := by rw [hlam_ratio_sq]
      rw [h4, hlam_ratio_sq]
      unfold yStar
      ring
    refine ⟨hlamStar_pos, hdisc_val, ?_⟩
    -- Prove existence of three distinct strictly negative real roots via critical points + IVT
    set b : ℝ := lamStar
    set c : ℝ := (1 + Δ) * ω₀ ^ 2
    set d : ℝ := lamStar * ω₀ ^ 2
    set P : ℝ → ℝ := cubeCharPoly ω₀ Δ lamStar
    have hP_cont : Continuous P := by
      unfold P cubeCharPoly
      fun_prop
    have hq2_pos : 0 < b ^ 2 - 3 * c := by
      have hb2 : b ^ 2 = ω₀ ^ 2 * yStar := by
        simp only [b, lamStar, mul_pow, Real.sq_sqrt hyStar_pos.le]
      rw [hb2]
      unfold yStar c
      have : ω₀ ^ 2 * ((Δ ^ 2 + 20 * Δ - 8) / 8) - 3 * ((1 + Δ) * ω₀ ^ 2) =
          ω₀ ^ 2 * ((Δ - 8) * (Δ + 4) / 8) := by ring
      rw [this]
      positivity
    set q : ℝ := Real.sqrt (b ^ 2 - 3 * c)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hq2_pos
    have hq_sq : q ^ 2 = b ^ 2 - 3 * c := Real.sq_sqrt hq2_pos.le
    have hq_lt_b : q < b := by
      have hc_pos : 0 < c := by unfold c; positivity
      have : q ^ 2 < b ^ 2 := by linarith
      nlinarith [hlamStar_pos, hq_pos]
    set s₁ : ℝ := (-b - q) / 3
    set s₂ : ℝ := (-b + q) / 3
    have hs₁_lt_s₂ : s₁ < s₂ := by unfold s₁ s₂; linarith
    have hs₂_neg : s₂ < 0 := by unfold s₂; linarith
    -- Exact algebraic product identity: 27 * P(s₁) * P(s₂) = -monicCubicDisc b c d
    have hprod_id : 27 * P s₁ * P s₂ = -monicCubicDisc b c d := by
      unfold P cubeCharPoly monicCubicDisc s₁ s₂
      change 27 * (((-b - q) / 3) ^ 3 + b * ((-b - q) / 3) ^ 2 + c * ((-b - q) / 3) + d) *
          (((-b + q) / 3) ^ 3 + b * ((-b + q) / 3) ^ 2 + c * ((-b + q) / 3) + d) = _
      have h1 : 27 * (((-b - q) / 3) ^ 3 + b * ((-b - q) / 3) ^ 2 + c * ((-b - q) / 3) + d) =
          2 * b ^ 3 - 9 * b * c + 27 * d + 2 * q ^ 3 := by
        nlinarith [hq_sq]
      have h2 : 27 * (((-b + q) / 3) ^ 3 + b * ((-b + q) / 3) ^ 2 + c * ((-b + q) / 3) + d) =
          2 * b ^ 3 - 9 * b * c + 27 * d - 2 * q ^ 3 := by
        nlinarith [hq_sq]
      have h3 : (2 * b ^ 3 - 9 * b * c + 27 * d) ^ 2 - 4 * (q ^ 2) ^ 3 =
          -27 * (b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d) := by
        rw [hq_sq]; ring
      have hmul : (27 * (((-b - q) / 3) ^ 3 + b * ((-b - q) / 3) ^ 2 + c * ((-b - q) / 3) + d)) *
          (27 * (((-b + q) / 3) ^ 3 + b * ((-b + q) / 3) ^ 2 + c * ((-b + q) / 3) + d)) =
          (2 * b ^ 3 - 9 * b * c + 27 * d) ^ 2 - 4 * (q ^ 2) ^ 3 := by
        rw [h1, h2]; ring
      linarith [hmul, h3]
    have hdiff_crit : P s₁ - P s₂ = (4 / 27) * q ^ 3 := by
      unfold P cubeCharPoly s₁ s₂
      change (((-b - q) / 3) ^ 3 + b * ((-b - q) / 3) ^ 2 + c * ((-b - q) / 3) + d) -
          (((-b + q) / 3) ^ 3 + b * ((-b + q) / 3) ^ 2 + c * ((-b + q) / 3) + d) = _
      nlinarith [hq_sq]
    have hdisc_pos : 0 < monicCubicDisc b c d := by
      rw [show monicCubicDisc b c d = (1 / 16) * ω₀ ^ 6 * Δ * (Δ - 8) ^ 3 from hdisc_val]
      have : 0 < Δ - 8 := by linarith
      positivity
    have hPs₁_gt_Ps₂ : P s₂ < P s₁ := by
      have : 0 < (4 / 27) * q ^ 3 := by positivity
      linarith
    have hPs₁_pos : 0 < P s₁ := by
      by_contra hle; push Not at hle
      have : P s₂ < 0 := by linarith
      have : 0 ≤ 27 * P s₁ * P s₂ := by nlinarith
      linarith
    have hPs₂_neg : P s₂ < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ 27 * P s₁ * P s₂ := by nlinarith
      linarith
    have hP0_pos : 0 < P 0 := by
      unfold P cubeCharPoly
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
      positivity
    -- Choose s₀ < s₁ with P(s₀) < 0
    set M : ℝ := max (1 - s₁) (b + c + d + 2)
    set s₀ : ℝ := -M
    have hM_ge1 : 1 ≤ M := le_trans (by linarith [hlamStar_pos, hq_pos] : 1 ≤ 1 - s₁) (le_max_left _ _)
    have hs₀_lt_s₁ : s₀ < s₁ := by
      have : 1 - s₁ ≤ M := le_max_left _ _
      linarith
    have hPs₀_neg : P s₀ < 0 := by
      unfold P cubeCharPoly
      change (-M) ^ 3 + b * (-M) ^ 2 + c * (-M) + d < 0
      have hM_big : b + c + d + 2 ≤ M := le_max_right _ _
      have hc_nn : 0 ≤ c := by unfold c; positivity
      have hd_nn : 0 ≤ d := by unfold d; positivity
      have hb_nn : 0 ≤ b := hlamStar_pos.le
      nlinarith [sq_nonneg M, sq_nonneg (M - 1)]
    -- Apply IVT on [s₀, s₁], [s₁, s₂], [s₂, 0]
    have hr1 : ∃ r₁ ∈ Set.Icc s₀ s₁, P r₁ = 0 :=
      intermediate_value_Icc hs₀_lt_s₁.le hP_cont.continuousOn ⟨hPs₀_neg.le, hPs₁_pos.le⟩
    have hr2 : ∃ r₂ ∈ Set.Icc s₁ s₂, P r₂ = 0 :=
      intermediate_value_Icc' hs₁_lt_s₂.le hP_cont.continuousOn ⟨hPs₂_neg.le, hPs₁_pos.le⟩
    have hr3 : ∃ r₃ ∈ Set.Icc s₂ 0, P r₃ = 0 :=
      intermediate_value_Icc hs₂_neg.le hP_cont.continuousOn ⟨hPs₂_neg.le, hP0_pos.le⟩
    obtain ⟨r₁, ⟨_, hr₁_le⟩, hr₁_zero⟩ := hr1
    obtain ⟨r₂, ⟨hr₂_ge, hr₂_le⟩, hr₂_zero⟩ := hr2
    obtain ⟨r₃, ⟨hr₃_ge, hr₃_le⟩, hr₃_zero⟩ := hr3
    have hr₁_ne : r₁ ≠ s₁ := fun h => by rw [h] at hr₁_zero; linarith
    have hr₂_ne1 : r₂ ≠ s₁ := fun h => by rw [h] at hr₂_zero; linarith
    have hr₂_ne2 : r₂ ≠ s₂ := fun h => by rw [h] at hr₂_zero; linarith
    have hr₃_ne2 : r₃ ≠ s₂ := fun h => by rw [h] at hr₃_zero; linarith
    have hr₃_ne0 : r₃ ≠ 0 := fun h => by rw [h] at hr₃_zero; linarith
    exact ⟨r₁, r₂, r₃,
      lt_trans (lt_of_le_of_ne hr₁_le hr₁_ne) (lt_of_le_of_ne hr₂_ge (Ne.symm hr₂_ne1)),
      lt_trans (lt_of_le_of_ne hr₂_le hr₂_ne2) (lt_of_le_of_ne hr₃_ge (Ne.symm hr₃_ne2)),
      lt_of_le_of_ne hr₃_le hr₃_ne0,
      hr₁_zero, hr₂_zero, hr₃_zero⟩
  · -- Part 6: 3D cube invariant PDE verification
    intro U Θ x
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfn : (fun t => cubeU U (Function.update x 0 t) 0) = fun t => U * Real.cos t := by
        ext t; simp [cubeU]
      rw [hfn]
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos (x 0)).const_mul U
    · have hfn : (fun t => cubeTheta Θ (Function.update x 0 t)) = fun t => Θ * Real.sin t := by
        ext t; simp [cubeTheta]
      rw [hfn]
      exact (Real.hasDerivAt_sin (x 0)).const_mul Θ
    · simp [cubeTheta, Real.sin_zero]
    · simp [cubeTheta, Real.sin_pi]

end ThermoelasticDamping.Proofs

end