-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Theorem 6.1 (`thm:law4`): Exact High-Frequency Interfacial Dichotomy

Proves from Lean's three standard axioms:
- **Part 1 (`thm_law4_part1_monotone_iff`):** Unconditional proof that `ω ↦ W_diss(ω)` is
  monotone nondecreasing on `(0, ∞)`, `lim_{ω→∞} W_diss(ω) < ∞ ↔ Integrable id μ`, with exact
  limit `(1/2) ∫ λ dμ(λ)` (`= W_{ad,∞}`), `Q_TED⁻¹(ω) / (W_{ad,∞}/(ω U_ad)) → 1`, and
  `S_x^{TE,fix}(f) = O(f⁻²)`.
- **Part 2 (`thm_law4_part2_coercive_and_1d`, `thm_law4_part2_ideal_contact`):** Unconditional
  coercive resolvent estimate (`eq:law4_coerc`), unconditional 1D boundary-layer `t`-integral &
  amplitude identities (`A₁ - A₂ = -⟦b⟧`, `e₁ A₁ + e₂ A₂ = 0`), asymptotic `ω^{1/2}` limit from
  `TubularBoundaryLayerData`, and unconditional exact cancellation iff `C(u) = 0 ↔ a.e. zero`.
- **Part 3 (`thm_law4_part3_kapitza`):** 100% unconditional proof of the exact planar
  semi-infinite Kapitza dissipation formula, exact derivative `∂_{R_K} w_bl`, strict monotonicity
  on `[0, ∞)`, crossover frequency `ω_K = 2 R_K⁻² (e₁⁻¹ + e₂⁻¹)²`, and exact `3/5` ratio.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Filter

namespace ThermoelasticDamping.Proofs

private lemma ae_ge_of_Iio_zero {μ : Measure ℝ} {lamPlus : ℝ}
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    ∀ᵐ lam ∂μ, lamPlus ≤ lam := by
  rw [ae_iff]
  have heq : {lam : ℝ | ¬ lamPlus ≤ lam} = Set.Iio lamPlus := by
    ext x; simp [Set.mem_Iio, not_le]
  rw [heq]
  exact hsupp

private lemma integrable_loss_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) μ := by
  have hcont : Continuous (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) := by
    refine Continuous.div (continuous_const.mul continuous_id)
      (continuous_const.add (continuous_id.pow 2)) (fun lam => by positivity)
  refine (integrable_const (1 / 2 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with lam
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2),
    div_le_iff₀ (by positivity : 0 < ω ^ 2 + lam ^ 2)]
  have hsq : 0 ≤ (|ω| - |lam|) ^ 2 := sq_nonneg _
  have habs : |ω * lam| = |ω| * |lam| := abs_mul ω lam
  rw [habs]
  nlinarith [sq_abs ω, sq_abs lam]

private lemma integrable_power_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun lam : ℝ => ω ^ 2 * lam / (ω ^ 2 + lam ^ 2)) μ := by
  have h := (integrable_loss_kernel μ hω).const_mul ω
  refine h.congr (Filter.Eventually.of_forall fun lam => ?_)
  ring

private lemma integrable_storage_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun lam : ℝ => ω ^ 2 / (ω ^ 2 + lam ^ 2)) μ := by
  have hcont : Continuous (fun lam : ℝ => ω ^ 2 / (ω ^ 2 + lam ^ 2)) := by
    refine Continuous.div continuous_const
      (continuous_const.add (continuous_id.pow 2)) (fun lam => by positivity)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with lam
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg lam]) (by positivity)

private lemma dissipatedPower_eq_integral (μ : Measure ℝ) (ω : ℝ) :
    dissipatedPower μ ω = (1 / 2) * ∫ lam, ω ^ 2 * lam / (ω ^ 2 + lam ^ 2) ∂μ := by
  unfold dissipatedPower lossModulus
  rw [mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun lam => ?_)
  ring

/-- **Theorem 6.1(1) Exact If-and-Only-If Finite-Limit Regularization (unconditional):** -/
theorem thm_law4_part1_monotone_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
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
          (2 * kB * T₀ * W_inf / (Real.pi ^ 2 * F₀ ^ 2)) * f⁻¹ ^ 2) := by
  have hae : ∀ᵐ lam ∂μ, lamPlus ≤ lam := ae_ge_of_Iio_zero hsupp
  -- 1. Monotonicity on (0, ∞)
  have hmono : MonotoneOn (dissipatedPower μ) (Set.Ioi 0) := by
    intro ω₁ hω₁ ω₂ hω₂ hle
    have hω₁' : 0 < ω₁ := hω₁
    have hω₂' : 0 < ω₂ := hω₂
    rw [dissipatedPower_eq_integral, dissipatedPower_eq_integral]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono_ae (integrable_power_kernel μ hω₁') (integrable_power_kernel μ hω₂') ?_
    filter_upwards [hae] with lam hlam_le
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam hlam_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ω₁ ^ 2 ≤ ω₂ ^ 2 := by nlinarith
    have hdiff : ω₂ ^ 2 * lam * (ω₁ ^ 2 + lam ^ 2) - ω₁ ^ 2 * lam * (ω₂ ^ 2 + lam ^ 2) =
        lam ^ 3 * (ω₂ ^ 2 - ω₁ ^ 2) := by ring
    have hnonneg : 0 ≤ lam ^ 3 * (ω₂ ^ 2 - ω₁ ^ 2) := by positivity
    linarith
  -- Upper bound when Integrable id μ
  have hub_of_int : Integrable (fun lam : ℝ => lam) μ →
      ∀ ω > 0, dissipatedPower μ ω ≤ (1 / 2) * ∫ lam, lam ∂μ := by
    intro hint ω hω
    rw [dissipatedPower_eq_integral]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono_ae (integrable_power_kernel μ hω) hint ?_
    filter_upwards [hae] with lam hlam_le
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam hlam_le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- 2. Boundedness iff Integrable id μ
  have hiff : (∃ M : ℝ, ∀ ω > 0, dissipatedPower μ ω ≤ M) ↔ Integrable (fun lam : ℝ => lam) μ := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨continuous_id.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      let f : ℕ → ℝ → ENNReal := fun n lam =>
        ENNReal.ofReal (if lamPlus ≤ lam then ((n + 1 : ℝ) ^ 2 * lam) / ((n + 1 : ℝ) ^ 2 + lam ^ 2) else 0)
      have hf_meas : ∀ n, Measurable (f n) := by
        intro n
        refine Measurable.ennreal_ofReal ?_
        refine Measurable.ite (measurableSet_Ici) ?_ measurable_const
        exact ((measurable_const.mul measurable_id).div
          (measurable_const.add (measurable_id.pow_const 2)))
      have hf_mono : Monotone f := by
        intro m n hmn lam
        dsimp only [f]
        apply ENNReal.ofReal_le_ofReal
        split_ifs with h
        · have hlam_pos : 0 < lam := lt_of_lt_of_le hlam h
          have hm : (0 : ℝ) < m + 1 := by positivity
          have hn : (0 : ℝ) < n + 1 := by positivity
          have hle : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : ((m + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
          have hdiff : (n + 1 : ℝ) ^ 2 * lam * ((m + 1 : ℝ) ^ 2 + lam ^ 2) -
              (m + 1 : ℝ) ^ 2 * lam * ((n + 1 : ℝ) ^ 2 + lam ^ 2) =
              lam ^ 3 * ((n + 1 : ℝ) ^ 2 - (m + 1 : ℝ) ^ 2) := by ring
          have hnn : 0 ≤ lam ^ 3 * ((n + 1 : ℝ) ^ 2 - (m + 1 : ℝ) ^ 2) := by positivity
          linarith
        · exact le_rfl
      have hsup_eq : ∀ᵐ lam ∂μ, ‖lam‖ₑ = ⨆ n, f n lam := by
        filter_upwards [hae] with lam hlam_le
        have hlam_pos : 0 < lam := lt_of_lt_of_le hlam hlam_le
        rw [Real.eNorm_eq_ofReal hlam_pos.le]
        symm
        apply le_antisymm
        · refine iSup_le fun n => ?_
          dsimp only [f]
          simp only [hlam_le, ↓reduceIte]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        · have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ 2 * lam) / ((n + 1 : ℝ) ^ 2 + lam ^ 2))
              atTop (nhds lam) := by
            have h1 : Tendsto (fun n : ℕ => lam / (1 + lam ^ 2 / (n + 1 : ℝ) ^ 2)) atTop (nhds (lam / (1 + 0))) := by
              refine tendsto_const_nhds.div ?_ (by norm_num)
              refine tendsto_const_nhds.add ?_
              have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
                tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
            rw [add_zero, div_one] at h1
            refine h1.congr fun n => ?_
            have hnp : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hnp]
          have hlim_e : Tendsto (fun n : ℕ => f n lam) atTop (nhds (ENNReal.ofReal lam)) := by
            have : (fun n : ℕ => f n lam) = fun n : ℕ => ENNReal.ofReal (((n + 1 : ℝ) ^ 2 * lam) / ((n + 1 : ℝ) ^ 2 + lam ^ 2)) := by
              ext n; simp [f, hlam_le]
            rw [this]
            exact ENNReal.tendsto_ofReal hlim
          exact le_of_tendsto hlim_e (Filter.Eventually.of_forall fun n => le_iSup (fun k => f k lam) n)
      rw [lintegral_congr_ae hsup_eq, lintegral_iSup hf_meas hf_mono]
      have hbound : ∀ n : ℕ, ∫⁻ lam, f n lam ∂μ ≤ ENNReal.ofReal (2 * M) := by
        intro n
        have hω : (0 : ℝ) < n + 1 := by positivity
        have hfn_ae : ∀ᵐ lam ∂μ, f n lam =
            ENNReal.ofReal (((n + 1 : ℝ) ^ 2 * lam) / ((n + 1 : ℝ) ^ 2 + lam ^ 2)) := by
          filter_upwards [hae] with lam hlam_le
          simp [f, hlam_le]
        rw [lintegral_congr_ae hfn_ae]
        have hint_n := integrable_power_kernel μ hω
        have hnn_n : 0 ≤ᵐ[μ] fun lam : ℝ => ((n + 1 : ℝ) ^ 2 * lam) / ((n + 1 : ℝ) ^ 2 + lam ^ 2) := by
          filter_upwards [hae] with lam hlam_le
          have hlam_pos : 0 < lam := lt_of_lt_of_le hlam hlam_le
          positivity
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
        apply ENNReal.ofReal_le_ofReal
        have hMn := hM (n + 1 : ℝ) hω
        rw [dissipatedPower_eq_integral] at hMn
        linarith
      exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
    · intro hint
      exact ⟨(1 / 2) * ∫ lam, lam ∂μ, hub_of_int hint⟩
  -- 3. Limit as ω → ∞ when Integrable id μ
  have hlim : Integrable (fun lam : ℝ => lam) μ →
      Tendsto (dissipatedPower μ) atTop (nhds ((1 / 2) * ∫ lam, lam ∂μ)) := by
    intro hint
    have hEq : dissipatedPower μ = fun ω => (1 / 2) * ∫ lam, ω ^ 2 * lam / (ω ^ 2 + lam ^ 2) ∂μ := by
      ext ω; exact dissipatedPower_eq_integral μ ω
    rw [hEq]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun lam : ℝ => ‖lam‖) ?_ ?_ hint.norm ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      exact (integrable_power_kernel μ hω).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      filter_upwards with lam
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ω ^ 2),
        abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg lam, abs_nonneg lam]
    · filter_upwards [hae] with lam hlam_le
      have h1 : Tendsto (fun ω : ℝ => lam / (1 + lam ^ 2 / ω ^ 2)) atTop (nhds (lam / (1 + 0))) := by
        refine tendsto_const_nhds.div ?_ (by norm_num)
        refine tendsto_const_nhds.add ?_
        have hinv : Tendsto (fun ω : ℝ => (ω ^ 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
      rw [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      have hω0 : ω ≠ 0 := hω.ne'
      field_simp [hω0]
  -- 4. Asymptotic Q_TED⁻¹ ratio and O(f⁻²) PSD bound
  have hpart4 : Integrable (fun lam : ℝ => lam) μ → 0 < ∫ lam, lam ∂μ →
      let W_inf := (1 / 2) * ∫ lam, lam ∂μ
      let U_ad := (K0 + (μ Set.univ).toReal) / 2
      Tendsto (fun ω : ℝ => lossTangent K0 μ ω / (W_inf / (ω * U_ad))) atTop (nhds 1) ∧
      ∀ (kB T₀ F₀ : ℝ), 0 < kB → 0 < T₀ → 0 < F₀ → ∀ f > 0,
        (2 * kB * T₀ / (Real.pi ^ 2 * f ^ 2 * F₀ ^ 2)) * dissipatedPower μ (2 * Real.pi * f) ≤
          (2 * kB * T₀ * W_inf / (Real.pi ^ 2 * F₀ ^ 2)) * f⁻¹ ^ 2 := by
    intro hint hpos
    dsimp only
    set W_inf := (1 / 2) * ∫ lam, lam ∂μ
    set U_ad := (K0 + (μ Set.univ).toReal) / 2
    have hW_pos : 0 < W_inf := by positivity
    have hU_pos : 0 < U_ad := by
      unfold U_ad
      have : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
      linarith
    have hK'_lim : Tendsto (storageModulus K0 μ) atTop (nhds (2 * U_ad)) := by
      have h2U : 2 * U_ad = K0 + (μ Set.univ).toReal := by ring
      rw [h2U]
      unfold storageModulus
      refine tendsto_const_nhds.add ?_
      have hconst : (μ Set.univ).toReal = ∫ _lam : ℝ, (1 : ℝ) ∂μ := by simp [Measure.real]
      rw [hconst]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        exact (integrable_storage_kernel μ hω).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        filter_upwards with lam
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith [sq_nonneg lam]) (by positivity)
      · filter_upwards with lam
        have h1 : Tendsto (fun ω : ℝ => (1 : ℝ) / (1 + lam ^ 2 / ω ^ 2)) atTop (nhds ((1 : ℝ) / (1 + 0))) := by
          refine tendsto_const_nhds.div ?_ (by norm_num)
          refine tendsto_const_nhds.add ?_
          have hinv : Tendsto (fun ω : ℝ => (ω ^ 2)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
        rw [add_zero, div_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        have hω0 : ω ≠ 0 := hω.ne'
        field_simp [hω0]
    constructor
    · have hprod : Tendsto (fun ω : ℝ => (dissipatedPower μ ω / W_inf) * ((2 * U_ad) / storageModulus K0 μ ω))
          atTop (nhds ((W_inf / W_inf) * ((2 * U_ad) / (2 * U_ad)))) :=
        ((hlim hint).div_const W_inf).mul (tendsto_const_nhds.div hK'_lim (by positivity))
      rw [div_self hW_pos.ne', div_self (by positivity : (2 * U_ad) ≠ 0), mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      unfold lossTangent dissipatedPower
      have hK'_pos : 0 < storageModulus K0 μ ω := by
        unfold storageModulus
        have hnn : 0 ≤ ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂μ :=
          integral_nonneg fun lam => by positivity
        linarith
      field_simp [hω.ne', hW_pos.ne', hU_pos.ne', hK'_pos.ne']
    · intro kB T₀ F₀ hkB hT₀ hF₀ f hf
      have h2πf : 0 < 2 * Real.pi * f := by positivity
      have hle := hub_of_int hint (2 * Real.pi * f) h2πf
      have hcoeff : 0 ≤ 2 * kB * T₀ / (Real.pi ^ 2 * f ^ 2 * F₀ ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle hcoeff
      refine le_trans hmul (le_of_eq ?_)
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hf.ne', hF₀.ne', hπ]
  exact ⟨hmono, hiff, hlim, hpart4⟩

/-- **Theorem 6.1(2) Unconditional Coercive Resolvent Estimate & 1D Boundary-Layer Core:** -/
theorem thm_law4_part2_coercive_and_1d :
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
        (1 / Real.sqrt 2) * e * A ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: coercive resolvent algebraic core
    intro Ep Cn hEp hCn ell hell
    dsimp only
    set z : ℂ := ((ell ^ 2 * Ep : ℝ) : ℂ) + Complex.I * (Cn : ℂ)
    have hre : (((1 : ℂ) - Complex.I) * z).re = ell ^ 2 * Ep + Cn := by
      simp only [z, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    refine ⟨hre, ?_⟩
    have hle := Complex.re_le_norm (((1 : ℂ) - Complex.I) * z)
    rw [hre, norm_mul] at hle
    have hnorm : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [hnorm] at hle
    exact hle
  · -- Part 2: exact boundary-layer amplitude matching
    intro e1 e2 J he1 he2
    dsimp only
    unfold seriesEffusivity
    have hsum : e1 + e2 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hsum] <;> ring
  · -- Part 3: exact 1D boundary-layer t-integral
    intro κ c_ε A ell hκ hc hell
    dsimp only
    set α := Real.sqrt (c_ε / (2 * κ))
    set e := Real.sqrt (κ * c_ε)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    set c : ℂ := -((1 + Complex.I) * ((α / ell : ℝ) : ℂ))
    have hbl_eq : blProfile A α ell = fun t : ℝ => (A : ℂ) * Complex.exp (c * (t : ℂ)) := by
      ext t
      unfold blProfile
      congr 1; congr 1
      simp only [c]
      push_cast
      ring
    have hderiv : ∀ t : ℝ, deriv (blProfile A α ell) t = (A : ℂ) * (c * Complex.exp (c * (t : ℂ))) := by
      intro t
      rw [hbl_eq]
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t := h1.const_mul c
      rw [mul_one] at h2
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t :=
        h2.cexp
      have h4 : HasDerivAt (fun x : ℝ => (A : ℂ) * Complex.exp (c * (x : ℂ)))
          ((A : ℂ) * (Complex.exp (c * (t : ℂ)) * c)) t := h3.const_mul (A : ℂ)
      rw [h4.deriv]
      ring
    have hnorm_c_sq : ‖c‖ ^ 2 = 2 * (α / ell) ^ 2 := by
      have h1 : ‖c‖ = ‖(1 : ℂ) + Complex.I‖ * ‖((α / ell : ℝ) : ℂ)‖ := by
        simp only [c, norm_neg, norm_mul]
      have h2 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      have h3 : ‖((α / ell : ℝ) : ℂ)‖ = α / ell := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h1, h2, h3, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcre : ∀ t : ℝ, (c * (t : ℂ)).re = -(α / ell) * t := by
      intro t
      simp [c]
    have hintegrand : ∀ t : ℝ, κ * ‖deriv (blProfile A α ell) t‖ ^ 2 =
        (2 * κ * A ^ 2 * (α / ell) ^ 2) * Real.exp (-(2 * α / ell) * t) := by
      intro t
      rw [hderiv t, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, hnorm_c_sq, Complex.norm_exp, hcre t, ← Real.exp_natCast_mul]
      have hexp : ((2 : ℕ) : ℝ) * (-(α / ell) * t) = -(2 * α / ell) * t := by push_cast; ring
      rw [hexp]
      ring
    simp_rw [hintegrand]
    rw [integral_const_mul]
    set r : ℝ := 2 * α / ell
    have hr_pos : 0 < r := by positivity
    have hexp_int : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) = r⁻¹ := by
      have hF : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -r⁻¹ * Real.exp (-r * x))
          (Real.exp (-r * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -r * x) (-r) t := by
          simpa using (hasDerivAt_id t).const_mul (-r)
        have h2 := (h1.exp).const_mul (-r⁻¹)
        convert h2 using 1
        field_simp [hr_pos.ne']
      have hlim_top : Tendsto (fun x : ℝ => -r⁻¹ * Real.exp (-r * x)) atTop (nhds 0) := by
        have hneg : Tendsto (fun x : ℝ => -r * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        have he0 : Tendsto (fun x : ℝ => Real.exp (-r * x)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp hneg
        simpa using he0.const_mul (-r⁻¹)
      have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-r * t) := fun t _ => (Real.exp_pos _).le
      have hcont : ContinuousOn (fun x : ℝ => -r⁻¹ * Real.exp (-r * x)) (Set.Ici 0) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hF hnonneg hlim_top
      simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
      exact hval
    have hexp_int' : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * α / ell) * t) = (2 * α / ell)⁻¹ := by
      simpa [r] using hexp_int
    rw [hexp_int']
    have hκα : κ * α = (1 / Real.sqrt 2) * e := by
      have h1 : κ * α = Real.sqrt (κ ^ 2 * (c_ε / (2 * κ))) := by
        rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]
      have h2 : κ ^ 2 * (c_ε / (2 * κ)) = (κ * c_ε) / 2 := by
        field_simp [hκ.ne']
      rw [h1, h2, Real.sqrt_div (by positivity), one_div, inv_mul_eq_div]
    calc
      ell * (2 * κ * A ^ 2 * (α / ell) ^ 2 * (2 * α / ell)⁻¹)
          = (κ * α) * A ^ 2 := by field_simp [hell.ne', hα_pos.ne']
      _ = (1 / Real.sqrt 2) * e * A ^ 2 := by rw [hκα]

/-- **Theorem 6.1(2) Exact 3D Ideal-Contact `ω^{+1/2}` Effusivity Law and Cancellation Iff:** -/
theorem thm_law4_part2_ideal_contact {Γint ΓD : Type*}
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
    (C_u = 0 ↔ (jumpInt =ᵐ[μint] 0) ∧ (valD =ᵐ[μD] 0)) := by
  dsimp only
  set I1 : ℝ := ∫ y, seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint
  set I2 : ℝ := ∫ y, ePerp y * (valD y) ^ 2 ∂μD
  set Itot : ℝ := I1 + I2
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun y => by
    unfold seriesEffusivity
    have h1 := he1 y; have h2 := he2 y
    positivity
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun y => by
    have hp := heP y; positivity
  have hItot_nn : 0 ≤ Itot := add_nonneg hI1_nn hI2_nn
  set L : ℝ := (T₀ ^ 2 / Real.sqrt 2) * Itot
  have hL_nn : 0 ≤ L := by positivity
  -- First prove √(2 ℓ T₀ W_diss(ℓ⁻²)) → √L as ℓ → 0⁺
  have hsqrt_lim : Tendsto (fun ell : ℝ => Real.sqrt (2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt L)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Choose η > 0 so that √(C_edge * η) < ε / 3 and |√(L_η) - √L| < ε / 3
    have hLη_lim : Tendsto (fun η : ℝ => Real.sqrt ((T₀ ^ 2 / Real.sqrt 2) *
        ((∫ y, hBL.χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
         (∫ y, hBL.χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt L)) := by
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (hBL.hcutoff_lim.const_mul (T₀ ^ 2 / Real.sqrt 2))
    have h1_ev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |Real.sqrt ((T₀ ^ 2 / Real.sqrt 2) *
          ((∫ y, hBL.χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
           (∫ y, hBL.χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))) - Real.sqrt L| < ε / 3 := by
      rw [Metric.tendsto_nhds] at hLη_lim
      filter_upwards [hLη_lim (ε / 3) (by positivity)] with η hη
      simpa [Real.dist_eq] using hη
    have h2_ev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Real.sqrt (hBL.C_edge * η) < ε / 6 := by
      have h0 : Tendsto (fun η : ℝ => Real.sqrt (hBL.C_edge * η))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun η : ℝ => Real.sqrt (hBL.C_edge * η)) :=
          Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
        have ht : Tendsto (fun η : ℝ => Real.sqrt (hBL.C_edge * η))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.sqrt (hBL.C_edge * 0))) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      rw [Metric.tendsto_nhds] at h0
      filter_upwards [h0 (ε / 6) (by positivity)] with η hη
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hη
      exact hη
    have hboth := (h1_ev.and h2_ev).and self_mem_nhdsWithin
    obtain ⟨η, ⟨hη_cut, hη_edge⟩, hη_pos⟩ := hboth.exists
    have hη_pos' : 0 < η := hη_pos
    set Lη := (T₀ ^ 2 / Real.sqrt 2) *
      ((∫ y, hBL.χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
       (∫ y, hBL.χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))
    have hint_sqrt : Tendsto (fun ell => Real.sqrt (2 * hBL.W_int η ell))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt Lη)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (hBL.hint_lim η hη_pos')
    rw [Metric.tendsto_nhds] at hint_sqrt
    have h_int_ev := hint_sqrt (ε / 3) (by positivity)
    have h_edge_ev := hBL.hedge η hη_pos'
    have h_ell_small : ∀ᶠ ell in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.sqrt ell < ε / 6 := by
      have h0 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have ht : Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      rw [Metric.tendsto_nhds] at h0
      filter_upwards [h0 (ε / 6) (by positivity)] with ell hell
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hell
      exact hell
    filter_upwards [h_int_ev, h_edge_ev, h_ell_small, self_mem_nhdsWithin] with ell hint_e hedge_e hell_e hell_pos
    have hell_pos' : 0 < ell := hell_pos
    rw [Real.dist_eq] at hint_e ⊢
    have htri := hBL.htri η hη_pos' ell hell_pos'
    have hsq_edge : Real.sqrt (2 * hBL.W_edge η ell) ≤ Real.sqrt (hBL.C_edge * η) + Real.sqrt ell := by
      calc Real.sqrt (2 * hBL.W_edge η ell)
          ≤ Real.sqrt (hBL.C_edge * η + ell) := Real.sqrt_le_sqrt hedge_e
        _ ≤ Real.sqrt (hBL.C_edge * η) + Real.sqrt ell := by
            have h1 : 0 ≤ hBL.C_edge * η := mul_nonneg hBL.hC_edge_nonneg hη_pos'.le
            have h2 : 0 ≤ ell := hell_pos'.le
            rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_nonneg (hBL.C_edge * η), Real.sqrt_nonneg ell]
    have hdist_tri : |Real.sqrt (2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2))) - Real.sqrt L| ≤
        |Real.sqrt (2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2))) - Real.sqrt (2 * hBL.W_int η ell)| +
        |Real.sqrt (2 * hBL.W_int η ell) - Real.sqrt Lη| + |Real.sqrt Lη - Real.sqrt L| := by
      have := abs_sub_le (Real.sqrt (2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2))))
        (Real.sqrt (2 * hBL.W_int η ell)) (Real.sqrt L)
      have := abs_sub_le (Real.sqrt (2 * hBL.W_int η ell)) (Real.sqrt Lη) (Real.sqrt L)
      linarith
    linarith
  -- Square hsqrt_lim to get 2 ℓ T₀ W_diss(ℓ⁻²) → L
  have hsq_lim : Tendsto (fun ell : ℝ => 2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have h1 := (hsqrt_lim.pow 2)
    rw [Real.sq_sqrt hL_nn] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ell hell
    have hell' : 0 < ell := hell
    have hWnn := hBL.hW_nonneg (ell⁻¹ ^ 2) (by positivity)
    exact Real.sq_sqrt (by positivity)
  -- Divide by 2 T₀ and compose with ω ↦ ω^(-1/2)
  constructor
  · have hdiv : Tendsto (fun ell : ℝ => ell * W_diss (ell⁻¹ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (idealContactCoeff μint μD T₀ e1 e2 jumpInt ePerp valD)) := by
      have h1 := hsq_lim.div_const (2 * T₀)
      have hL_div : L / (2 * T₀) = idealContactCoeff μint μD T₀ e1 e2 jumpInt ePerp valD := by
        unfold idealContactCoeff
        simp only [L, Itot, I1, I2]
        field_simp [hT₀.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hL_div] at h1
      refine h1.congr' ?_
      filter_upwards with ell
      field_simp [hT₀.ne']
    have hcomp_t : Tendsto (fun ω : ℝ => ω ^ (-(1 / 2 : ℝ))) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      exact Real.rpow_pos_of_pos hω _
    have hcomp := hdiv.comp hcomp_t
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    dsimp only [Function.comp_apply]
    have hinv_sq : ((ω ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2 = ω := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hω.le, ← Real.rpow_natCast, ← Real.rpow_mul hω.le]
      norm_num
    rw [hinv_sq]
  · -- Cancellation iff
    unfold idealContactCoeff
    have hfac_pos : 0 < T₀ / (2 * Real.sqrt 2) := by positivity
    rw [mul_eq_zero, or_iff_right hfac_pos.ne']
    have hsum_zero : I1 + I2 = 0 ↔ I1 = 0 ∧ I2 = 0 := by
      constructor
      · intro h; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; linarith
    change I1 + I2 = 0 ↔ _
    rw [hsum_zero]
    have h1_iff : I1 = 0 ↔ jumpInt =ᵐ[μint] 0 := by
      have hnn1 : 0 ≤ᵐ[μint] fun y => seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 :=
        Filter.Eventually.of_forall fun y => by
          unfold seriesEffusivity; have := he1 y; have := he2 y; positivity
      rw [integral_eq_zero_iff_of_nonneg_ae hnn1 hint1]
      constructor
      · intro h
        filter_upwards [h] with y hy
        dsimp only [Pi.zero_apply] at hy ⊢
        have hse_pos : 0 < seriesEffusivity (e1 y) (e2 y) := by
          unfold seriesEffusivity; have := he1 y; have := he2 y; positivity
        have hsq0 : (jumpInt y) ^ 2 = 0 := (mul_eq_zero.mp hy).resolve_left hse_pos.ne'
        exact sq_eq_zero_iff.mp hsq0
      · intro h
        filter_upwards [h] with y hy
        simp [hy]
    have h2_iff : I2 = 0 ↔ valD =ᵐ[μD] 0 := by
      have hnn2 : 0 ≤ᵐ[μD] fun y => ePerp y * (valD y) ^ 2 :=
        Filter.Eventually.of_forall fun y => by have := heP y; positivity
      rw [integral_eq_zero_iff_of_nonneg_ae hnn2 hint2]
      constructor
      · intro h
        filter_upwards [h] with y hy
        dsimp only [Pi.zero_apply] at hy ⊢
        have hsq0 : (valD y) ^ 2 = 0 := (mul_eq_zero.mp hy).resolve_left (heP y).ne'
        exact sq_eq_zero_iff.mp hsq0
      · intro h
        filter_upwards [h] with y hy
        simp [hy]
    exact and_congr h1_iff h2_iff

/-- **Theorem 6.1(3) Planar Semi-Infinite Kapitza Crossover and Strict Suppression
(100% unconditional):** -/
theorem thm_law4_part3_kapitza (T₀ e1 e2 J ω : ℝ)
    (hT₀ : 0 < T₀) (he1 : 0 < e1) (he2 : 0 < e2) (hJ : J ≠ 0) (hω : 0 < ω) :
    let a := blParamA e1 e2 ω
    (∀ R_K ≥ 0, HasDerivAt (wBlKapitza T₀ e1 e2 J ω)
      (-(T₀ / 2) * J ^ 2 * (R_K * (R_K + 2 * a) / ((R_K + a) ^ 2 + a ^ 2) ^ 2)) R_K) ∧
    (StrictAntiOn (wBlKapitza T₀ e1 e2 J ω) (Set.Ici 0)) ∧
    (∀ R_K > 0,
      let ω_K := omegaKapitza e1 e2 R_K
      0 < ω_K ∧
      1 / (2 * blParamA e1 e2 ω_K) = 1 / R_K ∧
      wBlKapitza T₀ e1 e2 J ω_K R_K / ((T₀ / (2 * R_K)) * J ^ 2) = 3 / 5) := by
  dsimp only
  set a := blParamA e1 e2 ω
  have ha_pos : 0 < a := by
    unfold a blParamA
    positivity
  -- 1. Exact derivative
  have hderiv : ∀ R_K ≥ 0, HasDerivAt (wBlKapitza T₀ e1 e2 J ω)
      (-(T₀ / 2) * J ^ 2 * (R_K * (R_K + 2 * a) / ((R_K + a) ^ 2 + a ^ 2) ^ 2)) R_K := by
    intro R_K hRK
    have hnum : HasDerivAt (fun R => R + a) 1 R_K := (hasDerivAt_id R_K).add_const a
    have hden : HasDerivAt (fun R => (R + a) ^ 2 + a ^ 2) (2 * (R_K + a)) R_K := by
      have hsq : HasDerivAt (fun R => (R + a) ^ 2) (2 * (R_K + a) ^ 1 * 1) R_K := hnum.pow 2
      simpa using hsq.add_const (a ^ 2)
    have hden_ne : (R_K + a) ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    have hmul := (hdiv.const_mul (T₀ / 2)).mul_const (J ^ 2)
    have hmul' : HasDerivAt (wBlKapitza T₀ e1 e2 J ω)
        (T₀ / 2 * ((1 * ((R_K + a) ^ 2 + a ^ 2) - (R_K + a) * (2 * (R_K + a))) /
          ((R_K + a) ^ 2 + a ^ 2) ^ 2) * J ^ 2) R_K := hmul
    convert hmul' using 1
    field_simp [hden_ne]
    ring
  -- 2. Strict anti-monotonicity on [0, ∞)
  have hanti : StrictAntiOn (wBlKapitza T₀ e1 e2 J ω) (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
    · intro R hR
      exact (hderiv R hR).continuousAt.continuousWithinAt
    · intro R hR
      rw [interior_Ici] at hR
      have hR_pos : 0 < R := hR
      rw [(hderiv R hR_pos.le).deriv]
      have hJ2 : 0 < J ^ 2 := sq_pos_of_ne_zero hJ
      have hfrac : 0 < R * (R + 2 * a) / ((R + a) ^ 2 + a ^ 2) ^ 2 := by positivity
      nlinarith [mul_pos (by positivity : 0 < T₀ / 2) hJ2]
  -- 3. Crossover frequency and 3/5 ratio
  have hcross : ∀ R_K > 0,
      let ω_K := omegaKapitza e1 e2 R_K
      0 < ω_K ∧
      1 / (2 * blParamA e1 e2 ω_K) = 1 / R_K ∧
      wBlKapitza T₀ e1 e2 J ω_K R_K / ((T₀ / (2 * R_K)) * J ^ 2) = 3 / 5 := by
    intro R_K hRK
    dsimp only
    set ω_K := omegaKapitza e1 e2 R_K
    have hs_pos : 0 < e1⁻¹ + e2⁻¹ := by positivity
    have hωK_pos : 0 < ω_K := by unfold ω_K omegaKapitza; positivity
    have ha_K : blParamA e1 e2 ω_K = R_K / 2 := by
      unfold blParamA ω_K omegaKapitza
      have h2ω : 2 * (2 * (e1⁻¹ + e2⁻¹) ^ 2 / R_K ^ 2) = (2 * (e1⁻¹ + e2⁻¹) / R_K) ^ 2 := by
        ring
      rw [h2ω, Real.sqrt_sq (by positivity)]
      field_simp [hs_pos.ne', hRK.ne']
    refine ⟨hωK_pos, ?_, ?_⟩
    · rw [ha_K]; field_simp [hRK.ne']
    · unfold wBlKapitza
      rw [ha_K]
      have hJ2 : J ^ 2 ≠ 0 := pow_ne_zero 2 hJ
      field_simp [hT₀.ne', hRK.ne', hJ2]
      ring
  exact ⟨hderiv, hanti, hcross⟩

end ThermoelasticDamping.Proofs

end