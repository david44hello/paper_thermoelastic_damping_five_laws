-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import ThermoelasticDamping.Proofs.LaxMilgramAndSchur
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Broadband Sum Rules via Tonelli and Right-Half-Plane Cauchy–Goursat Contour (`thm:law1`(2a,2b))

Proves unconditionally from Lean's three standard axioms (using Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` via `s = exp w` on
`[log ε, log R] × [-π/2, π/2]` — zero external Cauchy axioms or hypotheses!):
1. `rhp_contour_sum_rule`: general right-half-plane indented-semicircle sum rule for any
   holomorphic function `F` on `{Re s > -δ}` with `F(-iω) = conj(F(iω))`, `F(s) → F₀ ∈ ℝ` near `0`,
   and uniform outer-arc convergence `F(s) → F_∞ ∈ ℝ` as `|s| → ∞`, `Re s ≥ 0`.
2. `thm_law1_part2a_linear`: exact linear sum rule `(2/π) ∫_{ω > 0} K''(ω)/ω dω = μ(univ)`.
3. `thm_law1_part2a_log`: exact logarithmic sum rule
   `(2/π) ∫_{ω > 0} arctan(Q_TED⁻¹(ω))/ω dω = log(1 + Δ_diss)`.
4. `thm_law1_part2b_compliance_and_variance`: fully coupled quasistatic compliance log sum rule
   and Levin FDT mirror-variance conservation `∫_0^∞ S_x^{TE}(f) df = (k_B T₀ / F₀²)(J₀ - J_ad)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Filter

namespace ThermoelasticDamping.Proofs

private lemma contour_ae_ge {μ : Measure ℝ} {lamPlus : ℝ} (hsupp : μ (Set.Iio lamPlus) = 0) :
    ∀ᵐ lam ∂μ, lamPlus ≤ lam := by
  rw [ae_iff]
  have heq : {lam : ℝ | ¬ lamPlus ≤ lam} = Set.Iio lamPlus := by
    ext x; simp [Set.mem_Iio, not_le]
  rw [heq]
  exact hsupp

private lemma complex_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlt1 : -(Real.pi / 2) < Complex.arg z := (abs_lt.mp habs).1
  have hlt2 : Complex.arg z < Real.pi / 2 := (abs_lt.mp habs).2
  rw [← Complex.tan_arg z, Real.arctan_tan hlt1 hlt2]

private lemma complex_arg_conj_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg (starRingEnd ℂ z) = -Complex.arg z := by
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hne : Complex.arg z ≠ Real.pi := by
    have := (abs_lt.mp habs).2
    linarith [Real.pi_pos]
  rw [Complex.arg_conj]
  simp [hne]

private lemma clm_add_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (x : E) :
    (A + B) x = A x + B x := rfl

private lemma clm_sub_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (x : E) :
    (A - B) x = A x - B x := rfl

private lemma clm_smul_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (A : E →L[ℂ] F) (x : E) :
    (c • A) x = c • A x := rfl

private lemma complex_re_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma complex_im_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
  (Complex.imCLM.integral_comp_comm hf).symm

private lemma clm_neg_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) (x : E) :
    (-A) x = -(A x) := rfl

private lemma exp_I_mul_re (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero]
  ring

private lemma lintegral_iUnion_monotone {s : ℕ → Set ℝ} (hmono : Monotone s)
    (hmeas : ∀ n, MeasurableSet (s n)) (f : ℝ → ENNReal) (hf : AEMeasurable f (volume.restrict (⋃ n, s n))) :
    ∫⁻ x in ⋃ n, s n, f x = ⨆ n, ∫⁻ x in s n, f x := by
  have h1 : ∀ n, ∫⁻ x in s n, f x = ∫⁻ x, (s n).indicator f x :=
    fun n => (MeasureTheory.lintegral_indicator (hmeas n) f).symm
  have h2 : ∫⁻ x in ⋃ n, s n, f x = ∫⁻ x, (⋃ n, s n).indicator f x :=
    (MeasureTheory.lintegral_indicator (MeasurableSet.iUnion hmeas) f).symm
  rw [h2]
  simp_rw [h1]
  have hsup : (⋃ n, s n).indicator f = fun x => ⨆ n, (s n).indicator f x := by
    ext x
    by_cases hx : x ∈ ⋃ n, s n
    · rw [Set.indicator_of_mem hx]
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
      apply le_antisymm
      · refine le_trans ?_ (le_iSup (fun n => (s n).indicator f x) n₀)
        rw [Set.indicator_of_mem hn₀]
      · refine iSup_le fun n => ?_
        by_cases hxn : x ∈ s n
        · rw [Set.indicator_of_mem hxn]
        · rw [Set.indicator_of_notMem hxn]; exact bot_le
    · rw [Set.indicator_of_notMem hx]
      symm
      apply le_antisymm _ bot_le
      refine iSup_le fun n => ?_
      have hxn : x ∉ s n := fun h => hx (Set.mem_iUnion.mpr ⟨n, h⟩)
      rw [Set.indicator_of_notMem hxn]
      exact le_rfl
  rw [hsup]
  have hmono_f : Monotone (fun n x => (s n).indicator f x) := by
    intro m n hmn x
    dsimp only
    by_cases hxm : x ∈ s m
    · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem (hmono hmn hxm)]
    · rw [Set.indicator_of_notMem hxm]; exact bot_le
  have hmeas_ind : ∀ n, AEMeasurable ((s n).indicator f) volume := by
    intro n
    have hsub : s n ⊆ ⋃ k, s k := Set.subset_iUnion s n
    have hrest : AEMeasurable f (volume.restrict (s n)) := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (aemeasurable_indicator_iff (hmeas n)).mpr hrest
  exact MeasureTheory.lintegral_iSup' hmeas_ind (Filter.Eventually.of_forall fun x => fun m n hmn => hmono_f hmn x)

/-- **General Right-Half-Plane Cauchy Contour Sum Rule (unconditional in Mathlib):** -/
theorem rhp_contour_sum_rule (F : ℂ → ℂ) (δ F0 Finf : ℝ) (hδ : 0 < δ)
    (hholo : DifferentiableOn ℂ F {s : ℂ | -δ < s.re})
    (hconj : ∀ ω : ℝ, 0 < ω → F (-(Complex.I * (ω : ℂ))) = star (F (Complex.I * (ω : ℂ))))
    (hnonneg : ∀ ω : ℝ, 0 < ω → 0 ≤ (F (Complex.I * (ω : ℂ))).im)
    (hlim0 : ∀ ε > 0, ∃ r > 0, ∀ (ρ θ : ℝ), 0 < ρ → ρ < r →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (F0 : ℂ)‖ < ε)
    (hlimInf : ∀ ε > 0, ∃ R0 > 0, ∀ (R θ : ℝ), R0 < R →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (Finf : ℂ)‖ < ε) :
    IntegrableOn (fun ω : ℝ => (F (Complex.I * (ω : ℂ))).im / ω) (Set.Ioi 0) ∧
      (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), (F (Complex.I * (ω : ℂ))).im / ω = Finf - F0 := by
  set g : ℝ → ℝ := fun ω => (F (Complex.I * (ω : ℂ))).im / ω
  have hF_cont_Ioi : ContinuousOn (fun ω : ℝ => F (Complex.I * (ω : ℂ))) (Set.Ioi 0) := by
    refine hholo.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn ?_
    intro ω _
    change -δ < (Complex.I * (ω : ℂ)).re
    simp [hδ]
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine (Complex.continuous_im.comp_continuousOn hF_cont_Ioi).div continuousOn_id ?_
    intro ω hω
    exact (show (0 : ℝ) < ω from hω).ne'
  -- Key finite-annulus identity from Cauchy–Goursat on [log ρ, log R] × [-π/2, π/2]
  have hannulus : ∀ (ρ R : ℝ), 0 < ρ → ρ < R →
      2 * (∫ ω in ρ..R, g ω) =
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) -
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) := by
    intro ρ R hρ hρR
    have hR : 0 < R := lt_trans hρ hρR
    set z : ℂ := ⟨Real.log ρ, -(Real.pi / 2)⟩
    set w : ℂ := ⟨Real.log R, Real.pi / 2⟩
    have hG_diff : DifferentiableOn ℂ (fun u : ℂ => F (Complex.exp u))
        (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
      refine hholo.comp Complex.differentiable_exp.differentiableOn ?_
      intro u hu
      change -δ < (Complex.exp u).re
      rw [Complex.exp_re]
      have hcos_nn : 0 ≤ Real.cos u.im := by
        have him : u.im ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
          simpa [z, w, Set.uIcc_of_le hle] using hu.2
        exact Real.cos_nonneg_of_mem_Icc him
      have hprod_nn : 0 ≤ Real.exp u.re * Real.cos u.im :=
        mul_nonneg (Real.exp_pos _).le hcos_nn
      linarith
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun u : ℂ => F (Complex.exp u)) z w hG_diff
    have hpi_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hlog_le : Real.log ρ ≤ Real.log R := Real.log_le_log hρ hρR.le
    -- Simplify horizontal and vertical edges
    have hexp_bot : ∀ x : ℝ, Complex.exp ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) =
        -(Complex.I * ((Real.exp x : ℝ) : ℂ)) := by
      intro x
      rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hexp_top : ∀ x : ℝ, Complex.exp ((x : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) =
        Complex.I * ((Real.exp x : ℝ) : ℂ) := by
      intro x
      rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hexp_right : ∀ y : ℝ, Complex.exp ((Real.log R : ℂ) + (y : ℂ) * Complex.I) =
        (R : ℂ) * Complex.exp (Complex.I * (y : ℂ)) := by
      intro y
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, mul_comm (y : ℂ) Complex.I]
    have hexp_left : ∀ y : ℝ, Complex.exp ((Real.log ρ : ℂ) + (y : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp (Complex.I * (y : ℂ)) := by
      intro y
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, mul_comm (y : ℂ) Complex.I]
    -- Continuity on horizontal edges
    have hbot_int : IntervalIntegrable (fun x : ℝ => F (-(Complex.I * ((Real.exp x : ℝ) : ℂ))))
        volume (Real.log ρ) (Real.log R) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hholo.continuousOn.comp ?_ ?_
      · exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)).neg.continuousOn
      · intro x _; change -δ < (-(Complex.I * ((Real.exp x : ℝ) : ℂ))).re; simp [hδ]
    have htop_int : IntervalIntegrable (fun x : ℝ => F (Complex.I * ((Real.exp x : ℝ) : ℂ)))
        volume (Real.log ρ) (Real.log R) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hholo.continuousOn.comp ?_ ?_
      · exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)).continuousOn
      · intro x _; change -δ < (Complex.I * ((Real.exp x : ℝ) : ℂ)).re; simp [hδ]
    -- Take imaginary part of Cauchy identity
    have him0 := congr_arg Complex.im hcauchy
    simp only [z, w, Complex.sub_im, Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at him0
    -- Rewrite horizontal difference using hconj
    have hhoriz : (∫ x in Real.log ρ..Real.log R, F (Complex.exp ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I))) -
        (∫ x in Real.log ρ..Real.log R, F (Complex.exp ((x : ℂ) + (Real.pi / 2 : ℝ) * Complex.I))) =
        (-2 : ℂ) * Complex.I * ∫ x in Real.log ρ..Real.log R,
          ((F (Complex.I * ((Real.exp x : ℝ) : ℂ))).im : ℂ) := by
      simp_rw [hexp_bot, hexp_top]
      rw [← intervalIntegral.integral_sub hbot_int htop_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hconj (Real.exp x) (Real.exp_pos x)]
      apply Complex.ext <;> simp <;> ring
    have hhoriz_im : ((∫ x in Real.log ρ..Real.log R, F (Complex.exp ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I))) -
        (∫ x in Real.log ρ..Real.log R, F (Complex.exp ((x : ℂ) + (Real.pi / 2 : ℝ) * Complex.I)))).im =
        -2 * ∫ x in Real.log ρ..Real.log R, (F (Complex.I * ((Real.exp x : ℝ) : ℂ))).im := by
      rw [hhoriz]
      have hof : ∫ x in Real.log ρ..Real.log R, ((F (Complex.I * ((Real.exp x : ℝ) : ℂ))).im : ℂ) =
          ((∫ x in Real.log ρ..Real.log R, (F (Complex.I * ((Real.exp x : ℝ) : ℂ))).im : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      rw [hof]
      simp
    have hR_int : IntervalIntegrable (fun y : ℝ => F ((R : ℂ) * Complex.exp (Complex.I * (y : ℂ))))
        volume (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hholo.continuousOn.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn ?_
      intro y hy
      rw [Set.uIcc_of_le hpi_le] at hy
      change -δ < ((R : ℂ) * Complex.exp (Complex.I * (y : ℂ))).re
      rw [exp_I_mul_re]
      have : 0 ≤ R * Real.cos y := mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc hy)
      linarith
    have hρ_int : IntervalIntegrable (fun y : ℝ => F ((ρ : ℂ) * Complex.exp (Complex.I * (y : ℂ))))
        volume (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hholo.continuousOn.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn ?_
      intro y hy
      rw [Set.uIcc_of_le hpi_le] at hy
      change -δ < ((ρ : ℂ) * Complex.exp (Complex.I * (y : ℂ))).re
      rw [exp_I_mul_re]
      have : 0 ≤ ρ * Real.cos y := mul_nonneg hρ.le (Real.cos_nonneg_of_mem_Icc hy)
      linarith
    have hre_R : (∫ y in (-(Real.pi / 2))..(Real.pi / 2),
        F (Complex.exp ((Real.log R : ℂ) + (y : ℂ) * Complex.I))).re =
        ∫ y in (-(Real.pi / 2))..(Real.pi / 2),
          (F ((R : ℂ) * Complex.exp (Complex.I * (y : ℂ)))).re := by
      simp_rw [hexp_right]
      exact (Complex.reCLM.intervalIntegral_comp_comm hR_int).symm
    have hre_ρ : (∫ y in (-(Real.pi / 2))..(Real.pi / 2),
        F (Complex.exp ((Real.log ρ : ℂ) + (y : ℂ) * Complex.I))).re =
        ∫ y in (-(Real.pi / 2))..(Real.pi / 2),
          (F ((ρ : ℂ) * Complex.exp (Complex.I * (y : ℂ)))).re := by
      simp_rw [hexp_left]
      exact (Complex.reCLM.intervalIntegral_comp_comm hρ_int).symm
    -- Change of variables ω = exp x on [log ρ, log R]
    have hcov : ∫ x in Real.log ρ..Real.log R, (F (Complex.I * ((Real.exp x : ℝ) : ℂ))).im =
        ∫ ω in ρ..R, g ω := by
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := Real.log ρ) (b := Real.log R)
        (f := Real.exp) (f' := Real.exp) (g := g)
        (fun x _ => Real.hasDerivAt_exp x)
        Real.continuous_exp.continuousOn
        (hg_cont.mono (by
          rintro y ⟨x, _, rfl⟩
          exact Real.exp_pos x))
      rw [Real.exp_log hρ, Real.exp_log hR] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Function.comp_apply, g]
      have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      field_simp [hexp_ne]
    rw [hre_R, hre_ρ] at him0
    have hsub_im : (∫ x in Real.log ρ..Real.log R, F (Complex.exp ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I))).im -
        (∫ x in Real.log ρ..Real.log R, F (Complex.exp ((x : ℂ) + (Real.pi / 2 : ℝ) * Complex.I))).im =
        -2 * ∫ ω in ρ..R, g ω := by
      rw [← hcov, ← hhoriz_im, Complex.sub_im]
    linarith
  -- Uniform arc limits for ∫_{-π/2}^{π/2} Re(F(ρ e^{iθ})) dθ → π F0 and ∫ Re(F(R e^{iθ})) dθ → π Finf
  have harc_R : Tendsto (fun R : ℝ =>
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
      atTop (nhds (Real.pi * Finf)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R0, hR0, hbound⟩ := hlimInf (ε / (2 * Real.pi)) (by positivity)
    filter_upwards [eventually_gt_atTop (max R0 1)] with R hR
    have hR_gt : R0 < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hR_pos : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) hR)
    have hpi_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hconst_int : ∫ _θ in (-(Real.pi / 2))..(Real.pi / 2), Finf = Real.pi * Finf := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [Real.dist_eq, ← hconst_int]
    have hR_int : IntervalIntegrable (fun θ : ℝ =>
        (F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) volume (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine Complex.continuous_re.comp_continuousOn (hholo.continuousOn.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn ?_)
      intro y hy
      rw [Set.uIcc_of_le hpi_le] at hy
      change -δ < ((R : ℂ) * Complex.exp (Complex.I * (y : ℂ))).re
      rw [exp_I_mul_re]
      have : 0 ≤ R * Real.cos y := mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hy)
      linarith
    rw [← intervalIntegral.integral_sub hR_int intervalIntegrable_const]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2))
      (b := Real.pi / 2) (C := ε / (2 * Real.pi))
      (f := fun θ => (F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re - Finf) ?_
    · rw [Real.norm_eq_abs] at hnorm
      have hlen : |Real.pi / 2 - -(Real.pi / 2)| = Real.pi := by
        rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
      rw [hlen] at hnorm
      have hhalf : ε / (2 * Real.pi) * Real.pi = ε / 2 := by field_simp [Real.pi_ne_zero]
      linarith
    · intro θ hθ
      rw [Set.uIoc_of_le hpi_le] at hθ
      have hmem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
      have hb := hbound R θ hR_gt hmem
      have hre : ‖(F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re - Finf‖ ≤
          ‖F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (Finf : ℂ)‖ := by
        have := Complex.abs_re_le_norm (F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (Finf : ℂ))
        simpa [Real.norm_eq_abs] using this
      exact le_trans hre hb.le
  have harc_ρ : Tendsto (fun ρ : ℝ =>
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * F0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, hr, hbound⟩ := hlim0 (ε / (2 * Real.pi)) (by positivity)
    have hev : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ρ ∧ ρ < r := by
      have h1 : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ρ := self_mem_nhdsWithin
      have h2 : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ρ < r :=
        nhdsWithin_le_nhds (Iio_mem_nhds hr)
      exact h1.and h2
    filter_upwards [hev] with ρ ⟨hρ_pos, hρ_lt⟩
    have hpi_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hconst_int : ∫ _θ in (-(Real.pi / 2))..(Real.pi / 2), F0 = Real.pi * F0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [Real.dist_eq, ← hconst_int]
    have hρ_int : IntervalIntegrable (fun θ : ℝ =>
        (F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) volume (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine Complex.continuous_re.comp_continuousOn (hholo.continuousOn.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn ?_)
      intro y hy
      rw [Set.uIcc_of_le hpi_le] at hy
      change -δ < ((ρ : ℂ) * Complex.exp (Complex.I * (y : ℂ))).re
      rw [exp_I_mul_re]
      have : 0 ≤ ρ * Real.cos y := mul_nonneg hρ_pos.le (Real.cos_nonneg_of_mem_Icc hy)
      linarith
    rw [← intervalIntegral.integral_sub hρ_int intervalIntegrable_const]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2))
      (b := Real.pi / 2) (C := ε / (2 * Real.pi))
      (f := fun θ => (F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re - F0) ?_
    · rw [Real.norm_eq_abs] at hnorm
      have hlen : |Real.pi / 2 - -(Real.pi / 2)| = Real.pi := by
        rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
      rw [hlen] at hnorm
      have hhalf : ε / (2 * Real.pi) * Real.pi = ε / 2 := by field_simp [Real.pi_ne_zero]
      linarith
    · intro θ hθ
      rw [Set.uIoc_of_le hpi_le] at hθ
      have hmem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
      have hb := hbound ρ θ hρ_pos hρ_lt hmem
      have hre : ‖(F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re - F0‖ ≤
          ‖F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (F0 : ℂ)‖ := by
        have := Complex.abs_re_le_norm (F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (F0 : ℂ))
        simpa [Real.norm_eq_abs] using this
      exact le_trans hre hb.le
  -- Now use monotone convergence on the exhausting sequence Ioc (1/(n+2)) (n+2) of Set.Ioi 0
  have hseq_lim : Tendsto (fun n : ℕ => ∫ ω in ((n + 2 : ℝ)⁻¹)..(n + 2 : ℝ), g ω)
      atTop (nhds ((Real.pi / 2) * (Finf - F0))) := by
    have hρ_seq : Tendsto (fun n : ℕ => ((n + 2 : ℝ)⁻¹)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
    have hR_seq : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsub := ((harc_R.comp hR_seq).sub (harc_ρ.comp hρ_seq)).div_const 2
    have hlim_eq : (Real.pi * Finf - Real.pi * F0) / 2 = (Real.pi / 2) * (Finf - F0) := by ring
    rw [hlim_eq] at hsub
    refine hsub.congr fun n => ?_
    have h1 : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
    have h2 : (n + 2 : ℝ)⁻¹ < (n + 2 : ℝ) := by
      have hn : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv : (n + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
      linarith
    have ha := hannulus _ _ h1 h2
    dsimp only [Function.comp_apply]
    linarith
  have hg_nn : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ g ω := fun ω hω =>
    div_nonneg (hnonneg ω hω) (le_of_lt hω)
  -- Express ∫⁻ on Set.Ioi 0 as ⨆ n, ∫⁻ on Ioc (1/(n+2)) (n+2)
  let s_n : ℕ → Set ℝ := fun n => Set.Ioc ((n + 2 : ℝ)⁻¹) (n + 2 : ℝ)
  have hs_mono : Monotone s_n := by
    intro m n hmn x hx
    have hle : (m + 2 : ℝ) ≤ n + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hinv : (n + 2 : ℝ)⁻¹ ≤ (m + 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) hle
    exact ⟨lt_of_le_of_lt hinv hx.1, le_trans hx.2 hle⟩
  have hs_union : (⋃ n : ℕ, s_n n) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, s_n, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
    · intro hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt x⁻¹
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge x
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · have h1 : x⁻¹ < (max n₁ n₂ + 2 : ℝ) := by
          have : (n₁ : ℝ) ≤ max n₁ n₂ := by exact_mod_cast le_max_left n₁ n₂
          linarith
        have hpos2 : (0 : ℝ) < (max n₁ n₂ + 2 : ℝ) := by positivity
        rw [inv_lt_comm₀ hpos2 hx]
        exact h1
      · have : (n₂ : ℝ) ≤ max n₁ n₂ := by exact_mod_cast le_max_right n₁ n₂
        linarith
  have hlint_eq : ∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (g ω) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ ω in ((n + 2 : ℝ)⁻¹)..(n + 2 : ℝ), g ω) := by
    have hae_m : AEMeasurable (fun ω => ENNReal.ofReal (g ω)) (volume.restrict (⋃ n, s_n n)) := by
      rw [hs_union]
      exact (hg_cont.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
    rw [← hs_union, lintegral_iUnion_monotone hs_mono (fun n => measurableSet_Ioc) _ hae_m]
    refine iSup_congr fun n => ?_
    have hle : (n + 2 : ℝ)⁻¹ ≤ (n + 2 : ℝ) := by
      have hn : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact le_trans (inv_le_one_of_one_le₀ hn) hn
    have hint_n : IntegrableOn g (s_n n) := by
      have hsub : s_n n ⊆ Set.Icc ((n + 2 : ℝ)⁻¹) (n + 2 : ℝ) := Set.Ioc_subset_Icc_self
      have hcc : Set.Icc ((n + 2 : ℝ)⁻¹) (n + 2 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
        fun x hx => lt_of_lt_of_le (by positivity) hx.1
      exact (hg_cont.mono hcc).integrableOn_Icc.mono_set hsub
    have hnn_n : 0 ≤ᵐ[volume.restrict (s_n n)] g := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun ω hω => ?_
      exact hg_nn ω (lt_trans (by positivity) hω.1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n,
      intervalIntegral.integral_of_le hle]
  have hsup_val : (⨆ n : ℕ, ENNReal.ofReal (∫ ω in ((n + 2 : ℝ)⁻¹)..(n + 2 : ℝ), g ω)) =
      ENNReal.ofReal ((Real.pi / 2) * (Finf - F0)) := by
    have hmono_val : Monotone (fun n : ℕ => ∫ ω in ((n + 2 : ℝ)⁻¹)..(n + 2 : ℝ), g ω) := by
      intro m n hmn
      dsimp only
      have hle_m : (m + 2 : ℝ)⁻¹ ≤ (m + 2 : ℝ) := by
        have hm : (1 : ℝ) ≤ m + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact le_trans (inv_le_one_of_one_le₀ hm) hm
      have hle_n : (n + 2 : ℝ)⁻¹ ≤ (n + 2 : ℝ) := by
        have hn : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact le_trans (inv_le_one_of_one_le₀ hn) hn
      rw [intervalIntegral.integral_of_le hle_m, intervalIntegral.integral_of_le hle_n]
      have hint_n : IntegrableOn g (s_n n) := by
        have hcc : Set.Icc ((n + 2 : ℝ)⁻¹) (n + 2 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
          fun x hx => lt_of_lt_of_le (by positivity) hx.1
        exact (hg_cont.mono hcc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      exact setIntegral_mono_set hint_n
        ((ae_restrict_mem measurableSet_Ioc).mono fun ω hω => hg_nn ω (lt_trans (by positivity) hω.1))
        (Filter.Eventually.of_forall (hs_mono hmn))
    apply le_antisymm
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      exact ge_of_tendsto hseq_lim (Filter.eventually_atTop.mpr ⟨n, fun k hk => hmono_val hk⟩)
    · exact le_of_tendsto (ENNReal.tendsto_ofReal hseq_lim)
        (Filter.Eventually.of_forall fun n =>
          le_iSup (fun k : ℕ => ENNReal.ofReal (∫ ω in ((k + 2 : ℝ)⁻¹)..(k + 2 : ℝ), g ω)) n)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine ⟨hg_cont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    unfold HasFiniteIntegral
    have heq : ∫⁻ ω in Set.Ioi (0 : ℝ), ‖g ω‖ₑ = ∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (g ω) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun ω hω => ?_
      exact Real.eNorm_eq_ofReal (hg_nn ω hω)
    rw [heq, hlint_eq, hsup_val]
    exact ENNReal.ofReal_lt_top
  have hint_val : ∫ ω in Set.Ioi (0 : ℝ), g ω = (Real.pi / 2) * (Finf - F0) := by
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g :=
      (ae_restrict_mem measurableSet_Ioi).mono hg_nn
    have hof := ofReal_integral_eq_lintegral_ofReal hg_int hnn_ae
    rw [hlint_eq, hsup_val] at hof
    have hnn_lhs : 0 ≤ ∫ ω in Set.Ioi (0 : ℝ), g ω := setIntegral_nonneg measurableSet_Ioi hg_nn
    have hnn_rhs : 0 ≤ (Real.pi / 2) * (Finf - F0) :=
      ge_of_tendsto' hseq_lim fun n => by
        have hle : (n + 2 : ℝ)⁻¹ ≤ (n + 2 : ℝ) := by
          have hn : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact le_trans (inv_le_one_of_one_le₀ hn) hn
        rw [intervalIntegral.integral_of_le hle]
        exact setIntegral_nonneg measurableSet_Ioc fun ω hω => hg_nn ω (lt_trans (by positivity) hω.1)
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp hof
  refine ⟨hg_int, ?_⟩
  rw [hint_val]
  field_simp [Real.pi_ne_zero]

/-- **Theorem 3.1(2a) Linear Broadband Sum Rule (unconditional via Tonelli):** -/
theorem thm_law1_part2a_linear (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus : ℝ) (hlam : 0 < lamPlus) (hsupp : μ (Set.Iio lamPlus) = 0) :
    IntegrableOn (fun ω : ℝ => lossModulus μ ω / ω) (Set.Ioi 0) ∧
      (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), lossModulus μ ω / ω = (μ Set.univ).toReal := by
  have hae : ∀ᵐ lam ∂μ, lamPlus ≤ lam := contour_ae_ge hsupp
  -- Single-mode integral: ∫_{ω > 0} lam / (ω² + lam²) dω = π / 2
  have hsingle : ∀ lam : ℝ, 0 < lam →
      ∫ ω in Set.Ioi (0 : ℝ), lam / (ω ^ 2 + lam ^ 2) = Real.pi / 2 := by
    intro lam hlp
    have hF : ∀ ω ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => Real.arctan (x / lam))
        (lam / (ω ^ 2 + lam ^ 2)) ω := by
      intro ω _
      have h1 : HasDerivAt (fun x : ℝ => x / lam) (1 / lam) ω :=
        (hasDerivAt_id ω).div_const lam
      have h2 := h1.arctan
      convert h2 using 1
      have hden1 : ω ^ 2 + lam ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (ω / lam) ^ 2 ≠ 0 := by positivity
      field_simp [hlp.ne', hden1, hden2]
      ring
    have hlim : Tendsto (fun x : ℝ => Real.arctan (x / lam)) atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hlp)
    have hnn : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ lam / (ω ^ 2 + lam ^ 2) := fun ω _ => by positivity
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hF hnn hlim
    simpa [zero_div, Real.arctan_zero] using hval
  have hsingle_lint : ∀ lam : ℝ, 0 < lam →
      ∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam / (ω ^ 2 + lam ^ 2)) =
        ENNReal.ofReal (Real.pi / 2) := by
    intro lam hlp
    have hF : ∀ ω ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => Real.arctan (x / lam))
        (lam / (ω ^ 2 + lam ^ 2)) ω := by
      intro ω _
      have h1 : HasDerivAt (fun x : ℝ => x / lam) (1 / lam) ω :=
        (hasDerivAt_id ω).div_const lam
      have h2 := h1.arctan
      convert h2 using 1
      have hden1 : ω ^ 2 + lam ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (ω / lam) ^ 2 ≠ 0 := by positivity
      field_simp [hlp.ne', hden1, hden2]
      ring
    have hlim : Tendsto (fun x : ℝ => Real.arctan (x / lam)) atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hlp)
    have hnn : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ lam / (ω ^ 2 + lam ^ 2) := fun ω _ => by positivity
    have hint := integrableOn_Ioi_deriv_of_nonneg' hF hnn hlim
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono hnn),
      hsingle lam hlp]
  -- Rewrite lossModulus μ ω / ω for ω > 0
  have hloss_div : ∀ ω > 0, lossModulus μ ω / ω = ∫ lam, lam / (ω ^ 2 + lam ^ 2) ∂μ := by
    intro ω hω
    unfold lossModulus
    rw [div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam => ?_)
    field_simp [hω.ne']
  have hloss_lint : ∀ ω > 0, ENNReal.ofReal (lossModulus μ ω / ω) =
      ∫⁻ lam, ENNReal.ofReal (lam / (ω ^ 2 + lam ^ 2)) ∂μ := by
    intro ω hω
    rw [hloss_div ω hω]
    have hcont : Continuous (fun lam : ℝ => lam / (ω ^ 2 + lam ^ 2)) :=
      continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun lam => by positivity)
    have hint : Integrable (fun lam : ℝ => lam / (ω ^ 2 + lam ^ 2)) μ := by
      refine (integrable_const (1 / (2 * ω))).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with lam
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (ω - |lam|), sq_abs lam]
    have hnn : 0 ≤ᵐ[μ] fun lam : ℝ => lam / (ω ^ 2 + lam ^ 2) := by
      filter_upwards [hae] with lam hlam_le
      have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
      positivity
    exact ofReal_integral_eq_lintegral_ofReal hint hnn
  have hmeas_2d : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 / (p.1 ^ 2 + p.2 ^ 2))) :=
    Measurable.ennreal_ofReal (measurable_snd.div ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))
  have htonelli : ∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (lossModulus μ ω / ω) =
      ENNReal.ofReal (Real.pi / 2) * μ Set.univ := by
    have h1 : ∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (lossModulus μ ω / ω) =
        ∫⁻ ω in Set.Ioi (0 : ℝ), ∫⁻ lam, ENNReal.ofReal (lam / (ω ^ 2 + lam ^ 2)) ∂μ :=
      setLIntegral_congr_fun measurableSet_Ioi fun ω hω => hloss_lint ω hω
    rw [h1, lintegral_lintegral_swap hmeas_2d.aemeasurable]
    have h2 : ∫⁻ lam, (∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam / (ω ^ 2 + lam ^ 2))) ∂μ =
        ∫⁻ _lam, ENNReal.ofReal (Real.pi / 2) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with lam hlam_le
      exact hsingle_lint lam (lt_of_lt_of_le hlam hlam_le)
    rw [h2, lintegral_const]
  have hf_cont : ContinuousOn (fun ω : ℝ => lossModulus μ ω / ω) (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun ω : ℝ => ∫ lam, lam / (ω ^ 2 + lam ^ 2) ∂μ) (Set.Ioi 0) := by
      intro ω₀ hω₀
      have hω₀' : 0 < ω₀ := hω₀
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_of_dominated (bound := fun _ : ℝ => 1 / ω₀) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioi_mem_nhds (half_lt_self hω₀')] with ω hω
        have hω_pos : 0 < ω := lt_trans (half_pos hω₀') hω
        exact (continuous_id.div (continuous_const.add (continuous_id.pow 2))
          (fun lam => ne_of_gt (by positivity : 0 < ω ^ 2 + lam ^ 2))).aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds (half_lt_self hω₀')] with ω hω
        have hω_gt : ω₀ / 2 < ω := hω
        have hω_pos : 0 < ω := lt_trans (half_pos hω₀') hω_gt
        have h2ω : ω₀ ≤ 2 * ω := by linarith
        filter_upwards with lam
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2),
          div_le_div_iff₀ (by positivity) hω₀']
        nlinarith [sq_nonneg (ω - |lam|), sq_abs lam, abs_nonneg lam, h2ω]
      · filter_upwards with lam
        exact continuousAt_const.div ((continuous_id.pow 2).continuousAt.add continuousAt_const)
          (by positivity)
    exact h1.congr fun ω hω => hloss_div ω hω
  have hf_nn : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ lossModulus μ ω / ω := by
    intro ω hω
    rw [hloss_div ω hω]
    exact integral_nonneg_of_ae (hae.mono fun lam hlam_le => by
      have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le; positivity)
  have hf_int : IntegrableOn (fun ω : ℝ => lossModulus μ ω / ω) (Set.Ioi 0) := by
    refine ⟨hf_cont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    unfold HasFiniteIntegral
    have heq : ∫⁻ ω in Set.Ioi (0 : ℝ), ‖lossModulus μ ω / ω‖ₑ =
        ∫⁻ ω in Set.Ioi (0 : ℝ), ENNReal.ofReal (lossModulus μ ω / ω) :=
      setLIntegral_congr_fun measurableSet_Ioi fun ω hω => Real.eNorm_eq_ofReal (hf_nn ω hω)
    rw [heq, htonelli]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  refine ⟨hf_int, ?_⟩
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun ω : ℝ => lossModulus μ ω / ω :=
    (ae_restrict_mem measurableSet_Ioi).mono hf_nn
  have hof := ofReal_integral_eq_lintegral_ofReal hf_int hnn_ae
  rw [htonelli, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
    ← ENNReal.ofReal_mul (by positivity)] at hof
  have hint_eq : ∫ ω in Set.Ioi (0 : ℝ), lossModulus μ ω / ω = (Real.pi / 2) * (μ Set.univ).toReal :=
    (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hf_nn)
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)).mp hof
  rw [hint_eq]
  field_simp [Real.pi_ne_zero]

/-- **Theorem 3.1(2a) Logarithmic Broadband Sum Rule (unconditional):** -/
theorem thm_law1_part2a_log (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    IntegrableOn (fun ω : ℝ => Real.arctan (lossTangent K0 μ ω) / ω) (Set.Ioi 0) ∧
      (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), Real.arctan (lossTangent K0 μ ω) / ω =
        Real.log (1 + relaxStrength K0 μ) := by
  have hae : ∀ᵐ lam ∂μ, lamPlus ≤ lam := contour_ae_ge hsupp
  set Δ : ℝ := relaxStrength K0 μ
  have hΔ_nn : 0 ≤ Δ := div_nonneg ENNReal.toReal_nonneg hK0.le
  set δ : ℝ := lamPlus / (2 * (1 + Δ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_lam : δ < lamPlus := by
    unfold δ
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  set L : ℂ → ℂ := stieltjesEff K0 μ
  -- Helper: Re(L(s)) > 0 for all s with -δ < s.re
  have hL_re_pos : ∀ s : ℂ, -δ < s.re → 0 < (L s).re := by
    intro s hs
    have hint : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) μ := by
      have hr : 0 < lamPlus - δ := by linarith
      have hbd : ∀ᵐ (lam : ℝ) ∂μ, ‖s / (s + (lam : ℂ))‖ ≤ ‖s‖ / (lamPlus - δ) := by
        filter_upwards [hae] with lam hlam_le
        rw [norm_div]
        have hre : lamPlus - δ ≤ (s + (lam : ℂ)).re := by simp; linarith
        have hle : lamPlus - δ ≤ ‖s + (lam : ℂ)‖ := le_trans hre (Complex.re_le_norm _)
        exact div_le_div_of_nonneg_left (norm_nonneg s) hr hle
      have hmeas : AEStronglyMeasurable (fun lam : ℝ => s / (s + (lam : ℂ))) μ :=
        (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable
      exact (integrable_const _).mono' hmeas hbd
    have hre_eq : (L s).re = K0 + ∫ lam, (s / (s + (lam : ℂ))).re ∂μ := by
      unfold L stieltjesEff
      rw [Complex.add_re, Complex.ofReal_re, complex_re_integral hint]
    rw [hre_eq]
    have hpt : ∀ᵐ (lam : ℝ) ∂μ, -(δ / (lamPlus - δ)) ≤ (s / (s + (lam : ℂ))).re := by
      filter_upwards [hae] with lam hlam_le
      have hre_pos : 0 < s.re + lam := by linarith
      have hre_ge : lamPlus - δ ≤ s.re + lam := by linarith
      have hdiv_re : (s / (s + (lam : ℂ))).re =
          (s.re * (s.re + lam) + s.im ^ 2) / ‖s + (lam : ℂ)‖ ^ 2 := by
        rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, ← Complex.sq_norm]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
        ring
      rw [hdiv_re]
      by_cases hsr : 0 ≤ s.re
      · have hnn : 0 ≤ (s.re * (s.re + lam) + s.im ^ 2) / ‖s + (lam : ℂ)‖ ^ 2 := by positivity
        have hneg : -(δ / (lamPlus - δ)) ≤ 0 := by
          have : 0 ≤ δ / (lamPlus - δ) := by positivity
          linarith
        exact le_trans hneg hnn
      · push Not at hsr
        have hnsq_ge : (s.re + lam) ^ 2 ≤ ‖s + (lam : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
          nlinarith [sq_nonneg s.im]
        have hnsq_pos : 0 < ‖s + (lam : ℂ)‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hre_pos) hnsq_ge
        have h1 : s.re * (s.re + lam) / ‖s + (lam : ℂ)‖ ^ 2 ≤
            (s.re * (s.re + lam) + s.im ^ 2) / ‖s + (lam : ℂ)‖ ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg s.im]) hnsq_pos.le
        have h2 : s.re / (s.re + lam) ≤ s.re * (s.re + lam) / ‖s + (lam : ℂ)‖ ^ 2 := by
          rw [div_le_div_iff₀ hre_pos hnsq_pos]
          nlinarith
        have h3 : -(δ / (lamPlus - δ)) ≤ s.re / (s.re + lam) := by
          rw [← neg_div, div_le_div_iff₀ (by linarith) hre_pos]
          nlinarith
        exact le_trans (le_trans h3 h2) h1
    have hint_re : Integrable (fun lam : ℝ => (s / (s + (lam : ℂ))).re) μ :=
      Complex.reCLM.integrable_comp hint
    have hlb : -(δ / (lamPlus - δ)) * (μ Set.univ).toReal ≤ ∫ lam, (s / (s + (lam : ℂ))).re ∂μ := by
      have hconst := integral_mono_ae (integrable_const (-(δ / (lamPlus - δ)))) hint_re hpt
      simpa [Measure.real, mul_comm] using hconst
    have hM_eq : (μ Set.univ).toReal = Δ * K0 := by
      unfold Δ relaxStrength; field_simp [hK0.ne']
    rw [hM_eq] at hlb
    have hfrac : (δ / (lamPlus - δ)) * Δ < 1 := by
      rw [mul_comm, mul_div_assoc', div_lt_one (by linarith)]
      unfold δ
      have : Δ * (lamPlus / (2 * (1 + Δ))) < lamPlus - lamPlus / (2 * (1 + Δ)) := by
        rw [← sub_pos]
        have hId : lamPlus - lamPlus / (2 * (1 + Δ)) - Δ * (lamPlus / (2 * (1 + Δ))) =
            lamPlus * (1 + Δ) / (2 * (1 + Δ)) := by
          field_simp [show (1 + Δ) ≠ 0 by positivity]; ring
        rw [hId]; positivity
      exact this
    nlinarith
  -- Holomorphy of L on {s | -δ < s.re}
  have hL_diff : DifferentiableOn ℂ L {s : ℂ | -δ < s.re} := by
    intro s hs
    have hs_re : -δ < s.re := hs
    set r : ℝ := (s.re + lamPlus) / 2
    have hr_pos : 0 < r := by unfold r; linarith
    have hopen : Metric.ball s r ∈ 𝓝 s := Metric.ball_mem_nhds s hr_pos
    set B : ℝ := max (2 * lamPlus / r ^ 2) (2 / lamPlus)
    have hF_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (fun lam : ℝ => z / (z + (lam : ℂ))) μ :=
      Filter.Eventually.of_forall fun z =>
        (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable
    have hF_int : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) μ := by
      have hbd : ∀ᵐ (lam : ℝ) ∂μ, ‖s / (s + (lam : ℂ))‖ ≤ ‖s‖ / r := by
        filter_upwards [hae] with lam hlam_le
        rw [norm_div]
        have hre : r ≤ (s + (lam : ℂ)).re := by simp [r]; linarith
        exact div_le_div_of_nonneg_left (norm_nonneg s) hr_pos (le_trans hre (Complex.re_le_norm _))
      exact (integrable_const _).mono'
        (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable hbd
    have hF'_meas : AEStronglyMeasurable (fun lam : ℝ => (lam : ℂ) / (s + (lam : ℂ)) ^ 2) μ :=
      (Complex.measurable_ofReal.div ((measurable_const.add Complex.measurable_ofReal).pow_const 2)).aestronglyMeasurable
    have hbound : ∀ᵐ (lam : ℝ) ∂μ, ∀ z ∈ Metric.ball s r, ‖(lam : ℂ) / (z + (lam : ℂ)) ^ 2‖ ≤ B := by
      filter_upwards [hae] with lam hlam_le z hz
      have hzs : |z.re - s.re| < r := by
        have h1 : ‖z - s‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        exact lt_of_le_of_lt (Complex.abs_re_le_norm (z - s)) h1
      have hz_re : -lamPlus + r < z.re := by
        have := (abs_lt.mp hzs).1; unfold r at *; linarith
      have hre_ge_r : r ≤ (z + (lam : ℂ)).re := by simp; linarith
      have hnorm_ge_r : r ≤ ‖z + (lam : ℂ)‖ := le_trans hre_ge_r (Complex.re_le_norm _)
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlam hlam_le)]
      by_cases h2l : lam ≤ 2 * lamPlus
      · refine le_trans ?_ (le_max_left _ _)
        exact div_le_div₀ (by positivity) h2l (sq_pos_of_pos hr_pos) (by nlinarith)
      · push Not at h2l
        refine le_trans ?_ (le_max_right _ _)
        have hre_half : lam / 2 ≤ (z + (lam : ℂ)).re := by simp; linarith
        have hnorm_half : lam / 2 ≤ ‖z + (lam : ℂ)‖ := le_trans hre_half (Complex.re_le_norm _)
        have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
        have h1 : lam / ‖z + (lam : ℂ)‖ ^ 2 ≤ lam / (lam / 2) ^ 2 :=
          div_le_div_of_nonneg_left hlp.le (by positivity) (by nlinarith)
        have h2 : lam / (lam / 2) ^ 2 = 4 / lam := by field_simp [hlp.ne']; ring
        have h3 : 4 / lam ≤ 2 / lamPlus := by
          rw [div_le_div_iff₀ hlp hlam]; linarith
        linarith
    have hderiv_pt : ∀ᵐ (lam : ℝ) ∂μ, ∀ z ∈ Metric.ball s r,
        HasDerivAt (fun w : ℂ => w / (w + (lam : ℂ))) ((lam : ℂ) / (z + (lam : ℂ)) ^ 2) z := by
      filter_upwards [hae] with lam hlam_le z hz
      have hzs : |z.re - s.re| < r :=
        lt_of_le_of_lt (Complex.abs_re_le_norm (z - s)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hz_re : -lamPlus + r < z.re := by
        have := (abs_lt.mp hzs).1; unfold r at *; linarith
      have hne : z + (lam : ℂ) ≠ 0 := by
        intro h0
        have := congr_arg Complex.re h0
        simp at this; linarith
      have h1 : HasDerivAt (fun w : ℂ => w / (w + (lam : ℂ)))
          ((1 * (z + (lam : ℂ)) - z * 1) / (z + (lam : ℂ)) ^ 2) z :=
        (hasDerivAt_id z).div ((hasDerivAt_id z).add_const (lam : ℂ)) hne
      convert h1 using 1
      field_simp [hne]
      ring
    have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hopen hF_meas hF_int hF'_meas
      hbound (integrable_const B) hderiv_pt).2
    exact ((hhas.const_add (K0 : ℂ)).differentiableAt).differentiableWithinAt
  -- Apply rhp_contour_sum_rule to F(s) = Complex.log (L s)
  set F : ℂ → ℂ := fun s => Complex.log (L s)
  have hF_holo : DifferentiableOn ℂ F {s : ℂ | -δ < s.re} := by
    intro s hs
    have hslit : L s ∈ Complex.slitPlane := Or.inl (hL_re_pos s hs)
    exact ((Complex.differentiableAt_log hslit).comp_differentiableWithinAt s (hL_diff s hs))
  have hL_iω : ∀ ω : ℝ, 0 < ω →
      L (Complex.I * (ω : ℂ)) = ((storageModulus K0 μ ω : ℝ) : ℂ) +
        Complex.I * ((lossModulus μ ω : ℝ) : ℂ) := by
    intro ω hω
    have hint : Integrable (fun lam : ℝ => (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))) μ := by
      have hbd : ∀ᵐ (lam : ℝ) ∂μ, ‖(Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))‖ ≤ 1 := by
        filter_upwards with lam
        have hnorm : ω ≤ ‖Complex.I * (ω : ℂ) + (lam : ℂ)‖ := by
          have h := Complex.abs_im_le_norm (Complex.I * (ω : ℂ) + (lam : ℂ))
          simp [abs_of_pos hω] at h; exact h
        rw [norm_div, div_le_one (lt_of_lt_of_le hω hnorm)]
        simpa [abs_of_pos hω] using hnorm
      exact (integrable_const 1).mono'
        (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable hbd
    have hpt_re : ∀ lam : ℝ, ((Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))).re =
        ω ^ 2 / (ω ^ 2 + lam ^ 2) := by
      intro lam
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_apply]
      simp; ring
    have hpt_im : ∀ lam : ℝ, ((Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))).im =
        ω * lam / (ω ^ 2 + lam ^ 2) := by
      intro lam
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, Complex.normSq_apply]
      simp; ring
    apply Complex.ext
    · unfold L stieltjesEff storageModulus
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      rw [complex_re_integral hint]
      simp_rw [hpt_re]
    · unfold L stieltjesEff lossModulus
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, zero_mul, Complex.I_im, one_mul, add_zero]
      rw [complex_im_integral hint]
      simp_rw [hpt_im]
  have hF_im : ∀ ω : ℝ, 0 < ω → (F (Complex.I * (ω : ℂ))).im = Real.arctan (lossTangent K0 μ ω) := by
    intro ω hω
    have hre_pos : 0 < (L (Complex.I * (ω : ℂ))).re := hL_re_pos _ (by simp [hδ_pos])
    simp only [F, Complex.log_im]
    rw [complex_arg_eq_arctan_of_re_pos hre_pos]
    rw [hL_iω ω hω]
    simp [lossTangent]
  have hF_conj : ∀ ω : ℝ, 0 < ω → F (-(Complex.I * (ω : ℂ))) = star (F (Complex.I * (ω : ℂ))) := by
    intro ω hω
    have hL_conj : L (-(Complex.I * (ω : ℂ))) = star (L (Complex.I * (ω : ℂ))) := by
      unfold L stieltjesEff
      have hstar : star (∫ lam, (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ)) ∂μ) =
          ∫ lam, star ((Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))) ∂μ := by
        simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
          (φ := fun lam : ℝ => (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))) (μ := μ)).symm
      rw [star_add, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun lam => ?_)
      simp [Complex.star_def]
    simp only [F, hL_conj]
    have hre_pos : 0 < (L (Complex.I * (ω : ℂ))).re := hL_re_pos _ (by simp [hδ_pos])
    apply Complex.ext
    · simp [Complex.log_re, Complex.star_def]
    · simp [Complex.log_im, Complex.star_def, complex_arg_conj_of_re_pos hre_pos]
  have hF_nn : ∀ ω : ℝ, 0 < ω → 0 ≤ (F (Complex.I * (ω : ℂ))).im := by
    intro ω hω
    rw [hF_im ω hω]
    have hK'_pos : 0 < storageModulus K0 μ ω := by
      unfold storageModulus
      have hnn : 0 ≤ ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂μ := integral_nonneg fun lam => by positivity
      linarith
    have hloss_nn : 0 ≤ lossModulus μ ω := by
      unfold lossModulus
      exact integral_nonneg_of_ae (hae.mono fun lam hlam_le => by
        have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le; positivity)
    exact Real.arctan_nonneg.mpr (div_nonneg hloss_nn hK'_pos.le)
  -- Uniform limit at 0
  have hlim0 : ∀ ε > 0, ∃ r > 0, ∀ (ρ θ : ℝ), 0 < ρ → ρ < r →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖F ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((Real.log K0 : ℝ) : ℂ)‖ < ε := by
    intro ε hε
    have hlog_cont : ContinuousAt Complex.log (K0 : ℂ) :=
      (Complex.differentiableAt_log (Or.inl (by simp [hK0]))).continuousAt
    rw [Metric.continuousAt_iff] at hlog_cont
    obtain ⟨η, hη, hη_ball⟩ := hlog_cont ε hε
    set r : ℝ := min 1 (η * lamPlus / ((μ Set.univ).toReal + 1))
    refine ⟨r, by positivity, fun ρ θ hρ hρr hθ => ?_⟩
    set s : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hs_norm : ‖s‖ = ρ := by
      simp [s, Complex.norm_exp_I_mul_ofReal, abs_of_pos hρ]
    have hs_re_nn : 0 ≤ s.re := by
      dsimp only [s]; rw [exp_I_mul_re]; exact mul_nonneg hρ.le (Real.cos_nonneg_of_mem_Icc hθ)
    have hdist : ‖L s - (K0 : ℂ)‖ < η := by
      unfold L stieltjesEff
      rw [add_sub_cancel_left]
      calc ‖∫ lam, s / (s + (lam : ℂ)) ∂μ‖
          ≤ ∫ lam, ‖s / (s + (lam : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _lam, (ρ / lamPlus) ∂μ := by
            have h1 : Integrable (fun lam : ℝ => ‖s / (s + (lam : ℂ))‖) μ := by
              have hbd : ∀ᵐ (lam : ℝ) ∂μ, ‖s / (s + (lam : ℂ))‖ ≤ ρ / lamPlus := by
                filter_upwards [hae] with lam hlam_le
                rw [norm_div, hs_norm]
                have hre : lamPlus ≤ (s + (lam : ℂ)).re := by simp; linarith
                exact div_le_div_of_nonneg_left hρ.le hlam (le_trans hre (Complex.re_le_norm _))
              exact (integrable_const _).mono'
                ((measurable_const.div (measurable_const.add Complex.measurable_ofReal)).norm.aestronglyMeasurable)
                (hbd.mono fun lam h => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h)
            refine integral_mono_ae h1 (integrable_const _) ?_
            filter_upwards [hae] with lam hlam_le
            rw [norm_div, hs_norm]
            have hre : lamPlus ≤ (s + (lam : ℂ)).re := by simp; linarith
            exact div_le_div_of_nonneg_left hρ.le hlam (le_trans hre (Complex.re_le_norm _))
        _ = (μ Set.univ).toReal * (ρ / lamPlus) := by rw [integral_const, smul_eq_mul, Measure.real]
        _ < η := by
            have hρ_le : ρ < η * lamPlus / ((μ Set.univ).toReal + 1) := lt_of_lt_of_le hρr (min_le_right _ _)
            have hM_nn : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
            rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
            · rw [← hM0, zero_mul]; exact hη
            · have hlt : ρ / lamPlus < η / ((μ Set.univ).toReal + 1) := by
                rw [div_lt_div_iff₀ hlam (by positivity)]
                have := (lt_div_iff₀ (by positivity : 0 < (μ Set.univ).toReal + 1)).mp hρ_le
                linarith
              have h1 : (μ Set.univ).toReal * (ρ / lamPlus) < (μ Set.univ).toReal * (η / ((μ Set.univ).toReal + 1)) :=
                mul_lt_mul_of_pos_left hlt hMpos
              have h2 : (μ Set.univ).toReal * (η / ((μ Set.univ).toReal + 1)) ≤ η := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
              exact lt_of_lt_of_le h1 h2
    have hlogK0 : Complex.log (K0 : ℂ) = ((Real.log K0 : ℝ) : ℂ) := (Complex.ofReal_log hK0.le).symm
    rw [← hlogK0]
    simpa [F, dist_eq_norm] using hη_ball (by simpa [dist_eq_norm] using hdist)
  -- Uniform limit at ∞
  have hlimInf : ∀ ε > 0, ∃ R0 > 0, ∀ (R θ : ℝ), R0 < R →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖F ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        ((Real.log (K0 + (μ Set.univ).toReal) : ℝ) : ℂ)‖ < ε := by
    intro ε hε
    set Kad : ℝ := K0 + (μ Set.univ).toReal
    have hKad_pos : 0 < Kad := by linarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
    have hlog_cont : ContinuousAt Complex.log (Kad : ℂ) :=
      (Complex.differentiableAt_log (Or.inl (by simp [hKad_pos]))).continuousAt
    rw [Metric.continuousAt_iff] at hlog_cont
    obtain ⟨η, hη, hη_ball⟩ := hlog_cont ε hε
    -- ∫ lam, lam / √(R² + lam²) ∂μ → 0 as R → ∞ by DCT
    have hdct : Tendsto (fun R : ℝ => ∫ lam, lam / Real.sqrt (R ^ 2 + lam ^ 2) ∂μ) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _lam : ℝ, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact (continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
          (fun lam => ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < R ^ 2 + lam ^ 2)))).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        filter_upwards [hae] with lam hlam_le
        have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (Real.sqrt_pos.mpr (by positivity))]
        calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlp.le).symm
          _ ≤ Real.sqrt (R ^ 2 + lam ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      · filter_upwards [hae] with lam hlam_le
        have h1 : Tendsto (fun R : ℝ => lam / Real.sqrt (R ^ 2 + lam ^ 2)) atTop (nhds 0) := by
          refine squeeze_zero_norm' (a := fun R => lam / R) ?_ ?_
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            refine div_le_div_of_nonneg_left hlp.le hR ?_
            calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
              _ ≤ Real.sqrt (R ^ 2 + lam ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          · have h1 := (tendsto_const_nhds (x := lam)).mul tendsto_inv_atTop_zero
            rw [mul_zero] at h1
            simpa [div_eq_mul_inv] using h1
        exact h1
    rw [Metric.tendsto_nhds] at hdct
    obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp (hdct η hη)
    refine ⟨max R1 1, by positivity, fun R θ hR hθ => ?_⟩
    have hR_ge : R1 ≤ R := le_trans (le_max_left _ _) hR.le
    have hR_pos : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) hR)
    set s : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hs_norm : ‖s‖ = R := by simp [s, Complex.norm_exp_I_mul_ofReal, abs_of_pos hR_pos]
    have hs_re_nn : 0 ≤ s.re := by
      dsimp only [s]; rw [exp_I_mul_re]; exact mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hθ)
    have hdist : ‖L s - (Kad : ℂ)‖ < η := by
      have hdiff_eq : L s - (Kad : ℂ) = -∫ lam, (lam : ℂ) / (s + (lam : ℂ)) ∂μ := by
        unfold L stieltjesEff Kad
        have hM : ((μ Set.univ).toReal : ℂ) = ∫ _lam : ℝ, (1 : ℂ) ∂μ := by
          rw [integral_const, Complex.real_smul, mul_one, Measure.real]
        have hint1 : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) μ := by
          have hbd : ∀ᵐ (lam : ℝ) ∂μ, ‖s / (s + (lam : ℂ))‖ ≤ 1 := by
            filter_upwards [hae] with lam hlam_le
            have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
            have hnsq : ‖s‖ ^ 2 + lam ^ 2 ≤ ‖s + (lam : ℂ)‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
              simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
              nlinarith
            have hle : ‖s‖ ≤ ‖s + (lam : ℂ)‖ := by nlinarith [norm_nonneg s, norm_nonneg (s + (lam : ℂ))]
            rw [norm_div]
            exact div_le_one_of_le₀ hle (norm_nonneg _)
          exact (integrable_const 1).mono'
            (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable hbd
        push_cast
        rw [hM, show (K0 : ℂ) + ∫ lam, s / (s + (lam : ℂ)) ∂μ - ((K0 : ℂ) + ∫ _lam, (1 : ℂ) ∂μ) =
            (∫ lam, s / (s + (lam : ℂ)) ∂μ) - ∫ _lam, (1 : ℂ) ∂μ by ring,
          ← integral_sub hint1 (integrable_const (1 : ℂ)), ← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hae] with lam hlam_le
        have hne : s + (lam : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        field_simp [hne]; ring
      rw [hdiff_eq, norm_neg]
      calc ‖∫ lam, (lam : ℂ) / (s + (lam : ℂ)) ∂μ‖
          ≤ ∫ lam, ‖(lam : ℂ) / (s + (lam : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ lam, lam / Real.sqrt (R ^ 2 + lam ^ 2) ∂μ := by
            have h1 : Integrable (fun lam : ℝ => ‖(lam : ℂ) / (s + (lam : ℂ))‖) μ := by
              have hbd : ∀ᵐ (lam : ℝ) ∂μ, ‖(lam : ℂ) / (s + (lam : ℂ))‖ ≤ 1 := by
                filter_upwards [hae] with lam hlam_le
                have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
                have hre : lam ≤ (s + (lam : ℂ)).re := by simp; linarith
                rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlp]
                exact div_le_one_of_le₀ (le_trans hre (Complex.re_le_norm _)) (norm_nonneg _)
              exact (integrable_const 1).mono'
                ((Complex.measurable_ofReal.div (measurable_const.add Complex.measurable_ofReal)).norm.aestronglyMeasurable)
                (hbd.mono fun lam h => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h)
            have h2 : Integrable (fun lam : ℝ => lam / Real.sqrt (R ^ 2 + lam ^ 2)) μ := by
              refine (integrable_const 1).mono'
                ((continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
                  (fun lam => ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < R ^ 2 + lam ^ 2)))).aestronglyMeasurable) ?_
              filter_upwards [hae] with lam hlam_le
              have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (Real.sqrt_pos.mpr (by positivity))]
              calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlp.le).symm
                _ ≤ Real.sqrt (R ^ 2 + lam ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            refine integral_mono_ae h1 h2 ?_
            filter_upwards [hae] with lam hlam_le
            have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlp]
            refine div_le_div_of_nonneg_left hlp.le (Real.sqrt_pos.mpr (by positivity)) ?_
            have hnsq : R ^ 2 + lam ^ 2 ≤ ‖s + (lam : ℂ)‖ ^ 2 := by
              rw [← hs_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
              simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
              nlinarith
            calc Real.sqrt (R ^ 2 + lam ^ 2) ≤ Real.sqrt (‖s + (lam : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt hnsq
              _ = ‖s + (lam : ℂ)‖ := Real.sqrt_sq (norm_nonneg _)
        _ < η := by
            have hlt := hR1 R hR_ge
            rw [Real.dist_eq, sub_zero] at hlt
            exact lt_of_le_of_lt (le_abs_self _) hlt
    have hlogKad : Complex.log (Kad : ℂ) = ((Real.log Kad : ℝ) : ℂ) := (Complex.ofReal_log hKad_pos.le).symm
    rw [← hlogKad]
    simpa [F, dist_eq_norm] using hη_ball (by simpa [dist_eq_norm] using hdist)
  have hmain := rhp_contour_sum_rule F δ (Real.log K0) (Real.log (K0 + (μ Set.univ).toReal))
    hδ_pos hF_holo hF_conj hF_nn hlim0 hlimInf
  have hcongr : Set.EqOn (fun ω : ℝ => (F (Complex.I * (ω : ℂ))).im / ω)
      (fun ω : ℝ => Real.arctan (lossTangent K0 μ ω) / ω) (Set.Ioi 0) :=
    fun ω hω => by dsimp only; rw [hF_im ω hω]
  refine ⟨hmain.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, hmain.2]
  have hKad_pos : 0 < K0 + (μ Set.univ).toReal := by linarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
  rw [← Real.log_div hKad_pos.ne' hK0.ne']
  congr 1
  unfold Δ relaxStrength
  field_simp [hK0.ne']

/-- Reusable right-half-plane resolvent residual bound:
`‖(x - P₀ x) - s • R(s) x‖² ≤ ∫ lam² / (‖s‖² + lam²) ∂(specMeas x)` for `Re s ≥ 0`, `‖s‖ > 0`. -/
lemma rhp_res_norm_sq_le {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (x : H) (s : ℂ) (hs_re : 0 ≤ s.re) (hs_pos : 0 < ‖s‖) :
    ‖(x - S.P0 x) - s • S.R s x‖ ^ 2 ≤
      ∫ lam, lam ^ 2 / (‖s‖ ^ 2 + lam ^ 2) ∂(S.specMeas x) := by
  haveI : IsFiniteMeasure (S.specMeas x) := S.hspec_finite x
  have hae_x := contour_ae_ge (S.hspec_supp x)
  have hs_domR : s.im ≠ 0 ∨ -S.lamPlus < s.re := Or.inr (by linarith [S.hlam_pos])
  have horth_P0 : inner ℂ (S.P0 x) (s • S.R s x) = 0 := by
    rw [inner_smul_right, S.hP0_sa, S.hP0_R, inner_zero_right, mul_zero]
  have hinner_eq : inner ℂ (x - S.P0 x) (s • S.R s x) = inner ℂ x (s • S.R s x) := by
    rw [inner_sub_left, horth_P0, sub_zero]
  have hexp : ‖(x - S.P0 x) - s • S.R s x‖ ^ 2 =
      ‖x - S.P0 x‖ ^ 2 - 2 * (inner ℂ x (s • S.R s x)).re + ‖s‖ ^ 2 * ‖S.R s x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ H _ _ _, hinner_eq, norm_smul, mul_pow]
    simp only [RCLike.re_to_complex]
  rw [hexp, ← S.hspec_mass x, S.hR_quad s x hs_domR, S.hR_norm_sq s x hs_domR]
  have hint1 : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) (S.specMeas x) := by
    refine (integrable_const 1).mono'
      (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable ?_
    filter_upwards [hae_x] with lam hlam_le
    have hlp : 0 < lam := lt_of_lt_of_le S.hlam_pos hlam_le
    have hnsq : ‖s‖ ^ 2 + lam ^ 2 ≤ ‖s + (lam : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith
    rw [norm_div]
    exact div_le_one_of_le₀ (by nlinarith [norm_nonneg s, norm_nonneg (s + (lam : ℂ))]) (norm_nonneg _)
  have hint2 : Integrable (fun lam : ℝ => (1 : ℝ) / ‖s + (lam : ℂ)‖ ^ 2) (S.specMeas x) := by
    refine (integrable_const (1 / S.lamPlus ^ 2)).mono'
      ((measurable_const.div ((measurable_const.add Complex.measurable_ofReal).norm.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [hae_x] with lam hlam_le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hre : S.lamPlus ≤ (s + (lam : ℂ)).re := by simp; linarith
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos S.hlam_pos)
      (by nlinarith [le_trans hre (Complex.re_le_norm _), S.hlam_pos])
  rw [complex_re_integral hint1, ← integral_const_mul, ← integral_const_mul]
  have hM : (S.specMeas x Set.univ).toReal = ∫ _lam : ℝ, (1 : ℝ) ∂(S.specMeas x) := by simp [Measure.real]
  have hre2 : Integrable (fun lam : ℝ => 2 * (s / (s + (lam : ℂ))).re) (S.specMeas x) :=
    (Complex.reCLM.integrable_comp hint1).const_mul 2
  have hint_sub : Integrable (fun lam : ℝ => (1 : ℝ) - 2 * (s / (s + (lam : ℂ))).re) (S.specMeas x) :=
    (integrable_const 1).sub hre2
  have hint_lhs : Integrable (fun lam : ℝ =>
      (1 : ℝ) - 2 * (s / (s + (lam : ℂ))).re + ‖s‖ ^ 2 * ((1 : ℝ) / ‖s + (lam : ℂ)‖ ^ 2)) (S.specMeas x) :=
    hint_sub.add (hint2.const_mul (‖s‖ ^ 2))
  rw [hM, ← integral_sub (integrable_const 1) hre2, ← integral_add hint_sub (hint2.const_mul (‖s‖ ^ 2))]
  have hint_rhs : Integrable (fun lam : ℝ => lam ^ 2 / (‖s‖ ^ 2 + lam ^ 2)) (S.specMeas x) := by
    refine (integrable_const 1).mono'
      (((continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
        (fun lam => ne_of_gt (by positivity : 0 < ‖s‖ ^ 2 + lam ^ 2))).aestronglyMeasurable) ?_
    filter_upwards with lam
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg ‖s‖]) (by positivity)
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hae_x] with lam hlam_le
  have hlp : 0 < lam := lt_of_lt_of_le S.hlam_pos hlam_le
  have hdiv_re : (s / (s + (lam : ℂ))).re = (s.re * (s.re + lam) + s.im ^ 2) / ‖s + (lam : ℂ)‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, ← Complex.sq_norm]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  have hnsq_eq : ‖s + (lam : ℂ)‖ ^ 2 = (s.re + lam) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  have hs_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnsq_pos : 0 < ‖s + (lam : ℂ)‖ ^ 2 := by rw [hnsq_eq]; positivity
  have hid : 1 - 2 * (s / (s + (lam : ℂ))).re + ‖s‖ ^ 2 * (1 / ‖s + (lam : ℂ)‖ ^ 2) =
      lam ^ 2 / ‖s + (lam : ℂ)‖ ^ 2 := by
    rw [hdiv_re]
    have hnsq_ne : ‖s + (lam : ℂ)‖ ≠ 0 := by intro h0; rw [h0] at hnsq_pos; norm_num at hnsq_pos
    field_simp [hnsq_ne]
    rw [hnsq_eq, hs_sq]
    ring
  rw [hid]
  have hnsq_ge : ‖s‖ ^ 2 + lam ^ 2 ≤ ‖s + (lam : ℂ)‖ ^ 2 := by
    rw [hnsq_eq, hs_sq]; nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) hnsq_ge

private lemma contour_u_of_diff {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (f : Vu)
    (u_of : ℂ → Vu)
    (hu_sol : ∀ s : ℂ, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      S.Leff s (u_of s) = f) :
    DifferentiableOn ℂ u_of {s : ℂ | -(S.lamPlus / (2 * (1 + S.Δ_mat))) < s.re} := by
  set δ : ℝ := S.lamPlus / (2 * (1 + S.Δ_mat))
  have hdom : ∀ s : ℂ, -δ < s.re → (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) := by
    intro s hs
    right
    have h1 : 0 < S.lamPlus / (1 + S.Δ_mat) := by have := S.hlam_pos; have := S.hΔ_nonneg; positivity
    have h2 : S.lamPlus / (2 * (1 + S.Δ_mat)) = (1 / 2) * (S.lamPlus / (1 + S.Δ_mat)) := by
      have h1d : 1 + S.Δ_mat ≠ 0 := by linarith [S.hΔ_nonneg]
      field_simp [h1d]
    linarith
  have hdom_R : ∀ s : ℂ, -δ < s.re → (s.im ≠ 0 ∨ -S.lamPlus < s.re) := by
    intro s hs
    right
    have hdiv : S.lamPlus / (2 * (1 + S.Δ_mat)) ≤ S.lamPlus / 2 := by
      rw [div_le_div_iff₀ (by have := S.hΔ_nonneg; positivity) (by norm_num)]
      nlinarith [S.hlam_pos, S.hΔ_nonneg]
    unfold δ at hs
    linarith [S.hlam_pos]
  have hLeff_diff : ∀ s : ℂ, -δ < s.re →
      HasDerivAt (fun z : ℂ => S.Leff z)
        (S.B.adjoint.comp ((S.R s - s • ((S.R s).comp (S.R s))).comp S.B)) s := by
    intro s hs
    have hR := S.hR_cont_diff s (hdom_R s hs)
    have hsR : HasDerivAt (fun z : ℂ => z • S.R z)
        ((1 : ℂ) • S.R s + s • (-(S.R s).comp (S.R s))) s := by
      rw [add_comm]
      exact (hasDerivAt_id s).smul hR
    have hcomp := (((ContinuousLinearMap.compL ℂ Vu H Vu S.B.adjoint).comp
      ((ContinuousLinearMap.compL ℂ Vu H H).flip S.B)).hasFDerivAt.comp_hasDerivAt s hsR)
    have hfn : (fun z : ℂ => S.Leff z) =
        fun z => S.K0plus + S.B.adjoint.comp ((z • S.R z).comp S.B) := by
      ext z v
      unfold CoupledThermoelasticSystem.Leff
      simp [clm_add_eval, clm_smul_eval, map_smul]
    rw [hfn]
    have hadd := hcomp.const_add S.K0plus
    have heq_f : (fun z : ℂ => S.K0plus + S.B.adjoint.comp ((z • S.R z).comp S.B)) =
        fun z => S.K0plus + ((ContinuousLinearMap.compL ℂ Vu H Vu S.B.adjoint).comp
          ((ContinuousLinearMap.compL ℂ Vu H H).flip S.B)) (z • S.R z) := rfl
    have heq_d : S.B.adjoint.comp ((S.R s - s • ((S.R s).comp (S.R s))).comp S.B) =
        ((ContinuousLinearMap.compL ℂ Vu H Vu S.B.adjoint).comp
          ((ContinuousLinearMap.compL ℂ Vu H H).flip S.B))
          ((1 : ℂ) • S.R s + s • (-(S.R s).comp (S.R s))) := by
      ext v
      simp [ContinuousLinearMap.comp_apply, clm_sub_eval, clm_add_eval, clm_smul_eval,
        clm_neg_eval, sub_eq_add_neg]
    rw [heq_f, heq_d]
    exact hadd
  have hLeff_inv_bound : ∀ s₀ : ℂ, -δ < s₀.re →
      ∃ c_loc > 0, ∀ᶠ z in 𝓝 s₀, ∀ u : Vu, c_loc * ‖u‖ ≤ ‖S.Leff z u‖ := by
    intro s₀ hs₀
    have hbij := (lem_schur_part4_coercivity S s₀ (hdom s₀ hs₀)).1
    let e := ContinuousLinearEquiv.ofBijective (S.Leff s₀)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have he_inv : ∀ u : Vu, ‖u‖ ≤ ‖(e.symm : Vu →L[ℂ] Vu)‖ * ‖S.Leff s₀ u‖ := by
      intro u
      calc ‖u‖ = ‖e.symm (S.Leff s₀ u)‖ := by simp [e]
        _ ≤ ‖(e.symm : Vu →L[ℂ] Vu)‖ * ‖S.Leff s₀ u‖ := (e.symm : Vu →L[ℂ] Vu).le_opNorm _
    set M_inv : ℝ := ‖(e.symm : Vu →L[ℂ] Vu)‖ + 1
    have hMinv_pos : 0 < M_inv := by positivity
    have hcont : ContinuousAt (fun z : ℂ => S.Leff z) s₀ := (hLeff_diff s₀ hs₀).continuousAt
    refine ⟨1 / (2 * M_inv), by positivity, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hcont.tendsto (1 / (2 * M_inv)) (by positivity)] with z hz u
    have hdiff_op : ‖S.Leff z - S.Leff s₀‖ < 1 / (2 * M_inv) := by
      simpa [dist_eq_norm] using hz
    have h1 : (1 / M_inv) * ‖u‖ ≤ ‖S.Leff s₀ u‖ := by
      rw [one_div, inv_mul_le_iff₀ hMinv_pos]
      have h2 := he_inv u
      have h3 : ‖(e.symm : Vu →L[ℂ] Vu)‖ ≤ M_inv := by linarith
      exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have h2 : ‖S.Leff s₀ u‖ ≤ ‖S.Leff z u‖ + ‖(S.Leff z - S.Leff s₀) u‖ := by
      calc ‖S.Leff s₀ u‖ = ‖S.Leff z u - (S.Leff z - S.Leff s₀) u‖ := by simp
        _ ≤ ‖S.Leff z u‖ + ‖(S.Leff z - S.Leff s₀) u‖ := norm_sub_le _ _
    have h3 : ‖(S.Leff z - S.Leff s₀) u‖ ≤ (1 / (2 * M_inv)) * ‖u‖ :=
      le_trans ((S.Leff z - S.Leff s₀).le_opNorm u)
        (mul_le_mul_of_nonneg_right hdiff_op.le (norm_nonneg u))
    have h4 : (1 / M_inv) * ‖u‖ - (1 / (2 * M_inv)) * ‖u‖ = (1 / (2 * M_inv)) * ‖u‖ := by ring
    linarith
  intro s₀ hs₀
  have hbij := (lem_schur_part4_coercivity S s₀ (hdom s₀ hs₀)).1
  let e := ContinuousLinearEquiv.ofBijective (S.Leff s₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  set L' : Vu →L[ℂ] Vu := S.B.adjoint.comp ((S.R s₀ - s₀ • ((S.R s₀).comp (S.R s₀))).comp S.B)
  have hL' : HasDerivAt (fun z : ℂ => S.Leff z) L' s₀ := hLeff_diff s₀ hs₀
  obtain ⟨c_loc, hc_loc, hbd_ev⟩ := hLeff_inv_bound s₀ hs₀
  have hopen_ev : ∀ᶠ z in 𝓝 s₀, -δ < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀
  have hu_cont : ContinuousAt u_of s₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp hL'.continuousAt.tendsto (c_loc * ε / (‖u_of s₀‖ + 1)) (by positivity)
    filter_upwards [h1, hbd_ev, hopen_ev] with z hz hbd hdomz
    have heq : S.Leff z (u_of z - u_of s₀) = -((S.Leff z - S.Leff s₀) (u_of s₀)) := by
      rw [map_sub, hu_sol z (hdom z hdomz), clm_sub_eval, hu_sol s₀ (hdom s₀ hs₀)]
      abel
    have hnorm : c_loc * ‖u_of z - u_of s₀‖ ≤ ‖S.Leff z - S.Leff s₀‖ * ‖u_of s₀‖ := by
      calc c_loc * ‖u_of z - u_of s₀‖ ≤ ‖S.Leff z (u_of z - u_of s₀)‖ := hbd _
        _ = ‖(S.Leff z - S.Leff s₀) (u_of s₀)‖ := by rw [heq, norm_neg]
        _ ≤ ‖S.Leff z - S.Leff s₀‖ * ‖u_of s₀‖ := (S.Leff z - S.Leff s₀).le_opNorm _
    rw [dist_eq_norm] at hz ⊢
    have hlt : ‖S.Leff z - S.Leff s₀‖ * ‖u_of s₀‖ < c_loc * ε := by
      calc ‖S.Leff z - S.Leff s₀‖ * ‖u_of s₀‖
          ≤ (c_loc * ε / (‖u_of s₀‖ + 1)) * ‖u_of s₀‖ :=
            mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
        _ < c_loc * ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [mul_pos hc_loc hε]
    nlinarith
  have hderiv : HasDerivAt u_of (-e.symm (L' (u_of s₀))) s₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hL_slope : Tendsto (fun t : ℂ => t⁻¹ • (S.Leff (s₀ + t) - S.Leff s₀)) (𝓝[≠] 0) (𝓝 L') := by
      simpa [slope_def_field] using (hasDerivAt_iff_tendsto_slope_zero.mp hL')
    have hcomp_lim : Tendsto (fun t : ℂ =>
        -e.symm ((t⁻¹ • (S.Leff (s₀ + t) - S.Leff s₀)) (u_of (s₀ + t))))
        (𝓝[≠] 0) (𝓝 (-e.symm (L' (u_of s₀)))) := by
      have hu_t : Tendsto (fun t : ℂ => u_of (s₀ + t)) (𝓝[≠] 0) (𝓝 (u_of s₀)) := by
        have hadd : Tendsto (fun t : ℂ => s₀ + t) (𝓝[≠] 0) (𝓝 s₀) := by
          have ht : Tendsto (fun t : ℂ => s₀ + t) (𝓝[≠] (0 : ℂ)) (𝓝 (s₀ + 0)) :=
            (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        exact hu_cont.tendsto.comp hadd
      have happ : Tendsto (fun t : ℂ => (t⁻¹ • (S.Leff (s₀ + t) - S.Leff s₀)) (u_of (s₀ + t)))
          (𝓝[≠] 0) (𝓝 (L' (u_of s₀))) :=
        (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
          (hL_slope.prodMk_nhds hu_t))
      exact (e.symm.continuous.neg.continuousAt.tendsto).comp happ
    refine hcomp_lim.congr' ?_
    have hdom_t : ∀ᶠ t in 𝓝[≠] (0 : ℂ), -δ < (s₀ + t).re := by
      have hadd : Tendsto (fun t : ℂ => s₀ + t) (𝓝[≠] 0) (𝓝 s₀) := by
        have ht : Tendsto (fun t : ℂ => s₀ + t) (𝓝[≠] (0 : ℂ)) (𝓝 (s₀ + 0)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      exact hadd.eventually hopen_ev
    filter_upwards [hdom_t, self_mem_nhdsWithin] with t hdomt _ht0
    have hkey : S.Leff s₀ (u_of (s₀ + t) - u_of s₀) =
        -((S.Leff (s₀ + t) - S.Leff s₀) (u_of (s₀ + t))) := by
      rw [map_sub, hu_sol s₀ (hdom s₀ hs₀), clm_sub_eval,
        hu_sol (s₀ + t) (hdom _ hdomt)]
      abel
    have hkey2 : u_of (s₀ + t) - u_of s₀ =
        -e.symm ((S.Leff (s₀ + t) - S.Leff s₀) (u_of (s₀ + t))) := by
      have := congr_arg (fun v => e.symm v) hkey
      simpa [e, map_neg] using this
    rw [hkey2]
    change -e.symm (t⁻¹ • ((S.Leff (s₀ + t) - S.Leff s₀) (u_of (s₀ + t)))) =
      t⁻¹ • (-e.symm ((S.Leff (s₀ + t) - S.Leff s₀) (u_of (s₀ + t))))
    rw [map_smul, smul_neg]
  exact hderiv.differentiableAt.differentiableWithinAt

/-- **Theorem 3.1(2b) Fully Coupled Quasistatic Compliance and Levin FDT Mirror-Variance Sum Rules:** -/
theorem thm_law1_part2b_compliance_and_variance {Vu H : Type*}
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
      ∫ f_hz in Set.Ioi (0 : ℝ), SxTE f_hz = (kB * T₀ / F₀ ^ 2) * (J0 - Jad)) := by
  dsimp only
  set J : ℂ → ℂ := fun s => inner ℂ f (u_of s)
  set J0 : ℝ := (J 0).re
  set Jad : ℝ := (inner ℂ f u_ad).re
  set δf : ℝ → ℝ := fun ω => -Complex.arg (J (Complex.I * (ω : ℂ)))
  set SxTE : ℝ → ℝ := fun f_hz =>
    (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) * (-(J (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ))).im)
  set δ : ℝ := S.lamPlus / (2 * (1 + S.Δ_mat))
  have hδ_pos : 0 < δ := by have := S.hlam_pos; have := S.hΔ_nonneg; positivity
  have hdom : ∀ s : ℂ, -δ < s.re → (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) := by
    intro s hs
    right
    have : S.lamPlus / (2 * (1 + S.Δ_mat)) < S.lamPlus / (1 + S.Δ_mat) := by
      have h1 : 0 < S.lamPlus / (1 + S.Δ_mat) := by have := S.hlam_pos; have := S.hΔ_nonneg; positivity
      have h2 : S.lamPlus / (2 * (1 + S.Δ_mat)) = (1 / 2) * (S.lamPlus / (1 + S.Δ_mat)) := by
        have h1d : 1 + S.Δ_mat ≠ 0 := by linarith [S.hΔ_nonneg]
        field_simp [h1d]
      linarith
    linarith
  have hdom_R : ∀ s : ℂ, -δ < s.re → (s.im ≠ 0 ∨ -S.lamPlus < s.re) := by
    intro s hs
    right
    have h1d : (1 : ℝ) ≤ 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
    have hdiv : S.lamPlus / (2 * (1 + S.Δ_mat)) ≤ S.lamPlus / 2 := by
      rw [div_le_div_iff₀ (by have := S.hΔ_nonneg; positivity) (by norm_num)]
      nlinarith [S.hlam_pos]
    unfold δ at hs
    linarith [S.hlam_pos]
  -- J(s) = star ⟨u_of s, L_eff(s) (u_of s)⟩
  have hJ_conj_quad : ∀ s : ℂ, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      J s = star (inner ℂ (u_of s) (S.Leff s (u_of s))) := by
    intro s hs
    simp only [J]
    rw [← hu_sol s hs, ← inner_conj_symm]
    rfl
  have hu_ne : ∀ s : ℂ, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) → u_of s ≠ 0 := by
    intro s hs h0
    have := hu_sol s hs
    rw [h0, map_zero] at this
    exact hf this.symm
  -- 1. 0 < Jad ≤ J0
  have hu_ad_ne : u_ad ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu_ad; exact hf hu_ad.symm
  have hJad_pos : 0 < Jad := by
    have h1 : inner ℂ f u_ad = star (inner ℂ u_ad (S.Kad u_ad)) := by
      rw [← hu_ad, ← inner_conj_symm]; rfl
    have hre : Jad = (inner ℂ u_ad (S.Kad u_ad)).re := by
      simp only [Jad, h1, Complex.star_def, Complex.conj_re]
    rw [hre]
    have hKad_re : (inner ℂ u_ad (S.Kad u_ad)).re =
        (inner ℂ u_ad (S.K_iso u_ad)).re + ‖S.B u_ad‖ ^ 2 := by
      unfold CoupledThermoelasticSystem.Kad
      simp only [clm_add_eval, ContinuousLinearMap.comp_apply, inner_add_right,
        Complex.add_re, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hKad_re]
    have hcoerc := S.hK_coerc u_ad
    have hnorm_pos : 0 < ‖u_ad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ad_ne)
    nlinarith [S.hc0_pos, sq_nonneg ‖S.B u_ad‖]
  have h0_dom : (0 : ℂ).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (0 : ℂ).re := hdom 0 (by simp [hδ_pos])
  have hK0_u0 : S.K0plus (u_of 0) = f := by
    have := hu_sol 0 h0_dom
    unfold CoupledThermoelasticSystem.Leff at this
    simpa using this
  have hK0_sa : ∀ u v : Vu, inner ℂ (S.K0plus u) v = inner ℂ u (S.K0plus v) := by
    intro u v
    unfold CoupledThermoelasticSystem.K0plus
    simp only [clm_add_eval, ContinuousLinearMap.comp_apply, inner_add_left,
      inner_add_right, S.hK_sa, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, S.hP0_sa]
  have hK0_coerc : ∀ u : Vu, S.c0 * ‖u‖ ^ 2 ≤ (inner ℂ u (S.K0plus u)).re := by
    intro u
    unfold CoupledThermoelasticSystem.K0plus
    simp only [clm_add_eval, ContinuousLinearMap.comp_apply, inner_add_right,
      Complex.add_re, ContinuousLinearMap.adjoint_inner_right]
    have hP0_nn : 0 ≤ (inner ℂ (S.B u) (S.P0 (S.B u))).re := by
      have h1 : inner ℂ (S.B u) (S.P0 (S.B u)) = inner ℂ (S.P0 (S.B u)) (S.P0 (S.B u)) :=
        calc inner ℂ (S.B u) (S.P0 (S.B u)) = inner ℂ (S.B u) (S.P0 (S.P0 (S.B u))) := by rw [S.hP0_idem]
          _ = inner ℂ (S.P0 (S.B u)) (S.P0 (S.B u)) := (S.hP0_sa _ _).symm
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast; exact sq_nonneg _
    linarith [S.hK_coerc u]
  -- 1b. Direct proof of J0 - Jad ≥ 0
  have hJad_le_J0 : Jad ≤ J0 := by
    have hdiff' : (inner ℂ f (u_of 0) - inner ℂ f u_ad).re =
        (inner ℂ (u_of 0 - u_ad) (S.K0plus (u_of 0 - u_ad))).re + ‖S.B u_ad - S.P0 (S.B u_ad)‖ ^ 2 := by
      have hstep : inner ℂ f (u_of 0) - inner ℂ f u_ad =
          inner ℂ (u_of 0 - u_ad) (S.K0plus (u_of 0 - u_ad)) +
          inner ℂ u_ad (S.K0plus (u_of 0 - u_ad)) := by
        rw [← inner_sub_right, ← hK0_u0, hK0_sa]
        have hu : u_of 0 = (u_of 0 - u_ad) + u_ad := by abel
        conv_lhs => rw [hu]
        rw [inner_add_left]
        simp only [sub_add_cancel]
      have hstep2 : S.K0plus (u_of 0 - u_ad) = S.B.adjoint (S.B u_ad - S.P0 (S.B u_ad)) := by
        rw [map_sub, hK0_u0, ← hu_ad]
        unfold CoupledThermoelasticSystem.Kad CoupledThermoelasticSystem.K0plus
        simp only [clm_add_eval, ContinuousLinearMap.comp_apply, map_sub]
        abel
      have hstep3 : inner ℂ u_ad (S.K0plus (u_of 0 - u_ad)) =
          ((‖S.B u_ad - S.P0 (S.B u_ad)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hstep2, ContinuousLinearMap.adjoint_inner_right]
        have hzero : inner ℂ (S.P0 (S.B u_ad)) (S.B u_ad - S.P0 (S.B u_ad)) = 0 := by
          rw [S.hP0_sa, map_sub, S.hP0_idem, sub_self, inner_zero_right]
        have horth : inner ℂ (S.B u_ad) (S.B u_ad - S.P0 (S.B u_ad)) =
            inner ℂ (S.B u_ad - S.P0 (S.B u_ad)) (S.B u_ad - S.P0 (S.B u_ad)) := by
          rw [inner_sub_left, hzero, sub_zero]
        rw [horth, inner_self_eq_norm_sq_to_K]
        exact (Complex.ofReal_pow _ 2).symm
      rw [hstep, hstep3, Complex.add_re, Complex.ofReal_re]
    have hnn1 : 0 ≤ (inner ℂ (u_of 0 - u_ad) (S.K0plus (u_of 0 - u_ad))).re :=
      le_trans (mul_nonneg S.hc0_pos.le (sq_nonneg _)) (hK0_coerc _)
    have hnn2 : 0 ≤ ‖S.B u_ad - S.P0 (S.B u_ad)‖ ^ 2 := sq_nonneg _
    have : J0 - Jad = (inner ℂ f (u_of 0) - inner ℂ f u_ad).re := by simp [J0, Jad, J]
    linarith
  -- 2. J(s) properties on {Re s > -δ}: Re J(s) > 0, and on iω: Im J(iω) ≤ 0, δf(ω) ∈ [0, π/2)
  have hJ_re_pos : ∀ s : ℂ, -δ < s.re → 0 < (J s).re := by
    intro s hs
    have hds := hdom s hs
    rw [hJ_conj_quad s hds, Complex.star_def, Complex.conj_re]
    have hcoerc := (lem_schur_part4_coercivity S s hds).2
    have hun_pos : 0 < ‖u_of s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hu_ne s hds))
    by_cases hsr : 0 ≤ s.re
    · linarith [hcoerc.1 hsr (u_of s), mul_pos S.hc0_pos hun_pos]
    · push Not at hsr
      -- Use spectral representation on {Re s > -δ}
      have hspec := (lem_schur_part4_spectral S s (hdom_R s hs) (u_of s)).1
      rw [hspec]
      unfold stieltjesEff
      have hK0_ge : S.c0 * ‖u_of s‖ ^ 2 ≤ (inner ℂ (u_of s) (S.K0plus (u_of s))).re := hK0_coerc _
      have hB_le : ((S.modeMeas (u_of s)) Set.univ).toReal ≤ S.Δ_mat * (inner ℂ (u_of s) (S.K0plus (u_of s))).re := by
        unfold CoupledThermoelasticSystem.modeMeas
        rw [S.hspec_mass]
        have hP0_sub : ‖S.B (u_of s) - S.P0 (S.B (u_of s))‖ ^ 2 ≤ ‖S.B (u_of s)‖ ^ 2 := by
          have hpyth : ‖S.B (u_of s)‖ ^ 2 =
              ‖S.B (u_of s) - S.P0 (S.B (u_of s))‖ ^ 2 + ‖S.P0 (S.B (u_of s))‖ ^ 2 := by
            have h1 : inner ℂ (S.B (u_of s) - S.P0 (S.B (u_of s))) (S.P0 (S.B (u_of s))) = 0 := by
              rw [inner_sub_left]
              have hpp : inner ℂ (S.B (u_of s)) (S.P0 (S.B (u_of s))) =
                  inner ℂ (S.P0 (S.B (u_of s))) (S.P0 (S.B (u_of s))) :=
                calc inner ℂ (S.B (u_of s)) (S.P0 (S.B (u_of s)))
                    = inner ℂ (S.B (u_of s)) (S.P0 (S.P0 (S.B (u_of s)))) := by rw [S.hP0_idem]
                  _ = inner ℂ (S.P0 (S.B (u_of s))) (S.P0 (S.B (u_of s))) := (S.hP0_sa _ _).symm
              rw [hpp, sub_self]
            have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
            simpa [sq, sub_add_cancel] using h2
          linarith [sq_nonneg ‖S.P0 (S.B (u_of s))‖]
        have hK_le_K0 : (inner ℂ (u_of s) (S.K_iso (u_of s))).re ≤
            (inner ℂ (u_of s) (S.K0plus (u_of s))).re := by
          unfold CoupledThermoelasticSystem.K0plus
          simp only [clm_add_eval, ContinuousLinearMap.comp_apply, inner_add_right,
            Complex.add_re, ContinuousLinearMap.adjoint_inner_right]
          have hP0_nn : 0 ≤ (inner ℂ (S.B (u_of s)) (S.P0 (S.B (u_of s)))).re := by
            have h1 : inner ℂ (S.B (u_of s)) (S.P0 (S.B (u_of s))) =
                inner ℂ (S.P0 (S.B (u_of s))) (S.P0 (S.B (u_of s))) :=
              calc inner ℂ (S.B (u_of s)) (S.P0 (S.B (u_of s)))
                  = inner ℂ (S.B (u_of s)) (S.P0 (S.P0 (S.B (u_of s)))) := by rw [S.hP0_idem]
                _ = inner ℂ (S.P0 (S.B (u_of s))) (S.P0 (S.B (u_of s))) := (S.hP0_sa _ _).symm
            rw [h1, inner_self_eq_norm_sq_to_K]; norm_cast; exact sq_nonneg _
          linarith
        exact le_trans hP0_sub (le_trans (S.hB_ceiling (u_of s))
          (mul_le_mul_of_nonneg_left hK_le_K0 S.hΔ_nonneg))
      have hae_u : ∀ᵐ lam ∂(S.modeMeas (u_of s)), S.lamPlus ≤ lam :=
        contour_ae_ge (S.hspec_supp (S.B (u_of s)))
      have hδ_lt : δ < S.lamPlus := by
        unfold δ; rw [div_lt_iff₀ (by have := S.hΔ_nonneg; positivity)]; nlinarith [S.hlam_pos, S.hΔ_nonneg]
      haveI : IsFiniteMeasure (S.modeMeas (u_of s)) := S.hspec_finite (S.B (u_of s))
      have hint_s : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) (S.modeMeas (u_of s)) := by
        have hbd : ∀ᵐ (lam : ℝ) ∂(S.modeMeas (u_of s)), ‖s / (s + (lam : ℂ))‖ ≤ ‖s‖ / (S.lamPlus - δ) := by
          filter_upwards [hae_u] with lam hlam_le
          rw [norm_div]
          have hre : S.lamPlus - δ ≤ (s + (lam : ℂ)).re := by simp; linarith
          exact div_le_div_of_nonneg_left (norm_nonneg s) (by linarith) (le_trans hre (Complex.re_le_norm _))
        exact (integrable_const _).mono'
          (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable hbd
      rw [Complex.add_re, Complex.ofReal_re, complex_re_integral hint_s]
      have hpt : ∀ᵐ (lam : ℝ) ∂(S.modeMeas (u_of s)), -(δ / (S.lamPlus - δ)) ≤ (s / (s + (lam : ℂ))).re := by
        filter_upwards [hae_u] with lam hlam_le
        have hre_pos : 0 < s.re + lam := by linarith
        have hre_ge : S.lamPlus - δ ≤ s.re + lam := by linarith
        have hdiv_re : (s / (s + (lam : ℂ))).re =
            (s.re * (s.re + lam) + s.im ^ 2) / ‖s + (lam : ℂ)‖ ^ 2 := by
          rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, ← Complex.sq_norm]
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
            Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
          ring
        rw [hdiv_re]
        have hnsq_ge : (s.re + lam) ^ 2 ≤ ‖s + (lam : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
          nlinarith [sq_nonneg s.im]
        have hnsq_pos : 0 < ‖s + (lam : ℂ)‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hre_pos) hnsq_ge
        have h1 : s.re * (s.re + lam) / ‖s + (lam : ℂ)‖ ^ 2 ≤
            (s.re * (s.re + lam) + s.im ^ 2) / ‖s + (lam : ℂ)‖ ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg s.im]) hnsq_pos.le
        have h2 : s.re / (s.re + lam) ≤ s.re * (s.re + lam) / ‖s + (lam : ℂ)‖ ^ 2 := by
          rw [div_le_div_iff₀ hre_pos hnsq_pos]; nlinarith
        have h3 : -(δ / (S.lamPlus - δ)) ≤ s.re / (s.re + lam) := by
          rw [← neg_div, div_le_div_iff₀ (by linarith) hre_pos]; nlinarith
        exact le_trans (le_trans h3 h2) h1
      have hlb : -(δ / (S.lamPlus - δ)) * ((S.modeMeas (u_of s)) Set.univ).toReal ≤
          ∫ lam, (s / (s + (lam : ℂ))).re ∂(S.modeMeas (u_of s)) := by
        simpa [Measure.real, mul_comm] using
          integral_mono_ae (integrable_const _) (Complex.reCLM.integrable_comp hint_s) hpt
      have hfrac : (δ / (S.lamPlus - δ)) * S.Δ_mat < 1 := by
        rw [mul_comm, mul_div_assoc', div_lt_one (by linarith)]
        unfold δ
        rw [← sub_pos]
        have hId : S.lamPlus - S.lamPlus / (2 * (1 + S.Δ_mat)) -
            S.Δ_mat * (S.lamPlus / (2 * (1 + S.Δ_mat))) =
            S.lamPlus * (1 + S.Δ_mat) / (2 * (1 + S.Δ_mat)) := by
          have h1d : 1 + S.Δ_mat ≠ 0 := by linarith [S.hΔ_nonneg]
          field_simp [h1d]; ring
        rw [hId]; have := S.hlam_pos; have := S.hΔ_nonneg; positivity
      have hK0_pos : 0 < (inner ℂ (u_of s) (S.K0plus (u_of s))).re := by
        linarith [mul_pos S.hc0_pos hun_pos]
      have hfrac_nn : 0 ≤ δ / (S.lamPlus - δ) := by positivity
      nlinarith
  have hJ_im_nonpos : ∀ (ω : ℝ), 0 < ω → (J (Complex.I * (ω : ℂ))).im ≤ 0 := by
    intro ω hω
    have hs : (Complex.I * (ω : ℂ)).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (Complex.I * (ω : ℂ)).re :=
      Or.inl (by simp [hω.ne'])
    rw [hJ_conj_quad _ hs, Complex.star_def, Complex.conj_im, neg_nonpos]
    rw [(lem_schur_part4_spectral S (Complex.I * (ω : ℂ)) (Or.inl (by simp [hω.ne'])) (u_of (Complex.I * (ω : ℂ)))).1]
    unfold stieltjesEff
    haveI : IsFiniteMeasure (S.modeMeas (u_of (Complex.I * (ω : ℂ)))) := S.hspec_finite _
    have hint : Integrable (fun lam : ℝ => (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ)))
        (S.modeMeas (u_of (Complex.I * (ω : ℂ)))) := by
      refine (integrable_const 1).mono'
        (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable ?_
      filter_upwards with lam
      have hnorm : ω ≤ ‖Complex.I * (ω : ℂ) + (lam : ℂ)‖ := by
        have h := Complex.abs_im_le_norm (Complex.I * (ω : ℂ) + (lam : ℂ))
        simp [abs_of_pos hω] at h; exact h
      rw [norm_div, div_le_one (lt_of_lt_of_le hω hnorm)]
      simpa [abs_of_pos hω] using hnorm
    rw [Complex.add_im, Complex.ofReal_im, zero_add, complex_im_integral hint]
    refine integral_nonneg_of_ae ((contour_ae_ge (S.hspec_supp _)).mono fun lam hlam_le => ?_)
    have hpt : ((Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))).im =
        ω * lam / (ω ^ 2 + lam ^ 2) := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, Complex.normSq_apply]
      simp; ring
    change 0 ≤ ((Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ))).im
    rw [hpt]
    have hlp : 0 < lam := lt_of_lt_of_le S.hlam_pos hlam_le
    positivity
  have hδf_bounds : ∀ ω > 0, 0 ≤ δf ω ∧ δf ω < Real.pi / 2 := by
    intro ω hω
    have hre : 0 < (J (Complex.I * (ω : ℂ))).re := hJ_re_pos _ (by simp [hδ_pos])
    have him : (J (Complex.I * (ω : ℂ))).im ≤ 0 := hJ_im_nonpos ω hω
    simp only [δf]
    rw [complex_arg_eq_arctan_of_re_pos hre]
    constructor
    · have hdiv : (J (Complex.I * (ω : ℂ))).im / (J (Complex.I * (ω : ℂ))).re ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg him hre.le
      have harc : Real.arctan ((J (Complex.I * (ω : ℂ))).im / (J (Complex.I * (ω : ℂ))).re) ≤ 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_mono hdiv
      linarith
    · have := Real.neg_pi_div_two_lt_arctan ((J (Complex.I * (ω : ℂ))).im / (J (Complex.I * (ω : ℂ))).re)
      linarith
  -- 3. Holomorphy of J on {Re s > -δ}
  have hu_diff : DifferentiableOn ℂ u_of {s : ℂ | -δ < s.re} :=
    contour_u_of_diff S f u_of hu_sol
  have hJ_holo : DifferentiableOn ℂ J {s : ℂ | -δ < s.re} := by
    intro s hs
    have hinner : DifferentiableAt ℂ (fun v : Vu => inner ℂ f v) (u_of s) :=
      (innerSL ℂ f).differentiableAt
    exact hinner.comp_differentiableWithinAt s (hu_diff s hs)
  -- 4. Uniform limits of J(s) at 0 and ∞ on right half-plane
  have hLeff_rhp_bound : ∀ s : ℂ, 0 ≤ s.re → ∀ u : Vu, S.c0 * ‖u‖ ≤ ‖S.Leff s u‖ := by
    intro s hsr u
    have h1 := (lem_schur_part4_coercivity S s (hdom s (by linarith))).2.1 hsr u
    have h2 : (inner ℂ u (S.Leff s u)).re ≤ ‖u‖ * ‖S.Leff s u‖ :=
      le_trans (Complex.re_le_norm _) (norm_inner_le_norm u (S.Leff s u))
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hnp : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h3 : (S.c0 * ‖u‖) * ‖u‖ ≤ ‖S.Leff s u‖ * ‖u‖ := by nlinarith
      exact le_of_mul_le_mul_right h3 hnp
  have hJ_lim0 : ∀ ε > 0, ∃ r > 0, ∀ (ρ θ : ℝ), 0 < ρ → ρ < r →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖J ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (J0 : ℂ)‖ < ε := by
    intro ε hε
    have hJ0_real : J 0 = (J0 : ℂ) := by
      have hsym := hreal_symm 0 h0_dom
      simp only [star_zero] at hsym
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im]
        have him := congr_arg Complex.im hsym
        simp only [Complex.star_def, Complex.conj_im] at him
        change (inner ℂ f (u_of 0)).im = 0
        linarith
    set C0 : ℝ := (‖f‖ * ‖S.B.adjoint‖ * ‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖) / (S.c0 * S.lamPlus)
    have hC0_nn : 0 ≤ C0 := by have := S.hc0_pos; have := S.hlam_pos; positivity
    refine ⟨ε / (C0 + 1), by positivity, fun ρ θ hρ hρr hθ => ?_⟩
    set s : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hs_norm : ‖s‖ = ρ := by simp [s, Complex.norm_exp_I_mul_ofReal, abs_of_pos hρ]
    have hs_re_nn : 0 ≤ s.re := by
      dsimp only [s]; rw [exp_I_mul_re]; exact mul_nonneg hρ.le (Real.cos_nonneg_of_mem_Icc hθ)
    have hs_dom := hdom s (by linarith)
    have heq : S.Leff s (u_of s - u_of 0) = -(s • S.B.adjoint (S.R s (S.B (u_of 0)))) := by
      rw [map_sub, hu_sol s hs_dom]
      unfold CoupledThermoelasticSystem.Leff
      simp only [clm_add_eval, clm_smul_eval,
        ContinuousLinearMap.comp_apply, hK0_u0]
      abel
    have hR_bound : ‖S.R s (S.B (u_of 0))‖ ≤ ‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ / S.lamPlus := by
      have hsq := S.hR_norm_sq s (S.B (u_of 0)) (Or.inr (by linarith [S.hlam_pos, hs_re_nn]))
      haveI : IsFiniteMeasure (S.specMeas (S.B (u_of 0))) := S.hspec_finite _
      have hae_x := contour_ae_ge (S.hspec_supp (S.B (u_of 0)))
      have hle_sq : ‖S.R s (S.B (u_of 0))‖ ^ 2 ≤ (‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ / S.lamPlus) ^ 2 := by
        rw [hsq]
        have hint : Integrable (fun lam : ℝ => (1 : ℝ) / ‖s + (lam : ℂ)‖ ^ 2) (S.specMeas (S.B (u_of 0))) := by
          refine (integrable_const (1 / S.lamPlus ^ 2)).mono'
            ((measurable_const.div ((measurable_const.add Complex.measurable_ofReal).norm.pow_const 2)).aestronglyMeasurable) ?_
          filter_upwards [hae_x] with lam hlam_le
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hre : S.lamPlus ≤ (s + (lam : ℂ)).re := by simp; linarith
          have hle : S.lamPlus ≤ ‖s + (lam : ℂ)‖ := le_trans hre (Complex.re_le_norm _)
          exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos S.hlam_pos)
            (by nlinarith [S.hlam_pos])
        calc ∫ lam, (1 : ℝ) / ‖s + (lam : ℂ)‖ ^ 2 ∂(S.specMeas (S.B (u_of 0)))
            ≤ ∫ _lam, (1 / S.lamPlus ^ 2) ∂(S.specMeas (S.B (u_of 0))) := by
              refine integral_mono_ae hint (integrable_const _) ?_
              filter_upwards [hae_x] with lam hlam_le
              have hre : S.lamPlus ≤ (s + (lam : ℂ)).re := by simp; linarith
              have hle : S.lamPlus ≤ ‖s + (lam : ℂ)‖ := le_trans hre (Complex.re_le_norm _)
              exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos S.hlam_pos)
                (by nlinarith [S.hlam_pos])
          _ = (‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ / S.lamPlus) ^ 2 := by
              rw [integral_const, smul_eq_mul, Measure.real, S.hspec_mass]; ring
      nlinarith [norm_nonneg (S.R s (S.B (u_of 0))),
        div_nonneg (norm_nonneg (S.B (u_of 0) - S.P0 (S.B (u_of 0)))) S.hlam_pos.le]
    have hu_diff_bd : ‖u_of s - u_of 0‖ ≤
        (ρ * ‖S.B.adjoint‖ * ‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖) / (S.c0 * S.lamPlus) := by
      have h1 := hLeff_rhp_bound s hs_re_nn (u_of s - u_of 0)
      rw [heq, norm_neg, norm_smul, hs_norm] at h1
      have h2 : ‖S.B.adjoint (S.R s (S.B (u_of 0)))‖ ≤
          ‖S.B.adjoint‖ * (‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ / S.lamPlus) :=
        le_trans (S.B.adjoint.le_opNorm _) (mul_le_mul_of_nonneg_left hR_bound (norm_nonneg _))
      have h3 : S.c0 * ‖u_of s - u_of 0‖ ≤
          ρ * (‖S.B.adjoint‖ * (‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ / S.lamPlus)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 hρ.le)
      rw [le_div_iff₀ (mul_pos S.hc0_pos S.hlam_pos)]
      have h4 : ρ * (‖S.B.adjoint‖ * (‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ / S.lamPlus)) * S.lamPlus =
          ρ * ‖S.B.adjoint‖ * ‖S.B (u_of 0) - S.P0 (S.B (u_of 0))‖ := by
        field_simp [S.hlam_pos.ne']
      nlinarith [S.hlam_pos]
    rw [← hJ0_real]
    calc ‖J s - J 0‖ = ‖inner ℂ f (u_of s - u_of 0)‖ := by simp [J, inner_sub_right]
      _ ≤ ‖f‖ * ‖u_of s - u_of 0‖ := norm_inner_le_norm _ _
      _ ≤ ρ * C0 := by
          have := mul_le_mul_of_nonneg_left hu_diff_bd (norm_nonneg f)
          refine le_trans this (le_of_eq ?_)
          unfold C0; ring
      _ < ε := by
          have h1 : ρ * (C0 + 1) < ε := (lt_div_iff₀ (by positivity)).mp hρr
          nlinarith
  have hJ_limInf : ∀ ε > 0, ∃ R0 > 0, ∀ (R θ : ℝ), R0 < R →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖J ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (Jad : ℂ)‖ < ε := by
    intro ε hε
    have hJad_real : inner ℂ f u_ad = (Jad : ℂ) := by
      have hKad_sa : inner ℂ (S.Kad u_ad) u_ad = inner ℂ u_ad (S.Kad u_ad) := by
        unfold CoupledThermoelasticSystem.Kad
        simp only [clm_add_eval, ContinuousLinearMap.comp_apply, inner_add_left,
          inner_add_right, S.hK_sa, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_right]
      have hconj : star (inner ℂ f u_ad) = inner ℂ f u_ad := by
        rw [← hu_ad]
        calc star (inner ℂ (S.Kad u_ad) u_ad) = inner ℂ u_ad (S.Kad u_ad) := inner_conj_symm _ _
          _ = inner ℂ (S.Kad u_ad) u_ad := hKad_sa.symm
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im]
        have him := congr_arg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
    set x_ad : H := S.B u_ad
    haveI : IsFiniteMeasure (S.specMeas x_ad) := S.hspec_finite x_ad
    have hae_ad := contour_ae_ge (S.hspec_supp x_ad)
    -- ∫ lam² / (R² + lam²) ∂(specMeas x_ad) → 0 as R → ∞ by DCT
    have hdct : Tendsto (fun R : ℝ => ∫ lam, lam ^ 2 / (R ^ 2 + lam ^ 2) ∂(S.specMeas x_ad))
        atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _lam : ℝ, (0 : ℝ) ∂(S.specMeas x_ad) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
        (integrable_const 1) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact ((continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
          (fun lam => ne_of_gt (by positivity : 0 < R ^ 2 + lam ^ 2))).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        filter_upwards with lam
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith [sq_nonneg R]) (by positivity)
      · filter_upwards with lam
        have h1 : Tendsto (fun R : ℝ => lam ^ 2 * (R ^ 2 + lam ^ 2)⁻¹) atTop (nhds (lam ^ 2 * 0)) := by
          refine tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ?_)
          exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
        simpa [div_eq_mul_inv] using h1
    set C_inf : ℝ := (‖f‖ * ‖S.B.adjoint‖) / S.c0
    have hC_nn : 0 ≤ C_inf := by have := S.hc0_pos; positivity
    set η : ℝ := (ε / (C_inf + 1)) ^ 2
    have hη_pos : 0 < η := by positivity
    rw [Metric.tendsto_nhds] at hdct
    obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp (hdct η hη_pos)
    refine ⟨max R1 1, by positivity, fun R θ hR hθ => ?_⟩
    have hR_ge : R1 ≤ R := le_trans (le_max_left _ _) hR.le
    have hR_pos : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) hR)
    set s : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hs_norm : ‖s‖ = R := by simp [s, Complex.norm_exp_I_mul_ofReal, abs_of_pos hR_pos]
    have hs_re_nn : 0 ≤ s.re := by
      dsimp only [s]; rw [exp_I_mul_re]; exact mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hθ)
    have hs_dom := hdom s (by linarith)
    have hs_domR : s.im ≠ 0 ∨ -S.lamPlus < s.re := Or.inr (by linarith [S.hlam_pos])
    -- Key identity: L_eff(s) (u_of s - u_ad) = B* ((x_ad - P0 x_ad) - s • R s x_ad)
    have heq : S.Leff s (u_of s - u_ad) = S.B.adjoint ((x_ad - S.P0 x_ad) - s • S.R s x_ad) := by
      rw [map_sub, hu_sol s hs_dom, ← hu_ad]
      unfold CoupledThermoelasticSystem.Kad CoupledThermoelasticSystem.Leff CoupledThermoelasticSystem.K0plus
      simp only [clm_add_eval, ContinuousLinearMap.comp_apply,
        clm_smul_eval, x_ad, map_sub, map_smul]
      abel
    -- Key norm identity via reusable helper
    have hres_sq : ‖(x_ad - S.P0 x_ad) - s • S.R s x_ad‖ ^ 2 ≤
        ∫ lam, lam ^ 2 / (R ^ 2 + lam ^ 2) ∂(S.specMeas x_ad) := by
      have h := rhp_res_norm_sq_le S x_ad s hs_re_nn (by rw [hs_norm]; exact hR_pos)
      rwa [hs_norm] at h
    have hlt_η : ∫ lam, lam ^ 2 / (R ^ 2 + lam ^ 2) ∂(S.specMeas x_ad) < η := by
      have h := hR1 R hR_ge
      rw [Real.dist_eq, sub_zero] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    have hres_lt : ‖(x_ad - S.P0 x_ad) - s • S.R s x_ad‖ < ε / (C_inf + 1) := by
      have hsq : ‖(x_ad - S.P0 x_ad) - s • S.R s x_ad‖ ^ 2 < (ε / (C_inf + 1)) ^ 2 :=
        lt_of_le_of_lt hres_sq hlt_η
      nlinarith [norm_nonneg ((x_ad - S.P0 x_ad) - s • S.R s x_ad),
        div_nonneg hε.le (by positivity : (0 : ℝ) ≤ C_inf + 1)]
    have hu_diff_bd : ‖u_of s - u_ad‖ ≤ (‖S.B.adjoint‖ / S.c0) * ‖(x_ad - S.P0 x_ad) - s • S.R s x_ad‖ := by
      have h1 := hLeff_rhp_bound s hs_re_nn (u_of s - u_ad)
      rw [heq] at h1
      have h2 := le_trans h1 (S.B.adjoint.le_opNorm _)
      rw [div_mul_eq_mul_div, le_div_iff₀ S.hc0_pos]
      linarith
    rw [← hJad_real]
    calc ‖J s - inner ℂ f u_ad‖ = ‖inner ℂ f (u_of s - u_ad)‖ := by simp [J, inner_sub_right]
      _ ≤ ‖f‖ * ‖u_of s - u_ad‖ := norm_inner_le_norm _ _
      _ ≤ C_inf * ‖(x_ad - S.P0 x_ad) - s • S.R s x_ad‖ := by
          have := mul_le_mul_of_nonneg_left hu_diff_bd (norm_nonneg f)
          refine le_trans this (le_of_eq ?_)
          unfold C_inf; ring
      _ ≤ C_inf * (ε / (C_inf + 1)) := mul_le_mul_of_nonneg_left hres_lt.le hC_nn
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  -- 5. Apply rhp_contour_sum_rule to F₁(s) = -Complex.log (J s) for compliance log-phase sum rule
  have hlog_rule : IntegrableOn (fun ω : ℝ => δf ω / ω) (Set.Ioi 0) ∧
      (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), δf ω / ω = Real.log (J0 / Jad) := by
    set F1 : ℂ → ℂ := fun s => -Complex.log (J s)
    have hF1_holo : DifferentiableOn ℂ F1 {s : ℂ | -δ < s.re} := by
      intro s hs
      exact ((Complex.differentiableAt_log (Or.inl (hJ_re_pos s hs))).comp_differentiableWithinAt s
        (hJ_holo s hs)).neg
    have hF1_conj : ∀ (ω : ℝ), 0 < ω → F1 (-(Complex.I * (ω : ℂ))) = star (F1 (Complex.I * (ω : ℂ))) := by
      intro ω hω
      have hs : (Complex.I * (ω : ℂ)).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (Complex.I * (ω : ℂ)).re :=
        Or.inl (by simp [hω.ne'])
      have hJconj : J (-(Complex.I * (ω : ℂ))) = star (J (Complex.I * (ω : ℂ))) := by
        have hst : star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) := by simp [Complex.star_def]
        rw [← hst]
        exact hreal_symm (Complex.I * (ω : ℂ)) hs
      have hre : 0 < (J (Complex.I * (ω : ℂ))).re := hJ_re_pos _ (by simp [hδ_pos])
      simp only [F1, hJconj, star_neg]
      congr 1
      apply Complex.ext
      · simp [Complex.log_re, Complex.star_def]
      · simp [Complex.log_im, Complex.star_def, complex_arg_conj_of_re_pos hre]
    have hF1_im : ∀ (ω : ℝ), 0 < ω → (F1 (Complex.I * (ω : ℂ))).im = δf ω := by
      intro ω _; simp [F1, δf, Complex.log_im]
    have hF1_nn : ∀ (ω : ℝ), 0 < ω → 0 ≤ (F1 (Complex.I * (ω : ℂ))).im := fun ω hω => by
      rw [hF1_im ω hω]; exact (hδf_bounds ω hω).1
    have hF1_lim0 : ∀ ε > 0, ∃ r > 0, ∀ (ρ θ : ℝ), 0 < ρ → ρ < r →
        θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖F1 ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((-Real.log J0 : ℝ) : ℂ)‖ < ε := by
      intro ε hε
      have hJ0_pos : 0 < J0 := lt_of_lt_of_le hJad_pos hJad_le_J0
      have hcont : ContinuousAt (fun z : ℂ => -Complex.log z) (J0 : ℂ) :=
        (Complex.differentiableAt_log (Or.inl (by simp [hJ0_pos]))).continuousAt.neg
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨η, hη, hη_ball⟩ := hcont ε hε
      obtain ⟨r, hr, hJr⟩ := hJ_lim0 η hη
      refine ⟨r, hr, fun ρ θ hρ hρr hθ => ?_⟩
      have heq : ((-Real.log J0 : ℝ) : ℂ) = -Complex.log (J0 : ℂ) := by
        rw [Complex.ofReal_neg, Complex.ofReal_log hJ0_pos.le]
      rw [heq]
      simpa [F1, dist_eq_norm] using hη_ball (by simpa [dist_eq_norm] using hJr ρ θ hρ hρr hθ)
    have hF1_limInf : ∀ ε > 0, ∃ R0 > 0, ∀ (R θ : ℝ), R0 < R →
        θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖F1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((-Real.log Jad : ℝ) : ℂ)‖ < ε := by
      intro ε hε
      have hcont : ContinuousAt (fun z : ℂ => -Complex.log z) (Jad : ℂ) :=
        (Complex.differentiableAt_log (Or.inl (by simp [hJad_pos]))).continuousAt.neg
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨η, hη, hη_ball⟩ := hcont ε hε
      obtain ⟨R0, hR0, hJR⟩ := hJ_limInf η hη
      refine ⟨R0, hR0, fun R θ hR hθ => ?_⟩
      have heq : ((-Real.log Jad : ℝ) : ℂ) = -Complex.log (Jad : ℂ) := by
        rw [Complex.ofReal_neg, Complex.ofReal_log hJad_pos.le]
      rw [heq]
      simpa [F1, dist_eq_norm] using hη_ball (by simpa [dist_eq_norm] using hJR R θ hR hθ)
    have hmain := rhp_contour_sum_rule F1 δ (-Real.log J0) (-Real.log Jad)
      hδ_pos hF1_holo hF1_conj hF1_nn hF1_lim0 hF1_limInf
    have hcongr : Set.EqOn (fun ω : ℝ => (F1 (Complex.I * (ω : ℂ))).im / ω)
        (fun ω : ℝ => δf ω / ω) (Set.Ioi 0) := fun ω hω => by dsimp only; rw [hF1_im ω hω]
    refine ⟨hmain.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, hmain.2]
    have hJ0_pos : 0 < J0 := lt_of_lt_of_le hJad_pos hJad_le_J0
    rw [Real.log_div hJ0_pos.ne' hJad_pos.ne']
    ring
  -- 6. Apply rhp_contour_sum_rule to F₂(s) = -J(s) for Levin FDT mirror-variance sum rule
  have hvar_rule : IntegrableOn SxTE (Set.Ioi 0) ∧
      ∫ f_hz in Set.Ioi (0 : ℝ), SxTE f_hz = (kB * T₀ / F₀ ^ 2) * (J0 - Jad) := by
    set F2 : ℂ → ℂ := fun s => -J s
    have hF2_holo : DifferentiableOn ℂ F2 {s : ℂ | -δ < s.re} := hJ_holo.neg
    have hF2_conj : ∀ (ω : ℝ), 0 < ω → F2 (-(Complex.I * (ω : ℂ))) = star (F2 (Complex.I * (ω : ℂ))) := by
      intro ω hω
      have hs : (Complex.I * (ω : ℂ)).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (Complex.I * (ω : ℂ)).re :=
        Or.inl (by simp [hω.ne'])
      have hst : star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) := by simp [Complex.star_def]
      simp only [F2, J, star_neg, ← hst, hreal_symm (Complex.I * (ω : ℂ)) hs]
    have hF2_nn : ∀ (ω : ℝ), 0 < ω → 0 ≤ (F2 (Complex.I * (ω : ℂ))).im := fun ω hω => by
      simp only [F2, Complex.neg_im, neg_nonneg]; exact hJ_im_nonpos ω hω
    have hF2_lim0 : ∀ ε > 0, ∃ r > 0, ∀ (ρ θ : ℝ), 0 < ρ → ρ < r →
        θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖F2 ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((-J0 : ℝ) : ℂ)‖ < ε := by
      intro ε hε
      obtain ⟨r, hr, hJr⟩ := hJ_lim0 ε hε
      refine ⟨r, hr, fun ρ θ hρ hρr hθ => ?_⟩
      have heq : F2 ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((-J0 : ℝ) : ℂ) =
          -(J ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (J0 : ℂ)) := by
        simp only [F2, Complex.ofReal_neg]; ring
      rw [heq, norm_neg]
      exact hJr ρ θ hρ hρr hθ
    have hF2_limInf : ∀ ε > 0, ∃ R0 > 0, ∀ (R θ : ℝ), R0 < R →
        θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖F2 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((-Jad : ℝ) : ℂ)‖ < ε := by
      intro ε hε
      obtain ⟨R0, hR0, hJR⟩ := hJ_limInf ε hε
      refine ⟨R0, hR0, fun R θ hR hθ => ?_⟩
      have heq : F2 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ((-Jad : ℝ) : ℂ) =
          -(J ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (Jad : ℂ)) := by
        simp only [F2, Complex.ofReal_neg]; ring
      rw [heq, norm_neg]
      exact hJR R θ hR hθ
    have hmain := rhp_contour_sum_rule F2 δ (-J0) (-Jad)
      hδ_pos hF2_holo hF2_conj hF2_nn hF2_lim0 hF2_limInf
    -- Change of variables ω = 2 π f_hz
    have hc_pos : 0 < 2 * Real.pi := by positivity
    set g_ω : ℝ → ℝ := fun ω => (F2 (Complex.I * (ω : ℂ))).im / ω
    have hSx_eq : ∀ f_hz : ℝ, SxTE f_hz = (4 * kB * T₀ / F₀ ^ 2) * g_ω (2 * Real.pi * f_hz) := by
      intro f_hz
      simp only [SxTE, g_ω, F2, Complex.neg_im]
      by_cases hf0 : f_hz = 0
      · simp [hf0]
      · field_simp [hf0, Real.pi_ne_zero, hF₀.ne']
        ring
    have hcomp_int : IntegrableOn (fun f_hz : ℝ => g_ω (2 * Real.pi * f_hz)) (Set.Ioi 0) := by
      have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g_ω (0 : ℝ) hc_pos).mpr
        (by simpa [mul_zero] using hmain.1)
      exact h
    have hSx_int : IntegrableOn SxTE (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hcomp_int.const_mul (4 * kB * T₀ / F₀ ^ 2))
        (fun f_hz _ => (hSx_eq f_hz).symm) measurableSet_Ioi
    refine ⟨hSx_int, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun f_hz _ => hSx_eq f_hz,
      integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi g_ω (0 : ℝ) hc_pos]
    simp only [mul_zero, smul_eq_mul]
    have hval : ∫ ω in Set.Ioi (0 : ℝ), g_ω ω = (Real.pi / 2) * (J0 - Jad) := by
      have h := hmain.2
      have h1 : -Jad - -J0 = J0 - Jad := by ring
      rw [h1] at h
      field_simp [Real.pi_ne_zero] at h ⊢
      linarith
    rw [hval]
    field_simp [Real.pi_ne_zero, hF₀.ne']
    ring
  exact ⟨⟨hJad_pos, hJad_le_J0⟩, hδf_bounds, hlog_rule, hvar_rule⟩

end ThermoelasticDamping.Proofs

end