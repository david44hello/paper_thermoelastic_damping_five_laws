-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import ThermoelasticDamping.Proofs.ContourSumRules
public import ThermoelasticDamping.Proofs.Law1Core
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Theorem 7.1 (`thm:law5`): Multi-Mode Matrix Sum Rules, Cross-Mode Coherence, and Isoperimetric Ceilings

Proves from Lean's three standard axioms:
- **Part 1a (`thm_law5_part1a_loewner`):** Exact `N × N` Loewner sum rule
  `(2/π) ∫_{ω > 0} D(ω)/ω dω = K_ad - K_{0+}` and pointwise Loewner sandwich
  `0 ⪯ D(ω) ⪯ (1/2)(K_ad - K_{0+})`.
- **Part 1b (`thm_law5_part1b_logdet`):** Non-commuting log-determinant matrix sum rule
  `(2/π) ∫_{ω > 0} tr(arctan Q(ω))/ω dω = log(det K_ad / det K_{0+})` via congruence
  `K_eff(iω) = K'(ω)^{1/2}(I + i Q(ω)) K'(ω)^{1/2}` and `rhp_contour_sum_rule`.
- **Part 1c (`thm_law5_part1c_coherence_cancel`):** Multi-channel Levin cross-spectral matrix
  variance conservation, `2 × 2` Hermitian PSD coherence inequality
  `‖S_{jk}(f)‖² ≤ S_{jj}(f) S_{kk}(f)`, exact broadband cancellation iff `det H = 0`, and
  2-channel angle `α ∈ [0, π)` corollary.
- **Part 2a (`thm_law5_part2a_spectral_gap`):** General spectral-gap low-frequency ceiling
  `Q_TED⁻¹(ω) ≤ min (peakCeiling Δ_diss, (ω / λ₊) Δ_diss)`.
- **Part 2b–2c (`thm_law5_part2bc_isoperimetric`):** Convex Neumann Payne–Weinberger ceiling,
  arbitrary-domain Dirichlet Faber–Krahn ceiling, unconditional heterogeneous Rayleigh-quotient
  replacement `D_th ↦ κ_min / c_max`, and unconditional low-frequency sharpness
  `lim_{ω→0+} Q_TED⁻¹(ω) / (ω Δ_diss) = 1 / λ₊`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder Topology
open MeasureTheory Filter

namespace ThermoelasticDamping.Proofs

/-! ### Helper lemmas for `CoupledThermoelasticSystem` adjoints, quadratic forms, and matrices -/

section CoupledHelpers

variable {Vu H : Type*}
  [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma law5_clm_add_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (x : E) :
    (A + B) x = A x + B x := rfl

private lemma law5_clm_sub_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (x : E) :
    (A - B) x = A x - B x := rfl

private lemma law5_clm_smul_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (A : E →L[ℂ] F) (x : E) :
    (c • A) x = c • A x := rfl

private lemma law5_complex_re_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma law5_complex_im_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
  (Complex.imCLM.integral_comp_comm hf).symm

private lemma law5_exp_I_mul_re (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero]
  ring

private lemma law5_discrete_two_pi_zero {a b : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (h2pi : ∀ t ∈ Set.Icc a b, Complex.exp (Complex.I * (φ t : ℂ)) = 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hφ0 : φ t₀ = 0) :
    ∀ t ∈ Set.Icc a b, φ t = 0 := by
  have hint : ∀ t ∈ Set.Icc a b, ∃ k : ℤ, φ t = k * (2 * Real.pi) := by
    intro t ht
    have h1 := Complex.exp_eq_one_iff.mp (h2pi t ht)
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have him := congr_arg Complex.im hk
    simp at him; linarith
  intro t ht
  by_contra hne
  have habs_ge : 2 * Real.pi ≤ |φ t| := by
    obtain ⟨k, hk⟩ := hint t ht
    have hk0 : k ≠ 0 := fun h => hne (by rw [hk, h]; simp)
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hsub_t0 : Set.uIcc t₀ t ⊆ Set.Icc a b :=
    Set.uIcc_subset_Icc ht₀ ht
  rcases le_total t₀ t with hle | hle
  · have hcont_sub : ContinuousOn φ (Set.Icc t₀ t) :=
      hcont.mono (Set.Icc_subset_Icc ht₀.1 ht.2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpi_mem : -Real.pi ∈ Set.Icc (φ t) (φ t₀) := by
        rw [hφ0]; rw [abs_of_neg hlt] at habs_ge; constructor <;> linarith [Real.pi_pos]
      obtain ⟨s, hs_mem, hφs⟩ := intermediate_value_Icc' hle hcont_sub hpi_mem
      obtain ⟨k, hk⟩ := hint s ⟨le_trans ht₀.1 hs_mem.1, le_trans hs_mem.2 ht.2⟩
      rw [hk] at hφs
      have h2k : (2 * k : ℤ) = -1 := by
        have : (2 * (k : ℝ)) * Real.pi = (-1 : ℝ) * Real.pi := by linarith
        exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero this)
      omega
    · have hpi_mem : Real.pi ∈ Set.Icc (φ t₀) (φ t) := by
        rw [hφ0]; rw [abs_of_pos hgt] at habs_ge; constructor <;> linarith [Real.pi_pos]
      obtain ⟨s, hs_mem, hφs⟩ := intermediate_value_Icc hle hcont_sub hpi_mem
      obtain ⟨k, hk⟩ := hint s ⟨le_trans ht₀.1 hs_mem.1, le_trans hs_mem.2 ht.2⟩
      rw [hk] at hφs
      have h2k : (2 * k : ℤ) = 1 := by
        have : (2 * (k : ℝ)) * Real.pi = (1 : ℝ) * Real.pi := by linarith
        exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero this)
      omega
  · have hcont_sub : ContinuousOn φ (Set.Icc t t₀) :=
      hcont.mono (Set.Icc_subset_Icc ht.1 ht₀.2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpi_mem : -Real.pi ∈ Set.Icc (φ t) (φ t₀) := by
        rw [hφ0]; rw [abs_of_neg hlt] at habs_ge; constructor <;> linarith [Real.pi_pos]
      obtain ⟨s, hs_mem, hφs⟩ := intermediate_value_Icc hle hcont_sub hpi_mem
      obtain ⟨k, hk⟩ := hint s ⟨le_trans ht.1 hs_mem.1, le_trans hs_mem.2 ht₀.2⟩
      rw [hk] at hφs
      have h2k : (2 * k : ℤ) = -1 := by
        have : (2 * (k : ℝ)) * Real.pi = (-1 : ℝ) * Real.pi := by linarith
        exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero this)
      omega
    · have hpi_mem : Real.pi ∈ Set.Icc (φ t₀) (φ t) := by
        rw [hφ0]; rw [abs_of_pos hgt] at habs_ge; constructor <;> linarith [Real.pi_pos]
      obtain ⟨s, hs_mem, hφs⟩ := intermediate_value_Icc' hle hcont_sub hpi_mem
      obtain ⟨k, hk⟩ := hint s ⟨le_trans ht.1 hs_mem.1, le_trans hs_mem.2 ht₀.2⟩
      rw [hk] at hφs
      have h2k : (2 * k : ℤ) = 1 := by
        have : (2 * (k : ℝ)) * Real.pi = (1 : ℝ) * Real.pi := by linarith
        exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero this)
      omega

private lemma law5_ae_ge {μ : Measure ℝ} {lamPlus : ℝ} (hsupp : μ (Set.Iio lamPlus) = 0) :
    ∀ᵐ lam ∂μ, lamPlus ≤ lam := by
  rw [ae_iff]
  have heq : {lam : ℝ | ¬ lamPlus ≤ lam} = Set.Iio lamPlus := by
    ext x; simp [Set.mem_Iio, not_le]
  rw [heq]
  exact hsupp

private lemma law5_K0_sa (S : CoupledThermoelasticSystem Vu H) (u v : Vu) :
    inner ℂ (S.K0plus u) v = inner ℂ u (S.K0plus v) := by
  unfold CoupledThermoelasticSystem.K0plus
  simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply,
    inner_add_left, inner_add_right, S.hK_sa, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right, S.hP0_sa]

private lemma law5_Kad_sa (S : CoupledThermoelasticSystem Vu H) (u v : Vu) :
    inner ℂ (S.Kad u) v = inner ℂ u (S.Kad v) := by
  unfold CoupledThermoelasticSystem.Kad
  simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply,
    inner_add_left, inner_add_right, S.hK_sa, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

private lemma law5_K0_adj (S : CoupledThermoelasticSystem Vu H) :
    S.K0plus.adjoint = S.K0plus := by
  ext y
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, law5_K0_sa, sub_self]

private lemma law5_Leff_adj (S : CoupledThermoelasticSystem Vu H) (s : ℂ) :
    (S.Leff s).adjoint = S.Leff (star s) := by
  have hinner : ∀ x y : Vu, inner ℂ x ((S.Leff s).adjoint y) = inner ℂ x (S.Leff (star s) y) := by
    intro x y
    rw [ContinuousLinearMap.adjoint_inner_right]
    unfold CoupledThermoelasticSystem.Leff
    simp only [law5_clm_add_eval, law5_clm_smul_eval,
      ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
      law5_K0_sa, inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, S.hR_adj, Complex.star_def]
  ext y
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, hinner, sub_self]

private lemma law5_KPrime_sa (S : CoupledThermoelasticSystem Vu H) (ω : ℝ) (x y : Vu) :
    inner ℂ (S.KPrime ω x) y = inner ℂ x (S.KPrime ω y) := by
  unfold CoupledThermoelasticSystem.KPrime
  simp only [law5_clm_smul_eval, law5_clm_add_eval,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [h12, add_comm]

private lemma law5_KDoublePrime_sa (S : CoupledThermoelasticSystem Vu H) (ω : ℝ) (x y : Vu) :
    inner ℂ (S.KDoublePrime ω x) y = inner ℂ x (S.KDoublePrime ω y) := by
  unfold CoupledThermoelasticSystem.KDoublePrime
  simp only [law5_clm_smul_eval, law5_clm_sub_eval,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have h1 : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]; ring
  rw [h1]
  ring

private lemma law5_quad_KPrime (S : CoupledThermoelasticSystem Vu H) (ω : ℝ) (v : Vu) :
    inner ℂ v (S.KPrime ω v) = ((inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v)).re : ℂ) := by
  unfold CoupledThermoelasticSystem.KPrime
  simp only [law5_clm_smul_eval, law5_clm_add_eval,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have hconj : inner ℂ (S.Leff (Complex.I * (ω : ℂ)) v) v =
      starRingEnd ℂ (inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v)) :=
    (inner_conj_symm _ _).symm
  rw [hconj]
  set z : ℂ := inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v)
  apply Complex.ext <;> simp <;> ring

private lemma law5_quad_KDoublePrime (S : CoupledThermoelasticSystem Vu H) (ω : ℝ) (v : Vu) :
    inner ℂ v (S.KDoublePrime ω v) = ((inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v)).im : ℂ) := by
  unfold CoupledThermoelasticSystem.KDoublePrime
  simp only [law5_clm_smul_eval, law5_clm_sub_eval,
    inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  have hconj : inner ℂ (S.Leff (Complex.I * (ω : ℂ)) v) v =
      starRingEnd ℂ (inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v)) :=
    (inner_conj_symm _ _).symm
  rw [hconj]
  set z : ℂ := inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v)
  have hsub : z - (starRingEnd ℂ) z = (2 : ℂ) * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hsub]
  have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp [hne]

private lemma law5_quad_Leff_iω (S : CoupledThermoelasticSystem Vu H) {ω : ℝ} (hω : 0 < ω) (v : Vu) :
    inner ℂ v (S.Leff (Complex.I * (ω : ℂ)) v) =
      ((storageModulus (inner ℂ v (S.K0plus v)).re (S.modeMeas v) ω : ℝ) : ℂ) +
        Complex.I * ((lossModulus (S.modeMeas v) ω : ℝ) : ℂ) := by
  have hs : (Complex.I * (ω : ℂ)).im ≠ 0 ∨ -S.lamPlus < (Complex.I * (ω : ℂ)).re :=
    Or.inl (by simp [hω.ne'])
  rw [(lem_schur_part4_spectral S (Complex.I * (ω : ℂ)) hs v).1]
  unfold stieltjesEff storageModulus lossModulus
  haveI : IsFiniteMeasure (S.modeMeas v) := S.hspec_finite (S.B v)
  have hint : Integrable (fun lam : ℝ => (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ) + (lam : ℂ)))
      (S.modeMeas v) := by
    refine (integrable_const 1).mono'
      (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable ?_
    filter_upwards with lam
    have hnorm : ω ≤ ‖Complex.I * (ω : ℂ) + (lam : ℂ)‖ := by
      have h := Complex.abs_im_le_norm (Complex.I * (ω : ℂ) + (lam : ℂ))
      simp [abs_of_pos hω] at h; exact h
    rw [norm_div, div_le_one (lt_of_lt_of_le hω hnorm)]
    simpa [abs_of_pos hω] using hnorm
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
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    rw [law5_complex_re_integral hint]
    simp_rw [hpt_re]
  · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, zero_mul, Complex.I_im, one_mul]
    rw [law5_complex_im_integral hint]
    simp_rw [hpt_im]

private lemma law5_quad_Kad_sub_K0 (S : CoupledThermoelasticSystem Vu H) (v : Vu) :
    inner ℂ v (S.Kad v - S.K0plus v) = (((S.modeMeas v) Set.univ).toReal : ℂ) := by
  have hspec := (lem_schur_part4_spectral S (Complex.I) (Or.inl (by simp)) v).2
  have hreal : (inner ℂ v (S.Kad v - S.K0plus v)).im = 0 := by
    have hsa : inner ℂ (S.Kad v - S.K0plus v) v = inner ℂ v (S.Kad v - S.K0plus v) := by
      rw [inner_sub_left, inner_sub_right, law5_Kad_sa, law5_K0_sa]
    have hconj : starRingEnd ℂ (inner ℂ v (S.Kad v - S.K0plus v)) = inner ℂ v (S.Kad v - S.K0plus v) := by
      rw [inner_conj_symm, hsa]
    have him := congr_arg Complex.im hconj
    rw [Complex.conj_im] at him
    linarith
  apply Complex.ext
  · simp [hspec]
  · simp [hreal]

omit [CompleteSpace Vu] in
private lemma law5_matrix_quad_eq {N : ℕ} (A : Vu →L[ℂ] Vu) (u : Fin N → Vu) (c : Fin N → ℂ) :
    star c ⬝ᵥ (Matrix.of fun j k => inner ℂ (u j) (A (u k))).mulVec c =
      inner ℂ (∑ j : Fin N, c j • u j) (A (∑ k : Fin N, c k • u k)) := by
  rw [map_sum, sum_inner]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, map_smul,
    inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

omit [CompleteSpace Vu] in
private lemma law5_complex_polarization (A : Vu →L[ℂ] Vu) (x y : Vu) :
    (4 : ℂ) * inner ℂ x (A y) =
      inner ℂ (x + y) (A (x + y)) - inner ℂ (x - y) (A (x - y)) -
      Complex.I * inner ℂ (x + Complex.I • y) (A (x + Complex.I • y)) +
      Complex.I * inner ℂ (x - Complex.I • y) (A (x - Complex.I • y)) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right]
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := by simp
  rw [hI]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma law5_DMat_isHermitian (S : CoupledThermoelasticSystem Vu H) {N : ℕ}
    (u : Fin N → Vu) (ω : ℝ) : (S.DMat u ω).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, CoupledThermoelasticSystem.DMat, Matrix.of_apply,
    Complex.star_def, inner_conj_symm, law5_KDoublePrime_sa]

private lemma law5_KPrimeMat_isHermitian (S : CoupledThermoelasticSystem Vu H) {N : ℕ}
    (u : Fin N → Vu) (ω : ℝ) : (S.KPrimeMat u ω).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, CoupledThermoelasticSystem.KPrimeMat, Matrix.of_apply,
    Complex.star_def, inner_conj_symm, law5_KPrime_sa]

private lemma law5_K0Mat_isHermitian (S : CoupledThermoelasticSystem Vu H) {N : ℕ}
    (u : Fin N → Vu) : (S.K0Mat u).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, CoupledThermoelasticSystem.K0Mat, Matrix.of_apply,
    Complex.star_def, inner_conj_symm, law5_K0_sa]

private lemma law5_KadMat_isHermitian (S : CoupledThermoelasticSystem Vu H) {N : ℕ}
    (u : Fin N → Vu) : (S.KadMat u).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, CoupledThermoelasticSystem.KadMat, Matrix.of_apply,
    Complex.star_def, inner_conj_symm, law5_Kad_sa]

end CoupledHelpers

/-! ### Part 1a: Exact `N × N` Loewner Sum Rule and Matrix Ceiling -/

/-- **Theorem 7.1(1a) Exact `N × N` Loewner Sum Rule and Matrix Ceiling (unconditional):** -/
theorem thm_law5_part1a_loewner {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) {N : ℕ} (u : Fin N → Vu) :
    (∀ j k : Fin N,
      IntegrableOn (fun ω : ℝ => S.DMat u ω j k / (ω : ℂ)) (Set.Ioi 0) ∧
      ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), S.DMat u ω j k / (ω : ℂ) =
        S.KadMat u j k - S.K0Mat u j k) ∧
    (∀ ω : ℝ, 0 < ω →
      (S.DMat u ω).PosSemidef ∧
      (((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)) - S.DMat u ω).PosSemidef) := by
  -- Helper: diagonal sum rule for any single mode v : Vu
  have hdiag : ∀ v : Vu,
      IntegrableOn (fun ω : ℝ => inner ℂ v (S.KDoublePrime ω v) / (ω : ℂ)) (Set.Ioi 0) ∧
      ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), inner ℂ v (S.KDoublePrime ω v) / (ω : ℂ) =
        inner ℂ v (S.Kad v - S.K0plus v) := by
    intro v
    haveI : IsFiniteMeasure (S.modeMeas v) := S.hspec_finite (S.B v)
    have hlin := thm_law1_part2a_linear (S.modeMeas v) S.lamPlus S.hlam_pos (S.hspec_supp (S.B v))
    have hcongr : Set.EqOn (fun ω : ℝ => inner ℂ v (S.KDoublePrime ω v) / (ω : ℂ))
        (fun ω : ℝ => ((lossModulus (S.modeMeas v) ω / ω : ℝ) : ℂ)) (Set.Ioi 0) := by
      intro ω hω
      dsimp only
      rw [law5_quad_KDoublePrime, law5_quad_Leff_iω S hω v]
      simp [Complex.ofReal_div]
    have hint_c : IntegrableOn (fun ω : ℝ => ((lossModulus (S.modeMeas v) ω / ω : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hlin.1
    refine ⟨hint_c.congr_fun (fun ω hω => (hcongr hω).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, law5_quad_Kad_sub_K0]
    have hcomm : ∫ ω in Set.Ioi (0 : ℝ), ((lossModulus (S.modeMeas v) ω / ω : ℝ) : ℂ) =
        ((∫ ω in Set.Ioi (0 : ℝ), lossModulus (S.modeMeas v) ω / ω : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hlin.1
    rw [hcomm, ← Complex.ofReal_mul, hlin.2]
  constructor
  · -- Part 1: Entrywise Loewner sum rule via complex polarization
    intro j k
    set v1 : Vu := u j + u k
    set v2 : Vu := u j - u k
    set v3 : Vu := u j + Complex.I • u k
    set v4 : Vu := u j - Complex.I • u k
    have h1 := hdiag v1
    have h2 := hdiag v2
    have h3 := hdiag v3
    have h4 := hdiag v4
    have hpol_D : ∀ ω : ℝ, S.DMat u ω j k / (ω : ℂ) =
        (1 / 4 : ℂ) * (inner ℂ v1 (S.KDoublePrime ω v1) / (ω : ℂ) -
          inner ℂ v2 (S.KDoublePrime ω v2) / (ω : ℂ) -
          Complex.I * (inner ℂ v3 (S.KDoublePrime ω v3) / (ω : ℂ)) +
          Complex.I * (inner ℂ v4 (S.KDoublePrime ω v4) / (ω : ℂ))) := by
      intro ω
      have hp := law5_complex_polarization (S.KDoublePrime ω) (u j) (u k)
      change inner ℂ (u j) (S.KDoublePrime ω (u k)) / (ω : ℂ) = _
      have hdiv : inner ℂ (u j) (S.KDoublePrime ω (u k)) =
          (1 / 4 : ℂ) * (inner ℂ v1 (S.KDoublePrime ω v1) - inner ℂ v2 (S.KDoublePrime ω v2) -
            Complex.I * inner ℂ v3 (S.KDoublePrime ω v3) +
            Complex.I * inner ℂ v4 (S.KDoublePrime ω v4)) := by
        linear_combination (1 / 4 : ℂ) * hp
      rw [hdiv]; ring
    have hint_comb : IntegrableOn (fun ω : ℝ =>
        (1 / 4 : ℂ) * (inner ℂ v1 (S.KDoublePrime ω v1) / (ω : ℂ) -
          inner ℂ v2 (S.KDoublePrime ω v2) / (ω : ℂ) -
          Complex.I * (inner ℂ v3 (S.KDoublePrime ω v3) / (ω : ℂ)) +
          Complex.I * (inner ℂ v4 (S.KDoublePrime ω v4) / (ω : ℂ)))) (Set.Ioi 0) :=
      (((h1.1.sub h2.1).sub (h3.1.const_mul Complex.I)).add (h4.1.const_mul Complex.I)).const_mul _
    refine ⟨hint_comb.congr_fun (fun ω _ => (hpol_D ω).symm) measurableSet_Ioi, ?_⟩
    have hint_split :
        ∫ ω in Set.Ioi (0 : ℝ),
          (1 / 4 : ℂ) * (inner ℂ v1 (S.KDoublePrime ω v1) / (ω : ℂ) -
            inner ℂ v2 (S.KDoublePrime ω v2) / (ω : ℂ) -
            Complex.I * (inner ℂ v3 (S.KDoublePrime ω v3) / (ω : ℂ)) +
            Complex.I * (inner ℂ v4 (S.KDoublePrime ω v4) / (ω : ℂ))) =
        (1 / 4 : ℂ) *
          ((∫ ω in Set.Ioi (0 : ℝ), inner ℂ v1 (S.KDoublePrime ω v1) / (ω : ℂ)) -
           (∫ ω in Set.Ioi (0 : ℝ), inner ℂ v2 (S.KDoublePrime ω v2) / (ω : ℂ)) -
           Complex.I * (∫ ω in Set.Ioi (0 : ℝ), inner ℂ v3 (S.KDoublePrime ω v3) / (ω : ℂ)) +
           Complex.I * (∫ ω in Set.Ioi (0 : ℝ), inner ℂ v4 (S.KDoublePrime ω v4) / (ω : ℂ))) := by
      rw [integral_const_mul]
      congr 1
      have ha := integral_add ((h1.1.sub h2.1).sub (h3.1.const_mul Complex.I)) (h4.1.const_mul Complex.I)
      have hb := integral_sub (h1.1.sub h2.1) (h3.1.const_mul Complex.I)
      have hc := integral_sub h1.1 h2.1
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
      rw [ha, hb, hc, integral_const_mul, integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun ω _ => hpol_D ω), hint_split]
    have hpol_K := law5_complex_polarization (S.Kad - S.K0plus) (u j) (u k)
    have hK_eq : S.KadMat u j k - S.K0Mat u j k = inner ℂ (u j) ((S.Kad - S.K0plus) (u k)) := by
      unfold CoupledThermoelasticSystem.KadMat CoupledThermoelasticSystem.K0Mat
      simp only [Matrix.of_apply, law5_clm_sub_eval, inner_sub_right]
    rw [hK_eq]
    have h1' : ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), inner ℂ v1 (S.KDoublePrime ω v1) / (ω : ℂ) =
        inner ℂ v1 ((S.Kad - S.K0plus) v1) := h1.2
    have h2' : ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), inner ℂ v2 (S.KDoublePrime ω v2) / (ω : ℂ) =
        inner ℂ v2 ((S.Kad - S.K0plus) v2) := h2.2
    have h3' : ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), inner ℂ v3 (S.KDoublePrime ω v3) / (ω : ℂ) =
        inner ℂ v3 ((S.Kad - S.K0plus) v3) := h3.2
    have h4' : ((2 / Real.pi : ℝ) : ℂ) * ∫ ω in Set.Ioi (0 : ℝ), inner ℂ v4 (S.KDoublePrime ω v4) / (ω : ℂ) =
        inner ℂ v4 ((S.Kad - S.K0plus) v4) := h4.2
    linear_combination (1 / 4 : ℂ) * h1' - (1 / 4 : ℂ) * h2' -
      (1 / 4 : ℂ) * Complex.I * h3' + (1 / 4 : ℂ) * Complex.I * h4' - (1 / 4 : ℂ) * hpol_K
  · -- Part 2: Pointwise Loewner sandwich 0 ⪯ D(ω) ⪯ (1/2)(K_ad - K_{0+})
    intro ω hω
    constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨law5_DMat_isHermitian S u ω, fun c => ?_⟩
      set uc : Vu := ∑ j : Fin N, c j • u j
      rw [show S.DMat u ω = Matrix.of fun j k => inner ℂ (u j) (S.KDoublePrime ω (u k)) from rfl,
        law5_matrix_quad_eq, law5_quad_KDoublePrime, law5_quad_Leff_iω S hω uc]
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, zero_mul, Complex.I_im, one_mul]
      have hnn : 0 ≤ lossModulus (S.modeMeas uc) ω := by
        unfold lossModulus
        exact integral_nonneg_of_ae ((law5_ae_ge (S.hspec_supp (S.B uc))).mono fun lam hlam_le => by
          have hlp : 0 < lam := lt_of_lt_of_le S.hlam_pos hlam_le; positivity)
      exact_mod_cast hnn
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hherm : (((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)) - S.DMat u ω).IsHermitian := by
        have h1 : (S.KadMat u - S.K0Mat u).IsHermitian :=
          (law5_KadMat_isHermitian S u).sub (law5_K0Mat_isHermitian S u)
        have h2 : ((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)).IsHermitian := by
          ext j k
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
          have h1jk := congr_fun (congr_fun h1 j) k
          simp only [Matrix.conjTranspose_apply] at h1jk
          have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
          rw [hhalf, h1jk]
        exact h2.sub (law5_DMat_isHermitian S u ω)
      refine ⟨hherm, fun c => ?_⟩
      set uc : Vu := ∑ j : Fin N, c j • u j
      have hquad : star c ⬝ᵥ (((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)) - S.DMat u ω).mulVec c =
          (((1 / 2) * ((S.modeMeas uc) Set.univ).toReal - lossModulus (S.modeMeas uc) ω : ℝ) : ℂ) := by
        have hmat_eq : ((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)) - S.DMat u ω =
            Matrix.of fun j k => inner ℂ (u j) (((1 / 2 : ℂ) • (S.Kad - S.K0plus) - S.KDoublePrime ω) (u k)) := by
          ext j k
          unfold CoupledThermoelasticSystem.KadMat CoupledThermoelasticSystem.K0Mat
            CoupledThermoelasticSystem.DMat
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            law5_clm_sub_eval, law5_clm_smul_eval,
            inner_sub_right, inner_smul_right]
        rw [hmat_eq, law5_matrix_quad_eq]
        change inner ℂ uc (((1 / 2 : ℂ) • (S.Kad - S.K0plus) - S.KDoublePrime ω) uc) = _
        rw [law5_clm_sub_eval, law5_clm_smul_eval, law5_clm_sub_eval, inner_sub_right,
          inner_smul_right, law5_quad_Kad_sub_K0, law5_quad_KDoublePrime, law5_quad_Leff_iω S hω uc]
        simp [Complex.ofReal_sub, Complex.ofReal_mul]
      rw [hquad]
      haveI : IsFiniteMeasure (S.modeMeas uc) := S.hspec_finite (S.B uc)
      have hle : lossModulus (S.modeMeas uc) ω ≤ (1 / 2) * ((S.modeMeas uc) Set.univ).toReal := by
        unfold lossModulus
        have hconst : (1 / 2) * ((S.modeMeas uc) Set.univ).toReal = ∫ _lam : ℝ, (1 / 2 : ℝ) ∂(S.modeMeas uc) := by
          rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
        rw [hconst]
        have hω_sq : 0 < ω ^ 2 := sq_pos_of_pos hω
        have hint : Integrable (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) (S.modeMeas uc) := by
          refine (integrable_const (1 / 2 : ℝ)).mono'
            ((continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
              (fun lam => ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; have := sq_nonneg lam; linarith))).aestronglyMeasurable ?_
          filter_upwards with lam
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2),
            div_le_iff₀ (by positivity : 0 < ω ^ 2 + lam ^ 2), abs_mul]
          nlinarith [sq_nonneg (|ω| - |lam|), sq_abs ω, sq_abs lam]
        refine integral_mono_ae hint (integrable_const (1 / 2 : ℝ)) ?_
        filter_upwards with lam
        rw [div_le_iff₀ (by positivity : 0 < ω ^ 2 + lam ^ 2)]
        nlinarith [sq_nonneg (ω - lam)]
      have hnn : 0 ≤ (1 / 2) * ((S.modeMeas uc) Set.univ).toReal - lossModulus (S.modeMeas uc) ω := by linarith
      exact_mod_cast hnn

/-! ### Part 1b: Non-Commuting Log-Determinant Matrix Sum Rule -/

private lemma hermitian_det_eq_prod_eig {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    A.det = ∏ i : Fin N, (hA.eigenvalues i : ℂ) := by
  have hspec := hA.spectral_theorem
  have hU : (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdet1 : (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ).det *
      (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)).det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  conv_lhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet1,
    one_mul, Matrix.det_diagonal]
  rfl

private lemma hermitianSqrt_isHermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (hermitianSqrt A hA).IsHermitian := by
  unfold hermitianSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hdiag : (Matrix.diagonal fun i : Fin N => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ))ᴴ =
      Matrix.diagonal fun i : Fin N => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.diagonal_apply_ne _ h]
  rw [hdiag, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]

private lemma hermitianInvSqrt_isHermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (hermitianInvSqrt A hA).IsHermitian := by
  unfold hermitianInvSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hdiag : (Matrix.diagonal fun i : Fin N => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ))ᴴ =
      Matrix.diagonal fun i : Fin N => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.diagonal_apply_ne _ h]
  rw [hdiag, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]

private lemma hermitianSqrt_mul_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosDef) :
    hermitianSqrt A hA.isHermitian * hermitianSqrt A hA.isHermitian = A := by
  unfold hermitianSqrt
  set U : Matrix (Fin N) (Fin N) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  calc
    (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * star U) *
      (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
            ((star U * U) *
              Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
          rw [hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases h : i = j
          · subst h
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
          · simp [Matrix.diagonal_apply_ne _ h]
    _ = A := by
          have hs := hA.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hs
          exact hs.symm

private lemma hermitianSqrt_mul_invSqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosDef) :
    hermitianSqrt A hA.isHermitian * hermitianInvSqrt A hA.isHermitian = 1 := by
  unfold hermitianSqrt hermitianInvSqrt
  set U : Matrix (Fin N) (Fin N) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  calc
    (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * star U) *
      (U * Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
            ((star U * U) *
              Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix (Fin N) (Fin N) ℂ) * star U := by
          rw [hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases h : i = j
          · subst h
            have hpos : Real.sqrt (hA.isHermitian.eigenvalues i) ≠ 0 :=
              (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              mul_inv_cancel₀ hpos, Complex.ofReal_one]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    _ = 1 := by rw [Matrix.mul_one, hU2]

private lemma hermitianInvSqrt_mul_sqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosDef) :
    hermitianInvSqrt A hA.isHermitian * hermitianSqrt A hA.isHermitian = 1 := by
  unfold hermitianSqrt hermitianInvSqrt
  set U : Matrix (Fin N) (Fin N) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  calc
    (U * Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) * star U) *
      (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
            ((star U * U) *
              Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix (Fin N) (Fin N) ℂ) * star U := by
          rw [hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases h : i = j
          · subst h
            have hpos : Real.sqrt (hA.isHermitian.eigenvalues i) ≠ 0 :=
              (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              inv_mul_cancel₀ hpos, Complex.ofReal_one]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    _ = 1 := by rw [Matrix.mul_one, hU2]

/-- Exact integral formula `trArctan Q hQ = ∫ t in 0..1, (trace ((1 + (t * I) • Q)⁻¹ * Q)).re`
for any Hermitian matrix `Q`. -/
private lemma trArctan_eq_integral {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q.IsHermitian) :
    trArctan Q hQ =
      ∫ t in (0 : ℝ)..1, (Matrix.trace ((1 + ((t : ℂ) * Complex.I) • Q)⁻¹ * Q)).re := by
  set U : Matrix (Fin N) (Fin N) ℂ := (hQ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hQ_spec : Q = U * Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ)) * star U := by
    have hs := hQ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have htrace_pt : ∀ t : ℝ,
      (Matrix.trace ((1 + ((t : ℂ) * Complex.I) • Q)⁻¹ * Q)).re =
        ∑ i : Fin N, hQ.eigenvalues i / (1 + t ^ 2 * (hQ.eigenvalues i) ^ 2) := by
    intro t
    set D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal fun i => (1 : ℂ) + ((t : ℂ) * Complex.I) * (hQ.eigenvalues i : ℂ)
    set Dinv : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal fun i => ((1 : ℂ) + ((t : ℂ) * Complex.I) * (hQ.eigenvalues i : ℂ))⁻¹
    have hdiag_ne : ∀ i : Fin N, (1 : ℂ) + ((t : ℂ) * Complex.I) * (hQ.eigenvalues i : ℂ) ≠ 0 := by
      intro i h0
      have hre := congr_arg Complex.re h0
      simp at hre
    have hDD : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ (hdiag_ne i)]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have hA_eq : 1 + ((t : ℂ) * Complex.I) • Q = U * D * star U := by
      rw [hQ_spec]
      calc 1 + ((t : ℂ) * Complex.I) • (U * Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ)) * star U)
          = U * (1 : Matrix (Fin N) (Fin N) ℂ) * star U +
              U * (((t : ℂ) * Complex.I) • Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))) * star U := by
            rw [Matrix.mul_one, hU2, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * (1 + ((t : ℂ) * Complex.I) • Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))) * star U := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * D * star U := by
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [D]
            · simp [D, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have hAinv : (1 + ((t : ℂ) * Complex.I) • Q)⁻¹ = U * Dinv * star U := by
      have hmul : (1 + ((t : ℂ) * Complex.I) • Q) * (U * Dinv * star U) = 1 := by
        rw [hA_eq]
        calc (U * D * star U) * (U * Dinv * star U)
            = U * (D * ((star U * U) * Dinv)) * star U := by simp only [Matrix.mul_assoc]
          _ = U * (1 : Matrix (Fin N) (Fin N) ℂ) * star U := by rw [hU1, Matrix.one_mul, hDD]
          _ = 1 := by rw [Matrix.mul_one, hU2]
      exact Matrix.inv_eq_right_inv hmul
    have hprod : (1 + ((t : ℂ) * Complex.I) • Q)⁻¹ * Q =
        U * (Dinv * Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))) * star U := by
      calc (1 + ((t : ℂ) * Complex.I) • Q)⁻¹ * Q
          = (U * Dinv * star U) * (U * Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ)) * star U) := by
            rw [hAinv]; congr 1
        _ = U * (Dinv * ((star U * U) * Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ)))) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Dinv * Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))) * star U := by
            rw [hU1, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set η : ℝ := hQ.eigenvalues i
    rw [mul_comm, ← div_eq_mul_inv, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    ring_nf
  simp_rw [htrace_pt]
  have hcont_term : ∀ i : Fin N,
      Continuous (fun t : ℝ => hQ.eigenvalues i / (1 + t ^ 2 * (hQ.eigenvalues i) ^ 2)) := by
    intro i
    exact continuous_const.div (continuous_const.add ((continuous_id.pow 2).mul continuous_const))
      (fun t => ne_of_gt (by
        have := sq_nonneg t; have := sq_nonneg (hQ.eigenvalues i); nlinarith))
  have hcont_sum : ∀ s : Finset (Fin N),
      Continuous (fun t : ℝ => ∑ i ∈ s, hQ.eigenvalues i / (1 + t ^ 2 * (hQ.eigenvalues i) ^ 2)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
    | cons b s' hb ih' =>
      simp_rw [Finset.sum_cons]
      exact continuous_add.comp ((hcont_term b).prodMk ih')
  have hsum_int : ∀ s : Finset (Fin N),
      ∫ t in (0 : ℝ)..1, (∑ i ∈ s, hQ.eigenvalues i / (1 + t ^ 2 * (hQ.eigenvalues i) ^ 2)) =
        ∑ i ∈ s, ∫ t in (0 : ℝ)..1, hQ.eigenvalues i / (1 + t ^ 2 * (hQ.eigenvalues i) ^ 2) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      rw [intervalIntegral.integral_add ((hcont_term a).intervalIntegrable 0 1)
        ((hcont_sum s).intervalIntegrable 0 1), ih]
  rw [hsum_int Finset.univ]
  unfold trArctan
  refine Finset.sum_congr rfl fun i _ => ?_
  set η : ℝ := hQ.eigenvalues i
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.arctan (x * η)) (η / (1 + t ^ 2 * η ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x * η) η t := by
      simpa using (hasDerivAt_id t).mul_const η
    have h2 := h1.arctan
    convert h2 using 1
    have hden : 1 + (t * η) ^ 2 = 1 + t ^ 2 * η ^ 2 := by ring
    rw [hden, div_eq_mul_inv, one_div, mul_comm]
  have hcont : IntervalIntegrable (fun t : ℝ => η / (1 + t ^ 2 * η ^ 2)) volume 0 1 :=
    (hcont_term i).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont
  simpa [Real.arctan_zero] using hftc.symm

/-- **Theorem 7.1(1b) Non-Commuting Log-Determinant Matrix Sum Rule (unconditional):** -/
theorem thm_law5_part1b_logdet {Vu H : Type*}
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
          Real.log ((S.KadMat u).det.re / (S.K0Mat u).det.re)) := by
  -- 1. PosDef of K'(ω) for ω > 0 and of KadMat
  have hKp_pd : ∀ ω > 0, (S.KPrimeMat u ω).PosDef := by
    intro ω hω
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨law5_KPrimeMat_isHermitian S u ω, fun c hc => ?_⟩
    set uc : Vu := ∑ j : Fin N, c j • u j
    have hK0_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hK0_pd).2 hc
    have hK0_eq : star c ⬝ᵥ (S.K0Mat u).mulVec c = inner ℂ uc (S.K0plus uc) :=
      law5_matrix_quad_eq S.K0plus u c
    have hKp_eq : star c ⬝ᵥ (S.KPrimeMat u ω).mulVec c =
        ((storageModulus (inner ℂ uc (S.K0plus uc)).re (S.modeMeas uc) ω : ℝ) : ℂ) := by
      rw [show S.KPrimeMat u ω = Matrix.of fun j k => inner ℂ (u j) (S.KPrime ω (u k)) from rfl,
        law5_matrix_quad_eq, law5_quad_KPrime, law5_quad_Leff_iω S hω uc]
      simp
    rw [hKp_eq]
    have hK0_re_pos : 0 < (inner ℂ uc (S.K0plus uc)).re := by
      rw [← hK0_eq]
      exact (Complex.lt_def.mp hK0_pos).1
    have hstor_pos : 0 < storageModulus (inner ℂ uc (S.K0plus uc)).re (S.modeMeas uc) ω := by
      unfold storageModulus
      have hnn : 0 ≤ ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂(S.modeMeas uc) :=
        integral_nonneg fun lam => by positivity
      linarith
    exact_mod_cast hstor_pos
  have hKad_pd : (S.KadMat u).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨law5_KadMat_isHermitian S u, fun c hc => ?_⟩
    set uc : Vu := ∑ j : Fin N, c j • u j
    have hK0_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hK0_pd).2 hc
    have hK0_eq : star c ⬝ᵥ (S.K0Mat u).mulVec c = inner ℂ uc (S.K0plus uc) :=
      law5_matrix_quad_eq S.K0plus u c
    have hKad_eq : star c ⬝ᵥ (S.KadMat u).mulVec c =
        inner ℂ uc (S.K0plus uc) + (((S.modeMeas uc) Set.univ).toReal : ℂ) := by
      have h1 : star c ⬝ᵥ (S.KadMat u).mulVec c = inner ℂ uc (S.Kad uc) :=
        law5_matrix_quad_eq S.Kad u c
      have h2 := law5_quad_Kad_sub_K0 S uc
      rw [inner_sub_right] at h2
      linear_combination h1 + h2
    rw [hKad_eq, ← hK0_eq]
    have hnn : (0 : ℂ) ≤ (((S.modeMeas uc) Set.univ).toReal : ℂ) := by
      exact_mod_cast ENNReal.toReal_nonneg (a := S.modeMeas uc Set.univ)
    exact lt_of_lt_of_le hK0_pos (le_add_of_nonneg_right hnn)
  -- 2. Positive real determinants of K0Mat and KadMat
  have hdet_pos : ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.PosDef →
      0 < A.det.re ∧ A.det = ((A.det.re : ℝ) : ℂ) := by
    intro A hA
    have hprod := hermitian_det_eq_prod_eig A hA.isHermitian
    have hreal : A.det = ((∏ i : Fin N, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      rw [hprod, Complex.ofReal_prod]
    have hp : 0 < ∏ i : Fin N, hA.isHermitian.eigenvalues i :=
      Finset.prod_pos fun i _ => hA.eigenvalues_pos i
    rw [hreal, Complex.ofReal_re]
    exact ⟨hp, rfl⟩
  have hK0_det := hdet_pos (S.K0Mat u) hK0_pd
  have hKad_det := hdet_pos (S.KadMat u) hKad_pd
  refine ⟨hKp_pd, ⟨hK0_det.1, hKad_det.1⟩, ?_⟩
  -- 3. Define Q(ω) = K'(ω)^{-1/2} D(ω) K'(ω)^{-1/2}
  let Q : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ω =>
    if h : 0 < ω then
      hermitianInvSqrt (S.KPrimeMat u ω) (hKp_pd ω h).isHermitian * S.DMat u ω *
        hermitianInvSqrt (S.KPrimeMat u ω) (hKp_pd ω h).isHermitian
    else 0
  have hQ_herm : ∀ ω > 0, (Q ω).IsHermitian := by
    intro ω hω
    simp only [Q, hω, ↓reduceDIte]
    set M := hermitianInvSqrt (S.KPrimeMat u ω) (hKp_pd ω hω).isHermitian
    have hM : M.IsHermitian := hermitianInvSqrt_isHermitian _ _
    have hD : (S.DMat u ω).IsHermitian := law5_DMat_isHermitian S u ω
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hM.eq, hD.eq, Matrix.mul_assoc]
  have hQ_psd : ∀ ω > 0, (Q ω).PosSemidef := by
    intro ω hω
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm ω hω, fun c => ?_⟩
    simp only [Q, hω, ↓reduceDIte]
    set M := hermitianInvSqrt (S.KPrimeMat u ω) (hKp_pd ω hω).isHermitian
    have hM : M.IsHermitian := hermitianInvSqrt_isHermitian _ _
    have hD_psd : (S.DMat u ω).PosSemidef := ((thm_law5_part1a_loewner S u).2 ω hω).1
    have hquad : star c ⬝ᵥ (M * S.DMat u ω * M).mulVec c =
        star (M.mulVec c) ⬝ᵥ (S.DMat u ω).mulVec (M.mulVec c) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      congr 1
      rw [Matrix.star_mulVec, hM.eq]
    rw [hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD_psd).2 (M.mulVec c)
  refine ⟨Q, hQ_herm, ?_, ?_⟩
  · intro ω hω
    refine ⟨(hKp_pd ω hω).isHermitian, ?_, hQ_psd ω hω⟩
    simp only [Q, hω, ↓reduceDIte]
  -- 4. Branch-free holomorphic logarithm L_D(s) of D(s) = det(K_eff(s)) on {Re s > -δ}
  set δ : ℝ := S.lamPlus / (2 * (1 + S.Δ_mat))
  have hδ_pos : 0 < δ := by have := S.hlam_pos; have := S.hΔ_nonneg; positivity
  have hdom_R : ∀ s : ℂ, -δ < s.re → (s.im ≠ 0 ∨ -S.lamPlus < s.re) := by
    intro s hs
    right
    have h1d : (1 : ℝ) ≤ 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
    have hdiv : S.lamPlus / (2 * (1 + S.Δ_mat)) ≤ S.lamPlus / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [S.hlam_pos]
    linarith [S.hlam_pos]
  -- Coercivity of KeffMat u s on {Re s > -δ} (so D(s) ≠ 0 everywhere on {Re s > -δ})
  have hKeff_re_pos : ∀ s : ℂ, -δ < s.re → ∀ c : Fin N → ℂ, c ≠ 0 →
      0 < (star c ⬝ᵥ (S.KeffMat u s).mulVec c).re := by
    intro s hs c hc
    set uc : Vu := ∑ j : Fin N, c j • u j
    have hK0_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hK0_pd).2 hc
    have hK0_re_pos : 0 < (inner ℂ uc (S.K0plus uc)).re := by
      rw [← law5_matrix_quad_eq S.K0plus u c]
      exact (Complex.lt_def.mp hK0_pos).1
    rw [show S.KeffMat u s = Matrix.of fun j k => inner ℂ (u j) (S.Leff s (u k)) from rfl,
      law5_matrix_quad_eq, (lem_schur_part4_spectral S s (hdom_R s hs) uc).1]
    unfold stieltjesEff
    haveI : IsFiniteMeasure (S.modeMeas uc) := S.hspec_finite (S.B uc)
    have hae_u := law5_ae_ge (S.hspec_supp (S.B uc))
    have hδ_lt : δ < S.lamPlus := by
      unfold δ; rw [div_lt_iff₀ (by have := S.hΔ_nonneg; positivity)]; nlinarith [S.hlam_pos, S.hΔ_nonneg]
    have hint_s : Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) (S.modeMeas uc) := by
      refine (integrable_const (‖s‖ / (S.lamPlus - δ))).mono'
        (measurable_const.div (measurable_const.add Complex.measurable_ofReal)).aestronglyMeasurable ?_
      filter_upwards [hae_u] with lam hlam_le
      rw [norm_div]
      have hre : S.lamPlus - δ ≤ (s + (lam : ℂ)).re := by simp; linarith
      exact div_le_div_of_nonneg_left (norm_nonneg s) (by linarith) (le_trans hre (Complex.re_le_norm _))
    rw [Complex.add_re, Complex.ofReal_re, law5_complex_re_integral hint_s]
    have hpt : ∀ᵐ (lam : ℝ) ∂(S.modeMeas uc), -(δ / (S.lamPlus - δ)) ≤ (s / (s + (lam : ℂ))).re := by
      filter_upwards [hae_u] with lam hlam_le
      have hre_pos : 0 < s.re + lam := by linarith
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
        have hneg : -(δ / (S.lamPlus - δ)) ≤ 0 := by
          have : 0 ≤ δ / (S.lamPlus - δ) := by positivity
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
          rw [div_le_div_iff₀ hre_pos hnsq_pos]; nlinarith
        have h3 : -(δ / (S.lamPlus - δ)) ≤ s.re / (s.re + lam) := by
          rw [← neg_div, div_le_div_iff₀ (by linarith) hre_pos]; nlinarith
        exact le_trans (le_trans h3 h2) h1
    have hlb : -(δ / (S.lamPlus - δ)) * ((S.modeMeas uc) (Set.univ : Set ℝ)).toReal ≤
        ∫ lam, (s / (s + (lam : ℂ))).re ∂(S.modeMeas uc) := by
      simpa [Measure.real, mul_comm] using
        integral_mono_ae (integrable_const _) (Complex.reCLM.integrable_comp hint_s) hpt
    have hB_le : ((S.modeMeas uc) (Set.univ : Set ℝ)).toReal ≤ S.Δ_mat * (inner ℂ uc (S.K0plus uc)).re := by
      unfold CoupledThermoelasticSystem.modeMeas
      rw [S.hspec_mass]
      have hP0_sub : ‖S.B uc - S.P0 (S.B uc)‖ ^ 2 ≤ ‖S.B uc‖ ^ 2 := by
        have h1 : inner ℂ (S.B uc - S.P0 (S.B uc)) (S.P0 (S.B uc)) = 0 := by
          rw [inner_sub_left]
          have h2 : inner ℂ (S.B uc) (S.P0 (S.B uc)) = inner ℂ (S.P0 (S.B uc)) (S.P0 (S.B uc)) := by
            calc inner ℂ (S.B uc) (S.P0 (S.B uc))
                = inner ℂ (S.B uc) (S.P0 (S.P0 (S.B uc))) := by rw [S.hP0_idem]
              _ = inner ℂ (S.P0 (S.B uc)) (S.P0 (S.B uc)) := by rw [S.hP0_sa]
          rw [h2, sub_self]
        have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
        simp only [sub_add_cancel] at h2
        linarith [sq_nonneg ‖S.P0 (S.B uc)‖]
      have hK_le : (inner ℂ uc (S.K_iso uc)).re ≤ (inner ℂ uc (S.K0plus uc)).re := by
        unfold CoupledThermoelasticSystem.K0plus
        simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply,
          inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right]
        have hP0_nn : 0 ≤ (inner ℂ (S.B uc) (S.P0 (S.B uc))).re := by
          have h1 : inner ℂ (S.B uc) (S.P0 (S.B uc)) = inner ℂ (S.P0 (S.B uc)) (S.P0 (S.B uc)) := by
            calc inner ℂ (S.B uc) (S.P0 (S.B uc))
                = inner ℂ (S.B uc) (S.P0 (S.P0 (S.B uc))) := by rw [S.hP0_idem]
              _ = inner ℂ (S.P0 (S.B uc)) (S.P0 (S.B uc)) := by rw [S.hP0_sa]
          rw [h1, inner_self_eq_norm_sq_to_K]; norm_cast; exact sq_nonneg _
        linarith
      exact le_trans hP0_sub (le_trans (S.hB_ceiling uc) (mul_le_mul_of_nonneg_left hK_le S.hΔ_nonneg))
    have hfrac : (δ / (S.lamPlus - δ)) * S.Δ_mat < 1 := by
      rw [mul_comm, mul_div_assoc', div_lt_one (by linarith)]
      unfold δ
      rw [← sub_pos]
      have h1d : 1 + S.Δ_mat ≠ 0 := by linarith [S.hΔ_nonneg]
      have hId : S.lamPlus - S.lamPlus / (2 * (1 + S.Δ_mat)) -
          S.Δ_mat * (S.lamPlus / (2 * (1 + S.Δ_mat))) =
          S.lamPlus * (1 + S.Δ_mat) / (2 * (1 + S.Δ_mat)) := by
        field_simp [h1d]; ring
      rw [hId]; have := S.hlam_pos; have := S.hΔ_nonneg; positivity
    have hfrac_nn : 0 ≤ δ / (S.lamPlus - δ) := by positivity
    nlinarith
  set D : ℂ → ℂ := fun s => (S.KeffMat u s).det
  have hD_ne : ∀ s : ℂ, -δ < s.re → D s ≠ 0 := by
    intro s hs h0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hpos := hKeff_re_pos s hs c hc_ne
    rw [hc0] at hpos
    simp at hpos
  -- Holomorphy of D on {Re s > -δ}
  have hKeff_entry_diff : ∀ j k : Fin N, DifferentiableOn ℂ (fun s => S.KeffMat u s j k) {s : ℂ | -δ < s.re} := by
    intro j k s hs
    have hR := S.hR_cont_diff s (hdom_R s hs)
    have hsR := (hasDerivAt_id s).smul hR
    have hfn : (fun z : ℂ => S.KeffMat u z j k) =
        fun z => inner ℂ (u j) (S.K0plus (u k)) + inner ℂ (S.B (u j)) ((z • S.R z) (S.B (u k))) := by
      ext z
      unfold CoupledThermoelasticSystem.KeffMat CoupledThermoelasticSystem.Leff
      simp only [Matrix.of_apply, law5_clm_add_eval,
        law5_clm_smul_eval, ContinuousLinearMap.comp_apply,
        inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    rw [hfn]
    have hd := (((innerSL ℂ (S.B (u j))).comp (ContinuousLinearMap.apply ℂ H (S.B (u k)))).hasFDerivAt.comp_hasDerivAt s hsR).const_add (inner ℂ (u j) (S.K0plus (u k)))
    exact hd.differentiableAt.differentiableWithinAt
  have hD_holo : DifferentiableOn ℂ D {s : ℂ | -δ < s.re} := by
    have hD_sum : D = fun s => ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, S.KeffMat u s (σ i) i := by
      ext s
      dsimp only [D]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hD_sum]
    refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_mul ?_ _
    have hprod_diff : ∀ t : Finset (Fin N),
        DifferentiableOn ℂ (fun s => ∏ i ∈ t, S.KeffMat u s (σ i) i) {s : ℂ | -δ < s.re} := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using (differentiableOn_const (1 : ℂ))
      | cons a t' ha ih =>
        simp only [Finset.prod_cons]
        exact (hKeff_entry_diff (σ a) a).mul ih
    exact hprod_diff Finset.univ
  -- Holomorphic logarithmic derivative f(s) = deriv D s / D s on {Re s > -δ}
  set fD : ℂ → ℂ := fun s => deriv D s / D s
  have hopen_dom : IsOpen {s : ℂ | -δ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfD_holo : DifferentiableOn ℂ fD {s : ℂ | -δ < s.re} :=
    (hD_holo.deriv hopen_dom).div hD_holo (fun s hs => hD_ne s hs)
  -- Axis-aligned branch-free holomorphic logarithm L_D(s)
  set L_D : ℂ → ℂ := fun s =>
    ((Real.log (S.K0Mat u).det.re : ℝ) : ℂ) +
      (∫ x in (0 : ℝ)..s.re, fD (x : ℂ)) +
      Complex.I * (∫ y in (0 : ℝ)..s.im, fD ((s.re : ℂ) + (y : ℂ) * Complex.I))
  have hLD_hasDeriv : ∀ s₀ : ℂ, -δ < s₀.re → HasDerivAt L_D (fD s₀) s₀ := by
    intro s₀ hs₀
    have hrect_diff : ∀ z : ℂ, -δ < z.re →
        L_D z - L_D s₀ = (∫ x in s₀.re..z.re, fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I)) +
          Complex.I * (∫ y in s₀.im..z.im, fD ((z.re : ℂ) + (y : ℂ) * Complex.I)) := by
      intro z hz
      have hdiff_rect : DifferentiableOn ℂ fD
          (Set.uIcc (0 : ℝ) s₀.re ×ℂ Set.uIcc (0 : ℝ) s₀.im) := by
        refine hfD_holo.mono fun u hu => ?_
        have hre : min 0 s₀.re ≤ u.re := hu.1.1
        change -δ < u.re
        have : -δ < min 0 s₀.re := lt_min (by linarith) hs₀
        linarith
      have hdiff_rect2 : DifferentiableOn ℂ fD
          (Set.uIcc (0 : ℝ) z.re ×ℂ Set.uIcc (0 : ℝ) s₀.im) := by
        refine hfD_holo.mono fun u hu => ?_
        have hre : min 0 z.re ≤ u.re := hu.1.1
        change -δ < u.re
        have : -δ < min 0 z.re := lt_min (by linarith) hz
        linarith
      have hc1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn fD 0 s₀ hdiff_rect
      have hc2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn fD 0 ⟨z.re, s₀.im⟩ hdiff_rect2
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
        smul_eq_mul] at hc1 hc2
      -- Combine hc1, hc2 and split horizontal/vertical integrals
      have hcont_h : ∀ (a b y : ℝ), -δ < min a b →
          IntervalIntegrable (fun x : ℝ => fD ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
        intro a b y hmin
        refine ContinuousOn.intervalIntegrable ?_
        refine hfD_holo.continuousOn.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
        intro x hx
        change -δ < ((x : ℂ) + (y : ℂ) * Complex.I).re
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        exact lt_of_lt_of_le hmin hx.1
      have hcont_v : ∀ (x a b : ℝ), -δ < x →
          IntervalIntegrable (fun y : ℝ => fD ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
        intro x a b hx
        refine ContinuousOn.intervalIntegrable ?_
        refine hfD_holo.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
        intro y _
        change -δ < ((x : ℂ) + (y : ℂ) * Complex.I).re
        simp [hx]
      have hsplit_x0 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_h 0 s₀.re 0 (lt_min (by linarith) hs₀))
        (hcont_h s₀.re z.re 0 (lt_min hs₀ hz))
      have hsplit_xs := intervalIntegral.integral_add_adjacent_intervals
        (hcont_h 0 s₀.re s₀.im (lt_min (by linarith) hs₀))
        (hcont_h s₀.re z.re s₀.im (lt_min hs₀ hz))
      have hsplit_y := intervalIntegral.integral_add_adjacent_intervals
        (hcont_v z.re 0 s₀.im hz) (hcont_v z.re s₀.im z.im hz)
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hsplit_x0
      dsimp only [L_D]
      linear_combination hc2 - hc1 - hsplit_xs - Complex.I * hsplit_y
    -- Prove HasDerivAt from hrect_diff using continuity of fD at s₀
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc_pos
    have hf_cont : ContinuousAt fD s₀ := (hfD_holo.differentiableAt (hopen_dom.mem_nhds hs₀)).continuousAt
    rw [Metric.continuousAt_iff] at hf_cont
    obtain ⟨r1, hr1_pos, hr1⟩ := hf_cont (c / 2) (by positivity)
    set r : ℝ := min r1 ((s₀.re + δ) / 2)
    have hr_pos : 0 < r := lt_min hr1_pos (by linarith)
    filter_upwards [Metric.ball_mem_nhds s₀ hr_pos] with z hz_ball
    have hzs_lt : ‖z - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have hz_dom : -δ < z.re := by
      have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := Complex.abs_re_le_norm (z - s₀)
      have h2 : r ≤ (s₀.re + δ) / 2 := min_le_right _ _
      have := (abs_le.mp h1).1
      linarith
    rw [hrect_diff z hz_dom]
    have hconst_x : ∫ _x in s₀.re..z.re, fD s₀ = ((z.re - s₀.re : ℝ) : ℂ) * fD s₀ := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
    have hconst_y : ∫ _y in s₀.im..z.im, fD s₀ = ((z.im - s₀.im : ℝ) : ℂ) * fD s₀ := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
    have hdecomp : (z - s₀) • fD s₀ =
        ((z.re - s₀.re : ℝ) : ℂ) * fD s₀ + Complex.I * (((z.im - s₀.im : ℝ) : ℂ) * fD s₀) := by
      rw [smul_eq_mul]
      apply Complex.ext <;> simp <;> ring
    have hix : IntervalIntegrable (fun x : ℝ => fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I)) volume s₀.re z.re := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hfD_holo.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
      intro x hx
      change -δ < ((x : ℂ) + (s₀.im : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact lt_of_lt_of_le (lt_min hs₀ hz_dom) hx.1
    have hiy : IntervalIntegrable (fun y : ℝ => fD ((z.re : ℂ) + (y : ℂ) * Complex.I)) volume s₀.im z.im := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hfD_holo.continuousOn.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      intro y _
      change -δ < ((z.re : ℂ) + (y : ℂ) * Complex.I).re
      simp [hz_dom]
    have hsub_eq : (∫ x in s₀.re..z.re, fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I)) +
        Complex.I * (∫ y in s₀.im..z.im, fD ((z.re : ℂ) + (y : ℂ) * Complex.I)) - (z - s₀) • fD s₀ =
        (∫ x in s₀.re..z.re, (fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I) - fD s₀)) +
        Complex.I * (∫ y in s₀.im..z.im, (fD ((z.re : ℂ) + (y : ℂ) * Complex.I) - fD s₀)) := by
      rw [hdecomp, intervalIntegral.integral_sub hix intervalIntegrable_const,
        intervalIntegral.integral_sub hiy intervalIntegrable_const, hconst_x, hconst_y]
      ring
    rw [hsub_eq]
    have hbx : ‖∫ x in s₀.re..z.re, (fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I) - fD s₀)‖ ≤
        (c / 2) * |z.re - s₀.re| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hdist : dist ((x : ℂ) + (s₀.im : ℂ) * Complex.I) s₀ < r1 := by
        rw [dist_eq_norm]
        have hre_le : |x - s₀.re| ≤ |z.re - s₀.re| := by
          have hx1 := hx.1; have hx2 := hx.2
          rw [Set.mem_uIoc] at hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hnorm_eq : ‖((x : ℂ) + (s₀.im : ℂ) * Complex.I) - s₀‖ = |x - s₀.re| := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [← sq, Real.sqrt_sq_eq_abs]
        rw [hnorm_eq]
        exact lt_of_le_of_lt (le_trans hre_le (Complex.abs_re_le_norm (z - s₀)))
          (lt_of_lt_of_le hzs_lt (min_le_left _ _))
      simpa [dist_eq_norm] using (hr1 hdist).le
    have hby : ‖∫ y in s₀.im..z.im, (fD ((z.re : ℂ) + (y : ℂ) * Complex.I) - fD s₀)‖ ≤
        (c / 2) * |z.im - s₀.im| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      have hdist : dist ((z.re : ℂ) + (y : ℂ) * Complex.I) s₀ < r1 := by
        rw [dist_eq_norm]
        have him_le : |y - s₀.im| ≤ |z.im - s₀.im| := by
          rw [Set.mem_uIoc] at hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hsq : ‖((z.re : ℂ) + (y : ℂ) * Complex.I) - s₀‖ ^ 2 ≤ ‖z - s₀‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          have : (y - s₀.im) ^ 2 ≤ (z.im - s₀.im) ^ 2 := by
            rw [← sq_abs (y - s₀.im), ← sq_abs (z.im - s₀.im)]
            exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
          nlinarith
        have hle : ‖((z.re : ℂ) + (y : ℂ) * Complex.I) - s₀‖ ≤ ‖z - s₀‖ := by
          nlinarith [norm_nonneg (((z.re : ℂ) + (y : ℂ) * Complex.I) - s₀), norm_nonneg (z - s₀)]
        exact lt_of_le_of_lt hle (lt_of_lt_of_le hzs_lt (min_le_left _ _))
      simpa [dist_eq_norm] using (hr1 hdist).le
    calc ‖(∫ x in s₀.re..z.re, (fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I) - fD s₀)) +
            Complex.I * (∫ y in s₀.im..z.im, (fD ((z.re : ℂ) + (y : ℂ) * Complex.I) - fD s₀))‖
        ≤ ‖∫ x in s₀.re..z.re, (fD ((x : ℂ) + (s₀.im : ℂ) * Complex.I) - fD s₀)‖ +
          ‖Complex.I * (∫ y in s₀.im..z.im, (fD ((z.re : ℂ) + (y : ℂ) * Complex.I) - fD s₀))‖ :=
          norm_add_le _ _
      _ ≤ (c / 2) * |z.re - s₀.re| + (c / 2) * |z.im - s₀.im| := by
          rw [norm_mul, Complex.norm_I, one_mul]; linarith
      _ ≤ (c / 2) * ‖z - s₀‖ + (c / 2) * ‖z - s₀‖ := by
          have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := Complex.abs_re_le_norm (z - s₀)
          have h2 : |z.im - s₀.im| ≤ ‖z - s₀‖ := Complex.abs_im_le_norm (z - s₀)
          nlinarith
      _ = c * ‖z - s₀‖ := by ring
  have hLD_holo : DifferentiableOn ℂ L_D {s : ℂ | -δ < s.re} :=
    fun s hs => (hLD_hasDeriv s hs).differentiableAt.differentiableWithinAt
  -- Exponential identity: Complex.exp (L_D s) = D s for all s with -δ < s.re
  have hLD_exp : ∀ s : ℂ, -δ < s.re → Complex.exp (L_D s) = D s := by
    intro s hs
    have hD0 : D 0 = (S.K0Mat u).det := by
      simp only [D]; congr 1; ext j k
      unfold CoupledThermoelasticSystem.KeffMat CoupledThermoelasticSystem.Leff
        CoupledThermoelasticSystem.K0Mat
      simp
    have hratio : Complex.exp (-L_D s) * D s = 1 := by
      -- Differentiate t ↦ exp(-L_D(t • s)) * D(t • s) on [0, 1]
      have hderiv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ => Complex.exp (-L_D ((τ : ℂ) * s)) * D ((τ : ℂ) * s)) 0 t := by
        intro t ht
        have hdom_t : -δ < ((t : ℂ) * s).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have : -δ ≤ t * (-δ) := by nlinarith [ht.1, ht.2, hδ_pos]
          by_cases ht0 : t = 0
          · subst ht0; simp [hδ_pos]
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith
        have hτ : HasDerivAt (fun τ : ℝ => (τ : ℂ) * s) s t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const s
        have hdL : HasDerivAt (fun τ : ℝ => L_D ((τ : ℂ) * s)) (fD ((t : ℂ) * s) * s) t := by
          have h1 := ((hLD_hasDeriv _ hdom_t).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hτ
          have h1' : HasDerivAt (fun τ : ℝ => L_D ((τ : ℂ) * s)) (s * fD ((t : ℂ) * s)) t := by
            simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using h1
          rwa [mul_comm] at h1'
        have hdD : HasDerivAt (fun τ : ℝ => D ((τ : ℂ) * s)) (deriv D ((t : ℂ) * s) * s) t := by
          have h1 := (((hD_holo.differentiableAt (hopen_dom.mem_nhds hdom_t)).hasDerivAt).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hτ
          have h1' : HasDerivAt (fun τ : ℝ => D ((τ : ℂ) * s)) (s * deriv D ((t : ℂ) * s)) t := by
            simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using h1
          rwa [mul_comm] at h1'
        have hprod := (hdL.neg.cexp).mul hdD
        have hzero : Complex.exp (-L_D ((t : ℂ) * s)) * -(fD ((t : ℂ) * s) * s) * D ((t : ℂ) * s) +
            Complex.exp (-L_D ((t : ℂ) * s)) * (deriv D ((t : ℂ) * s) * s) = 0 := by
          have hne := hD_ne _ hdom_t
          simp only [fD]
          field_simp [hne]
          ring
        convert hprod using 1
        exact hzero.symm
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ : ℝ => Complex.exp (-L_D ((τ : ℂ) * s)) * D ((τ : ℂ) * s))
        (f' := fun _ => (0 : ℂ)) (a := (0 : ℝ)) (b := 1)
        (fun t ht => hderiv0 t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      have heq : Complex.exp (-L_D ((1 : ℝ) * s)) * D ((1 : ℝ) * s) =
          Complex.exp (-L_D ((0 : ℝ) * s)) * D ((0 : ℝ) * s) :=
        sub_eq_zero.mp hftc.symm
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at heq
      rw [heq, hD0]
      have hLD0 : L_D 0 = ((Real.log (S.K0Mat u).det.re : ℝ) : ℂ) := by
        simp [L_D]
      rw [hLD0, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hK0_det.1, ← hK0_det.2,
        inv_mul_cancel₀ (by rw [← hD0]; exact hD_ne 0 (by simp [hδ_pos]))]
    have hmul := congr_arg (fun w : ℂ => Complex.exp (L_D s) * w) hratio
    simp only [mul_one, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hmul
    exact hmul.symm
  -- Conjugate symmetry of D and L_D: D(star s) = star (D s), hence L_D(-iω) = star (L_D(iω))
  have hD_conj : ∀ s : ℂ, D (star s) = star (D s) := by
    intro s
    have hmat : S.KeffMat u (star s) = (S.KeffMat u s)ᴴ := by
      ext j k
      simp only [CoupledThermoelasticSystem.KeffMat, Matrix.of_apply, Matrix.conjTranspose_apply,
        Complex.star_def, inner_conj_symm]
      rw [← Complex.star_def, ← law5_Leff_adj, ContinuousLinearMap.adjoint_inner_right]
    simp only [D, hmat, Matrix.det_conjTranspose]
  have hLD_conj : ∀ ω : ℝ, 0 < ω → L_D (-(Complex.I * (ω : ℂ))) = star (L_D (Complex.I * (ω : ℂ))) := by
    intro ω _
    -- Compare L_D(star s) and star(L_D(s)) along the imaginary axis via fD(star z) = star(fD z)
    have hfD_conj : ∀ z : ℂ, -δ < z.re → fD (star z) = star (fD z) := by
      intro z hz
      have hdomz : -δ < (star z).re := by simpa [Complex.star_def] using hz
      have hd1 := (hD_holo.differentiableAt (hopen_dom.mem_nhds hz)).hasDerivAt
      have hd2 := (hD_holo.differentiableAt (hopen_dom.mem_nhds hdomz)).hasDerivAt
      -- Compute deriv D (star z) using the real-direction limit t ↦ D(star z + t) = star(D(z + t))
      have hslope1 : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (D (z + (t : ℂ)) - D z)) (𝓝[≠] 0) (𝓝 (deriv D z)) := by
        have h := hasDerivAt_iff_tendsto_slope_zero.mp hd1
        have hcomp : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_⟩
          exact Complex.ofReal_ne_zero.mpr (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht)
        exact (h.comp hcomp).congr (fun t => by simp [slope_def_field])
      have hslope2 : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (D (star z + (t : ℂ)) - D (star z)))
          (𝓝[≠] 0) (𝓝 (deriv D (star z))) := by
        have h := hasDerivAt_iff_tendsto_slope_zero.mp hd2
        have hcomp : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_⟩
          exact Complex.ofReal_ne_zero.mpr (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht)
        exact (h.comp hcomp).congr (fun t => by simp [slope_def_field])
      have hslope2' : Tendsto (fun t : ℝ => star (((t : ℂ)⁻¹) * (D (z + (t : ℂ)) - D z)))
          (𝓝[≠] 0) (𝓝 (star (deriv D z))) :=
        Complex.conjCLE.continuous.continuousAt.tendsto.comp hslope1
      have hcongr : (fun t : ℝ => ((t : ℂ)⁻¹) * (D (star z + (t : ℂ)) - D (star z))) =
          fun t : ℝ => star (((t : ℂ)⁻¹) * (D (z + (t : ℂ)) - D z)) := by
        ext t
        have hst : star z + (t : ℂ) = star (z + (t : ℂ)) := by simp
        rw [hst, hD_conj, hD_conj]
        simp
      rw [hcongr] at hslope2
      have hderiv_conj : deriv D (star z) = star (deriv D z) := tendsto_nhds_unique hslope2 hslope2'
      dsimp only [fD]
      rw [hderiv_conj, hD_conj]
      simp [Complex.star_def]
    have hre1 : (-(Complex.I * (ω : ℂ))).re = 0 := by simp
    have him1 : (-(Complex.I * (ω : ℂ))).im = -ω := by simp
    have hre2 : (Complex.I * (ω : ℂ)).re = 0 := by simp
    have him2 : (Complex.I * (ω : ℂ)).im = ω := by simp
    dsimp only [L_D]
    rw [hre1, him1, hre2, him2]
    simp only [intervalIntegral.integral_same, add_zero, Complex.ofReal_zero, zero_add]
    have hneg_int : ∫ y in (0 : ℝ)..(-ω), fD ((y : ℂ) * Complex.I) =
        -(∫ y in (0 : ℝ)..ω, star (fD ((y : ℂ) * Complex.I))) := by
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ω) (f := fun y : ℝ => fD ((y : ℂ) * Complex.I))
      simp only [neg_zero] at hsub
      rw [intervalIntegral.integral_symm (-ω) 0, ← hsub]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hst : ((-y : ℝ) : ℂ) * Complex.I = star ((y : ℂ) * Complex.I) := by simp [Complex.star_def]
      rw [hst, hfD_conj _ (by simp [hδ_pos])]
    have hconj_int : star (∫ y in (0 : ℝ)..ω, fD ((y : ℂ) * Complex.I)) =
        ∫ y in (0 : ℝ)..ω, star (fD ((y : ℂ) * Complex.I)) := by
      have hci : IntervalIntegrable (fun y : ℝ => fD ((y : ℂ) * Complex.I)) volume 0 ω := by
        refine ContinuousOn.intervalIntegrable ?_
        refine hfD_holo.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
        intro y _; change -δ < ((y : ℂ) * Complex.I).re; simp [hδ_pos]
      exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hci).symm
    rw [hneg_int, star_add, star_mul', hconj_int]
    simp [Complex.star_def]
  -- Imaginary part identity: (L_D (I * ω)).im = trArctan (Q ω) (hQ_herm ω hω) for all ω > 0
  have hLD_im_eq : ∀ ω : ℝ, (hω : 0 < ω) →
      (L_D (Complex.I * (ω : ℂ))).im = trArctan (Q ω) (hQ_herm ω hω) := by
    -- Express the continuous branch on [0, ∞) via g_tr(ω) := ∫ t in 0..1, (trace ((K'(ω) + i t D(ω))⁻¹ D(ω))).re
    set g_tr : ℝ → ℝ := fun ω =>
      ∫ t in (0 : ℝ)..1,
        (Matrix.trace ((S.KPrimeMat u ω + ((t : ℂ) * Complex.I) • S.DMat u ω)⁻¹ * S.DMat u ω)).re
    -- First show g_tr ω = trArctan (Q ω) for ω > 0
    have hg_eq_tr : ∀ ω : ℝ, (hω : 0 < ω) → g_tr ω = trArctan (Q ω) (hQ_herm ω hω) := by
      intro ω hω
      rw [trArctan_eq_integral (Q ω) (hQ_herm ω hω)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      congr 1
      set A := S.KPrimeMat u ω
      have hA : A.PosDef := hKp_pd ω hω
      set S_sq := hermitianSqrt A hA.isHermitian
      set S_inv := hermitianInvSqrt A hA.isHermitian
      have hSS : S_sq * S_sq = A := hermitianSqrt_mul_self A hA
      have hSI : S_sq * S_inv = 1 := hermitianSqrt_mul_invSqrt A hA
      have hIS : S_inv * S_sq = 1 := hermitianInvSqrt_mul_sqrt A hA
      have hQ_def : Q ω = S_inv * S.DMat u ω * S_inv := by
        dsimp only [Q, S_inv, A]; rw [dif_pos hω]
      -- Show (A + (t*I)•D) = S_sq * (1 + (t*I)•Q) * S_sq, hence (A + (t*I)•D)⁻¹ = S_inv * (1 + (t*I)•Q)⁻¹ * S_inv
      have hfac : A + ((t : ℂ) * Complex.I) • S.DMat u ω =
          S_sq * (1 + ((t : ℂ) * Complex.I) • Q ω) * S_sq := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS, hQ_def, Matrix.mul_smul,
          Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        calc ((t : ℂ) * Complex.I) • S.DMat u ω
            = ((t : ℂ) * Complex.I) • (1 * S.DMat u ω * 1) := by simp
          _ = ((t : ℂ) * Complex.I) • ((S_sq * S_inv) * S.DMat u ω * (S_inv * S_sq)) := by rw [hSI, hIS]
          _ = ((t : ℂ) * Complex.I) • (S_sq * (S_inv * (S.DMat u ω * (S_inv * S_sq)))) := by
              simp only [Matrix.mul_assoc]
      have h1Q_inv : (1 + ((t : ℂ) * Complex.I) • Q ω) * (1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ = 1 := by
        apply Matrix.mul_nonsing_inv
        rw [isUnit_iff_ne_zero]
        intro hdet0
        obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have hre : (star c ⬝ᵥ (1 + ((t : ℂ) * Complex.I) • Q ω).mulVec c).re =
            (star c ⬝ᵥ c).re := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re]
          have hQ_real : (star c ⬝ᵥ (Q ω).mulVec c).im = 0 := by
            have hconj : star (star c ⬝ᵥ (Q ω).mulVec c) = star c ⬝ᵥ (Q ω).mulVec c := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
                Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
                RingHom.id_apply, starRingEnd_self_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              have hjk := congr_fun (congr_fun (hQ_herm ω hω) j) k
              simp only [Matrix.conjTranspose_apply, Complex.star_def] at hjk
              rw [hjk]; ring
            have him := congr_arg Complex.im hconj
            simp at him; linarith
          simp [hQ_real]
        rw [hc0, dotProduct_zero, Complex.zero_re] at hre
        have hpos : 0 < (star c ⬝ᵥ c).re := by
          obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
            by_contra h; push Not at h; exact hc_ne (funext h)
          have hsum : (star c ⬝ᵥ c).re = ∑ i : Fin N, ‖c i‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hsum]
          have hle : ‖c i₀‖ ^ 2 ≤ ∑ i : Fin N, ‖c i‖ ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg ‖c i‖) (Finset.mem_univ i₀)
          linarith [sq_pos_of_pos (norm_pos_iff.mpr hi₀)]
        linarith
      have hAinv : (A + ((t : ℂ) * Complex.I) • S.DMat u ω)⁻¹ =
          S_inv * (1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * S_inv := by
        apply Matrix.inv_eq_right_inv
        rw [hfac]
        calc (S_sq * (1 + ((t : ℂ) * Complex.I) • Q ω) * S_sq) *
              (S_inv * (1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * S_inv)
            = S_sq * ((1 + ((t : ℂ) * Complex.I) • Q ω) *
                ((S_sq * S_inv) * (1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹)) * S_inv := by
              simp only [Matrix.mul_assoc]
          _ = S_sq * (1 : Matrix (Fin N) (Fin N) ℂ) * S_inv := by rw [hSI, Matrix.one_mul, h1Q_inv]
          _ = 1 := by rw [Matrix.mul_one, hSI]
      rw [hAinv]
      calc Matrix.trace (S_inv * (1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * S_inv * S.DMat u ω)
          = Matrix.trace (S_inv * ((1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * S_inv * S.DMat u ω)) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * S_inv * S.DMat u ω) * S_inv) := by
            rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * (S_inv * S.DMat u ω * S_inv)) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((1 + ((t : ℂ) * Complex.I) • Q ω)⁻¹ * Q ω) := by
            rw [← hQ_def]
    -- Show exp(I * ((L_D(I*ω)).im - g_tr ω)) = 1 for all ω ≥ 0
    have hexp_eq1 : ∀ ω : ℝ, 0 ≤ ω →
        Complex.exp (Complex.I * (((L_D (Complex.I * (ω : ℂ))).im - g_tr ω : ℝ) : ℂ)) = 1 := by
      intro ω hω_nn
      rcases eq_or_lt_of_le hω_nn with rfl | hω_pos
      · have hD0 : S.DMat u 0 = 0 := by
          ext j k
          unfold CoupledThermoelasticSystem.DMat CoupledThermoelasticSystem.KDoublePrime
            CoupledThermoelasticSystem.Leff
          simp [law5_K0_adj]
        have hg0 : g_tr 0 = 0 := by simp [g_tr, hD0]
        simp [hg0, L_D]
      · rw [hg_eq_tr ω hω_pos]
        -- D(I*ω) = det(K'(ω)) * ∏ i, (1 + I * η_i)
        set A := S.KPrimeMat u ω
        have hA : A.PosDef := hKp_pd ω hω_pos
        set S_sq := hermitianSqrt A hA.isHermitian
        set S_inv := hermitianInvSqrt A hA.isHermitian
        have hKeff_split : S.KeffMat u (Complex.I * (ω : ℂ)) = A + Complex.I • S.DMat u ω := by
          ext j k
          dsimp only [A]
          unfold CoupledThermoelasticSystem.KeffMat CoupledThermoelasticSystem.KPrimeMat
            CoupledThermoelasticSystem.DMat CoupledThermoelasticSystem.KPrime
            CoupledThermoelasticSystem.KDoublePrime
          simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            law5_clm_smul_eval, law5_clm_add_eval, law5_clm_sub_eval, inner_smul_right,
            inner_add_right, inner_sub_right]
          have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
          field_simp [hI]
          ring
        have hfac : S.KeffMat u (Complex.I * (ω : ℂ)) =
            S_sq * (1 + Complex.I • Q ω) * S_sq := by
          rw [hKeff_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            hermitianSqrt_mul_self A hA]
          simp only [Q, hω_pos, ↓reduceDIte, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          congr 1
          calc Complex.I • S.DMat u ω
              = Complex.I • (1 * S.DMat u ω * 1) := by simp
            _ = Complex.I • ((S_sq * S_inv) * S.DMat u ω * (S_inv * S_sq)) := by
                rw [hermitianSqrt_mul_invSqrt A hA, hermitianInvSqrt_mul_sqrt A hA]
            _ = Complex.I • (S_sq * (S_inv * (S.DMat u ω * (S_inv * S_sq)))) := by
                simp only [Matrix.mul_assoc]
        have hdet_fac : D (Complex.I * (ω : ℂ)) =
            A.det * ∏ i : Fin N, ((1 : ℂ) + Complex.I * (((hQ_herm ω hω_pos).eigenvalues i : ℝ) : ℂ)) := by
          simp only [D, hfac, Matrix.det_mul]
          have hSdet : S_sq.det * S_sq.det = A.det := by
            rw [← Matrix.det_mul, hermitianSqrt_mul_self A hA]
          have h1Q_det : (1 + Complex.I • Q ω).det =
              ∏ i : Fin N, ((1 : ℂ) + Complex.I * (((hQ_herm ω hω_pos).eigenvalues i : ℝ) : ℂ)) := by
            set U : Matrix (Fin N) (Fin N) ℂ := ((hQ_herm ω hω_pos).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
            have hU2 : U * star U = 1 := Unitary.coe_mul_star_self (hQ_herm ω hω_pos).eigenvectorUnitary
            have hUdet : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hU2, Matrix.det_one]
            have hQs : Q ω = U * Matrix.diagonal (fun i => ((hQ_herm ω hω_pos).eigenvalues i : ℂ)) * star U := by
              have hs := (hQ_herm ω hω_pos).spectral_theorem
              rw [Unitary.conjStarAlgAut_apply] at hs; exact hs
            have h1Q : 1 + Complex.I • Q ω =
                U * Matrix.diagonal (fun i => (1 : ℂ) + Complex.I * (((hQ_herm ω hω_pos).eigenvalues i : ℝ) : ℂ)) * star U := by
              calc 1 + Complex.I • Q ω
                  = 1 + Complex.I • (U * Matrix.diagonal (fun i => ((hQ_herm ω hω_pos).eigenvalues i : ℂ)) * star U) := by
                    congr 2
                _ = U * 1 * star U + U * (Complex.I • Matrix.diagonal (fun i => ((hQ_herm ω hω_pos).eigenvalues i : ℂ))) * star U := by
                    rw [Matrix.mul_one, hU2, Matrix.mul_smul, Matrix.smul_mul]
                _ = U * (1 + Complex.I • Matrix.diagonal (fun i => ((hQ_herm ω hω_pos).eigenvalues i : ℂ))) * star U := by
                    rw [← Matrix.add_mul, ← Matrix.mul_add]
                _ = _ := by
                    congr 2; ext i j
                    by_cases h : i = j
                    · subst h; simp
                    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
            rw [h1Q, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hUdet, one_mul, Matrix.det_diagonal]
          rw [h1Q_det]; linear_combination (∏ i : Fin N, ((1 : ℂ) + Complex.I * (((hQ_herm ω hω_pos).eigenvalues i : ℝ) : ℂ))) * hSdet
        -- Compare D(I*ω) = exp(L_D(I*ω)) with positive real times exp(I * trArctan(Q ω))
        have hpos_prod : ∀ η : ℝ, (1 : ℂ) + Complex.I * (η : ℂ) =
            ((Real.sqrt (1 + η ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.arctan η : ℝ) : ℂ)) := by
          intro η
          rw [mul_comm Complex.I ((Real.arctan η : ℝ) : ℂ), Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_arctan, Real.sin_arctan]
          have hsq : Real.sqrt (1 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          apply Complex.ext
          · simp; field_simp [hsq]
          · simp; field_simp [hsq]
        have hAdet := hdet_pos A hA
        have hD_polar : D (Complex.I * (ω : ℂ)) =
            ((A.det.re * ∏ i : Fin N, Real.sqrt (1 + ((hQ_herm ω hω_pos).eigenvalues i) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((trArctan (Q ω) (hQ_herm ω hω_pos) : ℝ) : ℂ)) := by
          rw [hdet_fac]
          conv_lhs => rw [hAdet.2]
          simp_rw [hpos_prod, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum,
            ← Finset.mul_sum, ← Complex.ofReal_sum]
          unfold trArctan
          push_cast; ring
        have hR_pos : 0 < A.det.re * ∏ i : Fin N, Real.sqrt (1 + ((hQ_herm ω hω_pos).eigenvalues i) ^ 2) :=
          mul_pos hAdet.1 (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by positivity))
        have hexp_eq := hLD_exp (Complex.I * (ω : ℂ)) (by simp [hδ_pos])
        rw [hD_polar] at hexp_eq
        -- Take norms to cancel the positive real modulus
        have hnorm_eq : Real.exp (L_D (Complex.I * (ω : ℂ))).re =
            A.det.re * ∏ i : Fin N, Real.sqrt (1 + ((hQ_herm ω hω_pos).eigenvalues i) ^ 2) := by
          have hn := congr_arg norm hexp_eq
          rw [Complex.norm_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
            Complex.norm_exp_I_mul_ofReal, mul_one] at hn
          exact hn
        have hsplit : Complex.exp (L_D (Complex.I * (ω : ℂ))) =
            ((Real.exp (L_D (Complex.I * (ω : ℂ))).re : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((L_D (Complex.I * (ω : ℂ))).im : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp
        rw [hsplit, hnorm_eq] at hexp_eq
        have hR_ne : ((A.det.re * ∏ i : Fin N, Real.sqrt (1 + ((hQ_herm ω hω_pos).eigenvalues i) ^ 2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hR_pos.ne'
        have hunit_eq : Complex.exp (Complex.I * ((L_D (Complex.I * (ω : ℂ))).im : ℂ)) =
            Complex.exp (Complex.I * ((trArctan (Q ω) (hQ_herm ω hω_pos) : ℝ) : ℂ)) :=
          mul_left_cancel₀ hR_ne hexp_eq
        have hsub : Complex.I * (((L_D (Complex.I * (ω : ℂ))).im - trArctan (Q ω) (hQ_herm ω hω_pos) : ℝ) : ℂ) =
            Complex.I * ((L_D (Complex.I * (ω : ℂ))).im : ℂ) -
              Complex.I * ((trArctan (Q ω) (hQ_herm ω hω_pos) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub, Complex.exp_sub, hunit_eq, div_self (Complex.exp_ne_zero _)]
    -- Continuity of g_tr on [0, ∞) (K'(ω) + i t D(ω) is continuous & invertible on [0, ∞) × [0, 1])
    have hg_cont : ContinuousOn g_tr (Set.Ici 0) := by
      have hKeff_iω_cont : Continuous (fun ω : ℝ => S.KeffMat u (Complex.I * (ω : ℂ))) := by
        apply continuous_matrix; intro j k
        have h1 : ContinuousOn (fun ω : ℝ => S.KeffMat u (Complex.I * (ω : ℂ)) j k) Set.univ :=
          (hKeff_entry_diff j k).continuousOn.comp
            (continuous_const.mul Complex.continuous_ofReal).continuousOn
            (fun ω _ => by change -δ < (Complex.I * (ω : ℂ)).re; simp [hδ_pos])
        exact continuousOn_univ.mp h1
      have hKeff_adj_cont : Continuous (fun ω : ℝ => (S.KeffMat u (Complex.I * (ω : ℂ)))ᴴ) := by
        apply continuous_matrix; intro j k
        have hent : Continuous (fun ω : ℝ => S.KeffMat u (Complex.I * (ω : ℂ)) k j) :=
          (continuous_apply j).comp ((continuous_apply k).comp hKeff_iω_cont)
        exact Complex.continuous_conj.comp hent
      have hKp_cont : Continuous (fun ω : ℝ => S.KPrimeMat u ω) := by
        have hfn : (fun ω : ℝ => S.KPrimeMat u ω) =
            fun ω : ℝ => (1 / 2 : ℂ) • (S.KeffMat u (Complex.I * (ω : ℂ)) + (S.KeffMat u (Complex.I * (ω : ℂ)))ᴴ) := by
          ext ω j k
          unfold CoupledThermoelasticSystem.KPrimeMat CoupledThermoelasticSystem.KPrime
            CoupledThermoelasticSystem.KeffMat
          simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
            smul_eq_mul, law5_clm_smul_eval, law5_clm_add_eval, inner_smul_right, inner_add_right,
            ContinuousLinearMap.adjoint_inner_right, Complex.star_def, inner_conj_symm]
        rw [hfn]
        exact (hKeff_iω_cont.add hKeff_adj_cont).const_smul (1 / 2 : ℂ)
      have hD_cont : Continuous (fun ω : ℝ => S.DMat u ω) := by
        have hfn : (fun ω : ℝ => S.DMat u ω) =
            fun ω : ℝ => (1 / (2 * Complex.I)) • (S.KeffMat u (Complex.I * (ω : ℂ)) - (S.KeffMat u (Complex.I * (ω : ℂ)))ᴴ) := by
          ext ω j k
          unfold CoupledThermoelasticSystem.DMat CoupledThermoelasticSystem.KDoublePrime
            CoupledThermoelasticSystem.KeffMat
          simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
            smul_eq_mul, law5_clm_smul_eval, law5_clm_sub_eval, inner_smul_right, inner_sub_right,
            ContinuousLinearMap.adjoint_inner_right, Complex.star_def, inner_conj_symm]
        rw [hfn]
        exact (hKeff_iω_cont.sub hKeff_adj_cont).const_smul (1 / (2 * Complex.I))
      set M : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ := fun p =>
        S.KPrimeMat u p.1 + ((p.2 : ℂ) * Complex.I) • S.DMat u p.1
      have hM_cont : Continuous M :=
        (hKp_cont.comp continuous_fst).add
          (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).smul
            (hD_cont.comp continuous_fst))
      have hM_det_ne : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (M p).det ≠ 0 := by
        intro p hp hdet0
        obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have hre : (star c ⬝ᵥ (M p).mulVec c).re = (star c ⬝ᵥ (S.KPrimeMat u p.1).mulVec c).re := by
          simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
            smul_eq_mul, Complex.add_re, Complex.mul_re]
          have hD_real : (star c ⬝ᵥ (S.DMat u p.1).mulVec c).im = 0 := by
            have hconj : star (star c ⬝ᵥ (S.DMat u p.1).mulVec c) = star c ⬝ᵥ (S.DMat u p.1).mulVec c := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
                Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
                RingHom.id_apply, starRingEnd_self_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              have hjk := congr_fun (congr_fun (law5_DMat_isHermitian S u p.1) j) k
              simp only [Matrix.conjTranspose_apply, Complex.star_def] at hjk
              rw [hjk]; ring
            have him := congr_arg Complex.im hconj; simp at him; linarith
          simp [hD_real]
        rw [hc0, dotProduct_zero, Complex.zero_re] at hre
        have hpos : 0 < (star c ⬝ᵥ (S.KPrimeMat u p.1).mulVec c).re := by
          rcases eq_or_lt_of_le hp with h0 | hpos
          · have hKp0 : S.KPrimeMat u 0 = S.K0Mat u := by
              ext j k
              unfold CoupledThermoelasticSystem.KPrimeMat CoupledThermoelasticSystem.KPrime
                CoupledThermoelasticSystem.Leff CoupledThermoelasticSystem.K0Mat
              simp only [Matrix.of_apply, Complex.ofReal_zero, mul_zero, law5_clm_smul_eval,
                law5_clm_add_eval, zero_smul, add_zero, inner_smul_right, inner_add_right,
                ContinuousLinearMap.adjoint_inner_right, law5_K0_sa]
              ring
            rw [← h0, hKp0]
            exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hK0_pd).2 hc_ne)).1
          · exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp (hKp_pd p.1 hpos)).2 hc_ne)).1
        linarith
      set Φ : ℝ × ℝ → ℝ := fun p => (Matrix.trace ((M p)⁻¹ * S.DMat u p.1)).re
      have hΦ_cont : ContinuousOn Φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
        have hMinv_cont : ContinuousOn (fun p : ℝ × ℝ => (M p)⁻¹) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
          have heq : Set.EqOn (fun p : ℝ × ℝ => (M p)⁻¹)
              (fun p => (M p).det⁻¹ • (M p).adjugate) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := fun p _ => by
            change (M p)⁻¹ = (M p).det⁻¹ • (M p).adjugate
            rw [Matrix.inv_def, Ring.inverse_eq_inv']
          refine ContinuousOn.congr ?_ heq
          have hdet_c : ContinuousOn (fun p : ℝ × ℝ => (M p).det⁻¹) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
            (hM_cont.matrix_det).continuousOn.inv₀ (fun p hp => hM_det_ne p hp.1)
          have hadj_c : Continuous (fun p : ℝ × ℝ => (M p).adjugate) := by
            apply continuous_matrix; intro i j
            have hfn : (fun p : ℝ × ℝ => (M p).adjugate i j) =
                fun p => ((M p).updateRow j (Pi.single i 1)).det := by
              ext p; exact Matrix.adjugate_apply (M p) i j
            rw [hfn]
            refine Continuous.matrix_det ?_
            apply continuous_matrix; intro r c
            by_cases hr : r = j
            · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
            · simp [Matrix.updateRow_ne hr]
              exact ((continuous_apply c).comp (continuous_apply r)).comp hM_cont
          exact hdet_c.smul hadj_c.continuousOn
        have hprod_c : ContinuousOn (fun p : ℝ × ℝ => (M p)⁻¹ * S.DMat u p.1) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
          hMinv_cont.mul (hD_cont.comp continuous_fst).continuousOn
        have htr_c : Continuous (Matrix.trace : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
          have hgen : ∀ s : Finset (Fin N), Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => ∑ i ∈ s, A i i) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simpa using (continuous_const : Continuous fun _ : Matrix (Fin N) (Fin N) ℂ => (0 : ℂ))
            | cons a s ha ih =>
              have hev : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A a a) :=
                (continuous_apply a).comp (continuous_apply a : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => A a)
              simp_rw [Finset.sum_cons]
              exact continuous_add.comp (hev.prodMk ih)
          exact hgen Finset.univ
        exact Complex.continuous_re.comp_continuousOn (htr_c.comp_continuousOn hprod_c)
      intro ω₀ hω₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (ω₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1
      have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p hp => ⟨hp.1.1, trivial⟩
      have huc := hK_comp.uniformContinuousOn_of_continuous (hΦ_cont.mono hK_sub)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (by positivity)
      refine ⟨min η 1, lt_min hη_pos zero_lt_one, fun ω hω hdist => ?_⟩
      have hω_nn : 0 ≤ ω := hω
      have hω₀_nn : 0 ≤ ω₀ := hω₀
      have hω_le : ω ≤ ω₀ + 1 := by
        have h1 : |ω - ω₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
        linarith [(abs_lt.mp h1).2]
      have hω_dist : dist ω ω₀ < η := lt_of_lt_of_le hdist (min_le_left _ _)
      have hint1 : IntervalIntegrable (fun t => Φ (ω, t)) volume 0 1 :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t _ => ⟨hω_nn, trivial⟩)).intervalIntegrable
      have hint0 : IntervalIntegrable (fun t => Φ (ω₀, t)) volume 0 1 :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t _ => ⟨hω₀_nn, trivial⟩)).intervalIntegrable
      rw [Real.dist_eq]
      change |(∫ t in (0 : ℝ)..1, Φ (ω, t)) - ∫ t in (0 : ℝ)..1, Φ (ω₀, t)| < ε
      rw [← intervalIntegral.integral_sub hint1 hint0]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ε / 2) (f := fun t => Φ (ω, t) - Φ (ω₀, t)) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hp1 : (ω, t) ∈ K := ⟨⟨hω_nn, hω_le⟩, ⟨ht.1.le, ht.2⟩⟩
        have hp0 : (ω₀, t) ∈ K := ⟨⟨hω₀_nn, by linarith⟩, ⟨ht.1.le, ht.2⟩⟩
        have hpd : dist (ω, t) (ω₀, t) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hω_dist
        simpa [Real.dist_eq, Real.norm_eq_abs] using (hη (ω, t) hp1 (ω₀, t) hp0 hpd).le
      rw [Real.norm_eq_abs] at hbd
      norm_num at hbd
      linarith
    -- Continuity of φ(ω) := (L_D (I*ω)).im - g_tr ω on [0, ∞) with exp(I * φ(ω)) = 1 and φ(0) = 0 ⇒ φ(ω) = 0
    have hφ_zero : ∀ ω : ℝ, 0 ≤ ω → (L_D (Complex.I * (ω : ℂ))).im - g_tr ω = 0 := by
      set φ : ℝ → ℝ := fun ω => (L_D (Complex.I * (ω : ℂ))).im - g_tr ω
      have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
        have h1 : ContinuousOn (fun ω : ℝ => (L_D (Complex.I * (ω : ℂ))).im) (Set.Ici 0) := by
          refine Complex.continuous_im.comp_continuousOn (hLD_holo.continuousOn.comp
            (continuous_const.mul Complex.continuous_ofReal).continuousOn ?_)
          intro ω _; change -δ < (Complex.I * (ω : ℂ)).re; simp [hδ_pos]
        exact h1.sub hg_cont
      have hφ0 : φ 0 = 0 := by
        have hD0 : S.DMat u 0 = 0 := by
          ext j k
          unfold CoupledThermoelasticSystem.DMat CoupledThermoelasticSystem.KDoublePrime
            CoupledThermoelasticSystem.Leff
          simp [law5_K0_adj]
        simp [φ, g_tr, L_D, hD0]
      have hφ_int : ∀ ω ∈ Set.Ici (0 : ℝ), ∃ k : ℤ, φ ω = k * (2 * Real.pi) := by
        intro ω hω
        have h1 := hexp_eq1 ω hω
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        refine ⟨k, ?_⟩
        have him := congr_arg Complex.im hk
        simp at him
        linarith
      intro ω hω
      by_contra hne
      -- By IVT, φ hits either π or -π, neither of which is in 2π ℤ!
      have habs_ge : 2 * Real.pi ≤ |φ ω| := by
        obtain ⟨k, hk⟩ := hφ_int ω hω
        have hk0 : k ≠ 0 := fun h => hne (by change φ ω = 0; rw [hk, h]; simp)
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpi_mem : -Real.pi ∈ Set.Icc (φ ω) (φ 0) := by
          rw [hφ0]; rw [abs_of_neg hlt] at habs_ge; constructor <;> linarith [Real.pi_pos]
        obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' hω (hφ_cont.mono (Set.Icc_subset_Ici_self)) hpi_mem
        obtain ⟨k, hk⟩ := hφ_int t ht.1
        rw [hk] at hφt
        have h2k : (2 * k : ℤ) = -1 := by
          have : (2 * (k : ℝ)) * Real.pi = (-1 : ℝ) * Real.pi := by linarith
          have h2 : (2 * k : ℝ) = -1 := mul_right_cancel₀ Real.pi_ne_zero this
          exact_mod_cast h2
        omega
      · have hpi_mem : Real.pi ∈ Set.Icc (φ 0) (φ ω) := by
          rw [hφ0]; rw [abs_of_pos hgt] at habs_ge; constructor <;> linarith [Real.pi_pos]
        obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hω (hφ_cont.mono (Set.Icc_subset_Ici_self)) hpi_mem
        obtain ⟨k, hk⟩ := hφ_int t ht.1
        rw [hk] at hφt
        have h2k : (2 * k : ℤ) = 1 := by
          have : (2 * (k : ℝ)) * Real.pi = (1 : ℝ) * Real.pi := by linarith
          have h2 : (2 * k : ℝ) = 1 := mul_right_cancel₀ Real.pi_ne_zero this
          exact_mod_cast h2
        omega
    intro ω hω
    have h0 := hφ_zero ω hω.le
    rw [hg_eq_tr ω hω] at h0
    linarith
  -- 5. Uniform limits of L_D at 0 and ∞ on right half-plane, then apply rhp_contour_sum_rule!
  have hLD_lim0 : ∀ ε > 0, ∃ r > 0, ∀ (ρ θ : ℝ), 0 < ρ → ρ < r →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖L_D ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        ((Real.log (S.K0Mat u).det.re : ℝ) : ℂ)‖ < ε := by
    intro ε hε
    have hcont : ContinuousAt L_D 0 := (hLD_hasDeriv 0 (by simp [hδ_pos])).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨r, hr, hball⟩ := hcont ε hε
    refine ⟨r, hr, fun ρ θ hρ hρr _ => ?_⟩
    have hLD0 : L_D 0 = ((Real.log (S.K0Mat u).det.re : ℝ) : ℂ) := by simp [L_D]
    rw [← hLD0]
    have hdist : dist ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) 0 < r := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hρr
    simpa [dist_eq_norm] using hball hdist
  have hLD_limInf : ∀ ε > 0, ∃ R0 > 0, ∀ (R θ : ℝ), R0 < R →
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
      ‖L_D ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        ((Real.log (S.KadMat u).det.re : ℝ) : ℂ)‖ < ε := by
    intro ε hε
    -- First show D(R e^{iθ}) → (KadMat.det.re : ℂ) uniformly in θ ∈ [-π/2, π/2]
    have hD_unif : ∀ η > 0, ∃ R1 > 0, ∀ (R θ : ℝ), R1 < R →
        θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖D ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (S.KadMat u).det‖ < η := by
      intro η hη
      have hdet_cont : ContinuousAt (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) (S.KadMat u) :=
        continuous_id.matrix_det.continuousAt
      have hpre : (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) ⁻¹' Metric.ball (S.KadMat u).det η ∈
          𝓝 (S.KadMat u) := hdet_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hη)
      have hex_zeta : ∃ ζ > 0, ∀ M : Matrix (Fin N) (Fin N) ℂ,
          (∀ j k : Fin N, ‖M j k - S.KadMat u j k‖ < ζ) → ‖M.det - (S.KadMat u).det‖ < η := by
        let toMat : (Fin N × Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun x j k => x (j, k)
        have htoMat_cont : Continuous toMat := continuous_matrix fun j k => continuous_apply (j, k)
        have hcomp : ContinuousAt (fun x : Fin N × Fin N → ℂ => (toMat x).det)
            (fun p : Fin N × Fin N => S.KadMat u p.1 p.2) :=
          ContinuousAt.comp (g := Matrix.det) (f := toMat) hdet_cont htoMat_cont.continuousAt
        rw [Metric.continuousAt_iff] at hcomp
        obtain ⟨ζ, hζ_pos, hζ⟩ := hcomp η hη
        refine ⟨ζ, hζ_pos, fun M hM => ?_⟩
        have hdist : dist (fun p : Fin N × Fin N => M p.1 p.2)
            (fun p : Fin N × Fin N => S.KadMat u p.1 p.2) < ζ := by
          rw [dist_pi_lt_iff hζ_pos]
          intro p
          simpa [dist_eq_norm] using hM p.1 p.2
        simpa [toMat, dist_eq_norm] using hζ hdist
      obtain ⟨ζ, hζ_pos, hζ⟩ := hex_zeta
      -- Entrywise uniform convergence S.KeffMat u (R e^{iθ}) j k → S.KadMat u j k
      have hentry_unif : ∀ j k : Fin N, ∃ Rjk > 0, ∀ (R θ : ℝ), Rjk < R →
          θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) →
          ‖S.KeffMat u ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) j k - S.KadMat u j k‖ < ζ := by
        intro j k
        set xk : H := S.B (u k)
        haveI : IsFiniteMeasure (S.specMeas xk) := S.hspec_finite xk
        have hae_k := law5_ae_ge (S.hspec_supp xk)
        have hdct : Tendsto (fun R : ℝ => ∫ lam, lam ^ 2 / (R ^ 2 + lam ^ 2) ∂(S.specMeas xk))
            atTop (nhds 0) := by
          have h0 : (0 : ℝ) = ∫ _lam : ℝ, (0 : ℝ) ∂(S.specMeas xk) := by simp
          rw [h0]
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
            (integrable_const 1) ?_
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            exact ((continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
              (fun lam => ne_of_gt (by
                dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]
                have := sq_pos_of_pos hR; have := sq_nonneg lam; linarith))).aestronglyMeasurable
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            filter_upwards with lam
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact div_le_one_of_le₀ (by nlinarith [sq_nonneg R]) (by positivity)
          · filter_upwards with lam
            have h1 : Tendsto (fun R : ℝ => lam ^ 2 * (R ^ 2 + lam ^ 2)⁻¹) atTop (nhds (lam ^ 2 * 0)) :=
              tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
                ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds))
            simpa [div_eq_mul_inv] using h1
        set c_j : ℝ := ‖S.B (u j)‖ + 1
        have hcj_pos : 0 < c_j := by positivity
        rw [Metric.tendsto_nhds] at hdct
        obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp (hdct ((ζ / c_j) ^ 2) (by positivity))
        refine ⟨max R1 1, lt_of_lt_of_le zero_lt_one (le_max_right R1 1), fun R θ hR hθ => ?_⟩
        have hR_ge : R1 ≤ R := le_trans (le_max_left R1 1) hR.le
        have hR_pos : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right R1 1) hR)
        set s : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        have hs_norm : ‖s‖ = R := by simp [s, Complex.norm_exp_I_mul_ofReal, abs_of_pos hR_pos]
        have hs_re_nn : 0 ≤ s.re := by
          dsimp only [s]; rw [law5_exp_I_mul_re]; exact mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hθ)
        have hs_domR : s.im ≠ 0 ∨ -S.lamPlus < s.re := Or.inr (by linarith [S.hlam_pos])
        have hdiff_entry : S.KeffMat u s j k - S.KadMat u j k =
            -inner ℂ (S.B (u j)) ((xk - S.P0 xk) - s • S.R s xk) := by
          unfold CoupledThermoelasticSystem.KeffMat CoupledThermoelasticSystem.KadMat
            CoupledThermoelasticSystem.Leff CoupledThermoelasticSystem.K0plus
            CoupledThermoelasticSystem.Kad
          simp only [Matrix.of_apply, law5_clm_add_eval, law5_clm_smul_eval,
            ContinuousLinearMap.comp_apply, xk, inner_add_right, inner_smul_right, inner_sub_right,
            ContinuousLinearMap.adjoint_inner_right]
          ring
        have hres_sq : ‖(xk - S.P0 xk) - s • S.R s xk‖ ^ 2 ≤
            ∫ lam, lam ^ 2 / (R ^ 2 + lam ^ 2) ∂(S.specMeas xk) := by
          have h := rhp_res_norm_sq_le S xk s hs_re_nn (by rw [hs_norm]; exact hR_pos)
          rwa [hs_norm] at h
        have hlt_sq : ‖(xk - S.P0 xk) - s • S.R s xk‖ ^ 2 < (ζ / c_j) ^ 2 := by
          have h := hR1 R hR_ge
          rw [Real.dist_eq, sub_zero] at h
          exact lt_of_le_of_lt hres_sq (lt_of_le_of_lt (le_abs_self _) h)
        have hres_lt : ‖(xk - S.P0 xk) - s • S.R s xk‖ < ζ / c_j := by
          nlinarith [norm_nonneg ((xk - S.P0 xk) - s • S.R s xk), div_nonneg hζ_pos.le hcj_pos.le]
        rw [hdiff_entry, norm_neg]
        calc ‖inner ℂ (S.B (u j)) ((xk - S.P0 xk) - s • S.R s xk)‖
            ≤ ‖S.B (u j)‖ * ‖(xk - S.P0 xk) - s • S.R s xk‖ := norm_inner_le_norm _ _
          _ ≤ ‖S.B (u j)‖ * (ζ / c_j) := mul_le_mul_of_nonneg_left hres_lt.le (norm_nonneg _)
          _ < ζ := by
              rw [mul_div_assoc', div_lt_iff₀ hcj_pos]; unfold c_j; nlinarith
      choose Rmat hRmat_pos hRmat using hentry_unif
      set R_all : ℝ := (∑ p : Fin N × Fin N, Rmat p.1 p.2) + 1
      have hR_all_pos : 0 < R_all := by
        have hnn : 0 ≤ ∑ p : Fin N × Fin N, Rmat p.1 p.2 :=
          Finset.sum_nonneg fun p _ => (hRmat_pos p.1 p.2).le
        linarith
      refine ⟨R_all, hR_all_pos, fun R θ hR hθ => ?_⟩
      refine hζ (S.KeffMat u ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) fun j k => ?_
      have hR_gt : Rmat j k < R := by
        have hle : Rmat j k ≤ ∑ p : Fin N × Fin N, Rmat p.1 p.2 :=
          Finset.single_le_sum (fun p _ => (hRmat_pos p.1 p.2).le) (Finset.mem_univ (j, k))
        linarith
      exact hRmat j k R θ hR_gt hθ
    -- Continuity of Complex.log at (KadMat.det.re : ℂ)
    have hlog_cont : ContinuousAt Complex.log (S.KadMat u).det := by
      rw [hKad_det.2]
      exact (Complex.differentiableAt_log (Or.inl (by simp [hKad_det.1]))).continuousAt
    rw [Metric.continuousAt_iff] at hlog_cont
    obtain ⟨η1, hη1_pos, hη1⟩ := hlog_cont ε hε
    set η : ℝ := min η1 ((S.KadMat u).det.re / 2)
    have hη_pos : 0 < η := lt_min hη1_pos (half_pos hKad_det.1)
    obtain ⟨R1, hR1_pos, hR1⟩ := hD_unif η hη_pos
    refine ⟨R1, hR1_pos, fun R θ hR hθ => ?_⟩
    -- First show L_D(R) = Complex.log (D R) by checking (L_D x).im = 0 on [0, R]
    have hR_pos : 0 < R := lt_trans hR1_pos hR
    have hD_real_pos : ∀ x : ℝ, 0 ≤ x → 0 < (D (x : ℂ)).re ∧ D (x : ℂ) = (((D (x : ℂ)).re : ℝ) : ℂ) := by
      intro x hx
      have hx_pd : (S.KeffMat u (x : ℂ)).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun c hc => ?_⟩
        · ext j k
          simp only [Matrix.conjTranspose_apply, CoupledThermoelasticSystem.KeffMat, Matrix.of_apply,
            Complex.star_def, inner_conj_symm]
          have hst : star (x : ℂ) = (x : ℂ) := by simp
          rw [← ContinuousLinearMap.adjoint_inner_left, law5_Leff_adj, hst]
        · set uc : Vu := ∑ j : Fin N, c j • u j
          have hK0_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hK0_pd).2 hc
          have hK0_re_pos : 0 < (inner ℂ uc (S.K0plus uc)).re := by
            rw [← law5_matrix_quad_eq S.K0plus u c]; exact (Complex.lt_def.mp hK0_pos).1
          rw [show S.KeffMat u (x : ℂ) = Matrix.of fun j k => inner ℂ (u j) (S.Leff (x : ℂ) (u k)) from rfl,
            law5_matrix_quad_eq, (lem_schur_part4_spectral S (x : ℂ) (Or.inr (by simp; linarith [S.hlam_pos])) uc).1]
          unfold stieltjesEff
          have hspec_real : ∫ lam, (x : ℂ) / ((x : ℂ) + (lam : ℂ)) ∂(S.modeMeas uc) =
              ((∫ lam, x / (x + lam) ∂(S.modeMeas uc) : ℝ) : ℂ) := by
            have hcongr : ∀ lam : ℝ, (x : ℂ) / ((x : ℂ) + (lam : ℂ)) = ((x / (x + lam) : ℝ) : ℂ) := by
              intro lam; push_cast; rfl
            simp_rw [hcongr]
            exact Complex.ofRealCLM.integral_comp_comm (by
              haveI : IsFiniteMeasure (S.modeMeas uc) := S.hspec_finite (S.B uc)
              refine (integrable_const 1).mono'
                ((measurable_const.div (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
              filter_upwards [law5_ae_ge (S.hspec_supp (S.B uc))] with lam hlam_le
              have hlp : 0 < lam := lt_of_lt_of_le S.hlam_pos hlam_le
              have hsum_pos : 0 < x + lam := by linarith
              rw [Real.norm_eq_abs]
              change |x / (x + lam)| ≤ 1
              rw [abs_of_nonneg (div_nonneg hx hsum_pos.le)]
              exact div_le_one_of_le₀ (by linarith) hsum_pos.le)
          rw [hspec_real, ← Complex.ofReal_add]
          have hnn : 0 ≤ ∫ lam, x / (x + lam) ∂(S.modeMeas uc) :=
            integral_nonneg_of_ae ((law5_ae_ge (S.hspec_supp (S.B uc))).mono fun lam hlam_le => by
              have hlp : 0 < lam := lt_of_lt_of_le S.hlam_pos hlam_le; positivity)
          exact_mod_cast (by linarith : 0 < (inner ℂ uc (S.K0plus uc)).re + ∫ lam, x / (x + lam) ∂(S.modeMeas uc))
      exact hdet_pos (S.KeffMat u (x : ℂ)) hx_pd
    have hLD_R_eq : L_D (R : ℂ) = Complex.log (D (R : ℂ)) := by
      have hφ_im0 : ∀ x ∈ Set.Icc (0 : ℝ) R, (L_D (x : ℂ)).im = 0 := by
        refine law5_discrete_two_pi_zero hR_pos.le ?_ ?_ (Set.left_mem_Icc.mpr hR_pos.le) (by simp [L_D])
        · exact Complex.continuous_im.comp_continuousOn
            (hLD_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun x hx => by change -δ < (x : ℂ).re; simp; linarith [hx.1]))
        · intro x hx
          have hexp := hLD_exp (x : ℂ) (by simp; linarith [hx.1])
          have hDx := hD_real_pos x hx.1
          have hsplit : Complex.exp (L_D (x : ℂ)) =
              ((Real.exp (L_D (x : ℂ)).re : ℝ) : ℂ) * Complex.exp (Complex.I * ((L_D (x : ℂ)).im : ℂ)) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; apply Complex.ext <;> simp
          have hnorm := congr_arg norm hexp
          rw [Complex.norm_exp, hDx.2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDx.1] at hnorm
          rw [hsplit, hnorm, hDx.2] at hexp
          have hne : ((D (x : ℂ)).re : ℂ) ≠ 0 := by exact_mod_cast hDx.1.ne'
          exact mul_left_cancel₀ hne (by simpa using hexp)
      have himR := hφ_im0 R (Set.right_mem_Icc.mpr hR_pos.le)
      have hDR := hD_real_pos R hR_pos.le
      have hexpR := hLD_exp (R : ℂ) (by simp; linarith)
      have hreR : (L_D (R : ℂ)).re = Real.log (D (R : ℂ)).re := by
        have hn := congr_arg norm hexpR
        rw [Complex.norm_exp, hDR.2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDR.1] at hn
        rw [← hn, Real.log_exp]
      rw [hDR.2, ← Complex.ofReal_log hDR.1.le]
      apply Complex.ext <;> simp [hreR, himR]
    -- Along the arc θ ∈ [-π/2, π/2], D(R e^{iθ}) lies in {Re z > 0} so Complex.log(D(R e^{iθ})) is continuous and equals L_D(R e^{iθ})
    have hD_arc_re_pos : ∀ φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        0 < (D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re := by
      intro φ hφ
      have hb := lt_of_lt_of_le (hR1 R φ hR hφ) (min_le_right _ _)
      have hre := le_trans (Complex.abs_re_le_norm _) hb.le
      rw [Complex.sub_re, hKad_det.2, Complex.ofReal_re] at hre
      linarith [(abs_le.mp hre).1]
    have hLD_arc_eq : L_D ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.log (D ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      set ψ : ℝ → ℝ := fun φ =>
        (L_D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) -
          Complex.log (D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))).im
      have hpi_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hψ_cont : ContinuousOn ψ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
        have harc_cont : Continuous (fun φ : ℝ => (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hdom_arc : ∀ φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
            -δ < ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re := by
          intro φ hφ; rw [law5_exp_I_mul_re]
          have : 0 ≤ R * Real.cos φ := mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hφ); linarith
        have h1 : ContinuousOn (fun φ : ℝ => L_D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
            (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
          hLD_holo.continuousOn.comp harc_cont.continuousOn hdom_arc
        have h2 : ContinuousOn (fun φ : ℝ => Complex.log (D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))))
            (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
          intro φ hφ
          have hD_c : ContinuousWithinAt (fun φ : ℝ => D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
              (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) φ :=
            (hD_holo.continuousOn.comp harc_cont.continuousOn hdom_arc) φ hφ
          exact ContinuousAt.comp_continuousWithinAt
            (f := fun φ : ℝ => D ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
            (g := Complex.log)
            (Complex.differentiableAt_log (Or.inl (hD_arc_re_pos φ hφ))).continuousAt hD_c
        exact Complex.continuous_im.comp_continuousOn (h1.sub h2)
      have hψ_exp : ∀ φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          Complex.exp (Complex.I * (ψ φ : ℂ)) = 1 := by
        intro φ hφ
        set s : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
        have hs_dom : -δ < s.re := by
          dsimp only [s]; rw [law5_exp_I_mul_re]
          have : 0 ≤ R * Real.cos φ := mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hφ); linarith
        have hD_ne_s : D s ≠ 0 := hD_ne s hs_dom
        have hexp_diff : Complex.exp (L_D s - Complex.log (D s)) = 1 := by
          rw [Complex.exp_sub, hLD_exp s hs_dom, Complex.exp_log hD_ne_s, div_self hD_ne_s]
        have hre_zero : (L_D s - Complex.log (D s)).re = 0 := by
          have hn := congr_arg norm hexp_diff
          rw [Complex.norm_exp, norm_one] at hn
          exact Real.exp_injective (by simpa [Real.exp_zero] using hn)
        have heq_im : L_D s - Complex.log (D s) = Complex.I * (ψ φ : ℂ) := by
          apply Complex.ext <;> simp [ψ, s, hre_zero]
        rw [← heq_im, hexp_diff]
      have hψ0 : ψ 0 = 0 := by simp [ψ, hLD_R_eq]
      have hψθ := law5_discrete_two_pi_zero hpi_le hψ_cont hψ_exp h0_mem hψ0 θ hθ
      set s : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hs_dom : -δ < s.re := by
        dsimp only [s]; rw [law5_exp_I_mul_re]
        have : 0 ≤ R * Real.cos θ := mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hθ); linarith
      have hexp_diff : Complex.exp (L_D s - Complex.log (D s)) = 1 := by
        rw [Complex.exp_sub, hLD_exp s hs_dom, Complex.exp_log (hD_ne s hs_dom), div_self (hD_ne s hs_dom)]
      have hre_zero : (L_D s - Complex.log (D s)).re = 0 := by
        have hn := congr_arg norm hexp_diff
        rw [Complex.norm_exp, norm_one] at hn
        exact Real.exp_injective (by simpa [Real.exp_zero] using hn)
      exact sub_eq_zero.mp (Complex.ext hre_zero hψθ)
    rw [hLD_arc_eq]
    have hlog_ad : ((Real.log (S.KadMat u).det.re : ℝ) : ℂ) = Complex.log (S.KadMat u).det := by
      conv_rhs => rw [hKad_det.2]
      exact Complex.ofReal_log hKad_det.1.le
    rw [hlog_ad]
    have hdist_D : dist (D ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (S.KadMat u).det < η1 := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (hR1 R θ hR hθ) (min_le_left _ _)
    simpa [dist_eq_norm] using hη1 hdist_D
  have hLD_nn : ∀ ω : ℝ, 0 < ω → 0 ≤ (L_D (Complex.I * (ω : ℂ))).im := by
    intro ω hω
    rw [hLD_im_eq ω hω]
    unfold trArctan
    exact Finset.sum_nonneg fun i _ => Real.arctan_nonneg.mpr ((hQ_psd ω hω).eigenvalues_nonneg i)
  have hmain := rhp_contour_sum_rule L_D δ (Real.log (S.K0Mat u).det.re) (Real.log (S.KadMat u).det.re)
    hδ_pos hLD_holo hLD_conj hLD_nn hLD_lim0 hLD_limInf
  have hcongr : Set.EqOn (fun ω : ℝ => (L_D (Complex.I * (ω : ℂ))).im / ω)
      (fun ω : ℝ => if h : 0 < ω then trArctan (Q ω) (hQ_herm ω h) / ω else 0) (Set.Ioi 0) := by
    intro ω hω
    have hω' : 0 < ω := hω
    simp only [hω', ↓reduceDIte, hLD_im_eq ω hω']
  refine ⟨hmain.1.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, hmain.2,
    Real.log_div hKad_det.1.ne' hK0_det.1.ne']

/-! ### Part 1c: Multi-Channel Levin Coherence and Broadband Cancellation Iff -/

/-- **Theorem 7.1(1c) Multi-Channel Levin Cross-Spectral Matrix Variance, Coherence, and
Broadband Cancellation Iff (unconditional):** -/
theorem thm_law5_part1c_coherence_cancel {Vu H : Type*}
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
        HMat j₁ j₁ * HMat j₂ j₂ - HMat j₁ j₂ ^ 2 = 0) := by
  dsimp only
  set JMat : ℂ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    Matrix.of fun j k => inner ℂ (f j) (u_of k s)
  set Ypp : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ω =>
    (Complex.I / 2) • (JMat (Complex.I * ω) - (JMat (Complex.I * ω)).conjTranspose)
  set STE : ℝ → Matrix (Fin N) (Fin N) ℂ := fun f_hz =>
    (((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) : ℝ) : ℂ) • Ypp (2 * Real.pi * f_hz)
  set HMat : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun j k => (inner ℂ (f j) (u_of k 0)).re - (inner ℂ (f j) (u_ad k)).re
  have hdom0 : (0 : ℂ).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (0 : ℂ).re := by
    right; simp only [Complex.zero_re]
    exact neg_lt_zero.mpr (by have := S.hlam_pos; have := S.hΔ_nonneg; positivity)
  -- Reciprocity: JMat s j k = JMat s k j on the domain
  have hrecip : ∀ j k s, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
      inner ℂ (f j) (u_of k s) = inner ℂ (f k) (u_of j s) := by
    intro j k s hs
    have hst : (star s).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (star s).re := by
      rcases hs with h | h
      · left; simpa [Complex.star_def] using h
      · right; simpa [Complex.star_def] using h
    calc inner ℂ (f j) (u_of k s)
        = inner ℂ (S.Leff (star s) (u_of j (star s))) (u_of k s) := by rw [hu_sol j (star s) hst]
      _ = inner ℂ (u_of j (star s)) (S.Leff s (u_of k s)) := by
          rw [← law5_Leff_adj, ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℂ (u_of j (star s)) (f k) := by rw [hu_sol k s hs]
      _ = star (inner ℂ (f k) (u_of j (star s))) := by rw [← inner_conj_symm]; rfl
      _ = inner ℂ (f k) (u_of j s) := by rw [hreal_symm k j s hs, star_star]
  -- Ypp(ω) j k = (-(inner ℂ (f j) (u_of k (I*ω))).im : ℂ) is purely real & symmetric
  have hYpp_real : ∀ ω > 0, ∀ j k : Fin N,
      Ypp ω j k = ((-(inner ℂ (f j) (u_of k (Complex.I * (ω : ℂ)))).im : ℝ) : ℂ) := by
    intro ω hω j k
    have hs : (Complex.I * (ω : ℂ)).im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < (Complex.I * (ω : ℂ)).re :=
      Or.inl (by simp [hω.ne'])
    simp only [Ypp, JMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, smul_eq_mul, hrecip k j _ hs]
    set z := inner ℂ (f j) (u_of k (Complex.I * (ω : ℂ)))
    apply Complex.ext <;> simp [Complex.star_def] <;> ring
  -- Helper: real linear combination fc = ∑ j, (c j : ℂ) • f j
  have hcomb_var : ∀ c : Fin N → ℝ,
      let fc := ∑ j : Fin N, (c j : ℂ) • f j
      let uc : ℂ → Vu := fun s => ∑ j : Fin N, (c j : ℂ) • u_of j s
      let uadc : Vu := ∑ j : Fin N, (c j : ℂ) • u_ad j
      let S_c : ℝ → ℝ := fun f_hz =>
        (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
          (-(inner ℂ fc (uc (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im)
      (∀ f_hz > 0, 0 ≤ S_c f_hz) ∧
      IntegrableOn S_c (Set.Ioi 0) ∧
      ∫ f_hz in Set.Ioi (0 : ℝ), S_c f_hz =
        (kB * T₀ / F₀ ^ 2) * ((inner ℂ fc (uc 0)).re - (inner ℂ fc uadc).re) := by
    intro c
    dsimp only
    set fc := ∑ j : Fin N, (c j : ℂ) • f j
    set uc : ℂ → Vu := fun s => ∑ j : Fin N, (c j : ℂ) • u_of j s
    set uadc : Vu := ∑ j : Fin N, (c j : ℂ) • u_ad j
    set S_c : ℝ → ℝ := fun f_hz =>
      (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
        (-(inner ℂ fc (uc (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im)
    have huc_sol : ∀ s, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) → S.Leff s (uc s) = fc := by
      intro s hs; simp only [uc, fc, map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ => by rw [hu_sol j s hs]
    have huadc_sol : S.Kad uadc = fc := by
      simp only [uadc, fc, map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ => by rw [hu_ad j]
    have hsym_c : ∀ s, (s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) →
        inner ℂ fc (uc (star s)) = star (inner ℂ fc (uc s)) := by
      intro s hs
      dsimp only [fc, uc]
      rw [sum_inner, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.star_def, map_sum, map_mul,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.star_def, hreal_symm j k s hs]
    by_cases hfc : fc = 0
    · have hSc0 : ∀ f_hz > 0, S_c f_hz = 0 := by
        intro f_hz hf_hz
        simp only [S_c, hfc, inner_zero_left, Complex.zero_im, neg_zero, mul_zero]
      refine ⟨fun f_hz hf_hz => by simpa [S_c, uc] using (hSc0 f_hz hf_hz).ge, ?_, ?_⟩
      · exact (integrableOn_zero).congr_fun (fun f_hz hf_hz => (hSc0 f_hz hf_hz).symm) measurableSet_Ioi
      · rw [setIntegral_congr_fun measurableSet_Ioi (fun f_hz hf_hz => hSc0 f_hz hf_hz)]
        simp [hfc]
    · have hlaw1 := thm_law1_part2b_compliance_and_variance S fc hfc uc huc_sol uadc huadc_sol
        hsym_c kB T₀ F₀ hkB hT₀ hF₀
      refine ⟨?_, hlaw1.2.2.2.1, hlaw1.2.2.2.2⟩
      intro f_hz hf_hz
      have hω : 0 < 2 * Real.pi * f_hz := by positivity
      have hδ := (hlaw1.2.1 (2 * Real.pi * f_hz) hω).1
      -- Since arg(J(iω)) ≤ 0 and arg ∈ (-π, π], sin(arg) ≤ 0 hence Im(J(iω)) ≤ 0
      have hJ_im : (inner ℂ fc (uc (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im ≤ 0 := by
        set z : ℂ := inner ℂ fc (uc (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))
        by_cases hz : z = 0
        · simp [hz]
        · have harg : z.arg ≤ 0 := by dsimp only [z] at hδ ⊢; linarith
          have hsin : Real.sin z.arg ≤ 0 :=
            Real.sin_nonpos_of_nonpos_of_neg_pi_le harg (Complex.neg_pi_lt_arg z).le
          have him_eq : z.im = ‖z‖ * Real.sin z.arg := by
            rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
          rw [him_eq]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hsin
      exact mul_nonneg (by positivity) (by linarith)
  -- Express quadratic forms of STE and HMat in terms of c : Fin N → ℝ
  have hSTE_quad : ∀ f_hz > 0, ∀ c : Fin N → ℝ,
      ∑ j : Fin N, ∑ k : Fin N, (c j : ℝ) * (STE f_hz j k).re * (c k : ℝ) =
        (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
          (-(inner ℂ (∑ j, (c j : ℂ) • f j) (∑ k, (c k : ℂ) • u_of k (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) := by
    intro f_hz hf_hz c
    have h2π : 0 < 2 * Real.pi * f_hz := by positivity
    have hre_STE : ∀ j k, (STE f_hz j k).re =
        (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) * (-(inner ℂ (f j) (u_of k (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) := by
      intro j k
      simp only [STE, Matrix.smul_apply, smul_eq_mul, hYpp_real _ h2π j k, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    simp_rw [hre_STE]
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.im_sum,
      Complex.mul_im, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hHMat_quad : ∀ c : Fin N → ℝ,
      ∑ j : Fin N, ∑ k : Fin N, c j * HMat j k * c k =
        (inner ℂ (∑ j, (c j : ℂ) • f j) (∑ k, (c k : ℂ) • u_of k 0)).re -
          (inner ℂ (∑ j, (c j : ℂ) • f j) (∑ k, (c k : ℂ) • u_ad k)).re := by
    intro c
    rw [sum_inner, sum_inner]
    simp only [HMat, Matrix.of_apply, inner_sum, inner_smul_left, inner_smul_right,
      Complex.re_sum, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  -- 1. Entrywise variance conservation via real polarization
  have hpart1 : ∀ j k : Fin N,
      IntegrableOn (fun f_hz : ℝ => STE f_hz j k) (Set.Ioi 0) ∧
      ∫ f_hz in Set.Ioi (0 : ℝ), STE f_hz j k =
        (((kB * T₀ / F₀ ^ 2) * HMat j k : ℝ) : ℂ) := by
    intro j k
    set cp : Fin N → ℝ := Pi.single j 1 + Pi.single k 1
    set cm : Fin N → ℝ := Pi.single j 1 - Pi.single k 1
    have hp := hcomb_var cp
    have hm := hcomb_var cm
    have hpol_STE : ∀ f_hz > 0, (STE f_hz j k) =
        (((1 / 4 : ℝ) *
          ((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cp a : ℂ) • f a) (∑ b, (cp b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) -
           (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cm a : ℂ) • f a) (∑ b, (cm b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im)) : ℝ) : ℂ) := by
      intro f_hz hf_hz
      have h2π : 0 < 2 * Real.pi * f_hz := by positivity
      have hSTEjk : STE f_hz j k = ((STE f_hz j k).re : ℂ) := by
        simp only [STE, Matrix.smul_apply, smul_eq_mul, hYpp_real _ h2π j k, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hSTEjk]
      congr 1
      rw [← hSTE_quad f_hz hf_hz cp, ← hSTE_quad f_hz hf_hz cm]
      have hsym_STE : (STE f_hz k j).re = (STE f_hz j k).re := by
        have hdom_i : (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)).im ≠ 0 ∨
            -(S.lamPlus / (1 + S.Δ_mat)) < (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)).re :=
          Or.inl (by simp [h2π.ne'])
        simp only [STE, Matrix.smul_apply, smul_eq_mul, hYpp_real _ h2π k j, hYpp_real _ h2π j k,
          hrecip k j (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)) hdom_i]
      simp only [cp, cm, Pi.add_apply, Pi.sub_apply]
      simp only [add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym_STE]
      ring
    have hint_r : IntegrableOn (fun f_hz : ℝ =>
        (1 / 4 : ℝ) *
          ((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cp a : ℂ) • f a) (∑ b, (cp b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) -
           (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cm a : ℂ) • f a) (∑ b, (cm b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im))) (Set.Ioi 0) :=
      (hp.2.1.sub hm.2.1).const_mul (1 / 4 : ℝ)
    have hint_c : IntegrableOn (fun f_hz : ℝ =>
        (((1 / 4 : ℝ) *
          ((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cp a : ℂ) • f a) (∑ b, (cp b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) -
           (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cm a : ℂ) • f a) (∑ b, (cm b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im)) : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hint_r
    refine ⟨hint_c.congr_fun (fun f_hz hf_hz => (hpol_STE f_hz hf_hz).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hpol_STE]
    have hcomm : ∫ f_hz in Set.Ioi (0 : ℝ),
        (((1 / 4 : ℝ) *
          ((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cp a : ℂ) • f a) (∑ b, (cp b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) -
           (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
            (-(inner ℂ (∑ a, (cm a : ℂ) • f a) (∑ b, (cm b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im)) : ℝ) : ℂ) =
        ((∫ f_hz in Set.Ioi (0 : ℝ),
          (1 / 4 : ℝ) *
            ((2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
              (-(inner ℂ (∑ a, (cp a : ℂ) • f a) (∑ b, (cp b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im) -
             (2 * kB * T₀ / (Real.pi * F₀ ^ 2 * f_hz)) *
              (-(inner ℂ (∑ a, (cm a : ℂ) • f a) (∑ b, (cm b : ℂ) • u_of b (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)))).im)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hcomm]
    congr 1
    rw [integral_const_mul, integral_sub hp.2.1 hm.2.1, hp.2.2, hm.2.2,
      ← hHMat_quad cp, ← hHMat_quad cm]
    have hsym_H : HMat k j = HMat j k := by
      simp only [HMat, Matrix.of_apply, hrecip k j 0 hdom0]
      congr 1
      have had : inner ℂ (f k) (u_ad j) = star (inner ℂ (f j) (u_ad k)) := by
        rw [← hu_ad k, law5_Kad_sa, hu_ad j, ← inner_conj_symm]; rfl
      rw [had]; exact Complex.conj_re _
    simp only [cp, cm, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hsym_H]
    ring
  -- 2. Coherence bound ‖STE f_hz j k‖² ≤ (STE f_hz j j).re * (STE f_hz k k).re
  have hpart2 : ∀ f_hz > 0, ∀ j k : Fin N,
      ‖STE f_hz j k‖ ^ 2 ≤ (STE f_hz j j).re * (STE f_hz k k).re := by
    intro f_hz hf_hz j k
    have h2π : 0 < 2 * Real.pi * f_hz := by positivity
    have hreal_jk : STE f_hz j k = ((STE f_hz j k).re : ℂ) := by
      simp only [STE, Matrix.smul_apply, smul_eq_mul, hYpp_real _ h2π j k, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [hreal_jk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsym_STE : (STE f_hz k j).re = (STE f_hz j k).re := by
      have hdom_i : (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)).im ≠ 0 ∨
          -(S.lamPlus / (1 + S.Δ_mat)) < (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)).re :=
        Or.inl (by simp [h2π.ne'])
      simp only [STE, Matrix.smul_apply, smul_eq_mul, hYpp_real _ h2π k j, hYpp_real _ h2π j k,
        hrecip k j (Complex.I * ((2 * Real.pi * f_hz : ℝ) : ℂ)) hdom_i]
    have hquad2 : ∀ (x y : ℝ),
        0 ≤ x ^ 2 * (STE f_hz j j).re + 2 * x * y * (STE f_hz j k).re + y ^ 2 * (STE f_hz k k).re := by
      intro x y
      set c : Fin N → ℝ := x • Pi.single j 1 + y • Pi.single k 1
      have hnn := (hcomb_var c).1 f_hz hf_hz
      dsimp only at hnn
      rw [← hSTE_quad f_hz hf_hz c] at hnn
      have hexp : ∑ a : Fin N, ∑ b : Fin N, c a * (STE f_hz a b).re * c b =
          x ^ 2 * (STE f_hz j j).re + 2 * x * y * (STE f_hz j k).re + y ^ 2 * (STE f_hz k k).re := by
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          add_mul, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hsym_STE]
        ring
      linarith
    have ha_nn : 0 ≤ (STE f_hz j j).re := by simpa using hquad2 1 0
    have hb_nn : 0 ≤ (STE f_hz k k).re := by simpa using hquad2 0 1
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have : ∀ t : ℝ, 0 ≤ 2 * t * (STE f_hz j k).re + (STE f_hz k k).re := by
        intro t; simpa [← ha0] using hquad2 t 1
      have hjk0 : (STE f_hz j k).re = 0 := by
        by_contra hne
        have h1 := this (-((STE f_hz k k).re + 1) / (2 * (STE f_hz j k).re))
        have : 2 * (-((STE f_hz k k).re + 1) / (2 * (STE f_hz j k).re)) * (STE f_hz j k).re +
            (STE f_hz k k).re = -1 := by field_simp [hne]; ring
        linarith
      rw [hjk0, ← ha0]; norm_num
    · have hmin := hquad2 (-(STE f_hz j k).re) (STE f_hz j j).re
      have hfac : (-(STE f_hz j k).re) ^ 2 * (STE f_hz j j).re +
          2 * (-(STE f_hz j k).re) * (STE f_hz j j).re * (STE f_hz j k).re +
          (STE f_hz j j).re ^ 2 * (STE f_hz k k).re =
          (STE f_hz j j).re * ((STE f_hz j j).re * (STE f_hz k k).re - (STE f_hz j k).re ^ 2) := by
        ring
      rw [hfac] at hmin
      nlinarith
  -- 3. HMat PSD, ker/det iff, and (I - P0) B u_c(0) = 0 iff
  have hHMat_symm : HMat.IsSymm := by
    ext j k
    simp only [Matrix.transpose_apply, HMat, Matrix.of_apply, hrecip k j 0 hdom0]
    congr 1
    have had : inner ℂ (f k) (u_ad j) = star (inner ℂ (f j) (u_ad k)) := by
      rw [← hu_ad k, law5_Kad_sa, hu_ad j, ← inner_conj_symm]; rfl
    rw [had]; exact Complex.conj_re _
  have hHMat_energy : ∀ c : Fin N → ℝ,
      let u0c := ∑ j : Fin N, (c j : ℂ) • u_of j 0
      let uadc := ∑ j : Fin N, (c j : ℂ) • u_ad j
      ∑ j : Fin N, ∑ k : Fin N, c j * HMat j k * c k =
        (inner ℂ (u0c - uadc) (S.K0plus (u0c - uadc))).re + ‖S.B uadc - S.P0 (S.B uadc)‖ ^ 2 := by
    intro c
    dsimp only
    set fc := ∑ j : Fin N, (c j : ℂ) • f j
    set u0c := ∑ j : Fin N, (c j : ℂ) • u_of j 0
    set uadc := ∑ j : Fin N, (c j : ℂ) • u_ad j
    rw [hHMat_quad c]
    have hK0_u0c : S.K0plus u0c = fc := by
      have h1 : S.Leff 0 u0c = fc := by
        simp only [u0c, fc, map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ => by rw [hu_sol j 0 hdom0]
      unfold CoupledThermoelasticSystem.Leff at h1; simpa using h1
    have hKad_uadc : S.Kad uadc = fc := by
      simp only [uadc, fc, map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ => by rw [hu_ad j]
    have hstep : inner ℂ fc u0c - inner ℂ fc uadc =
        inner ℂ (u0c - uadc) (S.K0plus (u0c - uadc)) + inner ℂ uadc (S.K0plus (u0c - uadc)) := by
      rw [← inner_sub_right, ← hK0_u0c, law5_K0_sa]
      calc inner ℂ u0c (S.K0plus (u0c - uadc))
          = inner ℂ ((u0c - uadc) + uadc) (S.K0plus (u0c - uadc)) := by congr 1; abel
        _ = inner ℂ (u0c - uadc) (S.K0plus (u0c - uadc)) + inner ℂ uadc (S.K0plus (u0c - uadc)) :=
            inner_add_left _ _ _
    have hstep2 : S.K0plus (u0c - uadc) = S.B.adjoint (S.B uadc - S.P0 (S.B uadc)) := by
      rw [map_sub, hK0_u0c, ← hKad_uadc]
      unfold CoupledThermoelasticSystem.Kad CoupledThermoelasticSystem.K0plus
      simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hstep3 : inner ℂ uadc (S.K0plus (u0c - uadc)) =
        ((‖S.B uadc - S.P0 (S.B uadc)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hstep2, ContinuousLinearMap.adjoint_inner_right]
      have hzero : inner ℂ (S.P0 (S.B uadc)) (S.B uadc - S.P0 (S.B uadc)) = 0 := by
        rw [S.hP0_sa, map_sub, S.hP0_idem, sub_self, inner_zero_right]
      have horth : inner ℂ (S.B uadc) (S.B uadc - S.P0 (S.B uadc)) =
          inner ℂ (S.B uadc - S.P0 (S.B uadc)) (S.B uadc - S.P0 (S.B uadc)) := by
        rw [inner_sub_left, hzero, sub_zero]
      rw [horth, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    have hre := congr_arg Complex.re hstep
    rw [Complex.sub_re, hstep3, Complex.add_re, Complex.ofReal_re] at hre
    exact hre
  have hK0_coerc : ∀ v : Vu, S.c0 * ‖v‖ ^ 2 ≤ (inner ℂ v (S.K0plus v)).re := by
    intro v
    unfold CoupledThermoelasticSystem.K0plus
    simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply,
      inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right]
    have hP0_nn : 0 ≤ (inner ℂ (S.B v) (S.P0 (S.B v))).re := by
      have h1 : inner ℂ (S.B v) (S.P0 (S.B v)) = inner ℂ (S.P0 (S.B v)) (S.P0 (S.B v)) := by
        calc inner ℂ (S.B v) (S.P0 (S.B v))
            = inner ℂ (S.B v) (S.P0 (S.P0 (S.B v))) := by rw [S.hP0_idem]
          _ = inner ℂ (S.P0 (S.B v)) (S.P0 (S.B v)) := by rw [S.hP0_sa]
      rw [h1, inner_self_eq_norm_sq_to_K]; norm_cast; exact sq_nonneg _
    linarith [S.hK_coerc v]
  have hHMat_nn : ∀ c : Fin N → ℝ, 0 ≤ ∑ j : Fin N, ∑ k : Fin N, c j * HMat j k * c k := by
    intro c
    rw [hHMat_energy c]
    exact add_nonneg (le_trans (mul_nonneg S.hc0_pos.le (sq_nonneg _)) (hK0_coerc _)) (sq_nonneg _)
  have hHMat_psd : HMat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hherm : HMat.IsHermitian := by
      ext j k
      simp only [Matrix.conjTranspose_apply, star_trivial]
      exact congr_fun (congr_fun hHMat_symm j) k
    refine ⟨hherm, fun c => ?_⟩
    have heq : star c ⬝ᵥ HMat.mulVec c = ∑ j : Fin N, ∑ k : Fin N, c j * HMat j k * c k := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [heq]; exact hHMat_nn c
  have hHMat_det_iff :
      (∃ c : Fin N → ℝ, c ≠ 0 ∧ ∑ j, ∑ k, c j * HMat j k * c k = 0) ↔ HMat.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨c, hc_ne, hc0⟩
      refine ⟨c, hc_ne, ?_⟩
      ext i
      -- For every v : Fin N → ℝ and t : ℝ, 0 ≤ (c + t • v)ᵀ H (c + t • v) = 2 t (vᵀ H c) + t² (vᵀ H v)
      have hv : ∀ v : Fin N → ℝ, v ⬝ᵥ HMat.mulVec c = 0 := by
        intro v
        have hpoly : ∀ t : ℝ, 0 ≤ 2 * t * (v ⬝ᵥ HMat.mulVec c) + t ^ 2 * (v ⬝ᵥ HMat.mulVec v) := by
          intro t
          have hnn := hHMat_nn (c + t • v)
          have h1 : ∑ j, ∑ k, (c + t • v) j * HMat j k * (c + t • v) k =
              (∑ j, ∑ k, c j * HMat j k * c k) + 2 * t * (v ⬝ᵥ HMat.mulVec c) +
                t ^ 2 * (v ⬝ᵥ HMat.mulVec v) := by
            have hsym_vc : ∑ j, ∑ k, c j * HMat j k * v k = ∑ j, ∑ k, v j * HMat j k * c k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
              have hjk := congr_fun (congr_fun hHMat_symm j) k
              simp only [Matrix.transpose_apply] at hjk
              rw [hjk]; ring
            have hvc : v ⬝ᵥ HMat.mulVec c = ∑ j, ∑ k, v j * HMat j k * c k := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
            have hvv : v ⬝ᵥ HMat.mulVec v = ∑ j, ∑ k, v j * HMat j k * v k := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
            have hexp : ∀ j k, (c + t • v) j * HMat j k * (c + t • v) k =
                c j * HMat j k * c k + t * (c j * HMat j k * v k) + t * (v j * HMat j k * c k) +
                  t ^ 2 * (v j * HMat j k * v k) := fun j k => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsym_vc, hvc, hvv]
            ring
          rw [h1, hc0, zero_add] at hnn
          exact hnn
        by_contra hne
        set a := v ⬝ᵥ HMat.mulVec c
        set b := v ⬝ᵥ HMat.mulVec v
        have h1 := hpoly (-(a / (|b| + 1)))
        have hb_le : b ≤ |b| + 1 := by linarith [le_abs_self b]
        have hdenom : 0 < |b| + 1 := by positivity
        have hneg : 2 * (-(a / (|b| + 1))) * a + (-(a / (|b| + 1))) ^ 2 * b < 0 := by
          have h1' : 2 * (-(a / (|b| + 1))) * a + (-(a / (|b| + 1))) ^ 2 * (|b| + 1) =
              -(a ^ 2 / (|b| + 1)) := by field_simp [hdenom.ne']; ring
          have h2' : (-(a / (|b| + 1))) ^ 2 * b ≤ (-(a / (|b| + 1))) ^ 2 * (|b| + 1) :=
            mul_le_mul_of_nonneg_left hb_le (sq_nonneg _)
          have ha2 : 0 < a ^ 2 / (|b| + 1) := div_pos (sq_pos_of_ne_zero hne) hdenom
          linarith
        linarith
      simpa [dotProduct, Pi.single_apply] using hv (Pi.single i 1)
    · rintro ⟨c, hc_ne, hc0⟩
      refine ⟨c, hc_ne, ?_⟩
      have heq : ∑ j, ∑ k, c j * HMat j k * c k = c ⬝ᵥ HMat.mulVec c := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [heq, hc0, dotProduct_zero]
  have hHMat_cancel_iff :
      (∃ c : Fin N → ℝ, c ≠ 0 ∧ ∑ j, ∑ k, c j * HMat j k * c k = 0) ↔
        ∃ c : Fin N → ℝ, c ≠ 0 ∧
          S.B (∑ j, (c j : ℂ) • u_of j 0) - S.P0 (S.B (∑ j, (c j : ℂ) • u_of j 0)) = 0 := by
    constructor
    · rintro ⟨c, hc_ne, hc0⟩
      refine ⟨c, hc_ne, ?_⟩
      rw [hHMat_energy c] at hc0
      set u0c := ∑ j : Fin N, (c j : ℂ) • u_of j 0
      set uadc := ∑ j : Fin N, (c j : ℂ) • u_ad j
      have h1 : 0 ≤ (inner ℂ (u0c - uadc) (S.K0plus (u0c - uadc))).re :=
        le_trans (mul_nonneg S.hc0_pos.le (sq_nonneg _)) (hK0_coerc _)
      have h2 : 0 ≤ ‖S.B uadc - S.P0 (S.B uadc)‖ ^ 2 := sq_nonneg _
      have hnorm0 : ‖u0c - uadc‖ ^ 2 = 0 := by
        have hcoerc := hK0_coerc (u0c - uadc)
        nlinarith [S.hc0_pos, sq_nonneg ‖u0c - uadc‖]
      have hu_eq : u0c = uadc := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      rw [hu_eq]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    · rintro ⟨c, hc_ne, hker⟩
      refine ⟨c, hc_ne, ?_⟩
      set u0c := ∑ j : Fin N, (c j : ℂ) • u_of j 0
      set uadc := ∑ j : Fin N, (c j : ℂ) • u_ad j
      set fc := ∑ j : Fin N, (c j : ℂ) • f j
      have hK0_u0c : S.K0plus u0c = fc := by
        have h1 : S.Leff 0 u0c = fc := by
          simp only [u0c, fc, map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ => by rw [hu_sol j 0 hdom0]
        unfold CoupledThermoelasticSystem.Leff at h1; simpa using h1
      have hKad_u0c : S.Kad u0c = fc := by
        have hdiff : S.Kad u0c - S.K0plus u0c = S.B.adjoint (S.B u0c - S.P0 (S.B u0c)) := by
          unfold CoupledThermoelasticSystem.Kad CoupledThermoelasticSystem.K0plus
          simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hker, map_zero, sub_eq_zero] at hdiff
        rw [hdiff, hK0_u0c]
      have hKad_uadc : S.Kad uadc = fc := by
        simp only [uadc, fc, map_sum, map_smul]; exact Finset.sum_congr rfl fun j _ => by rw [hu_ad j]
      have hu_eq : u0c = uadc := by
        have hdiff : S.Kad (u0c - uadc) = 0 := by rw [map_sub, hKad_u0c, hKad_uadc, sub_self]
        have hre : (inner ℂ (u0c - uadc) (S.Kad (u0c - uadc))).re = 0 := by rw [hdiff, inner_zero_right, Complex.zero_re]
        have hcoerc : S.c0 * ‖u0c - uadc‖ ^ 2 ≤ (inner ℂ (u0c - uadc) (S.Kad (u0c - uadc))).re := by
          unfold CoupledThermoelasticSystem.Kad
          simp only [law5_clm_add_eval, ContinuousLinearMap.comp_apply,
            inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right]
          have hB_nn : 0 ≤ (inner ℂ (S.B (u0c - uadc)) (S.B (u0c - uadc))).re := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast; exact sq_nonneg _
          linarith [S.hK_coerc (u0c - uadc)]
        have h0 : ‖u0c - uadc‖ ^ 2 = 0 := by nlinarith [S.hc0_pos, sq_nonneg ‖u0c - uadc‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have h_en : ∑ j : Fin N, ∑ k : Fin N, c j * HMat j k * c k =
          (inner ℂ (u0c - uadc) (S.K0plus (u0c - uadc))).re + ‖S.B uadc - S.P0 (S.B uadc)‖ ^ 2 :=
        hHMat_energy c
      rw [h_en, hu_eq, sub_self, map_zero, inner_zero_right, Complex.zero_re, zero_add,
        ← hu_eq, hker, norm_zero, zero_pow (by norm_num)]
  -- 4. Two-channel angle corollary
  have hpart4 : ∀ j₁ j₂ : Fin N,
      (∃ α ∈ Set.Ico (0 : ℝ) Real.pi,
        (Real.cos α) ^ 2 * HMat j₁ j₁ + 2 * Real.cos α * Real.sin α * HMat j₁ j₂ +
          (Real.sin α) ^ 2 * HMat j₂ j₂ = 0) ↔
        HMat j₁ j₁ * HMat j₂ j₂ - HMat j₁ j₂ ^ 2 = 0 := by
    intro j₁ j₂
    set a := HMat j₁ j₁
    set b := HMat j₁ j₂
    set d := HMat j₂ j₂
    have hsym12 : HMat j₂ j₁ = b := by
      have := congr_fun (congr_fun hHMat_symm j₁) j₂; simpa [Matrix.transpose_apply] using this
    have h2psd : ∀ x y : ℝ, 0 ≤ x ^ 2 * a + 2 * x * y * b + y ^ 2 * d := by
      intro x y
      set c : Fin N → ℝ := x • Pi.single j₁ 1 + y • Pi.single j₂ 1
      have hnn := hHMat_nn c
      have hexp : ∑ j, ∑ k, c j * HMat j k * c k = x ^ 2 * a + 2 * x * y * b + y ^ 2 * d := by
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, add_mul, mul_add,
          Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym12, a, b, d]
        ring
      linarith
    have ha_nn : 0 ≤ a := by simpa using h2psd 1 0
    have hd_nn : 0 ≤ d := by simpa using h2psd 0 1
    have hdet_nn : 0 ≤ a * d - b ^ 2 := by
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * b + d := fun t => by simpa [← ha0] using h2psd t 1
        have hb0 : b = 0 := by
          by_contra hne
          have h1 := hlin (-(d + 1) / (2 * b))
          have : 2 * (-(d + 1) / (2 * b)) * b + d = -1 := by field_simp [hne]; ring
          linarith
        rw [← ha0, hb0]; norm_num
      · have h1 := h2psd (-b) a
        have : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * d = a * (a * d - b ^ 2) := by ring
        rw [this] at h1; nlinarith
    constructor
    · rintro ⟨α, _, h0⟩
      -- If x² a + 2 x y b + y² d = 0 with (x, y) ≠ (0, 0), then a d - b² = 0
      set x := Real.cos α
      set y := Real.sin α
      have hxy : x ^ 2 + y ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · have hb0 : b = 0 := by nlinarith [hdet_nn, ha0]
        rw [← ha0, hb0]; norm_num
      · have hcomp : a * (x ^ 2 * a + 2 * x * y * b + y ^ 2 * d) =
            (a * x + b * y) ^ 2 + y ^ 2 * (a * d - b ^ 2) := by ring
        rw [h0, mul_zero] at hcomp
        have hy2_det : y ^ 2 * (a * d - b ^ 2) = 0 := by nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y, hdet_nn]
        rcases mul_eq_zero.mp hy2_det with hy0 | hdet0
        · have hy : y = 0 := sq_eq_zero_iff.mp hy0
          have hx : x ^ 2 = 1 := by nlinarith [hxy, hy]
          rw [hy, hx] at h0; simp at h0; linarith
        · exact hdet0
    · intro hdet0
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · refine ⟨0, ⟨le_rfl, Real.pi_pos⟩, ?_⟩
        simp [Real.cos_zero, Real.sin_zero, ← ha0]
      · -- Solve a cos α + b sin α = 0, i.e., (cos α, sin α) ∝ (-b, a)
        have hcomp : ∀ α : ℝ, a * ((Real.cos α) ^ 2 * a + 2 * Real.cos α * Real.sin α * b + (Real.sin α) ^ 2 * d) =
            (a * Real.cos α + b * Real.sin α) ^ 2 := by
          intro α; linear_combination (Real.sin α) ^ 2 * hdet0
        set θ : ℝ := Real.arctan (-a / b)
        by_cases hb0 : b = 0
        · have hd0 : d = 0 := by rw [hb0] at hdet0; nlinarith
          refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
          simp [Real.cos_pi_div_two, Real.sin_pi_div_two, hd0]
        · -- Pick α ∈ [0, π) with cos α / sin α = -b / a, i.e., tan α = -a / b
          set α : ℝ := if 0 ≤ θ then θ else θ + Real.pi
          have hθ_lo : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan _
          have hθ_hi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
          have hα_mem : α ∈ Set.Ico (0 : ℝ) Real.pi := by
            unfold α
            split_ifs with h
            · exact ⟨h, by linarith [Real.pi_pos]⟩
            · push Not at h; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have htan : Real.tan α = -a / b := by
            unfold α
            split_ifs with h
            · exact Real.tan_arctan _
            · rw [Real.tan_add_pi, Real.tan_arctan]
          have hsin_cos : Real.sin α = (-a / b) * Real.cos α := by
            have hcos_ne : Real.cos α ≠ 0 := by
              intro hc0
              have h1 := Real.tan_eq_sin_div_cos α
              rw [hc0, div_zero] at h1
              rw [h1] at htan
              have : -a / b ≠ 0 := div_ne_zero (by linarith) hb0
              exact this htan.symm
            rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
          refine ⟨α, hα_mem, ?_⟩
          have h0 : a * Real.cos α + b * Real.sin α = 0 := by
            rw [hsin_cos]; field_simp [hb0]; ring
          have hc := hcomp α
          rw [h0, zero_pow (by norm_num)] at hc
          exact (mul_eq_zero.mp hc).resolve_left ha_pos.ne'
  exact ⟨hpart1, hpart2, ⟨hHMat_psd, hHMat_det_iff, hHMat_cancel_iff⟩, hpart4⟩

/-! ### Part 2a & 2b–2c: Spectral-Gap and Isoperimetric Low-Frequency Ceilings -/

/-- **Theorem 7.1(2a) General Spectral-Gap Low-Frequency Ceiling (unconditional):** -/
theorem thm_law5_part2a_spectral_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 ω : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0) (hω : 0 < ω)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    lossTangent K0 μ ω ≤
      min (peakCeiling (relaxStrength K0 μ)) ((ω / lamPlus) * relaxStrength K0 μ) := by
  have hae : ∀ᵐ lam ∂μ, lamPlus ≤ lam := law5_ae_ge hsupp
  refine le_min ?_ ?_
  · exact (thm_law1_part1_ceiling μ lamPlus K0 (relaxStrength K0 μ) ω hlam hK0 hω hsupp le_rfl).2.1
  · unfold lossTangent relaxStrength
    have hK'_ge : K0 ≤ storageModulus K0 μ ω := by
      unfold storageModulus
      have hnn : 0 ≤ ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂μ := integral_nonneg fun lam => by positivity
      linarith
    have hloss_le : lossModulus μ ω ≤ (ω / lamPlus) * (μ Set.univ).toReal := by
      unfold lossModulus
      have hconst : (ω / lamPlus) * (μ Set.univ).toReal = ∫ _lam : ℝ, (ω / lamPlus) ∂μ := by
        rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [hconst]
      have hω_sq : 0 < ω ^ 2 := sq_pos_of_pos hω
      have hint : Integrable (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) μ := by
        refine (integrable_const (1 / 2 : ℝ)).mono'
          ((continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
            (fun lam => ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; have := sq_nonneg lam; linarith))).aestronglyMeasurable ?_
        filter_upwards with lam
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2),
          div_le_iff₀ (by positivity : 0 < ω ^ 2 + lam ^ 2), abs_mul]
        nlinarith [sq_nonneg (|ω| - |lam|), sq_abs ω, sq_abs lam]
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [hae] with lam hlam_le
      have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
      rw [div_le_div_iff₀ (by positivity) hlam]
      nlinarith [sq_nonneg ω, mul_pos hω hlp]
    have hloss_nn : 0 ≤ lossModulus μ ω := by
      unfold lossModulus
      exact integral_nonneg_of_ae (hae.mono fun lam hlam_le => by
        have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le; positivity)
    calc lossModulus μ ω / storageModulus K0 μ ω
        ≤ lossModulus μ ω / K0 := div_le_div_of_nonneg_left hloss_nn hK0 hK'_ge
      _ ≤ ((ω / lamPlus) * (μ Set.univ).toReal) / K0 := div_le_div_of_nonneg_right hloss_le hK0.le
      _ = (ω / lamPlus) * ((μ Set.univ).toReal / K0) := by ring

/-- **Theorem 7.1(2b–2c) Isoperimetric Ceilings (Payne–Weinberger & 3D Faber–Krahn),
Heterogeneous Rayleigh Replacement, and Low-Frequency Sharpness:** -/
theorem thm_law5_part2bc_isoperimetric :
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
        (nhdsWithin 0 (Set.Ioi 0)) (nhds lamPlus⁻¹)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Payne–Weinberger ceiling
    intro PW D_th lamPlus K0 ω μ _ hD hK0 hω hlam_ge hsupp
    have hPW_pos : 0 < payneWeinbergerBound D_th PW.d := by
      unfold payneWeinbergerBound; have := PW.hd_pos; have := Real.pi_pos; positivity
    have hPW_le : payneWeinbergerBound D_th PW.d ≤ lamPlus := by
      unfold payneWeinbergerBound
      have h1 : D_th * (Real.pi ^ 2 / PW.d ^ 2) ≤ D_th * PW.lam1N :=
        mul_le_mul_of_nonneg_left PW.hPW hD.le
      have h2 : Real.pi ^ 2 * D_th / PW.d ^ 2 = D_th * (Real.pi ^ 2 / PW.d ^ 2) := by ring
      linarith
    have hlam_pos : 0 < lamPlus := lt_of_lt_of_le hPW_pos hPW_le
    refine ⟨hPW_le, ?_⟩
    have hsg := (thm_law5_part2a_spectral_gap μ lamPlus K0 ω hlam_pos hK0 hω hsupp).trans (min_le_right _ _)
    have hΔ_nn : 0 ≤ relaxStrength K0 μ := div_nonneg ENNReal.toReal_nonneg hK0.le
    have hfrac : ω / lamPlus ≤ ω * PW.d ^ 2 / (Real.pi ^ 2 * D_th) := by
      have h1 : ω / lamPlus ≤ ω / payneWeinbergerBound D_th PW.d :=
        div_le_div_of_nonneg_left hω.le hPW_pos hPW_le
      refine le_trans h1 (le_of_eq ?_)
      unfold payneWeinbergerBound
      field_simp [PW.hd_pos.ne', Real.pi_ne_zero, hD.ne']
    exact le_trans hsg (mul_le_mul_of_nonneg_right hfrac hΔ_nn)
  · -- 2. 3D Faber–Krahn ceiling
    intro FK D_th lamPlus K0 ω μ _ hD hK0 hω hlam_ge hsupp
    have hFK_pos : 0 < faberKrahnBound D_th FK.vol := by
      unfold faberKrahnBound
      have := FK.hvol_pos; have := Real.pi_pos
      have hrp : 0 < (4 * Real.pi / (3 * FK.vol)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
      positivity
    have hFK_le : faberKrahnBound D_th FK.vol ≤ lamPlus := by
      unfold faberKrahnBound
      have h1 : D_th * (Real.pi ^ 2 * (4 * Real.pi / (3 * FK.vol)) ^ ((2 : ℝ) / 3)) ≤ D_th * FK.lam1D :=
        mul_le_mul_of_nonneg_left FK.hFK hD.le
      have h2 : Real.pi ^ 2 * D_th * (4 * Real.pi / (3 * FK.vol)) ^ ((2 : ℝ) / 3) =
          D_th * (Real.pi ^ 2 * (4 * Real.pi / (3 * FK.vol)) ^ ((2 : ℝ) / 3)) := by ring
      linarith
    have hlam_pos : 0 < lamPlus := lt_of_lt_of_le hFK_pos hFK_le
    refine ⟨hFK_le, ?_⟩
    have hsg := (thm_law5_part2a_spectral_gap μ lamPlus K0 ω hlam_pos hK0 hω hsupp).trans (min_le_right _ _)
    have hΔ_nn : 0 ≤ relaxStrength K0 μ := div_nonneg ENNReal.toReal_nonneg hK0.le
    have hfrac : ω / lamPlus ≤ (ω / (Real.pi ^ 2 * D_th)) * (3 * FK.vol / (4 * Real.pi)) ^ ((2 : ℝ) / 3) := by
      have h1 : ω / lamPlus ≤ ω / faberKrahnBound D_th FK.vol :=
        div_le_div_of_nonneg_left hω.le hFK_pos hFK_le
      refine le_trans h1 (le_of_eq ?_)
      unfold faberKrahnBound
      have hinv : ((4 * Real.pi / (3 * FK.vol)) ^ ((2 : ℝ) / 3))⁻¹ =
          (3 * FK.vol / (4 * Real.pi)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.inv_rpow (by have := FK.hvol_pos; have := Real.pi_pos; positivity), inv_div]
      rw [div_eq_mul_inv, mul_inv, mul_inv, hinv]
      ring
    exact le_trans hsg (mul_le_mul_of_nonneg_right hfrac hΔ_nn)
  · -- 3. Heterogeneous Rayleigh-quotient replacement
    intro Ω _ m c_eps θ c_max θbar hc hint1 hint2 hint3 hint4 horth
    have hexp : ∀ x : Ω, c_eps x * (θ x - θbar) ^ 2 =
        c_eps x * (θ x) ^ 2 - (2 * θbar) * (c_eps x * θ x) + θbar ^ 2 * c_eps x := fun x => by ring
    have hint_lhs : Integrable (fun x => c_eps x * (θ x - θbar) ^ 2) m := by
      simp_rw [hexp]
      exact (hint2.sub (hint1.const_mul (2 * θbar))).add (hint3.const_mul (θbar ^ 2))
    constructor
    · simp_rw [hexp]
      have ha := integral_add (hint2.sub (hint1.const_mul (2 * θbar))) (hint3.const_mul (θbar ^ 2))
      have hb := integral_sub hint2 (hint1.const_mul (2 * θbar))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
      rw [ha, hb, integral_const_mul, integral_const_mul, horth, mul_zero, sub_zero]
      have hnn : 0 ≤ θbar ^ 2 * ∫ x, c_eps x ∂m :=
        mul_nonneg (sq_nonneg θbar) (integral_nonneg fun x => (hc x).1)
      linarith
    · rw [← integral_const_mul]
      refine integral_mono hint_lhs (hint4.const_mul c_max) fun x => ?_
      exact mul_le_mul_of_nonneg_right (hc x).2 (sq_nonneg _)
  · -- 4. Low-frequency sharpness for a single Dirac eigenmode at λ₊
    intro lamPlus K0 mass hlam hK0 hmass
    dsimp only
    set μ : Measure ℝ := ENNReal.ofReal mass • Measure.dirac lamPlus
    have hmass_eq : (μ Set.univ).toReal = mass := by
      simp [μ, ENNReal.toReal_ofReal hmass.le]
    have hΔ_eq : relaxStrength K0 μ = mass / K0 := by
      unfold relaxStrength; rw [hmass_eq]
    have hloss_eq : ∀ ω : ℝ, lossModulus μ ω = mass * (ω * lamPlus / (ω ^ 2 + lamPlus ^ 2)) := by
      intro ω
      unfold lossModulus
      simp [μ, integral_smul_measure, ENNReal.toReal_ofReal hmass.le]
    have hstor_eq : ∀ ω : ℝ, storageModulus K0 μ ω = K0 + mass * (ω ^ 2 / (ω ^ 2 + lamPlus ^ 2)) := by
      intro ω
      unfold storageModulus
      simp [μ, integral_smul_measure, ENNReal.toReal_ofReal hmass.le]
    have hlim : Tendsto (fun ω : ℝ =>
        lamPlus / (lamPlus ^ 2 + (1 + mass / K0) * ω ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lamPlus / (lamPlus ^ 2 + (1 + mass / K0) * 0 ^ 2))) := by
      have hc : ContinuousAt (fun ω : ℝ => lamPlus / (lamPlus ^ 2 + (1 + mass / K0) * ω ^ 2)) 0 :=
        continuousAt_const.div
          (continuousAt_const.add (continuousAt_const.mul ((continuous_id.pow 2).continuousAt)))
          (by positivity)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hval : lamPlus / (lamPlus ^ 2 + (1 + mass / K0) * 0 ^ 2) = lamPlus⁻¹ := by
      field_simp [hlam.ne']; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω' : 0 < ω := hω
    unfold lossTangent
    rw [hloss_eq, hstor_eq, hΔ_eq]
    have hden1 : ω ^ 2 + lamPlus ^ 2 ≠ 0 := by positivity
    have hden2 : lamPlus ^ 2 + (1 + mass / K0) * ω ^ 2 ≠ 0 := by positivity
    field_simp [hω'.ne', hK0.ne', hmass.ne', hden1, hden2]
    ring

end ThermoelasticDamping.Proofs

end