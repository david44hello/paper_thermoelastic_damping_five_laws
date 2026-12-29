-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theorem 3.1 (`thm:law1`) Core: Ceilings, Invisibility, and 3D Amplification Dichotomy

Proves unconditionally from Lean's three standard axioms:
- **Part 1 (`thm_law1_part1_ceiling`):** Universal finite-coupling loss-tangent ceiling
  `Q_TED⁻¹(ω) ≤ Δ_diss / (2√(1+Δ_diss)) ≤ Δ_mat / (2√(1+Δ_mat))` with exact single-eigenmode
  equality iff.
- **Part 3 (`thm_law1_part3_invisibility`):** Zero-TED invisibility iff across all frequencies.
- **Part 4a (`thm_law1_part4a_uAniso`, `thm_law1_part4a_eightOctant`, `thm_law1_part4a_christoffel`,
  `thm_law1_part4a_cubic`):** 21-constant quadratic attainment `ε(u_aniso) = x₁ α`, 8-octant cube
  obstruction, clamped Christoffel ceiling + strict-gap rank-≤2 iff, and cubic crystal SOS
  identity (`A ≥ 1`).
- **Part 4b (`thm_law1_part4b_isotropic`):** Homogeneous isotropic `3/(1-2ν)` free and
  `(1+ν)/((1-ν)(1-2ν))` clamped ceilings.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace ThermoelasticDamping.Proofs

private lemma law1_ae_ge {μ : Measure ℝ} {lamPlus : ℝ} (hsupp : μ (Set.Iio lamPlus) = 0) :
    ∀ᵐ lam ∂μ, lamPlus ≤ lam := by
  rw [ae_iff]
  have heq : {lam : ℝ | ¬ lamPlus ≤ lam} = Set.Iio lamPlus := by
    ext x; simp [Set.mem_Iio, not_le]
  rw [heq]
  exact hsupp

private lemma law1_integrable_loss (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) μ := by
  have hcont : Continuous (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) :=
    Continuous.div (continuous_const.mul continuous_id)
      (continuous_const.add (continuous_id.pow 2)) (fun lam => by positivity)
  refine (integrable_const (1 / 2 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with lam
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ω ^ 2 + lam ^ 2),
    div_le_iff₀ (by positivity : 0 < ω ^ 2 + lam ^ 2), abs_mul]
  nlinarith [sq_nonneg (|ω| - |lam|), sq_abs ω, sq_abs lam]

private lemma law1_integrable_storage (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun lam : ℝ => ω ^ 2 / (ω ^ 2 + lam ^ 2)) μ := by
  have hcont : Continuous (fun lam : ℝ => ω ^ 2 / (ω ^ 2 + lam ^ 2)) :=
    Continuous.div continuous_const
      (continuous_const.add (continuous_id.pow 2)) (fun lam => by positivity)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with lam
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg lam]) (by positivity)

private lemma law1_storage_pos (μ : Measure ℝ) {K0 ω : ℝ} (hK0 : 0 < K0) :
    0 < storageModulus K0 μ ω := by
  unfold storageModulus
  have hnn : 0 ≤ ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂μ :=
    integral_nonneg fun lam => by positivity
  linarith

private lemma peakCeiling_strictMonoOn : StrictMonoOn peakCeiling (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  unfold peakCeiling
  have hsx : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  have hsy : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr (by linarith)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hsq : (x * (2 * Real.sqrt (1 + y))) ^ 2 < (y * (2 * Real.sqrt (1 + x))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hdiff : y ^ 2 * (2 ^ 2 * (1 + x)) - x ^ 2 * (2 ^ 2 * (1 + y)) =
        4 * (y - x) * (x + y + x * y) := by ring
    have hpos : 0 < 4 * (y - x) * (x + y + x * y) := by
      have h1 : 0 < y - x := by linarith
      have h2 : 0 < x + y + x * y := by nlinarith
      positivity
    linarith
  nlinarith [mul_nonneg hx' (by positivity : 0 ≤ 2 * Real.sqrt (1 + y)),
    mul_nonneg hy' (by positivity : 0 ≤ 2 * Real.sqrt (1 + x))]

/-- **Theorem 3.1(1) Universal Finite-Coupling Ceiling and Equality Iff (unconditional):** -/
theorem thm_law1_part1_ceiling (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 Δ_mat ω : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0) (hω : 0 < ω)
    (hsupp : μ (Set.Iio lamPlus) = 0)
    (hΔ_le : relaxStrength K0 μ ≤ Δ_mat) :
    lossModulus μ ω ≤ peakCeiling Δ_mat * storageModulus K0 μ ω ∧
    lossTangent K0 μ ω ≤ peakCeiling (relaxStrength K0 μ) ∧
    peakCeiling (relaxStrength K0 μ) ≤ peakCeiling Δ_mat ∧
    (lossTangent K0 μ ω = peakCeiling (relaxStrength K0 μ) ↔
      μ = 0 ∨ μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + relaxStrength K0 μ)} = 0) ∧
    (lossTangent K0 μ ω = peakCeiling Δ_mat ↔
      (μ = 0 ∧ Δ_mat = 0) ∨
        (relaxStrength K0 μ = Δ_mat ∧
          μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + Δ_mat)} = 0)) := by
  set Δ : ℝ := relaxStrength K0 μ
  have hΔ_nn : 0 ≤ Δ := div_nonneg ENNReal.toReal_nonneg hK0.le
  have hΔmat_nn : 0 ≤ Δ_mat := le_trans hΔ_nn hΔ_le
  have hK'_pos : 0 < storageModulus K0 μ ω := law1_storage_pos μ hK0
  have hΔ_zero_iff : Δ = 0 ↔ μ = 0 := by
    unfold Δ relaxStrength
    rw [div_eq_zero_iff, or_iff_left hK0.ne', ENNReal.toReal_eq_zero_iff]
    simp [measure_ne_top μ Set.univ]
  have hpc_le : peakCeiling Δ ≤ peakCeiling Δ_mat := by
    rcases eq_or_lt_of_le hΔ_le with rfl | hlt
    · exact le_rfl
    · exact (peakCeiling_strictMonoOn hΔ_nn hΔmat_nn hlt).le
  -- Core inequality & equality iff at Δ
  have hcore : lossTangent K0 μ ω ≤ peakCeiling Δ ∧
      (lossTangent K0 μ ω = peakCeiling Δ ↔
        μ = 0 ∨ μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + Δ)} = 0) := by
    by_cases hμ0 : μ = 0
    · have hΔ0 : Δ = 0 := hΔ_zero_iff.mpr hμ0
      have hloss0 : lossModulus μ ω = 0 := by unfold lossModulus; simp [hμ0]
      have htan0 : lossTangent K0 μ ω = 0 := by unfold lossTangent; rw [hloss0, zero_div]
      have hpc0 : peakCeiling Δ = 0 := by rw [hΔ0]; unfold peakCeiling; simp
      rw [htan0, hpc0]
      exact ⟨le_rfl, ⟨fun _ => Or.inl hμ0, fun _ => rfl⟩⟩
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm (mt hΔ_zero_iff.mp hμ0))
      set u : ℝ := Real.sqrt (1 + Δ)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hu_sq : u ^ 2 = 1 + Δ := Real.sq_sqrt (by linarith)
      have hK0_eq : K0 = (1 / Δ) * ∫ _lam : ℝ, (1 : ℝ) ∂μ := by
        rw [integral_const, smul_eq_mul, mul_one, Measure.real]
        unfold Δ relaxStrength
        have hM_ne : (μ Set.univ).toReal ≠ 0 := by
          intro h0; exact hμ0 (hΔ_zero_iff.mp (by unfold Δ relaxStrength; rw [h0, zero_div]))
        field_simp [hK0.ne', hM_ne]
      have hstor_int : Integrable (fun lam : ℝ => ω ^ 2 / (ω ^ 2 + lam ^ 2)) μ :=
        law1_integrable_storage μ hω
      have hloss_int : Integrable (fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2)) μ :=
        law1_integrable_loss μ hω
      have hdiff_eq : peakCeiling Δ * storageModulus K0 μ ω - lossModulus μ ω =
          ∫ lam, (lam - ω * u) ^ 2 / (2 * u * (ω ^ 2 + lam ^ 2)) ∂μ := by
        unfold storageModulus lossModulus peakCeiling
        change (Δ / (2 * u)) * (K0 + ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂μ) -
            ∫ lam, ω * lam / (ω ^ 2 + lam ^ 2) ∂μ = _
        rw [hK0_eq, mul_add, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (integrable_const _) (hstor_int.const_mul _)]
        have hsum_int : Integrable (fun a : ℝ =>
            Δ / (2 * u) * (1 / Δ) * 1 + Δ / (2 * u) * (ω ^ 2 / (ω ^ 2 + a ^ 2))) μ :=
          (integrable_const _).add (hstor_int.const_mul _)
        rw [← integral_sub hsum_int hloss_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun lam => ?_)
        have hden : ω ^ 2 + lam ^ 2 ≠ 0 := by positivity
        field_simp [hΔ_pos.ne', hu_pos.ne', hden]
        nlinarith [hu_sq]
      have hgap_int : Integrable (fun lam : ℝ => (lam - ω * u) ^ 2 / (2 * u * (ω ^ 2 + lam ^ 2))) μ := by
        have hcont : Continuous (fun lam : ℝ => (lam - ω * u) ^ 2 / (2 * u * (ω ^ 2 + lam ^ 2))) :=
          ((continuous_id.sub continuous_const).pow 2).div
            (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
            (fun lam => by positivity)
        have hbd : ∀ lam : ℝ, ‖(lam - ω * u) ^ 2 / (2 * u * (ω ^ 2 + lam ^ 2))‖ ≤ (1 + u ^ 2) / (2 * u) := by
          intro lam
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          have : (lam - ω * u) ^ 2 ≤ (1 + u ^ 2) * (ω ^ 2 + lam ^ 2) := by
            nlinarith [sq_nonneg (u * lam + ω)]
          nlinarith
        exact (integrable_const ((1 + u ^ 2) / (2 * u))).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall hbd)
      have hgap_nn : 0 ≤ᵐ[μ] fun lam : ℝ => (lam - ω * u) ^ 2 / (2 * u * (ω ^ 2 + lam ^ 2)) :=
        Filter.Eventually.of_forall fun lam => by positivity
      have hgap_ge0 : 0 ≤ peakCeiling Δ * storageModulus K0 μ ω - lossModulus μ ω := by
        rw [hdiff_eq]
        exact integral_nonneg_of_ae hgap_nn
      have htan_le : lossTangent K0 μ ω ≤ peakCeiling Δ := by
        unfold lossTangent
        rw [div_le_iff₀ hK'_pos]
        linarith
      refine ⟨htan_le, ?_⟩
      have hiff_eq : lossTangent K0 μ ω = peakCeiling Δ ↔
          peakCeiling Δ * storageModulus K0 μ ω - lossModulus μ ω = 0 := by
        unfold lossTangent
        rw [div_eq_iff hK'_pos.ne']
        constructor <;> intro h <;> linarith
      rw [hiff_eq]
      have hzero_iff : peakCeiling Δ * storageModulus K0 μ ω - lossModulus μ ω = 0 ↔
          μ {lam : ℝ | lam ≠ ω * u} = 0 := by
        rw [hdiff_eq, integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int, ← ae_iff]
        constructor
        · intro h
          filter_upwards [h] with lam hlam0
          dsimp only [Pi.zero_apply] at hlam0
          have hden : 2 * u * (ω ^ 2 + lam ^ 2) ≠ 0 := by positivity
          have hsq0 : (lam - ω * u) ^ 2 = 0 := (div_eq_zero_iff.mp hlam0).resolve_right hden
          linarith [sq_eq_zero_iff.mp hsq0]
        · intro h
          filter_upwards [h] with lam hlam_eq
          simp [hlam_eq]
      rw [hzero_iff]
      simp [hμ0]
  have hloss_le_mat : lossModulus μ ω ≤ peakCeiling Δ_mat * storageModulus K0 μ ω := by
    have h1 : lossTangent K0 μ ω ≤ peakCeiling Δ_mat := le_trans hcore.1 hpc_le
    unfold lossTangent at h1
    exact (div_le_iff₀ hK'_pos).mp h1
  have hmat_iff : lossTangent K0 μ ω = peakCeiling Δ_mat ↔
      (μ = 0 ∧ Δ_mat = 0) ∨
        (Δ = Δ_mat ∧ μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + Δ_mat)} = 0) := by
    constructor
    · intro heq
      have hpc_eq : peakCeiling Δ = peakCeiling Δ_mat := le_antisymm hpc_le (heq ▸ hcore.1)
      have hΔ_eq : Δ = Δ_mat := by
        by_contra hne
        have hlt : Δ < Δ_mat := lt_of_le_of_ne hΔ_le hne
        exact (peakCeiling_strictMonoOn hΔ_nn hΔmat_nn hlt).ne hpc_eq
      have htan_eq : lossTangent K0 μ ω = peakCeiling Δ := heq.trans hpc_eq.symm
      rcases hcore.2.mp htan_eq with hμ0 | hdirac
      · left
        exact ⟨hμ0, hΔ_eq ▸ hΔ_zero_iff.mpr hμ0⟩
      · right
        exact ⟨hΔ_eq, hΔ_eq ▸ hdirac⟩
    · rintro (⟨hμ0, hΔm0⟩ | ⟨hΔ_eq, hdirac⟩)
      · have hloss0 : lossModulus μ ω = 0 := by unfold lossModulus; simp [hμ0]
        unfold lossTangent peakCeiling
        rw [hloss0, zero_div, hΔm0]; simp
      · rw [← hΔ_eq] at hdirac ⊢
        exact hcore.2.mpr (Or.inr hdirac)
  exact ⟨hloss_le_mat, hcore.1, hpc_le, hcore.2, hmat_iff⟩

/-- **Theorem 3.1(3) Zero-TED Invisibility Iff (unconditional):** -/
theorem thm_law1_part3_invisibility (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    ((∃ ω > 0, lossTangent K0 μ ω = 0) ↔ (∀ ω > 0, lossTangent K0 μ ω = 0)) ∧
    ((∀ ω > 0, lossTangent K0 μ ω = 0) ↔ μ = 0) := by
  have hae : ∀ᵐ lam ∂μ, lamPlus ≤ lam := law1_ae_ge hsupp
  have hsingle : ∀ ω > 0, lossTangent K0 μ ω = 0 ↔ μ = 0 := by
    intro ω hω
    have hK'_pos : 0 < storageModulus K0 μ ω := law1_storage_pos μ hK0
    unfold lossTangent
    rw [div_eq_zero_iff, or_iff_left hK'_pos.ne']
    unfold lossModulus
    have hint := law1_integrable_loss μ hω
    have hnn : 0 ≤ᵐ[μ] fun lam : ℝ => ω * lam / (ω ^ 2 + lam ^ 2) := by
      filter_upwards [hae] with lam hlam_le
      have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
      positivity
    rw [integral_eq_zero_iff_of_nonneg_ae hnn hint]
    constructor
    · intro h0
      rw [Measure.measure_univ_eq_zero.symm]
      have hfalse : ∀ᵐ lam ∂μ, False := by
        filter_upwards [hae, h0] with lam hlam_le hlam0
        dsimp only [Pi.zero_apply] at hlam0
        have hlp : 0 < lam := lt_of_lt_of_le hlam hlam_le
        have hpos : 0 < ω * lam / (ω ^ 2 + lam ^ 2) := by positivity
        linarith
      exact measure_mono_null (fun x _ => by simp) (ae_iff.mp hfalse)
    · intro hμ0
      rw [hμ0, Filter.EventuallyEq, ae_iff]
      simp
  constructor
  · constructor
    · rintro ⟨ω₀, hω₀, h0⟩ ω hω
      exact (hsingle ω hω).mpr ((hsingle ω₀ hω₀).mp h0)
    · intro hall
      exact ⟨1, zero_lt_one, hall 1 zero_lt_one⟩
  · constructor
    · intro hall
      exact (hsingle 1 zero_lt_one).mp (hall 1 zero_lt_one)
    · intro hμ0 ω hω
      exact (hsingle ω hω).mpr hμ0

/-- **Theorem 3.1(4a) Free 21-Constant Anisotropic Quadratic Attainment (unconditional):** -/
theorem thm_law1_part4a_uAniso (α : Matrix (Fin 3) (Fin 3) ℝ) (hα : α.IsSymm) (x : Fin 3 → ℝ) :
    symGrad (uAniso α) x = x 0 • α := by
  -- Build the exact Fréchet derivative L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) of uAniso α at x
  let p : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj (R := ℝ) i
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i) (p i) x :=
    fun i => (p i).hasFDerivAt
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => uAniso α y 0)
      (((1 / 2) * α 0 0) • ((2 * x 0) • p 0) -
       ((1 / 2) * α 1 1) • ((2 * x 1) • p 1) -
       (α 1 2) • (x 1 • p 2 + x 2 • p 1) -
       ((1 / 2) * α 2 2) • ((2 * x 2) • p 2)) x := by
    have hfn : (fun y : Fin 3 → ℝ => uAniso α y 0) =
        fun y => ((1 / 2) * α 0 0) * (y 0) ^ 2 - ((1 / 2) * α 1 1) * (y 1) ^ 2 -
          α 1 2 * (y 1 * y 2) - ((1 / 2) * α 2 2) * (y 2) ^ 2 := by
      ext y; simp [uAniso, mul_assoc]
    rw [hfn]
    have ha := ((hp 0).pow 2).const_mul ((1 / 2) * α 0 0)
    have hb := ((hp 1).pow 2).const_mul ((1 / 2) * α 1 1)
    have hc := ((hp 1).mul (hp 2)).const_mul (α 1 2)
    have hd := ((hp 2).pow 2).const_mul ((1 / 2) * α 2 2)
    convert ((ha.sub hb).sub hc).sub hd using 1
    ext v; simp [p, pow_one]
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => uAniso α y 1)
      ((α 0 1) • ((2 * x 0) • p 0) +
       (α 1 1) • (x 0 • p 1 + x 1 • p 0) +
       (α 1 2) • (x 0 • p 2 + x 2 • p 0)) x := by
    have hfn : (fun y : Fin 3 → ℝ => uAniso α y 1) =
        fun y => α 0 1 * (y 0) ^ 2 + α 1 1 * (y 0 * y 1) + α 1 2 * (y 0 * y 2) := by
      ext y; simp [uAniso, mul_assoc]
    rw [hfn]
    have ha := ((hp 0).pow 2).const_mul (α 0 1)
    have hb := ((hp 0).mul (hp 1)).const_mul (α 1 1)
    have hc := ((hp 0).mul (hp 2)).const_mul (α 1 2)
    convert (ha.add hb).add hc using 1
    ext v; simp [p, pow_one]
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => uAniso α y 2)
      ((α 0 2) • ((2 * x 0) • p 0) +
       (α 1 2) • (x 0 • p 1 + x 1 • p 0) +
       (α 2 2) • (x 0 • p 2 + x 2 • p 0)) x := by
    have hfn : (fun y : Fin 3 → ℝ => uAniso α y 2) =
        fun y => α 0 2 * (y 0) ^ 2 + α 1 2 * (y 0 * y 1) + α 2 2 * (y 0 * y 2) := by
      ext y; simp [uAniso, mul_assoc]
    rw [hfn]
    have ha := ((hp 0).pow 2).const_mul (α 0 2)
    have hb := ((hp 0).mul (hp 1)).const_mul (α 1 2)
    have hc := ((hp 0).mul (hp 2)).const_mul (α 2 2)
    convert (ha.add hb).add hc using 1
    ext v; simp [p, pow_one]
  let Lrow : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    ![ ((1 / 2) * α 0 0) • ((2 * x 0) • p 0) -
         ((1 / 2) * α 1 1) • ((2 * x 1) • p 1) -
         (α 1 2) • (x 1 • p 2 + x 2 • p 1) -
         ((1 / 2) * α 2 2) • ((2 * x 2) • p 2),
       (α 0 1) • ((2 * x 0) • p 0) +
         (α 1 1) • (x 0 • p 1 + x 1 • p 0) +
         (α 1 2) • (x 0 • p 2 + x 2 • p 0),
       (α 0 2) • ((2 * x 0) • p 0) +
         (α 1 2) • (x 0 • p 1 + x 1 • p 0) +
         (α 2 2) • (x 0 • p 2 + x 2 • p 0) ]
  have hpi : HasFDerivAt (uAniso α) (ContinuousLinearMap.pi Lrow) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hfderiv : fderiv ℝ (uAniso α) x = ContinuousLinearMap.pi Lrow := hpi.fderiv
  have h10 : α 1 0 = α 0 1 := by
    have := congr_fun (congr_fun hα 0) 1; simpa [Matrix.transpose_apply] using this
  have h20 : α 2 0 = α 0 2 := by
    have := congr_fun (congr_fun hα 0) 2; simpa [Matrix.transpose_apply] using this
  have h21 : α 2 1 = α 1 2 := by
    have := congr_fun (congr_fun hα 1) 2; simpa [Matrix.transpose_apply] using this
  ext i j
  simp only [symGrad, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hfderiv,
    ContinuousLinearMap.pi_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Lrow, p, h10, h20, h21] <;> ring

/-- **Theorem 3.1(4a) Eight-Octant Cube Obstruction (unconditional):** -/
theorem thm_law1_part4a_eightOctant :
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j : Fin 3, (if i = j then Matrix.trace H else 0) - H i j = 0) → H = 0) ∧
    (∀ (a : ℝ) (b : Fin 3 → ℝ),
      (∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
        a + (1 / 2) * vecDot s b = 0) → a = 0 ∧ b = 0) := by
  constructor
  · intro H hH
    have h00 := hH 0 0
    have h11 := hH 1 1
    have h22 := hH 2 2
    simp only [↓reduceIte] at h00 h11 h22
    have htr : Matrix.trace H = H 0 0 + H 1 1 + H 2 2 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    have htr0 : Matrix.trace H = 0 := by linarith
    ext i j
    have hij := hH i j
    simp [htr0] at hij
    exact hij
  · intro a b hs
    have hppp := hs ![1, 1, 1] (fun i => by fin_cases i <;> simp)
    have hmmm := hs ![-1, -1, -1] (fun i => by fin_cases i <;> simp)
    have hpmm := hs ![1, -1, -1] (fun i => by fin_cases i <;> simp)
    have hmpm := hs ![-1, 1, -1] (fun i => by fin_cases i <;> simp)
    have hmmp := hs ![-1, -1, 1] (fun i => by fin_cases i <;> simp)
    simp only [vecDot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hppp hmmm hpmm hmpm hmmp
    refine ⟨by linarith, ?_⟩
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
    · simp; linarith

private lemma symOuter_isSymm (v k : Fin 3 → ℝ) : (symOuter v k).IsSymm := by
  ext i j
  simp [symOuter, Matrix.transpose_apply]
  ring

private lemma symOuter_add_left (u v k : Fin 3 → ℝ) :
    symOuter (u + v) k = symOuter u k + symOuter v k := by
  ext i j; simp [symOuter]; ring

private lemma symOuter_smul_left (c : ℝ) (v k : Fin 3 → ℝ) :
    symOuter (c • v) k = c • symOuter v k := by
  ext i j; simp [symOuter]; ring

private lemma symOuter_eq_sum (v k : Fin 3 → ℝ) :
    symOuter v k = ∑ i : Fin 3, v i • symOuter (Pi.single i 1) k := by
  ext a b
  simp only [symOuter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Pi.single_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma frobInner_add_left (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma frobInner_sub_left (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma frobInner_sub_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp only [frobInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma frobInner_smul_left (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma frobInner_smul_right (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma frobInner_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

private lemma frobNormSq_eq_zero_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  unfold frobNormSq frobInner
  constructor
  · intro h
    ext i j
    simp only [Matrix.zero_apply]
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ∑ b : Fin 3, A a b * A a b :=
      fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (A i b)).mp hi j
      (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl; simp

private lemma frobNormSq_symOuter (v k : Fin 3 → ℝ) :
    frobNormSq (symOuter v k) = (1 / 2) * (vecNormSq v * vecNormSq k + (vecDot v k) ^ 2) := by
  simp only [frobNormSq, frobInner, symOuter, Matrix.of_apply, vecNormSq, vecDot,
    Fin.sum_univ_three]
  ring

private lemma frobInner_symOuter_symm (v k : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B.IsSymm) :
    frobInner (symOuter v k) B = vecDot v (B.mulVec k) := by
  have h10 : B 1 0 = B 0 1 := by
    have := congr_fun (congr_fun hB 0) 1; simpa [Matrix.transpose_apply] using this
  have h20 : B 2 0 = B 0 2 := by
    have := congr_fun (congr_fun hB 0) 2; simpa [Matrix.transpose_apply] using this
  have h21 : B 2 1 = B 1 2 := by
    have := congr_fun (congr_fun hB 1) 2; simpa [Matrix.transpose_apply] using this
  simp only [frobInner, symOuter, Matrix.of_apply, vecDot, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, h10, h20, h21]
  ring

private lemma christoffel_bilinear (E : ElasticityTensor3D) (k u v : Fin 3 → ℝ) :
    vecDot u ((christoffel E k).mulVec v) = frobInner (symOuter u k) (E.C (symOuter v k)) := by
  rw [symOuter_eq_sum u k, symOuter_eq_sum v k, map_sum]
  simp only [map_smul, vecDot, Matrix.mulVec, dotProduct, christoffel, Matrix.of_apply]
  have hsumL : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ),
      frobInner (∑ i : Fin 3, u i • symOuter (Pi.single i 1) k) M =
        ∑ i : Fin 3, u i * frobInner (symOuter (Pi.single i 1) k) M := by
    intro M
    simp only [Fin.sum_univ_three, frobInner_add_left, frobInner_smul_left]
  have hsumR : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ),
      frobInner A (∑ l : Fin 3, v l • E.C (symOuter (Pi.single l 1) k)) =
        ∑ l : Fin 3, v l * frobInner A (E.C (symOuter (Pi.single l 1) k)) := by
    intro A
    simp only [Fin.sum_univ_three, frobInner_add_right, frobInner_smul_right]
  rw [hsumL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsumR, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

private lemma vecNormSq_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < vecNormSq v := by
  unfold vecNormSq vecDot
  have hex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
  have hnn : ∀ i : Fin 3, 0 ≤ v i * v i := fun i => mul_self_nonneg (v i)
  have hle : v i₀ * v i₀ ≤ ∑ i : Fin 3, v i * v i :=
    Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
  linarith

private lemma christoffel_isUnit_det (E : ElasticityTensor3D) {k : Fin 3 → ℝ} (_hk : k ≠ 0)
    (hpd : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < vecDot v ((christoffel E k).mulVec v)) :
    IsUnit (christoffel E k).det := by
  have hdet_ne : (christoffel E k).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hpos := hpd v hv_ne
    rw [hv0] at hpos
    simp [vecDot] at hpos
  exact isUnit_iff_ne_zero.mpr hdet_ne

private lemma symOuter_det_zero (v k : Fin 3 → ℝ) : (symOuter v k).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [symOuter, Matrix.of_apply]
  ring

/-- **Theorem 3.1(4a) Clamped Christoffel Ceiling and Strict-Gap Rank-≤2 Iff:** -/
theorem thm_law1_part4a_christoffel (E : ElasticityTensor3D)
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
    (α.det ≠ 0 → Δ_clamped < Δ_mat) := by
  dsimp only
  set Δ_mat := pointwiseCoupling T₀ c_ε β α
  set q : (Fin 3 → ℝ) → ℝ := fun k =>
    vecDot (β.mulVec k) ((christoffel E k)⁻¹.mulVec (β.mulVec k))
  set S2 : Set (Fin 3 → ℝ) := {k : Fin 3 → ℝ | vecNormSq k = 1}
  set Δ_clamped := (T₀ / c_ε) * sSup (q '' S2)
  have hβ_symm : β.IsSymm := hβα ▸ E.preserves_symm α hα_symm
  -- 1. Christoffel symmetry & positive definiteness for k ≠ 0
  have hGamma : ∀ k : Fin 3 → ℝ, k ≠ 0 → (christoffel E k).IsSymm ∧
      ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < vecDot v ((christoffel E k).mulVec v) := by
    intro k hk
    constructor
    · ext i l
      simp only [Matrix.transpose_apply, christoffel, Matrix.of_apply]
      rw [frobInner_comm, E.symm _ _ (symOuter_isSymm _ k) (symOuter_isSymm _ k)]
    · intro v hv
      rw [christoffel_bilinear]
      have hell := E.elliptic_lo (symOuter v k) (symOuter_isSymm v k)
      have hfn : 0 < frobNormSq (symOuter v k) := by
        rw [frobNormSq_symOuter]
        have h1 : 0 < vecNormSq v := vecNormSq_pos_of_ne_zero hv
        have h2 : 0 < vecNormSq k := vecNormSq_pos_of_ne_zero hk
        nlinarith [sq_nonneg (vecDot v k)]
      nlinarith [E.hα_pos]
  -- Exact energy identity for every k ≠ 0:
  -- frobInner (α - symOuter w k) (E.C (α - symOuter w k)) = frobInner β α - q k
  have hq_gap : ∀ k : Fin 3 → ℝ, k ≠ 0 →
      let w := (christoffel E k)⁻¹.mulVec (β.mulVec k)
      frobInner (α - symOuter w k) (E.C (α - symOuter w k)) = frobInner β α - q k := by
    intro k hk
    dsimp only
    set Γ := christoffel E k
    set w := Γ⁻¹.mulVec (β.mulVec k)
    have hunit : IsUnit Γ.det := christoffel_isUnit_det E hk (hGamma k hk).2
    have hΓw : Γ.mulVec w = β.mulVec k := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have h1 : frobInner (symOuter w k) (E.C (symOuter w k)) = q k := by
      rw [← christoffel_bilinear, hΓw]
      simp only [q, w, Γ, vecDot, mul_comm]
    have h2 : frobInner (symOuter w k) β = q k := by
      rw [frobInner_symOuter_symm w k β hβ_symm]
      simp only [q, w, Γ, vecDot, mul_comm]
    have h3 : frobInner α (E.C (symOuter w k)) = q k := by
      rw [E.symm α (symOuter w k) hα_symm (symOuter_isSymm w k), hβα, frobInner_comm, h2]
    rw [map_sub, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, hβα,
      frobInner_comm α β, h1, h2, h3]
    ring
  have hq_le : ∀ k : Fin 3 → ℝ, k ≠ 0 → q k ≤ frobInner β α := by
    intro k hk
    set w := (christoffel E k)⁻¹.mulVec (β.mulVec k)
    have hgap := hq_gap k hk
    have hell := E.elliptic_lo (α - symOuter w k) (hα_symm.sub (symOuter_isSymm w k))
    have hnn : 0 ≤ frobNormSq (α - symOuter w k) := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    nlinarith [E.hα_pos]
  -- Nonemptiness, compactness, and continuity of q on S2
  have hS2_ne : S2.Nonempty := ⟨Pi.single 0 1, by simp [S2, vecNormSq, vecDot, Fin.sum_univ_three]⟩
  have hS2_ne0 : ∀ k ∈ S2, k ≠ 0 := by
    intro k hk h0
    have : vecNormSq k = 1 := hk
    rw [h0] at this
    simp [vecNormSq, vecDot] at this
  have hq_bdd : BddAbove (q '' S2) :=
    ⟨frobInner β α, by rintro y ⟨k, hk, rfl⟩; exact hq_le k (hS2_ne0 k hk)⟩
  -- 2. Δ_clamped ≤ Δ_mat
  have hΔ_le : Δ_clamped ≤ Δ_mat := by
    unfold Δ_clamped Δ_mat pointwiseCoupling
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine csSup_le (hS2_ne.image q) ?_
    rintro y ⟨k, hk, rfl⟩
    exact hq_le k (hS2_ne0 k hk)
  -- 3. Clamped Fourier data bound
  have hFourier : ∀ F : ClampedFourierData E β T₀ c_ε,
      (F.B_norm_sq - F.P0B_norm_sq) / (F.K_iso_val + F.P0B_norm_sq) ≤ Δ_clamped := by
    intro F
    set S_sup := sSup (q '' S2)
    have hpt : ∀ ξ : Fin 3 → ℝ,
        vecNormSq ξ *
          ‖∑ i : Fin 3, ∑ j : Fin 3,
            (((β i j * (ξ j / Real.sqrt (vecNormSq ξ))) : ℝ) : ℂ) * F.uhat ξ i‖ ^ 2 ≤
        S_sup * (vecNormSq ξ *
          (∑ i : Fin 3, ∑ l : Fin 3,
            (star (F.uhat ξ i) *
              ((christoffel E (fun j => ξ j / Real.sqrt (vecNormSq ξ)) i l : ℝ) : ℂ) *
              F.uhat ξ l)).re) := by
      intro ξ
      by_cases hξ : ξ = 0
      · simp [hξ, vecNormSq, vecDot]
      · set r : ℝ := Real.sqrt (vecNormSq ξ)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (vecNormSq_pos_of_ne_zero hξ)
        set k : Fin 3 → ℝ := fun j => ξ j / r
        have hk_S2 : k ∈ S2 := by
          change vecNormSq k = 1
          have hr2 : r ^ 2 = vecNormSq ξ := Real.sq_sqrt (vecNormSq_pos_of_ne_zero hξ).le
          simp only [k, vecNormSq, vecDot, Fin.sum_univ_three] at hr2 ⊢
          field_simp [hr_pos.ne']
          linarith
        have hk_ne : k ≠ 0 := hS2_ne0 k hk_S2
        set Γ := christoffel E k
        have hΓ_symm : Γ.IsSymm := (hGamma k hk_ne).1
        have hΓ_pd := (hGamma k hk_ne).2
        have hunit : IsUnit Γ.det := christoffel_isUnit_det E hk_ne hΓ_pd
        set b : Fin 3 → ℝ := β.mulVec k
        set w : Fin 3 → ℝ := Γ⁻¹.mulVec b
        have hΓw : Γ.mulVec w = b := by
          dsimp only [w]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
        -- Real Cauchy–Schwarz: (b · x)^2 ≤ q k * (xᵀ Γ x) for any x : Fin 3 → ℝ
        have hcs_real : ∀ x : Fin 3 → ℝ, (vecDot b x) ^ 2 ≤ q k * vecDot x (Γ.mulVec x) := by
          intro x
          have hqw : vecDot w (Γ.mulVec w) = q k := by
            rw [hΓw]; simp only [q, w, Γ, b, vecDot, mul_comm]
          have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * q k - 2 * t * vecDot b x + vecDot x (Γ.mulVec x) := by
            intro t
            have hnn : 0 ≤ vecDot (t • w - x) (Γ.mulVec (t • w - x)) := by
              by_cases h0 : t • w - x = 0
              · rw [h0]; simp [vecDot, Matrix.mulVec]
              · exact (hΓ_pd _ h0).le
            have hsym : vecDot w (Γ.mulVec x) = vecDot x (Γ.mulVec w) := by
              have h10 : Γ 1 0 = Γ 0 1 := by
                have := congr_fun (congr_fun hΓ_symm 0) 1; simpa [Matrix.transpose_apply] using this
              have h20 : Γ 2 0 = Γ 0 2 := by
                have := congr_fun (congr_fun hΓ_symm 0) 2; simpa [Matrix.transpose_apply] using this
              have h21 : Γ 2 1 = Γ 1 2 := by
                have := congr_fun (congr_fun hΓ_symm 1) 2; simpa [Matrix.transpose_apply] using this
              simp only [vecDot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h21]
              ring
            have hexp : vecDot (t • w - x) (Γ.mulVec (t • w - x)) =
                t ^ 2 * vecDot w (Γ.mulVec w) - t * vecDot w (Γ.mulVec x) - t * vecDot x (Γ.mulVec w) +
                  vecDot x (Γ.mulVec x) := by
              simp only [vecDot, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul, Fin.sum_univ_three]
              ring
            rw [hexp, hsym, hqw, hΓw] at hnn
            have hcomm : vecDot x b = vecDot b x := by simp only [vecDot, mul_comm]
            rw [hcomm] at hnn
            linarith
          have hq_nn : 0 ≤ q k := by
            rw [← hqw]
            by_cases hw0 : w = 0
            · rw [hw0]; simp [vecDot, Matrix.mulVec]
            · exact (hΓ_pd w hw0).le
          rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
          · have hw0 : w = 0 := by
              by_contra hwne
              have := hΓ_pd w hwne
              linarith
            have hb0 : b = 0 := by rw [← hΓw, hw0]; simp
            rw [hb0, ← hq0]; simp [vecDot]
          · have hmin := hquad (vecDot b x / q k)
            have : (vecDot b x / q k) ^ 2 * q k - 2 * (vecDot b x / q k) * vecDot b x +
                vecDot x (Γ.mulVec x) =
                vecDot x (Γ.mulVec x) - (vecDot b x) ^ 2 / q k := by
              field_simp [hq_pos.ne']; ring
            rw [this] at hmin
            have hdiv : (vecDot b x) ^ 2 / q k ≤ vecDot x (Γ.mulVec x) := by linarith
            rwa [div_le_iff₀ hq_pos, mul_comm] at hdiv
        -- Split z = uhat ξ into real and imaginary parts
        set z := F.uhat ξ
        set xr : Fin 3 → ℝ := fun i => (z i).re
        set xi : Fin 3 → ℝ := fun i => (z i).im
        have hLHS : ‖∑ i : Fin 3, ∑ j : Fin 3, (((β i j * k j) : ℝ) : ℂ) * z i‖ ^ 2 =
            (vecDot b xr) ^ 2 + (vecDot b xi) ^ 2 := by
          have hsum_eq : (∑ i : Fin 3, ∑ j : Fin 3, (((β i j * k j) : ℝ) : ℂ) * z i) =
              ((vecDot b xr : ℝ) : ℂ) + Complex.I * ((vecDot b xi : ℝ) : ℂ) := by
            apply Complex.ext
            · simp [b, xr, vecDot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
            · simp [b, xi, vecDot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          rw [hsum_eq, Complex.sq_norm, Complex.normSq_apply]
          simp
          ring
        have hRHS : (∑ i : Fin 3, ∑ l : Fin 3, (star (z i) * ((Γ i l : ℝ) : ℂ) * z l)).re =
            vecDot xr (Γ.mulVec xr) + vecDot xi (Γ.mulVec xi) := by
          have h10 : Γ 1 0 = Γ 0 1 := by
            have := congr_fun (congr_fun hΓ_symm 0) 1; simpa [Matrix.transpose_apply] using this
          have h20 : Γ 2 0 = Γ 0 2 := by
            have := congr_fun (congr_fun hΓ_symm 0) 2; simpa [Matrix.transpose_apply] using this
          have h21 : Γ 2 1 = Γ 1 2 := by
            have := congr_fun (congr_fun hΓ_symm 1) 2; simpa [Matrix.transpose_apply] using this
          simp only [Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im, xr, xi, vecDot, Matrix.mulVec, dotProduct, h10, h20, h21]
          ring
        have hq_le_sup : q k ≤ S_sup := le_csSup hq_bdd ⟨k, hk_S2, rfl⟩
        have hE_nn : 0 ≤ vecDot xr (Γ.mulVec xr) + vecDot xi (Γ.mulVec xi) := by
          have hnn1 : 0 ≤ vecDot xr (Γ.mulVec xr) := by
            by_cases h0 : xr = 0; · simp [h0, vecDot, Matrix.mulVec]
            · exact (hΓ_pd xr h0).le
          have hnn2 : 0 ≤ vecDot xi (Γ.mulVec xi) := by
            by_cases h0 : xi = 0; · simp [h0, vecDot, Matrix.mulVec]
            · exact (hΓ_pd xi h0).le
          linarith
        have hcs_c : (vecDot b xr) ^ 2 + (vecDot b xi) ^ 2 ≤
            S_sup * (vecDot xr (Γ.mulVec xr) + vecDot xi (Γ.mulVec xi)) := by
          have h1 := hcs_real xr
          have h2 := hcs_real xi
          nlinarith [hq_le_sup, hE_nn]
        rw [hLHS, hRHS]
        have hvn_nn : 0 ≤ vecNormSq ξ := (vecNormSq_pos_of_ne_zero hξ).le
        nlinarith [hcs_c, hvn_nn]
    have hint_le := integral_mono F.hB_int (F.hK_int.const_mul S_sup) hpt
    rw [integral_const_mul] at hint_le
    have hB_le : F.B_norm_sq ≤ Δ_clamped * F.K_iso_val := by
      rw [F.hB_plancherel, F.hK_plancherel]
      unfold Δ_clamped
      have hfac : 0 ≤ T₀ / c_ε := by positivity
      calc
        (T₀ / c_ε) * ∫ ξ, vecNormSq ξ *
            ‖∑ i : Fin 3, ∑ j : Fin 3,
              (((β i j * (ξ j / Real.sqrt (vecNormSq ξ))) : ℝ) : ℂ) * F.uhat ξ i‖ ^ 2
            ≤ (T₀ / c_ε) * (S_sup * ∫ ξ, vecNormSq ξ *
              (∑ i : Fin 3, ∑ l : Fin 3,
                (star (F.uhat ξ i) *
                  ((christoffel E (fun j => ξ j / Real.sqrt (vecNormSq ξ)) i l : ℝ) : ℂ) *
                  F.uhat ξ l)).re) := mul_le_mul_of_nonneg_left hint_le hfac
        _ = (T₀ / c_ε) * S_sup * ∫ ξ, vecNormSq ξ *
              (∑ i : Fin 3, ∑ l : Fin 3,
                (star (F.uhat ξ i) *
                  ((christoffel E (fun j => ξ j / Real.sqrt (vecNormSq ξ)) i l : ℝ) : ℂ) *
                  F.uhat ξ l)).re := by ring
    have hΔc_nn : 0 ≤ Δ_clamped := by
      have hB_nn : 0 ≤ F.B_norm_sq := by
        rw [F.hB_plancherel]
        exact mul_nonneg (by positivity) (integral_nonneg fun ξ => by
          have hvn : 0 ≤ vecNormSq ξ := by
            unfold vecNormSq vecDot
            exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
          exact mul_nonneg hvn (sq_nonneg _))
      nlinarith [F.hK_pos]
    rw [div_le_iff₀ (by linarith [F.hK_pos, F.hP0_nonneg])]
    nlinarith [F.hP0_nonneg, hΔc_nn, hB_le]
  -- 4. Exact strict-gap iff via compactness of S2 and continuity of q
  have hS2_compact : IsCompact S2 := by
    have hclosed : IsClosed S2 := by
      have hcont : Continuous vecNormSq := by
        unfold vecNormSq vecDot
        fun_prop
      exact isClosed_singleton.preimage hcont
    have hbdd : Bornology.IsBounded S2 := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
      refine ⟨1, fun k hk => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hk1 : vecNormSq k = 1 := hk
      have hsq : (k i) ^ 2 ≤ 1 := by
        have : k i * k i ≤ ∑ j : Fin 3, k j * k j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (k j)) (Finset.mem_univ i)
        unfold vecNormSq vecDot at hk1
        nlinarith
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hq_cont : ContinuousOn q S2 := by
    have hΓ_cont : Continuous (christoffel E) := by
      apply continuous_matrix
      intro i l
      have hfn : (fun k : Fin 3 → ℝ => christoffel E k i l) =
          fun k => ∑ a : Fin 3, ∑ b : Fin 3,
            (symOuter (Pi.single i 1) k a b) *
              (∑ c : Fin 3, k c * E.C (symOuter (Pi.single l 1) (Pi.single c 1)) a b) := by
        ext k
        simp only [christoffel, Matrix.of_apply, frobInner]
        have hsym_k : symOuter (Pi.single l 1) k = ∑ c : Fin 3, k c • symOuter (Pi.single l 1) (Pi.single c 1) := by
          ext a b
          simp only [symOuter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Fin.sum_univ_three, Pi.single_apply]
          fin_cases l <;> fin_cases a <;> fin_cases b <;> simp <;> ring
        rw [hsym_k, map_sum]
        simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfn]
      unfold symOuter
      fun_prop
    have hinv_cont : ContinuousOn (fun k => (christoffel E k)⁻¹) S2 := by
      have hdet_ne : ∀ k ∈ S2, (christoffel E k).det ≠ 0 :=
        fun k hk => (christoffel_isUnit_det E (hS2_ne0 k hk) (hGamma k (hS2_ne0 k hk)).2).ne_zero
      have heq : Set.EqOn (fun k => (christoffel E k)⁻¹)
          (fun k => (christoffel E k).det⁻¹ • (christoffel E k).adjugate) S2 := by
        intro k _
        change (christoffel E k)⁻¹ = (christoffel E k).det⁻¹ • (christoffel E k).adjugate
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      refine ContinuousOn.congr ?_ heq
      have hdet_cont : ContinuousOn (fun k => (christoffel E k).det⁻¹) S2 :=
        (hΓ_cont.matrix_det).continuousOn.inv₀ hdet_ne
      have hadj_cont : Continuous (fun k => (christoffel E k).adjugate) := by
        apply continuous_matrix
        intro i j
        have hdet_row : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ =>
            (M.updateRow j (Pi.single i 1)).det) := by
          refine Continuous.matrix_det ?_
          apply continuous_matrix
          intro r c
          by_cases hr : r = j
          · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
          · simp [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)
        have hfn : (fun k : Fin 3 → ℝ => (christoffel E k).adjugate i j) =
            fun k => ((christoffel E k).updateRow j (Pi.single i 1)).det := by
          ext k; exact Matrix.adjugate_apply (christoffel E k) i j
        rw [hfn]
        exact hdet_row.comp hΓ_cont
      exact hdet_cont.smul hadj_cont.continuousOn
    unfold q vecDot
    have hsum_contOn : ∀ (f : Fin 3 → (Fin 3 → ℝ) → ℝ),
        (∀ a : Fin 3, ContinuousOn (f a) S2) → ContinuousOn (fun k => ∑ a : Fin 3, f a k) S2 := by
      intro f hf
      have hfn : (fun k => ∑ a : Fin 3, f a k) = fun k => f 0 k + f 1 k + f 2 k := by
        ext k; simp [Fin.sum_univ_three, add_assoc]
      rw [hfn]
      exact ((hf 0).add (hf 1)).add (hf 2)
    refine hsum_contOn
      (fun i k => (β.mulVec k i) * ((christoffel E k)⁻¹.mulVec (β.mulVec k) i))
      fun i => ContinuousOn.mul ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]
      exact hsum_contOn (fun j k => β i j * k j) (fun j => (continuous_const.mul (continuous_apply j)).continuousOn)
    · simp only [Matrix.mulVec, dotProduct]
      refine hsum_contOn
        (fun j k => (christoffel E k)⁻¹ i j * (∑ m : Fin 3, β j m * k m))
        fun j => ContinuousOn.mul ?_ ?_
      · exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hinv_cont
      · exact hsum_contOn (fun m k => β j m * k m) (fun m => (continuous_const.mul (continuous_apply m)).continuousOn)
  obtain ⟨kStar, hkStar_S2, hkStar_max⟩ := hS2_compact.exists_isMaxOn hS2_ne hq_cont
  have hsup_eq : sSup (q '' S2) = q kStar := by
    apply le_antisymm
    · refine csSup_le (hS2_ne.image q) ?_
      rintro y ⟨k, hk, rfl⟩
      exact hkStar_max hk
    · exact le_csSup hq_bdd ⟨kStar, hkStar_S2, rfl⟩
  have hstrict_iff : α ≠ 0 →
      (Δ_clamped < Δ_mat ↔ ¬ ∃ (v k : Fin 3 → ℝ), vecNormSq k = 1 ∧ α = symOuter v k) := by
    intro _
    have hlt_iff : Δ_clamped < Δ_mat ↔ q kStar < frobInner β α := by
      unfold Δ_clamped Δ_mat pointwiseCoupling
      rw [hsup_eq]
      exact mul_lt_mul_iff_right₀ (by positivity)
    rw [hlt_iff]
    constructor
    · rintro hlt ⟨v, k, hk1, hα_eq⟩
      have hk_S2 : k ∈ S2 := hk1
      have hk_ne : k ≠ 0 := hS2_ne0 k hk_S2
      have hΓv : (christoffel E k).mulVec v = β.mulVec k := by
        ext i
        have h1 : ((christoffel E k).mulVec v) i =
            vecDot (Pi.single i 1) ((christoffel E k).mulVec v) := by
          simp [vecDot, Pi.single_apply]
        rw [h1, christoffel_bilinear, ← hα_eq, hβα, frobInner_symOuter_symm _ k β hβ_symm]
        simp [vecDot, Pi.single_apply]
      have hunit := christoffel_isUnit_det E hk_ne (hGamma k hk_ne).2
      have hw_eq : (christoffel E k)⁻¹.mulVec (β.mulVec k) = v := by
        rw [← hΓv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      have hgap := hq_gap k hk_ne
      dsimp only at hgap
      rw [hw_eq, ← hα_eq, sub_self, map_zero] at hgap
      have h0_eq : frobInner 0 0 = 0 := by simp [frobInner]
      rw [h0_eq] at hgap
      have hqk_eq : q k = frobInner β α := by linarith
      have hmax : q k ≤ q kStar := hkStar_max hk_S2
      linarith
    · intro hno
      rcases lt_or_eq_of_le (hq_le kStar (hS2_ne0 kStar hkStar_S2)) with hlt | heq
      · exact hlt
      · exfalso
        apply hno
        set wStar := (christoffel E kStar)⁻¹.mulVec (β.mulVec kStar)
        have hgap := hq_gap kStar (hS2_ne0 kStar hkStar_S2)
        dsimp only at hgap
        rw [heq, sub_self] at hgap
        have hell := E.elliptic_lo (α - symOuter wStar kStar)
          (hα_symm.sub (symOuter_isSymm wStar kStar))
        have hnn : 0 ≤ frobNormSq (α - symOuter wStar kStar) := by
          unfold frobNormSq frobInner
          exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
        have hfn0 : frobNormSq (α - symOuter wStar kStar) = 0 := by nlinarith [E.hα_pos]
        have hsub0 : α - symOuter wStar kStar = 0 := (frobNormSq_eq_zero_iff _).mp hfn0
        exact ⟨wStar, kStar, hkStar_S2, sub_eq_zero.mp hsub0⟩
  -- 5. det α ≠ 0 → Δ_clamped < Δ_mat
  have hdet_strict : α.det ≠ 0 → Δ_clamped < Δ_mat := by
    intro hdet
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, Matrix.det_zero] at hdet; exact hdet rfl
    refine (hstrict_iff hα_ne).mpr ?_
    rintro ⟨v, k, _, hα_eq⟩
    rw [hα_eq, symOuter_det_zero] at hdet
    exact hdet rfl
  exact ⟨hGamma, hΔ_le, hFourier, hstrict_iff, hdet_strict⟩

/-- **Theorem 3.1(4a) Cubic Crystal Sum-of-Squares Identity and Clamped Ceiling (unconditional):** -/
theorem thm_law1_part4a_cubic (C11 C12 C44 α_L T₀ c_ε : ℝ)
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
        3 * (C11 + 2 * C12) * α_L ^ 2 * T₀ / c_ε) := by
  have _ := h3
  have hC11_gt_C12 : C12 < C11 := lt_of_le_of_lt (le_abs_self C12) h1
  have hC11_pos : 0 < C11 := lt_of_le_of_lt (abs_nonneg C12) h1
  have hsos : ∀ (v k : Fin 3 → ℝ), vecNormSq k = 1 →
      frobInner (symOuter v k) (cubicElasticityMap C11 C12 C44 (symOuter v k)) -
          C11 * (vecDot v k) ^ 2 =
        ((C11 - C12) / 2) * (vecNormSq v - (vecDot v k) ^ 2) +
        ((2 * C44 - (C11 - C12)) / 2) *
          ((v 0 * k 1 + v 1 * k 0) ^ 2 + (v 0 * k 2 + v 2 * k 0) ^ 2 +
            (v 1 * k 2 + v 2 * k 1) ^ 2) := by
    intro v k hk
    simp only [frobInner, symOuter, cubicElasticityMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Matrix.trace, Matrix.diag, vecDot, vecNormSq, Fin.sum_univ_three] at hk ⊢
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    linear_combination ((C11 - C12) / 2) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hk
  refine ⟨hsos, ?_, ?_⟩
  · intro v k hk
    have hEq := hsos v k hk
    have hcs : (vecDot v k) ^ 2 ≤ vecNormSq v := by
      simp only [vecNormSq, vecDot, Fin.sum_univ_three] at hk ⊢
      have hlag : (v 0 * k 0 + v 1 * k 1 + v 2 * k 2) ^ 2 +
          (v 0 * k 1 - v 1 * k 0) ^ 2 + (v 0 * k 2 - v 2 * k 0) ^ 2 +
          (v 1 * k 2 - v 2 * k 1) ^ 2 =
          (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) := by ring
      nlinarith [sq_nonneg (v 0 * k 1 - v 1 * k 0), sq_nonneg (v 0 * k 2 - v 2 * k 0),
        sq_nonneg (v 1 * k 2 - v 2 * k 1)]
    have ht1 : 0 ≤ ((C11 - C12) / 2) * (vecNormSq v - (vecDot v k) ^ 2) := by nlinarith
    have ht2 : 0 ≤ ((2 * C44 - (C11 - C12)) / 2) *
        ((v 0 * k 1 + v 1 * k 0) ^ 2 + (v 0 * k 2 + v 2 * k 0) ^ 2 +
          (v 1 * k 2 + v 2 * k 1) ^ 2) := by
      exact mul_nonneg (by linarith) (by positivity)
    linarith
  · intro hα
    have hα2 : 0 < α_L ^ 2 := sq_pos_of_ne_zero hα
    rw [div_lt_div_iff₀ (by positivity) hc]
    have hdiff : 3 * (C11 + 2 * C12) * α_L ^ 2 * T₀ * (c_ε * C11) -
        (C11 + 2 * C12) ^ 2 * α_L ^ 2 * T₀ * c_ε =
        2 * (C11 - C12) * (C11 + 2 * C12) * α_L ^ 2 * T₀ * c_ε := by ring
    have hpos : 0 < 2 * (C11 - C12) * (C11 + 2 * C12) * α_L ^ 2 * T₀ * c_ε := by
      have h1' : 0 < C11 - C12 := by linarith
      positivity
    linarith

/-- **Theorem 3.1(4b) Homogeneous Isotropic Corollary (unconditional):** -/
theorem thm_law1_part4b_isotropic (E ν α_L T₀ c_ε : ℝ)
    (hE : 0 < E) (hν_lo : -1 < ν) (hν_hi : ν < 1 / 2) (hT₀ : 0 < T₀) (hc : 0 < c_ε) :
    let β := isoElasticityMap E ν (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let Δ_mat := pointwiseCoupling T₀ c_ε β (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let Δ_E := zenerDeltaE E α_L T₀ c_ε
    Δ_mat = (3 / (1 - 2 * ν)) * Δ_E ∧
    (∀ x : Fin 3 → ℝ, symGrad uConf x = x 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    ((1 + ν) / ((1 - ν) * (1 - 2 * ν)) * Δ_E = (1 + ν) / (3 * (1 - ν)) * Δ_mat) ∧
    (α_L ≠ 0 → (1 + ν) / (3 * (1 - ν)) * Δ_mat < Δ_mat) := by
  dsimp only
  have h1p : 0 < 1 + ν := by linarith
  have h1m2 : 0 < 1 - 2 * ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  have hΔ_eq : pointwiseCoupling T₀ c_ε
        (isoElasticityMap E ν (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (3 / (1 - 2 * ν)) * zenerDeltaE E α_L T₀ c_ε := by
    unfold pointwiseCoupling zenerDeltaE isoElasticityMap cubicElasticityMap lameLambda lameMu
      frobInner
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero]
    have h1m2' : 1 - ν * 2 ≠ 0 := by linarith
    field_simp [h1p.ne', h1m2.ne', h1m2', hc.ne']
    ring
  refine ⟨hΔ_eq, ?_, ?_, ?_⟩
  · intro x
    exact thm_law1_part4a_uAniso 1 Matrix.isSymm_one x
  · rw [hΔ_eq]
    field_simp [h1m.ne', h1m2.ne']
  · intro hα
    rw [hΔ_eq]
    have hΔE_pos : 0 < zenerDeltaE E α_L T₀ c_ε := by
      unfold zenerDeltaE
      have : 0 < α_L ^ 2 := sq_pos_of_ne_zero hα
      positivity
    have hΔm_pos : 0 < (3 / (1 - 2 * ν)) * zenerDeltaE E α_L T₀ c_ε := by positivity
    have hfac_lt : (1 + ν) / (3 * (1 - ν)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith

end ThermoelasticDamping.Proofs

end