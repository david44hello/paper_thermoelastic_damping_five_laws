-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Non-Vacuous Compiled Witnesses for `ThermoelasticDamping.Defs`

Every structure and typed hypothesis interface in `ThermoelasticDamping.Defs` is witnessed here
by a concrete, nontrivial physical exemplar (`Δ > 0`, `λ₊ > 0`, `u ≠ 0`, `T₀ > 0`, etc.) proved
unconditionally from Lean's three standard axioms.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Filter

namespace ThermoelasticDamping.Witnesses

/-- Concrete unit isotropic elasticity tensor `ℂ_iso(E) = E` (with `α_C = β_C = 1`), realizing
the 3D cube sharpness medium of Theorem 5.1(4). -/
def unitElasticityTensor : ElasticityTensor3D where
  C := LinearMap.id
  α_C := 1
  β_C := 1
  hα_pos := by norm_num
  hαβ := le_rfl
  preserves_symm := fun _ h => h
  symm := fun _ _ _ _ => rfl
  elliptic_lo := fun E _ => by simp [frobNormSq]
  elliptic_hi := fun E _ => by simp [frobNormSq]

/-- Nontriviality witness: `unitElasticityTensor` has strictly positive coupling `Δ = 1` for
`β = α = e₁ ⊗ e₁`, `T₀ = c_ε = 1`. -/
theorem unitElasticityTensor_nontrivial :
    pointwiseCoupling 1 1 (symOuter (Pi.single 0 1) (Pi.single 0 1))
      (symOuter (Pi.single 0 1) (Pi.single 0 1)) = 1 := by
  simp [pointwiseCoupling, frobInner, symOuter, Fin.sum_univ_three]

private lemma add_one_ne_zero {s : ℂ} (hs : s.im ≠ 0 ∨ -1 < s.re) : s + 1 ≠ 0 := by
  intro h
  have hre : s.re + 1 = 0 := by simpa using congrArg Complex.re h
  have him : s.im = 0 := by simpa using congrArg Complex.im h
  rcases hs with h' | h'
  · exact h' him
  · linarith

private lemma clm_smul_id_apply (c x : ℂ) :
    (c • ContinuousLinearMap.id ℂ ℂ) x = c * x := rfl

private lemma clm_add_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f g : E →L[ℂ] F) (x : E) :
    (f + g) x = f x + g x := rfl

/-- Concrete 1-mode coupled thermoelastic Hilbert-space system on `Vu = ℂ`, `H = ℂ` with
`M = K_iso = B = I`, `P0 = 0`, `Δ_mat = 1`, `λ₊ = 1`, and resolvent `R(s) = (s + 1)⁻¹ I`
(Dirac spectral measure `‖x‖² δ₁`). -/
def singleModeCoupledSystem : CoupledThermoelasticSystem ℂ ℂ where
  M := ContinuousLinearMap.id ℂ ℂ
  K_iso := ContinuousLinearMap.id ℂ ℂ
  B := ContinuousLinearMap.id ℂ ℂ
  P0 := 0
  R := fun s => (s + 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  c0 := 1
  Δ_mat := 1
  lamPlus := 1
  hc0_pos := by norm_num
  hΔ_nonneg := by norm_num
  hlam_pos := by norm_num
  hM_sa := fun u v => by simp
  hM_nonneg := fun u => by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg ‖u‖
  hK_sa := fun u v => by simp
  hK_coerc := fun u => by
    rw [one_mul, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re, le_refl]
  hB_ceiling := fun u => by
    rw [one_mul, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re, le_refl]
  hP0_sa := fun _ _ => by simp
  hP0_idem := fun _ => by simp
  specMeas := fun x => ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac (1 : ℝ)
  hspec_finite := fun _ => ⟨by simp⟩
  hspec_supp := fun _ => by simp [Measure.dirac_apply' _ measurableSet_Iio]
  hspec_mass := fun _ => by simp
  hR_P0 := fun _ _ => by simp
  hP0_R := fun _ _ => by simp
  hR_adj := fun s x y => by
    rw [clm_smul_id_apply, clm_smul_id_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, map_inv₀, map_add, map_one, RCLike.star_def]
    ring
  hR_quad := fun s x _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg ‖x‖), integral_dirac,
      Complex.real_smul, clm_smul_id_apply, smul_eq_mul, RCLike.inner_apply]
    have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * starRingEnd ℂ x := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    simp only [Complex.ofReal_one, div_eq_mul_inv]
    ring
  hR_norm_sq := fun s x _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg ‖x‖), integral_dirac, smul_eq_mul,
      clm_smul_id_apply, norm_mul, norm_inv, mul_pow, inv_pow, Complex.ofReal_one, one_div]
    ring
  hR_resolvent := fun s t x hs ht => by
    have hs1 : s + 1 ≠ 0 := add_one_ne_zero hs
    have ht1 : t + 1 ≠ 0 := add_one_ne_zero ht
    simp only [clm_smul_id_apply, smul_eq_mul]
    field_simp [hs1, ht1]
    ring
  hR_limit_zero := fun x => by
    have h : Tendsto (fun s : ℂ => s * ((s + 1)⁻¹ * x)) (nhds 0)
        (nhds (0 * ((0 + 1)⁻¹ * x))) := by
      apply Tendsto.mul tendsto_id
      apply Tendsto.mul _ tendsto_const_nhds
      exact (tendsto_id.add tendsto_const_nhds).inv₀ (by norm_num)
    simpa only [clm_smul_id_apply, smul_eq_mul, zero_mul] using h
  hR_cont_diff := fun s hs => by
    have hs1 : s + 1 ≠ 0 := add_one_ne_zero hs
    have h1 : HasDerivAt (fun z : ℂ => (z + 1)⁻¹) (-(1 : ℂ) / (s + 1) ^ 2) s := by
      have hadd : HasDerivAt (fun z : ℂ => z + 1) 1 s := (hasDerivAt_id s).add_const (1 : ℂ)
      convert hadd.inv hs1 using 1
    have h2 : HasDerivAt (fun z : ℂ => (z + 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        ((-(1 : ℂ) / (s + 1) ^ 2) • ContinuousLinearMap.id ℂ ℂ) s :=
      h1.smul_const (ContinuousLinearMap.id ℂ ℂ)
    have hder : (-(1 : ℂ) / (s + 1) ^ 2) • ContinuousLinearMap.id ℂ ℂ =
        -(((s + 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ).comp
          ((s + 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ)) := by
      apply ContinuousLinearMap.ext
      intro z
      change (-(1 : ℂ) / (s + 1) ^ 2) * z = -((s + 1)⁻¹ * ((s + 1)⁻¹ * z))
      field_simp [hs1]
    rwa [hder] at h2

/-- Nontriviality witness: `singleModeCoupledSystem` has `Δ_diss(1) = 1 > 0`. -/
theorem singleModeCoupledSystem_nontrivial :
    relaxStrength ((inner ℂ (1 : ℂ) (singleModeCoupledSystem.K0plus 1)).re)
      (singleModeCoupledSystem.modeMeas 1) = 1 := by
  have hK : (inner ℂ (1 : ℂ) (singleModeCoupledSystem.K0plus 1)).re = 1 := by
    rw [CoupledThermoelasticSystem.K0plus, clm_add_apply', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change (inner ℂ (1 : ℂ) ((1 : ℂ) + (ContinuousLinearMap.id ℂ ℂ).adjoint ((0 : ℂ →L[ℂ] ℂ) 1))).re = 1
    simp
  have hm : ((singleModeCoupledSystem.modeMeas 1) Set.univ).toReal = 1 := by
    rw [CoupledThermoelasticSystem.modeMeas, singleModeCoupledSystem.hspec_mass]
    change ‖(1 : ℂ) - (0 : ℂ)‖ ^ 2 = 1
    simp
  rw [relaxStrength, hK, hm, div_one]

/-- Concrete real variational thermal system on `ℝ` with `E_primal(ψ) = ψ²`, `E_dual(q) = q²`,
`div_b(q) = -q`, `IsGradFlux χ w ↔ w = χ`, `K_iso(u) = u²`, `B_op = id`, `T₀ = 1`. -/
def scalarVariationalThermalData : RealVariationalThermalData ℝ ℝ ℝ ℝ where
  T₀ := 1
  hT₀_pos := by norm_num
  E_primal := LinearMap.mul ℝ ℝ
  E_dual := LinearMap.mul ℝ ℝ
  emb := LinearMap.id
  div_b := -LinearMap.id
  IsGradFlux := fun χ w => w = χ
  K_iso := LinearMap.mul ℝ ℝ
  B_op := LinearMap.id
  hEp_symm := fun ψ φ => mul_comm ψ φ
  hEp_nonneg := fun ψ => mul_self_nonneg ψ
  hEd_symm := fun p q => mul_comm p q
  hEd_pos := fun q hq => mul_self_pos.mpr hq
  hemb_inj := Function.injective_id
  hK_symm := fun u v => mul_comm u v
  hK_pos := fun u hu => mul_self_pos.mpr hu
  hGreenYoung := fun χ w => by
    simp only [LinearMap.id_apply, LinearMap.neg_apply, LinearMap.mul_apply',
      RCLike.inner_apply, conj_trivial, neg_mul, neg_neg]
    nlinarith [sq_nonneg (χ - w)]
  hGreenYoung_eq := fun χ w => by
    simp only [LinearMap.id_apply, LinearMap.neg_apply, LinearMap.mul_apply',
      RCLike.inner_apply, conj_trivial, neg_mul, neg_neg]
    constructor
    · intro h
      have hsq : (w - χ) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro h; subst h; ring
  hDual_gradFlux := fun _ _ h => by subst h; rfl
  hIsGradFlux_unique := fun _ _ _ h1 h2 => h1.trans h2.symm

/-- Concrete Payne–Weinberger witness on the unit cube `(0, 1)³` (`d = √3`, `λ₁^N = π² ≥ π²/3`). -/
def unitCubePayneWeinberger : PayneWeinbergerInput where
  d := Real.sqrt 3
  lam1N := Real.pi ^ 2
  hd_pos := Real.sqrt_pos.mpr (by norm_num)
  hPW := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    linarith

/-- Concrete 3D Faber–Krahn witness on the unit ball `B_1` (`vol = 4π/3`, `λ₁^D = π²`). -/
def unitBallFaberKrahn : FaberKrahnInput where
  vol := 4 * Real.pi / 3
  lam1D := Real.pi ^ 2
  hvol_pos := by positivity
  hFK := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : 4 * Real.pi / (3 * (4 * Real.pi / 3)) = 1 := by field_simp [hpi]
    rw [h1, Real.one_rpow, mul_one]

end ThermoelasticDamping.Witnesses

end
