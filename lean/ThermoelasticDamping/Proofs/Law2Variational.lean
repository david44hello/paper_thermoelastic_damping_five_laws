-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theorem 4.1 (`thm:law2`): Zero-Duality-Gap Complementary Dirichlet–Thomson Variational Principles

Proves unconditionally from Lean's three standard axioms:
1. `pointwise_young_core`: Concrete pointwise Young inequality for symmetric positive-definite
   conductivity tensors and positive boundary/interfacial conductances (underpinning `eq:green_young`).
2. `thm_law2A_fixed_displacement`: Law 2A weak duality, exact zero duality gap, unique attainment
   of both upper minimizer and lower maximizer, and complex additivity `W_diss(u_R + i u_I)`.
3. `thm_law2B_fully_coupled`: Law 2B fully coupled force-driven quasistatic weak duality, exact
   zero duality gap, unique attainment via Korn coercivity + `c_ε > 0`, and the exact all-frequency
   adiabatic ceiling `W_diss^{full}(ω; f) ≤ (1 / (2 T₀)) E_primal(θ_ad(u_ad))`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace ThermoelasticDamping.Proofs

private lemma vecDot_comm (u v : Fin 3 → ℝ) : vecDot u v = vecDot v u := by
  simp only [vecDot]; congr 1; ext i; ring

private lemma vecDot_add_left (u v w : Fin 3 → ℝ) :
    vecDot (u + v) w = vecDot u w + vecDot v w := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma vecDot_sub_left (u v w : Fin 3 → ℝ) :
    vecDot (u - v) w = vecDot u w - vecDot v w := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma vecDot_sub_right (u v w : Fin 3 → ℝ) :
    vecDot u (v - w) = vecDot u v - vecDot u w := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma vecDot_mulVec_symm (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : K.IsSymm)
    (u v : Fin 3 → ℝ) :
    vecDot u (K.mulVec v) = vecDot v (K.mulVec u) := by
  simp only [vecDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : K i j = K j i := by simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun hK j) i
  rw [hij]; ring

/-- **Concrete Pointwise Young Inequality (`eq:green_young` core, unconditional):**
For any symmetric positive-definite `3 × 3` matrix `K` (`vᵀ K v > 0` for `v ≠ 0`) with inverse
`K⁻¹`, and any scalar `G > 0`:
`(1/2) (aᵀ K a) + (1/2) (bᵀ K⁻¹ b) ≥ a · b` (with equality iff `b = K a`), and
`(1/2) G x² + (1/2) G⁻¹ y² ≥ -x y` (with equality iff `y = -G x`). -/
theorem pointwise_young_core (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hK_symm : K.IsSymm) (hK_pos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < vecDot v (K.mulVec v))
    (G : ℝ) (hG : 0 < G) :
    (∀ a b : Fin 3 → ℝ,
      vecDot a b ≤ (1 / 2) * vecDot a (K.mulVec a) + (1 / 2) * vecDot b (K⁻¹.mulVec b) ∧
      ((1 / 2) * vecDot a (K.mulVec a) + (1 / 2) * vecDot b (K⁻¹.mulVec b) = vecDot a b ↔
        b = K.mulVec a)) ∧
    (∀ x y : ℝ,
      -(x * y) ≤ (1 / 2) * G * x ^ 2 + (1 / 2) * G⁻¹ * y ^ 2 ∧
      ((1 / 2) * G * x ^ 2 + (1 / 2) * G⁻¹ * y ^ 2 = -(x * y) ↔ y = -(G * x))) := by
  have hK_inj : Function.Injective K.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := hK_pos v hne
    have h0 : K.mulVec v = 0 := hv
    rw [h0] at hpos
    simp [vecDot] at hpos
  have hdet : IsUnit K.det := by
    have hinj : Function.Injective K.mulVec := fun x y hxy => hK_inj hxy
    have hu : IsUnit K := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact (Matrix.isUnit_iff_isUnit_det K).mp hu
  have hKKinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hdet
  have hKinvK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hdet
  have hK_nonneg : ∀ v : Fin 3 → ℝ, 0 ≤ vecDot v (K.mulVec v) := fun v => by
    by_cases hv : v = 0
    · subst hv; simp [vecDot]
    · exact (hK_pos v hv).le
  constructor
  · intro a b
    let c : Fin 3 → ℝ := K⁻¹.mulVec b
    have hKc : K.mulVec c = b := by
      change K.mulVec (K⁻¹.mulVec b) = b
      rw [Matrix.mulVec_mulVec, hKKinv, Matrix.one_mulVec]
    have hquad : (1 / 2) * vecDot a (K.mulVec a) + (1 / 2) * vecDot b (K⁻¹.mulVec b) - vecDot a b =
        (1 / 2) * vecDot (a - c) (K.mulVec (a - c)) := by
      have h1 : K.mulVec (a - c) = K.mulVec a - b := by
        rw [Matrix.mulVec_sub, hKc]
      rw [h1, vecDot_sub_left, vecDot_sub_right, vecDot_sub_right]
      have hsym : vecDot c (K.mulVec a) = vecDot a b := by
        rw [vecDot_mulVec_symm K hK_symm, hKc]
      have hcb : vecDot c b = vecDot b (K⁻¹.mulVec b) := by
        rw [vecDot_comm]
      rw [hsym, hcb]; ring
    constructor
    · linarith [hK_nonneg (a - c)]
    · constructor
      · intro heq
        have hne : vecDot (a - c) (K.mulVec (a - c)) = 0 := by linarith
        have hac : a - c = 0 := by
          by_contra hnz
          linarith [hK_pos (a - c) hnz]
        have ha : a = c := sub_eq_zero.mp hac
        rw [ha, hKc]
      · intro hb
        have hc_eq : c = a := by
          change K⁻¹.mulVec b = a
          rw [hb, Matrix.mulVec_mulVec, hKinvK, Matrix.one_mulVec]
        have hz : vecDot (a - c) (K.mulVec (a - c)) = 0 := by
          rw [hc_eq, sub_self, Matrix.mulVec_zero]
          simp [vecDot]
        linarith
  · intro x y
    have hsq : (1 / 2) * G * x ^ 2 + (1 / 2) * G⁻¹ * y ^ 2 - (-(x * y)) =
        (1 / 2) * G⁻¹ * (y + G * x) ^ 2 := by
      field_simp [hG.ne']; ring
    have hGinv : 0 < G⁻¹ := inv_pos.mpr hG
    constructor
    · nlinarith [sq_nonneg (y + G * x)]
    · constructor
      · intro heq
        have h0 : (y + G * x) ^ 2 = 0 := by nlinarith
        linarith [sq_eq_zero_iff.mp h0]
      · intro hy
        have hzero : y + G * x = 0 := by linarith
        rw [hzero] at hsq
        nlinarith

private lemma neg_E_primal {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2) (x : Vth) :
    D.E_primal (-x) (-x) = D.E_primal x x := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

private lemma neg_E_dual {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2) (q : Wq) :
    D.E_dual (-q) (-q) = D.E_dual q q := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- **Theorem 4.1(1) Law 2A — Fixed-Displacement Harmonic Dissipation:** -/
theorem thm_law2A_fixed_displacement {Vu Vth Wq L2 : Type*}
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
      law2ALower D ω s_u φ p = W_star → φ = -θ_I ∧ p = q_R) := by
  intro W_star
  have hDual_qR : D.E_dual q_R q_R = D.E_primal θ_R θ_R :=
    (D.hDual_gradFlux (-θ_R) q_R hqR_flux).trans (neg_E_primal D θ_R)
  have hDual_qI : D.E_dual q_I q_I = D.E_primal θ_I θ_I :=
    (D.hDual_gradFlux (-θ_I) q_I hqI_flux).trans (neg_E_primal D θ_I)
  have hadm_up : D.div_b q_I = ω • (D.emb (-θ_R) - s_u) := by
    rw [hqI_div, map_neg, smul_sub, smul_neg, smul_add]; abel
  have hadm_lo : D.div_b q_R = -(ω • D.emb (-θ_I)) := by
    rw [hqR_div, map_neg, smul_neg, neg_neg]
  have hup_star : law2Upper D (-θ_R) q_I = W_star := by
    simp only [law2Upper, W_star, neg_E_primal, hDual_qI]
  -- Core Green–Young equality at the exact solution
  have hGY_R : (1 / 2) * D.E_primal (-θ_R) (-θ_R) + (1 / 2) * D.E_dual q_R q_R =
      -inner ℝ (D.emb (-θ_R)) (D.div_b q_R) :=
    (D.hGreenYoung_eq (-θ_R) q_R).mpr hqR_flux
  have hGY_I : (1 / 2) * D.E_primal (-θ_I) (-θ_I) + (1 / 2) * D.E_dual q_I q_I =
      -inner ℝ (D.emb (-θ_I)) (D.div_b q_I) :=
    (D.hGreenYoung_eq (-θ_I) q_I).mpr hqI_flux
  have hsum_eq : W_star + W_star = ω * inner ℝ s_u (D.emb (-θ_I)) := by
    have h1 : D.E_primal θ_R θ_R = -inner ℝ (D.emb (-θ_R)) (D.div_b q_R) := by
      rw [← hGY_R, neg_E_primal, hDual_qR]; ring
    have h2 : D.E_primal θ_I θ_I = -inner ℝ (D.emb (-θ_I)) (D.div_b q_I) := by
      rw [← hGY_I, neg_E_primal, hDual_qI]; ring
    have hcomb : W_star + W_star =
        -inner ℝ (D.emb (-θ_R)) (D.div_b q_R) - inner ℝ (D.emb (-θ_I)) (D.div_b q_I) := by
      simp only [W_star]; linarith
    rw [hcomb, hadm_lo, hadm_up, inner_neg_right, inner_smul_right, inner_smul_right,
      inner_sub_right, real_inner_comm (D.emb (-θ_I)) (D.emb (-θ_R)),
      real_inner_comm (D.emb (-θ_I)) s_u]
    ring
  have hlo_star : law2ALower D ω s_u (-θ_I) q_R = W_star := by
    simp only [law2ALower, neg_E_primal, hDual_qR]
    simp only [W_star] at hsum_eq ⊢
    linarith
  -- Master weak-duality gap formula for any admissible pair
  have hgap : ∀ (ψ : Vth) (q : Wq) (φ : Vth) (p : Wq),
      D.div_b q = ω • (D.emb ψ - s_u) → D.div_b p = -(ω • D.emb φ) →
      law2Upper D ψ q - law2ALower D ω s_u φ p =
        ((1 / 2) * D.E_primal ψ ψ + (1 / 2) * D.E_dual p p + inner ℝ (D.emb ψ) (D.div_b p)) +
        ((1 / 2) * D.E_primal φ φ + (1 / 2) * D.E_dual q q + inner ℝ (D.emb φ) (D.div_b q)) := by
    intro ψ q φ p hq hp
    simp only [law2Upper, law2ALower]
    rw [hp, hq, inner_neg_right, inner_smul_right, inner_smul_right, inner_sub_right,
      real_inner_comm (D.emb φ) (D.emb ψ), real_inner_comm (D.emb φ) s_u]
    ring
  refine ⟨hadm_up, hadm_lo, hup_star, hlo_star, ?_, ?_, ?_, ?_⟩
  · intro ψ q hq
    have hg := hgap ψ q (-θ_I) q_R hq hadm_lo
    rw [hlo_star] at hg
    have h1 := D.hGreenYoung ψ q_R
    have h2 := D.hGreenYoung (-θ_I) q
    linarith
  · intro φ p hp
    have hg := hgap (-θ_R) q_I φ p hadm_up hp
    rw [hup_star] at hg
    have h1 := D.hGreenYoung (-θ_R) p
    have h2 := D.hGreenYoung φ q_I
    linarith
  · intro ψ q hq heq
    have hg := hgap ψ q (-θ_I) q_R hq hadm_lo
    rw [hlo_star, heq, sub_self] at hg
    have h1 := D.hGreenYoung ψ q_R
    have h2 := D.hGreenYoung (-θ_I) q
    have heq2 : (1 / 2) * D.E_primal (-θ_I) (-θ_I) + (1 / 2) * D.E_dual q q =
        -inner ℝ (D.emb (-θ_I)) (D.div_b q) := by linarith
    have hq_eq : q = q_I :=
      D.hIsGradFlux_unique (-θ_I) q q_I ((D.hGreenYoung_eq (-θ_I) q).mp heq2) hqI_flux
    have hψ_eq : ψ = -θ_R := by
      have hdiv_eq : ω • (D.emb ψ - s_u) = ω • (D.emb (-θ_R) - s_u) := by
        rw [← hq, hq_eq, hadm_up]
      have hsub : D.emb ψ - s_u = D.emb (-θ_R) - s_u := smul_right_injective L2 hω.ne' hdiv_eq
      exact D.hemb_inj (sub_left_inj.mp hsub)
    exact ⟨hψ_eq, hq_eq⟩
  · intro φ p hp heq
    have hg := hgap (-θ_R) q_I φ p hadm_up hp
    rw [hup_star, heq, sub_self] at hg
    have h1 := D.hGreenYoung (-θ_R) p
    have h2 := D.hGreenYoung φ q_I
    have heq1 : (1 / 2) * D.E_primal (-θ_R) (-θ_R) + (1 / 2) * D.E_dual p p =
        -inner ℝ (D.emb (-θ_R)) (D.div_b p) := by linarith
    have hp_eq : p = q_R :=
      D.hIsGradFlux_unique (-θ_R) p q_R ((D.hGreenYoung_eq (-θ_R) p).mp heq1) hqR_flux
    have hφ_eq : φ = -θ_I := by
      have hdiv_eq : -(ω • D.emb φ) = -(ω • D.emb (-θ_I)) := by
        rw [← hp, hp_eq, hadm_lo]
      have hsm : ω • D.emb φ = ω • D.emb (-θ_I) := neg_inj.mp hdiv_eq
      exact D.hemb_inj (smul_right_injective L2 hω.ne' hsm)
    exact ⟨hφ_eq, hp_eq⟩

/-- **Theorem 4.1(1) Complex Displacement Additivity (unconditional):** -/
theorem thm_law2A_complex_additivity {Vu : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    (Kpp : Vu →ₗ[ℝ] Vu →ₗ[ℝ] ℝ) (hKpp_symm : ∀ u v, Kpp u v = Kpp v u) (u_R u_I : Vu) :
    (Kpp u_R u_R + Kpp u_I u_I) + (Kpp u_R u_I - Kpp u_I u_R) = Kpp u_R u_R + Kpp u_I u_I := by
  rw [hKpp_symm u_R u_I, sub_self, add_zero]

/-- **Theorem 4.1(2) Law 2B — Fully Coupled Force-Driven Quasistatic / Levin FDT Dissipation:** -/
theorem thm_law2B_fully_coupled {Vu Vth Wq L2 : Type*}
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
      W_full ≤ (1 / 2) * D.E_primal θ_ad θ_ad) := by
  intro W_full
  have hDual_qR : D.E_dual q_R q_R = D.E_primal θ_R θ_R :=
    (D.hDual_gradFlux (-θ_R) q_R hqR_flux).trans (neg_E_primal D θ_R)
  have hDual_qI : D.E_dual q_I q_I = D.E_primal θ_I θ_I :=
    (D.hDual_gradFlux (-θ_I) q_I hqI_flux).trans (neg_E_primal D θ_I)
  have hadm_up_m : ∀ v : Vu, D.K_iso u_R v + inner ℝ (D.B_op v) (D.emb (-θ_R)) = f v := by
    intro v; rw [map_neg, inner_neg_right, ← sub_eq_add_neg]; exact hmech_R v
  have hadm_up_d : D.div_b q_I = ω • (D.emb (-θ_R) - D.T₀ • D.B_op u_R) := by
    rw [hqI_div, map_neg, smul_sub, smul_neg, smul_add]; abel
  have hadm_lo_m : ∀ v : Vu, D.K_iso (-u_I) v - inner ℝ (D.B_op v) (D.emb (-θ_I)) = 0 := by
    intro v
    have h := hmech_I v
    rw [map_neg, LinearMap.neg_apply, map_neg, inner_neg_right]; linarith
  have hadm_lo_d : D.div_b q_R = -(ω • (D.emb (-θ_I) + D.T₀ • D.B_op (-u_I))) := by
    rw [hqR_div, map_neg, map_neg, smul_neg, ← neg_add, smul_neg, neg_neg]
  have hup_star : law2Upper D (-θ_R) q_I = W_full := by
    simp only [law2Upper, W_full, neg_E_primal, hDual_qI]
  -- Master weak-duality gap formula for any admissible pair
  have hgap : ∀ (u₁ : Vu) (ψ : Vth) (q : Wq) (u₂ : Vu) (φ : Vth) (p : Wq),
      (∀ v, D.K_iso u₁ v + inner ℝ (D.B_op v) (D.emb ψ) = f v) →
      D.div_b q = ω • (D.emb ψ - D.T₀ • D.B_op u₁) →
      (∀ v, D.K_iso u₂ v - inner ℝ (D.B_op v) (D.emb φ) = 0) →
      D.div_b p = -(ω • (D.emb φ + D.T₀ • D.B_op u₂)) →
      law2Upper D ψ q - law2BLower D ω f u₂ φ p =
        ((1 / 2) * D.E_primal ψ ψ + (1 / 2) * D.E_dual p p + inner ℝ (D.emb ψ) (D.div_b p)) +
        ((1 / 2) * D.E_primal φ φ + (1 / 2) * D.E_dual q q + inner ℝ (D.emb φ) (D.div_b q)) := by
    intro u₁ ψ q u₂ φ p hm1 hq hm2 hp
    have h1 : inner ℝ (D.emb ψ) (D.B_op u₂) = f u₂ - D.K_iso u₁ u₂ := by
      rw [real_inner_comm]; linarith [hm1 u₂]
    have h2 : inner ℝ (D.emb φ) (D.B_op u₁) = D.K_iso u₂ u₁ := by
      rw [real_inner_comm]; linarith [hm2 u₁]
    have hsym : D.K_iso u₁ u₂ = D.K_iso u₂ u₁ := D.hK_symm u₁ u₂
    simp only [law2Upper, law2BLower]
    rw [hp, hq, inner_neg_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm (D.emb φ) (D.emb ψ), h1, h2, hsym]
    ring
  have hGY_R : (1 / 2) * D.E_primal (-θ_R) (-θ_R) + (1 / 2) * D.E_dual q_R q_R +
      inner ℝ (D.emb (-θ_R)) (D.div_b q_R) = 0 := by
    have := (D.hGreenYoung_eq (-θ_R) q_R).mpr hqR_flux; linarith
  have hGY_I : (1 / 2) * D.E_primal (-θ_I) (-θ_I) + (1 / 2) * D.E_dual q_I q_I +
      inner ℝ (D.emb (-θ_I)) (D.div_b q_I) = 0 := by
    have := (D.hGreenYoung_eq (-θ_I) q_I).mpr hqI_flux; linarith
  have hlo_star : law2BLower D ω f (-u_I) (-θ_I) q_R = W_full := by
    have hg := hgap u_R (-θ_R) q_I (-u_I) (-θ_I) q_R hadm_up_m hadm_up_d hadm_lo_m hadm_lo_d
    rw [hup_star, hGY_R, hGY_I] at hg
    linarith
  have hpow : W_full = (1 / 2) * ω * D.T₀ * f (-u_I) := by
    have hl : law2BLower D ω f (-u_I) (-θ_I) q_R = ω * D.T₀ * f (-u_I) - W_full := by
      simp only [law2BLower, W_full, neg_E_primal, hDual_qR]; ring
    linarith
  have hup_le : ∀ (u₁ : Vu) (ψ : Vth) (q : Wq),
      (∀ v : Vu, D.K_iso u₁ v + inner ℝ (D.B_op v) (D.emb ψ) = f v) →
      D.div_b q = ω • (D.emb ψ - D.T₀ • D.B_op u₁) →
      W_full ≤ law2Upper D ψ q := by
    intro u₁ ψ q hm1 hq
    have hg := hgap u₁ ψ q (-u_I) (-θ_I) q_R hm1 hq hadm_lo_m hadm_lo_d
    rw [hlo_star] at hg
    linarith [D.hGreenYoung ψ q_R, D.hGreenYoung (-θ_I) q]
  refine ⟨hpow, hup_star, hlo_star, hup_le, ?_, ?_, ?_, ?_⟩
  · intro u₂ φ p hm2 hp
    have hg := hgap u_R (-θ_R) q_I u₂ φ p hadm_up_m hadm_up_d hm2 hp
    rw [hup_star] at hg
    linarith [D.hGreenYoung (-θ_R) p, D.hGreenYoung φ q_I]
  · intro u₁ ψ q hm1 hq heq
    have hg := hgap u₁ ψ q (-u_I) (-θ_I) q_R hm1 hq hadm_lo_m hadm_lo_d
    rw [hlo_star, heq, sub_self] at hg
    have h1 := D.hGreenYoung ψ q_R
    have h2 := D.hGreenYoung (-θ_I) q
    have hq_eq : q = q_I := by
      have heq2 : (1 / 2) * D.E_primal (-θ_I) (-θ_I) + (1 / 2) * D.E_dual q q =
          -inner ℝ (D.emb (-θ_I)) (D.div_b q) := by linarith
      exact D.hIsGradFlux_unique (-θ_I) q q_I ((D.hGreenYoung_eq (-θ_I) q).mp heq2) hqI_flux
    let δu : Vu := u₁ - u_R
    let δψ : Vth := ψ - (-θ_R)
    have hδm : D.K_iso δu δu + inner ℝ (D.B_op δu) (D.emb δψ) = 0 := by
      have hsub : (D.K_iso u₁ δu - D.K_iso u_R δu) +
          (inner ℝ (D.B_op δu) (D.emb ψ) - inner ℝ (D.B_op δu) (D.emb (-θ_R))) = 0 := by
        linarith [hm1 δu, hadm_up_m δu]
      have hlin : D.K_iso δu δu = D.K_iso u₁ δu - D.K_iso u_R δu :=
        congrArg (fun g => g δu) (map_sub D.K_iso u₁ u_R)
      have hlin2 : inner ℝ (D.B_op δu) (D.emb δψ) =
          inner ℝ (D.B_op δu) (D.emb ψ) - inner ℝ (D.B_op δu) (D.emb (-θ_R)) := by
        simp only [δψ, map_sub, inner_sub_right]
      linarith
    have hδd : D.emb δψ = D.T₀ • D.B_op δu := by
      have hdiv : ω • (D.emb ψ - D.T₀ • D.B_op u₁) = ω • (D.emb (-θ_R) - D.T₀ • D.B_op u_R) := by
        rw [← hq, hq_eq, hadm_up_d]
      have hsub : D.emb ψ - D.T₀ • D.B_op u₁ = D.emb (-θ_R) - D.T₀ • D.B_op u_R :=
        smul_right_injective L2 hω.ne' hdiv
      have h0 : (D.emb ψ - D.emb (-θ_R)) - D.T₀ • (D.B_op u₁ - D.B_op u_R) = 0 := by
        rw [smul_sub]
        have h1 : (D.emb ψ - D.T₀ • D.B_op u₁) - (D.emb (-θ_R) - D.T₀ • D.B_op u_R) = 0 :=
          sub_eq_zero.mpr hsub
        rw [← h1]; abel
      rw [← map_sub, ← map_sub] at h0
      exact sub_eq_zero.mp h0
    have hsum0 : D.K_iso δu δu + D.T₀⁻¹ * ‖D.emb δψ‖ ^ 2 = 0 := by
      have hB : D.B_op δu = D.T₀⁻¹ • D.emb δψ := by
        rw [hδd, smul_smul, inv_mul_cancel₀ D.hT₀_pos.ne', one_smul]
      rw [hB, inner_smul_left, real_inner_self_eq_norm_sq] at hδm
      simpa using hδm
    have hK_nn : 0 ≤ D.K_iso δu δu := by
      by_cases h : δu = 0
      · rw [h]; simp
      · exact (D.hK_pos δu h).le
    have hnorm_nn : 0 ≤ D.T₀⁻¹ * ‖D.emb δψ‖ ^ 2 := mul_nonneg (inv_nonneg.mpr D.hT₀_pos.le) (sq_nonneg _)
    have hδu0 : δu = 0 := by
      by_contra hne
      linarith [D.hK_pos δu hne]
    have hδψ0 : δψ = 0 := by
      have hsq0 : ‖D.emb δψ‖ ^ 2 = 0 := by
        have h1 : D.T₀⁻¹ * ‖D.emb δψ‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero D.hT₀_pos.ne')
      have he0 : D.emb δψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact D.hemb_inj (by rw [he0, map_zero])
    exact ⟨sub_eq_zero.mp hδu0, sub_eq_zero.mp hδψ0, hq_eq⟩
  · intro u₂ φ p hm2 hp heq
    have hg := hgap u_R (-θ_R) q_I u₂ φ p hadm_up_m hadm_up_d hm2 hp
    rw [hup_star, heq, sub_self] at hg
    have h1 := D.hGreenYoung (-θ_R) p
    have h2 := D.hGreenYoung φ q_I
    have hp_eq : p = q_R := by
      have heq1 : (1 / 2) * D.E_primal (-θ_R) (-θ_R) + (1 / 2) * D.E_dual p p =
          -inner ℝ (D.emb (-θ_R)) (D.div_b p) := by linarith
      exact D.hIsGradFlux_unique (-θ_R) p q_R ((D.hGreenYoung_eq (-θ_R) p).mp heq1) hqR_flux
    let δu : Vu := u₂ - (-u_I)
    let δφ : Vth := φ - (-θ_I)
    have hδm : D.K_iso δu δu - inner ℝ (D.B_op δu) (D.emb δφ) = 0 := by
      have hsub : (D.K_iso u₂ δu - D.K_iso (-u_I) δu) -
          (inner ℝ (D.B_op δu) (D.emb φ) - inner ℝ (D.B_op δu) (D.emb (-θ_I))) = 0 := by
        linarith [hm2 δu, hadm_lo_m δu]
      have hlin : D.K_iso δu δu = D.K_iso u₂ δu - D.K_iso (-u_I) δu :=
        congrArg (fun g => g δu) (map_sub D.K_iso u₂ (-u_I))
      have hlin2 : inner ℝ (D.B_op δu) (D.emb δφ) =
          inner ℝ (D.B_op δu) (D.emb φ) - inner ℝ (D.B_op δu) (D.emb (-θ_I)) := by
        simp only [δφ, map_sub, inner_sub_right]
      linarith
    have hδd : D.emb δφ = -(D.T₀ • D.B_op δu) := by
      have hdiv : -(ω • (D.emb φ + D.T₀ • D.B_op u₂)) =
          -(ω • (D.emb (-θ_I) + D.T₀ • D.B_op (-u_I))) := by
        rw [← hp, hp_eq, hadm_lo_d]
      have hsm := smul_right_injective L2 hω.ne' (neg_inj.mp hdiv)
      have h0 : (D.emb φ - D.emb (-θ_I)) + D.T₀ • (D.B_op u₂ - D.B_op (-u_I)) = 0 := by
        rw [smul_sub]
        have : (D.emb φ + D.T₀ • D.B_op u₂) - (D.emb (-θ_I) + D.T₀ • D.B_op (-u_I)) = 0 :=
          sub_eq_zero.mpr hsm
        abel_nf at this ⊢; exact this
      rw [← map_sub, ← map_sub] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hsum0 : D.K_iso δu δu + D.T₀⁻¹ * ‖D.emb δφ‖ ^ 2 = 0 := by
      have hB : D.B_op δu = -(D.T₀⁻¹ • D.emb δφ) := by
        rw [hδd, smul_neg, smul_smul, inv_mul_cancel₀ D.hT₀_pos.ne', one_smul, neg_neg]
      rw [hB, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq] at hδm
      simp only [sub_neg_eq_add, conj_trivial] at hδm
      exact hδm
    have hK_nn : 0 ≤ D.K_iso δu δu := by
      by_cases h : δu = 0
      · rw [h]; simp
      · exact (D.hK_pos δu h).le
    have hnorm_nn : 0 ≤ D.T₀⁻¹ * ‖D.emb δφ‖ ^ 2 := mul_nonneg (inv_nonneg.mpr D.hT₀_pos.le) (sq_nonneg _)
    have hδu0 : δu = 0 := by
      by_contra hne
      linarith [D.hK_pos δu hne]
    have hδφ0 : δφ = 0 := by
      have hsq0 : ‖D.emb δφ‖ ^ 2 = 0 := by
        have h1 : D.T₀⁻¹ * ‖D.emb δφ‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero D.hT₀_pos.ne')
      have he0 : D.emb δφ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact D.hemb_inj (by rw [he0, map_zero])
    exact ⟨sub_eq_zero.mp hδu0, sub_eq_zero.mp hδφ0, hp_eq⟩
  · intro u_ad θ_ad hm_ad hθ_ad
    have hle := hup_le u_ad (-θ_ad) 0
      (fun v => by rw [map_neg, inner_neg_right, ← sub_eq_add_neg]; exact hm_ad v)
      (by rw [map_zero, map_neg, hθ_ad, neg_neg, sub_self, smul_zero])
    simpa only [law2Upper, neg_E_primal, map_zero, LinearMap.zero_apply, mul_zero, add_zero] using hle

end ThermoelasticDamping.Proofs

end
