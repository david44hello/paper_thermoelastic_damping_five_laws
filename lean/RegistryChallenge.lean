-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder Topology
open MeasureTheory Filter

namespace ThermoelasticDamping

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}` on `3 × 3` real matrices. -/
def frobInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Frobenius squared norm `|A|_F^2 = A : A`. -/
def frobNormSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := frobInner A A

/-- Symmetrized outer product `(v ⊗ k + k ⊗ v) / 2` in `Sym(ℝ^{3×3})`. -/
def symOuter (v k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (v i * k j + k i * v j) / 2

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
def vecDot (u v : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def vecNormSq (v : Fin 3 → ℝ) : ℝ := vecDot v v

/-- Pointwise 21-constant symmetric uniformly elliptic 3D isothermal elasticity tensor `ℂ_iso : Sym(ℝ^{3×3}) → Sym(ℝ^{3×3})`. -/
structure ElasticityTensor3D where
  C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ
  α_C : ℝ
  β_C : ℝ
  hα_pos : 0 < α_C
  hαβ : α_C ≤ β_C
  preserves_symm : ∀ E, E.IsSymm → (C E).IsSymm
  symm : ∀ E F, E.IsSymm → F.IsSymm → frobInner E (C F) = frobInner (C E) F
  elliptic_lo : ∀ E, E.IsSymm → α_C * frobNormSq E ≤ frobInner E (C E)
  elliptic_hi : ∀ E, E.IsSymm → frobInner E (C E) ≤ β_C * frobNormSq E

/-- Acoustic Christoffel tensor `Γ_{il}(k) = (e_i ⊙ k) : ℂ_iso : (e_l ⊙ k)` for `k ∈ ℝ^3`. -/
def christoffel (E : ElasticityTensor3D) (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i l =>
    frobInner (symOuter (Pi.single i 1) k) (E.C (symOuter (Pi.single l 1) k))

/-- Pointwise thermoelastic coupling strength `(T₀ / c_ε) (β : α)` where `ℂ_iso : α = β`. -/
def pointwiseCoupling (T₀ c_ε : ℝ) (β α : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (T₀ / c_ε) * frobInner β α

/-- Explicit 21-constant anisotropic quadratic displacement field `u_aniso(x)` from Theorem 3.1(4a), whose symmetric gradient equals `x₁ α` identically. -/
def uAniso (α : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ (1 / 2) * α 0 0 * (x 0) ^ 2 - (1 / 2) * α 1 1 * (x 1) ^ 2
        - α 1 2 * x 1 * x 2 - (1 / 2) * α 2 2 * (x 2) ^ 2,
     α 0 1 * (x 0) ^ 2 + α 1 1 * x 0 * x 1 + α 1 2 * x 0 * x 2,
     α 0 2 * (x 0) ^ 2 + α 1 2 * x 0 * x 1 + α 2 2 * x 0 * x 2 ]

/-- Isotropic conformal displacement field `u_conf(x) = ((x₁² - x₂² - x₃²)/2, x₁ x₂, x₁ x₃)`. -/
def uConf (x : Fin 3 → ℝ) : Fin 3 → ℝ := uAniso (1 : Matrix (Fin 3) (Fin 3) ℝ) x

/-- Concrete symmetric gradient `ε(u)(x)_{ij} = (∂_j u_i(x) + ∂_i u_j(x)) / 2` via Fréchet derivative `fderiv ℝ u x`. -/
noncomputable def symGrad (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (fderiv ℝ u x (Pi.single j 1) i + fderiv ℝ u x (Pi.single i 1) j) / 2

/-- Cubic-crystal elasticity linear map in Voigt constants `(C₁₁, C₁₂, C₄₄)`: `(C E)_{ii} = C₁₁ E_{ii} + C₁₂ ∑_{j ≠ i} E_{jj}`, `(C E)_{ij} = 2 C₄₄ E_{ij}` (`i ≠ j`). -/
def cubicElasticityMap (C11 C12 C44 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun E := Matrix.of fun i j =>
    if i = j then (C11 - C12) * E i i + C12 * Matrix.trace E else 2 * C44 * E i j
  map_add' A B := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.trace_add]
    split_ifs <;> ring
  map_smul' r A := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

/-- Lamé first parameter `λ_L = E ν / ((1 + ν)(1 - 2ν))` of an isotropic elastic solid. -/
def lameLambda (E ν : ℝ) : ℝ := E * ν / ((1 + ν) * (1 - 2 * ν))

/-- Lamé shear modulus `μ_L = E / (2(1 + ν))` of an isotropic elastic solid. -/
def lameMu (E ν : ℝ) : ℝ := E / (2 * (1 + ν))

/-- Isotropic elasticity linear map (`C₁₁ = λ_L + 2μ_L`, `C₁₂ = λ_L`, `C₄₄ = μ_L`). -/
def isoElasticityMap (E ν : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  cubicElasticityMap (lameLambda E ν + 2 * lameMu E ν) (lameLambda E ν) (lameMu E ν)

/-- Zener's one-dimensional relaxation strength `Δ_E = E α_L² T₀ / c_ε`. -/
def zenerDeltaE (E α_L T₀ c_ε : ℝ) : ℝ := E * α_L ^ 2 * T₀ / c_ε

/-- Clamped-mode Fourier energy data encoding the paper's zero-extension + Plancherel derivation on `H₀¹(Ω; ℂ³)` (Section 3, proof of Theorem 3.1(4)): represents `⟨u, K_iso u⟩` and `‖B u‖²` in Fourier space for a homogeneous anisotropic solid. -/
structure ClampedFourierData (E : ElasticityTensor3D) (β : Matrix (Fin 3) (Fin 3) ℝ)
    (T₀ c_ε : ℝ) where
  uhat : (Fin 3 → ℝ) → (Fin 3 → ℂ)
  K_iso_val : ℝ
  B_norm_sq : ℝ
  P0B_norm_sq : ℝ
  hP0_nonneg : 0 ≤ P0B_norm_sq
  hP0_le : P0B_norm_sq ≤ B_norm_sq
  hK_pos : 0 < K_iso_val
  hK_plancherel : K_iso_val =
    ∫ ξ : Fin 3 → ℝ,
      vecNormSq ξ *
        (∑ i : Fin 3, ∑ l : Fin 3,
          (star (uhat ξ i) * ((christoffel E (fun j => ξ j / Real.sqrt (vecNormSq ξ)) i l : ℝ) : ℂ) *
            uhat ξ l)).re
  hB_plancherel : B_norm_sq =
    (T₀ / c_ε) * ∫ ξ : Fin 3 → ℝ,
      vecNormSq ξ *
        ‖∑ i : Fin 3, ∑ j : Fin 3,
          (((β i j * (ξ j / Real.sqrt (vecNormSq ξ))) : ℝ) : ℂ) * uhat ξ i‖ ^ 2
  hK_int : Integrable (fun ξ : Fin 3 → ℝ =>
    vecNormSq ξ *
      (∑ i : Fin 3, ∑ l : Fin 3,
        (star (uhat ξ i) * ((christoffel E (fun j => ξ j / Real.sqrt (vecNormSq ξ)) i l : ℝ) : ℂ) *
          uhat ξ l)).re)
  hB_int : Integrable (fun ξ : Fin 3 → ℝ =>
    vecNormSq ξ *
      ‖∑ i : Fin 3, ∑ j : Fin 3,
        (((β i j * (ξ j / Real.sqrt (vecNormSq ξ))) : ℝ) : ℂ) * uhat ξ i‖ ^ 2)

/-- Exact Schur–Stieltjes effective stiffness `⟨u, L_eff(s) u⟩ = K₀ + ∫ s/(s + λ) dμ(λ)`. -/
noncomputable def stieltjesEff (K0 : ℝ) (μ : Measure ℝ) (s : ℂ) : ℂ :=
  (K0 : ℂ) + ∫ lam, s / (s + (lam : ℂ)) ∂μ

/-- Real storage stiffness `K'(ω) = K₀ + ∫ ω²/(ω² + λ²) dμ(λ)` at `s = iω`. -/
noncomputable def storageModulus (K0 : ℝ) (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  K0 + ∫ lam, ω ^ 2 / (ω ^ 2 + lam ^ 2) ∂μ

/-- Loss stiffness `K''(ω) = ∫ ωλ/(ω² + λ²) dμ(λ)` at `s = iω`. -/
noncomputable def lossModulus (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  ∫ lam, ω * lam / (ω ^ 2 + lam ^ 2) ∂μ

/-- Modal dissipative relaxation strength `Δ_diss = μ(ℝ) / K₀`. -/
noncomputable def relaxStrength (K0 : ℝ) (μ : Measure ℝ) : ℝ :=
  (μ Set.univ).toReal / K0

/-- Prescribed-displacement thermoelastic loss tangent `Q_TED⁻¹(ω) = K''(ω) / K'(ω)`. -/
noncomputable def lossTangent (K0 : ℝ) (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  lossModulus μ ω / storageModulus K0 μ ω

/-- Time-averaged dissipated power `W_diss(ω) = (1/2) ω K''(ω)`. -/
noncomputable def dissipatedPower (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  (1 / 2) * ω * lossModulus μ ω

/-- Universal finite-coupling peak loss-tangent ceiling `g(Δ) = Δ / (2 √(1 + Δ))`. -/
noncomputable def peakCeiling (Δ : ℝ) : ℝ := Δ / (2 * Real.sqrt (1 + Δ))

/-- Free-decay eigenmode inverse-Q ceiling `2(√(1 + Δ) - 1) / √(4 - (√(1 + Δ) - 1)²)`. -/
noncomputable def eigQCeiling (Δ : ℝ) : ℝ :=
  2 * (Real.sqrt (1 + Δ) - 1) / Real.sqrt (4 - (Real.sqrt (1 + Δ) - 1) ^ 2)

/-- Abstract Hilbert-space coupled thermoelastic system encoding Standing Assumptions 2.1 together with both cited PDE/spectral inputs (Korn coercivity, Kato First Representation & Rellich–Kondrachov compactness, unbounded self-adjoint Spectral Theorem resolvent measure) and the paper's unformalized Lemma 2.2(2) broken-`H¹` spectral gap `λ₊ > 0` and operator-level Lemma 2.2(1)/(3) properties. -/
structure CoupledThermoelasticSystem (Vu H : Type*)
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : Vu →L[ℂ] Vu
  K_iso : Vu →L[ℂ] Vu
  B : Vu →L[ℂ] H
  P0 : H →L[ℂ] H
  R : ℂ → (H →L[ℂ] H)
  c0 : ℝ
  Δ_mat : ℝ
  lamPlus : ℝ
  hc0_pos : 0 < c0
  hΔ_nonneg : 0 ≤ Δ_mat
  hlam_pos : 0 < lamPlus
  hM_sa : ∀ u v, inner ℂ (M u) v = inner ℂ u (M v)
  hM_nonneg : ∀ u, 0 ≤ (inner ℂ u (M u)).re
  hK_sa : ∀ u v, inner ℂ (K_iso u) v = inner ℂ u (K_iso v)
  hK_coerc : ∀ u, c0 * ‖u‖ ^ 2 ≤ (inner ℂ u (K_iso u)).re
  hB_ceiling : ∀ u, ‖B u‖ ^ 2 ≤ Δ_mat * (inner ℂ u (K_iso u)).re
  hP0_sa : ∀ x y, inner ℂ (P0 x) y = inner ℂ x (P0 y)
  hP0_idem : ∀ x, P0 (P0 x) = P0 x
  specMeas : H → Measure ℝ
  hspec_finite : ∀ x, IsFiniteMeasure (specMeas x)
  hspec_supp : ∀ x, specMeas x (Set.Iio lamPlus) = 0
  hspec_mass : ∀ x, (specMeas x Set.univ).toReal = ‖x - P0 x‖ ^ 2
  hR_P0 : ∀ s x, R s (P0 x) = 0
  hP0_R : ∀ s x, P0 (R s x) = 0
  hR_adj : ∀ s x y, inner ℂ (R s x) y = inner ℂ x (R (star s) y)
  hR_quad : ∀ s x, (s.im ≠ 0 ∨ -lamPlus < s.re) →
    inner ℂ x (s • R s x) = ∫ lam, s / (s + (lam : ℂ)) ∂(specMeas x)
  hR_norm_sq : ∀ s x, (s.im ≠ 0 ∨ -lamPlus < s.re) →
    ‖R s x‖ ^ 2 = ∫ lam, (1 : ℝ) / ‖s + (lam : ℂ)‖ ^ 2 ∂(specMeas x)
  hR_resolvent : ∀ s t x, (s.im ≠ 0 ∨ -lamPlus < s.re) → (t.im ≠ 0 ∨ -lamPlus < t.re) →
    R s x - R t x = (t - s) • R s (R t x)
  hR_limit_zero : ∀ x, Filter.Tendsto (fun s : ℂ => s • R s x) (nhds 0) (nhds 0)
  hR_cont_diff : ∀ s, (s.im ≠ 0 ∨ -lamPlus < s.re) →
    HasDerivAt (fun z => R z) (-(R s).comp (R s)) s

namespace CoupledThermoelasticSystem

variable {Vu H : Type*}
  [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Slow-motion (quasi-isothermal) stiffness `K_{0+} = K_iso + B* P₀ B`. -/
noncomputable def K0plus (S : CoupledThermoelasticSystem Vu H) : Vu →L[ℂ] Vu :=
  S.K_iso + S.B.adjoint.comp (S.P0.comp S.B)

/-- Adiabatic stiffness `K_ad = K_iso + B* B`. -/
noncomputable def Kad (S : CoupledThermoelasticSystem Vu H) : Vu →L[ℂ] Vu :=
  S.K_iso + S.B.adjoint.comp S.B

/-- Exact Schur–Stieltjes effective stiffness operator `L_eff(s) = K_{0+} + s B* R(s) B`. -/
noncomputable def Leff (S : CoupledThermoelasticSystem Vu H) (s : ℂ) : Vu →L[ℂ] Vu :=
  S.K0plus + s • S.B.adjoint.comp ((S.R s).comp S.B)

/-- Real (storage) part `K'(ω) = (L_eff(iω) + L_eff(iω)*)/2`. -/
noncomputable def KPrime (S : CoupledThermoelasticSystem Vu H) (ω : ℝ) : Vu →L[ℂ] Vu :=
  ((1 / 2 : ℂ) • (S.Leff (Complex.I * ω) + (S.Leff (Complex.I * ω)).adjoint))

/-- Imaginary (loss) part `K''(ω) = (L_eff(iω) - L_eff(iω)*)/(2i)`. -/
noncomputable def KDoublePrime (S : CoupledThermoelasticSystem Vu H) (ω : ℝ) : Vu →L[ℂ] Vu :=
  ((1 / (2 * Complex.I)) • (S.Leff (Complex.I * ω) - (S.Leff (Complex.I * ω)).adjoint))

/-- Modal spectral measure `μ_u` of a displacement field `u ∈ V_u`. -/
noncomputable def modeMeas (S : CoupledThermoelasticSystem Vu H) (u : Vu) : Measure ℝ :=
  S.specMeas (S.B u)

/-- `N × N` effective stiffness matrix `[⟨u_j, L_eff(s) u_k⟩]`. -/
noncomputable def KeffMat {N : ℕ} (S : CoupledThermoelasticSystem Vu H) (u : Fin N → Vu)
    (s : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => inner ℂ (u j) (S.Leff s (u k))

/-- `N × N` slow-motion stiffness matrix `K_{0+} = [⟨u_j, K_{0+} u_k⟩]`. -/
noncomputable def K0Mat {N : ℕ} (S : CoupledThermoelasticSystem Vu H) (u : Fin N → Vu) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => inner ℂ (u j) (S.K0plus (u k))

/-- `N × N` adiabatic stiffness matrix `K_ad = [⟨u_j, K_ad u_k⟩]`. -/
noncomputable def KadMat {N : ℕ} (S : CoupledThermoelasticSystem Vu H) (u : Fin N → Vu) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => inner ℂ (u j) (S.Kad (u k))

/-- `N × N` storage matrix `K'(ω) = (K_eff(iω) + K_eff(iω)*)/2`. -/
noncomputable def KPrimeMat {N : ℕ} (S : CoupledThermoelasticSystem Vu H) (u : Fin N → Vu)
    (ω : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => inner ℂ (u j) (S.KPrime ω (u k))

/-- `N × N` dissipation matrix `D(ω) = (K_eff(iω) - K_eff(iω)*)/(2i)`. -/
noncomputable def DMat {N : ℕ} (S : CoupledThermoelasticSystem Vu H) (u : Fin N → Vu)
    (ω : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => inner ℂ (u j) (S.KDoublePrime ω (u k))

end CoupledThermoelasticSystem

/-- Real variational framework for Laws 2A and 2B encoding `V_θ^ℝ`, broken variational flux space `W_q`, `V_u^{ℝ,⊥}`, and the exact Green–Young inequality `eq:green_young` (which is also proved concretely from pointwise Young's inequality on subdomains + interfaces). -/
structure RealVariationalThermalData (Vu Vth Wq L2 : Type*)
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2] where
  T₀ : ℝ
  hT₀_pos : 0 < T₀
  E_primal : Vth →ₗ[ℝ] Vth →ₗ[ℝ] ℝ
  E_dual : Wq →ₗ[ℝ] Wq →ₗ[ℝ] ℝ
  emb : Vth →ₗ[ℝ] L2
  div_b : Wq →ₗ[ℝ] L2
  IsGradFlux : Vth → Wq → Prop
  K_iso : Vu →ₗ[ℝ] Vu →ₗ[ℝ] ℝ
  B_op : Vu →ₗ[ℝ] L2
  hEp_symm : ∀ ψ φ, E_primal ψ φ = E_primal φ ψ
  hEp_nonneg : ∀ ψ, 0 ≤ E_primal ψ ψ
  hEd_symm : ∀ p q, E_dual p q = E_dual q p
  hEd_pos : ∀ q, q ≠ 0 → 0 < E_dual q q
  hemb_inj : Function.Injective emb
  hK_symm : ∀ u v, K_iso u v = K_iso v u
  hK_pos : ∀ u, u ≠ 0 → 0 < K_iso u u
  hGreenYoung : ∀ (χ : Vth) (w : Wq),
    -inner ℝ (emb χ) (div_b w) ≤ (1 / 2) * E_primal χ χ + (1 / 2) * E_dual w w
  hGreenYoung_eq : ∀ (χ : Vth) (w : Wq),
    ((1 / 2) * E_primal χ χ + (1 / 2) * E_dual w w = -inner ℝ (emb χ) (div_b w)) ↔
      IsGradFlux χ w
  hDual_gradFlux : ∀ χ w, IsGradFlux χ w → E_dual w w = E_primal χ χ
  hIsGradFlux_unique : ∀ χ w₁ w₂, IsGradFlux χ w₁ → IsGradFlux χ w₂ → w₁ = w₂

/-- Law 2 upper (Dirichlet–Thomson primal–dual) objective `(1/2) E_primal(ψ) + (1/2) E_dual(q)`. -/
def law2Upper {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2) (ψ : Vth) (q : Wq) : ℝ :=
  (1 / 2) * D.E_primal ψ ψ + (1 / 2) * D.E_dual q q

/-- Law 2A lower objective `ω ⟨s_u, φ⟩ - (1/2) E_primal(φ) - (1/2) E_dual(p)`. -/
def law2ALower {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2) (ω : ℝ) (s_u : L2) (φ : Vth) (p : Wq) : ℝ :=
  ω * inner ℝ s_u (D.emb φ) - (1 / 2) * D.E_primal φ φ - (1 / 2) * D.E_dual p p

/-- Law 2B lower objective `ω T₀ ⟨f, u₂⟩ - (1/2) E_primal(φ) - (1/2) E_dual(p)`. -/
def law2BLower {Vu Vth Wq L2 : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (D : RealVariationalThermalData Vu Vth Wq L2) (ω : ℝ) (f : Vu →L[ℝ] ℝ)
    (u₂ : Vu) (φ : Vth) (p : Wq) : ℝ :=
  ω * D.T₀ * f u₂ - (1 / 2) * D.E_primal φ φ - (1 / 2) * D.E_dual p p

/-- Characteristic cubic `P_λ(s) = s³ + λ s² + (1 + Δ) ω₀² s + λ ω₀²` of the 3D cube exemplar in Theorem 5.1(4). -/
def cubeCharPoly (ω₀ Δ lam s : ℝ) : ℝ :=
  s ^ 3 + lam * s ^ 2 + (1 + Δ) * ω₀ ^ 2 * s + lam * ω₀ ^ 2

/-- Standard algebraic discriminant `b² c² - 4 c³ - 4 b³ d - 27 d² + 18 b c d` of the monic cubic `s³ + b s² + c s + d`. -/
def monicCubicDisc (b c d : ℝ) : ℝ :=
  b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

/-- Explicit 3D cube displacement `u(x) = U e₁ cos(x₁)` on `(0, π)³` in Theorem 5.1(4). -/
noncomputable def cubeU (U : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U * Real.cos (x 0), 0, 0]

/-- Explicit 3D cube temperature `θ(x) = Θ sin(x₁)` on `(0, π)³` in Theorem 5.1(4). -/
noncomputable def cubeTheta (Θ : ℝ) (x : Fin 3 → ℝ) : ℝ := Θ * Real.sin (x 0)

/-- Series effective thermal effusivity `e₁ e₂ / (e₁ + e₂)` across an ideal-contact interface. -/
def seriesEffusivity (e1 e2 : ℝ) : ℝ := e1 * e2 / (e1 + e2)

/-- 1D harmonic boundary-layer profile `u_bl(t) = A exp(-(1 + i) α t / ℓ)` (`t ≥ 0`). -/
noncomputable def blProfile (A α ell t : ℝ) : ℂ :=
  (A : ℂ) * Complex.exp (-((1 + Complex.I) * ((α * t / ell : ℝ) : ℂ)))

/-- Planar semi-infinite Kapitza parameter `a(ω) = (e₁⁻¹ + e₂⁻¹) / √(2ω)`. -/
noncomputable def blParamA (e1 e2 ω : ℝ) : ℝ := (e1⁻¹ + e2⁻¹) / Real.sqrt (2 * ω)

/-- Exact planar semi-infinite boundary-layer dissipation per unit area `w_bl(ω; R_K)` from Theorem 6.1(3). -/
noncomputable def wBlKapitza (T₀ e1 e2 jump ω R_K : ℝ) : ℝ :=
  (T₀ / 2) *
    ((R_K + blParamA e1 e2 ω) / ((R_K + blParamA e1 e2 ω) ^ 2 + (blParamA e1 e2 ω) ^ 2)) *
    jump ^ 2

/-- Kapitza crossover frequency `ω_K = 2 R_K⁻² (e₁⁻¹ + e₂⁻¹)²` from Theorem 6.1(3). -/
def omegaKapitza (e1 e2 R_K : ℝ) : ℝ := 2 * (e1⁻¹ + e2⁻¹) ^ 2 / R_K ^ 2

/-- Exact ideal-contact `ω^{1/2}` leading coefficient `C(u)` from Theorem 6.1(2) expressed as concrete integrals over `Γ_int^{id}` and `Γ_D`. -/
noncomputable def idealContactCoeff {Γint ΓD : Type*}
    [MeasurableSpace Γint] [MeasurableSpace ΓD]
    (μint : Measure Γint) (μD : Measure ΓD)
    (T₀ : ℝ) (e1 e2 jumpInt : Γint → ℝ) (ePerp valD : ΓD → ℝ) : ℝ :=
  (T₀ / (2 * Real.sqrt 2)) *
    ((∫ y, seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
     (∫ y, ePerp y * (valD y) ^ 2 ∂μD))

/-- Typed interface capturing the 3D `C^{1,1}` tubular-neighborhood localization and `W^{1,∞}` divergence-theorem residual estimate (Steps A and B of Theorem 6.1(2)) for a given displacement field `u` with scaled dissipation `W_ell(ℓ) = ℓ T₀ W_diss(ℓ⁻²; u)`. -/
structure TubularBoundaryLayerData {Γint ΓD : Type*}
    [MeasurableSpace Γint] [MeasurableSpace ΓD]
    (μint : Measure Γint) (μD : Measure ΓD)
    (T₀ : ℝ) (e1 e2 jumpInt : Γint → ℝ) (ePerp valD : ΓD → ℝ)
    (W_diss : ℝ → ℝ) where
  W_int : ℝ → ℝ → ℝ
  W_edge : ℝ → ℝ → ℝ
  χ_sq : ℝ → Γint → ℝ
  χ_D_sq : ℝ → ΓD → ℝ
  C_edge : ℝ
  hC_edge_nonneg : 0 ≤ C_edge
  hW_nonneg : ∀ ω > 0, 0 ≤ W_diss ω
  hW_int_nonneg : ∀ η > 0, ∀ ell > 0, 0 ≤ W_int η ell
  hW_edge_nonneg : ∀ η > 0, ∀ ell > 0, 0 ≤ W_edge η ell
  hchi_int : ∀ η > 0,
    Integrable (fun y => χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2) μint
  hchiD_int : ∀ η > 0,
    Integrable (fun y => χ_D_sq η y * ePerp y * (valD y) ^ 2) μD
  htri : ∀ η > 0, ∀ ell > 0,
    |Real.sqrt (2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2))) - Real.sqrt (2 * W_int η ell)| ≤
      Real.sqrt (2 * W_edge η ell)
  hedge : ∀ η > 0, ∀ᶠ ell in nhdsWithin (0 : ℝ) (Set.Ioi 0),
    2 * W_edge η ell ≤ C_edge * η + ell
  hint_lim : ∀ η > 0,
    Filter.Tendsto (fun ell => 2 * W_int η ell) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((T₀ ^ 2 / Real.sqrt 2) *
        ((∫ y, χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
         (∫ y, χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))))
  hcutoff_lim :
    Filter.Tendsto (fun η =>
      (∫ y, χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
      (∫ y, χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((∫ y, seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
             (∫ y, ePerp y * (valD y) ^ 2 ∂μD)))

/-- Hermitian positive-definite square root `A^{1/2}` defined via spectral decomposition. -/
noncomputable def hermitianSqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin N) (Fin N) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
    (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))

/-- Hermitian positive-definite inverse square root `A^{-1/2}` defined via spectral decomposition. -/
noncomputable def hermitianInvSqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin N) (Fin N) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))

/-- Trace of `arctan(Q)` for a Hermitian matrix `Q`, defined via its real eigenvalues: `tr(arctan Q) = ∑_m arctan(η_m)`. -/
noncomputable def trArctan {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q.IsHermitian) : ℝ :=
  ∑ i : Fin N, Real.arctan (hQ.eigenvalues i)

/-- Payne–Weinberger lower bound `π² D_th / d²` on the first positive Neumann thermal eigenvalue of a convex body of diameter `d` (Theorem 7.1(2b)). -/
noncomputable def payneWeinbergerBound (D_th d : ℝ) : ℝ := Real.pi ^ 2 * D_th / d ^ 2

/-- 3D Faber–Krahn lower bound `π² D_th (4π / (3 |Ω|))^{2/3}` on the first Dirichlet thermal eigenvalue of an arbitrary bounded open 3D domain of volume `|Ω|` (Theorem 7.1(2c)). -/
noncomputable def faberKrahnBound (D_th vol : ℝ) : ℝ :=
  Real.pi ^ 2 * D_th * (4 * Real.pi / (3 * vol)) ^ ((2 : ℝ) / 3)

/-- Published Payne–Weinberger inequality input (Payne & Weinberger 1960, Thm. 1; Bebendorf 2003) for a convex bounded domain of diameter `d > 0` with Neumann Laplacian gap `λ₁^N`. -/
structure PayneWeinbergerInput where
  d : ℝ
  lam1N : ℝ
  hd_pos : 0 < d
  hPW : Real.pi ^ 2 / d ^ 2 ≤ lam1N

/-- Published 3D Faber–Krahn inequality input (Faber 1923; Krahn 1925; Henrot 2006, Thm. 3.2.1) for a bounded open 3D domain of volume `vol > 0` with Dirichlet Laplacian gap `λ₁^D`. -/
structure FaberKrahnInput where
  vol : ℝ
  lam1D : ℝ
  hvol_pos : 0 < vol
  hFK : Real.pi ^ 2 * (4 * Real.pi / (3 * vol)) ^ ((2 : ℝ) / 3) ≤ lam1D

end ThermoelasticDamping

namespace ThermoelasticDamping.Paper

/-- **Lemma 2.2(1) (`lem:schur`, pointwise & integrated complex material ceiling, Direct):** Cauchy–Schwarz in the `ℂ_iso`-inner product gives the universal material coupling ceiling `‖𝓑 u‖_{L²}² ≤ Δ_mat ⟨u, 𝒦_iso u⟩` for all complex symmetric strain fields (and hence real symmetric strain fields). -/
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
        frobInner ((eps x).map Complex.im) ((Et x).C ((eps x).map Complex.im))) ∂μ := by sorry

/-- **Lemma 2.2(3) (`lem:schur`, exact Schur–Stieltjes elimination, Direct):** Eliminates `θ ∈ Dom(T)` directly from the coupled operator system `s² M u + K_iso u - B* θ = f`, `s (θ + B u) + T θ = 0` (for `s ≠ 0`) and at `s = 0` under conserved entropy `P₀(θ + B u) = 0`, requiring no coercivity hypothesis on `K_iso` (so mechanically free bodies with rigid motions are included). Hypotheses: `P₀` is idempotent onto `ker T`, `P₀ ∘ T = 0`, and `R_s` is the two-sided inverse of `s + T` on `(I - P₀) H`. -/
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
      ((θ : H) = -P0 (B u) ∧ K0plus u = f)) := by sorry

/-- **Lemma 2.2(4) (`lem:schur`, three-region coercivity, invertibility & spectral measure; Conditional on `CoupledThermoelasticSystem`):** `ℒ_eff(s)` is boundedly invertible on `ℂ \ (-∞, -λ₊/(1 + Δ_mat)]` (proved via internal complex Lax–Milgram) and admits the exact Stieltjes spectral-measure representation. Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem resolvent measure, and Lemma 2.2(2) spectral gap `λ₊ > 0` and Lemma 2.2(1)/(3) operator properties). -/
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
        (inner ℂ u (S.Kad u - S.K0plus u)).re := by sorry

/-- **Theorem 3.1(1) (`thm:law1`, universal finite-coupling ceiling & equality iff; Direct on spectral measures):** For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`), `Q_TED⁻¹(ω) ≤ Δ_diss / (2√(1+Δ_diss)) ≤ Δ_mat / (2√(1+Δ_mat))` with exact single-eigenmode equality characterization. (Instantiating `μ` and `0 < lamPlus` for a 3D body uses Lemma 2.2(2)/(4).) -/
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
          μ {lam : ℝ | lam ≠ ω * Real.sqrt (1 + Δ_mat)} = 0)) := by sorry

/-- **Theorem 3.1(2a) (`thm:law1`, fixed-displacement logarithmic & linear sum rules; Direct on spectral measures):** For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`), `(2/π) ∫_{ω > 0} arctan(Q_TED⁻¹(ω))/ω dω = log(1 + Δ_diss)` and `(2/π) ∫_{ω > 0} K''(ω)/ω dω = μ(univ)`. (Instantiating `μ` for a 3D body uses Lemma 2.2(2)/(4).) -/
theorem thm_law1_sum_rules_fixed (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    IntegrableOn (fun ω : ℝ => Real.arctan (lossTangent K0 μ ω) / ω) (Set.Ioi 0) ∧
    (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), Real.arctan (lossTangent K0 μ ω) / ω =
      Real.log (1 + relaxStrength K0 μ) ∧
    IntegrableOn (fun ω : ℝ => lossModulus μ ω / ω) (Set.Ioi 0) ∧
    (2 / Real.pi) * ∫ ω in Set.Ioi (0 : ℝ), lossModulus μ ω / ω = (μ Set.univ).toReal := by sorry

/-- **Theorem 3.1(2b) (`thm:law1`, fully coupled compliance & Levin mirror-variance sum rules; Conditional on `CoupledThermoelasticSystem` and Levin FDT PSD formula):** Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem resolvent measure, and Lemma 2.2(2) spectral gap `λ₊ > 0` / Lemma 2.2(1),(3) operator properties) and takes the Levin FDT PSD expression for `SxTE`. Proves the compliance log-phase sum rule and conductivity/Kapitza-invariant total mirror variance `∫_0^∞ S_x^{TE}(f) df = (k_B T₀ / F₀²) (J₀ - J_ad)`. -/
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
      ∫ f_hz in Set.Ioi (0 : ℝ), SxTE f_hz = (kB * T₀ / F₀ ^ 2) * (J0 - Jad)) := by sorry

/-- **Theorem 3.1(3) (`thm:law1`, zero-TED invisibility iff; Direct on spectral measures):** For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`), `Q_TED⁻¹(ω) = 0` at some `ω > 0` iff for all `ω > 0` iff `μ = 0`. (Instantiating `μ` for a 3D body uses Lemma 2.2(2)/(4).) -/
theorem thm_law1_invisibility (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    ((∃ ω > 0, lossTangent K0 μ ω = 0) ↔ (∀ ω > 0, lossTangent K0 μ ω = 0)) ∧
    ((∀ ω > 0, lossTangent K0 μ ω = 0) ↔ μ = 0) := by sorry

/-- **Theorem 3.1(4a) (`thm:law1`, free 21-constant quadratic attainment & 8-octant obstruction, UNCONDITIONAL):** -/
theorem thm_law1_aniso_free_and_obstruction :
    (∀ (α : Matrix (Fin 3) (Fin 3) ℝ), α.IsSymm → ∀ x : Fin 3 → ℝ,
      symGrad (uAniso α) x = x 0 • α) ∧
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j : Fin 3, (if i = j then Matrix.trace H else 0) - H i j = 0) → H = 0) ∧
    (∀ (a : ℝ) (b : Fin 3 → ℝ),
      (∀ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
        a + (1 / 2) * vecDot s b = 0) → a = 0 ∧ b = 0) := by sorry

/-- **Theorem 3.1(4a) (`thm:law1`, clamped Christoffel ceiling & strict-gap rank-≤2 iff; Conditional on `ClampedFourierData` for the clamped-mode energy bound):** Proves Christoffel positive definiteness, `Δ_clamped ≤ Δ_mat`, and exact strict-gap rank-`≤ 2` iff (`det α ≠ 0 → Δ_clamped < Δ_mat`) directly; the clamped-mode energy inequality assumes `ClampedFourierData` (encoding the paper's zero-extension + Plancherel Fourier energy derivation on `H₀¹(Ω; ℂ³)` in Section 3, proof of Theorem 3.1(4)). -/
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
    (α.det ≠ 0 → Δ_clamped < Δ_mat) := by sorry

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
        3 * (C11 + 2 * C12) * α_L ^ 2 * T₀ / c_ε) := by sorry

/-- **Theorem 3.1(4b) (`thm:law1`, homogeneous isotropic corollary, UNCONDITIONAL):** -/
theorem thm_law1_isotropic (E ν α_L T₀ c_ε : ℝ)
    (hE : 0 < E) (hν_lo : -1 < ν) (hν_hi : ν < 1 / 2) (hT₀ : 0 < T₀) (hc : 0 < c_ε) :
    let β := isoElasticityMap E ν (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let Δ_mat := pointwiseCoupling T₀ c_ε β (α_L • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let Δ_E := zenerDeltaE E α_L T₀ c_ε
    Δ_mat = (3 / (1 - 2 * ν)) * Δ_E ∧
    (∀ x : Fin 3 → ℝ, symGrad uConf x = x 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    ((1 + ν) / ((1 - ν) * (1 - 2 * ν)) * Δ_E = (1 + ν) / (3 * (1 - ν)) * Δ_mat) ∧
    (α_L ≠ 0 → (1 + ν) / (3 * (1 - ν)) * Δ_mat < Δ_mat) := by sorry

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
      ((1 / 2) * G * x ^ 2 + (1 / 2) * G⁻¹ * y ^ 2 = -(x * y) ↔ y = -(G * x))) := by sorry

/-- **Theorem 4.1(1) (`thm:law2`, Law 2A — Fixed-displacement zero-duality-gap minimax & uniqueness; Conditional on `RealVariationalThermalData` and physical-flux membership in `W_q`):** Assumes `RealVariationalThermalData` (encoding `eq:green_young` proved in Theorem 4.1 Step 1) and physical fluxes `q_R, q_I ∈ W_q` satisfying `IsGradFlux` and the broken divergence identities (Theorem 4.1 Step 2). Trial temperatures `ψ, φ` range over all of `Vth = V_θ^ℝ`. -/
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
      law2ALower D ω s_u φ p = W_star → φ = -θ_I ∧ p = q_R) := by sorry

/-- **Theorem 4.1(2) (`thm:law2`, Law 2B — Fully coupled force-driven zero-duality-gap minimax, uniqueness & all-frequency adiabatic ceiling; Conditional on `RealVariationalThermalData` and physical-flux membership in `W_q`):** Assumes `RealVariationalThermalData` (encoding eq. `(4.1)` proved in Theorem 4.1 Step 1 and Korn coercivity `hK_pos` on `V_u^{ℝ,⊥}`) together with physical fluxes `q_R, q_I ∈ W_q` satisfying `IsGradFlux` and the broken divergence identities (Theorem 4.1 Steps 2–3). Trial temperatures `ψ, φ` and `θ_ad` range over all of `Vth = V_θ^ℝ`. -/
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
      W_full ≤ (1 / 2) * D.E_primal θ_ad θ_ad) := by sorry

/-- **Theorem 5.1(1)–(3) (`thm:law3`, passivity, semicircle enclosure & ceilings; Direct on spectral-measure dispersion equation):** Assumes `0 < K0`, a finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`), `relaxStrength K0 μ ≤ Δ_mat`, and the scalar dispersion equation `heig` (which for a 3D body are derived from the coupled operator pencil via Lemma 2.2(1),(2),(4) and Theorem 5.1(1)). -/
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
    (Δ_mat < 8 → 2 * γ / ω_r ≤ eigQCeiling Δ_mat) := by sorry

/-- **Theorem 5.1(3c) (`thm:law3`, strict free-vs-driven `Q⁻¹` separation, UNCONDITIONAL):** -/
theorem thm_law3_free_vs_driven (Δ : ℝ) (h0 : 0 < Δ) (h8 : Δ < 8) :
    peakCeiling Δ < eigQCeiling Δ := by sorry

/-- **Theorem 5.1(4) (`thm:law3`, universal 3D `Δ = 8` threshold & 3D cube sharpness, UNCONDITIONAL):** -/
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
      cubeTheta Θ (Function.update x 0 Real.pi) = 0) := by sorry

/-- **Theorem 6.1(1) (`thm:law4`, exact iff finite-limit regularization; Direct on spectral measures):** For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`) and `0 < K0`, proves monotonicity, finite-limit iff `Integrable id μ`, `O(ω⁻¹)` loss-tangent tail, and `O(f⁻²)` fixed-field PSD bound. (Connecting a 3D body's `W_diss(ω; u)` to `μ` uses Lemma 2.2(2)/(4).) -/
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
          (2 * kB * T₀ * W_inf / (Real.pi ^ 2 * F₀ ^ 2)) * f⁻¹ ^ 2) := by sorry

/-- **Theorem 6.1(2) (`thm:law4`, coercive resolvent estimate & 1D boundary-layer core, UNCONDITIONAL):** -/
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
        (1 / Real.sqrt 2) * e * A ^ 2) := by sorry

/-- **Theorem 6.1(2) (`thm:law4`, 3D ideal-contact `ω^{+1/2}` effusivity law & cancellation iff; Conditional on `TubularBoundaryLayerData`):** Assumes `TubularBoundaryLayerData`, which encodes the paper's 3D PDE boundary-layer proof of Theorem 6.1(2) (Hilbert-seminorm triangle inequality `htri`, Step A edge-remainder bound `hedge`, Step B interior `C^{1,1}`/`W^{1,∞}` boundary-layer limit `hint_lim`, and `η → 0⁺` cutoff convergence `hcutoff_lim`); deduces `lim_{ω→∞} ω^{-1/2} W_diss(ω) = C(u)` and proves the exact a.e. cancellation iff directly. -/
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
    (C_u = 0 ↔ (jumpInt =ᵐ[μint] 0) ∧ (valD =ᵐ[μD] 0)) := by sorry

/-- **Theorem 6.1(3) (`thm:law4`, planar semi-infinite Kapitza crossover & strict suppression, UNCONDITIONAL):** -/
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
      wBlKapitza T₀ e1 e2 J ω_K R_K / ((T₀ / (2 * R_K)) * J ^ 2) = 3 / 5) := by sorry

/-- **Theorem 7.1(1a) (`thm:law5`, exact `N × N` Loewner sum rule & ceiling; Conditional on `CoupledThermoelasticSystem`):** Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem resolvent measure, and Lemma 2.2(2)'s spectral gap `λ₊ > 0` and Lemma 2.2(1)/(3) operator properties). -/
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
      (((1 / 2 : ℂ) • (S.KadMat u - S.K0Mat u)) - S.DMat u ω).PosSemidef) := by sorry

/-- **Theorem 7.1(1b) (`thm:law5`, non-commuting log-determinant matrix sum rule; Conditional on `CoupledThermoelasticSystem`):** Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem resolvent measure, and Lemma 2.2(2)'s spectral gap `λ₊ > 0` and Lemma 2.2(1)/(3) operator properties). -/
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
          Real.log ((S.KadMat u).det.re / (S.K0Mat u).det.re)) := by sorry

/-- **Theorem 7.1(1c) (`thm:law5`, multi-channel Levin coherence & broadband cancellation iff; Conditional on `CoupledThermoelasticSystem` and Levin cross-spectral FDT PSD formula):** Assumes `CoupledThermoelasticSystem` (Korn coercivity, unbounded self-adjoint Spectral Theorem resolvent measure, and Lemma 2.2(2) spectral gap `λ₊ > 0` / Lemma 2.2(1),(3) operator properties) and takes the Levin FDT cross-spectral PSD expression for `STE`. -/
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
        HMat j₁ j₁ * HMat j₂ j₂ - HMat j₁ j₂ ^ 2 = 0) := by sorry

/-- **Theorem 7.1(2a) (`thm:law5`, general spectral-gap low-frequency ceiling; Direct on spectral measures):** For any finite positive Borel measure `μ` supported on `[lamPlus, ∞)` (`0 < lamPlus`) and `0 < K0`, `Q_TED⁻¹(ω) ≤ min(g(Δ_diss), (ω / λ₊) Δ_diss)`. (Instantiating `μ` and `λ₊ > 0` for a 3D body uses Lemma 2.2(2)/(4).) -/
theorem thm_law5_spectral_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lamPlus K0 ω : ℝ) (hlam : 0 < lamPlus) (hK0 : 0 < K0) (hω : 0 < ω)
    (hsupp : μ (Set.Iio lamPlus) = 0) :
    lossTangent K0 μ ω ≤
      min (peakCeiling (relaxStrength K0 μ)) ((ω / lamPlus) * relaxStrength K0 μ) := by sorry

/-- **Theorem 7.1(2b–2c) (`thm:law5`, Payne–Weinberger & Faber–Krahn isoperimetric ceilings, `c_ε`-weighted `L²` variance inequality & low-frequency sharpness; Conditional on `PayneWeinbergerInput`, `FaberKrahnInput`, and Rayleigh comparison `D_th * λ₁ ≤ λ₊`):** Assumes `PayneWeinbergerInput` (Payne & Weinberger 1960; Bebendorf 2003), `FaberKrahnInput` (Faber 1923; Krahn 1925; Henrot 2006), the paper's Rayleigh-quotient eigenvalue comparison `D_th * λ₁ ≤ λ₊`, and a spectral measure `μ` supported on `[lamPlus, ∞)`. Proves the standalone `c_ε`-weighted `L²` variance inequality (conjunct 3) and single-mode low-frequency sharpness (conjunct 4) directly. -/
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
        (nhdsWithin 0 (Set.Ioi 0)) (nhds lamPlus⁻¹)) := by sorry
end ThermoelasticDamping.Paper

end
