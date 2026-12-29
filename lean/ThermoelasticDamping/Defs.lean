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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Definitions for Thermoelastic Damping: Five Exact 3D Laws

All shared definitions used by the compared theorem statements in
`ThermoelasticDamping.Paper.Statements` and `RegistryChallenge` live in this single file:

1. **3D Symmetric Tensors, Elasticity, Christoffel Tensor, and Anisotropic Fields** (`lem:schur`(1),
   `thm:law1`(4)): Frobenius inner product, symmetrized outer product, 3D elasticity tensors
   (general 21-constant anisotropic, cubic crystal, isotropic), acoustic Christoffel tensor,
   explicit quadratic displacement `u_aniso` and conformal field `u_conf`, and symmetric gradient
   `symGrad`.
2. **Spectral-Measure Stieltjes Stiffness Functional** (`lem:schur`(4), `thm:law1`(1–3),
   `thm:law3`(1–3), `thm:law4`(1), `thm:law5`(2a)): `stieltjesEff`, `storageModulus`,
   `lossModulus`, `relaxStrength`, `lossTangent`, `dissipatedPower`, `peakCeiling`, `eigQCeiling`.
3. **Coupled Biot–Fourier–Navier Hilbert-Space System** (`lem:schur`(2–4), `thm:law1`(2b),
   `thm:law5`(1)): `CoupledThermoelasticSystem` with Korn-coercive isothermal stiffness, thermal
   projection `P0`, resolvent family `R(s)` with spectral measures on `[λ₊, ∞)`, effective
   stiffness `L_eff(s)`, compliance `J_f(s)`, and `N × N` mode/force matrices.
4. **Real Variational Dirichlet–Thomson Framework** (`thm:law2`): `RealVariationalThermalData`
   with primal/dual thermal functionals, variational Green–Young flux space `W_q`, and Laws 2A/2B
   objectives.
5. **Law 3 Sharpness Cubic** (`thm:law3`(4)): `cubeCharPoly`, `monicCubicDisc`, and 3D cube
   fields `cubeU`, `cubeTheta`.
6. **Law 4 High-Frequency Interfacial Dichotomy** (`thm:law4`(1–3)): coercive resolvent form,
   1D boundary-layer profile, series effective effusivity, ideal-contact coefficient, tubular
   boundary-layer residual interface, and planar semi-infinite Kapitza dissipation `wBlKapitza`
   with crossover `omegaKapitza`.
7. **Law 5 Matrix Log-Det & Isoperimetric Ceilings** (`thm:law5`(1–2)): Hermitian square root
   and `trArctan`, Payne–Weinberger and 3D Faber–Krahn bounds.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix
open MeasureTheory

namespace ThermoelasticDamping

/-! ## 1. 3D Symmetric Tensors, Elasticity, Christoffel Tensor, and Anisotropic Fields -/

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

/-- Pointwise 21-constant symmetric uniformly elliptic 3D isothermal elasticity tensor
`ℂ_iso : Sym(ℝ^{3×3}) → Sym(ℝ^{3×3})`. -/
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

/-- Explicit 21-constant anisotropic quadratic displacement field `u_aniso(x)` from Theorem 3.1(4a),
whose symmetric gradient equals `x₁ α` identically. -/
def uAniso (α : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ (1 / 2) * α 0 0 * (x 0) ^ 2 - (1 / 2) * α 1 1 * (x 1) ^ 2
        - α 1 2 * x 1 * x 2 - (1 / 2) * α 2 2 * (x 2) ^ 2,
     α 0 1 * (x 0) ^ 2 + α 1 1 * x 0 * x 1 + α 1 2 * x 0 * x 2,
     α 0 2 * (x 0) ^ 2 + α 1 2 * x 0 * x 1 + α 2 2 * x 0 * x 2 ]

/-- Isotropic conformal displacement field `u_conf(x) = ((x₁² - x₂² - x₃²)/2, x₁ x₂, x₁ x₃)`. -/
def uConf (x : Fin 3 → ℝ) : Fin 3 → ℝ := uAniso (1 : Matrix (Fin 3) (Fin 3) ℝ) x

/-- Concrete symmetric gradient `ε(u)(x)_{ij} = (∂_j u_i(x) + ∂_i u_j(x)) / 2` via Fréchet
derivative `fderiv ℝ u x`. -/
noncomputable def symGrad (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (fderiv ℝ u x (Pi.single j 1) i + fderiv ℝ u x (Pi.single i 1) j) / 2

/-- Cubic-crystal elasticity linear map in Voigt constants `(C₁₁, C₁₂, C₄₄)`:
`(C E)_{ii} = C₁₁ E_{ii} + C₁₂ ∑_{j ≠ i} E_{jj}`, `(C E)_{ij} = 2 C₄₄ E_{ij}` (`i ≠ j`). -/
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

/-- Clamped-mode Fourier energy data encoding the paper's zero-extension + Plancherel derivation
on `H₀¹(Ω; ℂ³)` (Section 3, proof of Theorem 3.1(4)): represents `⟨u, K_iso u⟩` and `‖B u‖²`
in Fourier space for a homogeneous anisotropic solid. -/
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

/-! ## 2. Spectral-Measure Stieltjes Stiffness Functional -/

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

/-! ## 3. Coupled Biot–Fourier–Navier Hilbert-Space System -/

/-- Abstract Hilbert-space coupled thermoelastic system encoding Standing Assumptions 2.1 together
with both cited PDE/spectral inputs (Korn coercivity, Kato First Representation & Rellich–Kondrachov
compactness, unbounded self-adjoint Spectral Theorem resolvent measure) and the paper's unformalized
Lemma 2.2(2) broken-`H¹` spectral gap `λ₊ > 0` and operator-level Lemma 2.2(1)/(3) properties. -/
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
  -- Self-adjointness and Korn coercivity of K_iso and M
  hM_sa : ∀ u v, inner ℂ (M u) v = inner ℂ u (M v)
  hM_nonneg : ∀ u, 0 ≤ (inner ℂ u (M u)).re
  hK_sa : ∀ u v, inner ℂ (K_iso u) v = inner ℂ u (K_iso v)
  hK_coerc : ∀ u, c0 * ‖u‖ ^ 2 ≤ (inner ℂ u (K_iso u)).re
  -- Material coupling ceiling (proved pointwise in lem_schur_part1)
  hB_ceiling : ∀ u, ‖B u‖ ^ 2 ≤ Δ_mat * (inner ℂ u (K_iso u)).re
  -- Orthogonal thermal kernel projection P0
  hP0_sa : ∀ x y, inner ℂ (P0 x) y = inner ℂ x (P0 y)
  hP0_idem : ∀ x, P0 (P0 x) = P0 x
  -- Spectral-measure representation of R(s) = (s + T_κ)⁻¹ (I - P0) on ℂ \ (-∞, -λ₊]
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

/-! ## 4. Real Variational Dirichlet–Thomson Framework (Law 2A & Law 2B) -/

/-- Real variational framework for Laws 2A and 2B encoding `V_θ^ℝ`, broken variational flux space
`W_q`, `V_u^{ℝ,⊥}`, and the exact Green–Young inequality `eq:green_young` (which is also proved
concretely from pointwise Young's inequality on subdomains + interfaces). -/
structure RealVariationalThermalData (Vu Vth Wq L2 : Type*)
    [NormedAddCommGroup Vu] [InnerProductSpace ℝ Vu]
    [NormedAddCommGroup Vth] [InnerProductSpace ℝ Vth]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2] where
  T₀ : ℝ
  hT₀_pos : 0 < T₀
  -- Real bilinear thermal primal & dual energy forms
  E_primal : Vth →ₗ[ℝ] Vth →ₗ[ℝ] ℝ
  E_dual : Wq →ₗ[ℝ] Wq →ₗ[ℝ] ℝ
  -- Embedding V_θ^ℝ → L²(Ω; ℝ, c_ε dx) and broken divergence div_b : W_q → L²
  emb : Vth →ₗ[ℝ] L2
  div_b : Wq →ₗ[ℝ] L2
  -- Physical Fourier flux relation: `IsGradFlux χ w` means `w = (K ∇χ, -h χ, -G_K ⟦χ⟧) ∈ W_q`
  -- (a relation rather than a total map so `Vth` may be the full broken-`H¹` space `V_θ^ℝ`)
  IsGradFlux : Vth → Wq → Prop
  -- Real elastic stiffness K_iso (Korn-coercive) and unscaled coupling B : V_u → L²
  K_iso : Vu →ₗ[ℝ] Vu →ₗ[ℝ] ℝ
  B_op : Vu →ₗ[ℝ] L2
  -- Symmetry & positivity
  hEp_symm : ∀ ψ φ, E_primal ψ φ = E_primal φ ψ
  hEp_nonneg : ∀ ψ, 0 ≤ E_primal ψ ψ
  hEd_symm : ∀ p q, E_dual p q = E_dual q p
  hEd_pos : ∀ q, q ≠ 0 → 0 < E_dual q q
  hemb_inj : Function.Injective emb
  hK_symm : ∀ u v, K_iso u v = K_iso v u
  hK_pos : ∀ u, u ≠ 0 → 0 < K_iso u u
  -- Exact variational Green–Young inequality (eq:green_young) and equality iff `IsGradFlux χ w`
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

/-! ## 5. Law 3 Sharpness Cubic and 3D Cube Exemplar -/

/-- Characteristic cubic `P_λ(s) = s³ + λ s² + (1 + Δ) ω₀² s + λ ω₀²` of the 3D cube exemplar
in Theorem 5.1(4). -/
def cubeCharPoly (ω₀ Δ lam s : ℝ) : ℝ :=
  s ^ 3 + lam * s ^ 2 + (1 + Δ) * ω₀ ^ 2 * s + lam * ω₀ ^ 2

/-- Standard algebraic discriminant `b² c² - 4 c³ - 4 b³ d - 27 d² + 18 b c d` of the monic
cubic `s³ + b s² + c s + d`. -/
def monicCubicDisc (b c d : ℝ) : ℝ :=
  b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

/-- Explicit 3D cube displacement `u(x) = U e₁ cos(x₁)` on `(0, π)³` in Theorem 5.1(4). -/
noncomputable def cubeU (U : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U * Real.cos (x 0), 0, 0]

/-- Explicit 3D cube temperature `θ(x) = Θ sin(x₁)` on `(0, π)³` in Theorem 5.1(4). -/
noncomputable def cubeTheta (Θ : ℝ) (x : Fin 3 → ℝ) : ℝ := Θ * Real.sin (x 0)

/-! ## 6. Law 4 High-Frequency Interfacial Dichotomy -/

/-- Series effective thermal effusivity `e₁ e₂ / (e₁ + e₂)` across an ideal-contact interface. -/
def seriesEffusivity (e1 e2 : ℝ) : ℝ := e1 * e2 / (e1 + e2)

/-- 1D harmonic boundary-layer profile `u_bl(t) = A exp(-(1 + i) α t / ℓ)` (`t ≥ 0`). -/
noncomputable def blProfile (A α ell t : ℝ) : ℂ :=
  (A : ℂ) * Complex.exp (-((1 + Complex.I) * ((α * t / ell : ℝ) : ℂ)))

/-- Planar semi-infinite Kapitza parameter `a(ω) = (e₁⁻¹ + e₂⁻¹) / √(2ω)`. -/
noncomputable def blParamA (e1 e2 ω : ℝ) : ℝ := (e1⁻¹ + e2⁻¹) / Real.sqrt (2 * ω)

/-- Exact planar semi-infinite boundary-layer dissipation per unit area `w_bl(ω; R_K)` from
Theorem 6.1(3). -/
noncomputable def wBlKapitza (T₀ e1 e2 jump ω R_K : ℝ) : ℝ :=
  (T₀ / 2) *
    ((R_K + blParamA e1 e2 ω) / ((R_K + blParamA e1 e2 ω) ^ 2 + (blParamA e1 e2 ω) ^ 2)) *
    jump ^ 2

/-- Kapitza crossover frequency `ω_K = 2 R_K⁻² (e₁⁻¹ + e₂⁻¹)²` from Theorem 6.1(3). -/
def omegaKapitza (e1 e2 R_K : ℝ) : ℝ := 2 * (e1⁻¹ + e2⁻¹) ^ 2 / R_K ^ 2

/-- Exact ideal-contact `ω^{1/2}` leading coefficient `C(u)` from Theorem 6.1(2) expressed as
concrete integrals over `Γ_int^{id}` and `Γ_D`. -/
noncomputable def idealContactCoeff {Γint ΓD : Type*}
    [MeasurableSpace Γint] [MeasurableSpace ΓD]
    (μint : Measure Γint) (μD : Measure ΓD)
    (T₀ : ℝ) (e1 e2 jumpInt : Γint → ℝ) (ePerp valD : ΓD → ℝ) : ℝ :=
  (T₀ / (2 * Real.sqrt 2)) *
    ((∫ y, seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
     (∫ y, ePerp y * (valD y) ^ 2 ∂μD))

/-- Typed interface capturing the 3D `C^{1,1}` tubular-neighborhood localization and `W^{1,∞}`
divergence-theorem residual estimate (Steps A and B of Theorem 6.1(2)) for a given displacement
field `u` with scaled dissipation `W_ell(ℓ) = ℓ T₀ W_diss(ℓ⁻²; u)`. -/
structure TubularBoundaryLayerData {Γint ΓD : Type*}
    [MeasurableSpace Γint] [MeasurableSpace ΓD]
    (μint : Measure Γint) (μD : Measure ΓD)
    (T₀ : ℝ) (e1 e2 jumpInt : Γint → ℝ) (ePerp valD : ΓD → ℝ)
    (W_diss : ℝ → ℝ) where
  -- For every cutoff parameter η > 0, interior/edge seminorm splitting W_ell = W_int + W_edge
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
  -- Spectral seminorm triangle inequality |√(2 W_ell) - √(2 W_int)| ≤ √(2 W_edge)
  htri : ∀ η > 0, ∀ ell > 0,
    |Real.sqrt (2 * (ell * T₀ * W_diss (ell⁻¹ ^ 2))) - Real.sqrt (2 * W_int η ell)| ≤
      Real.sqrt (2 * W_edge η ell)
  -- Step A: edge remainder bound limsup_{ℓ → 0+} 2 W_edge(η, ℓ) ≤ C_edge * η
  hedge : ∀ η > 0, ∀ᶠ ell in nhdsWithin (0 : ℝ) (Set.Ioi 0),
    2 * W_edge η ell ≤ C_edge * η + ell
  -- Step B: interior smooth-patch boundary-layer limit via W^{1,∞} divergence residual
  -- (note b = -T₀ ϑ_ad gives the T₀² factor in 2 W_ell(b) = 2 ℓ T₀ W_diss(ℓ⁻²))
  hint_lim : ∀ η > 0,
    Filter.Tendsto (fun ell => 2 * W_int η ell) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((T₀ ^ 2 / Real.sqrt 2) *
        ((∫ y, χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
         (∫ y, χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))))
  -- Cutoff convergence to full surface integrals as η → 0+
  hcutoff_lim :
    Filter.Tendsto (fun η =>
      (∫ y, χ_sq η y * seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
      (∫ y, χ_D_sq η y * ePerp y * (valD y) ^ 2 ∂μD))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((∫ y, seriesEffusivity (e1 y) (e2 y) * (jumpInt y) ^ 2 ∂μint) +
             (∫ y, ePerp y * (valD y) ^ 2 ∂μD)))

/-! ## 7. Law 5 Matrix Functions and Isoperimetric Ceilings -/

/-- Hermitian positive-definite square root `A^{1/2}` defined via spectral decomposition. -/
noncomputable def hermitianSqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin N) (Fin N) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) *
    (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))

/-- Hermitian positive-definite inverse square root `A^{-1/2}` defined via spectral
decomposition. -/
noncomputable def hermitianInvSqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin N) (Fin N) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))

/-- Trace of `arctan(Q)` for a Hermitian matrix `Q`, defined via its real eigenvalues:
`tr(arctan Q) = ∑_m arctan(η_m)`. -/
noncomputable def trArctan {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q.IsHermitian) : ℝ :=
  ∑ i : Fin N, Real.arctan (hQ.eigenvalues i)

/-- Payne–Weinberger lower bound `π² D_th / d²` on the first positive Neumann thermal eigenvalue
of a convex body of diameter `d` (Theorem 7.1(2b)). -/
noncomputable def payneWeinbergerBound (D_th d : ℝ) : ℝ := Real.pi ^ 2 * D_th / d ^ 2

/-- 3D Faber–Krahn lower bound `π² D_th (4π / (3 |Ω|))^{2/3}` on the first Dirichlet thermal
eigenvalue of an arbitrary bounded open 3D domain of volume `|Ω|` (Theorem 7.1(2c)). -/
noncomputable def faberKrahnBound (D_th vol : ℝ) : ℝ :=
  Real.pi ^ 2 * D_th * (4 * Real.pi / (3 * vol)) ^ ((2 : ℝ) / 3)

/-- Published Payne–Weinberger inequality input (Payne & Weinberger 1960, Thm. 1; Bebendorf 2003)
for a convex bounded domain of diameter `d > 0` with Neumann Laplacian gap `λ₁^N`. -/
structure PayneWeinbergerInput where
  d : ℝ
  lam1N : ℝ
  hd_pos : 0 < d
  hPW : Real.pi ^ 2 / d ^ 2 ≤ lam1N

/-- Published 3D Faber–Krahn inequality input (Faber 1923; Krahn 1925; Henrot 2006, Thm. 3.2.1)
for a bounded open 3D domain of volume `vol > 0` with Dirichlet Laplacian gap `λ₁^D`. -/
structure FaberKrahnInput where
  vol : ℝ
  lam1D : ℝ
  hvol_pos : 0 < vol
  hFK : Real.pi ^ 2 * (4 * Real.pi / (3 * vol)) ^ ((2 : ℝ) / 3) ≤ lam1D

end ThermoelasticDamping

end
