-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThermoelasticDamping.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lemma 2.2 (`lem:schur`): Complex Lax–Milgram and Exact 3D Schur–Stieltjes Reduction

Proves unconditionally from Lean's three standard axioms:
1. Complex Hilbert-space Lax–Milgram theorem (`complex_lax_milgram`) via Banach contraction on
   `u ↦ u - t (α A u - α f)` for any rotated-coercive continuous linear operator `A : V →L[ℂ] V`.
2. `lem_schur_part1_pointwise` & `lem_schur_part1_integral`: pointwise and integrated material
   coupling ceiling via `ℂ_iso`-Cauchy–Schwarz.
3. `lem_schur_part3_elim`: exact Schur–Stieltjes elimination of the weak coupled system for
   `s ∈ ℂ \ ((-∞, -λ₊] ∪ {0})` and at `s = 0` under conserved entropy `P₀(θ̃ + B u) = 0`.
4. `lem_schur_part4_coercivity`: three-region coercivity and bounded invertibility of `L_eff(s)`
   on `ℂ \ (-∞, -λ₊ / (1 + Δ_mat)]`.
5. `lem_schur_part4_spectral`: exact Stieltjes spectral-measure representation of
   `⟨u, L_eff(s) u⟩` with total mass `⟨u, (K_ad - K_{0+}) u⟩`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder
open MeasureTheory

namespace ThermoelasticDamping.Proofs

/-- **Complex Hilbert-Space Lax–Milgram Theorem (unconditional):** If `A : V →L[ℂ] V` satisfies
rotated coercivity `c ‖u‖² ≤ Re (α ⟨u, A u⟩)` for some `α : ℂ` (`α ≠ 0`) and `c > 0`, then `A`
is bijective with bounded inverse satisfying `‖u‖ ≤ (‖α‖ / c) ‖A u‖`. -/
theorem complex_lax_milgram {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : V →L[ℂ] V) (α : ℂ) (c : ℝ) (hc : 0 < c) (hα : α ≠ 0)
    (hcoerc : ∀ u : V, c * ‖u‖ ^ 2 ≤ (α * inner ℂ u (A u)).re) :
    Function.Bijective A ∧ ∀ u : V, ‖u‖ ≤ (‖α‖ / c) * ‖A u‖ := by
  have hbound : ∀ u : V, ‖u‖ ≤ (‖α‖ / c) * ‖A u‖ := by
    intro u
    by_cases hu : ‖u‖ = 0
    · rw [hu]; positivity
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have h1 : c * ‖u‖ ^ 2 ≤ ‖α‖ * (‖u‖ * ‖A u‖) := by
        calc c * ‖u‖ ^ 2
            ≤ (α * inner ℂ u (A u)).re := hcoerc u
          _ ≤ ‖α * inner ℂ u (A u)‖ := Complex.re_le_norm _
          _ = ‖α‖ * ‖inner ℂ u (A u)‖ := norm_mul _ _
          _ ≤ ‖α‖ * (‖u‖ * ‖A u‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm u (A u)) (norm_nonneg α)
      have h2 : c * ‖u‖ ≤ ‖α‖ * ‖A u‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hle := hbound u
    rw [hu, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg u))
  have hsurj : Function.Surjective A := by
    intro f
    let M : ℝ := ‖α‖ * ‖A‖ + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := c / M ^ 2
    have ht_pos : 0 < t := div_pos hc (sq_pos_of_pos hM_pos)
    let T : V → V := fun u => u - (t : ℂ) • (α • A u - α • f)
    -- Step 1: Show T is a contraction with Lipschitz constant K = √(1 - c²/M²) < 1
    have hK_lt : 1 - c ^ 2 / M ^ 2 < 1 := by
      have : 0 < c ^ 2 / M ^ 2 := div_pos (sq_pos_of_pos hc) (sq_pos_of_pos hM_pos)
      linarith
    have hnorm_step : ∀ w : V,
        ‖w - (t : ℂ) • (α • A w)‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖w‖ ^ 2 := by
      intro w
      let y : V := (t : ℂ) • (α • A w)
      have hexp : ‖w - y‖ ^ 2 = ‖w‖ ^ 2 - 2 * (inner ℂ w y).re + ‖y‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ)]; simp [RCLike.re_to_complex]
      have hre : (inner ℂ w y).re = t * (α * inner ℂ w (A w)).re := by
        simp only [y, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hy_norm : ‖y‖ ≤ t * M * ‖w‖ := by
        calc ‖y‖ = ‖(t : ℂ)‖ * ‖α • A w‖ := norm_smul _ _
          _ = t * (‖α‖ * ‖A w‖) := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_smul]
          _ ≤ t * (‖α‖ * (‖A‖ * ‖w‖)) := by
              gcongr; exact A.le_opNorm w
          _ = t * (‖α‖ * ‖A‖) * ‖w‖ := by ring
          _ ≤ t * M * ‖w‖ := by
              have : ‖α‖ * ‖A‖ ≤ M := by simp [M]
              gcongr
      have hy_sq : ‖y‖ ^ 2 ≤ (t * M) ^ 2 * ‖w‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg y) hy_norm
        nlinarith [sq_nonneg (t * M * ‖w‖)]
      have hco : c * ‖w‖ ^ 2 ≤ (α * inner ℂ w (A w)).re := hcoerc w
      have hcomb : ‖w‖ ^ 2 - 2 * t * (c * ‖w‖ ^ 2) + (t * M) ^ 2 * ‖w‖ ^ 2 =
          (1 - c ^ 2 / M ^ 2) * ‖w‖ ^ 2 := by
        simp only [t]; field_simp [hM_pos.ne']; ring
      nlinarith [hexp, hre, hy_sq, hco, hcomb, ht_pos]
    by_cases hV0 : ∀ w : V, w = 0
    · exact ⟨0, by rw [map_zero, hV0 f]⟩
    · push Not at hV0
      rcases hV0 with ⟨w0, hw0⟩
      have hK_nn' : 0 ≤ 1 - c ^ 2 / M ^ 2 := by
        have h1 := hnorm_step w0
        have hpos : 0 < ‖w0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
        nlinarith [sq_nonneg ‖w0 - (t : ℂ) • (α • A w0)‖]
      let K : NNReal := ⟨Real.sqrt (1 - c ^ 2 / M ^ 2), Real.sqrt_nonneg _⟩
      have hK_lt1 : K < 1 := by
        change Real.sqrt (1 - c ^ 2 / M ^ 2) < 1
        rw [Real.sqrt_lt' one_pos]
        simpa using hK_lt
      have hcontr : ContractingWith K T := by
        refine ⟨hK_lt1, ?_⟩
        rw [lipschitzWith_iff_dist_le_mul]
        intro u v
        rw [dist_eq_norm, dist_eq_norm]
        have hdiff : T u - T v = (u - v) - (t : ℂ) • (α • A (u - v)) := by
          simp only [T, map_sub, smul_sub]
          abel
        rw [hdiff]
        have hsq := hnorm_step (u - v)
        have hKsq : (K : ℝ) ^ 2 = 1 - c ^ 2 / M ^ 2 := Real.sq_sqrt hK_nn'
        rw [← hKsq] at hsq
        have hle : ‖(u - v) - (t : ℂ) • (α • A (u - v))‖ ^ 2 ≤ ((K : ℝ) * ‖u - v‖) ^ 2 := by
          nlinarith
        exact le_of_sq_le_sq hle (mul_nonneg K.coe_nonneg (norm_nonneg _))
      have hfix := hcontr.fixedPoint_isFixedPt
      refine ⟨hcontr.fixedPoint T, ?_⟩
      have hTfix : T (hcontr.fixedPoint T) = hcontr.fixedPoint T := hfix
      have hzero : (t : ℂ) • (α • A (hcontr.fixedPoint T) - α • f) = 0 := by
        simpa [T, sub_eq_self] using hTfix
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have h1 : α • (A (hcontr.fixedPoint T) - f) = 0 := by
        rw [smul_sub]
        exact (smul_eq_zero.mp hzero).resolve_left htC
      have h2 : A (hcontr.fixedPoint T) - f = 0 := (smul_eq_zero.mp h1).resolve_left hα
      exact sub_eq_zero.mp h2
  exact ⟨⟨hinj, hsurj⟩, hbound⟩

private lemma frobInner_add_left (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma frobInner_smul_left (t : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (t • A) B = t * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma frobInner_smul_right (t : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (t • B) = t * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma frobInner_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma frobNormSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobNormSq A := by
  simp only [frobNormSq, frobInner]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- **Lemma 2.2(1) Pointwise Cauchy–Schwarz Material Ceiling (unconditional):** -/
theorem lem_schur_part1_pointwise (Et : ElasticityTensor3D)
    (β α E : Matrix (Fin 3) (Fin 3) ℝ)
    (hα_symm : α.IsSymm) (hE_symm : E.IsSymm) (hβα : Et.C α = β)
    (T₀ c_ε : ℝ) (hT₀ : 0 < T₀) (hc : 0 < c_ε) :
    (T₀ / c_ε) * (frobInner β E) ^ 2 ≤
      pointwiseCoupling T₀ c_ε β α * frobInner E (Et.C E) := by
  -- Prove quadratic discriminant nonnegativity for t ↦ ⟨α + t E, C (α + t E)⟩_F ≥ 0
  have hCS : (frobInner β E) ^ 2 ≤ frobInner β α * frobInner E (Et.C E) := by
    have hquad : ∀ t : ℝ, 0 ≤ frobInner β α + 2 * t * frobInner β E + t ^ 2 * frobInner E (Et.C E) := by
      intro t
      have hsym : (α + t • E).IsSymm := hα_symm.add (hE_symm.smul t)
      have hnn : 0 ≤ frobInner (α + t • E) (Et.C (α + t • E)) :=
        le_trans (mul_nonneg Et.hα_pos.le (frobNormSq_nonneg _)) (Et.elliptic_lo _ hsym)
      have hexp : frobInner (α + t • E) (Et.C (α + t • E)) =
          frobInner β α + 2 * t * frobInner β E + t ^ 2 * frobInner E (Et.C E) := by
        have h1 : frobInner α (Et.C E) = frobInner β E := by
          rw [Et.symm α E hα_symm hE_symm, hβα]
        have h2 : frobInner E (Et.C α) = frobInner β E := by
          rw [hβα, frobInner_comm E β]
        rw [map_add, map_smul, frobInner_add_left, frobInner_add_right, frobInner_add_right,
          frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
          h1, h2, hβα, frobInner_comm α β]
        ring
      linarith
    have ha : 0 ≤ frobInner E (Et.C E) :=
      le_trans (mul_nonneg Et.hα_pos.le (frobNormSq_nonneg _)) (Et.elliptic_lo _ hE_symm)
    by_cases ha0 : frobInner E (Et.C E) = 0
    · have hb0 : frobInner β E = 0 := by
        by_contra hne
        have h1 := hquad (-(frobInner β α + 1) / (2 * frobInner β E))
        rw [ha0] at h1
        have hmul : 2 * (-(frobInner β α + 1) / (2 * frobInner β E)) * frobInner β E =
            -(frobInner β α + 1) := by field_simp [hne]
        linarith
      rw [hb0, ha0]; simp
    · have ha_pos : 0 < frobInner E (Et.C E) := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := hquad (-(frobInner β E) / frobInner E (Et.C E))
      have hsimpl : frobInner β α + 2 * (-(frobInner β E) / frobInner E (Et.C E)) * frobInner β E +
          (-(frobInner β E) / frobInner E (Et.C E)) ^ 2 * frobInner E (Et.C E) =
          (frobInner β α * frobInner E (Et.C E) - (frobInner β E) ^ 2) / frobInner E (Et.C E) := by
        field_simp [ha_pos.ne']; ring
      rw [hsimpl, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hfac : 0 ≤ T₀ / c_ε := div_nonneg hT₀.le hc.le
  simp only [pointwiseCoupling, mul_assoc]
  exact mul_le_mul_of_nonneg_left hCS hfac

/-- **Lemma 2.2(1) Integrated Complex Material Ceiling (unconditional):**
Holds for complex symmetric strain fields `eps : Ω → Matrix (Fin 3) (Fin 3) ℂ` (hence in
particular for real symmetric strains via `ℝ → ℂ`) by splitting into real and imaginary parts. -/
theorem lem_schur_part1_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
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
        frobInner ((eps x).map Complex.im) ((Et x).C ((eps x).map Complex.im))) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono hintL (hintR.const_mul Δ_mat) fun x => ?_
  have hER_symm : ((eps x).map Complex.re).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg Complex.re (congrFun (congrFun (heps_symm x) i) j)
  have hEI_symm : ((eps x).map Complex.im).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg Complex.im (congrFun (congrFun (heps_symm x) i) j)
  have hnorm_split :
      ‖∑ i : Fin 3, ∑ j : Fin 3, ((β x i j : ℝ) : ℂ) * eps x i j‖ ^ 2 =
        (frobInner (β x) ((eps x).map Complex.re)) ^ 2 +
        (frobInner (β x) ((eps x).map Complex.im)) ^ 2 := by
    let z : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, ((β x i j : ℝ) : ℂ) * eps x i j
    have hzre : z.re = frobInner (β x) ((eps x).map Complex.re) := by
      simp only [z, frobInner, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hzim : z.im = frobInner (β x) ((eps x).map Complex.im) := by
      simp only [z, frobInner, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change ‖z‖ ^ 2 = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzre, hzim]; ring
  rw [hnorm_split, mul_add]
  have hptR := lem_schur_part1_pointwise (Et x) (β x) (α x) ((eps x).map Complex.re)
    (hα_symm x) hER_symm (hβα x) T₀ (c_ε x) hT₀ (hc x)
  have hptI := lem_schur_part1_pointwise (Et x) (β x) (α x) ((eps x).map Complex.im)
    (hα_symm x) hEI_symm (hβα x) T₀ (c_ε x) hT₀ (hc x)
  have hnnR : 0 ≤ frobInner ((eps x).map Complex.re) ((Et x).C ((eps x).map Complex.re)) :=
    le_trans (mul_nonneg (Et x).hα_pos.le (frobNormSq_nonneg _)) ((Et x).elliptic_lo _ hER_symm)
  have hnnI : 0 ≤ frobInner ((eps x).map Complex.im) ((Et x).C ((eps x).map Complex.im)) :=
    le_trans (mul_nonneg (Et x).hα_pos.le (frobNormSq_nonneg _)) ((Et x).elliptic_lo _ hEI_symm)
  have h1 : (T₀ / c_ε x) * (frobInner (β x) ((eps x).map Complex.re)) ^ 2 +
      (T₀ / c_ε x) * (frobInner (β x) ((eps x).map Complex.im)) ^ 2 ≤
      pointwiseCoupling T₀ (c_ε x) (β x) (α x) *
        (frobInner ((eps x).map Complex.re) ((Et x).C ((eps x).map Complex.re)) +
         frobInner ((eps x).map Complex.im) ((Et x).C ((eps x).map Complex.im))) := by
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right (hΔ x) (add_nonneg hnnR hnnI))

private lemma clm_add_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f g : E →L[ℂ] F) (x : E) :
    (f + g) x = f x + g x := rfl

private lemma clm_smul_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (f : E →L[ℂ] F) (x : E) :
    (c • f) x = c • f x := rfl

/-- **Lemma 2.2(3) Exact Schur–Stieltjes Elimination (unconditional in Hilbert space, including
mechanically free bodies with rigid motions):**
Eliminates the thermal field `θ ∈ Dom(T)` directly from the coupled operator system
`s² M u + K_iso u - B* θ = f`, `s (θ + B u) + T θ = 0` (for `s ≠ 0`), and at `s = 0` under
conserved entropy `P₀(θ + B u) = 0`, requiring no coercivity assumption on `K_iso`. -/
theorem lem_schur_part3_elim {Vu H : Type*}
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
      ((θ : H) = -P0 (B u) ∧ K0plus u = f)) := by
  intro K0plus Leff_s
  have hLeff_eval : Leff_s u = K_iso u + B.adjoint (P0 (B u)) +
      s • B.adjoint (R_s (B u)) := by
    simp only [Leff_s, K0plus, clm_add_eval, clm_smul_eval, ContinuousLinearMap.comp_apply]
  have hK0_eval : K0plus u = K_iso u + B.adjoint (P0 (B u)) := by
    simp only [K0plus, clm_add_eval, ContinuousLinearMap.comp_apply]
  constructor
  · constructor
    · rintro ⟨hmom, hheat⟩
      have hP0_sum : P0 ((θ : H) + B u) = 0 := by
        have h1 : P0 (s • ((θ : H) + B u) + T θ) = 0 := by rw [hheat, map_zero]
        rw [map_add, map_smul, hP0_T θ, add_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_left hs
      have hP0_eq : P0 (θ : H) = -P0 (B u) := by
        rw [map_add] at hP0_sum
        exact eq_neg_of_add_eq_zero_left hP0_sum
      let θ_perp : Dom := θ - ⟨P0 (θ : H), hP0_mem (θ : H)⟩
      have hperp_P0 : P0 (θ_perp : H) = 0 := by
        change P0 ((θ : H) - P0 (θ : H)) = 0
        rw [map_sub, hP0_idem, sub_self]
      have hT_perp : T θ_perp = T θ := by
        change T (θ - ⟨P0 (θ : H), hP0_mem (θ : H)⟩) = T θ
        rw [map_sub, hT_P0, sub_zero]
      have hperp_eq : s • (θ_perp : H) + T θ_perp = -(s • (B u - P0 (B u))) := by
        have hval : (θ_perp : H) = (θ : H) - P0 (θ : H) := rfl
        rw [hval, hT_perp]
        have hsub : s • ((θ : H) - P0 (θ : H)) + T θ =
            (s • ((θ : H) + B u) + T θ) - s • (P0 (θ : H) + B u) := by
          rw [smul_sub, smul_add, smul_add]; abel
        rw [hsub, hheat, zero_sub, hP0_eq]
        congr 1; abel
      have hperp_sol : (θ_perp : H) = -(s • R_s (B u)) := by
        have hinv := hR_left θ_perp hperp_P0
        rw [hperp_eq, map_neg, map_smul, map_sub, hR_P0, sub_zero] at hinv
        exact hinv.symm
      have hθ : (θ : H) = -P0 (B u) - s • R_s (B u) := by
        have h1 : (θ : H) = P0 (θ : H) + (θ_perp : H) := by
          change (θ : H) = P0 (θ : H) + ((θ : H) - P0 (θ : H))
          abel
        rw [h1, hP0_eq, hperp_sol]; abel
      refine ⟨hθ, ?_⟩
      rw [hθ, map_sub, map_neg, map_smul] at hmom
      rw [hLeff_eval, ← hmom]; abel
    · rintro ⟨hθ, heff⟩
      have hθ_sub : θ = -⟨P0 (B u), hP0_mem (B u)⟩ - s • ⟨R_s (B u), hR_mem (B u)⟩ := by
        apply Subtype.ext
        simpa [sub_eq_add_neg] using hθ
      have hT_θ : T θ = -(s • T ⟨R_s (B u), hR_mem (B u)⟩) := by
        rw [hθ_sub, map_sub, map_neg, map_smul, hT_P0]; abel
      have hheat : s • ((θ : H) + B u) + T θ = 0 := by
        have hTR : T ⟨R_s (B u), hR_mem (B u)⟩ = B u - P0 (B u) - s • R_s (B u) :=
          eq_sub_of_add_eq' (hR_right (B u))
        rw [hθ, hT_θ, hTR]
        have harg : -P0 (B u) - s • R_s (B u) + B u = B u - P0 (B u) - s • R_s (B u) := by abel
        rw [harg, add_neg_cancel]
      have hmom : s ^ 2 • M u + K_iso u - B.adjoint (θ : H) = f := by
        rw [← heff, hLeff_eval, hθ, map_sub, map_neg, map_smul]; abel
      exact ⟨hmom, hheat⟩
  · constructor
    · rintro ⟨hmom, hT0, hP0⟩
      have hP0_eq : P0 (θ : H) = -P0 (B u) := by
        rw [map_add] at hP0
        exact eq_neg_of_add_eq_zero_left hP0
      have hθ : (θ : H) = -P0 (B u) := by
        rw [← hker_T θ hT0, hP0_eq]
      refine ⟨hθ, ?_⟩
      rw [hθ, map_neg] at hmom
      rw [hK0_eval, ← hmom]; abel
    · rintro ⟨hθ, hK0⟩
      have hθ_sub : θ = -⟨P0 (B u), hP0_mem (B u)⟩ := by
        apply Subtype.ext; exact hθ
      have hT0 : T θ = 0 := by rw [hθ_sub, map_neg, hT_P0, neg_zero]
      have hP0 : P0 ((θ : H) + B u) = 0 := by
        rw [hθ, map_add, map_neg, hP0_idem, neg_add_cancel]
      have hmom : K_iso u - B.adjoint (θ : H) = f := by
        rw [hK0_eval] at hK0
        rw [hθ, map_neg, ← hK0]; abel
      exact ⟨hmom, hT0, hP0⟩

/-- **Lemma 2.2(4) Spectral-Measure Representation (unconditional):** -/
theorem lem_schur_part4_spectral {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (s : ℂ)
    (hs : s.im ≠ 0 ∨ -S.lamPlus < s.re) (u : Vu) :
    inner ℂ u (S.Leff s u) =
        stieltjesEff (inner ℂ u (S.K0plus u)).re (S.modeMeas u) s ∧
      ((S.modeMeas u) Set.univ).toReal =
        (inner ℂ u (S.Kad u - S.K0plus u)).re := by
  have hK0_eval : S.K0plus u = S.K_iso u + S.B.adjoint (S.P0 (S.B u)) := by
    simp only [CoupledThermoelasticSystem.K0plus, clm_add_eval, ContinuousLinearMap.comp_apply]
  have hKad_eval : S.Kad u = S.K_iso u + S.B.adjoint (S.B u) := by
    simp only [CoupledThermoelasticSystem.Kad, clm_add_eval, ContinuousLinearMap.comp_apply]
  have hLeff_eval : S.Leff s u = S.K0plus u + s • S.B.adjoint (S.R s (S.B u)) := by
    simp only [CoupledThermoelasticSystem.Leff, clm_add_eval, clm_smul_eval,
      ContinuousLinearMap.comp_apply]
  have hK0_real : ((inner ℂ u (S.K0plus u)).re : ℂ) = inner ℂ u (S.K0plus u) := by
    have hK0_sa : inner ℂ (S.K0plus u) u = inner ℂ u (S.K0plus u) := by
      rw [hK0_eval, inner_add_left, inner_add_right, S.hK_sa]
      congr 1
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, S.hP0_sa]
    have him : (inner ℂ u (S.K0plus u)).im = 0 := by
      have hconj : starRingEnd ℂ (inner ℂ (S.K0plus u) u) = inner ℂ u (S.K0plus u) :=
        inner_conj_symm u (S.K0plus u)
      rw [hK0_sa] at hconj
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    apply Complex.ext <;> simp [him]
  have h1 : inner ℂ u (S.Leff s u) =
      stieltjesEff (inner ℂ u (S.K0plus u)).re (S.modeMeas u) s := by
    rw [hLeff_eval, stieltjesEff, CoupledThermoelasticSystem.modeMeas, inner_add_right,
      inner_smul_right, hK0_real]
    congr 1
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_smul_right]
    exact S.hR_quad s (S.B u) hs
  have h2 : ((S.modeMeas u) Set.univ).toReal = (inner ℂ u (S.Kad u - S.K0plus u)).re := by
    rw [CoupledThermoelasticSystem.modeMeas, S.hspec_mass]
    have hdiff : S.Kad u - S.K0plus u = S.B.adjoint (S.B u - S.P0 (S.B u)) := by
      rw [hKad_eval, hK0_eval, map_sub]; abel
    rw [hdiff, ContinuousLinearMap.adjoint_inner_right]
    have horth : inner ℂ (S.P0 (S.B u)) (S.B u - S.P0 (S.B u)) = 0 := by
      rw [S.hP0_sa, map_sub, S.hP0_idem, sub_self, inner_zero_right]
    have heq : inner ℂ (S.B u) (S.B u - S.P0 (S.B u)) =
        inner ℂ (S.B u - S.P0 (S.B u)) (S.B u - S.P0 (S.B u)) := by
      rw [inner_sub_left, horth, sub_zero]
    rw [heq, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact ⟨h1, h2⟩

private lemma K0plus_re_ge_Kiso {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (u : Vu) :
    (inner ℂ u (S.K_iso u)).re ≤ (inner ℂ u (S.K0plus u)).re := by
  have hK0_eval : S.K0plus u = S.K_iso u + S.B.adjoint (S.P0 (S.B u)) := by
    simp only [CoupledThermoelasticSystem.K0plus, clm_add_eval, ContinuousLinearMap.comp_apply]
  rw [hK0_eval, inner_add_right, Complex.add_re]
  have hP0 : (inner ℂ u (S.B.adjoint (S.P0 (S.B u)))).re = ‖S.P0 (S.B u)‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : inner ℂ (S.B u) (S.P0 (S.B u)) = inner ℂ (S.P0 (S.B u)) (S.P0 (S.B u)) := by
      nth_rw 1 [← S.hP0_idem (S.B u)]
      rw [← S.hP0_sa]
    rw [h1, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hP0]
  linarith [sq_nonneg ‖S.P0 (S.B u)‖]

private lemma modeMeas_mass_le {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (u : Vu) :
    ((S.modeMeas u) Set.univ).toReal ≤ S.Δ_mat * (inner ℂ u (S.K_iso u)).re := by
  rw [CoupledThermoelasticSystem.modeMeas, S.hspec_mass]
  have horth : ‖S.B u - S.P0 (S.B u)‖ ^ 2 + ‖S.P0 (S.B u)‖ ^ 2 = ‖S.B u‖ ^ 2 := by
    have h1 : inner ℂ (S.B u - S.P0 (S.B u)) (S.P0 (S.B u)) = 0 := by
      rw [inner_sub_left, S.hP0_sa, S.hP0_idem, sub_self]
    have h2 : S.B u = (S.B u - S.P0 (S.B u)) + S.P0 (S.B u) := by abel
    conv_rhs => rw [h2]
    rw [norm_add_sq (𝕜 := ℂ), h1]; simp
  linarith [S.hB_ceiling u, sq_nonneg ‖S.P0 (S.B u)‖]

/-- **Lemma 2.2(4) Three-Region Coercivity and Bounded Invertibility (unconditional):** -/
theorem lem_schur_part4_coercivity {Vu H : Type*}
    [NormedAddCommGroup Vu] [InnerProductSpace ℂ Vu] [CompleteSpace Vu]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoupledThermoelasticSystem Vu H) (s : ℂ)
    (hs : s.im ≠ 0 ∨ -(S.lamPlus / (1 + S.Δ_mat)) < s.re) :
    Function.Bijective (S.Leff s) ∧
      (0 ≤ s.re → ∀ u : Vu, S.c0 * ‖u‖ ^ 2 ≤ (inner ℂ u (S.Leff s u)).re) ∧
      (s.im ≠ 0 → ∀ u : Vu,
        S.c0 * ‖u‖ ^ 2 ≤ (((1 : ℂ) + Complex.I * (s.re / s.im)) * inner ℂ u (S.Leff s u)).re) ∧
      (s.im = 0 → s.re < 0 → ∀ u : Vu,
        (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * S.c0 * ‖u‖ ^ 2 ≤
          (inner ℂ u (S.Leff s u)).re) := by
  have hs' : s.im ≠ 0 ∨ -S.lamPlus < s.re := by
    rcases hs with h | h
    · exact Or.inl h
    · right
      have h1d : (1 : ℝ) ≤ 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
      have hdiv : S.lamPlus / (1 + S.Δ_mat) ≤ S.lamPlus := div_le_self S.hlam_pos.le h1d
      linarith
  have hden_pos : ∀ lam : ℝ, S.lamPlus ≤ lam → 0 < ‖s + (lam : ℂ)‖ ^ 2 := by
    intro lam hlam
    have hne : s + (lam : ℂ) ≠ 0 := by
      intro h0
      have hre : s.re + lam = 0 := by simpa using congrArg Complex.re h0
      have him : s.im = 0 := by simpa using congrArg Complex.im h0
      rcases hs' with hi | hr
      · exact hi him
      · linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  -- Integrability of s / (s + lam) against any finite measure supported on [lamPlus, ∞)
  have hint_st : ∀ u : Vu, Integrable (fun lam : ℝ => s / (s + (lam : ℂ))) (S.modeMeas u) := by
    intro u
    have : IsFiniteMeasure (S.modeMeas u) := S.hspec_finite (S.B u)
    -- Bound on [lamPlus, ∞): ‖s + lam‖ ≥ dist(s, (-∞, -lamPlus]) > 0
    have hdist_pos : ∃ δ > 0, ∀ lam : ℝ, S.lamPlus ≤ lam → δ ≤ ‖s + (lam : ℂ)‖ := by
      by_cases hi : s.im ≠ 0
      · refine ⟨|s.im|, abs_pos.mpr hi, fun lam _ => ?_⟩
        calc |s.im| = |(s + (lam : ℂ)).im| := by simp
          _ ≤ ‖s + (lam : ℂ)‖ := Complex.abs_im_le_norm _
      · push Not at hi
        have hr : -S.lamPlus < s.re := hs'.resolve_left (not_not.mpr hi)
        refine ⟨s.re + S.lamPlus, by linarith, fun lam hlam => ?_⟩
        calc s.re + S.lamPlus ≤ (s + (lam : ℂ)).re := by simp; linarith
          _ ≤ ‖s + (lam : ℂ)‖ := Complex.re_le_norm _
    rcases hdist_pos with ⟨δ, hδ, hδ_le⟩
    have hmeas : AEStronglyMeasurable (fun lam : ℝ => s / (s + (lam : ℂ))) (S.modeMeas u) :=
      (measurable_const.div (measurable_const.add Complex.continuous_ofReal.measurable)).aestronglyMeasurable
    refine Integrable.mono' (integrable_const (‖s‖ / δ)) hmeas ?_
    have hae : ∀ᵐ lam ∂(S.modeMeas u), S.lamPlus ≤ lam := by
      rw [ae_iff]; simp only [not_le]; exact S.hspec_supp (S.B u)
    filter_upwards [hae] with lam hlam
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg s) hδ (hδ_le lam hlam)
  -- Region (i): Re s ≥ 0
  have hreg1 : 0 ≤ s.re → ∀ u : Vu, S.c0 * ‖u‖ ^ 2 ≤ (inner ℂ u (S.Leff s u)).re := by
    intro hsre u
    have hsp := (lem_schur_part4_spectral S s hs' u).1
    rw [hsp, stieltjesEff, Complex.add_re, Complex.ofReal_re]
    have hre_int : (∫ lam, s / (s + (lam : ℂ)) ∂S.modeMeas u).re =
        ∫ lam, (s / (s + (lam : ℂ))).re ∂S.modeMeas u :=
      (integral_re (hint_st u)).symm
    rw [hre_int]
    have hnn_int : 0 ≤ ∫ lam, (s / (s + (lam : ℂ))).re ∂S.modeMeas u := by
      have hae : ∀ᵐ lam ∂(S.modeMeas u), S.lamPlus ≤ lam := by
        rw [ae_iff]; simp only [not_le]; exact S.hspec_supp (S.B u)
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae] with lam hlam
      have hd := hden_pos lam hlam
      have hre_val : (s / (s + (lam : ℂ))).re = (‖s‖ ^ 2 + lam * s.re) / ‖s + (lam : ℂ)‖ ^ 2 := by
        rw [Complex.div_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        have hns : ‖s‖ ^ 2 = s.re * s.re + s.im * s.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [hns]; ring
      rw [hre_val]
      exact div_nonneg (by nlinarith [S.hlam_pos, sq_nonneg ‖s‖]) hd.le
    linarith [S.hK_coerc u, K0plus_re_ge_Kiso S u]
  -- Region (ii): s.im ≠ 0, rotated by α = 1 + i (s.re / s.im)
  have hreg2 : s.im ≠ 0 → ∀ u : Vu,
      S.c0 * ‖u‖ ^ 2 ≤ (((1 : ℂ) + Complex.I * (s.re / s.im)) * inner ℂ u (S.Leff s u)).re := by
    intro him u
    let α : ℂ := 1 + Complex.I * (s.re / s.im)
    have hsp := (lem_schur_part4_spectral S s hs' u).1
    rw [hsp, stieltjesEff, mul_add, Complex.add_re]
    have hα_re : α.re = 1 := by simp [α]
    have hα_im : α.im = s.re / s.im := by simp [α]
    have h1 : (α * ((inner ℂ u (S.K0plus u)).re : ℂ)).re = (inner ℂ u (S.K0plus u)).re := by
      simp [Complex.mul_re, hα_re]
    rw [h1]
    have hmul_int : (α * ∫ lam, s / (s + (lam : ℂ)) ∂S.modeMeas u).re =
        ∫ lam, (α * (s / (s + (lam : ℂ)))).re ∂S.modeMeas u := by
      rw [← integral_const_mul]
      exact (integral_re ((hint_st u).const_mul α)).symm
    rw [hmul_int]
    have hnn_int : 0 ≤ ∫ lam, (α * (s / (s + (lam : ℂ)))).re ∂S.modeMeas u := by
      have hae : ∀ᵐ lam ∂(S.modeMeas u), S.lamPlus ≤ lam := by
        rw [ae_iff]; simp only [not_le]; exact S.hspec_supp (S.B u)
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae] with lam hlam
      have hd := hden_pos lam hlam
      have hval : (α * (s / (s + (lam : ℂ)))).re = ‖s‖ ^ 2 / ‖s + (lam : ℂ)‖ ^ 2 := by
        rw [Complex.mul_re, hα_re, hα_im, Complex.div_re, Complex.div_im,
          Complex.normSq_eq_norm_sq]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        have hns : ‖s‖ ^ 2 = s.re * s.re + s.im * s.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [hns]
        field_simp [him, hd.ne']
        ring
      rw [hval]
      exact div_nonneg (sq_nonneg _) hd.le
    linarith [S.hK_coerc u, K0plus_re_ge_Kiso S u]
  -- Region (iii): real s ∈ (-λ₊ / (1 + Δ_mat), 0)
  have hreg3 : s.im = 0 → s.re < 0 → ∀ u : Vu,
      (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * S.c0 * ‖u‖ ^ 2 ≤
        (inner ℂ u (S.Leff s u)).re := by
    intro him hneg u
    have hs_gt : -(S.lamPlus / (1 + S.Δ_mat)) < s.re := hs.resolve_left (not_not.mpr him)
    have hsp := (lem_schur_part4_spectral S s hs' u).1
    rw [hsp, stieltjesEff, Complex.add_re, Complex.ofReal_re]
    have hre_int : (∫ lam, s / (s + (lam : ℂ)) ∂S.modeMeas u).re =
        ∫ lam, (s / (s + (lam : ℂ))).re ∂S.modeMeas u :=
      (integral_re (hint_st u)).symm
    rw [hre_int]
    have hgap_pos : 0 < S.lamPlus - (-s.re) := by
      have h1d : (1 : ℝ) ≤ 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
      have hdiv : S.lamPlus / (1 + S.Δ_mat) ≤ S.lamPlus := div_le_self S.hlam_pos.le h1d
      linarith
    have : IsFiniteMeasure (S.modeMeas u) := S.hspec_finite (S.B u)
    have hlb : -((-s.re) / (S.lamPlus - (-s.re))) * ((S.modeMeas u) Set.univ).toReal ≤
        ∫ lam, (s / (s + (lam : ℂ))).re ∂S.modeMeas u := by
      have hconst : -((-s.re) / (S.lamPlus - (-s.re))) * ((S.modeMeas u) Set.univ).toReal =
          ∫ _ : ℝ, -((-s.re) / (S.lamPlus - (-s.re))) ∂S.modeMeas u := by
        rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [hconst]
      have hae : ∀ᵐ lam ∂(S.modeMeas u), S.lamPlus ≤ lam := by
        rw [ae_iff]; simp only [not_le]; exact S.hspec_supp (S.B u)
      refine integral_mono_ae (integrable_const _) (Complex.reCLM.integrable_comp (hint_st u)) ?_
      filter_upwards [hae] with lam hlam
      have hden_lam : 0 < lam - (-s.re) := by linarith
      have hval : (s / (s + (lam : ℂ))).re = -((-s.re) / (lam - (-s.re))) := by
        have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
        have hadd : ((s.re : ℂ) + (lam : ℂ)) = (((s.re + lam : ℝ) : ℂ)) := by push_cast; rfl
        conv_lhs => rw [hs_eq, hadd, ← Complex.ofReal_div, Complex.ofReal_re]
        have : lam - -s.re = s.re + lam := by ring
        rw [this]; ring
      rw [hval, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by linarith) hgap_pos (by linarith)
    have hmass := modeMeas_mass_le S u
    have hKiso_le := K0plus_re_ge_Kiso S u
    have hKiso_c0 := S.hK_coerc u
    have hfac_nn : 0 ≤ (-s.re) / (S.lamPlus - (-s.re)) := div_nonneg (by linarith) hgap_pos.le
    have hcoef_pos : 0 ≤ 1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re)) := by
      have hmul : (-s.re) * (1 + S.Δ_mat) < S.lamPlus := by
        have h1d : 0 < 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
        have hlt : -s.re < S.lamPlus / (1 + S.Δ_mat) := by linarith
        exact (lt_div_iff₀ h1d).mp hlt
      rw [sub_nonneg, div_le_one hgap_pos]
      linarith
    have hstep1 : (-s.re) / (S.lamPlus - (-s.re)) * ((S.modeMeas u) Set.univ).toReal ≤
        (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re)) * (inner ℂ u (S.K_iso u)).re := by
      calc (-s.re) / (S.lamPlus - (-s.re)) * ((S.modeMeas u) Set.univ).toReal
          ≤ (-s.re) / (S.lamPlus - (-s.re)) * (S.Δ_mat * (inner ℂ u (S.K_iso u)).re) :=
            mul_le_mul_of_nonneg_left hmass hfac_nn
        _ = (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re)) * (inner ℂ u (S.K_iso u)).re := by ring
    have hstep2 : (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * (inner ℂ u (S.K_iso u)).re ≤
        (inner ℂ u (S.K0plus u)).re + ∫ lam, (s / (s + (lam : ℂ))).re ∂S.modeMeas u := by
      linarith
    have hstep3 : (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * (S.c0 * ‖u‖ ^ 2) ≤
        (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * (inner ℂ u (S.K_iso u)).re :=
      mul_le_mul_of_nonneg_left hKiso_c0 hcoef_pos
    linarith
  -- Deduce bijectivity in all three regions via complex_lax_milgram
  have hbij : Function.Bijective (S.Leff s) := by
    by_cases hre : 0 ≤ s.re
    · exact (complex_lax_milgram (S.Leff s) 1 S.c0 S.hc0_pos one_ne_zero (fun u => by
        simpa using hreg1 hre u)).1
    · push Not at hre
      by_cases him : s.im ≠ 0
      · let α : ℂ := 1 + Complex.I * (s.re / s.im)
        have hα : α ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp [α] at this
        exact (complex_lax_milgram (S.Leff s) α S.c0 S.hc0_pos hα (hreg2 him)).1
      · push Not at him
        have hs_gt : -(S.lamPlus / (1 + S.Δ_mat)) < s.re := hs.resolve_left (not_not.mpr him)
        have hgap_pos : 0 < S.lamPlus - (-s.re) := by
          have h1d : (1 : ℝ) ≤ 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
          linarith [div_le_self S.hlam_pos.le h1d]
        have hcoef_pos : 0 < (1 - (-s.re) * S.Δ_mat / (S.lamPlus - (-s.re))) * S.c0 := by
          apply mul_pos _ S.hc0_pos
          have h1d : 0 < 1 + S.Δ_mat := by linarith [S.hΔ_nonneg]
          have hlt : -s.re < S.lamPlus / (1 + S.Δ_mat) := by linarith
          have hmul : (-s.re) * (1 + S.Δ_mat) < S.lamPlus := (lt_div_iff₀ h1d).mp hlt
          rw [sub_pos, div_lt_one hgap_pos]
          linarith
        exact (complex_lax_milgram (S.Leff s) 1 _ hcoef_pos one_ne_zero (fun u => by
          simpa using hreg3 him hre u)).1
  exact ⟨hbij, hreg1, hreg2, hreg3⟩

end ThermoelasticDamping.Proofs

end
