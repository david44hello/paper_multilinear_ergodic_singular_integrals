-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Lemma 2.3: Self-Contained Tracial Noncommutative Azuma–Hoeffding Inequality

Self-contained proofs on any concrete `FiniteVNA H`:
- (a) Kaplansky projection subadditivity (binary and countable);
- (b) Araki–Lieb–Thirring and tracial Golden–Thompson `τ(e^{A+B}) ≤ τ(e^A e^B)` via
  Hadamard's three-lines theorem and Strang–Trotter;
- (c) Dimension-free tracial noncommutative Azuma–Hoeffding inequality via `2 × 2`
  Hermitian dilation on `H ⊕ H`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology Classical InnerProductSpace CStarAlgebra
open Filter Set

namespace MultilinearErgodic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 0: C*-Algebra Structure, Spectral Order, Trace, and Projections -/

private instance instIsClosedVNA (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  VonNeumannAlgebra.isClosed_carrier M

@[reducible]
private noncomputable def instPartialOrderVNAElem (M : VonNeumannAlgebra H) :
    PartialOrder (VNAElem M) :=
  CStarAlgebra.spectralOrder (VNAElem M)

private lemma instStarOrderedRingVNAElem (M : VonNeumannAlgebra H) :
    @StarOrderedRing (VNAElem M) _ (instPartialOrderVNAElem M) _ :=
  CStarAlgebra.spectralOrderedRing (VNAElem M)

@[reducible]
private noncomputable def instNormedAlgebraRatVNAElem (M : VonNeumannAlgebra H) :
    NormedAlgebra ℚ (VNAElem M) :=
  NormedAlgebra.restrictScalars ℚ ℂ (VNAElem M)

@[reducible]
private noncomputable def instAlgebraRealVNAProd (M : VonNeumannAlgebra H) :
    Algebra ℝ (VNAElem M × VNAElem M) :=
  (inferInstance : NormedAlgebra ℝ (VNAElem M × VNAElem M)).toAlgebra

attribute [local instance] instPartialOrderVNAElem instStarOrderedRingVNAElem
  instNormedAlgebraRatVNAElem instAlgebraRealVNAProd

private lemma instIsometricCFCRealVNAProd (M : VonNeumannAlgebra H) :
    IsometricContinuousFunctionalCalculus ℝ (VNAElem M × VNAElem M) IsSelfAdjoint :=
  @IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (VNAElem M × VNAElem M) inferInstance

attribute [local instance] instIsometricCFCRealVNAProd

/-- Internal tracial von Neumann algebra record (omitting `τ_normal` so it lifts immediately
to `2 × 2` matrix algebras without dyadic spectral approximation). -/
private structure TracialVNA (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  M : VonNeumannAlgebra E
  τ : VNAElem M →L[ℂ] ℂ
  τ_one : τ 1 = 1
  τ_pos : ∀ x : VNAElem M, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0
  τ_faithful : ∀ x : VNAElem M, τ (star x * x) = 0 → x = 0
  τ_tracial : ∀ x y : VNAElem M, τ (x * y) = τ (y * x)

@[reducible]
private def FiniteVNA.toTracialVNA (V : FiniteVNA H) : TracialVNA H where
  M := V.M
  τ := V.τ
  τ_one := V.τ_one
  τ_pos := V.τ_pos
  τ_faithful := V.τ_faithful
  τ_tracial := V.τ_tracial

private structure TracialCondExp (V : TracialVNA H) (N : VonNeumannAlgebra H) (_hN : N ≤ V.M)
    (E : VNAElem V.M →L[ℂ] VNAElem V.M) : Prop where
  mem_sub : ∀ x : VNAElem V.M, (E x : H →L[ℂ] H) ∈ N
  trace_eq : ∀ y : VNAElem V.M, (y : H →L[ℂ] H) ∈ N → ∀ x : VNAElem V.M,
    V.τ (y * E x) = V.τ (y * x)
  pos_pres : ∀ x : VNAElem V.M, ∃ y : VNAElem V.M, E (star x * x) = star y * y

private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  apply Complex.ext <;> simp

private lemma vna_isStarProjection_coe_iff {M : VonNeumannAlgebra H} {p : VNAElem M} :
    IsStarProjection p ↔ IsStarProjection (p : H →L[ℂ] H) := by
  simp only [isStarProjection_iff', Subtype.ext_iff]
  rfl

private lemma isStarProjection_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsStarProjection K.starProjection := by
  refine ⟨K.isIdempotentElem_starProjection, ?_⟩
  rw [IsSelfAdjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have h1 : ⟪u, (star K.starProjection) v⟫_ℂ = ⟪K.starProjection u, v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right K.starProjection u v
  rw [h1, K.inner_starProjection_left_eq_right]

private lemma starProjection_eq_of_range_eq {P₁ P₂ : H →L[ℂ] H}
    (h₁ : IsStarProjection P₁) (h₂ : IsStarProjection P₂)
    (hr : LinearMap.range P₁.toLinearMap = LinearMap.range P₂.toLinearMap) :
    P₁ = P₂ := by
  have h12 : P₁ * P₂ = P₂ := by
    ext v
    have hv : P₂ v ∈ LinearMap.range P₁.toLinearMap :=
      hr ▸ LinearMap.mem_range_self P₂.toLinearMap v
    rcases hv with ⟨u, hu⟩
    change P₁ (P₂ v) = P₂ v
    rw [← hu]
    exact congrArg (fun f : H →L[ℂ] H => f u) h₁.isIdempotentElem.eq
  have h21 : P₂ * P₁ = P₁ := by
    ext v
    have hv : P₁ v ∈ LinearMap.range P₂.toLinearMap :=
      hr.symm ▸ LinearMap.mem_range_self P₁.toLinearMap v
    rcases hv with ⟨u, hu⟩
    change P₂ (P₁ v) = P₁ v
    rw [← hu]
    exact congrArg (fun f : H →L[ℂ] H => f u) h₂.isIdempotentElem.eq
  calc
    P₁ = P₂ * P₁ := h21.symm
    _ = star P₂ * star P₁ := by rw [h₁.isSelfAdjoint.star_eq, h₂.isSelfAdjoint.star_eq]
    _ = star (P₁ * P₂) := (star_mul P₁ P₂).symm
    _ = star P₂ := by rw [h12]
    _ = P₂ := h₂.isSelfAdjoint.star_eq

omit [CompleteSpace H] in
private lemma isClosed_range_of_isIdempotentElem {P : H →L[ℂ] H} (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range P.toLinearMap : Set H) := by
  have heq : (LinearMap.range P.toLinearMap : Set H) = {x : H | P x = x} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_ofPred_eq]
    refine ⟨?_, fun hx => ⟨x, hx⟩⟩
    rintro ⟨u, rfl⟩
    exact congrArg (fun f : H →L[ℂ] H => f u) hP.eq
  rw [heq]
  exact isClosed_eq P.continuous continuous_id

omit [CompleteSpace H] in
private lemma topologicalClosure_range_of_isIdempotentElem {P : H →L[ℂ] H}
    (hP : IsIdempotentElem P) :
    (LinearMap.range P.toLinearMap).topologicalClosure = LinearMap.range P.toLinearMap :=
  SetLike.coe_injective (isClosed_range_of_isIdempotentElem hP).closure_eq

private lemma ker_eq_orthogonal_range_of_isStarProjection {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    LinearMap.ker P.toLinearMap = (LinearMap.range P.toLinearMap)ᗮ := by
  ext u
  rw [Submodule.mem_orthogonal]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hPu w
    have hadj := (ContinuousLinearMap.adjoint_inner_right P w u).symm
    rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq] at hadj
    rw [hadj, hPu, inner_zero_right]
  · intro horth
    have h0 := horth u
    have hidem : P (P u) = P u := congrArg (fun f : H →L[ℂ] H => f u) hP.isIdempotentElem.eq
    rw [← hidem] at h0
    have hadj := (ContinuousLinearMap.adjoint_inner_right P (P u) u).symm
    rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq] at hadj
    rw [hadj] at h0
    exact inner_self_eq_zero.mp h0

private lemma isStarProjection_projInfInVNA {ι : Type*} (M : VonNeumannAlgebra H)
    (p : ι → VNAElem M) : IsStarProjection (projInfInVNA M p) := by
  rw [vna_isStarProjection_coe_iff]
  let K : Submodule ℂ H :=
    ⨅ i : ι, (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).topologicalClosure
  have hclosed : IsClosed (K : Set H) := by
    simpa [K] using isClosed_iInter (fun i =>
      (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure)
  let _ : CompleteSpace K := hclosed.completeSpace_coe
  change IsStarProjection K.starProjection
  exact isStarProjection_starProjection K

private lemma range_projInfInVNA {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) :
    LinearMap.range (projInfInVNA M p : H →L[ℂ] H).toLinearMap =
      ⨅ i : ι, (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).topologicalClosure := by
  let K : Submodule ℂ H :=
    ⨅ i : ι, (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).topologicalClosure
  have hclosed : IsClosed (K : Set H) := by
    simpa [K] using isClosed_iInter (fun i =>
      (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure)
  let _ : CompleteSpace K := hclosed.completeSpace_coe
  change LinearMap.range K.starProjection.toLinearMap = K
  exact K.range_starProjection

private lemma range_projInfInVNA_of_proj {ι : Type*} (M : VonNeumannAlgebra H)
    (p : ι → VNAElem M) (hp : ∀ i, IsStarProjection (p i)) :
    LinearMap.range (projInfInVNA M p : H →L[ℂ] H).toLinearMap =
      ⨅ i : ι, LinearMap.range ((p i : H →L[ℂ] H).toLinearMap) := by
  rw [range_projInfInVNA]
  congr 1
  ext i
  rw [topologicalClosure_range_of_isIdempotentElem
    ((vna_isStarProjection_coe_iff.mp (hp i)).isIdempotentElem)]

private lemma isStarProjection_projMeetInVNA (M : VonNeumannAlgebra H) (p q : VNAElem M) :
    IsStarProjection (projMeetInVNA M p q) :=
  isStarProjection_projInfInVNA M _

private lemma range_projMeetInVNA_of_proj (M : VonNeumannAlgebra H) {p q : VNAElem M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    LinearMap.range (projMeetInVNA M p q : H →L[ℂ] H).toLinearMap =
      LinearMap.range (p : H →L[ℂ] H).toLinearMap ⊓
        LinearMap.range (q : H →L[ℂ] H).toLinearMap := by
  dsimp [projMeetInVNA]
  rw [range_projInfInVNA_of_proj M _ (fun b => by cases b <;> assumption)]
  ext x
  simp only [Submodule.mem_iInf, Submodule.mem_inf]
  exact ⟨fun h => ⟨h true, h false⟩, fun ⟨h1, h2⟩ b => by cases b; exact h2; exact h1⟩

/-! ### Trace Positivity, Monotonicity, Adjoint, and Cauchy–Schwarz -/

private lemma tau_nonneg_of_nonneg (V : TracialVNA H) {a : VNAElem V.M} (ha : 0 ≤ a) :
    0 ≤ (V.τ a).re ∧ (V.τ a).im = 0 := by
  set s : VNAElem V.M := CFC.sqrt a
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hsa : star s * s = a := by
    rw [hs_sa.star_eq]
    exact CFC.sqrt_mul_sqrt_self a ha
  rw [← hsa]
  exact V.τ_pos s

private lemma tau_mono (V : TracialVNA H) {a b : VNAElem V.M} (hab : a ≤ b) :
    (V.τ a).re ≤ (V.τ b).re := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hpos := (tau_nonneg_of_nonneg V hsub).1
  rw [map_sub, Complex.sub_re] at hpos
  linarith only [hpos]

private lemma tau_im_eq_zero_of_isSelfAdjoint (V : TracialVNA H) {a : VNAElem V.M}
    (ha : IsSelfAdjoint a) : (V.τ a).im = 0 := by
  have hdecomp : a = a⁺ - a⁻ := (CFC.posPart_sub_negPart a ha).symm
  rw [hdecomp, map_sub, Complex.sub_im,
    (tau_nonneg_of_nonneg V (CFC.posPart_nonneg a)).2,
    (tau_nonneg_of_nonneg V (CFC.negPart_nonneg a)).2, sub_zero]

private lemma tau_star (V : TracialVNA H) (x : VNAElem V.M) :
    V.τ (star x) = star (V.τ x) := by
  set a : VNAElem V.M := (2⁻¹ : ℂ) • (x + star x)
  set b : VNAElem V.M := (-(2⁻¹ * Complex.I)) • (x - star x)
  have ha : IsSelfAdjoint a := by
    dsimp [a]
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    have hc : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by apply Complex.ext <;> simp
    rw [hc]
  have hb : IsSelfAdjoint b := by
    dsimp [b]
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have hc : star (-(2⁻¹ * Complex.I)) = 2⁻¹ * Complex.I := by
      apply Complex.ext <;> simp
    rw [hc, show star x - x = -(x - star x) by abel, smul_neg, ← neg_smul]
  have hx : x = a + Complex.I • b := by
    dsimp [a, b]
    rw [smul_smul]
    have hI2 : Complex.I * -(2⁻¹ * Complex.I) = (2⁻¹ : ℂ) := by
      apply Complex.ext <;> simp
    rw [hI2]
    module
  clear_value a b
  have hsx : star x = a - Complex.I • b := by
    rw [hx, star_add, star_smul, ha.star_eq, hb.star_eq]
    have hcI : star Complex.I = -Complex.I := by apply Complex.ext <;> simp
    rw [hcI, neg_smul, sub_eq_add_neg]
  have haim := tau_im_eq_zero_of_isSelfAdjoint V ha
  have hbim := tau_im_eq_zero_of_isSelfAdjoint V hb
  rw [hsx, hx, map_add, map_sub, map_smul]
  apply Complex.ext <;> simp [haim, hbim]

private lemma tau_cauchy_schwarz (V : TracialVNA H) (a b : VNAElem V.M) :
    ‖V.τ (star a * b)‖ ^ 2 ≤ (V.τ (star a * a)).re * (V.τ (star b * b)).re := by
  set w : ℂ := V.τ (star a * b)
  have hA : 0 ≤ (V.τ (star a * a)).re := (V.τ_pos a).1
  have hB : 0 ≤ (V.τ (star b * b)).re := (V.τ_pos b).1
  by_cases hw : w = 0
  · rw [hw, norm_zero, sq, zero_mul]
    exact mul_nonneg hA hB
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hwnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwnorm)
    have hsw : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      apply Complex.ext
      · simp [Complex.normSq_apply]
      · simp [Complex.normSq_apply]; ring
    let u : ℂ := star w / (‖w‖ : ℂ)
    have huw : u * w = (‖w‖ : ℂ) := by
      change (star w / (‖w‖ : ℂ)) * w = (‖w‖ : ℂ)
      rw [div_mul_eq_mul_div, hsw]
      push_cast
      field_simp [hwnorm_ne]
    have huu : star u * u = 1 := by
      change star (star w / (‖w‖ : ℂ)) * (star w / (‖w‖ : ℂ)) = 1
      rw [star_div₀, star_star, star_ofReal_complex, div_mul_div_comm, mul_comm w (star w), hsw]
      push_cast
      field_simp [hwnorm_ne]
    have hba : V.τ (star b * a) = star w := by
      have hst : star (star a * b) = star b * a := by simp [star_mul]
      rw [← hst, tau_star]
    have hquad : ∀ t : ℝ,
        0 ≤ (V.τ (star a * a)).re + 2 * ‖w‖ * t + (V.τ (star b * b)).re * t ^ 2 := by
      intro t
      let c : ℂ := (t : ℂ) * u
      have hpos := (V.τ_pos (a + c • b)).1
      have hexp : star (a + c • b) * (a + c • b) =
          star a * a + c • (star a * b) + (star c) • (star b * a) +
            (star c * c) • (star b * b) := by
        rw [star_add, star_smul]
        simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_comm c (star c)]
        abel_nf
      have hcw : c * w = ((t * ‖w‖ : ℝ) : ℂ) := by
        change ((t : ℂ) * u) * w = _
        rw [mul_assoc, huw]
        push_cast; ring
      have hscw : star c * star w = ((t * ‖w‖ : ℝ) : ℂ) := by
        rw [← star_mul, mul_comm w c, hcw, star_ofReal_complex]
      have hscc : star c * c = ((t ^ 2 : ℝ) : ℂ) := by
        change star ((t : ℂ) * u) * ((t : ℂ) * u) = _
        rw [star_mul, star_ofReal_complex]
        calc
          star u * (t : ℂ) * ((t : ℂ) * u) = ((t : ℂ) * (t : ℂ)) * (star u * u) := by ring
          _ = ((t ^ 2 : ℝ) : ℂ) := by rw [huu, mul_one]; push_cast; ring
      rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, hba] at hpos
      change 0 ≤ (V.τ (star a * a) + c * w + star c * star w +
        (star c * c) * V.τ (star b * b)).re at hpos
      rw [hcw, hscw, hscc] at hpos
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hpos
      linarith only [hpos]
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · exfalso
      have hq := hquad (-((V.τ (star a * a)).re + 1) / (2 * ‖w‖))
      rw [← hB0] at hq
      have hcancel : 2 * ‖w‖ * (-((V.τ (star a * a)).re + 1) / (2 * ‖w‖)) =
          -((V.τ (star a * a)).re + 1) := by
        field_simp [ne_of_gt hwnorm]
      linarith only [hq, hcancel]
    · have hq := hquad (-‖w‖ / (V.τ (star b * b)).re)
      have hmul : 0 ≤ ((V.τ (star a * a)).re + 2 * ‖w‖ * (-‖w‖ / (V.τ (star b * b)).re) +
          (V.τ (star b * b)).re * (-‖w‖ / (V.τ (star b * b)).re) ^ 2) *
            (V.τ (star b * b)).re :=
        mul_nonneg hq (le_of_lt hBpos)
      have hsimp : ((V.τ (star a * a)).re + 2 * ‖w‖ * (-‖w‖ / (V.τ (star b * b)).re) +
          (V.τ (star b * b)).re * (-‖w‖ / (V.τ (star b * b)).re) ^ 2) *
            (V.τ (star b * b)).re =
          (V.τ (star a * a)).re * (V.τ (star b * b)).re - ‖w‖ ^ 2 := by
        field_simp [ne_of_gt hBpos]
        ring
      linarith only [hmul, hsimp]

/-! ### Section 1: Polar Decomposition in `VonNeumannAlgebra H` -/

private noncomputable def absOp {M : VonNeumannAlgebra H} (x : VNAElem M) : VNAElem M :=
  CFC.abs x

private lemma absOp_nonneg {M : VonNeumannAlgebra H} (x : VNAElem M) : 0 ≤ absOp x :=
  CFC.abs_nonneg x

private lemma absOp_isSelfAdjoint {M : VonNeumannAlgebra H} (x : VNAElem M) :
    IsSelfAdjoint (absOp x) :=
  (absOp_nonneg x).isSelfAdjoint

private lemma absOp_mul_self {M : VonNeumannAlgebra H} (x : VNAElem M) :
    absOp x * absOp x = star x * x :=
  CFC.abs_mul_abs x

private lemma norm_absOp_apply {M : VonNeumannAlgebra H} (x : VNAElem M) (h : H) :
    ‖(absOp x : H →L[ℂ] H) h‖ = ‖(x : H →L[ℂ] H) h‖ := by
  have hsq : ‖(absOp x : H →L[ℂ] H) h‖ ^ 2 = ‖(x : H →L[ℂ] H) h‖ ^ 2 := by
    have h1 : ‖(absOp x : H →L[ℂ] H) h‖ ^ 2 =
        (⟪(absOp x : H →L[ℂ] H) h, (absOp x : H →L[ℂ] H) h⟫_ℂ).re := by
      simpa using norm_sq_eq_re_inner (𝕜 := ℂ) ((absOp x : H →L[ℂ] H) h)
    have h2 : ‖(x : H →L[ℂ] H) h‖ ^ 2 =
        (⟪(x : H →L[ℂ] H) h, (x : H →L[ℂ] H) h⟫_ℂ).re := by
      simpa using norm_sq_eq_re_inner (𝕜 := ℂ) ((x : H →L[ℂ] H) h)
    rw [h1, h2]
    congr 1
    have hadj1 : ⟪(absOp x : H →L[ℂ] H) h, (absOp x : H →L[ℂ] H) h⟫_ℂ =
        ⟪(star (absOp x : H →L[ℂ] H) * (absOp x : H →L[ℂ] H)) h, h⟫_ℂ := by
      have := (ContinuousLinearMap.adjoint_inner_left
        (absOp x : H →L[ℂ] H) h ((absOp x : H →L[ℂ] H) h)).symm
      rwa [← ContinuousLinearMap.star_eq_adjoint] at this
    have hadj2 : ⟪(x : H →L[ℂ] H) h, (x : H →L[ℂ] H) h⟫_ℂ =
        ⟪(star (x : H →L[ℂ] H) * (x : H →L[ℂ] H)) h, h⟫_ℂ := by
      have := (ContinuousLinearMap.adjoint_inner_left
        (x : H →L[ℂ] H) h ((x : H →L[ℂ] H) h)).symm
      rwa [← ContinuousLinearMap.star_eq_adjoint] at this
    rw [hadj1, hadj2]
    have hmul : star (absOp x : H →L[ℂ] H) * (absOp x : H →L[ℂ] H) =
        star (x : H →L[ℂ] H) * (x : H →L[ℂ] H) := by
      have hsa : star (absOp x : H →L[ℂ] H) = (absOp x : H →L[ℂ] H) :=
        congrArg Subtype.val (absOp_isSelfAdjoint x).star_eq
      rw [hsa]
      exact congrArg Subtype.val (absOp_mul_self x)
    rw [hmul]
  nlinarith only [hsq, norm_nonneg ((absOp x : H →L[ℂ] H) h), norm_nonneg ((x : H →L[ℂ] H) h)]

private noncomputable def polarRangeSubmodule {M : VonNeumannAlgebra H} (x : VNAElem M) :
    Submodule ℂ H :=
  (LinearMap.range ((absOp x : H →L[ℂ] H).toLinearMap)).topologicalClosure

private instance instCompleteSpacePolarRange {M : VonNeumannAlgebra H} (x : VNAElem M) :
    CompleteSpace (polarRangeSubmodule x) :=
  (LinearMap.range ((absOp x : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure.completeSpace_coe

private def polarCodMap {M : VonNeumannAlgebra H} (x : VNAElem M) :
    H →ₗ[ℂ] polarRangeSubmodule x :=
  ((absOp x : H →L[ℂ] H).toLinearMap).codRestrict (polarRangeSubmodule x)
    (fun h => subset_closure (LinearMap.mem_range_self _ h))

private lemma denseRange_polarCodMap {M : VonNeumannAlgebra H} (x : VNAElem M) :
    DenseRange (polarCodMap x) := by
  intro ⟨y, hy⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
  rcases hz with ⟨h, rfl⟩
  exact ⟨polarCodMap x h, Set.mem_range_self h, hdist⟩

private noncomputable def polarIsometry {M : VonNeumannAlgebra H} (x : VNAElem M) :
    polarRangeSubmodule x →ₗᵢ[ℂ] H :=
  ((x : H →L[ℂ] H).toLinearMap).extendOfIsometry (denseRange_polarCodMap x)
    (fun h => (norm_absOp_apply x h).symm)

private noncomputable def polarOp {M : VonNeumannAlgebra H} (x : VNAElem M) : H →L[ℂ] H :=
  (polarIsometry x).toContinuousLinearMap.comp (polarRangeSubmodule x).orthogonalProjectionOnto

private lemma polarOp_apply_absOp {M : VonNeumannAlgebra H} (x : VNAElem M) (h : H) :
    polarOp x ((absOp x : H →L[ℂ] H) h) = (x : H →L[ℂ] H) h := by
  dsimp [polarOp]
  have hmem : (absOp x : H →L[ℂ] H) h ∈ polarRangeSubmodule x :=
    subset_closure (LinearMap.mem_range_self _ h)
  have horth : (polarRangeSubmodule x).orthogonalProjectionOnto ((absOp x : H →L[ℂ] H) h) =
      polarCodMap x h := by
    ext
    change (polarRangeSubmodule x).starProjection ((absOp x : H →L[ℂ] H) h) = _
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  rw [horth]
  exact ((x : H →L[ℂ] H).toLinearMap).extendOfIsometry_eq (denseRange_polarCodMap x) _ h

private lemma polarOp_apply_of_mem_orth {M : VonNeumannAlgebra H} (x : VNAElem M)
    {u : H} (hu : u ∈ (polarRangeSubmodule x)ᗮ) :
    polarOp x u = 0 := by
  dsimp [polarOp]
  have horth : (polarRangeSubmodule x).orthogonalProjectionOnto u = 0 :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hu
  rw [horth, map_zero]

private lemma polarOp_mem {M : VonNeumannAlgebra H} (x : VNAElem M) :
    polarOp x ∈ M.toStarSubalgebra := by
  change polarOp x ∈ (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer]
  intro z hz
  set K := polarRangeSubmodule x
  have hmaps : ∀ w : H →L[ℂ] H, w ∈ Set.centralizer (M : Set (H →L[ℂ] H)) →
      ∀ v ∈ K, w v ∈ K := by
    intro w hw v hv
    have hcomm : (absOp x : H →L[ℂ] H) * w = w * (absOp x : H →L[ℂ] H) :=
      hw (absOp x) (absOp x).2
    have hw_img : w '' (LinearMap.range ((absOp x : H →L[ℂ] H).toLinearMap) : Set H) ⊆
        (LinearMap.range ((absOp x : H →L[ℂ] H).toLinearMap) : Set H) := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨w u, ?_⟩
      change (absOp x : H →L[ℂ] H) (w u) = w ((absOp x : H →L[ℂ] H) u)
      exact congrArg (fun f : H →L[ℂ] H => f u) hcomm
    exact closure_mono hw_img (image_closure_subset_closure_image w.continuous ⟨v, hv, rfl⟩)
  have hz_star : star z ∈ Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro a ha
    have h1 := hz (star a) (star_mem ha)
    simpa [star_mul, star_star] using (congrArg star h1).symm
  have hz_Korth : ∀ v ∈ Kᗮ, z v ∈ Kᗮ := by
    intro v hv u hu
    have hstar_adj : ⟪u, z v⟫_ℂ = ⟪(star z) u, v⟫_ℂ := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left z v u).symm
    rw [hstar_adj]
    exact hv ((star z) u) (hmaps (star z) hz_star u hu)
  have hcomm_x : (x : H →L[ℂ] H) * z = z * (x : H →L[ℂ] H) := hz x x.2
  have hcomm_abs : (absOp x : H →L[ℂ] H) * z = z * (absOp x : H →L[ℂ] H) :=
    hz (absOp x) (absOp x).2
  have hon_K : ∀ u ∈ K, z (polarOp x u) = polarOp x (z u) := by
    intro u hu
    have hclosed : IsClosed {w : H | z (polarOp x w) = polarOp x (z w)} :=
      isClosed_eq (z.continuous.comp (polarOp x).continuous)
        ((polarOp x).continuous.comp z.continuous)
    refine closure_minimal ?_ hclosed hu
    rintro _ ⟨h, rfl⟩
    change z (polarOp x ((absOp x : H →L[ℂ] H) h)) = polarOp x (z ((absOp x : H →L[ℂ] H) h))
    have hzabs : z ((absOp x : H →L[ℂ] H) h) = (absOp x : H →L[ℂ] H) (z h) :=
      (congrArg (fun f : H →L[ℂ] H => f h) hcomm_abs).symm
    rw [polarOp_apply_absOp, hzabs, polarOp_apply_absOp]
    exact (congrArg (fun f : H →L[ℂ] H => f h) hcomm_x).symm
  ext w
  change z (polarOp x w) = polarOp x (z w)
  have hw : w = K.starProjection w + (w - K.starProjection w) := by abel
  have hw1 : K.starProjection w ∈ K := K.starProjection_apply_mem w
  have hw2 : w - K.starProjection w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
  conv_lhs => rw [hw]
  rw [map_add, map_add, hon_K _ hw1, polarOp_apply_of_mem_orth x hw2, map_zero, add_zero]
  conv_rhs => rw [hw]
  rw [map_add, map_add, polarOp_apply_of_mem_orth x (hz_Korth _ hw2), add_zero]

private noncomputable def polarU {M : VonNeumannAlgebra H} (x : VNAElem M) : VNAElem M :=
  ⟨polarOp x, polarOp_mem x⟩

private lemma polarU_mul_absOp {M : VonNeumannAlgebra H} (x : VNAElem M) :
    polarU x * absOp x = x := by
  ext h
  exact polarOp_apply_absOp x h

private lemma polarRange_eq_ker_orth {M : VonNeumannAlgebra H} (x : VNAElem M) :
    polarRangeSubmodule x = (LinearMap.ker (x : H →L[ℂ] H).toLinearMap)ᗮ := by
  have horth : (LinearMap.range ((absOp x : H →L[ℂ] H).toLinearMap))ᗮ =
      LinearMap.ker (x : H →L[ℂ] H).toLinearMap := by
    ext u
    rw [Submodule.mem_orthogonal]
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.mem_ker]
    have hsa : star (absOp x : H →L[ℂ] H) = (absOp x : H →L[ℂ] H) :=
      congrArg Subtype.val (absOp_isSelfAdjoint x).star_eq
    constructor
    · intro h
      have h0 : ⟪(absOp x : H →L[ℂ] H) u, (absOp x : H →L[ℂ] H) u⟫_ℂ = 0 := by
        have hadj := (ContinuousLinearMap.adjoint_inner_right (absOp x : H →L[ℂ] H)
          ((absOp x : H →L[ℂ] H) u) u).symm
        rw [← ContinuousLinearMap.star_eq_adjoint, hsa] at hadj
        rw [← hadj]
        exact h ((absOp x : H →L[ℂ] H) u)
      have hn : ‖(absOp x : H →L[ℂ] H) u‖ = 0 :=
        norm_eq_zero.mpr (inner_self_eq_zero.mp h0)
      rw [norm_absOp_apply] at hn
      exact norm_eq_zero.mp hn
    · intro hxu w
      have hn : ‖(absOp x : H →L[ℂ] H) u‖ = 0 := by
        rw [norm_absOp_apply, hxu, norm_zero]
      have hau : (absOp x : H →L[ℂ] H) u = 0 := norm_eq_zero.mp hn
      have hadj := (ContinuousLinearMap.adjoint_inner_right (absOp x : H →L[ℂ] H) w u).symm
      rw [← ContinuousLinearMap.star_eq_adjoint, hsa] at hadj
      rw [hadj, hau, inner_zero_right]
  rw [← horth, Submodule.orthogonal_orthogonal_eq_closure]
  rfl

private lemma star_polarU_mul_polarU {M : VonNeumannAlgebra H} (x : VNAElem M) :
    (star (polarU x) * polarU x : H →L[ℂ] H) = (polarRangeSubmodule x).starProjection := by
  set K := polarRangeSubmodule x
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro y
  have hadj : ⟪(star (polarOp x) * polarOp x) w, y⟫_ℂ = ⟪polarOp x w, polarOp x y⟫_ℂ := by
    have := ContinuousLinearMap.adjoint_inner_left (polarOp x) y (polarOp x w)
    rwa [← ContinuousLinearMap.star_eq_adjoint] at this
  change ⟪(star (polarOp x) * polarOp x) w, y⟫_ℂ = ⟪K.starProjection w, y⟫_ℂ
  rw [hadj]
  dsimp [polarOp]
  rw [(polarIsometry x).inner_map_map]
  change ⟪(K.orthogonalProjectionOnto w : H), (K.orthogonalProjectionOnto y : H)⟫_ℂ =
    ⟪K.starProjection w, y⟫_ℂ
  change ⟪K.starProjection w, K.starProjection y⟫_ℂ = ⟪K.starProjection w, y⟫_ℂ
  rw [← K.inner_starProjection_left_eq_right]
  have hidem : K.starProjection (K.starProjection w) = K.starProjection w :=
    congrArg (fun f : H →L[ℂ] H => f w) K.isIdempotentElem_starProjection.eq
  rw [hidem]

private lemma polarU_mul_star_polarU_mul_self {M : VonNeumannAlgebra H} (x : VNAElem M) :
    polarU x * (star (polarU x) * polarU x) = polarU x := by
  apply Subtype.ext
  change polarOp x * (star (polarU x) * polarU x : H →L[ℂ] H) = polarOp x
  rw [star_polarU_mul_polarU]
  set K := polarRangeSubmodule x
  ext w
  have hw : w = K.starProjection w + (w - K.starProjection w) := by abel
  have hw2 : w - K.starProjection w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
  change polarOp x (K.starProjection w) = polarOp x w
  conv_rhs => rw [hw]
  rw [map_add, polarOp_apply_of_mem_orth x hw2, add_zero]

private lemma isStarProjection_polarU_mul_star {M : VonNeumannAlgebra H} (x : VNAElem M) :
    IsStarProjection (polarU x * star (polarU x)) := by
  rw [isStarProjection_iff']
  refine ⟨?_, by simp [star_mul]⟩
  calc
    (polarU x * star (polarU x)) * (polarU x * star (polarU x)) =
        (polarU x * (star (polarU x) * polarU x)) * star (polarU x) := by
      simp only [mul_assoc]
    _ = polarU x * star (polarU x) := by rw [polarU_mul_star_polarU_mul_self]

private lemma mul_polarU_of_mul_eq {M : VonNeumannAlgebra H} {e x : VNAElem M}
    (he : e * x = x) : e * polarU x = polarU x := by
  apply Subtype.ext
  set K := polarRangeSubmodule x
  have hon_K : ∀ u ∈ K, (e : H →L[ℂ] H) (polarOp x u) = polarOp x u := by
    intro u hu
    refine closure_minimal ?_ (isClosed_eq ((e : H →L[ℂ] H).continuous.comp (polarOp x).continuous)
      (polarOp x).continuous) hu
    rintro _ ⟨h, rfl⟩
    change (e : H →L[ℂ] H) (polarOp x ((absOp x : H →L[ℂ] H) h)) =
      polarOp x ((absOp x : H →L[ℂ] H) h)
    rw [polarOp_apply_absOp]
    exact congrArg (fun f : VNAElem M => (f : H →L[ℂ] H) h) he
  ext w
  change (e : H →L[ℂ] H) (polarOp x w) = polarOp x w
  have hw : w = K.starProjection w + (w - K.starProjection w) := by abel
  have hw1 : K.starProjection w ∈ K := K.starProjection_apply_mem w
  have hw2 : w - K.starProjection w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
  rw [hw, map_add, map_add, hon_K _ hw1, polarOp_apply_of_mem_orth x hw2, map_zero, add_zero]

/-! ### Section 2: Proof of Lemma 2.3(a) (Kaplansky Projection Subadditivity) -/

private lemma proj_le_of_mul_eq_right {M : VonNeumannAlgebra H} {p q : VNAElem M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = p) :
    p ≤ q := by
  have hsub : IsStarProjection (q - p) := by
    rw [isStarProjection_iff']
    have hpq : p * q = p := by
      have := congrArg star hqp
      simpa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using this
    refine ⟨?_, ?_⟩
    · calc
        (q - p) * (q - p) = q * q - q * p - p * q + p * p := by noncomm_ring
        _ = q - p - p + p := by rw [hq.isIdempotentElem.eq, hqp, hpq, hp.isIdempotentElem.eq]
        _ = q - p := by abel
    · rw [star_sub, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
  have hnn : 0 ≤ q - p := by
    have hsq : q - p = star (q - p) * (q - p) := by
      rw [hsub.isSelfAdjoint.star_eq, hsub.isIdempotentElem.eq]
    rw [hsq]
    exact star_mul_self_nonneg (q - p)
  exact sub_nonneg.mp hnn

private lemma lemma_2_3_a_binary (V : TracialVNA H) (p q : VNAElem V.M)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (V.τ (1 - projMeetInVNA V.M p q)).re ≤ (V.τ (1 - p)).re + (V.τ (1 - q)).re := by
  set m := projMeetInVNA V.M p q
  have hm : IsStarProjection m := isStarProjection_projMeetInVNA V.M p q
  have hrm : LinearMap.range (m : H →L[ℂ] H).toLinearMap =
      LinearMap.range (p : H →L[ℂ] H).toLinearMap ⊓
        LinearMap.range (q : H →L[ℂ] H).toLinearMap :=
    range_projMeetInVNA_of_proj V.M hp hq
  have hqm : q * m = m := by
    apply Subtype.ext
    ext v
    have hv : (m : H →L[ℂ] H) v ∈ LinearMap.range (q : H →L[ℂ] H).toLinearMap := by
      have hm_mem : (m : H →L[ℂ] H) v ∈ LinearMap.range (m : H →L[ℂ] H).toLinearMap :=
        LinearMap.mem_range_self _ v
      rw [hrm] at hm_mem
      exact hm_mem.2
    rcases hv with ⟨u, hu⟩
    change (q : H →L[ℂ] H) ((m : H →L[ℂ] H) v) = (m : H →L[ℂ] H) v
    rw [← hu]
    exact congrArg (fun f : H →L[ℂ] H => f u)
      (vna_isStarProjection_coe_iff.mp hq).isIdempotentElem.eq
  have hmq : m * q = m := by
    have := congrArg star hqm
    simpa [star_mul, hm.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using this
  set r := q - m
  have hr : IsStarProjection r := by
    rw [isStarProjection_iff']
    refine ⟨?_, ?_⟩
    · dsimp [r]
      calc
        (q - m) * (q - m) = q * q - q * m - m * q + m * m := by noncomm_ring
        _ = q - m - m + m := by rw [hq.isIdempotentElem.eq, hqm, hmq, hm.isIdempotentElem.eq]
        _ = q - m := by abel
    · dsimp [r]
      rw [star_sub, hq.isSelfAdjoint.star_eq, hm.isSelfAdjoint.star_eq]
  set x : VNAElem V.M := (1 - p) * q
  have hker_eq : LinearMap.ker (x : H →L[ℂ] H).toLinearMap =
      LinearMap.ker (r : H →L[ℂ] H).toLinearMap := by
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hxv
      have hqv_p : (p : H →L[ℂ] H) ((q : H →L[ℂ] H) v) = (q : H →L[ℂ] H) v := by
        have : (q : H →L[ℂ] H) v - (p : H →L[ℂ] H) ((q : H →L[ℂ] H) v) = 0 := by
          simpa [x, sub_mul] using hxv
        exact (sub_eq_zero.mp this).symm
      have hqv_m : (q : H →L[ℂ] H) v ∈ LinearMap.range (m : H →L[ℂ] H).toLinearMap := by
        rw [hrm]
        exact ⟨⟨(q : H →L[ℂ] H) v, hqv_p⟩, LinearMap.mem_range_self _ v⟩
      rcases hqv_m with ⟨w, hw⟩
      have hmqv : (m : H →L[ℂ] H) ((q : H →L[ℂ] H) v) = (q : H →L[ℂ] H) v := by
        rw [← hw]
        exact congrArg (fun f : H →L[ℂ] H => f w)
          (vna_isStarProjection_coe_iff.mp hm).isIdempotentElem.eq
      have hmv : (m : H →L[ℂ] H) v = (q : H →L[ℂ] H) v := by
        have := congrArg (fun f : VNAElem V.M => (f : H →L[ℂ] H) v) hmq
        simpa using this.symm.trans hmqv
      change (q : H →L[ℂ] H) v - (m : H →L[ℂ] H) v = 0
      rw [hmv, sub_self]
    · intro hrv
      have hqmv : (q : H →L[ℂ] H) v = (m : H →L[ℂ] H) v := sub_eq_zero.mp hrv
      have hmv_p : (m : H →L[ℂ] H) v ∈ LinearMap.range (p : H →L[ℂ] H).toLinearMap := by
        have hm_mem : (m : H →L[ℂ] H) v ∈ LinearMap.range (m : H →L[ℂ] H).toLinearMap :=
          LinearMap.mem_range_self _ v
        rw [hrm] at hm_mem
        exact hm_mem.1
      rcases hmv_p with ⟨w, hw⟩
      have hpqv : (p : H →L[ℂ] H) ((q : H →L[ℂ] H) v) = (q : H →L[ℂ] H) v := by
        rw [hqmv, ← hw]
        exact congrArg (fun f : H →L[ℂ] H => f w)
          (vna_isStarProjection_coe_iff.mp hp).isIdempotentElem.eq
      change (q : H →L[ℂ] H) v - (p : H →L[ℂ] H) ((q : H →L[ℂ] H) v) = 0
      rw [hpqv, sub_self]
  have hstar_v_v : star (polarU x) * polarU x = r := by
    apply Subtype.ext
    refine (star_polarU_mul_polarU x).trans ?_
    have hK_eq : polarRangeSubmodule x = LinearMap.range (r : H →L[ℂ] H).toLinearMap := by
      have hr_coe := vna_isStarProjection_coe_iff.mp hr
      rw [polarRange_eq_ker_orth, hker_eq, ker_eq_orthogonal_range_of_isStarProjection hr_coe,
        Submodule.orthogonal_orthogonal_eq_closure,
        topologicalClosure_range_of_isIdempotentElem hr_coe.isIdempotentElem]
    apply starProjection_eq_of_range_eq (isStarProjection_starProjection _)
      (vna_isStarProjection_coe_iff.mp hr)
    rw [(polarRangeSubmodule x).range_starProjection, hK_eq]
  have h1p_x : (1 - p) * x = x := by
    dsimp [x]
    rw [← mul_assoc, hp.one_sub.isIdempotentElem.eq]
  have h1p_v : (1 - p) * polarU x = polarU x := mul_polarU_of_mul_eq h1p_x
  have hvv_le : polarU x * star (polarU x) ≤ 1 - p := by
    apply proj_le_of_mul_eq_right (isStarProjection_polarU_mul_star x) hp.one_sub
    rw [← mul_assoc, h1p_v]
  have htau_vv : (V.τ r).re ≤ (V.τ (1 - p)).re := by
    rw [← hstar_v_v, V.τ_tracial]
    exact tau_mono V hvv_le
  have h1m_eq : (1 : VNAElem V.M) - m = r + (1 - q) := by
    dsimp [r]; abel
  rw [h1m_eq, map_add, Complex.add_re]
  exact add_le_add_left htau_vv (V.τ (1 - q)).re

private noncomputable def partialMeetSeq (M : VonNeumannAlgebra H) (p : ℕ → VNAElem M) :
    ℕ → VNAElem M
  | 0 => p 0
  | k + 1 => projMeetInVNA M (partialMeetSeq M p k) (p (k + 1))

private lemma partialMeetSeq_zero (M : VonNeumannAlgebra H) (p : ℕ → VNAElem M) :
    partialMeetSeq M p 0 = p 0 := rfl

private lemma partialMeetSeq_succ (M : VonNeumannAlgebra H) (p : ℕ → VNAElem M) (k : ℕ) :
    partialMeetSeq M p (k + 1) = projMeetInVNA M (partialMeetSeq M p k) (p (k + 1)) := rfl

/-- Countable Kaplansky subadditivity in `ℝ` under a `Summable` hypothesis. -/
theorem lemma_2_3_a_summable (V : FiniteVNA H)
    (p : ℕ → VNAElem V.M) (hp : ∀ n, IsStarProjection (p n))
    (hsum : Summable (fun n => (V.τ (1 - p n)).re)) :
    (V.τ (1 - projInfInVNA V.M p)).re ≤ ∑' n : ℕ, (V.τ (1 - p n)).re := by
  have hq_proj : ∀ n, IsStarProjection (partialMeetSeq V.M p n) := by
    intro n
    induction n with
    | zero => rw [partialMeetSeq_zero]; exact hp 0
    | succ k _ => rw [partialMeetSeq_succ]; exact isStarProjection_projMeetInVNA V.M _ _
  have hq_range : ∀ n,
      LinearMap.range ((partialMeetSeq V.M p n : VNAElem V.M) : H →L[ℂ] H).toLinearMap =
        ⨅ i ≤ n, LinearMap.range (p i : H →L[ℂ] H).toLinearMap := by
    intro n
    induction n with
    | zero =>
      rw [partialMeetSeq_zero]
      ext x
      simp only [Submodule.mem_iInf]
      exact ⟨fun hx i hi => by obtain rfl := Nat.le_zero.mp hi; exact hx,
        fun hx => hx 0 (le_refl 0)⟩
    | succ k ih =>
      rw [partialMeetSeq_succ, range_projMeetInVNA_of_proj V.M (hq_proj k) (hp (k + 1)), ih]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_iInf]
      refine ⟨fun ⟨h1, h2⟩ i hi => ?_,
        fun h => ⟨fun i hi => h i (Nat.le_succ_of_le hi), h (k + 1) (le_refl _)⟩⟩
      rcases Nat.of_le_succ hi with hik | rfl
      · exact h1 i hik
      · exact h2
  have hq_anti : Antitone (fun n =>
      LinearMap.range (((partialMeetSeq V.M p n : VNAElem V.M) : H →L[ℂ] H).toLinearMap)) := by
    intro m n hmn x hx
    dsimp only at hx ⊢
    rw [hq_range n] at hx
    rw [hq_range m]
    simp only [Submodule.mem_iInf] at hx ⊢
    intro i him
    exact hx i (him.trans hmn)
  have hq_trace : ∀ n, (V.τ (1 - partialMeetSeq V.M p n)).re ≤
      ∑ i ∈ Finset.range (n + 1), (V.τ (1 - p i)).re := by
    intro n
    induction n with
    | zero => rw [partialMeetSeq_zero, Finset.sum_range_one]
    | succ k ih =>
      rw [partialMeetSeq_succ, Finset.sum_range_succ]
      exact (lemma_2_3_a_binary V.toTracialVNA (partialMeetSeq V.M p k) (p (k + 1))
        (hq_proj k) (hp (k + 1))).trans (add_le_add_left ih _)
  have hinf_eq : projInfInVNA V.M (partialMeetSeq V.M p) = projInfInVNA V.M p := by
    apply Subtype.ext
    apply starProjection_eq_of_range_eq
      (vna_isStarProjection_coe_iff.mp (isStarProjection_projInfInVNA V.M (partialMeetSeq V.M p)))
      (vna_isStarProjection_coe_iff.mp (isStarProjection_projInfInVNA V.M p))
    rw [range_projInfInVNA_of_proj V.M _ hq_proj, range_projInfInVNA_of_proj V.M p hp]
    ext x
    simp only [Submodule.mem_iInf]
    refine ⟨fun h n => ?_, fun h n => ?_⟩
    · have hn := h n
      rw [hq_range n] at hn
      simp only [Submodule.mem_iInf] at hn
      exact hn n (le_refl n)
    · rw [hq_range n]
      simp only [Submodule.mem_iInf]
      intro i _
      exact h i
  have hnorm_tendsto := V.τ_normal (partialMeetSeq V.M p) hq_proj hq_anti
  rw [hinf_eq] at hnorm_tendsto
  have h1_tendsto : Tendsto (fun n => (V.τ (1 - partialMeetSeq V.M p n)).re) atTop
      (𝓝 (V.τ (1 - projInfInVNA V.M p)).re) := by
    have hrew : (fun n => (V.τ (1 - partialMeetSeq V.M p n)).re) =
        fun n => (V.τ 1).re - (V.τ (partialMeetSeq V.M p n)).re := by
      ext n; rw [map_sub, Complex.sub_re]
    have hrew_lim : (V.τ (1 - projInfInVNA V.M p)).re =
        (V.τ 1).re - (V.τ (projInfInVNA V.M p)).re := by
      rw [map_sub, Complex.sub_re]
    rw [hrew, hrew_lim]
    exact tendsto_const_nhds.sub hnorm_tendsto
  have hsum_tendsto : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), (V.τ (1 - p i)).re)
      atTop (𝓝 (∑' n : ℕ, (V.τ (1 - p n)).re)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto h1_tendsto hsum_tendsto (Eventually.of_forall hq_trace)

/-- **Lemma 2.3(a):** Kaplansky projection subadditivity (binary and unconditional
countable form in `ℝ≥0∞`) in a finite von Neumann algebra `(ℳ, τ)`. -/
theorem lemma_2_3_a (V : FiniteVNA H) :
    (∀ p q : VNAElem V.M, IsStarProjection p → IsStarProjection q →
      (V.τ (1 - projMeetInVNA V.M p q)).re ≤ (V.τ (1 - p)).re + (V.τ (1 - q)).re) ∧
    (∀ p : ℕ → VNAElem V.M, (∀ n, IsStarProjection (p n)) →
      ENNReal.ofReal (V.τ (1 - projInfInVNA V.M p)).re ≤
        ∑' n : ℕ, ENNReal.ofReal (V.τ (1 - p n)).re) := by
  refine ⟨lemma_2_3_a_binary V.toTracialVNA, fun p hp => ?_⟩
  have hnonneg : ∀ n, 0 ≤ (V.τ (1 - p n)).re := fun n => by
    have h1 := (isStarProjection_iff _).mp (hp n)
    have hid : star (1 - p n) * (1 - p n) = 1 - p n := by
      have hidem : p n * p n = p n := h1.1
      rw [star_sub, star_one, h1.2, sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]
    rw [← hid]
    exact (V.τ_pos (1 - p n)).1
  by_cases hsum : Summable (fun n => (V.τ (1 - p n)).re)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    exact ENNReal.ofReal_le_ofReal (lemma_2_3_a_summable V p hp hsum)
  · have htop : (∑' n : ℕ, ENNReal.ofReal (V.τ (1 - p n)).re) = ⊤ := by
      by_contra hne
      have hst : Summable (fun n : ℕ => (ENNReal.ofReal (V.τ (1 - p n)).re).toReal) :=
        ENNReal.summable_toReal hne
      have heq : (fun n : ℕ => (ENNReal.ofReal (V.τ (1 - p n)).re).toReal) =
          fun n : ℕ => (V.τ (1 - p n)).re := by
        ext n; exact ENNReal.toReal_ofReal (hnonneg n)
      rw [heq] at hst
      exact hsum hst
    rw [htop]
    exact le_top

/-! ### Section 3: Proof of Lemma 2.3(b) (Araki–Lieb–Thirring and Tracial Golden–Thompson) -/

private lemma vna_norm_one_le (M : VonNeumannAlgebra H) : ‖(1 : VNAElem M)‖ ≤ 1 := by
  have h1 : ‖star (1 : VNAElem M) * 1‖ = ‖(1 : VNAElem M)‖ * ‖(1 : VNAElem M)‖ :=
    CStarRing.norm_star_mul_self
  simp only [star_one, mul_one] at h1
  nlinarith only [h1, norm_nonneg (1 : VNAElem M)]

private lemma vna_norm_pow_le {M : VonNeumannAlgebra H} (x : VNAElem M) (n : ℕ) :
    ‖x ^ n‖ ≤ ‖x‖ ^ n := by
  induction n with
  | zero => simpa using vna_norm_one_le M
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg x))

private lemma vna_norm_exp_le {M : VonNeumannAlgebra H} (x : VNAElem M) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hsum_c := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hsum_r := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  have hnorm_sum := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x
  rw [← hsum_c.tsum_eq, Real.exp_eq_exp_ℝ, ← hsum_r.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hnorm_sum hsum_r.summable
  rw [norm_smul, smul_eq_mul]
  have hc : ‖((Nat.factorial n : ℂ))⁻¹‖ = (Nat.factorial n : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (vna_norm_pow_le x n) (by positivity)

private lemma vna_norm_exp_sub_one_add_le {M : VonNeumannAlgebra H} (x : VNAElem M) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsum_c := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hsum_r := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  have hnorm_sum := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x
  let f : ℕ → VNAElem M := fun n => ((Nat.factorial n : ℂ))⁻¹ • x ^ n
  have hsplit := hsum_c.summable.sum_add_tsum_nat_add 2
  change (∑ i ∈ Finset.range 2, f i) + (∑' i : ℕ, f (i + 2)) = ∑' i : ℕ, f i at hsplit
  rw [hsum_c.tsum_eq] at hsplit
  have hfirst : ∑ i ∈ Finset.range 2, f i = 1 + x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]
  have htail_eq : NormedSpace.exp x - (1 + x) = ∑' i : ℕ, f (i + 2) := by
    rw [← hsplit, hfirst, add_sub_cancel_left]
  have hnorm_shift : Summable (fun i : ℕ => ‖f (i + 2)‖) :=
    (summable_nat_add_iff 2).mpr hnorm_sum
  rw [htail_eq, Real.exp_eq_exp_ℝ, ← hsum_r.tsum_eq, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hnorm_shift).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hnorm_shift (hsum_r.summable.mul_left (‖x‖ ^ 2))
  change ‖((Nat.factorial (n + 2) : ℂ))⁻¹ • x ^ (n + 2)‖ ≤ _
  rw [norm_smul, smul_eq_mul]
  have hc : ‖((Nat.factorial (n + 2) : ℂ))⁻¹‖ = (Nat.factorial (n + 2) : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hc]
  have hfac : (Nat.factorial (n + 2) : ℝ)⁻¹ ≤ (Nat.factorial n : ℝ)⁻¹ := by
    apply inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n 2))
  calc
    (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖x ^ (n + 2)‖ ≤
        (Nat.factorial n : ℝ)⁻¹ * ‖x‖ ^ (n + 2) :=
      mul_le_mul hfac (vna_norm_pow_le x (n + 2)) (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * ((Nat.factorial n : ℝ)⁻¹ * ‖x‖ ^ n) := by ring

private lemma exp_smul_add {M : VonNeumannAlgebra H} (S : VNAElem M) (z₁ z₂ : ℂ) :
    NormedSpace.exp ((z₁ + z₂) • S) = NormedSpace.exp (z₁ • S) * NormedSpace.exp (z₂ • S) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl S).smul_left z₁).smul_right z₂)

private lemma exp_neg_mul_exp {M : VonNeumannAlgebra H} (S : VNAElem M) :
    NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl S).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

private lemma exp_mul_exp_neg {M : VonNeumannAlgebra H} (S : VNAElem M) :
    NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl S).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

private lemma star_exp_real_smul {M : VonNeumannAlgebra H} {S : VNAElem M}
    (hS : IsSelfAdjoint S) (r : ℝ) :
    star (NormedSpace.exp ((r : ℂ) • S)) = NormedSpace.exp ((r : ℂ) • S) := by
  rw [NormedSpace.star_exp, star_smul, star_ofReal_complex, hS.star_eq]

private lemma unitary_of_exp_im_smul {M : VonNeumannAlgebra H} {S : VNAElem M}
    (hS : IsSelfAdjoint S) (y : ℝ) :
    star (NormedSpace.exp (((y : ℂ) * Complex.I) • S)) *
        NormedSpace.exp (((y : ℂ) * Complex.I) • S) = 1 ∧
      NormedSpace.exp (((y : ℂ) * Complex.I) • S) *
        star (NormedSpace.exp (((y : ℂ) * Complex.I) • S)) = 1 := by
  have hst : star (NormedSpace.exp (((y : ℂ) * Complex.I) • S)) =
      NormedSpace.exp (-(((y : ℂ) * Complex.I) • S)) := by
    have hcI : star ((y : ℂ) * Complex.I) = -((y : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [NormedSpace.star_exp, star_smul, hS.star_eq, hcI, neg_smul]
  rw [hst]
  exact ⟨exp_neg_mul_exp _, exp_mul_exp_neg _⟩

private lemma norm_le_one_of_star_mul_self_eq_one {M : VonNeumannAlgebra H} {u : VNAElem M}
    (hu : star u * u = 1) : ‖u‖ ≤ 1 := by
  have h1 : ‖star u * u‖ = ‖u‖ * ‖u‖ := CStarRing.norm_star_mul_self
  rw [hu] at h1
  have hle : ‖u‖ * ‖u‖ ≤ 1 := h1 ▸ vna_norm_one_le M
  nlinarith only [hle, norm_nonneg u]

private lemma norm_exp_complex_smul_le {M : VonNeumannAlgebra H} {S : VNAElem M}
    (hS : IsSelfAdjoint S) (w : ℂ) :
    ‖NormedSpace.exp (w • S)‖ ≤ Real.exp (|w.re| * ‖S‖) := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  conv_lhs => rw [hw, exp_smul_add]
  have hu : ‖NormedSpace.exp (((w.im : ℂ) * Complex.I) • S)‖ ≤ 1 :=
    norm_le_one_of_star_mul_self_eq_one (unitary_of_exp_im_smul hS w.im).1
  calc
    ‖NormedSpace.exp ((w.re : ℂ) • S) * NormedSpace.exp (((w.im : ℂ) * Complex.I) • S)‖ ≤
        ‖NormedSpace.exp ((w.re : ℂ) • S)‖ *
          ‖NormedSpace.exp (((w.im : ℂ) * Complex.I) • S)‖ := norm_mul_le _ _
    _ ≤ ‖NormedSpace.exp ((w.re : ℂ) • S)‖ * 1 :=
      mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = ‖NormedSpace.exp ((w.re : ℂ) • S)‖ := mul_one _
    _ ≤ Real.exp ‖(w.re : ℂ) • S‖ := vna_norm_exp_le _
    _ = Real.exp (|w.re| * ‖S‖) := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma trace_pow_mul_comm (V : TracialVNA H) (Y Z : VNAElem V.M) (m : ℕ) :
    V.τ ((Y * Z) ^ m) = V.τ ((Z * Y) ^ m) := by
  cases m with
  | zero => simp
  | succ k =>
    have hshift : ∀ n : ℕ, (Y * Z) ^ (n + 1) = Y * ((Z * Y) ^ n * Z) := by
      intro n
      induction n with
      | zero => simp
      | succ j ih =>
        calc
          (Y * Z) ^ (j + 2) = (Y * Z) ^ (j + 1) * (Y * Z) := pow_succ _ _
          _ = (Y * ((Z * Y) ^ j * Z)) * (Y * Z) := by rw [ih]
          _ = Y * (((Z * Y) ^ j * (Z * Y)) * Z) := by simp only [mul_assoc]
          _ = Y * ((Z * Y) ^ (j + 1) * Z) := by rw [← pow_succ]
    rw [hshift k, V.τ_tracial]
    have hr : ((Z * Y) ^ k * Z) * Y = (Z * Y) ^ (k + 1) := by
      rw [mul_assoc, ← pow_succ]
    rw [hr]

private lemma alt_exp_m_pow (V : TracialVNA H) {a b : VNAElem V.M}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) {m : ℕ} (hm : 2 ≤ m) :
    (V.τ ((NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp b *
        NormedSpace.exp ((2⁻¹ : ℂ) • a)) ^ m)).re ≤
      (V.τ (NormedSpace.exp ((m : ℂ) • a) * NormedSpace.exp ((m : ℂ) • b))).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne_r : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P_half : VNAElem V.M := NormedSpace.exp ((2⁻¹ : ℂ) • a)
  let Q_half : VNAElem V.M := NormedSpace.exp ((2⁻¹ : ℂ) • b)
  have hP_half_sa : star P_half = P_half := by
    change star (NormedSpace.exp ((2⁻¹ : ℂ) • a)) = NormedSpace.exp ((2⁻¹ : ℂ) • a)
    have hc : (2⁻¹ : ℂ) = (((2⁻¹ : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact star_exp_real_smul ha 2⁻¹
  have hQ_half_sa : star Q_half = Q_half := by
    change star (NormedSpace.exp ((2⁻¹ : ℂ) • b)) = NormedSpace.exp ((2⁻¹ : ℂ) • b)
    have hc : (2⁻¹ : ℂ) = (((2⁻¹ : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact star_exp_real_smul hb 2⁻¹
  let X : VNAElem V.M := P_half * Q_half
  let X_inv : VNAElem V.M := NormedSpace.exp (-((2⁻¹ : ℂ) • b)) * NormedSpace.exp (-((2⁻¹ : ℂ) • a))
  have hXX_inv : X * X_inv = 1 := by
    dsimp [X, X_inv, P_half, Q_half]
    calc
      NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp ((2⁻¹ : ℂ) • b) *
          (NormedSpace.exp (-((2⁻¹ : ℂ) • b)) * NormedSpace.exp (-((2⁻¹ : ℂ) • a))) =
          NormedSpace.exp ((2⁻¹ : ℂ) • a) *
            (NormedSpace.exp ((2⁻¹ : ℂ) • b) * NormedSpace.exp (-((2⁻¹ : ℂ) • b))) *
            NormedSpace.exp (-((2⁻¹ : ℂ) • a)) := by simp only [mul_assoc]
      _ = NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp (-((2⁻¹ : ℂ) • a)) := by
        rw [exp_mul_exp_neg, mul_one]
      _ = 1 := exp_mul_exp_neg _
  have hX_invX : X_inv * X = 1 := by
    dsimp [X, X_inv, P_half, Q_half]
    calc
      NormedSpace.exp (-((2⁻¹ : ℂ) • b)) * NormedSpace.exp (-((2⁻¹ : ℂ) • a)) *
          (NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp ((2⁻¹ : ℂ) • b)) =
          NormedSpace.exp (-((2⁻¹ : ℂ) • b)) *
            (NormedSpace.exp (-((2⁻¹ : ℂ) • a)) * NormedSpace.exp ((2⁻¹ : ℂ) • a)) *
            NormedSpace.exp ((2⁻¹ : ℂ) • b) := by simp only [mul_assoc]
      _ = NormedSpace.exp (-((2⁻¹ : ℂ) • b)) * NormedSpace.exp ((2⁻¹ : ℂ) • b) := by
        rw [exp_neg_mul_exp, mul_one]
      _ = 1 := exp_neg_mul_exp _
  have hX_unit : IsUnit X := isUnit_iff_exists.mpr ⟨X_inv, hXX_inv, hX_invX⟩
  have h_strict_sq : IsStrictlyPositive (star X * X) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨X, hX_unit, rfl⟩
  let absX : VNAElem V.M := CFC.sqrt (star X * X)
  have h_strict_abs : IsStrictlyPositive absX :=
    (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      h_strict_sq).1
  have habsX_sq : absX * absX = star X * X :=
    CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg X)
  let L : VNAElem V.M := CFC.log absX
  have hL : IsSelfAdjoint L := IsSelfAdjoint.log
  have hexpL : NormedSpace.exp L = absX := CFC.exp_log absX h_strict_abs
  let U : VNAElem V.M := X * NormedSpace.exp (-L)
  have hU_abs : U * NormedSpace.exp L = X := by
    dsimp [U]
    rw [mul_assoc, exp_neg_mul_exp, mul_one]
  have hstar_exp_negL : star (NormedSpace.exp (-L)) = NormedSpace.exp (-L) := by
    rw [NormedSpace.star_exp, star_neg, hL.star_eq]
  have hstarU_U : star U * U = 1 := by
    dsimp [U]
    rw [star_mul, hstar_exp_negL]
    calc
      NormedSpace.exp (-L) * star X * (X * NormedSpace.exp (-L)) =
          NormedSpace.exp (-L) * (star X * X) * NormedSpace.exp (-L) := by simp only [mul_assoc]
      _ = NormedSpace.exp (-L) * (NormedSpace.exp L * NormedSpace.exp L) *
            NormedSpace.exp (-L) := by rw [← habsX_sq, hexpL]
      _ = (NormedSpace.exp (-L) * NormedSpace.exp L) *
            (NormedSpace.exp L * NormedSpace.exp (-L)) := by simp only [mul_assoc]
      _ = 1 := by rw [exp_neg_mul_exp, exp_mul_exp_neg, mul_one]
  have hU_starU : U * star U = 1 := by
    let U_inv : VNAElem V.M := NormedSpace.exp L * X_inv
    have hUU_inv : U * U_inv = 1 := by
      dsimp [U, U_inv]
      calc
        X * NormedSpace.exp (-L) * (NormedSpace.exp L * X_inv) =
            X * (NormedSpace.exp (-L) * NormedSpace.exp L) * X_inv := by simp only [mul_assoc]
        _ = X * X_inv := by rw [exp_neg_mul_exp, mul_one]
        _ = 1 := hXX_inv
    calc
      U * star U = (U * star U) * (U * U_inv) := by rw [hUU_inv, mul_one]
      _ = U * (star U * U) * U_inv := by simp only [mul_assoc]
      _ = U * U_inv := by rw [hstarU_U, mul_one]
      _ = 1 := hUU_inv
  have hnorm_starU : ‖star U‖ ≤ 1 := by
    have : star (star U) * star U = 1 := by simpa using hU_starU
    exact norm_le_one_of_star_mul_self_eq_one this
  let g : ℂ → ℂ := fun z =>
    V.τ (NormedSpace.exp ((2 * (m : ℂ) - (m : ℂ) * z) • L) * star U *
      NormedSpace.exp (((m : ℂ) * z / 2) • a) * NormedSpace.exp (((m : ℂ) * z / 2) • b))
  have hg_diff : Differentiable ℂ g := by
    have hd1 : Differentiable ℂ (fun z : ℂ =>
        NormedSpace.exp ((2 * (m : ℂ) - (m : ℂ) * z) • L)) :=
      (differentiable_exp_smul_const ℂ L).comp
        (differentiable_const _ |>.sub ((differentiable_const _).mul differentiable_id))
    have hd2 : Differentiable ℂ (fun z : ℂ =>
        NormedSpace.exp (((m : ℂ) * z / 2) • a)) :=
      (differentiable_exp_smul_const ℂ a).comp
        (((differentiable_const _).mul differentiable_id).div_const 2)
    have hd3 : Differentiable ℂ (fun z : ℂ =>
        NormedSpace.exp (((m : ℂ) * z / 2) • b)) :=
      (differentiable_exp_smul_const ℂ b).comp
        (((differentiable_const _).mul differentiable_id).div_const 2)
    exact V.τ.differentiable.comp (((hd1.mul (differentiable_const (star U))).mul hd2).mul hd3)
  have hg_bdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨‖V.τ‖ * Real.exp (2 * (m : ℝ) * ‖L‖) * Real.exp ((m : ℝ) * ‖a‖) *
      Real.exp ((m : ℝ) * ‖b‖), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    rcases hz with ⟨hz0, hz1⟩
    simp only [Function.comp_apply, g]
    have hre1 : |(2 * (m : ℂ) - (m : ℂ) * z).re| ≤ 2 * (m : ℝ) := by
      have hre_eq : (2 * (m : ℂ) - (m : ℂ) * z).re = 2 * (m : ℝ) - (m : ℝ) * z.re := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      rw [hre_eq, abs_le]
      constructor <;> nlinarith only [hz0, hz1, hm_pos]
    have hre2 : |((m : ℂ) * z / 2).re| ≤ (m : ℝ) := by
      have hre_eq : ((m : ℂ) * z / 2).re = (m : ℝ) * z.re / 2 := by
        simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re,
          Complex.natCast_im, zero_mul, sub_zero]
      rw [hre_eq, abs_le]
      constructor <;> nlinarith only [hz0, hz1, hm_pos]
    have hn1 : ‖NormedSpace.exp ((2 * (m : ℂ) - (m : ℂ) * z) • L)‖ ≤
        Real.exp (2 * (m : ℝ) * ‖L‖) :=
      (norm_exp_complex_smul_le hL _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre1 (norm_nonneg L)))
    have hn2 : ‖NormedSpace.exp (((m : ℂ) * z / 2) • a)‖ ≤ Real.exp ((m : ℝ) * ‖a‖) :=
      (norm_exp_complex_smul_le ha _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre2 (norm_nonneg a)))
    have hn3 : ‖NormedSpace.exp (((m : ℂ) * z / 2) • b)‖ ≤ Real.exp ((m : ℝ) * ‖b‖) :=
      (norm_exp_complex_smul_le hb _).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre2 (norm_nonneg b)))
    calc
      ‖V.τ (NormedSpace.exp ((2 * (m : ℂ) - (m : ℂ) * z) • L) * star U *
          NormedSpace.exp (((m : ℂ) * z / 2) • a) *
          NormedSpace.exp (((m : ℂ) * z / 2) • b))‖ ≤
          ‖V.τ‖ * ‖NormedSpace.exp ((2 * (m : ℂ) - (m : ℂ) * z) • L) * star U *
            NormedSpace.exp (((m : ℂ) * z / 2) • a) *
            NormedSpace.exp (((m : ℂ) * z / 2) • b)‖ := V.τ.le_opNorm _
      _ ≤ ‖V.τ‖ * (‖NormedSpace.exp ((2 * (m : ℂ) - (m : ℂ) * z) • L)‖ * ‖star U‖ *
            ‖NormedSpace.exp (((m : ℂ) * z / 2) • a)‖ *
            ‖NormedSpace.exp (((m : ℂ) * z / 2) • b)‖) := by
        gcongr
        exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))) (norm_nonneg _)))
      _ ≤ ‖V.τ‖ * (Real.exp (2 * (m : ℝ) * ‖L‖) * 1 * Real.exp ((m : ℝ) * ‖a‖) *
            Real.exp ((m : ℝ) * ‖b‖)) := by
        gcongr
      _ = ‖V.τ‖ * Real.exp (2 * (m : ℝ) * ‖L‖) * Real.exp ((m : ℝ) * ‖a‖) *
            Real.exp ((m : ℝ) * ‖b‖) := by ring
  let E_m : VNAElem V.M := NormedSpace.exp ((m : ℂ) • L)
  have hEm_sa : star E_m = E_m := by
    change star (NormedSpace.exp ((m : ℂ) • L)) = NormedSpace.exp ((m : ℂ) • L)
    exact star_exp_real_smul hL (m : ℝ)
  have hEm_sq : E_m * E_m = NormedSpace.exp ((2 * (m : ℂ)) • L) := by
    dsimp [E_m]
    rw [← exp_smul_add]
    congr 1; ring_nf
  let α : ℝ := (V.τ (NormedSpace.exp ((2 * (m : ℂ)) • L))).re
  have hα_pos_im : 0 ≤ α ∧ (V.τ (NormedSpace.exp ((2 * (m : ℂ)) • L))).im = 0 := by
    have hsq_Em : star E_m * E_m = NormedSpace.exp ((2 * (m : ℂ)) • L) := by
      rw [hEm_sa, hEm_sq]
    change 0 ≤ (V.τ (NormedSpace.exp ((2 * (m : ℂ)) • L))).re ∧ _
    rw [← hsq_Em]
    exact V.τ_pos E_m
  let P_m2 : VNAElem V.M := NormedSpace.exp (((m : ℂ) / 2) • a)
  let Q_m2 : VNAElem V.M := NormedSpace.exp (((m : ℂ) / 2) • b)
  have hPm2_sa : star P_m2 = P_m2 := by
    change star (NormedSpace.exp (((m : ℂ) / 2) • a)) = NormedSpace.exp (((m : ℂ) / 2) • a)
    have hc : ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact star_exp_real_smul ha ((m : ℝ) / 2)
  have hQm2_sa : star Q_m2 = Q_m2 := by
    change star (NormedSpace.exp (((m : ℂ) / 2) • b)) = NormedSpace.exp (((m : ℂ) / 2) • b)
    have hc : ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact star_exp_real_smul hb ((m : ℝ) / 2)
  have hPm2_sq : P_m2 * P_m2 = NormedSpace.exp ((m : ℂ) • a) := by
    dsimp [P_m2]; rw [← exp_smul_add]; congr 1; ring_nf
  have hQm2_sq : Q_m2 * Q_m2 = NormedSpace.exp ((m : ℂ) • b) := by
    dsimp [Q_m2]; rw [← exp_smul_add]; congr 1; ring_nf
  let β : ℝ := (V.τ (NormedSpace.exp ((m : ℂ) • a) * NormedSpace.exp ((m : ℂ) • b))).re
  have hβ_eq_pos : V.τ (star (P_m2 * Q_m2) * (P_m2 * Q_m2)) =
      V.τ (NormedSpace.exp ((m : ℂ) • a) * NormedSpace.exp ((m : ℂ) • b)) := by
    rw [star_mul, hQm2_sa, hPm2_sa]
    calc
      V.τ (Q_m2 * P_m2 * (P_m2 * Q_m2)) = V.τ (Q_m2 * (P_m2 * P_m2 * Q_m2)) := by
        simp only [mul_assoc]
      _ = V.τ ((P_m2 * P_m2 * Q_m2) * Q_m2) := V.τ_tracial _ _
      _ = V.τ ((P_m2 * P_m2) * (Q_m2 * Q_m2)) := by simp only [mul_assoc]
      _ = V.τ (NormedSpace.exp ((m : ℂ) • a) * NormedSpace.exp ((m : ℂ) • b)) := by
        rw [hPm2_sq, hQm2_sq]
  have hβ_nonneg : 0 ≤ β := by
    have := (V.τ_pos (P_m2 * Q_m2)).1
    rwa [hβ_eq_pos] at this
  have h_re0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖g z‖ ≤ α := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    let y : ℝ := z.im
    have hz_eq : z = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz, y]
    have hc1 : 2 * (m : ℂ) - (m : ℂ) * z =
        (m : ℂ) + (m : ℂ) + ((-(m : ℝ) * y : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; push_cast; ring
    have hc2 : (m : ℂ) * z / 2 = (((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; push_cast; ring
    let V₁ := NormedSpace.exp ((((-(m : ℝ) * y : ℝ) : ℂ) * Complex.I) • L)
    let V₂ := NormedSpace.exp (((((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I) • a)
    let V₃ := NormedSpace.exp (((((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I) • b)
    have hV1 : star V₁ * V₁ = 1 := (unitary_of_exp_im_smul hL _).1
    have hV2 : star V₂ * V₂ = 1 := (unitary_of_exp_im_smul ha _).1
    have hV3 : star V₃ * V₃ = 1 := (unitary_of_exp_im_smul hb _).1
    let W := V₁ * star U * V₂ * V₃
    have hW_unitary : star W * W = 1 := by
      dsimp [W]
      simp only [star_mul]
      calc
        star V₃ * (star V₂ * (star (star U) * star V₁)) * (V₁ * star U * V₂ * V₃) =
            star V₃ * (star V₂ * (U * (star V₁ * V₁) * star U) * V₂) * V₃ := by
          simp only [star_star, mul_assoc]
        _ = star V₃ * (star V₂ * V₂) * V₃ := by rw [hV1, mul_one, hU_starU, mul_one]
        _ = 1 := by rw [hV2, mul_one, hV3]
    have hgz : g z = V.τ (star E_m * (W * E_m)) := by
      dsimp [g]
      rw [hc1, hc2, exp_smul_add, exp_smul_add]
      change V.τ (E_m * E_m * V₁ * star U * V₂ * V₃) = V.τ (star E_m * (W * E_m))
      rw [hEm_sa]
      have hassoc : E_m * E_m * V₁ * star U * V₂ * V₃ = E_m * (E_m * W) := by
        dsimp [W]; simp only [mul_assoc]
      rw [hassoc, V.τ_tracial]
      simp only [mul_assoc]
    have hcs := tau_cauchy_schwarz V E_m (W * E_m)
    rw [← hgz] at hcs
    have hWE : star (W * E_m) * (W * E_m) = NormedSpace.exp ((2 * (m : ℂ)) • L) := by
      rw [star_mul, hEm_sa]
      calc
        E_m * star W * (W * E_m) = E_m * (star W * W) * E_m := by simp only [mul_assoc]
        _ = E_m * E_m := by rw [hW_unitary, mul_one]
        _ = NormedSpace.exp ((2 * (m : ℂ)) • L) := hEm_sq
    have hEE : star E_m * E_m = NormedSpace.exp ((2 * (m : ℂ)) • L) := by
      rw [hEm_sa, hEm_sq]
    rw [hWE, hEE] at hcs
    change ‖g z‖ ^ 2 ≤ α * α at hcs
    nlinarith only [hcs, norm_nonneg (g z), hα_pos_im.1]
  have h_re1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖g z‖ ≤ Real.sqrt (α * β) := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    let y : ℝ := z.im
    have hz_eq : z = 1 + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz, y]
    have hc1 : 2 * (m : ℂ) - (m : ℂ) * z =
        (m : ℂ) + ((-(m : ℝ) * y : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; push_cast; ring
    have hc2 : (m : ℂ) * z / 2 =
        (((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I + ((m : ℂ) / 2) := by
      rw [hz_eq]; push_cast; ring
    have hc3 : (m : ℂ) * z / 2 =
        ((m : ℂ) / 2) + (((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; push_cast; ring
    let V₁ := NormedSpace.exp ((((-(m : ℝ) * y : ℝ) : ℂ) * Complex.I) • L)
    let V₂ := NormedSpace.exp (((((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I) • a)
    let V₃ := NormedSpace.exp (((((m : ℝ) * y / 2 : ℝ) : ℂ) * Complex.I) • b)
    have hV1 : V₁ * star V₁ = 1 := (unitary_of_exp_im_smul hL _).2
    have hV2 : V₂ * star V₂ = 1 := (unitary_of_exp_im_smul ha _).2
    have hV3 : star V₃ * V₃ = 1 := (unitary_of_exp_im_smul hb _).1
    let W₁ := star V₂ * U * star V₁ * E_m * star V₃
    have hstarW1 : star W₁ = V₃ * E_m * V₁ * star U * V₂ := by
      dsimp [W₁]
      simp only [star_mul, star_star, hEm_sa, mul_assoc]
    have hgz : g z = V.τ (star W₁ * (P_m2 * Q_m2)) := by
      dsimp [g]
      conv_lhs =>
        rw [hc1, exp_smul_add]
      have hexpa : NormedSpace.exp (((m : ℂ) * z / 2) • a) = V₂ * P_m2 := by
        rw [hc2, exp_smul_add]
      have hexpb : NormedSpace.exp (((m : ℂ) * z / 2) • b) = Q_m2 * V₃ := by
        rw [hc3, exp_smul_add]
      rw [hexpa, hexpb]
      change V.τ (E_m * V₁ * star U * (V₂ * P_m2) * (Q_m2 * V₃)) = _
      have hassoc : E_m * V₁ * star U * (V₂ * P_m2) * (Q_m2 * V₃) =
          (E_m * V₁ * star U * V₂ * P_m2 * Q_m2) * V₃ := by simp only [mul_assoc]
      rw [hassoc, V.τ_tracial, hstarW1]
      simp only [mul_assoc]
    have hcs := tau_cauchy_schwarz V W₁ (P_m2 * Q_m2)
    rw [← hgz, hβ_eq_pos] at hcs
    have hW1_sq : V.τ (star W₁ * W₁) = V.τ (NormedSpace.exp ((2 * (m : ℂ)) • L)) := by
      rw [hstarW1]
      dsimp [W₁]
      have hmid : (V₃ * E_m * V₁ * star U * V₂) * (star V₂ * U * star V₁ * E_m * star V₃) =
          V₃ * (E_m * E_m * star V₃) := by
        calc
          (V₃ * E_m * V₁ * star U * V₂) * (star V₂ * U * star V₁ * E_m * star V₃) =
              V₃ * E_m * V₁ * (star U * (V₂ * star V₂) * U) * star V₁ * E_m * star V₃ := by
            simp only [mul_assoc]
          _ = V₃ * E_m * (V₁ * star V₁) * E_m * star V₃ := by
            rw [hV2, mul_one, hstarU_U, mul_one]
            simp only [mul_assoc]
          _ = V₃ * (E_m * E_m * star V₃) := by
            rw [hV1, mul_one]
            simp only [mul_assoc]
      rw [hmid, V.τ_tracial]
      have h3 : (E_m * E_m * star V₃) * V₃ = NormedSpace.exp ((2 * (m : ℂ)) • L) := by
        rw [mul_assoc, hV3, mul_one, hEm_sq]
      rw [h3]
    rw [hW1_sq] at hcs
    have hsq_rt : (Real.sqrt (α * β)) ^ 2 = α * β :=
      Real.sq_sqrt (mul_nonneg hα_pos_im.1 hβ_nonneg)
    change ‖g z‖ ^ 2 ≤ α * β at hcs
    rw [← hsq_rt] at hcs
    nlinarith only [hcs, norm_nonneg (g z), Real.sqrt_nonneg (α * β)]
  let z₀ : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc,
      z₀, Complex.ofReal_re]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hm_pos]
    exact_mod_cast (by omega : 1 ≤ m)
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    g hz₀_mem hg_diff.diffContOnCl hg_bdd h_re0 h_re1
  have hz₀_re : z₀.re = 1 / (m : ℝ) := Complex.ofReal_re _
  rw [hz₀_re] at hhad
  have hgz0 : g z₀ = V.τ (NormedSpace.exp ((2 * (m : ℂ)) • L)) := by
    dsimp [g, z₀]
    have hc1 : 2 * (m : ℂ) - (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) = 2 * (m : ℂ) - 1 := by
      push_cast; field_simp [hm_ne_c]
    have hc2 : (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) / 2 = (2⁻¹ : ℂ) := by
      push_cast; field_simp [hm_ne_c]
    rw [hc1, hc2]
    change V.τ (NormedSpace.exp ((2 * (m : ℂ) - 1) • L) * star U * P_half * Q_half) = _
    have hprod : NormedSpace.exp ((2 * (m : ℂ) - 1) • L) * star U * P_half * Q_half =
        NormedSpace.exp ((2 * (m : ℂ)) • L) := by
      calc
        NormedSpace.exp ((2 * (m : ℂ) - 1) • L) * star U * P_half * Q_half =
            NormedSpace.exp ((2 * (m : ℂ) - 1) • L) * star U * X := by
          dsimp [X]; simp only [mul_assoc]
        _ = NormedSpace.exp ((2 * (m : ℂ) - 1) • L) * (star U * U) * NormedSpace.exp L := by
          rw [← hU_abs]; simp only [mul_assoc]
        _ = NormedSpace.exp ((2 * (m : ℂ) - 1) • L) * NormedSpace.exp ((1 : ℂ) • L) := by
          rw [hstarU_U, mul_one, one_smul]
        _ = NormedSpace.exp ((2 * (m : ℂ)) • L) := by
          rw [← exp_smul_add]; congr 1; ring_nf
    rw [hprod]
  have hnorm_gz0 : ‖g z₀‖ = α := by
    rw [hgz0]
    have hceq : V.τ (NormedSpace.exp ((2 * (m : ℂ)) • L)) = (α : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using hα_pos_im.2
    rw [hceq, Complex.norm_real, Real.norm_of_nonneg hα_pos_im.1]
  rw [hnorm_gz0] at hhad
  have hα_le_β : α ≤ β := by
    by_cases hα0 : α = 0
    · rw [hα0]; exact hβ_nonneg
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_pos_im.1 (Ne.symm hα0)
      have hpow_m : α ^ m ≤
          (α ^ (1 - 1 / (m : ℝ)) * (Real.sqrt (α * β)) ^ (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ hα_pos_im.1 hhad m
      rw [mul_pow] at hpow_m
      have hr1 : (α ^ (1 - 1 / (m : ℝ))) ^ m = α ^ (m - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos_im.1]
        have hexp : (1 - 1 / (m : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          field_simp [hm_ne_r]
        rw [hexp, Real.rpow_natCast]
      have hr2 : ((Real.sqrt (α * β)) ^ (1 / (m : ℝ))) ^ m = Real.sqrt (α * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        have hexp : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp [hm_ne_r]
        rw [hexp, Real.rpow_one]
      rw [hr1, hr2] at hpow_m
      have hsq_m : (α ^ m) ^ 2 ≤ (α ^ (m - 1) * Real.sqrt (α * β)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hpow_m 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hα_pos_im.1 hβ_nonneg)] at hsq_m
      have h_lhs : (α ^ m) ^ 2 = (α ^ (m - 1)) ^ 2 * α * α := by
        have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
        conv_lhs => rw [hm1, pow_succ]
        ring
      have h_rhs : (α ^ (m - 1)) ^ 2 * (α * β) = ((α ^ (m - 1)) ^ 2 * α) * β := by ring
      rw [h_lhs, h_rhs] at hsq_m
      have hfac_pos : 0 < (α ^ (m - 1)) ^ 2 * α := by positivity
      exact le_of_mul_le_mul_left hsq_m hfac_pos
  have hα_eq_lhs : α = (V.τ ((NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp b *
      NormedSpace.exp ((2⁻¹ : ℂ) • a)) ^ m)).re := by
    dsimp [α]
    congr 1
    have hnsmul : ((2 * (m : ℂ)) • L) = (2 * m) • L := by
      rw [← Nat.cast_smul_eq_nsmul ℂ (2 * m) L]
      push_cast; rfl
    rw [hnsmul, NormedSpace.exp_nsmul, hexpL, pow_mul, sq, habsX_sq]
    have hstarX : star X = Q_half * P_half := by
      dsimp [X]; rw [star_mul, hQ_half_sa, hP_half_sa]
    have hXX : star X * X = (Q_half * P_half) * (P_half * Q_half) := by rw [hstarX]
    rw [hXX, trace_pow_mul_comm V (Q_half * P_half) (P_half * Q_half) m]
    have hS : (P_half * Q_half) * (Q_half * P_half) =
        NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp b *
          NormedSpace.exp ((2⁻¹ : ℂ) • a) := by
      dsimp [P_half, Q_half]
      have hQ2 : NormedSpace.exp ((2⁻¹ : ℂ) • b) * NormedSpace.exp ((2⁻¹ : ℂ) • b) =
          NormedSpace.exp b := by
        rw [← exp_smul_add]
        have : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
        rw [this, one_smul]
      calc
        (NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp ((2⁻¹ : ℂ) • b)) *
            (NormedSpace.exp ((2⁻¹ : ℂ) • b) * NormedSpace.exp ((2⁻¹ : ℂ) • a)) =
            NormedSpace.exp ((2⁻¹ : ℂ) • a) *
              (NormedSpace.exp ((2⁻¹ : ℂ) • b) * NormedSpace.exp ((2⁻¹ : ℂ) • b)) *
              NormedSpace.exp ((2⁻¹ : ℂ) • a) := by simp only [mul_assoc]
        _ = NormedSpace.exp ((2⁻¹ : ℂ) • a) * NormedSpace.exp b *
              NormedSpace.exp ((2⁻¹ : ℂ) • a) := by rw [hQ2]
    rw [hS]
  rw [← hα_eq_lhs]
  exact hα_le_β

private lemma norm_pow_sub_pow_le {M : VonNeumannAlgebra H} (S T : VNAElem M)
    {R : ℝ} (hR1 : 1 ≤ R) (hS : ‖S‖ ≤ R) (hT : ‖T‖ ≤ R) (k : ℕ) :
    ‖S ^ k - T ^ k‖ ≤ (k : ℝ) * R ^ k * ‖S - T‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hsplit : S ^ (n + 1) - T ^ (n + 1) = S * (S ^ n - T ^ n) + (S - T) * T ^ n := by
      simp only [pow_succ']
      noncomm_ring
    rw [hsplit]
    have hR0 : 0 ≤ R := by linarith only [hR1]
    have hTn : ‖T ^ n‖ ≤ R ^ n :=
      (vna_norm_pow_le T n).trans (pow_le_pow_left₀ (norm_nonneg T) hT n)
    calc
      ‖S * (S ^ n - T ^ n) + (S - T) * T ^ n‖ ≤
          ‖S * (S ^ n - T ^ n)‖ + ‖(S - T) * T ^ n‖ := norm_add_le _ _
      _ ≤ ‖S‖ * ‖S ^ n - T ^ n‖ + ‖S - T‖ * ‖T ^ n‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ R * ((n : ℝ) * R ^ n * ‖S - T‖) + ‖S - T‖ * R ^ n :=
        add_le_add (mul_le_mul hS ih (norm_nonneg _) hR0)
          (mul_le_mul_of_nonneg_left hTn (norm_nonneg _))
      _ ≤ R * ((n : ℝ) * R ^ n * ‖S - T‖) + ‖S - T‖ * (R * R ^ n) := by
        gcongr
        nlinarith only [hR1, pow_nonneg hR0 n]
      _ = ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖S - T‖ := by
        push_cast; rw [pow_succ']; ring

private lemma tracial_golden_thompson (V : TracialVNA H) {A B : VNAElem V.M}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (V.τ (NormedSpace.exp (A + B))).re ≤
      (V.τ (NormedSpace.exp A * NormedSpace.exp B)).re := by
  let S : ℕ → VNAElem V.M := fun m =>
    NormedSpace.exp (((2 * (m : ℂ))⁻¹) • A) *
      NormedSpace.exp (((m : ℂ)⁻¹) • B) *
      NormedSpace.exp (((2 * (m : ℂ))⁻¹) • A)
  have hS_bound : ∀ m : ℕ, 2 ≤ m →
      (V.τ (S m ^ m)).re ≤ (V.τ (NormedSpace.exp A * NormedSpace.exp B)).re := by
    intro m hm
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let a : VNAElem V.M := ((m : ℂ)⁻¹) • A
    let b : VNAElem V.M := ((m : ℂ)⁻¹) • B
    have ha : IsSelfAdjoint a := by
      change star (((m : ℂ)⁻¹) • A) = ((m : ℂ)⁻¹) • A
      rw [star_smul, hA.star_eq]
      simp
    have hb : IsSelfAdjoint b := by
      change star (((m : ℂ)⁻¹) • B) = ((m : ℂ)⁻¹) • B
      rw [star_smul, hB.star_eq]
      simp
    have halt := alt_exp_m_pow V ha hb hm
    have hma : (m : ℂ) • a = A := by
      change (m : ℂ) • (((m : ℂ)⁻¹) • A) = A
      rw [smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    have hmb : (m : ℂ) • b = B := by
      change (m : ℂ) • (((m : ℂ)⁻¹) • B) = B
      rw [smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    have h2a : (2⁻¹ : ℂ) • a = ((2 * (m : ℂ))⁻¹) • A := by
      change (2⁻¹ : ℂ) • (((m : ℂ)⁻¹) • A) = ((2 * (m : ℂ))⁻¹) • A
      rw [smul_smul, mul_inv]
    rw [hma, hmb, h2a] at halt
    exact halt
  let K : ℝ := ‖A‖ + ‖B‖ + 1
  have hK_def : K = ‖A‖ + ‖B‖ + 1 := rfl
  have hA_le_K : ‖A‖ ≤ K := by rw [hK_def]; linarith only [norm_nonneg B]
  have hB_le_K : ‖B‖ ≤ K := by rw [hK_def]; linarith only [norm_nonneg A]
  have hAB_le_K : ‖A‖ + ‖B‖ ≤ K := by rw [hK_def]; linarith
  have hK1 : 1 ≤ K := by rw [hK_def]; linarith only [norm_nonneg A, norm_nonneg B]
  have hK_pos : 0 < K := by linarith only [hK1]
  let C : ℝ := 20 * K ^ 3 * Real.exp (3 * K) * Real.exp K
  have hC_def : C = 20 * K ^ 3 * Real.exp (3 * K) * Real.exp K := rfl
  have hconv_err : ∀ m : ℕ, 2 ≤ m →
      ‖S m ^ m - NormedSpace.exp (A + B)‖ ≤ C / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    let u : VNAElem V.M := ((2 * (m : ℂ))⁻¹) • A
    let v : VNAElem V.M := ((m : ℂ)⁻¹) • B
    let T_m : VNAElem V.M := NormedSpace.exp (((m : ℂ)⁻¹) • (A + B))
    have hTm_pow : T_m ^ m = NormedSpace.exp (A + B) := by
      change (NormedSpace.exp (((m : ℂ)⁻¹) • (A + B))) ^ m = NormedSpace.exp (A + B)
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ m, smul_smul,
        mul_inv_cancel₀ hm_ne_c, one_smul]
    have hnu' : ‖u‖ = ‖A‖ / (2 * (m : ℝ)) := by
      change ‖((2 * (m : ℂ))⁻¹) • A‖ = _
      rw [norm_smul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, inv_mul_eq_div]
    have hnv' : ‖v‖ = ‖B‖ / (m : ℝ) := by
      change ‖((m : ℂ)⁻¹) • B‖ = _
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    have hnu : ‖u‖ ≤ K / (m : ℝ) := by
      rw [hnu']
      calc
        ‖A‖ / (2 * (m : ℝ)) ≤ ‖A‖ / (m : ℝ) :=
          div_le_div_of_nonneg_left (norm_nonneg A) hm_pos (by linarith only [hm_pos])
        _ ≤ K / (m : ℝ) := div_le_div_of_nonneg_right hA_le_K (le_of_lt hm_pos)
    have hnv : ‖v‖ ≤ K / (m : ℝ) := by
      rw [hnv']
      exact div_le_div_of_nonneg_right hB_le_K (le_of_lt hm_pos)
    have hnu_K : ‖u‖ ≤ K := hnu.trans (div_le_self (le_of_lt hK_pos) hm1)
    have hnv_K : ‖v‖ ≤ K := hnv.trans (div_le_self (le_of_lt hK_pos) hm1)
    have hKm_le : K / (m : ℝ) ≤ K := div_le_self (le_of_lt hK_pos) hm1
    let R_m : ℝ := Real.exp (K / (m : ℝ))
    have hRm1 : 1 ≤ R_m := Real.one_le_exp (by positivity)
    have hRm_pow : R_m ^ m = Real.exp K := by
      change (Real.exp (K / (m : ℝ))) ^ m = Real.exp K
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hm_ne]
    have hSm_le : ‖S m‖ ≤ R_m := by
      change ‖NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u‖ ≤ R_m
      have h2u_v : ‖u‖ + ‖v‖ + ‖u‖ ≤ K / (m : ℝ) := by
        rw [hnu', hnv']
        have hsum : ‖A‖ / (2 * (m : ℝ)) + ‖B‖ / (m : ℝ) + ‖A‖ / (2 * (m : ℝ)) =
            (‖A‖ + ‖B‖) / (m : ℝ) := by
          field_simp [hm_ne]; ring
        rw [hsum]
        exact div_le_div_of_nonneg_right hAB_le_K (le_of_lt hm_pos)
      calc
        ‖NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u‖ ≤
            ‖NormedSpace.exp u‖ * ‖NormedSpace.exp v‖ * ‖NormedSpace.exp u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp ‖u‖ * Real.exp ‖v‖ * Real.exp ‖u‖ := by
          gcongr <;> exact vna_norm_exp_le _
        _ = Real.exp (‖u‖ + ‖v‖ + ‖u‖) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ R_m := Real.exp_le_exp.mpr h2u_v
    have hnw : ‖((m : ℂ)⁻¹) • (A + B)‖ ≤ K / (m : ℝ) := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((norm_add_le A B).trans hAB_le_K) (le_of_lt hm_pos)
    have hTm_le : ‖T_m‖ ≤ R_m :=
      (vna_norm_exp_le _).trans (Real.exp_le_exp.mpr hnw)
    let ru : VNAElem V.M := NormedSpace.exp u - (1 + u)
    let rv : VNAElem V.M := NormedSpace.exp v - (1 + v)
    let rw_m : VNAElem V.M := T_m - (1 + (u + u + v))
    have hru_eq : NormedSpace.exp u = 1 + u + ru := by
      change _ = 1 + u + (NormedSpace.exp u - (1 + u)); abel
    have hrv_eq : NormedSpace.exp v = 1 + v + rv := by
      change _ = 1 + v + (NormedSpace.exp v - (1 + v)); abel
    have huuv : u + u + v = ((m : ℂ)⁻¹) • (A + B) := by
      change ((2 * (m : ℂ))⁻¹) • A + ((2 * (m : ℂ))⁻¹) • A + ((m : ℂ)⁻¹) • B =
        ((m : ℂ)⁻¹) • (A + B)
      rw [smul_add, ← add_smul]
      have hhalf : (2 * (m : ℂ))⁻¹ + (2 * (m : ℂ))⁻¹ = (m : ℂ)⁻¹ := by
        field_simp [hm_ne_c]; ring
      rw [hhalf]
    have hnru : ‖ru‖ ≤ (K / (m : ℝ)) ^ 2 * Real.exp K := by
      refine (vna_norm_exp_sub_one_add_le u).trans ?_
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hnu 2)
        (Real.exp_le_exp.mpr hnu_K) (Real.exp_nonneg _) (by positivity)
    have hnrv : ‖rv‖ ≤ (K / (m : ℝ)) ^ 2 * Real.exp K := by
      refine (vna_norm_exp_sub_one_add_le v).trans ?_
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg v) hnv 2)
        (Real.exp_le_exp.mpr hnv_K) (Real.exp_nonneg _) (by positivity)
    have hnrw : ‖rw_m‖ ≤ (K / (m : ℝ)) ^ 2 * Real.exp K := by
      have hrw_def : rw_m =
          NormedSpace.exp (((m : ℂ)⁻¹) • (A + B)) - (1 + ((m : ℂ)⁻¹) • (A + B)) := by
        change T_m - (1 + (u + u + v)) = _
        rw [huuv]
      rw [hrw_def]
      refine (vna_norm_exp_sub_one_add_le _).trans ?_
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnw 2)
        (Real.exp_le_exp.mpr (hnw.trans hKm_le)) (Real.exp_nonneg _) (by positivity)
    have hST_id : S m - T_m =
        (u * u + u * v + v * u + u * v * u) +
          (ru * NormedSpace.exp v * NormedSpace.exp u +
            (1 + u) * rv * NormedSpace.exp u +
            (1 + u) * (1 + v) * ru) - rw_m := by
      change NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u - T_m =
        (u * u + u * v + v * u + u * v * u) +
          (ru * NormedSpace.exp v * NormedSpace.exp u +
            (1 + u) * rv * NormedSpace.exp u +
            (1 + u) * (1 + v) * ru) - (T_m - (1 + (u + u + v)))
      have h1 : NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u =
          (1 + u) * (1 + v) * (1 + u) +
            (ru * NormedSpace.exp v * NormedSpace.exp u +
              (1 + u) * rv * NormedSpace.exp u +
              (1 + u) * (1 + v) * ru) := by
        calc
          NormedSpace.exp u * NormedSpace.exp v * NormedSpace.exp u =
              ((1 + u) + ru) * NormedSpace.exp v * NormedSpace.exp u := by
            nth_rw 1 [hru_eq]
          _ = (1 + u) * NormedSpace.exp v * NormedSpace.exp u +
                ru * NormedSpace.exp v * NormedSpace.exp u := by noncomm_ring
          _ = (1 + u) * ((1 + v) + rv) * NormedSpace.exp u +
                ru * NormedSpace.exp v * NormedSpace.exp u := by
            rw [hrv_eq]
          _ = (1 + u) * (1 + v) * NormedSpace.exp u +
                (ru * NormedSpace.exp v * NormedSpace.exp u +
                  (1 + u) * rv * NormedSpace.exp u) := by noncomm_ring
          _ = (1 + u) * (1 + v) * ((1 + u) + ru) +
                (ru * NormedSpace.exp v * NormedSpace.exp u +
                  (1 + u) * rv * NormedSpace.exp u) := by
            nth_rw 1 [hru_eq]
          _ = (1 + u) * (1 + v) * (1 + u) +
                (ru * NormedSpace.exp v * NormedSpace.exp u +
                  (1 + u) * rv * NormedSpace.exp u +
                  (1 + u) * (1 + v) * ru) := by noncomm_ring
      have h2 : (1 + u) * (1 + v) * (1 + u) =
          (1 + (u + u + v)) + (u * u + u * v + v * u + u * v * u) := by noncomm_ring
      rw [h1, h2]
      abel
    have hn_expu : ‖NormedSpace.exp u‖ ≤ Real.exp K :=
      (vna_norm_exp_le u).trans (Real.exp_le_exp.mpr hnu_K)
    have hn_expv : ‖NormedSpace.exp v‖ ≤ Real.exp K :=
      (vna_norm_exp_le v).trans (Real.exp_le_exp.mpr hnv_K)
    have hn_1u : ‖(1 : VNAElem V.M) + u‖ ≤ Real.exp K := by
      calc
        ‖(1 : VNAElem V.M) + u‖ ≤ ‖(1 : VNAElem V.M)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ 1 + K := add_le_add (vna_norm_one_le V.M) hnu_K
        _ ≤ Real.exp K := by linarith only [Real.add_one_le_exp K]
    have hn_1v : ‖(1 : VNAElem V.M) + v‖ ≤ Real.exp K := by
      calc
        ‖(1 : VNAElem V.M) + v‖ ≤ ‖(1 : VNAElem V.M)‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 1 + K := add_le_add (vna_norm_one_le V.M) hnv_K
        _ ≤ Real.exp K := by linarith only [Real.add_one_le_exp K]
    have hquad1 : ‖u * u + u * v + v * u + u * v * u‖ ≤ 4 * K ^ 3 / (m : ℝ) ^ 2 := by
      have h_uu : ‖u * u‖ ≤ (K / (m : ℝ)) ^ 2 := by
        calc ‖u * u‖ ≤ ‖u‖ * ‖u‖ := norm_mul_le _ _
          _ ≤ (K / (m : ℝ)) * (K / (m : ℝ)) := mul_le_mul hnu hnu (norm_nonneg _) (by positivity)
          _ = (K / (m : ℝ)) ^ 2 := by ring
      have h_uv : ‖u * v‖ ≤ (K / (m : ℝ)) ^ 2 := by
        calc ‖u * v‖ ≤ ‖u‖ * ‖v‖ := norm_mul_le _ _
          _ ≤ (K / (m : ℝ)) * (K / (m : ℝ)) := mul_le_mul hnu hnv (norm_nonneg _) (by positivity)
          _ = (K / (m : ℝ)) ^ 2 := by ring
      have h_vu : ‖v * u‖ ≤ (K / (m : ℝ)) ^ 2 := by
        calc ‖v * u‖ ≤ ‖v‖ * ‖u‖ := norm_mul_le _ _
          _ ≤ (K / (m : ℝ)) * (K / (m : ℝ)) := mul_le_mul hnv hnu (norm_nonneg _) (by positivity)
          _ = (K / (m : ℝ)) ^ 2 := by ring
      have h_uvu : ‖u * v * u‖ ≤ K * (K / (m : ℝ)) ^ 2 := by
        calc ‖u * v * u‖ ≤ ‖u * v‖ * ‖u‖ := norm_mul_le _ _
          _ ≤ (K / (m : ℝ)) ^ 2 * K := mul_le_mul h_uv hnu_K (norm_nonneg _) (by positivity)
          _ = K * (K / (m : ℝ)) ^ 2 := by ring
      have hK2_le_K3 : (K / (m : ℝ)) ^ 2 ≤ K * (K / (m : ℝ)) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hK1
      have htri4 : ‖u * u + u * v + v * u + u * v * u‖ ≤
          ‖u * u‖ + ‖u * v‖ + ‖v * u‖ + ‖u * v * u‖ := by
        have h123 := norm_add_le (u * u + u * v + v * u) (u * v * u)
        have h12 := norm_add_le (u * u + u * v) (v * u)
        have h1 := norm_add_le (u * u) (u * v)
        linarith only [h123, h12, h1]
      calc
        ‖u * u + u * v + v * u + u * v * u‖ ≤
            ‖u * u‖ + ‖u * v‖ + ‖v * u‖ + ‖u * v * u‖ := htri4
        _ ≤ 4 * (K * (K / (m : ℝ)) ^ 2) := by
          linarith only [h_uu, h_uv, h_vu, h_uvu, hK2_le_K3]
        _ = 4 * K ^ 3 / (m : ℝ) ^ 2 := by ring
    have hquad2 : ‖ru * NormedSpace.exp v * NormedSpace.exp u +
        (1 + u) * rv * NormedSpace.exp u + (1 + u) * (1 + v) * ru‖ ≤
        3 * (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by
      have hexp3 : Real.exp K * Real.exp K * Real.exp K = Real.exp (3 * K) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have ht1 : ‖ru * NormedSpace.exp v * NormedSpace.exp u‖ ≤
          (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by
        calc
          ‖ru * NormedSpace.exp v * NormedSpace.exp u‖ ≤
              ‖ru‖ * ‖NormedSpace.exp v‖ * ‖NormedSpace.exp u‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ((K / (m : ℝ)) ^ 2 * Real.exp K) * Real.exp K * Real.exp K := by gcongr
          _ = (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by rw [← hexp3]; ring
      have ht2 : ‖(1 + u) * rv * NormedSpace.exp u‖ ≤
          (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by
        calc
          ‖(1 + u) * rv * NormedSpace.exp u‖ ≤
              ‖(1 : VNAElem V.M) + u‖ * ‖rv‖ * ‖NormedSpace.exp u‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ Real.exp K * ((K / (m : ℝ)) ^ 2 * Real.exp K) * Real.exp K := by gcongr
          _ = (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by rw [← hexp3]; ring
      have ht3 : ‖(1 + u) * (1 + v) * ru‖ ≤
          (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by
        calc
          ‖(1 + u) * (1 + v) * ru‖ ≤
              ‖(1 : VNAElem V.M) + u‖ * ‖(1 : VNAElem V.M) + v‖ * ‖ru‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ Real.exp K * Real.exp K * ((K / (m : ℝ)) ^ 2 * Real.exp K) := by gcongr
          _ = (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) := by rw [← hexp3]; ring
      have ha12 := norm_add_le (ru * NormedSpace.exp v * NormedSpace.exp u +
        (1 + u) * rv * NormedSpace.exp u) ((1 + u) * (1 + v) * ru)
      have ha1 := norm_add_le (ru * NormedSpace.exp v * NormedSpace.exp u)
        ((1 + u) * rv * NormedSpace.exp u)
      linarith only [ha12, ha1, ht1, ht2, ht3]
    have hST_le : ‖S m - T_m‖ ≤ 20 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 := by
      rw [hST_id]
      have hexp_le : Real.exp K ≤ Real.exp (3 * K) :=
        Real.exp_le_exp.mpr (by linarith only [hK_pos])
      have hexp3_pos : 1 ≤ Real.exp (3 * K) :=
        Real.one_le_exp (by linarith only [hK_pos])
      have hK2_K3 : K ^ 2 ≤ K ^ 3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg K) hK1
      have hb1 : 4 * K ^ 3 / (m : ℝ) ^ 2 ≤ 4 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hexp3_pos) (sq_nonneg _)
      have hb2 : 3 * (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) ≤
          3 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 := by
        have hrew : 3 * (K / (m : ℝ)) ^ 2 * Real.exp (3 * K) =
            (3 * K ^ 2 * Real.exp (3 * K)) / (m : ℝ) ^ 2 := by ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith only [hK2_K3]) (Real.exp_nonneg _)
      have hb3 : (K / (m : ℝ)) ^ 2 * Real.exp K ≤
          K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 := by
        have hrew : (K / (m : ℝ)) ^ 2 * Real.exp K = (K ^ 2 * Real.exp K) / (m : ℝ) ^ 2 := by ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul hK2_K3 hexp_le (Real.exp_nonneg _) (by positivity)
      have hpos3 : 0 ≤ K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 := by positivity
      have hsum20 : 4 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 +
          3 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 +
          K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 ≤
          20 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 := by
        have hrew : 4 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 +
            3 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 +
            K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 =
            8 * (K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2) := by ring
        have hrew2 : 20 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2 =
            20 * (K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2) := by ring
        rw [hrew, hrew2]
        linarith only [hpos3]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans ?_
      linarith only [hquad1, hquad2, hnrw, hb1, hb2, hb3, hsum20]
    rw [← hTm_pow]
    calc
      ‖S m ^ m - T_m ^ m‖ ≤ (m : ℝ) * R_m ^ m * ‖S m - T_m‖ :=
        norm_pow_sub_pow_le (S m) T_m hRm1 hSm_le hTm_le m
      _ = (m : ℝ) * Real.exp K * ‖S m - T_m‖ := by rw [hRm_pow]
      _ ≤ (m : ℝ) * Real.exp K * (20 * K ^ 3 * Real.exp (3 * K) / (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hST_le (by positivity)
      _ = C / (m : ℝ) := by rw [hC_def]; field_simp [hm_ne]
  have hS_tendsto : Tendsto (fun m : ℕ => S m ^ m) atTop (𝓝 (NormedSpace.exp (A + B))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun m : ℕ => C / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact hconv_err m hm
  have hre_tendsto : Tendsto (fun m : ℕ => (V.τ (S m ^ m)).re) atTop
      (𝓝 (V.τ (NormedSpace.exp (A + B))).re) :=
    (Complex.continuous_re.comp V.τ.continuous).continuousAt.tendsto.comp hS_tendsto
  refine le_of_tendsto hre_tendsto ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact hS_bound m hm

/-- **Lemma 2.3(b):** Tracial Golden–Thompson inequality `τ(e^{A+B}) ≤ τ(e^A e^B)`
for all self-adjoint `A, B ∈ ℳ^{sa}`. -/
theorem lemma_2_3_b (V : FiniteVNA H) {A B : VNAElem V.M}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (V.τ (NormedSpace.exp (A + B))).re ≤
      (V.τ (NormedSpace.exp A * NormedSpace.exp B)).re :=
  tracial_golden_thompson V.toTracialVNA hA hB

/-! ### Section 4: Proof of Lemma 2.3(c) (Noncommutative Azuma–Hoeffding) -/

/-! #### 4.1 Inner-Product Positivity & Spectral Projections -/

private lemma conj_nonneg_of_nonneg {M : VonNeumannAlgebra H} {a : VNAElem M}
    (ha : 0 ≤ a) (x : VNAElem M) : 0 ≤ star x * a * x := by
  let s : VNAElem M := CFC.sqrt a
  have hs_sa : star s = s := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have hs2 : s * s = a := CFC.sqrt_mul_sqrt_self a ha
  have heq : star x * a * x = star (s * x) * (s * x) := by
    rw [← hs2, star_mul, hs_sa]
    simp only [mul_assoc]
  rw [heq]
  exact star_mul_self_nonneg (s * x)

private lemma conj_le_of_le {M : VonNeumannAlgebra H} {a b : VNAElem M}
    (hab : a ≤ b) (x : VNAElem M) : star x * a * x ≤ star x * b * x := by
  rw [← sub_nonneg]
  have heq : star x * b * x - star x * a * x = star x * (b - a) * x := by noncomm_ring
  rw [heq]
  exact conj_nonneg_of_nonneg (sub_nonneg.mpr hab) x

private lemma nonneg_of_inner_re_nonneg {M : VonNeumannAlgebra H} {A : VNAElem M}
    (hA : IsSelfAdjoint A) (hinner : ∀ h : H, 0 ≤ (⟪h, (A : H →L[ℂ] H) h⟫_ℂ).re) :
    0 ≤ A := by
  let B : VNAElem M := A⁻
  have hB_nn : 0 ≤ B := CFC.negPart_nonneg A
  have hB_sa : IsSelfAdjoint B := hB_nn.isSelfAdjoint
  have hdecomp : A⁺ - B = A := CFC.posPart_sub_negPart A hA
  have hpos_neg : A⁺ * B = 0 := CFC.posPart_mul_negPart A
  have hAB : A * B = -(B * B) := by
    calc
      A * B = (A⁺ - B) * B := by rw [hdecomp]
      _ = A⁺ * B - B * B := sub_mul _ _ _
      _ = -(B * B) := by rw [hpos_neg, zero_sub]
  let s : VNAElem M := CFC.sqrt B
  have hs_sa : star s = s := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hs2 : s * s = B := CFC.sqrt_mul_sqrt_self B hB_nn
  have hBB_zero : B * B = 0 := by
    apply Subtype.ext
    ext v
    change ((B * B : VNAElem M) : H →L[ℂ] H) v = 0
    have h0 := hinner ((B : H →L[ℂ] H) v)
    have hAv : (A : H →L[ℂ] H) ((B : H →L[ℂ] H) v) =
        -((s : H →L[ℂ] H) ((s : H →L[ℂ] H) ((B : H →L[ℂ] H) v))) := by
      have hABs : A * B = -(s * (s * B)) := by rw [hAB, ← mul_assoc, hs2]
      exact congrArg (fun f : VNAElem M => (f : H →L[ℂ] H) v) hABs
    rw [hAv, inner_neg_right, Complex.neg_re] at h0
    have hadj : ⟪(B : H →L[ℂ] H) v,
        (s : H →L[ℂ] H) ((s : H →L[ℂ] H) ((B : H →L[ℂ] H) v))⟫_ℂ =
        ⟪(s : H →L[ℂ] H) ((B : H →L[ℂ] H) v),
          (s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)⟫_ℂ := by
      have hst : star (s : H →L[ℂ] H) = (s : H →L[ℂ] H) := congrArg Subtype.val hs_sa
      have h1 := ContinuousLinearMap.adjoint_inner_left (s : H →L[ℂ] H)
        ((s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)) ((B : H →L[ℂ] H) v)
      rw [← ContinuousLinearMap.star_eq_adjoint, hst] at h1
      exact h1.symm
    rw [hadj] at h0
    have hnsq : (⟪(s : H →L[ℂ] H) ((B : H →L[ℂ] H) v),
        (s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)⟫_ℂ).re =
        ‖(s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)‖ ^ 2 := by
      simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) ((s : H →L[ℂ] H) ((B : H →L[ℂ] H) v))).symm
    rw [hnsq] at h0
    have hnorm0 : ‖(s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)‖ = 0 := by
      nlinarith only [h0, sq_nonneg ‖(s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)‖,
        norm_nonneg ((s : H →L[ℂ] H) ((B : H →L[ℂ] H) v))]
    have hsv : (s : H →L[ℂ] H) ((B : H →L[ℂ] H) v) = 0 := norm_eq_zero.mp hnorm0
    change (B : H →L[ℂ] H) ((B : H →L[ℂ] H) v) = 0
    have hBs : (B : H →L[ℂ] H) ((B : H →L[ℂ] H) v) =
        (s : H →L[ℂ] H) ((s : H →L[ℂ] H) ((B : H →L[ℂ] H) v)) :=
      congrArg (fun f : VNAElem M => (f : H →L[ℂ] H) ((B : H →L[ℂ] H) v)) hs2.symm
    rw [hBs, hsv, map_zero]
  have hB_zero : B = 0 := by
    have hn : ‖star B * B‖ = ‖B‖ * ‖B‖ := CStarRing.norm_star_mul_self
    rw [hB_sa.star_eq, hBB_zero, norm_zero] at hn
    have hn0 : ‖B‖ = 0 := by nlinarith only [hn, norm_nonneg B]
    exact norm_eq_zero.mp hn0
  rw [← hdecomp, hB_zero, sub_zero]
  exact CFC.posPart_nonneg A

private def kerSubmodule {M : VonNeumannAlgebra H} (T : VNAElem M) : Submodule ℂ H :=
  LinearMap.ker (T : H →L[ℂ] H).toLinearMap

private lemma isClosed_kerSubmodule {M : VonNeumannAlgebra H} (T : VNAElem M) :
    IsClosed (kerSubmodule T : Set H) := by
  have heq : (kerSubmodule T : Set H) = (T : H →L[ℂ] H) ⁻¹' ({0} : Set H) := by
    ext x; simp [kerSubmodule]
  rw [heq]
  exact isClosed_singleton.preimage (T : H →L[ℂ] H).continuous

private instance instCompleteSpaceKerSubmodule {M : VonNeumannAlgebra H} (T : VNAElem M) :
    CompleteSpace (kerSubmodule T) :=
  (isClosed_kerSubmodule T).completeSpace_coe

private noncomputable def kerProjOp {M : VonNeumannAlgebra H} (T : VNAElem M) : H →L[ℂ] H :=
  (kerSubmodule T).starProjection

private lemma commute_kerProjOp_of_commute {M : VonNeumannAlgebra H} (T : VNAElem M)
    {z : H →L[ℂ] H} (hz1 : (T : H →L[ℂ] H) * z = z * (T : H →L[ℂ] H))
    (hz2 : (T : H →L[ℂ] H) * star z = star z * (T : H →L[ℂ] H)) :
    z * kerProjOp T = kerProjOp T * z := by
  set K := kerSubmodule T
  have hz_K : ∀ v ∈ K, z v ∈ K := by
    intro v hv
    change (T : H →L[ℂ] H) (z v) = 0
    have hcomm : (T : H →L[ℂ] H) (z v) = z ((T : H →L[ℂ] H) v) :=
      congrArg (fun f : H →L[ℂ] H => f v) hz1
    have hTv : (T : H →L[ℂ] H) v = 0 := hv
    rw [hcomm, hTv, map_zero]
  have hsz_K : ∀ v ∈ K, (star z) v ∈ K := by
    intro v hv
    change (T : H →L[ℂ] H) ((star z) v) = 0
    have hcomm : (T : H →L[ℂ] H) ((star z) v) = (star z) ((T : H →L[ℂ] H) v) :=
      congrArg (fun f : H →L[ℂ] H => f v) hz2
    have hTv : (T : H →L[ℂ] H) v = 0 := hv
    rw [hcomm, hTv, map_zero]
  have hz_Korth : ∀ v ∈ Kᗮ, z v ∈ Kᗮ := by
    intro v hv u hu
    have hadj : ⟪u, z v⟫_ℂ = ⟪(star z) u, v⟫_ℂ := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left z v u).symm
    rw [hadj]
    exact hv ((star z) u) (hsz_K u hu)
  have hproj_zero : ∀ w ∈ Kᗮ, K.starProjection w = 0 :=
    fun w hw => (K.starProjection_apply_eq_zero_iff).mpr hw
  ext v
  change z (K.starProjection v) = K.starProjection (z v)
  have hv_decomp : v = K.starProjection v + (v - K.starProjection v) := by abel
  have h1 : z (K.starProjection v) ∈ K := hz_K _ (K.starProjection_apply_mem v)
  have h2 : z (v - K.starProjection v) ∈ Kᗮ := hz_Korth _ (K.sub_starProjection_mem_orthogonal v)
  conv_rhs => rw [hv_decomp]
  rw [map_add, map_add, K.starProjection_eq_self_iff.mpr h1, hproj_zero _ h2, add_zero]

private lemma kerProjOp_mem {M : VonNeumannAlgebra H} (T : VNAElem M) :
    kerProjOp T ∈ M.toStarSubalgebra := by
  change kerProjOp T ∈ (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer]
  intro z hz
  have hz_star : star z ∈ Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro a ha
    have h1 := hz (star a) (star_mem ha)
    simpa [star_mul, star_star] using (congrArg star h1).symm
  exact commute_kerProjOp_of_commute T (hz T T.2) (hz_star T T.2)

private noncomputable def kerProj {M : VonNeumannAlgebra H} (T : VNAElem M) : VNAElem M :=
  ⟨kerProjOp T, kerProjOp_mem T⟩

private lemma isStarProjection_kerProj {M : VonNeumannAlgebra H} (T : VNAElem M) :
    IsStarProjection (kerProj T) := by
  rw [vna_isStarProjection_coe_iff]
  exact isStarProjection_starProjection (kerSubmodule T)

private lemma range_kerProj {M : VonNeumannAlgebra H} (T : VNAElem M) :
    LinearMap.range (kerProj T : H →L[ℂ] H).toLinearMap = kerSubmodule T :=
  (kerSubmodule T).range_starProjection

private lemma mul_kerProj_self {M : VonNeumannAlgebra H} (T : VNAElem M) :
    T * kerProj T = 0 := by
  apply Subtype.ext
  ext v
  have hv : (kerProj T : H →L[ℂ] H) v ∈ kerSubmodule T :=
    (kerSubmodule T).starProjection_apply_mem v
  exact hv

private lemma commute_kerProj_of_commute {M : VonNeumannAlgebra H} {T Y : VNAElem M}
    (hY : IsSelfAdjoint Y) (hcomm : Commute Y T) :
    Commute Y (kerProj T) := by
  rw [Commute, SemiconjBy]
  apply Subtype.ext
  have h1 : (T : H →L[ℂ] H) * (Y : H →L[ℂ] H) = (Y : H →L[ℂ] H) * (T : H →L[ℂ] H) :=
    congrArg Subtype.val hcomm.eq.symm
  have h2 : (T : H →L[ℂ] H) * star (Y : H →L[ℂ] H) = star (Y : H →L[ℂ] H) * (T : H →L[ℂ] H) := by
    have hst : star (Y : H →L[ℂ] H) = (Y : H →L[ℂ] H) := congrArg Subtype.val hY.star_eq
    rw [hst]
    exact h1
  exact commute_kerProjOp_of_commute T h1 h2

private lemma one_sub_kerProj_apply_mem_closure_range {M : VonNeumannAlgebra H} {T : VNAElem M}
    (hT : IsSelfAdjoint T) (w : H) :
    ((1 - kerProj T : VNAElem M) : H →L[ℂ] H) w ∈
      closure (LinearMap.range (T : H →L[ℂ] H).toLinearMap : Set H) := by
  have horth : (LinearMap.range (T : H →L[ℂ] H).toLinearMap)ᗮ = kerSubmodule T := by
    ext u
    rw [Submodule.mem_orthogonal]
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, forall_exists_index,
      forall_apply_eq_imp_iff, kerSubmodule, LinearMap.mem_ker]
    have hst : star (T : H →L[ℂ] H) = (T : H →L[ℂ] H) := congrArg Subtype.val hT.star_eq
    constructor
    · intro h
      have h0 := h ((T : H →L[ℂ] H) u)
      have hadj := (ContinuousLinearMap.adjoint_inner_right (T : H →L[ℂ] H)
        ((T : H →L[ℂ] H) u) u).symm
      rw [← ContinuousLinearMap.star_eq_adjoint, hst] at hadj
      rw [hadj] at h0
      exact inner_self_eq_zero.mp h0
    · intro hTu v
      have hadj := (ContinuousLinearMap.adjoint_inner_right (T : H →L[ℂ] H) v u).symm
      rw [← ContinuousLinearMap.star_eq_adjoint, hst] at hadj
      rw [hadj, hTu, inner_zero_right]
  have hcl : ((kerSubmodule T)ᗮ : Set H) =
      closure (LinearMap.range (T : H →L[ℂ] H).toLinearMap : Set H) := by
    rw [← horth, Submodule.orthogonal_orthogonal_eq_closure, Submodule.topologicalClosure_coe]
  have hmem_orth : (w - (kerSubmodule T).starProjection w : H) ∈ ((kerSubmodule T)ᗮ : Set H) :=
    (kerSubmodule T).sub_starProjection_mem_orthogonal w
  rw [hcl] at hmem_orth
  exact hmem_orth

private def truncAbove (lam : ℝ) : ℝ → ℝ := fun t => max (t - lam) 0

private lemma continuous_truncAbove (lam : ℝ) : Continuous (truncAbove lam) :=
  (continuous_id.sub continuous_const).max continuous_const

private noncomputable def specProjLe {M : VonNeumannAlgebra H} (B : VNAElem M) (lam : ℝ) :
    VNAElem M :=
  kerProj (cfc (truncAbove lam) B)

private lemma isStarProjection_specProjLe {M : VonNeumannAlgebra H} (B : VNAElem M) (lam : ℝ) :
    IsStarProjection (specProjLe B lam) :=
  isStarProjection_kerProj _

private lemma commute_specProjLe {M : VonNeumannAlgebra H} {B : VNAElem M}
    (hB : IsSelfAdjoint B) (lam : ℝ) :
    Commute B (specProjLe B lam) :=
  commute_kerProj_of_commute hB ((Commute.refl B).cfc_real (truncAbove lam)).symm

private lemma norm_mul_specProjLe_le {M : VonNeumannAlgebra H} {B : VNAElem M}
    (hB : 0 ≤ B) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖B * specProjLe B lam‖ ≤ lam := by
  have hB_sa : IsSelfAdjoint B := hB.isSelfAdjoint
  let p := specProjLe B lam
  have hp : IsStarProjection p := isStarProjection_specProjLe B lam
  have hcomm : Commute B p := commute_specProjLe hB_sa lam
  have hBp_eq : star p * B * p = B * p := by
    rw [hp.isSelfAdjoint.star_eq, ← hcomm.eq, mul_assoc, hp.isIdempotentElem.eq]
  have hBp_nn : 0 ≤ B * p := hBp_eq ▸ conj_nonneg_of_nonneg hB p
  let T : VNAElem M := cfc (truncAbove lam) B
  have hB_sub_eq : B - algebraMap ℝ (VNAElem M) lam = cfc (fun t : ℝ => t - lam) B := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => lam) B
      continuous_id.continuousOn continuous_const.continuousOn,
      cfc_id' ℝ B hB_sa, cfc_const lam B hB_sa]
  have hle_T : B - algebraMap ℝ (VNAElem M) lam ≤ T := by
    rw [hB_sub_eq]
    exact cfc_mono (f := fun t : ℝ => t - lam) (g := truncAbove lam)
      (hf := (continuous_id.sub continuous_const).continuousOn)
      (hg := (continuous_truncAbove lam).continuousOn)
      (fun t _ => le_max_left (t - lam) 0)
  have hconj := conj_le_of_le hle_T p
  have hTp : star p * T * p = 0 := by
    rw [mul_assoc, show p = kerProj T from rfl, mul_kerProj_self, mul_zero]
  rw [hTp] at hconj
  have hlhs : star p * (B - algebraMap ℝ (VNAElem M) lam) * p =
      B * p - (lam : ℝ) • p := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, hBp_eq]
    have hp1p : star p * ((lam : ℝ) • (1 : VNAElem M)) * p = (lam : ℝ) • p := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    rw [hp1p]
  rw [hlhs, sub_nonpos] at hconj
  have hp_le_one : p ≤ 1 := by
    have h1p : (1 : VNAElem M) * p = p := one_mul p
    exact proj_le_of_mul_eq_right hp (IsStarProjection.one _) h1p
  have hsmul_le : (lam : ℝ) • p ≤ (lam : ℝ) • (1 : VNAElem M) := by
    rw [← sub_nonneg, ← smul_sub]
    let s1 : VNAElem M := CFC.sqrt (1 - p)
    have hs1_sa : star s1 = s1 := (CFC.sqrt_nonneg (1 - p)).isSelfAdjoint.star_eq
    have hs1_sq : s1 * s1 = 1 - p := CFC.sqrt_mul_sqrt_self (1 - p) (sub_nonneg.mpr hp_le_one)
    let r : ℝ := Real.sqrt lam
    have hlam_r : r * r = lam := Real.mul_self_sqrt hlam
    have heq : lam • (1 - p) = star (r • s1) * (r • s1) := by
      rw [star_smul, star_trivial, hs1_sa, smul_mul_assoc, mul_smul_comm, smul_smul, hlam_r, hs1_sq]
    rw [heq]
    exact star_mul_self_nonneg _
  have hBp_le : B * p ≤ (lam : ℝ) • (1 : VNAElem M) := hconj.trans hsmul_le
  have hnorm_le := CStarAlgebra.norm_le_norm_of_le_of_nonneg hBp_le hBp_nn
  refine hnorm_le.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hlam]
  exact mul_le_of_le_one_right hlam (vna_norm_one_le M)

private lemma cfc_exp_real_smul_eq {M : VonNeumannAlgebra H} {B : VNAElem M}
    (hB : IsSelfAdjoint B) (θ : ℝ) :
    cfc (fun t : ℝ => Real.exp (θ * t)) B = NormedSpace.exp ((θ : ℂ) • B) := by
  have hsmul_eq : ((θ : ℂ) • B) = (θ : ℝ) • B := by simp
  rw [hsmul_eq]
  have hθB_sa : IsSelfAdjoint ((θ : ℝ) • B) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, hB.star_eq]
  rw [← CFC.real_exp_eq_normedSpace_exp hθB_sa]
  exact cfc_comp_const_mul θ Real.exp B Real.continuous_exp.continuousOn hB

private lemma exp_real_smul_one_eq {M : VonNeumannAlgebra H} (r : ℝ) :
    NormedSpace.exp ((r : ℂ) • (1 : VNAElem M)) = ((Real.exp r : ℝ) : ℂ) • (1 : VNAElem M) := by
  have halg : (r : ℂ) • (1 : VNAElem M) = algebraMap ℂ (VNAElem M) (r : ℂ) :=
    (Algebra.algebraMap_eq_smul_one (R := ℂ) (A := VNAElem M) (r : ℂ)).symm
  have hcont : Continuous (algebraMap ℂ (VNAElem M)) := by
    have heq : (algebraMap ℂ (VNAElem M) : ℂ → VNAElem M) = fun z => z • (1 : VNAElem M) :=
      funext fun z => Algebra.algebraMap_eq_smul_one (R := ℂ) (A := VNAElem M) z
    rw [heq]
    exact continuous_id.smul continuous_const
  rw [halg, ← NormedSpace.map_exp (algebraMap ℂ (VNAElem M)) hcont (r : ℂ),
    ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Algebra.algebraMap_eq_smul_one]

private lemma one_sub_specProjLe_le_exp {M : VonNeumannAlgebra H} {B : VNAElem M}
    (hB : IsSelfAdjoint B) (lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - specProjLe B lam ≤
      NormedSpace.exp ((θ : ℂ) • (B - ((lam : ℝ) : ℂ) • (1 : VNAElem M))) := by
  let p := specProjLe B lam
  have hp : IsStarProjection p := isStarProjection_specProjLe B lam
  let T : VNAElem M := cfc (truncAbove lam) B
  have hT_nn : 0 ≤ T := cfc_nonneg fun t _ => le_max_right _ _
  have hT_sa : IsSelfAdjoint T := hT_nn.isSelfAdjoint
  let fE : ℝ → ℝ := fun t => Real.exp (θ * (t - lam))
  have hfE_cont : Continuous fE :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  let E : VNAElem M := cfc fE B
  have hE_eq_exp : E = NormedSpace.exp ((θ : ℂ) • (B - ((lam : ℝ) : ℂ) • (1 : VNAElem M))) := by
    have hsub_sa : IsSelfAdjoint (B - ((lam : ℝ) : ℂ) • (1 : VNAElem M)) := by
      rw [IsSelfAdjoint, star_sub, star_smul, star_ofReal_complex, star_one, hB.star_eq]
    rw [← cfc_exp_real_smul_eq hsub_sa θ]
    have hB_sub : B - ((lam : ℝ) : ℂ) • (1 : VNAElem M) = cfc (fun t : ℝ => t - lam) B := by
      have halg : ((lam : ℝ) : ℂ) • (1 : VNAElem M) = algebraMap ℝ (VNAElem M) lam := by
        rw [Algebra.algebraMap_eq_smul_one]; simp
      rw [halg, cfc_sub (fun t : ℝ => t) (fun _ => lam) B
        continuous_id.continuousOn continuous_const.continuousOn,
        cfc_id' ℝ B hB, cfc_const lam B hB]
    conv_rhs => rw [hB_sub]
    exact cfc_comp' (fun u : ℝ => Real.exp (θ * u)) (fun t : ℝ => t - lam) B
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (continuous_id.sub continuous_const).continuousOn hB
  rw [← hE_eq_exp]
  have hE_nn : 0 ≤ E := cfc_nonneg fun t _ => Real.exp_nonneg _
  have hE_sa : IsSelfAdjoint E := hE_nn.isSelfAdjoint
  have hET_comm : Commute E T := by
    rw [Commute, SemiconjBy]
    dsimp [E, T]
    rw [← cfc_mul fE (truncAbove lam) B hfE_cont.continuousOn (continuous_truncAbove lam).continuousOn,
      ← cfc_mul (truncAbove lam) fE B (continuous_truncAbove lam).continuousOn hfE_cont.continuousOn]
    exact cfc_congr fun t _ => mul_comm _ _
  have hEp_comm : Commute E p := commute_kerProj_of_commute hE_sa hET_comm
  have hTET_nn : 0 ≤ T * (E - 1) * T := by
    have hE1 : E - 1 = cfc (fun t : ℝ => fE t - 1) B := by
      dsimp [E]
      rw [← cfc_const_one (R := ℝ) B hB,
        ← cfc_sub fE (fun _ => (1 : ℝ)) B hfE_cont.continuousOn continuous_const.continuousOn]
    rw [hE1]
    dsimp [T]
    have hcont1 : Continuous (fun t : ℝ => fE t - 1) := hfE_cont.sub continuous_const
    have hcontT : Continuous (truncAbove lam) := continuous_truncAbove lam
    rw [← cfc_mul (truncAbove lam) (fun t : ℝ => fE t - 1) B
      hcontT.continuousOn hcont1.continuousOn,
      ← cfc_mul (fun t : ℝ => truncAbove lam t * (fE t - 1)) (truncAbove lam) B
      (hcontT.mul hcont1).continuousOn hcontT.continuousOn]
    refine cfc_nonneg fun t _ => ?_
    by_cases htl : t ≤ lam
    · have h0 : truncAbove lam t = 0 := max_eq_right (by linarith only [htl])
      simp [h0]
    · have htl' : lam < t := lt_of_not_ge htl
      have htr_nn : 0 ≤ truncAbove lam t := le_max_right _ _
      have hexp1 : 0 ≤ fE t - 1 := by
        dsimp [fE]
        have harg : 0 ≤ θ * (t - lam) := mul_nonneg hθ (by linarith only [htl'])
        linarith only [Real.one_le_exp harg]
      exact mul_nonneg (mul_nonneg htr_nn hexp1) htr_nn
  let D : VNAElem M := star (1 - p) * (E - 1) * (1 - p)
  have hD_sa : IsSelfAdjoint D := by
    dsimp [D]
    simp only [IsSelfAdjoint, star_mul, star_star, star_sub, star_one, hE_sa.star_eq, mul_assoc]
  have hD_nn : 0 ≤ D := by
    refine nonneg_of_inner_re_nonneg hD_sa fun h => ?_
    let u : H := ((1 - p : VNAElem M) : H →L[ℂ] H) h
    have hu_mem : u ∈ closure (LinearMap.range (T : H →L[ℂ] H).toLinearMap : Set H) :=
      one_sub_kerProj_apply_mem_closure_range hT_sa h
    have hinner_D : ⟪h, (D : H →L[ℂ] H) h⟫_ℂ = ⟪u, ((E - 1 : VNAElem M) : H →L[ℂ] H) u⟫_ℂ := by
      dsimp [D, u]
      have hadj := ContinuousLinearMap.adjoint_inner_right ((1 - p : VNAElem M) : H →L[ℂ] H) h
        (((E - 1 : VNAElem M) : H →L[ℂ] H) (((1 - p : VNAElem M) : H →L[ℂ] H) h))
      rw [← ContinuousLinearMap.star_eq_adjoint] at hadj
      exact hadj
    rw [hinner_D]
    have hclosed : IsClosed {w : H | 0 ≤ (⟪w, ((E - 1 : VNAElem M) : H →L[ℂ] H) w⟫_ℂ).re} :=
      isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_id.inner
          (((E - 1 : VNAElem M) : H →L[ℂ] H).continuous)))
    refine closure_minimal ?_ hclosed hu_mem
    rintro _ ⟨v, rfl⟩
    change 0 ≤ (⟪(T : H →L[ℂ] H) v, ((E - 1 : VNAElem M) : H →L[ℂ] H) ((T : H →L[ℂ] H) v)⟫_ℂ).re
    let r : VNAElem M := CFC.sqrt (T * (E - 1) * T)
    have hr_sa : star r = r := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hr2 : star r * r = T * (E - 1) * T := by
      rw [hr_sa]; exact CFC.sqrt_mul_sqrt_self _ hTET_nn
    have hadjT : ⟪(T : H →L[ℂ] H) v, ((E - 1 : VNAElem M) : H →L[ℂ] H) ((T : H →L[ℂ] H) v)⟫_ℂ =
        ⟪v, ((T * (E - 1) * T : VNAElem M) : H →L[ℂ] H) v⟫_ℂ := by
      have hst : star (T : H →L[ℂ] H) = (T : H →L[ℂ] H) := congrArg Subtype.val hT_sa.star_eq
      have h1 := (ContinuousLinearMap.adjoint_inner_right (T : H →L[ℂ] H) v
        (((E - 1 : VNAElem M) : H →L[ℂ] H) ((T : H →L[ℂ] H) v))).symm
      rw [← ContinuousLinearMap.star_eq_adjoint, hst] at h1
      exact h1
    rw [hadjT, ← hr2]
    have hadjr : ⟪v, ((star r * r : VNAElem M) : H →L[ℂ] H) v⟫_ℂ =
        ⟪(r : H →L[ℂ] H) v, (r : H →L[ℂ] H) v⟫_ℂ := by
      have h1 := ContinuousLinearMap.adjoint_inner_right (r : H →L[ℂ] H) v ((r : H →L[ℂ] H) v)
      rw [← ContinuousLinearMap.star_eq_adjoint] at h1
      exact h1
    rw [hadjr]
    have hnsq : (⟪(r : H →L[ℂ] H) v, (r : H →L[ℂ] H) v⟫_ℂ).re = ‖(r : H →L[ℂ] H) v‖ ^ 2 := by
      simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) ((r : H →L[ℂ] H) v)).symm
    rw [hnsq]
    exact sq_nonneg _
  have hdecomp : E - (1 - p) = star p * E * p + D := by
    dsimp [D]
    rw [hp.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq]
    have hpEp : p * E * p = E * p := by
      rw [← hEp_comm.eq, mul_assoc, hp.isIdempotentElem.eq]
    have h1pE1p : (1 - p) * (E - 1) * (1 - p) = (E - 1) * (1 - p) := by
      have hcomm2 : Commute (E - 1) (1 - p) :=
        (Commute.one_right (E - 1)).sub_right (hEp_comm.sub_left (Commute.one_left p))
      rw [← hcomm2.eq, mul_assoc, hp.one_sub.isIdempotentElem.eq]
    rw [hpEp, h1pE1p]
    noncomm_ring
  rw [← sub_nonneg, hdecomp]
  exact add_nonneg (conj_nonneg_of_nonneg hE_nn p) hD_nn

private lemma tau_one_sub_specProjLe_le (V : TracialVNA H) {B : VNAElem V.M}
    (hB : IsSelfAdjoint B) (lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (V.τ (1 - specProjLe B lam)).re ≤
      Real.exp (-(θ * lam)) * (V.τ (NormedSpace.exp ((θ : ℂ) • B))).re := by
  have hle := tau_mono V (one_sub_specProjLe_le_exp hB lam hθ)
  have hexp_split : NormedSpace.exp ((θ : ℂ) • (B - ((lam : ℝ) : ℂ) • (1 : VNAElem V.M))) =
      ((Real.exp (-(θ * lam)) : ℝ) : ℂ) • NormedSpace.exp ((θ : ℂ) • B) := by
    have hrew : (θ : ℂ) • (B - ((lam : ℝ) : ℂ) • (1 : VNAElem V.M)) =
        (θ : ℂ) • B + ((-(θ * lam) : ℝ) : ℂ) • (1 : VNAElem V.M) := by
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2; push_cast; ring
    rw [hrew, NormedSpace.exp_add_of_commute
      (((Commute.one_right B).smul_left (θ : ℂ)).smul_right _),
      exp_real_smul_one_eq, mul_smul_comm, mul_one]
  rw [hexp_split, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hle
  exact hle

private lemma specProjLe_absOp_eq_meet {M : VonNeumannAlgebra H} {S : VNAElem M}
    (hS : IsSelfAdjoint S) {lam : ℝ} (hlam : 0 ≤ lam) :
    specProjLe (absOp S) lam =
      projMeetInVNA M (specProjLe S lam) (specProjLe (-S) lam) := by
  have habs_eq : absOp S = cfc (fun t : ℝ => |t|) S := by
    let A : VNAElem M := cfc (fun t : ℝ => |t|) S
    have hA_nn : 0 ≤ A := cfc_nonneg fun t _ => abs_nonneg t
    have hA_sq : A ^ 2 = star S * S := by
      rw [sq, hS.star_eq]
      dsimp [A]
      rw [← cfc_mul (fun t : ℝ => |t|) (fun t : ℝ => |t|) S
        continuous_abs.continuousOn continuous_abs.continuousOn]
      have hid2 : cfc (fun t : ℝ => |t| * |t|) S = cfc (fun t : ℝ => t * t) S :=
        cfc_congr fun t _ => abs_mul_abs_self t
      rw [hid2, cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) S
        continuous_id.continuousOn continuous_id.continuousOn,
        cfc_id' ℝ S hS]
    change CFC.sqrt (star S * S) = A
    rw [← hA_sq]
    exact CFC.sqrt_sq A hA_nn
  let T : VNAElem M := cfc (truncAbove lam) (absOp S)
  let Tp : VNAElem M := cfc (truncAbove lam) S
  let Tm : VNAElem M := cfc (truncAbove lam) (-S)
  have hTp_sa : IsSelfAdjoint Tp := (cfc_nonneg (a := S) fun t _ => le_max_right _ _).isSelfAdjoint
  have hT_eq : T = cfc (fun t : ℝ => truncAbove lam |t|) S := by
    dsimp [T]
    rw [habs_eq]
    exact (cfc_comp' (truncAbove lam) (fun t : ℝ => |t|) S
      (continuous_truncAbove lam).continuousOn continuous_abs.continuousOn hS).symm
  have hTm_eq : Tm = cfc (fun t : ℝ => truncAbove lam (-t)) S := by
    dsimp [Tm]
    have hnegS : -S = cfc (fun t : ℝ => -t) S := (cfc_neg_id (a := S) hS).symm
    conv_lhs => rw [hnegS]
    exact (cfc_comp' (truncAbove lam) (fun t : ℝ => -t) S
      (continuous_truncAbove lam).continuousOn continuous_neg.continuousOn hS).symm
  have hT_sum : T = Tp + Tm := by
    rw [hT_eq, hTm_eq]
    dsimp [Tp]
    rw [← cfc_add (a := S) (truncAbove lam) (fun t : ℝ => truncAbove lam (-t))
      (continuous_truncAbove lam).continuousOn
      ((continuous_truncAbove lam).comp continuous_neg).continuousOn]
    refine cfc_congr fun t _ => ?_
    dsimp [truncAbove]
    rcases le_total 0 t with ht | ht
    · have hm0 : max (-t - lam) 0 = 0 := max_eq_right (by linarith only [ht, hlam])
      rw [abs_of_nonneg ht, hm0, add_zero]
    · have hp0 : max (t - lam) 0 = 0 := max_eq_right (by linarith only [ht, hlam])
      rw [abs_of_nonpos ht, hp0, zero_add]
  have hTm_Tp : Tm * Tp = 0 := by
    rw [hTm_eq]
    dsimp [Tp]
    rw [← cfc_mul (fun t : ℝ => truncAbove lam (-t)) (truncAbove lam) S
      ((continuous_truncAbove lam).comp continuous_neg).continuousOn
      (continuous_truncAbove lam).continuousOn]
    have h0 : cfc (fun t : ℝ => truncAbove lam (-t) * truncAbove lam t) S =
        cfc (fun _ : ℝ => (0 : ℝ)) S := by
      refine cfc_congr fun t _ => ?_
      dsimp [truncAbove]
      rcases le_total 0 t with ht | ht
      · have hm0 : max (-t - lam) 0 = 0 := max_eq_right (by linarith only [ht, hlam])
        rw [hm0, zero_mul]
      · have hp0 : max (t - lam) 0 = 0 := max_eq_right (by linarith only [ht, hlam])
        rw [hp0, mul_zero]
    rw [h0, cfc_const 0 S hS, map_zero]
  have hTp_Tm : Tp * Tm = 0 := by
    rw [hTm_eq]
    dsimp [Tp]
    rw [← cfc_mul (truncAbove lam) (fun t : ℝ => truncAbove lam (-t)) S
      (continuous_truncAbove lam).continuousOn
      ((continuous_truncAbove lam).comp continuous_neg).continuousOn]
    have h0 : cfc (fun t : ℝ => truncAbove lam t * truncAbove lam (-t)) S =
        cfc (fun _ : ℝ => (0 : ℝ)) S := by
      refine cfc_congr fun t _ => ?_
      dsimp [truncAbove]
      rcases le_total 0 t with ht | ht
      · have hm0 : max (-t - lam) 0 = 0 := max_eq_right (by linarith only [ht, hlam])
        rw [hm0, mul_zero]
      · have hp0 : max (t - lam) 0 = 0 := max_eq_right (by linarith only [ht, hlam])
        rw [hp0, zero_mul]
    rw [h0, cfc_const 0 S hS, map_zero]
  have hker_inf : kerSubmodule T = kerSubmodule Tp ⊓ kerSubmodule Tm := by
    ext v
    simp only [Submodule.mem_inf, kerSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hTv
      have hTpT : ((Tp * T : VNAElem M) : H →L[ℂ] H) v = 0 := by
        change (Tp : H →L[ℂ] H) ((T : H →L[ℂ] H) v) = 0
        rw [hTv, map_zero]
      have hTp2_eq : Tp * T = Tp * Tp := by
        rw [hT_sum, mul_add, hTp_Tm, add_zero]
      rw [hTp2_eq] at hTpT
      have hinner0 : ⟪(Tp : H →L[ℂ] H) v, (Tp : H →L[ℂ] H) v⟫_ℂ = 0 := by
        have hst : star (Tp : H →L[ℂ] H) = (Tp : H →L[ℂ] H) :=
          congrArg Subtype.val hTp_sa.star_eq
        have hadj := ContinuousLinearMap.adjoint_inner_right (Tp : H →L[ℂ] H) v
          ((Tp : H →L[ℂ] H) v)
        rw [← ContinuousLinearMap.star_eq_adjoint, hst] at hadj
        rw [← hadj]
        change ⟪v, ((Tp * Tp : VNAElem M) : H →L[ℂ] H) v⟫_ℂ = 0
        rw [hTpT, inner_zero_right]
      have hTpv : (Tp : H →L[ℂ] H) v = 0 := inner_self_eq_zero.mp hinner0
      have hTmv : (Tm : H →L[ℂ] H) v = 0 := by
        have hsum_v : (T : H →L[ℂ] H) v = (Tp : H →L[ℂ] H) v + (Tm : H →L[ℂ] H) v :=
          congrArg (fun f : VNAElem M => (f : H →L[ℂ] H) v) hT_sum
        rw [hTv, hTpv, zero_add] at hsum_v
        exact hsum_v.symm
      exact ⟨hTpv, hTmv⟩
    · rintro ⟨hTpv, hTmv⟩
      have hsum_v : (T : H →L[ℂ] H) v = (Tp : H →L[ℂ] H) v + (Tm : H →L[ℂ] H) v :=
        congrArg (fun f : VNAElem M => (f : H →L[ℂ] H) v) hT_sum
      rw [hsum_v, hTpv, hTmv, add_zero]
  apply Subtype.ext
  apply starProjection_eq_of_range_eq
    (vna_isStarProjection_coe_iff.mp (isStarProjection_specProjLe (absOp S) lam))
    (vna_isStarProjection_coe_iff.mp (isStarProjection_projMeetInVNA M _ _))
  rw [range_projMeetInVNA_of_proj M (isStarProjection_specProjLe S lam)
    (isStarProjection_specProjLe (-S) lam)]
  change LinearMap.range (kerProj T : H →L[ℂ] H).toLinearMap =
    LinearMap.range (kerProj Tp : H →L[ℂ] H).toLinearMap ⊓
      LinearMap.range (kerProj Tm : H →L[ℂ] H).toLinearMap
  rw [range_kerProj, range_kerProj, range_kerProj, hker_inf]

/-! #### 4.2 Self-Adjoint Martingale Azuma–Hoeffding Bound -/

private lemma condExp_mono {V : TracialVNA H} {N : VonNeumannAlgebra H} {hN : N ≤ V.M}
    {E : VNAElem V.M →L[ℂ] VNAElem V.M} (hE : TracialCondExp V N hN E)
    {a b : VNAElem V.M} (hab : a ≤ b) : E a ≤ E b := by
  rw [← sub_nonneg, ← map_sub]
  let s : VNAElem V.M := CFC.sqrt (b - a)
  have hs_sa : star s = s := (CFC.sqrt_nonneg (b - a)).isSelfAdjoint.star_eq
  have hs2 : star s * s = b - a := by
    rw [hs_sa]; exact CFC.sqrt_mul_sqrt_self (b - a) (sub_nonneg.mpr hab)
  rw [← hs2]
  obtain ⟨y, hy⟩ := hE.pos_pres s
  rw [hy]
  exact star_mul_self_nonneg y

private lemma condExp_one {V : TracialVNA H} {N : VonNeumannAlgebra H} {hN : N ≤ V.M}
    {E : VNAElem V.M →L[ℂ] VNAElem V.M} (hE : TracialCondExp V N hN E) :
    E 1 = 1 := by
  let y : VNAElem V.M := E 1 - 1
  have hy_mem : (star y : H →L[ℂ] H) ∈ N :=
    star_mem (sub_mem (hE.mem_sub 1) N.one_mem)
  have htr : V.τ (star y * y) = 0 := by
    dsimp [y]
    rw [mul_sub, map_sub, hE.trace_eq (star y) hy_mem 1, sub_self]
  exact sub_eq_zero.mp (V.τ_faithful y htr)

private lemma condExp_star {V : TracialVNA H} {N : VonNeumannAlgebra H} {hN : N ≤ V.M}
    {E : VNAElem V.M →L[ℂ] VNAElem V.M} (hE : TracialCondExp V N hN E)
    (x : VNAElem V.M) : E (star x) = star (E x) := by
  let y : VNAElem V.M := E (star x) - star (E x)
  have hy_mem : (y : H →L[ℂ] H) ∈ N :=
    sub_mem (hE.mem_sub (star x)) (star_mem (hE.mem_sub x))
  have hsy_mem : (star y : H →L[ℂ] H) ∈ N := star_mem hy_mem
  have h1 : V.τ (star y * E (star x)) = V.τ (star y * star x) :=
    hE.trace_eq (star y) hsy_mem (star x)
  have h2 : V.τ (star y * star (E x)) = V.τ (star y * star x) := by
    calc
      V.τ (star y * star (E x)) = V.τ (star (E x * y)) := by rw [star_mul]
      _ = star (V.τ (E x * y)) := tau_star V _
      _ = star (V.τ (y * E x)) := by rw [V.τ_tracial]
      _ = star (V.τ (y * x)) := by rw [hE.trace_eq y hy_mem x]
      _ = V.τ (star (y * x)) := (tau_star V _).symm
      _ = V.τ (star x * star y) := by rw [star_mul]
      _ = V.τ (star y * star x) := V.τ_tracial _ _
  have htr : V.τ (star y * y) = 0 := by
    dsimp [y]
    rw [mul_sub, map_sub, h1, h2, sub_self]
  exact sub_eq_zero.mp (V.τ_faithful y htr)

private lemma hoeffding_scalar_ineq {r : ℝ} (hr : 0 < r) (θ x : ℝ) (hx : |x| ≤ r) :
    Real.exp (θ * x) ≤ Real.cosh (θ * r) +
      ((Real.exp (θ * r) - Real.exp (-(θ * r))) / (2 * r)) * x := by
  have hxr := abs_le.mp hx
  let α : ℝ := (x + r) / (2 * r)
  let β : ℝ := (r - x) / (2 * r)
  have hα : 0 ≤ α := div_nonneg (by linarith only [hxr.1]) (by positivity)
  have hβ : 0 ≤ β := div_nonneg (by linarith only [hxr.2]) (by positivity)
  have hαβ : α + β = 1 := by
    dsimp [α, β]; field_simp [ne_of_gt hr]; ring
  have hcomb : α * (θ * r) + β * (-(θ * r)) = θ * x := by
    dsimp [α, β]; field_simp [ne_of_gt hr]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (θ * r)) (Set.mem_univ (-(θ * r))) hα hβ hαβ
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  refine hconv.trans (le_of_eq ?_)
  rw [Real.cosh_eq]
  dsimp [α, β]
  field_simp [ne_of_gt hr]
  ring

private lemma condExp_exp_diff_le {V : TracialVNA H} {N : VonNeumannAlgebra H} {hN : N ≤ V.M}
    {E : VNAElem V.M →L[ℂ] VNAElem V.M} (hE : TracialCondExp V N hN E)
    {D : VNAElem V.M} (hD_sa : IsSelfAdjoint D) (hD_zero : E D = 0)
    {r : ℝ} (hr_nn : 0 ≤ r) (hD_norm : ‖D‖ ≤ r) (θ : ℝ) :
    E (NormedSpace.exp ((θ : ℂ) • D)) ≤
      ((Real.exp (θ ^ 2 * r ^ 2 / 2) : ℝ) : ℂ) • (1 : VNAElem V.M) := by
  rcases eq_or_lt_of_le hr_nn with rfl | hr_pos
  · have hD0 : D = 0 := norm_le_zero_iff.mp hD_norm
    rw [hD0, smul_zero, NormedSpace.exp_zero, condExp_one hE]
    have hexp0 : Real.exp (θ ^ 2 * 0 ^ 2 / 2) = 1 := by norm_num
    rw [hexp0, Complex.ofReal_one, one_smul]
  · rw [← cfc_exp_real_smul_eq hD_sa θ]
    let κ : ℝ := (Real.exp (θ * r) - Real.exp (-(θ * r))) / (2 * r)
    let g : ℝ → ℝ := fun x => Real.cosh (θ * r) + κ * x
    have hcfc_le : cfc (fun x : ℝ => Real.exp (θ * x)) D ≤ cfc g D := by
      refine cfc_mono fun x hx => ?_
      have hx_norm : |x| ≤ r := by
        have h1 : ‖x‖ ≤ ‖D‖ := spectrum.norm_le_norm_of_mem hx
        rw [Real.norm_eq_abs] at h1
        exact h1.trans hD_norm
      exact hoeffding_scalar_ineq hr_pos θ x hx_norm
    have hcfc_g : cfc g D =
        ((Real.cosh (θ * r) : ℝ) : ℂ) • (1 : VNAElem V.M) + ((κ : ℝ) : ℂ) • D := by
      dsimp [g]
      rw [cfc_add (a := D) (fun _ => Real.cosh (θ * r)) (fun x => κ * x)
        continuous_const.continuousOn (continuous_const.mul continuous_id).continuousOn,
        cfc_const (Real.cosh (θ * r)) D hD_sa,
        cfc_const_mul κ (fun x : ℝ => x) D continuous_id.continuousOn,
        cfc_id' ℝ D hD_sa, Algebra.algebraMap_eq_smul_one]
    rw [hcfc_g] at hcfc_le
    have hE_le := condExp_mono hE hcfc_le
    rw [map_add, map_smul, map_smul, condExp_one hE, hD_zero, smul_zero, add_zero] at hE_le
    refine hE_le.trans ?_
    have hcosh_le : Real.cosh (θ * r) ≤ Real.exp (θ ^ 2 * r ^ 2 / 2) := by
      have h1 := Real.cosh_le_exp_half_sq (θ * r)
      have h2 : (θ * r) ^ 2 / 2 = θ ^ 2 * r ^ 2 / 2 := by ring
      rwa [h2] at h1
    rw [← sub_nonneg]
    have hsub_eq : ((Real.exp (θ ^ 2 * r ^ 2 / 2) : ℝ) : ℂ) • (1 : VNAElem V.M) -
        ((Real.cosh (θ * r) : ℝ) : ℂ) • (1 : VNAElem V.M) =
        star (((Real.sqrt (Real.exp (θ ^ 2 * r ^ 2 / 2) - Real.cosh (θ * r)) : ℝ) : ℂ) •
          (1 : VNAElem V.M)) *
        (((Real.sqrt (Real.exp (θ ^ 2 * r ^ 2 / 2) - Real.cosh (θ * r)) : ℝ) : ℂ) •
          (1 : VNAElem V.M)) := by
      rw [star_smul, star_ofReal_complex, star_one, smul_mul_assoc, mul_smul_comm, mul_one,
        smul_smul, ← sub_smul]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith only [hcosh_le]),
        Complex.ofReal_sub]
    rw [hsub_eq]
    exact star_mul_self_nonneg _

private lemma tau_mul_le_of_nonneg_of_le_smul_one (V : TracialVNA H)
    {Y Z : VNAElem V.M} (hY : 0 ≤ Y) {γ : ℝ}
    (hZ : Z ≤ ((γ : ℝ) : ℂ) • (1 : VNAElem V.M)) :
    (V.τ (Y * Z)).re ≤ γ * (V.τ Y).re := by
  let s : VNAElem V.M := CFC.sqrt Y
  have hs_sa : star s = s := (CFC.sqrt_nonneg Y).isSelfAdjoint.star_eq
  have hs2 : s * s = Y := CFC.sqrt_mul_sqrt_self Y hY
  have hconj := conj_le_of_le hZ s
  have hrhs : star s * (((γ : ℝ) : ℂ) • (1 : VNAElem V.M)) * s = ((γ : ℝ) : ℂ) • Y := by
    rw [hs_sa, mul_smul_comm, smul_mul_assoc, mul_one, hs2]
  rw [hrhs] at hconj
  have htau := tau_mono V hconj
  have hlhs_tr : V.τ (star s * Z * s) = V.τ (Y * Z) := by
    rw [hs_sa, V.τ_tracial (s * Z) s, ← mul_assoc, hs2]
  rw [hlhs_tr, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at htau
  exact htau

private lemma azuma_selfAdjoint (V : TracialVNA H) {J : ℕ}
    (N : Fin (J + 1) → VonNeumannAlgebra H)
    (hN_le : ∀ j : Fin (J + 1), N j ≤ V.M)
    (hN_mono : Monotone N)
    (E : Fin (J + 1) → (VNAElem V.M →L[ℂ] VNAElem V.M))
    (hE : ∀ j : Fin (J + 1), TracialCondExp V (N j) (hN_le j) (E j))
    (d : Fin J → VNAElem V.M) (c : Fin J → ℝ)
    (hd_sa : ∀ j : Fin J, IsSelfAdjoint (d j))
    (hd_mem : ∀ j : Fin J, (d j : H →L[ℂ] H) ∈ N j.succ)
    (hd_zero : ∀ j : Fin J, E j.castSucc (d j) = 0)
    (hc_nonneg : ∀ j : Fin J, 0 ≤ c j)
    (hd_bound : ∀ j : Fin J, ‖d j‖ ≤ c j)
    (hσ : 0 < ∑ j : Fin J, (c j) ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    (V.τ (1 - specProjLe (absOp (∑ j : Fin J, d j)) lam)).re ≤
      2 * Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin J, (c j) ^ 2)) := by
  let partM : ℕ → VNAElem V.M := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < k), d j
  let partVar : ℕ → ℝ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < k), (c j) ^ 2
  have hpartM_sa : ∀ k : ℕ, IsSelfAdjoint (partM k) := by
    intro k
    dsimp [partM]
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun j _ => (hd_sa j).star_eq
  have hpartM_mem : ∀ (k : ℕ) (hk : k ≤ J),
      (partM k : H →L[ℂ] H) ∈ N ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    dsimp [partM]
    have hcoe : ((∑ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < k), d j : VNAElem V.M) :
        H →L[ℂ] H) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < k), (d j : H →L[ℂ] H) :=
      map_sum V.M.toStarSubalgebra.subtype _ _
    rw [hcoe]
    refine sum_mem fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hle_idx : j.succ ≤ ⟨k, Nat.lt_succ_of_le hk⟩ := hj
    exact hN_mono hle_idx (hd_mem j)
  have hmgf : ∀ (θ : ℝ) (k : ℕ), k ≤ J →
      (V.τ (NormedSpace.exp ((θ : ℂ) • partM k))).re ≤ Real.exp (θ ^ 2 * partVar k / 2) := by
    intro θ k
    induction k with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun j : Fin J => j.1 < 0) = ∅ := by
        ext j; simp
      have hM0 : partM 0 = 0 := by dsimp [partM]; rw [hemp]; simp
      have hV0 : partVar 0 = 0 := by dsimp [partVar]; rw [hemp]; simp
      rw [hM0, hV0, smul_zero, NormedSpace.exp_zero, V.τ_one]
      norm_num
    | succ m ih =>
      intro hm_le
      have hm_lt : m < J := hm_le
      let j₀ : Fin J := ⟨m, hm_lt⟩
      have hfilt_eq : Finset.univ.filter (fun j : Fin J => j.1 < m + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin J => j.1 < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
        omega
      have hj₀_notMem : j₀ ∉ Finset.univ.filter (fun j : Fin J => j.1 < m) := by
        simp [j₀]
      have hM_succ : partM (m + 1) = partM m + d j₀ := by
        dsimp [partM]
        rw [hfilt_eq, Finset.sum_insert hj₀_notMem, add_comm]
      have hV_succ : partVar (m + 1) = partVar m + (c j₀) ^ 2 := by
        dsimp [partVar]
        rw [hfilt_eq, Finset.sum_insert hj₀_notMem, add_comm]
      have hθM_sa : IsSelfAdjoint ((θ : ℂ) • partM m) := by
        rw [IsSelfAdjoint, star_smul, star_ofReal_complex, (hpartM_sa m).star_eq]
      have hθd_sa : IsSelfAdjoint ((θ : ℂ) • d j₀) := by
        rw [IsSelfAdjoint, star_smul, star_ofReal_complex, (hd_sa j₀).star_eq]
      have hgt := tracial_golden_thompson V hθM_sa hθd_sa
      rw [← smul_add, ← hM_succ] at hgt
      let Y_m : VNAElem V.M := NormedSpace.exp ((θ : ℂ) • partM m)
      have hYm_nn : 0 ≤ Y_m := hθM_sa.exp_nonneg
      have hYm_mem : (Y_m : H →L[ℂ] H) ∈ N j₀.castSucc := by
        let X_N : VNAElem (N j₀.castSucc) :=
          ⟨((θ : ℂ) • partM m).1,
            Subalgebra.smul_mem (N j₀.castSucc).toStarSubalgebra.toSubalgebra
              (hpartM_mem m (le_of_lt hm_lt)) (θ : ℂ)⟩
        let ι : VNAElem (N j₀.castSucc) →+* VNAElem V.M :=
          { toFun := fun w => ⟨w.1, hN_le j₀.castSucc w.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hι_cont : Continuous ι :=
          (AddMonoidHomClass.isometry_of_norm ι (fun _ => rfl)).continuous
        have hYm_eq : Y_m = ι (NormedSpace.exp X_N) :=
          (NormedSpace.map_exp ι hι_cont X_N).symm
        rw [hYm_eq]
        exact (NormedSpace.exp X_N).2
      have htr_eq := (hE j₀.castSucc).trace_eq Y_m hYm_mem (NormedSpace.exp ((θ : ℂ) • d j₀))
      have hstep_E := condExp_exp_diff_le (hE j₀.castSucc) (hd_sa j₀) (hd_zero j₀)
        (hc_nonneg j₀) (hd_bound j₀) θ
      have hmul_le := tau_mul_le_of_nonneg_of_le_smul_one V hYm_nn hstep_E
      rw [htr_eq] at hmul_le
      have hYm_re_nn : 0 ≤ (V.τ Y_m).re := (tau_nonneg_of_nonneg V hYm_nn).1
      calc
        (V.τ (NormedSpace.exp ((θ : ℂ) • partM (m + 1)))).re ≤
            (V.τ (Y_m * NormedSpace.exp ((θ : ℂ) • d j₀))).re := hgt
        _ ≤ Real.exp (θ ^ 2 * (c j₀) ^ 2 / 2) * (V.τ Y_m).re := hmul_le
        _ ≤ Real.exp (θ ^ 2 * (c j₀) ^ 2 / 2) * Real.exp (θ ^ 2 * partVar m / 2) :=
          mul_le_mul_of_nonneg_left (ih (le_of_lt hm_lt)) (Real.exp_nonneg _)
        _ = Real.exp (θ ^ 2 * partVar (m + 1) / 2) := by
          rw [← Real.exp_add, hV_succ]; congr 1; ring
  have hfilt_J : Finset.univ.filter (fun j : Fin J => j.1 < J) = Finset.univ := by
    ext j; simp
  let S : VNAElem V.M := ∑ j : Fin J, d j
  let σ2 : ℝ := ∑ j : Fin J, (c j) ^ 2
  have hMJ : partM J = S := by dsimp [partM, S]; rw [hfilt_J]
  have hVJ : partVar J = σ2 := by dsimp [partVar, σ2]; rw [hfilt_J]
  have hS_sa : IsSelfAdjoint S := hMJ ▸ hpartM_sa J
  have hmgf_S : ∀ θ : ℝ,
      (V.τ (NormedSpace.exp ((θ : ℂ) • S))).re ≤ Real.exp (θ ^ 2 * σ2 / 2) := by
    intro θ
    have h := hmgf θ J (le_refl J)
    rwa [hMJ, hVJ] at h
  let θ₀ : ℝ := lam / σ2
  have hθ₀_nn : 0 ≤ θ₀ := div_nonneg (le_of_lt hlam) (le_of_lt hσ)
  have hmeet := specProjLe_absOp_eq_meet hS_sa (le_of_lt hlam)
  rw [hmeet]
  have hkap := lemma_2_3_a_binary V (specProjLe S lam) (specProjLe (-S) lam)
    (isStarProjection_specProjLe S lam) (isStarProjection_specProjLe (-S) lam)
  have hmark_pos := tau_one_sub_specProjLe_le V hS_sa lam hθ₀_nn
  have hmark_neg := tau_one_sub_specProjLe_le V hS_sa.neg lam hθ₀_nn
  have hexp_neg_smul : ((θ₀ : ℂ) • (-S)) = ((-θ₀ : ℝ) : ℂ) • S := by
    rw [smul_neg, Complex.ofReal_neg, neg_smul]
  rw [hexp_neg_smul] at hmark_neg
  have h1 : (V.τ (1 - specProjLe S lam)).re ≤
      Real.exp (-(θ₀ * lam)) * Real.exp (θ₀ ^ 2 * σ2 / 2) :=
    hmark_pos.trans (mul_le_mul_of_nonneg_left (hmgf_S θ₀) (Real.exp_nonneg _))
  have h2 : (V.τ (1 - specProjLe (-S) lam)).re ≤
      Real.exp (-(θ₀ * lam)) * Real.exp ((-θ₀) ^ 2 * σ2 / 2) :=
    hmark_neg.trans (mul_le_mul_of_nonneg_left (hmgf_S (-θ₀)) (Real.exp_nonneg _))
  have hexp_opt : Real.exp (-(θ₀ * lam)) * Real.exp (θ₀ ^ 2 * σ2 / 2) =
      Real.exp (-(lam ^ 2) / (2 * σ2)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [θ₀]
    field_simp [ne_of_gt hσ]
    ring
  have hneg_sq : (-θ₀) ^ 2 = θ₀ ^ 2 := neg_sq θ₀
  rw [hneg_sq] at h2
  rw [hexp_opt] at h1 h2
  linarith only [hkap, h1, h2]

/-! #### 4.3 The `2 × 2` Hermitian Dilation on `WithLp 2 (H × H)` -/

private abbrev H₂ (H : Type*) := WithLp 2 (H × H)

private noncomputable def fst₂ : H₂ H →L[ℂ] H := WithLp.fstL 2 ℂ H H
private noncomputable def snd₂ : H₂ H →L[ℂ] H := WithLp.sndL 2 ℂ H H

private noncomputable def inl₂ : H →L[ℂ] H₂ H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H H)

private noncomputable def inr₂ : H →L[ℂ] H₂ H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H H)

omit [CompleteSpace H] in
@[simp]
private lemma inl₂_fst (x : H) : (inl₂ x).fst = x := rfl
omit [CompleteSpace H] in
@[simp]
private lemma inl₂_snd (x : H) : (inl₂ x).snd = 0 := rfl
omit [CompleteSpace H] in
@[simp]
private lemma inr₂_fst (x : H) : (inr₂ x).fst = 0 := rfl
omit [CompleteSpace H] in
@[simp]
private lemma inr₂_snd (x : H) : (inr₂ x).snd = x := rfl
omit [CompleteSpace H] in
@[simp]
private lemma fst₂_apply (u : H₂ H) : fst₂ u = u.fst := rfl
omit [CompleteSpace H] in
@[simp]
private lemma snd₂_apply (u : H₂ H) : snd₂ u = u.snd := rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma H₂_ext {u v : H₂ H} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  apply WithLp.ofLp_injective
  exact Prod.ext h1 h2

private noncomputable def blockOp (a b c d : H →L[ℂ] H) : H₂ H →L[ℂ] H₂ H :=
  inl₂.comp (a.comp fst₂) + inl₂.comp (b.comp snd₂) +
    inr₂.comp (c.comp fst₂) + inr₂.comp (d.comp snd₂)

omit [CompleteSpace H] in
@[simp]
private lemma blockOp_fst (a b c d : H →L[ℂ] H) (u : H₂ H) :
    (blockOp a b c d u).fst = a u.fst + b u.snd := by
  simp [blockOp, WithLp.add_fst]

omit [CompleteSpace H] in
@[simp]
private lemma blockOp_snd (a b c d : H →L[ℂ] H) (u : H₂ H) :
    (blockOp a b c d u).snd = c u.fst + d u.snd := by
  simp [blockOp, WithLp.add_snd]

private noncomputable def entry₁₁ (T : H₂ H →L[ℂ] H₂ H) : H →L[ℂ] H := fst₂.comp (T.comp inl₂)
private noncomputable def entry₁₂ (T : H₂ H →L[ℂ] H₂ H) : H →L[ℂ] H := fst₂.comp (T.comp inr₂)
private noncomputable def entry₂₁ (T : H₂ H →L[ℂ] H₂ H) : H →L[ℂ] H := snd₂.comp (T.comp inl₂)
private noncomputable def entry₂₂ (T : H₂ H →L[ℂ] H₂ H) : H →L[ℂ] H := snd₂.comp (T.comp inr₂)

omit [CompleteSpace H] in
@[simp]
private lemma entry₁₁_blockOp (a b c d : H →L[ℂ] H) : entry₁₁ (blockOp a b c d) = a := by
  ext x; simp [entry₁₁]
omit [CompleteSpace H] in
@[simp]
private lemma entry₁₂_blockOp (a b c d : H →L[ℂ] H) : entry₁₂ (blockOp a b c d) = b := by
  ext x; simp [entry₁₂]
omit [CompleteSpace H] in
@[simp]
private lemma entry₂₁_blockOp (a b c d : H →L[ℂ] H) : entry₂₁ (blockOp a b c d) = c := by
  ext x; simp [entry₂₁]
omit [CompleteSpace H] in
@[simp]
private lemma entry₂₂_blockOp (a b c d : H →L[ℂ] H) : entry₂₂ (blockOp a b c d) = d := by
  ext x; simp [entry₂₂]

omit [CompleteSpace H] in
private lemma blockOp_entries (T : H₂ H →L[ℂ] H₂ H) :
    blockOp (entry₁₁ T) (entry₁₂ T) (entry₂₁ T) (entry₂₂ T) = T := by
  ext u
  have hu : u = inl₂ u.fst + inr₂ u.snd := by
    apply H₂_ext <;> simp [WithLp.add_fst, WithLp.add_snd]
  apply H₂_ext
  · simp only [blockOp_fst, entry₁₁, entry₁₂, ContinuousLinearMap.comp_apply, fst₂_apply]
    conv_rhs => rw [hu]
    rw [map_add, WithLp.add_fst]
  · simp only [blockOp_snd, entry₂₁, entry₂₂, ContinuousLinearMap.comp_apply, snd₂_apply]
    conv_rhs => rw [hu]
    rw [map_add, WithLp.add_snd]

omit [CompleteSpace H] in
private lemma blockOp_one : blockOp (1 : H →L[ℂ] H) 0 0 1 = 1 := by
  ext u; apply H₂_ext <;> simp

omit [CompleteSpace H] in
private lemma blockOp_zero : blockOp (0 : H →L[ℂ] H) 0 0 0 = 0 := by
  ext u; apply H₂_ext <;> simp

omit [CompleteSpace H] in
private lemma blockOp_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : H →L[ℂ] H) :
    blockOp (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) =
      blockOp a₁ b₁ c₁ d₁ + blockOp a₂ b₂ c₂ d₂ := by
  ext u; apply H₂_ext <;> simp [WithLp.add_fst, WithLp.add_snd] <;> abel

omit [CompleteSpace H] in
private lemma blockOp_smul (z : ℂ) (a b c d : H →L[ℂ] H) :
    blockOp (z • a) (z • b) (z • c) (z • d) = z • blockOp a b c d := by
  ext u; apply H₂_ext <;> simp [WithLp.smul_fst, WithLp.smul_snd, smul_add]

omit [CompleteSpace H] in
private lemma blockOp_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : H →L[ℂ] H) :
    blockOp a₁ b₁ c₁ d₁ * blockOp a₂ b₂ c₂ d₂ =
      blockOp (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext u
  apply H₂_ext
  · change (blockOp a₁ b₁ c₁ d₁ (blockOp a₂ b₂ c₂ d₂ u)).fst = _
    simp only [blockOp_fst, blockOp_snd, map_add, add_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    abel
  · change (blockOp a₁ b₁ c₁ d₁ (blockOp a₂ b₂ c₂ d₂ u)).snd = _
    simp only [blockOp_fst, blockOp_snd, map_add, add_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    abel

private lemma blockOp_star (a b c d : H →L[ℂ] H) :
    star (blockOp a b c d) = blockOp (star a) (star c) (star b) (star d) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro w
  have hadj : ⟪w, (star (blockOp a b c d)) u⟫_ℂ = ⟪blockOp a b c d w, u⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right (blockOp a b c d) w u
  rw [hadj]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_fst, blockOp_snd,
    inner_add_left, inner_add_right]
  have ha : ⟪a w.fst, u.fst⟫_ℂ = ⟪w.fst, (star a) u.fst⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right a w.fst u.fst).symm
  have hb : ⟪b w.snd, u.fst⟫_ℂ = ⟪w.snd, (star b) u.fst⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right b w.snd u.fst).symm
  have hc : ⟪c w.fst, u.snd⟫_ℂ = ⟪w.fst, (star c) u.snd⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right c w.fst u.snd).symm
  have hd : ⟪d w.snd, u.snd⟫_ℂ = ⟪w.snd, (star d) u.snd⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right d w.snd u.snd).symm
  rw [ha, hb, hc, hd]
  ring

private lemma star_entry₁₁ (T : H₂ H →L[ℂ] H₂ H) : entry₁₁ (star T) = star (entry₁₁ T) := by
  conv_lhs => rw [← blockOp_entries T, blockOp_star, entry₁₁_blockOp]
private lemma star_entry₁₂ (T : H₂ H →L[ℂ] H₂ H) : entry₁₂ (star T) = star (entry₂₁ T) := by
  conv_lhs => rw [← blockOp_entries T, blockOp_star, entry₁₂_blockOp]
private lemma star_entry₂₁ (T : H₂ H →L[ℂ] H₂ H) : entry₂₁ (star T) = star (entry₁₂ T) := by
  conv_lhs => rw [← blockOp_entries T, blockOp_star, entry₂₁_blockOp]
private lemma star_entry₂₂ (T : H₂ H →L[ℂ] H₂ H) : entry₂₂ (star T) = star (entry₂₂ T) := by
  conv_lhs => rw [← blockOp_entries T, blockOp_star, entry₂₂_blockOp]

private noncomputable def mat2VNA (S : VonNeumannAlgebra H) : VonNeumannAlgebra (H₂ H) where
  carrier := {T : H₂ H →L[ℂ] H₂ H |
    entry₁₁ T ∈ S ∧ entry₁₂ T ∈ S ∧ entry₂₁ T ∈ S ∧ entry₂₂ T ∈ S}
  mul_mem' := by
    intro X Y hX hY
    change entry₁₁ (X * Y) ∈ S ∧ entry₁₂ (X * Y) ∈ S ∧ entry₂₁ (X * Y) ∈ S ∧ entry₂₂ (X * Y) ∈ S
    rw [← blockOp_entries X, ← blockOp_entries Y, blockOp_mul]
    simp only [entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    refine ⟨add_mem (mul_mem hX.1 hY.1) (mul_mem hX.2.1 hY.2.2.1),
      add_mem (mul_mem hX.1 hY.2.1) (mul_mem hX.2.1 hY.2.2.2),
      add_mem (mul_mem hX.2.2.1 hY.1) (mul_mem hX.2.2.2 hY.2.2.1),
      add_mem (mul_mem hX.2.2.1 hY.2.1) (mul_mem hX.2.2.2 hY.2.2.2)⟩
  one_mem' := by
    change entry₁₁ (1 : H₂ H →L[ℂ] H₂ H) ∈ S ∧ entry₁₂ (1 : H₂ H →L[ℂ] H₂ H) ∈ S ∧
      entry₂₁ (1 : H₂ H →L[ℂ] H₂ H) ∈ S ∧ entry₂₂ (1 : H₂ H →L[ℂ] H₂ H) ∈ S
    rw [← blockOp_one]
    simp only [entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    exact ⟨S.one_mem, S.zero_mem, S.zero_mem, S.one_mem⟩
  add_mem' := by
    intro X Y hX hY
    exact ⟨add_mem hX.1 hY.1, add_mem hX.2.1 hY.2.1,
      add_mem hX.2.2.1 hY.2.2.1, add_mem hX.2.2.2 hY.2.2.2⟩
  zero_mem' := by
    change entry₁₁ (0 : H₂ H →L[ℂ] H₂ H) ∈ S ∧ entry₁₂ (0 : H₂ H →L[ℂ] H₂ H) ∈ S ∧
      entry₂₁ (0 : H₂ H →L[ℂ] H₂ H) ∈ S ∧ entry₂₂ (0 : H₂ H →L[ℂ] H₂ H) ∈ S
    rw [← blockOp_zero]
    simp only [entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    exact ⟨S.zero_mem, S.zero_mem, S.zero_mem, S.zero_mem⟩
  algebraMap_mem' := by
    intro z
    change entry₁₁ (algebraMap ℂ (H₂ H →L[ℂ] H₂ H) z) ∈ S ∧
      entry₁₂ (algebraMap ℂ (H₂ H →L[ℂ] H₂ H) z) ∈ S ∧
      entry₂₁ (algebraMap ℂ (H₂ H →L[ℂ] H₂ H) z) ∈ S ∧
      entry₂₂ (algebraMap ℂ (H₂ H →L[ℂ] H₂ H) z) ∈ S
    have halg : algebraMap ℂ (H₂ H →L[ℂ] H₂ H) z =
        blockOp (algebraMap ℂ (H →L[ℂ] H) z) 0 0 (algebraMap ℂ (H →L[ℂ] H) z) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← blockOp_one,
        ← blockOp_smul, smul_zero]
    rw [halg]
    simp only [entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    exact ⟨S.toStarSubalgebra.algebraMap_mem z, S.zero_mem, S.zero_mem,
      S.toStarSubalgebra.algebraMap_mem z⟩
  star_mem' := by
    intro X hX
    change entry₁₁ (star X) ∈ S ∧ entry₁₂ (star X) ∈ S ∧ entry₂₁ (star X) ∈ S ∧ entry₂₂ (star X) ∈ S
    rw [star_entry₁₁, star_entry₁₂, star_entry₂₁, star_entry₂₂]
    exact ⟨star_mem hX.1, star_mem hX.2.2.1, star_mem hX.2.1, star_mem hX.2.2.2⟩
  centralizer_centralizer' := by
    apply Set.Subset.antisymm _ Set.subset_centralizer_centralizer
    intro X hX
    have hdiag_mem : ∀ z ∈ Set.centralizer (S : Set (H →L[ℂ] H)),
        blockOp z 0 0 z ∈ Set.centralizer
          {T : H₂ H →L[ℂ] H₂ H |
            entry₁₁ T ∈ S ∧ entry₁₂ T ∈ S ∧ entry₂₁ T ∈ S ∧ entry₂₂ T ∈ S} := by
      intro z hz T hT
      rw [← blockOp_entries T, blockOp_mul, blockOp_mul]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      rw [hz _ hT.1, hz _ hT.2.1, hz _ hT.2.2.1, hz _ hT.2.2.2]
    have hentry_mem : ∀ (f : (H₂ H →L[ℂ] H₂ H) → (H →L[ℂ] H)),
        (∀ z : H →L[ℂ] H, f (blockOp z 0 0 z * X) = z * f X ∧
          f (X * blockOp z 0 0 z) = f X * z) → f X ∈ S := by
      intro f hf
      change f X ∈ (S : Set (H →L[ℂ] H))
      rw [← S.centralizer_centralizer]
      intro z hz
      have hcomm := hX (blockOp z 0 0 z) (hdiag_mem z hz)
      have h1 := (hf z).1
      have h2 := (hf z).2
      rw [hcomm] at h1
      exact h1.symm.trans h2
    refine ⟨hentry_mem entry₁₁ ?_, hentry_mem entry₁₂ ?_,
      hentry_mem entry₂₁ ?_, hentry_mem entry₂₂ ?_⟩
    all_goals
      intro z
      have hX_eq : X = blockOp (entry₁₁ X) (entry₁₂ X) (entry₂₁ X) (entry₂₂ X) :=
        (blockOp_entries X).symm
      constructor
      · conv_lhs => rw [hX_eq]
        simp only [blockOp_mul, zero_mul, add_zero, zero_add,
          entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
      · conv_lhs => rw [hX_eq]
        simp only [blockOp_mul, mul_zero, add_zero, zero_add,
          entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]

private lemma mat2VNA_mono {S₁ S₂ : VonNeumannAlgebra H} (h : S₁ ≤ S₂) :
    mat2VNA S₁ ≤ mat2VNA S₂ := by
  intro T hT
  exact ⟨h hT.1, h hT.2.1, h hT.2.2.1, h hT.2.2.2⟩

private noncomputable def blockVNA {S : VonNeumannAlgebra H} (a b c d : VNAElem S) :
    VNAElem (mat2VNA S) :=
  ⟨blockOp a.1 b.1 c.1 d.1, by
    change entry₁₁ _ ∈ S ∧ entry₁₂ _ ∈ S ∧ entry₂₁ _ ∈ S ∧ entry₂₂ _ ∈ S
    simp only [entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    exact ⟨a.2, b.2, c.2, d.2⟩⟩

omit [CompleteSpace H] in
private lemma norm_fst₂_le : ‖(fst₂ : H₂ H →L[ℂ] H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, fst₂_apply]
  have hsq : ‖u.fst‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith only [sq_nonneg ‖u.snd‖]
  nlinarith only [hsq, norm_nonneg u.fst, norm_nonneg u]

omit [CompleteSpace H] in
private lemma norm_snd₂_le : ‖(snd₂ : H₂ H →L[ℂ] H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, snd₂_apply]
  have hsq : ‖u.snd‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith only [sq_nonneg ‖u.fst‖]
  nlinarith only [hsq, norm_nonneg u.snd, norm_nonneg u]

omit [CompleteSpace H] in
private lemma norm_inl₂_le : ‖(inl₂ : H →L[ℂ] H₂ H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖inl₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, inl₂_fst, inl₂_snd, norm_zero]
    ring
  nlinarith only [hsq, norm_nonneg (inl₂ x), norm_nonneg x]

omit [CompleteSpace H] in
private lemma norm_inr₂_le : ‖(inr₂ : H →L[ℂ] H₂ H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖inr₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, inr₂_fst, inr₂_snd, norm_zero]
    ring
  nlinarith only [hsq, norm_nonneg (inr₂ x), norm_nonneg x]

private noncomputable def entry₁₁CLM (S : VonNeumannAlgebra H) :
    VNAElem (mat2VNA S) →L[ℂ] VNAElem S :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨entry₁₁ T.1, T.2.1⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    1
    (fun T => by
      change ‖fst₂.comp (T.1.comp inl₂)‖ ≤ 1 * ‖T.1‖
      calc
        ‖fst₂.comp (T.1.comp inl₂)‖ ≤ ‖(fst₂ : H₂ H →L[ℂ] H)‖ * ‖T.1.comp inl₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T.1‖ * ‖(inl₂ : H →L[ℂ] H₂ H)‖) :=
          mul_le_mul norm_fst₂_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T.1‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left norm_inl₂_le (norm_nonneg _))
            zero_le_one
        _ = 1 * ‖T.1‖ := by ring)

private noncomputable def entry₁₂CLM (S : VonNeumannAlgebra H) :
    VNAElem (mat2VNA S) →L[ℂ] VNAElem S :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨entry₁₂ T.1, T.2.2.1⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    1
    (fun T => by
      change ‖fst₂.comp (T.1.comp inr₂)‖ ≤ 1 * ‖T.1‖
      calc
        ‖fst₂.comp (T.1.comp inr₂)‖ ≤ ‖(fst₂ : H₂ H →L[ℂ] H)‖ * ‖T.1.comp inr₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T.1‖ * ‖(inr₂ : H →L[ℂ] H₂ H)‖) :=
          mul_le_mul norm_fst₂_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T.1‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left norm_inr₂_le (norm_nonneg _))
            zero_le_one
        _ = 1 * ‖T.1‖ := by ring)

private noncomputable def entry₂₁CLM (S : VonNeumannAlgebra H) :
    VNAElem (mat2VNA S) →L[ℂ] VNAElem S :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨entry₂₁ T.1, T.2.2.2.1⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    1
    (fun T => by
      change ‖snd₂.comp (T.1.comp inl₂)‖ ≤ 1 * ‖T.1‖
      calc
        ‖snd₂.comp (T.1.comp inl₂)‖ ≤ ‖(snd₂ : H₂ H →L[ℂ] H)‖ * ‖T.1.comp inl₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T.1‖ * ‖(inl₂ : H →L[ℂ] H₂ H)‖) :=
          mul_le_mul norm_snd₂_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T.1‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left norm_inl₂_le (norm_nonneg _))
            zero_le_one
        _ = 1 * ‖T.1‖ := by ring)

private noncomputable def entry₂₂CLM (S : VonNeumannAlgebra H) :
    VNAElem (mat2VNA S) →L[ℂ] VNAElem S :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨entry₂₂ T.1, T.2.2.2.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    1
    (fun T => by
      change ‖snd₂.comp (T.1.comp inr₂)‖ ≤ 1 * ‖T.1‖
      calc
        ‖snd₂.comp (T.1.comp inr₂)‖ ≤ ‖(snd₂ : H₂ H →L[ℂ] H)‖ * ‖T.1.comp inr₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T.1‖ * ‖(inr₂ : H →L[ℂ] H₂ H)‖) :=
          mul_le_mul norm_snd₂_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T.1‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left norm_inr₂_le (norm_nonneg _))
            zero_le_one
        _ = 1 * ‖T.1‖ := by ring)

@[simp]
private lemma entry₁₁CLM_blockVNA {S : VonNeumannAlgebra H} (a b c d : VNAElem S) :
    entry₁₁CLM S (blockVNA a b c d) = a :=
  Subtype.ext (entry₁₁_blockOp a.1 b.1 c.1 d.1)

@[simp]
private lemma entry₁₂CLM_blockVNA {S : VonNeumannAlgebra H} (a b c d : VNAElem S) :
    entry₁₂CLM S (blockVNA a b c d) = b :=
  Subtype.ext (entry₁₂_blockOp a.1 b.1 c.1 d.1)

@[simp]
private lemma entry₂₁CLM_blockVNA {S : VonNeumannAlgebra H} (a b c d : VNAElem S) :
    entry₂₁CLM S (blockVNA a b c d) = c :=
  Subtype.ext (entry₂₁_blockOp a.1 b.1 c.1 d.1)

@[simp]
private lemma entry₂₂CLM_blockVNA {S : VonNeumannAlgebra H} (a b c d : VNAElem S) :
    entry₂₂CLM S (blockVNA a b c d) = d :=
  Subtype.ext (entry₂₂_blockOp a.1 b.1 c.1 d.1)

private noncomputable def blockPosCLM (S : VonNeumannAlgebra H)
    (i : H →L[ℂ] H₂ H) (p : H₂ H →L[ℂ] H)
    (hi : ‖i‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (hmem : ∀ a : VNAElem S, i.comp (a.1.comp p) ∈ mat2VNA S) :
    VNAElem S →L[ℂ] VNAElem (mat2VNA S) :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨i.comp (a.1.comp p), hmem a⟩
      map_add' := fun a b => Subtype.ext <| by
        ext u; simp [ContinuousLinearMap.comp_apply]
      map_smul' := fun c a => Subtype.ext <| by
        ext u; simp [ContinuousLinearMap.comp_apply] }
    1
    (fun a => by
      change ‖i.comp (a.1.comp p)‖ ≤ 1 * ‖a.1‖
      calc
        ‖i.comp (a.1.comp p)‖ ≤ ‖i‖ * ‖a.1.comp p‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖a.1‖ * ‖p‖) :=
          mul_le_mul hi (ContinuousLinearMap.opNorm_comp_le a.1 p)
            (norm_nonneg (a.1.comp p)) zero_le_one
        _ ≤ 1 * (‖a.1‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) zero_le_one
        _ = 1 * ‖a.1‖ := by ring)

private noncomputable def block₁₁CLM (S : VonNeumannAlgebra H) :
    VNAElem S →L[ℂ] VNAElem (mat2VNA S) :=
  blockPosCLM S inl₂ fst₂ norm_inl₂_le norm_fst₂_le fun a => by
    have heq : inl₂.comp (a.1.comp fst₂) = blockOp a.1 0 0 0 := by
      ext u; apply H₂_ext <;> simp
    rw [heq]
    exact (blockVNA a 0 0 0).2

private noncomputable def block₁₂CLM (S : VonNeumannAlgebra H) :
    VNAElem S →L[ℂ] VNAElem (mat2VNA S) :=
  blockPosCLM S inl₂ snd₂ norm_inl₂_le norm_snd₂_le fun a => by
    have heq : inl₂.comp (a.1.comp snd₂) = blockOp 0 a.1 0 0 := by
      ext u; apply H₂_ext <;> simp
    rw [heq]
    exact (blockVNA 0 a 0 0).2

private noncomputable def block₂₁CLM (S : VonNeumannAlgebra H) :
    VNAElem S →L[ℂ] VNAElem (mat2VNA S) :=
  blockPosCLM S inr₂ fst₂ norm_inr₂_le norm_fst₂_le fun a => by
    have heq : inr₂.comp (a.1.comp fst₂) = blockOp 0 0 a.1 0 := by
      ext u; apply H₂_ext <;> simp
    rw [heq]
    exact (blockVNA 0 0 a 0).2

private noncomputable def block₂₂CLM (S : VonNeumannAlgebra H) :
    VNAElem S →L[ℂ] VNAElem (mat2VNA S) :=
  blockPosCLM S inr₂ snd₂ norm_inr₂_le norm_snd₂_le fun a => by
    have heq : inr₂.comp (a.1.comp snd₂) = blockOp 0 0 0 a.1 := by
      ext u; apply H₂_ext <;> simp
    rw [heq]
    exact (blockVNA 0 0 0 a).2

private lemma blockVNA_eq_sum_CLM {S : VonNeumannAlgebra H} (a b c d : VNAElem S) :
    blockVNA a b c d =
      block₁₁CLM S a + block₁₂CLM S b + block₂₁CLM S c + block₂₂CLM S d := by
  apply Subtype.ext
  rfl

private lemma blockVNA_entries {S : VonNeumannAlgebra H} (T : VNAElem (mat2VNA S)) :
    blockVNA (entry₁₁CLM S T) (entry₁₂CLM S T) (entry₂₁CLM S T) (entry₂₂CLM S T) = T := by
  apply Subtype.ext
  exact blockOp_entries T.1

private noncomputable def mat2Tau (V : TracialVNA H) : VNAElem (mat2VNA V.M) →L[ℂ] ℂ :=
  (2⁻¹ : ℂ) • (V.τ.comp (entry₁₁CLM V.M) + V.τ.comp (entry₂₂CLM V.M))

@[reducible]
private noncomputable def mat2TracialVNA (V : TracialVNA H) : TracialVNA (H₂ H) where
  M := mat2VNA V.M
  τ := mat2Tau V
  τ_one := by
    change (2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M 1) + V.τ (entry₂₂CLM V.M 1)) = 1
    have h11 : entry₁₁CLM V.M 1 = 1 := by
      apply Subtype.ext
      change entry₁₁ (1 : H₂ H →L[ℂ] H₂ H) = 1
      rw [← blockOp_one, entry₁₁_blockOp]
    have h22 : entry₂₂CLM V.M 1 = 1 := by
      apply Subtype.ext
      change entry₂₂ (1 : H₂ H →L[ℂ] H₂ H) = 1
      rw [← blockOp_one, entry₂₂_blockOp]
    rw [h11, h22, V.τ_one]
    norm_num
  τ_pos := by
    intro T
    let a := entry₁₁CLM V.M T
    let b := entry₁₂CLM V.M T
    let c := entry₂₁CLM V.M T
    let d := entry₂₂CLM V.M T
    have hT_eq : T = blockVNA a b c d := (blockVNA_entries T).symm
    have hsq : star T * T =
        blockVNA (star a * a + star c * c) (star a * b + star c * d)
          (star b * a + star d * c) (star b * b + star d * d) := by
      rw [hT_eq]
      apply Subtype.ext
      change star (blockOp a.1 b.1 c.1 d.1) * blockOp a.1 b.1 c.1 d.1 = _
      rw [blockOp_star, blockOp_mul]
      rfl
    have he11 : entry₁₁CLM V.M (star T * T) = star a * a + star c * c := by
      rw [hsq, entry₁₁CLM_blockVNA]
    have he22 : entry₂₂CLM V.M (star T * T) = star b * b + star d * d := by
      rw [hsq, entry₂₂CLM_blockVNA]
    change 0 ≤ ((2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (star T * T)) +
        V.τ (entry₂₂CLM V.M (star T * T)))).re ∧
      ((2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (star T * T)) +
        V.τ (entry₂₂CLM V.M (star T * T)))).im = 0
    rw [he11, he22, map_add, map_add]
    have hpa := V.τ_pos a
    have hpb := V.τ_pos b
    have hpc := V.τ_pos c
    have hpd := V.τ_pos d
    have hhalf_re : (2⁻¹ : ℂ).re = 1 / 2 := by norm_num
    have hhalf_im : (2⁻¹ : ℂ).im = 0 := by norm_num
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      hhalf_re, hhalf_im, hpa.2, hpb.2, hpc.2, hpd.2, zero_mul, mul_zero, add_zero, sub_zero]
    exact ⟨by linarith only [hpa.1, hpb.1, hpc.1, hpd.1], trivial⟩
  τ_faithful := by
    intro T h0
    let a := entry₁₁CLM V.M T
    let b := entry₁₂CLM V.M T
    let c := entry₂₁CLM V.M T
    let d := entry₂₂CLM V.M T
    have hT_eq : T = blockVNA a b c d := (blockVNA_entries T).symm
    have hsq : star T * T =
        blockVNA (star a * a + star c * c) (star a * b + star c * d)
          (star b * a + star d * c) (star b * b + star d * d) := by
      rw [hT_eq]
      apply Subtype.ext
      change star (blockOp a.1 b.1 c.1 d.1) * blockOp a.1 b.1 c.1 d.1 = _
      rw [blockOp_star, blockOp_mul]
      rfl
    have he11 : entry₁₁CLM V.M (star T * T) = star a * a + star c * c := by
      rw [hsq, entry₁₁CLM_blockVNA]
    have he22 : entry₂₂CLM V.M (star T * T) = star b * b + star d * d := by
      rw [hsq, entry₂₂CLM_blockVNA]
    change (2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (star T * T)) +
      V.τ (entry₂₂CLM V.M (star T * T))) = 0 at h0
    rw [he11, he22, map_add, map_add] at h0
    have hre0 := congrArg Complex.re h0
    have hpa := V.τ_pos a
    have hpb := V.τ_pos b
    have hpc := V.τ_pos c
    have hpd := V.τ_pos d
    have hhalf_re : (2⁻¹ : ℂ).re = 1 / 2 := by norm_num
    have hhalf_im : (2⁻¹ : ℂ).im = 0 := by norm_num
    simp only [Complex.mul_re, Complex.add_re, Complex.zero_re,
      hhalf_re, hhalf_im, zero_mul, sub_zero] at hre0
    have ha0 : V.τ (star a * a) = 0 := by
      apply Complex.ext
      · rw [Complex.zero_re]; linarith only [hre0, hpa.1, hpb.1, hpc.1, hpd.1]
      · exact hpa.2
    have hb0 : V.τ (star b * b) = 0 := by
      apply Complex.ext
      · rw [Complex.zero_re]; linarith only [hre0, hpa.1, hpb.1, hpc.1, hpd.1]
      · exact hpb.2
    have hc0 : V.τ (star c * c) = 0 := by
      apply Complex.ext
      · rw [Complex.zero_re]; linarith only [hre0, hpa.1, hpb.1, hpc.1, hpd.1]
      · exact hpc.2
    have hd0 : V.τ (star d * d) = 0 := by
      apply Complex.ext
      · rw [Complex.zero_re]; linarith only [hre0, hpa.1, hpb.1, hpc.1, hpd.1]
      · exact hpd.2
    rw [hT_eq, V.τ_faithful a ha0, V.τ_faithful b hb0, V.τ_faithful c hc0, V.τ_faithful d hd0]
    apply Subtype.ext
    exact blockOp_zero
  τ_tracial := by
    intro X Y
    let x11 := entry₁₁CLM V.M X; let x12 := entry₁₂CLM V.M X
    let x21 := entry₂₁CLM V.M X; let x22 := entry₂₂CLM V.M X
    let y11 := entry₁₁CLM V.M Y; let y12 := entry₁₂CLM V.M Y
    let y21 := entry₂₁CLM V.M Y; let y22 := entry₂₂CLM V.M Y
    have hXY : X * Y =
        blockVNA (x11 * y11 + x12 * y21) (x11 * y12 + x12 * y22)
          (x21 * y11 + x22 * y21) (x21 * y12 + x22 * y22) := by
      conv_lhs => rw [← blockVNA_entries X, ← blockVNA_entries Y]
      apply Subtype.ext
      exact blockOp_mul _ _ _ _ _ _ _ _
    have hYX : Y * X =
        blockVNA (y11 * x11 + y12 * x21) (y11 * x12 + y12 * x22)
          (y21 * x11 + y22 * x21) (y21 * x12 + y22 * x22) := by
      conv_lhs => rw [← blockVNA_entries Y, ← blockVNA_entries X]
      apply Subtype.ext
      exact blockOp_mul _ _ _ _ _ _ _ _
    change (2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (X * Y)) + V.τ (entry₂₂CLM V.M (X * Y))) =
      (2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (Y * X)) + V.τ (entry₂₂CLM V.M (Y * X)))
    have he1 : entry₁₁CLM V.M (X * Y) = x11 * y11 + x12 * y21 := by
      rw [hXY, entry₁₁CLM_blockVNA]
    have he2 : entry₂₂CLM V.M (X * Y) = x21 * y12 + x22 * y22 := by
      rw [hXY, entry₂₂CLM_blockVNA]
    have hf1 : entry₁₁CLM V.M (Y * X) = y11 * x11 + y12 * x21 := by
      rw [hYX, entry₁₁CLM_blockVNA]
    have hf2 : entry₂₂CLM V.M (Y * X) = y21 * x12 + y22 * x22 := by
      rw [hYX, entry₂₂CLM_blockVNA]
    rw [he1, he2, hf1, hf2, map_add, map_add, map_add, map_add,
      V.τ_tracial x11 y11, V.τ_tracial x12 y21, V.τ_tracial x21 y12, V.τ_tracial x22 y22]
    ring

private noncomputable def mat2CondExp {S : VonNeumannAlgebra H}
    (E : VNAElem S →L[ℂ] VNAElem S) :
    VNAElem (mat2VNA S) →L[ℂ] VNAElem (mat2VNA S) :=
  (block₁₁CLM S).comp (E.comp (entry₁₁CLM S)) +
    (block₁₂CLM S).comp (E.comp (entry₁₂CLM S)) +
    (block₂₁CLM S).comp (E.comp (entry₂₁CLM S)) +
    (block₂₂CLM S).comp (E.comp (entry₂₂CLM S))

private lemma mat2CondExp_blockVNA {S : VonNeumannAlgebra H}
    (E : VNAElem S →L[ℂ] VNAElem S) (a b c d : VNAElem S) :
    mat2CondExp E (blockVNA a b c d) = blockVNA (E a) (E b) (E c) (E d) := by
  rw [blockVNA_eq_sum_CLM (E a) (E b) (E c) (E d)]
  dsimp [mat2CondExp]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    entry₁₁CLM_blockVNA, entry₁₂CLM_blockVNA, entry₂₁CLM_blockVNA, entry₂₂CLM_blockVNA]

private lemma mat2CondExp_isTracialCondExp {V : TracialVNA H} {N : VonNeumannAlgebra H}
    {hN : N ≤ V.M} {E : VNAElem V.M →L[ℂ] VNAElem V.M} (hE : TracialCondExp V N hN E) :
    TracialCondExp (mat2TracialVNA V) (mat2VNA N) (mat2VNA_mono hN) (mat2CondExp E) := by
  let V₂ := mat2TracialVNA V
  have hmem_sub : ∀ X : VNAElem (mat2VNA V.M),
      (mat2CondExp E X : H₂ H →L[ℂ] H₂ H) ∈ mat2VNA N := by
    intro X
    have hEX : mat2CondExp E X =
        blockVNA (E (entry₁₁CLM V.M X)) (E (entry₁₂CLM V.M X))
          (E (entry₂₁CLM V.M X)) (E (entry₂₂CLM V.M X)) := by
      conv_lhs => rw [← blockVNA_entries X, mat2CondExp_blockVNA]
    rw [hEX]
    change entry₁₁ _ ∈ N ∧ entry₁₂ _ ∈ N ∧ entry₂₁ _ ∈ N ∧ entry₂₂ _ ∈ N
    simp only [blockVNA, entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    exact ⟨hE.mem_sub _, hE.mem_sub _, hE.mem_sub _, hE.mem_sub _⟩
  have htrace_eq : ∀ Y : VNAElem (mat2VNA V.M), (Y : H₂ H →L[ℂ] H₂ H) ∈ mat2VNA N →
      ∀ X : VNAElem (mat2VNA V.M), V₂.τ (Y * mat2CondExp E X) = V₂.τ (Y * X) := by
    intro Y hY X
    let y11 := entry₁₁CLM V.M Y; let y12 := entry₁₂CLM V.M Y
    let y21 := entry₂₁CLM V.M Y; let y22 := entry₂₂CLM V.M Y
    let x11 := entry₁₁CLM V.M X; let x12 := entry₁₂CLM V.M X
    let x21 := entry₂₁CLM V.M X; let x22 := entry₂₂CLM V.M X
    have hY_eq : Y = blockVNA y11 y12 y21 y22 := (blockVNA_entries Y).symm
    have hX_eq : X = blockVNA x11 x12 x21 x22 := (blockVNA_entries X).symm
    have hEX : mat2CondExp E X = blockVNA (E x11) (E x12) (E x21) (E x22) := by
      conv_lhs => rw [hX_eq, mat2CondExp_blockVNA]
    have hYEX : Y * mat2CondExp E X =
        blockVNA (y11 * E x11 + y12 * E x21) (y11 * E x12 + y12 * E x22)
          (y21 * E x11 + y22 * E x21) (y21 * E x12 + y22 * E x22) := by
      rw [hEX]; conv_lhs => rw [hY_eq]
      apply Subtype.ext; exact blockOp_mul _ _ _ _ _ _ _ _
    have hYX : Y * X =
        blockVNA (y11 * x11 + y12 * x21) (y11 * x12 + y12 * x22)
          (y21 * x11 + y22 * x21) (y21 * x12 + y22 * x22) := by
      conv_lhs => rw [hY_eq, hX_eq]
      apply Subtype.ext; exact blockOp_mul _ _ _ _ _ _ _ _
    change (2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (Y * mat2CondExp E X)) +
        V.τ (entry₂₂CLM V.M (Y * mat2CondExp E X))) =
      (2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (Y * X)) + V.τ (entry₂₂CLM V.M (Y * X)))
    have he1 : entry₁₁CLM V.M (Y * mat2CondExp E X) = y11 * E x11 + y12 * E x21 := by
      rw [hYEX, entry₁₁CLM_blockVNA]
    have he2 : entry₂₂CLM V.M (Y * mat2CondExp E X) = y21 * E x12 + y22 * E x22 := by
      rw [hYEX, entry₂₂CLM_blockVNA]
    have hf1 : entry₁₁CLM V.M (Y * X) = y11 * x11 + y12 * x21 := by
      rw [hYX, entry₁₁CLM_blockVNA]
    have hf2 : entry₂₂CLM V.M (Y * X) = y21 * x12 + y22 * x22 := by
      rw [hYX, entry₂₂CLM_blockVNA]
    rw [he1, he2, hf1, hf2, map_add, map_add, map_add, map_add,
      hE.trace_eq y11 hY.1 x11, hE.trace_eq y12 hY.2.1 x21,
      hE.trace_eq y21 hY.2.2.1 x12, hE.trace_eq y22 hY.2.2.2 x22]
  refine ⟨hmem_sub, htrace_eq, ?_⟩
  intro X
  let Q : VNAElem (mat2VNA V.M) := mat2CondExp E (star X * X)
  have hE2_star : ∀ Z : VNAElem (mat2VNA V.M),
      mat2CondExp E (star Z) = star (mat2CondExp E Z) := by
    intro Z
    let a := entry₁₁CLM V.M Z; let b := entry₁₂CLM V.M Z
    let c := entry₂₁CLM V.M Z; let d := entry₂₂CLM V.M Z
    have hZ_eq : Z = blockVNA a b c d := (blockVNA_entries Z).symm
    have hsZ_eq : star Z = blockVNA (star a) (star c) (star b) (star d) := by
      rw [hZ_eq]; apply Subtype.ext; exact blockOp_star _ _ _ _
    rw [hsZ_eq, hZ_eq, mat2CondExp_blockVNA, mat2CondExp_blockVNA,
      condExp_star hE, condExp_star hE, condExp_star hE, condExp_star hE]
    apply Subtype.ext
    exact (blockOp_star _ _ _ _).symm
  have hQ_sa : IsSelfAdjoint Q := by
    change star (mat2CondExp E (star X * X)) = mat2CondExp E (star X * X)
    rw [← hE2_star, star_mul, star_star]
  let ι₂ : VNAElem (mat2VNA N) →⋆ₐ[ℂ] VNAElem (mat2VNA V.M) :=
    { toFun := fun W => ⟨W.1, mat2VNA_mono hN W.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let Q_N : VNAElem (mat2VNA N) := ⟨Q.1, hmem_sub (star X * X)⟩
  have hιQ : ι₂ Q_N = Q := rfl
  have hQN_sa : IsSelfAdjoint Q_N := by
    apply Subtype.ext
    change star Q.1 = Q.1
    exact congrArg Subtype.val hQ_sa.star_eq
  let R_N : VNAElem (mat2VNA N) := Q_N⁻
  let s_N : VNAElem (mat2VNA N) := CFC.sqrt R_N
  have hRN_nn : 0 ≤ R_N := CFC.negPart_nonneg Q_N
  have hRN_sa : IsSelfAdjoint R_N := hRN_nn.isSelfAdjoint
  have hsN_sa : IsSelfAdjoint s_N := (CFC.sqrt_nonneg R_N).isSelfAdjoint
  have hsN_sq : s_N * s_N = R_N := CFC.sqrt_mul_sqrt_self R_N hRN_nn
  have hRQR_N : R_N * Q_N * R_N = -(star (s_N * R_N) * (s_N * R_N)) := by
    have hdecomp : Q_N⁺ - R_N = Q_N := CFC.posPart_sub_negPart Q_N hQN_sa
    have hpn : Q_N⁺ * R_N = 0 := CFC.posPart_mul_negPart Q_N
    have hQR : Q_N * R_N = -(R_N * R_N) := by
      calc Q_N * R_N = (Q_N⁺ - R_N) * R_N := by rw [hdecomp]
        _ = Q_N⁺ * R_N - R_N * R_N := sub_mul _ _ _
        _ = -(R_N * R_N) := by rw [hpn, zero_sub]
    calc
      R_N * Q_N * R_N = R_N * (Q_N * R_N) := by rw [mul_assoc]
      _ = -(R_N * (R_N * R_N)) := by rw [hQR, mul_neg]
      _ = -(R_N * ((s_N * s_N) * R_N)) := by conv_lhs => enter [1, 2, 1]; rw [← hsN_sq]
      _ = -((R_N * s_N) * (s_N * R_N)) := by simp only [mul_assoc]
      _ = -(star (s_N * R_N) * (s_N * R_N)) := by
        rw [star_mul, hRN_sa.star_eq, hsN_sa.star_eq]
  let R : VNAElem (mat2VNA V.M) := ι₂ R_N
  let s : VNAElem (mat2VNA V.M) := ι₂ s_N
  have hR_sa : star R = R := congrArg ι₂ hRN_sa.star_eq
  have hRQR : R * Q * R = -(star (s * R) * (s * R)) := by
    change ι₂ (R_N * Q_N * R_N) = _
    rw [hRQR_N, map_neg, map_mul, map_star, map_mul]
  have hRR_mem : ((R * R : VNAElem (mat2VNA V.M)) : H₂ H →L[ℂ] H₂ H) ∈ mat2VNA N := (R_N * R_N).2
  have htr_nonneg : 0 ≤ (V₂.τ (R * Q * R)).re := by
    have htr1 : V₂.τ (R * Q * R) = V₂.τ ((R * R) * Q) := by
      rw [V₂.τ_tracial (R * Q) R, ← mul_assoc]
    rw [htr1, htrace_eq (R * R) hRR_mem (star X * X)]
    have htr2 : V₂.τ ((R * R) * (star X * X)) = V₂.τ (star (X * R) * (X * R)) := by
      rw [mul_assoc R R (star X * X), V₂.τ_tracial R (R * (star X * X)),
        star_mul, hR_sa]
      simp only [mul_assoc]
    rw [htr2]
    exact (V₂.τ_pos (X * R)).1
  have htr_nonpos : (V₂.τ (R * Q * R)).re = -(V₂.τ (star (s * R) * (s * R))).re := by
    rw [hRQR, map_neg, Complex.neg_re]
  have hsR_pos := V₂.τ_pos (s * R)
  have hsR_tr0 : V₂.τ (star (s * R) * (s * R)) = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]; linarith only [htr_nonneg, htr_nonpos, hsR_pos.1]
    · exact hsR_pos.2
  have hsR_zero : s * R = 0 := V₂.τ_faithful (s * R) hsR_tr0
  have hRR_zero : R * R = 0 := by
    have hs2 : s * s = R := congrArg ι₂ hsN_sq
    calc R * R = (s * s) * R := by conv_lhs => enter [1]; rw [← hs2]
      _ = s * (s * R) := mul_assoc _ _ _
      _ = 0 := by rw [hsR_zero, mul_zero]
  have hR_zero : R = 0 := by
    have hn : ‖star R * R‖ = ‖R‖ * ‖R‖ := CStarRing.norm_star_mul_self
    rw [hR_sa, hRR_zero, norm_zero] at hn
    have hn0 : ‖R‖ = 0 := by nlinarith only [hn, norm_nonneg R]
    exact norm_eq_zero.mp hn0
  have hRN_zero : R_N = 0 := by
    apply Subtype.ext
    change R.1 = 0
    exact congrArg Subtype.val hR_zero
  let y_N : VNAElem (mat2VNA N) := CFC.sqrt (Q_N⁺)
  have hyN_sa : star y_N = y_N := (CFC.sqrt_nonneg (Q_N⁺)).isSelfAdjoint.star_eq
  have hyN_sq : star y_N * y_N = Q_N := by
    rw [hyN_sa, CFC.sqrt_mul_sqrt_self _ (CFC.posPart_nonneg Q_N)]
    have hdecomp := CFC.posPart_sub_negPart Q_N hQN_sa
    change Q_N⁺ - R_N = Q_N at hdecomp
    rw [hRN_zero, sub_zero] at hdecomp
    exact hdecomp
  refine ⟨ι₂ y_N, ?_⟩
  change Q = star (ι₂ y_N) * ι₂ y_N
  rw [← hιQ, ← hyN_sq, map_mul, map_star]

private noncomputable def diagStarAlgHom (S : VonNeumannAlgebra H) :
    VNAElem S × VNAElem S →⋆ₐ[ℂ] VNAElem (mat2VNA S) where
  toFun := fun p => blockVNA p.1 0 0 p.2
  map_one' := Subtype.ext blockOp_one
  map_mul' := fun p q => by
    apply Subtype.ext
    change blockOp (p.1.1 * q.1.1) 0 0 (p.2.1 * q.2.1) =
      blockOp p.1.1 0 0 p.2.1 * blockOp q.1.1 0 0 q.2.1
    rw [blockOp_mul]
    simp
  map_zero' := Subtype.ext blockOp_zero
  map_add' := fun p q => by
    apply Subtype.ext
    change blockOp (p.1.1 + q.1.1) 0 0 (p.2.1 + q.2.1) =
      blockOp p.1.1 0 0 p.2.1 + blockOp q.1.1 0 0 q.2.1
    rw [← blockOp_add, add_zero]
  commutes' := fun z => by
    apply Subtype.ext
    change blockOp (algebraMap ℂ (H →L[ℂ] H) z) 0 0 (algebraMap ℂ (H →L[ℂ] H) z) =
      algebraMap ℂ (H₂ H →L[ℂ] H₂ H) z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← blockOp_one,
      ← blockOp_smul, smul_zero]
  map_star' := fun p => by
    apply Subtype.ext
    change blockOp (star p.1.1) 0 0 (star p.2.1) = star (blockOp p.1.1 0 0 p.2.1)
    rw [blockOp_star, star_zero]

private lemma continuous_diagStarAlgHom (S : VonNeumannAlgebra H) :
    Continuous (diagStarAlgHom S) := by
  have heq : (diagStarAlgHom S : VNAElem S × VNAElem S → VNAElem (mat2VNA S)) =
      fun p => block₁₁CLM S p.1 + block₂₂CLM S p.2 := by
    ext p : 1
    change blockVNA p.1 0 0 p.2 = _
    rw [blockVNA_eq_sum_CLM, map_zero, map_zero, add_zero, add_zero]
  rw [heq]
  exact ((block₁₁CLM S).continuous.comp continuous_fst).add
    ((block₂₂CLM S).continuous.comp continuous_snd)

/-! #### 4.4 Proof of `lemma_2_3_c` -/

/-- **Lemma 2.3(c):** Dimension-free tracial noncommutative Azuma–Hoeffding inequality. -/
theorem lemma_2_3_c (V : FiniteVNA H) {J : ℕ}
    (N : Fin (J + 1) → VonNeumannAlgebra H)
    (hN_le : ∀ j : Fin (J + 1), N j ≤ V.M)
    (hN_mono : Monotone N)
    (E : Fin (J + 1) → (VNAElem V.M →L[ℂ] VNAElem V.M))
    (hE : ∀ j : Fin (J + 1), IsTauCondExp V (N j) (hN_le j) (E j))
    (d : Fin J → VNAElem V.M) (c : Fin J → ℝ)
    (hd_mem : ∀ j : Fin J, (d j : H →L[ℂ] H) ∈ N j.succ)
    (hd_zero : ∀ j : Fin J, E j.castSucc (d j) = 0)
    (hc_nonneg : ∀ j : Fin J, 0 ≤ c j)
    (hd_bound : ∀ j : Fin J, ‖d j‖ ≤ c j)
    (hσ : 0 < ∑ j : Fin J, (c j) ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ p : VNAElem V.M, IsStarProjection p ∧
      (V.τ (1 - p)).re ≤ 4 * Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin J, (c j) ^ 2)) ∧
      ‖(∑ j : Fin J, d j) * p‖ ≤ lam ∧
      ‖p * (∑ j : Fin J, d j)‖ ≤ lam := by
  let Vₜ := V.toTracialVNA
  let V₂ := mat2TracialVNA Vₜ
  let N₂ : Fin (J + 1) → VonNeumannAlgebra (H₂ H) := fun j => mat2VNA (N j)
  have hN₂_le : ∀ j : Fin (J + 1), N₂ j ≤ mat2VNA V.M := fun j => mat2VNA_mono (hN_le j)
  have hN₂_mono : Monotone N₂ := fun _ _ hij => mat2VNA_mono (hN_mono hij)
  let E₂ : Fin (J + 1) → (VNAElem (mat2VNA V.M) →L[ℂ] VNAElem (mat2VNA V.M)) :=
    fun j => mat2CondExp (E j)
  have hEₜ : ∀ j : Fin (J + 1), TracialCondExp Vₜ (N j) (hN_le j) (E j) :=
    fun j => ⟨(hE j).mem_sub, (hE j).trace_eq, (hE j).pos_pres⟩
  have hE₂ : ∀ j : Fin (J + 1), TracialCondExp V₂ (N₂ j) (hN₂_le j) (E₂ j) :=
    fun j => mat2CondExp_isTracialCondExp (hEₜ j)
  let d₂ : Fin J → VNAElem (mat2VNA V.M) := fun j => blockVNA 0 (d j) (star (d j)) 0
  have hd₂_sa : ∀ j : Fin J, IsSelfAdjoint (d₂ j) := by
    intro j
    apply Subtype.ext
    change star (blockOp 0 (d j).1 (star (d j).1) 0) = blockOp 0 (d j).1 (star (d j).1) 0
    rw [blockOp_star, star_zero, star_star]
  have hd₂_mem : ∀ j : Fin J, (d₂ j : H₂ H →L[ℂ] H₂ H) ∈ N₂ j.succ := by
    intro j
    change entry₁₁ _ ∈ N j.succ ∧ entry₁₂ _ ∈ N j.succ ∧
      entry₂₁ _ ∈ N j.succ ∧ entry₂₂ _ ∈ N j.succ
    simp only [d₂, blockVNA, entry₁₁_blockOp, entry₁₂_blockOp, entry₂₁_blockOp, entry₂₂_blockOp]
    exact ⟨(N j.succ).zero_mem, hd_mem j, star_mem (hd_mem j), (N j.succ).zero_mem⟩
  have hd₂_zero : ∀ j : Fin J, E₂ j.castSucc (d₂ j) = 0 := by
    intro j
    change mat2CondExp (E j.castSucc) (blockVNA 0 (d j) (star (d j)) 0) = 0
    rw [mat2CondExp_blockVNA, map_zero, hd_zero j, condExp_star (hEₜ j.castSucc), hd_zero j,
      star_zero]
    exact Subtype.ext blockOp_zero
  have hd₂_bound : ∀ j : Fin J, ‖d₂ j‖ ≤ c j := by
    intro j
    change ‖blockOp 0 (d j).1 (star (d j).1) 0‖ ≤ c j
    refine ContinuousLinearMap.opNorm_le_bound _ (hc_nonneg j) fun u => ?_
    have hsq : ‖blockOp 0 (d j).1 (star (d j).1) 0 u‖ ^ 2 ≤ (c j * ‖u‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, blockOp_fst, blockOp_snd]
      simp only [zero_apply, zero_add, add_zero]
      have h1 : ‖(d j).1 u.snd‖ ≤ c j * ‖u.snd‖ :=
        ((d j).1.le_opNorm u.snd).trans (mul_le_mul_of_nonneg_right (hd_bound j) (norm_nonneg _))
      have h2 : ‖(star (d j).1) u.fst‖ ≤ c j * ‖u.fst‖ := by
        have hst_norm : ‖star (d j).1‖ ≤ c j := by
          rw [norm_star]; exact hd_bound j
        exact ((star (d j).1).le_opNorm u.fst).trans
          (mul_le_mul_of_nonneg_right hst_norm (norm_nonneg _))
      have h1_sq : ‖(d j).1 u.snd‖ ^ 2 ≤ (c j * ‖u.snd‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2_sq : ‖(star (d j).1) u.fst‖ ^ 2 ≤ (c j * ‖u.fst‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      calc
        ‖(d j).1 u.snd‖ ^ 2 + ‖(star (d j).1) u.fst‖ ^ 2 ≤
            (c j * ‖u.snd‖) ^ 2 + (c j * ‖u.fst‖) ^ 2 := add_le_add h1_sq h2_sq
        _ = (c j) ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2) := by ring
        _ = (c j * ‖u‖) ^ 2 := by rw [← WithLp.prod_norm_sq_eq_of_L2]; ring
    have hrhs_nn : 0 ≤ c j * ‖u‖ := mul_nonneg (hc_nonneg j) (norm_nonneg u)
    nlinarith only [hsq, norm_nonneg (blockOp 0 (d j).1 (star (d j).1) 0 u), hrhs_nn]
  have hazuma := azuma_selfAdjoint V₂ N₂ hN₂_le hN₂_mono E₂ hE₂ d₂ c
    hd₂_sa hd₂_mem hd₂_zero hc_nonneg hd₂_bound hσ hlam
  let M_J : VNAElem V.M := ∑ j : Fin J, d j
  let S₂ : VNAElem (mat2VNA V.M) := ∑ j : Fin J, d₂ j
  have hS₂_eq : S₂ = blockVNA 0 M_J (star M_J) 0 := by
    change ∑ j : Fin J, blockVNA 0 (d j) (star (d j)) 0 = blockVNA 0 M_J (star M_J) 0
    simp only [blockVNA_eq_sum_CLM, map_zero, zero_add, add_zero,
      Finset.sum_add_distrib, map_sum, star_sum, M_J]
  let B₁ : VNAElem V.M := absOp M_J
  let B₂ : VNAElem V.M := absOp (star M_J)
  have hB₁_nn : 0 ≤ B₁ := absOp_nonneg M_J
  have hB₂_nn : 0 ≤ B₂ := absOp_nonneg (star M_J)
  have hB₁_sa : IsSelfAdjoint B₁ := absOp_isSelfAdjoint M_J
  have hB₂_sa : IsSelfAdjoint B₂ := absOp_isSelfAdjoint (star M_J)
  let Φ := diagStarAlgHom V.M
  have hΦ_cont : Continuous Φ := continuous_diagStarAlgHom V.M
  have habs_S₂ : absOp S₂ = Φ (B₂, B₁) := by
    have hΦ_nn : 0 ≤ Φ (B₂, B₁) := by
      let s₁ := CFC.sqrt B₁
      let s₂ := CFC.sqrt B₂
      have hs₁_sa : star s₁ = s₁ := (CFC.sqrt_nonneg B₁).isSelfAdjoint.star_eq
      have hs₂_sa : star s₂ = s₂ := (CFC.sqrt_nonneg B₂).isSelfAdjoint.star_eq
      have hsq_pair : (B₂, B₁) = star (s₂, s₁) * (s₂, s₁) := by
        apply Prod.ext
        · change B₂ = star s₂ * s₂
          rw [hs₂_sa, CFC.sqrt_mul_sqrt_self B₂ hB₂_nn]
        · change B₁ = star s₁ * s₁
          rw [hs₁_sa, CFC.sqrt_mul_sqrt_self B₁ hB₁_nn]
      rw [hsq_pair, map_mul, map_star]
      exact star_mul_self_nonneg _
    have hΦ_sq : (Φ (B₂, B₁)) ^ 2 = star S₂ * S₂ := by
      rw [sq, ← map_mul]
      change Φ (B₂ * B₂, B₁ * B₁) = star S₂ * S₂
      rw [absOp_mul_self, absOp_mul_self, star_star, hS₂_eq]
      apply Subtype.ext
      change blockOp (M_J.1 * star M_J.1) 0 0 (star M_J.1 * M_J.1) =
        star (blockOp 0 M_J.1 (star M_J.1) 0) * blockOp 0 M_J.1 (star M_J.1) 0
      rw [blockOp_star, star_zero, star_star, blockOp_mul]
      simp
    change CFC.sqrt (star S₂ * S₂) = Φ (B₂, B₁)
    rw [← hΦ_sq]
    exact CFC.sqrt_sq _ hΦ_nn
  let p₁ : VNAElem V.M := specProjLe B₁ lam
  let p₂ : VNAElem V.M := specProjLe B₂ lam
  have hp₁ : IsStarProjection p₁ := isStarProjection_specProjLe B₁ lam
  have hp₂ : IsStarProjection p₂ := isStarProjection_specProjLe B₂ lam
  have hspec_S₂ : specProjLe (absOp S₂) lam = Φ (p₂, p₁) := by
    let T₁ : VNAElem V.M := cfc (truncAbove lam) B₁
    let T₂ : VNAElem V.M := cfc (truncAbove lam) B₂
    have hpair_sa : IsSelfAdjoint (B₂, B₁) := Prod.ext hB₂_sa.star_eq hB₁_sa.star_eq
    have hΦ_sa : IsSelfAdjoint (Φ (B₂, B₁)) := hpair_sa.map Φ
    have hT_S₂ : cfc (truncAbove lam) (absOp S₂) = Φ (T₂, T₁) := by
      rw [habs_S₂]
      have hprod_cfc : cfc (truncAbove lam) (B₂, B₁) = (T₂, T₁) :=
        cfc_map_prod (R := ℝ) (S := ℂ) (truncAbove lam) B₂ B₁
          (continuous_truncAbove lam).continuousOn hpair_sa hB₂_sa hB₁_sa
      rw [← hprod_cfc]
      exact (Φ.map_cfc (truncAbove lam) (B₂, B₁)
        (continuous_truncAbove lam).continuousOn hΦ_cont hpair_sa hΦ_sa).symm
    have hpair_proj : IsStarProjection (p₂, p₁) :=
      ⟨Prod.ext hp₂.isIdempotentElem.eq hp₁.isIdempotentElem.eq,
       Prod.ext hp₂.isSelfAdjoint.star_eq hp₁.isSelfAdjoint.star_eq⟩
    have hΦp_proj : IsStarProjection (Φ (p₂, p₁)) := hpair_proj.map Φ
    apply Subtype.ext
    apply starProjection_eq_of_range_eq
      (vna_isStarProjection_coe_iff.mp (isStarProjection_specProjLe (absOp S₂) lam))
      (vna_isStarProjection_coe_iff.mp hΦp_proj)
    change LinearMap.range (kerProj (cfc (truncAbove lam) (absOp S₂)) : H₂ H →L[ℂ] H₂ H).toLinearMap =
      LinearMap.range (Φ (p₂, p₁) : H₂ H →L[ℂ] H₂ H).toLinearMap
    rw [range_kerProj, hT_S₂]
    ext u
    have hidem_Φ : ∀ w : H₂ H, w ∈ LinearMap.range (Φ (p₂, p₁) : H₂ H →L[ℂ] H₂ H).toLinearMap ↔
        (Φ (p₂, p₁) : H₂ H →L[ℂ] H₂ H) w = w := by
      intro w
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      refine ⟨?_, fun hw => ⟨w, hw⟩⟩
      rintro ⟨v, rfl⟩
      exact congrArg (fun f : H₂ H →L[ℂ] H₂ H => f v)
        (vna_isStarProjection_coe_iff.mp hΦp_proj).isIdempotentElem.eq
    have hidem_1 : ∀ x : H, x ∈ LinearMap.range (p₁ : H →L[ℂ] H).toLinearMap ↔
        (p₁ : H →L[ℂ] H) x = x := by
      intro x
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      refine ⟨?_, fun hx => ⟨x, hx⟩⟩
      rintro ⟨v, rfl⟩
      exact congrArg (fun f : H →L[ℂ] H => f v)
        (vna_isStarProjection_coe_iff.mp hp₁).isIdempotentElem.eq
    have hidem_2 : ∀ x : H, x ∈ LinearMap.range (p₂ : H →L[ℂ] H).toLinearMap ↔
        (p₂ : H →L[ℂ] H) x = x := by
      intro x
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      refine ⟨?_, fun hx => ⟨x, hx⟩⟩
      rintro ⟨v, rfl⟩
      exact congrArg (fun f : H →L[ℂ] H => f v)
        (vna_isStarProjection_coe_iff.mp hp₂).isIdempotentElem.eq
    rw [hidem_Φ]
    have hr1 : LinearMap.range (p₁ : H →L[ℂ] H).toLinearMap = kerSubmodule T₁ := range_kerProj T₁
    have hr2 : LinearMap.range (p₂ : H →L[ℂ] H).toLinearMap = kerSubmodule T₂ := range_kerProj T₂
    have hker_iff : u ∈ kerSubmodule (Φ (T₂, T₁)) ↔
        u.fst ∈ kerSubmodule T₂ ∧ u.snd ∈ kerSubmodule T₁ := by
      simp only [kerSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      constructor
      · intro hu
        have hfst := congrArg WithLp.fst hu
        have hsnd := congrArg WithLp.snd hu
        simpa [Φ, diagStarAlgHom, blockVNA] using And.intro hfst hsnd
      · rintro ⟨h1, h2⟩
        apply H₂_ext <;> simpa [Φ, diagStarAlgHom, blockVNA]
    have hΦu_iff : (Φ (p₂, p₁) : H₂ H →L[ℂ] H₂ H) u = u ↔
        (p₂ : H →L[ℂ] H) u.fst = u.fst ∧ (p₁ : H →L[ℂ] H) u.snd = u.snd := by
      constructor
      · intro hu
        have hfst := congrArg WithLp.fst hu
        have hsnd := congrArg WithLp.snd hu
        simpa [Φ, diagStarAlgHom, blockVNA] using And.intro hfst hsnd
      · rintro ⟨h1, h2⟩
        apply H₂_ext <;> simpa [Φ, diagStarAlgHom, blockVNA]
    rw [hker_iff, hΦu_iff, ← hidem_2, ← hidem_1, hr1, hr2]
  have htrace_1_sub : (V₂.τ (1 - specProjLe (absOp S₂) lam)).re =
      ((V.τ (1 - p₂)).re + (V.τ (1 - p₁)).re) / 2 := by
    rw [hspec_S₂]
    have h1_sub : (1 : VNAElem (mat2VNA V.M)) - Φ (p₂, p₁) = Φ (1 - p₂, 1 - p₁) := by
      rw [← map_one Φ, ← map_sub]
      rfl
    rw [h1_sub]
    change ((2⁻¹ : ℂ) * (V.τ (entry₁₁CLM V.M (blockVNA (1 - p₂) 0 0 (1 - p₁))) +
      V.τ (entry₂₂CLM V.M (blockVNA (1 - p₂) 0 0 (1 - p₁))))).re = _
    rw [entry₁₁CLM_blockVNA, entry₂₂CLM_blockVNA]
    have hhalf_re : (2⁻¹ : ℂ).re = 1 / 2 := by norm_num
    have hhalf_im : (2⁻¹ : ℂ).im = 0 := by norm_num
    simp only [Complex.mul_re, Complex.add_re, hhalf_re, hhalf_im, zero_mul, sub_zero]
    ring
  change (V₂.τ (1 - specProjLe (absOp S₂) lam)).re ≤ _ at hazuma
  rw [htrace_1_sub] at hazuma
  let p : VNAElem V.M := projMeetInVNA V.M p₁ p₂
  have hp : IsStarProjection p := isStarProjection_projMeetInVNA V.M p₁ p₂
  have hp_norm_le : ‖p‖ ≤ 1 := by
    have h1 : ‖star p * p‖ = ‖p‖ * ‖p‖ := CStarRing.norm_star_mul_self
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h1
    nlinarith only [h1, norm_nonneg p]
  have hp_trace : (V.τ (1 - p)).re ≤
      4 * Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin J, (c j) ^ 2)) := by
    have hkap := (lemma_2_3_a V).1 p₁ p₂ hp₁ hp₂
    change (V.τ (1 - p)).re ≤ (V.τ (1 - p₁)).re + (V.τ (1 - p₂)).re at hkap
    linarith only [hkap, hazuma]
  have hrp : LinearMap.range (p : H →L[ℂ] H).toLinearMap =
      LinearMap.range (p₁ : H →L[ℂ] H).toLinearMap ⊓
        LinearMap.range (p₂ : H →L[ℂ] H).toLinearMap :=
    range_projMeetInVNA_of_proj V.M hp₁ hp₂
  have hp1_p : p₁ * p = p := by
    apply Subtype.ext
    ext v
    have hv : (p : H →L[ℂ] H) v ∈ LinearMap.range (p₁ : H →L[ℂ] H).toLinearMap := by
      have hm : (p : H →L[ℂ] H) v ∈ LinearMap.range (p : H →L[ℂ] H).toLinearMap :=
        LinearMap.mem_range_self _ v
      rw [hrp] at hm
      exact hm.1
    rcases hv with ⟨u, hu⟩
    change (p₁ : H →L[ℂ] H) ((p : H →L[ℂ] H) v) = (p : H →L[ℂ] H) v
    rw [← hu]
    exact congrArg (fun f : H →L[ℂ] H => f u)
      (vna_isStarProjection_coe_iff.mp hp₁).isIdempotentElem.eq
  have hp2_p : p₂ * p = p := by
    apply Subtype.ext
    ext v
    have hv : (p : H →L[ℂ] H) v ∈ LinearMap.range (p₂ : H →L[ℂ] H).toLinearMap := by
      have hm : (p : H →L[ℂ] H) v ∈ LinearMap.range (p : H →L[ℂ] H).toLinearMap :=
        LinearMap.mem_range_self _ v
      rw [hrp] at hm
      exact hm.2
    rcases hv with ⟨u, hu⟩
    change (p₂ : H →L[ℂ] H) ((p : H →L[ℂ] H) v) = (p : H →L[ℂ] H) v
    rw [← hu]
    exact congrArg (fun f : H →L[ℂ] H => f u)
      (vna_isStarProjection_coe_iff.mp hp₂).isIdempotentElem.eq
  have hnorm_x_spec : ∀ X : VNAElem V.M,
      ‖X * specProjLe (absOp X) lam‖ ≤ lam := by
    intro X
    let B := absOp X
    let q := specProjLe B lam
    have hB_nn : 0 ≤ B := absOp_nonneg X
    have hB_sa : IsSelfAdjoint B := absOp_isSelfAdjoint X
    have hq : IsStarProjection q := isStarProjection_specProjLe B lam
    have hcomm : Commute B q := commute_specProjLe hB_sa lam
    have hsq_eq : ‖X * q‖ * ‖X * q‖ = ‖B * q‖ * ‖B * q‖ := by
      rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
      congr 1
      calc
        star (X * q) * (X * q) = star q * (star X * X) * q := by
          rw [star_mul]; simp only [mul_assoc]
        _ = q * (B * B) * q := by rw [hq.isSelfAdjoint.star_eq, ← absOp_mul_self X]
        _ = (q * B) * (B * q) := by simp only [mul_assoc]
        _ = star (B * q) * (B * q) := by
          rw [star_mul, hq.isSelfAdjoint.star_eq, hB_sa.star_eq]
    have hnorm_eq : ‖X * q‖ = ‖B * q‖ := by
      nlinarith only [hsq_eq, norm_nonneg (X * q), norm_nonneg (B * q)]
    rw [hnorm_eq]
    exact norm_mul_specProjLe_le hB_nn (le_of_lt hlam)
  have hMp_bound : ‖M_J * p‖ ≤ lam := by
    calc
      ‖M_J * p‖ = ‖M_J * (p₁ * p)‖ := by rw [hp1_p]
      _ = ‖(M_J * p₁) * p‖ := by rw [mul_assoc]
      _ ≤ ‖M_J * p₁‖ * ‖p‖ := norm_mul_le _ _
      _ ≤ lam * 1 := mul_le_mul (hnorm_x_spec M_J) hp_norm_le (norm_nonneg _) (le_of_lt hlam)
      _ = lam := mul_one lam
  have hpM_bound : ‖p * M_J‖ ≤ lam := by
    have hst : ‖p * M_J‖ = ‖star M_J * p‖ := by
      rw [← norm_star, star_mul, hp.isSelfAdjoint.star_eq]
    rw [hst]
    calc
      ‖star M_J * p‖ = ‖star M_J * (p₂ * p)‖ := by rw [hp2_p]
      _ = ‖(star M_J * p₂) * p‖ := by rw [mul_assoc]
      _ ≤ ‖star M_J * p₂‖ * ‖p‖ := norm_mul_le _ _
      _ ≤ lam * 1 := mul_le_mul (hnorm_x_spec (star M_J)) hp_norm_le (norm_nonneg _) (le_of_lt hlam)
      _ = lam := mul_one lam
  exact ⟨p, hp, hp_trace, hMp_bound, hpM_bound⟩

end MultilinearErgodic
end
