-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lemma 2.1: Doob L² Maximal Inequality and Lépingle r-Variation Inequality

Self-contained proofs of:
- (a) Doob's L² maximal inequality `‖M*‖_{L²} ≤ 2 ‖M_N‖_{L²} = 2 (∑ ‖d_m‖_{L²}²)^{1/2}`;
- (b) Greedy `(λ/2)`-jump disjoint-interval inequality `λ² E[N_λ(M)] ≤ 4 ‖M_N‖_{L²}²`;
- (c) Weak-L² and L¹ Lépingle `r`-variation inequalities (`r > 2`) with explicit
  constant `C_r = 16 + 4 · 2^{2r} / (2^{r-2} - 1)`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-- Maximal number `N_λ(M)` of disjoint index intervals `0 ≤ s_1 < t_1 ≤ ... ≤ s_J < t_J ≤ N`
on which `|M_{t_j}(ω) - M_{s_j}(ω)| > λ` (Lemma 2.1(b)). -/
def jumpCount {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (ω : Ω) : ℕ :=
  sSup { J : ℕ | ∃ (s t : Fin J → ℕ),
    (∀ j : Fin J, s j < t j) ∧
    (∀ j : Fin J, t j ≤ N) ∧
    (∀ (j : Fin J) (h : j.1 + 1 < J), t j ≤ s ⟨j.1 + 1, h⟩) ∧
    (∀ j : Fin J, lam < ‖M (t j) ω - M (s j) ω‖) }

/-- Explicit constant `C_r := 16 + 4 · 2^{2r} / (2^{r-2} - 1)` for `r > 2` (Lemma 2.1(c)). -/
def lepingleConst (r : ℝ) : ℝ :=
  16 + (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1)

/-- Maximal function `M*(ω) := max_{0 ≤ m ≤ N} ‖M_m(ω)‖ₑ` in `ℝ≥0∞`. -/
def martingaleMax {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : Fin (N + 1), ‖M m.1 ω‖ₑ

section Helpers

private lemma integrable_mul_of_memLp_two {Ω 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing 𝕜] {f g : Ω → 𝕜} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  memLp_one_iff_integrable.mp (hf.fun_mul hg)

private lemma integrable_norm_sq_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω => ‖f ω‖ ^ 2) P := by
  simpa only [sq] using integrable_mul_of_memLp_two hf.norm hf.norm

private lemma enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by positivity),
    Real.rpow_two]

private lemma lintegral_enorm_sq_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  simp_rw [enorm_sq_eq_ofReal]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_of_memLp_two hf)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

private lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (star u * v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma integral_norm_add_sq_of_condExp_zero {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} (k : ℕ)
    {U V : Ω → ℂ} (hU_meas : StronglyMeasurable[ℱ k] U)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hV0 : P[V | ℱ k] =ᵐ[P] 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have hU_star : MemLp (fun ω => star (U ω)) 2 P :=
    hU.of_le_mul (c := 1) (continuous_star.comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (ae_of_all _ fun ω => by simp)
  have hBUV_int : Integrable (fun ω => B (U ω) (V ω)) P :=
    integrable_mul_of_memLp_two hU_star hV
  have hV_int : Integrable V P := hV.integrable one_le_two
  have hcond : P[fun ω => B (U ω) (V ω) | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left B hU_meas hBUV_int hV_int, hV0]
      with ω h1 h2
    simp [h1, h2]
  have hB_zero : ∫ ω, B (U ω) (V ω) ∂P = 0 := by
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond]
    simp
  have hre_int : Integrable (fun ω => (star (U ω) * V ω).re) P :=
    Complex.reCLM.integrable_comp hBUV_int
  have hre_zero : ∫ ω, (star (U ω) * V ω).re ∂P = 0 := by
    change ∫ ω, Complex.reCLM (B (U ω) (V ω)) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm hBUV_int, hB_zero, map_zero]
  have hU_sq : Integrable (fun ω => ‖U ω‖ ^ 2) P := integrable_norm_sq_of_memLp_two hU
  have hV_sq : Integrable (fun ω => ‖V ω‖ ^ 2) P := integrable_norm_sq_of_memLp_two hV
  have hUV_sq : Integrable (fun ω => ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) P := hU_sq.add hV_sq
  have h2re_int : Integrable (fun ω => 2 * (star (U ω) * V ω).re) P := hre_int.const_mul 2
  simp_rw [complex_norm_add_sq]
  rw [integral_add hUV_sq h2re_int, integral_add hU_sq hV_sq, integral_const_mul,
    hre_zero, mul_zero, add_zero]

private lemma sum_Icc_orthog_aux {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {K : ℕ} {δ : ℕ → Ω → ℂ}
    (hδ_meas : ∀ m, 1 ≤ m → m ≤ K → StronglyMeasurable[ℱ m] (δ m))
    (hδ_L2 : ∀ m, 1 ≤ m → m ≤ K → MemLp (δ m) 2 P)
    (hδ_cond : ∀ m, 1 ≤ m → m ≤ K → P[δ m | ℱ (m - 1)] =ᵐ[P] 0) :
    ∀ k ≤ K,
      StronglyMeasurable[ℱ k] (fun ω => ∑ m ∈ Finset.Icc 1 k, δ m ω) ∧
      MemLp (fun ω => ∑ m ∈ Finset.Icc 1 k, δ m ω) 2 P ∧
      ∫ ω, ‖∑ m ∈ Finset.Icc 1 k, δ m ω‖ ^ 2 ∂P =
        ∑ m ∈ Finset.Icc 1 k, ∫ ω, ‖δ m ω‖ ^ 2 ∂P := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · simp [stronglyMeasurable_const]
    · simp
    · simp
  | succ k ih =>
    intro hkK
    obtain ⟨hS_meas, hS_L2, hS_eq⟩ := ih (Nat.le_of_succ_le hkK)
    have h1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    have hsum_pw : ∀ ω, ∑ m ∈ Finset.Icc 1 (k + 1), δ m ω =
        (∑ m ∈ Finset.Icc 1 k, δ m ω) + δ (k + 1) ω := by
      intro ω
      rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hsum_pw]
      exact (hS_meas.mono (ℱ.mono (Nat.le_succ k))).add (hδ_meas (k + 1) h1 hkK)
    · simp_rw [hsum_pw]
      exact hS_L2.add (hδ_L2 (k + 1) h1 hkK)
    · simp_rw [hsum_pw]
      rw [hIcc, Finset.sum_insert hnotmem, add_comm (∫ ω, ‖δ (k + 1) ω‖ ^ 2 ∂P)]
      rw [integral_norm_add_sq_of_condExp_zero k hS_meas hS_L2
        (hδ_L2 (k + 1) h1 hkK) (by simpa using hδ_cond (k + 1) h1 hkK), hS_eq]

private lemma martingale_diff_orthog {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ}
    {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    (hL2 : ∀ m ≤ N, MemLp (M m) 2 P) :
    ∫ ω, ‖M N ω‖ ^ 2 ∂P = ∑ m ∈ Finset.Icc 1 N, ∫ ω, ‖M m ω - M (m - 1) ω‖ ^ 2 ∂P := by
  let δ : ℕ → Ω → ℂ := fun m ω => M m ω - M (m - 1) ω
  have hδ_meas : ∀ m, 1 ≤ m → m ≤ N → StronglyMeasurable[ℱ m] (δ m) := by
    intro m _ _
    exact (hM.stronglyMeasurable m).sub
      ((hM.stronglyMeasurable (m - 1)).mono (ℱ.mono (Nat.sub_le m 1)))
  have hδ_L2 : ∀ m, 1 ≤ m → m ≤ N → MemLp (δ m) 2 P := by
    intro m _ hmN
    exact (hL2 m hmN).sub (hL2 (m - 1) ((Nat.sub_le m 1).trans hmN))
  have hδ_cond : ∀ m, 1 ≤ m → m ≤ N → P[δ m | ℱ (m - 1)] =ᵐ[P] 0 := by
    intro m _ _
    change P[M m - M (m - 1) | ℱ (m - 1)] =ᵐ[P] 0
    have h2 : P[M (m - 1) | ℱ (m - 1)] = M (m - 1) :=
      condExp_of_stronglyMeasurable (ℱ.le (m - 1)) (hM.stronglyMeasurable (m - 1))
        (hM.integrable (m - 1))
    filter_upwards [condExp_sub (hM.integrable m) (hM.integrable (m - 1)) (ℱ (m - 1)),
      hM.condExp_ae_eq (Nat.sub_le m 1)] with ω hsub h1
    simp [hsub, h1, h2]
  have htele : ∀ ω, ∑ m ∈ Finset.Icc 1 N, δ m ω = M N ω := by
    have haux : ∀ k ω, ∑ m ∈ Finset.Icc 1 k, δ m ω = M k ω - M 0 ω := by
      intro k
      induction k with
      | zero =>
        intro ω
        simp
      | succ k ih =>
        intro ω
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem, ih ω]
        dsimp only [δ]
        simp
    intro ω
    rw [haux N ω, hM0, Pi.zero_apply, sub_zero]
  obtain ⟨_, _, horth⟩ := sum_Icc_orthog_aux hδ_meas hδ_L2 hδ_cond N le_rfl
  simpa only [htele] using horth

private lemma submartingale_norm_of_martingale {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) :
    Submartingale (fun m ω => ‖M m ω‖) ℱ P where
  stronglyAdapted m := (hM.stronglyMeasurable m).norm
  integrable m := (hM.integrable m).norm
  condExp_ae_ge {_ _} hij := by
    filter_upwards [hM.condExp_ae_eq hij, norm_condExp_le (m := ℱ _) (M _)] with ω h1 h2
    rw [← h1]
    exact h2

private def peakNorm {Ω : Type*} (M : ℕ → Ω → ℂ) : ℕ → Ω → ℝ
  | 0, ω => ‖M 0 ω‖
  | k + 1, ω => max (peakNorm M k ω) ‖M (k + 1) ω‖

private lemma peakNorm_nonneg {Ω : Type*} (M : ℕ → Ω → ℂ) (k : ℕ) (ω : Ω) :
    0 ≤ peakNorm M k ω := by
  induction k with
  | zero => exact norm_nonneg _
  | succ k ih => exact le_trans ih (le_max_left _ _)

private lemma peakNorm_stronglyMeasurable {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) (k : ℕ) :
    StronglyMeasurable[ℱ k] (peakNorm M k) := by
  induction k with
  | zero => exact (hM.stronglyMeasurable 0).norm
  | succ k ih =>
    exact @StronglyMeasurable.sup _ _ _ _ (ℱ (k + 1)) _ _ _
      (ih.mono (ℱ.mono (Nat.le_succ k))) (hM.stronglyMeasurable (k + 1)).norm

private lemma peakNorm_memLp_two {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ} {M : ℕ → Ω → ℂ}
    (hM : Martingale M ℱ P) (hL2 : ∀ m ≤ N, MemLp (M m) 2 P) :
    ∀ k ≤ N, MemLp (peakNorm M k) 2 P := by
  intro k
  induction k with
  | zero =>
    intro _
    exact (hL2 0 (Nat.zero_le N)).norm
  | succ k ih =>
    intro hkN
    have hk : MemLp (peakNorm M k) 2 P := ih (Nat.le_of_succ_le hkN)
    have hk1 : MemLp (fun ω => ‖M (k + 1) ω‖) 2 P := (hL2 (k + 1) hkN).norm
    have hmeas : AEStronglyMeasurable (peakNorm M (k + 1)) P :=
      ((peakNorm_stronglyMeasurable hM (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
    refine (hk.add hk1).of_le_mul (c := 1) hmeas (ae_of_all _ fun ω => ?_)
    have h0 := peakNorm_nonneg M k ω
    have h1 : 0 ≤ ‖M (k + 1) ω‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (peakNorm_nonneg M (k + 1) ω), one_mul, Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg h0 h1)]
    exact max_le (le_add_of_nonneg_right h1) (le_add_of_nonneg_left h0)

private lemma norm_le_peakNorm {Ω : Type*} (M : ℕ → Ω → ℂ) :
    ∀ k m, m ≤ k → ∀ ω, ‖M m ω‖ ≤ peakNorm M k ω := by
  intro k
  induction k with
  | zero =>
    intro m hm ω
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact le_rfl
  | succ k ih =>
    intro m hm ω
    rcases Nat.of_le_succ hm with hmk | rfl
    · exact (ih m hmk ω).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma ofReal_peakNorm_eq_martingaleMax {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal (peakNorm M N ω) = martingaleMax M N ω := by
  apply le_antisymm
  · have haux : ∀ k (hk : k ≤ N), ENNReal.ofReal (peakNorm M k ω) ≤ martingaleMax M N ω := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [peakNorm, ofReal_norm]
        exact le_iSup (fun m : Fin (N + 1) => ‖M m.1 ω‖ₑ) ⟨0, Nat.zero_lt_succ N⟩
      | succ k ih =>
        intro hkN
        rw [peakNorm, ENNReal.ofReal_max]
        exact max_le (ih (Nat.le_of_succ_le hkN)) (by
          rw [ofReal_norm]
          exact le_iSup (fun m : Fin (N + 1) => ‖M m.1 ω‖ₑ) ⟨k + 1, Nat.succ_lt_succ hkN⟩)
    exact haux N le_rfl
  · refine iSup_le fun m => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_peakNorm M N m.1 (Nat.lt_succ_iff.mp m.2) ω)

private lemma submartingale_mul_le_of_nonneg {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ P) {k N : ℕ} (hkN : k ≤ N)
    (hXk_L2 : MemLp (X k) 2 P) (hXN_L2 : MemLp (X N) 2 P)
    {W : Ω → ℝ} (hW_meas : StronglyMeasurable[ℱ k] W) (hW_L2 : MemLp W 2 P)
    (hW_nn : ∀ ω, 0 ≤ W ω) :
    ∫ ω, W ω * X k ω ∂P ≤ ∫ ω, W ω * X N ω ∂P := by
  have hWXk_int : Integrable (fun ω => W ω * X k ω) P :=
    integrable_mul_of_memLp_two hW_L2 hXk_L2
  have hWXN_int : Integrable (fun ω => W ω * X N ω) P :=
    integrable_mul_of_memLp_two hW_L2 hXN_L2
  have hae : (fun ω => W ω * X k ω) ≤ᵐ[P] P[fun ω => W ω * X N ω | ℱ k] := by
    filter_upwards [hX.condExp_ae_ge hkN,
      condExp_mul_of_stronglyMeasurable_left hW_meas hWXN_int (hX.integrable N)] with ω hle hpull
    calc W ω * X k ω ≤ W ω * P[X N | ℱ k] ω := mul_le_mul_of_nonneg_left hle (hW_nn ω)
      _ = P[fun ω => W ω * X N ω | ℱ k] ω := hpull.symm
  calc ∫ ω, W ω * X k ω ∂P ≤ ∫ ω, P[fun ω => W ω * X N ω | ℱ k] ω ∂P :=
        integral_mono_ae hWXk_int integrable_condExp hae
    _ = ∫ ω, W ω * X N ω ∂P := integral_condExp (ℱ.le k)

private lemma lintegral_martingaleMax_sq_le {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ}
    {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) (hL2 : ∀ m ≤ N, MemLp (M m) 2 P) :
    ∫⁻ ω, martingaleMax M N ω ^ (2 : ℝ) ∂P ≤
      4 * ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P := by
  let X : ℕ → Ω → ℝ := fun m ω => ‖M m ω‖
  have hX_sub : Submartingale X ℱ P := submartingale_norm_of_martingale hM
  have hXN_L2 : MemLp (X N) 2 P := (hL2 N le_rfl).norm
  have hstep : ∀ k ≤ N,
      ∫ ω, (peakNorm M k ω) ^ 2 ∂P ≤ 2 * ∫ ω, peakNorm M k ω * X N ω ∂P := by
    intro k
    induction k with
    | zero =>
      intro _
      have hX0_L2 : MemLp (X 0) 2 P := (hL2 0 (Nat.zero_le N)).norm
      have hle := submartingale_mul_le_of_nonneg hX_sub (Nat.zero_le N) hX0_L2 hXN_L2
        (peakNorm_stronglyMeasurable hM 0) hX0_L2 (peakNorm_nonneg M 0)
      have h0_nn : 0 ≤ ∫ ω, peakNorm M 0 ω * X N ω ∂P :=
        integral_nonneg fun ω => mul_nonneg (peakNorm_nonneg M 0 ω) (norm_nonneg _)
      have hsq : ∫ ω, (peakNorm M 0 ω) ^ 2 ∂P = ∫ ω, peakNorm M 0 ω * X 0 ω ∂P := by
        congr 1; ext ω; simp [peakNorm, X, sq]
      linarith
    | succ k ih =>
      intro hkN
      have hk_le : k ≤ N := Nat.le_of_succ_le hkN
      have hpk_L2 : MemLp (peakNorm M k) 2 P := peakNorm_memLp_two hM hL2 k hk_le
      have hpk1_L2 : MemLp (peakNorm M (k + 1)) 2 P := peakNorm_memLp_two hM hL2 (k + 1) hkN
      have hXk1_L2 : MemLp (X (k + 1)) 2 P := (hL2 (k + 1) hkN).norm
      let W : Ω → ℝ := fun ω => peakNorm M (k + 1) ω - peakNorm M k ω
      have hW_meas : StronglyMeasurable[ℱ (k + 1)] W :=
        (peakNorm_stronglyMeasurable hM (k + 1)).sub
          ((peakNorm_stronglyMeasurable hM k).mono (ℱ.mono (Nat.le_succ k)))
      have hW_L2 : MemLp W 2 P := hpk1_L2.sub hpk_L2
      have hW_nn : ∀ ω, 0 ≤ W ω := fun ω => sub_nonneg.mpr (le_max_left _ _)
      have hpw : ∀ ω, (peakNorm M (k + 1) ω) ^ 2 ≤
          (peakNorm M k ω) ^ 2 + 2 * (W ω * X (k + 1) ω) := by
        intro ω
        dsimp only [W, peakNorm, X]
        rcases le_total ‖M (k + 1) ω‖ (peakNorm M k ω) with h | h
        · rw [max_eq_left h]; linarith
        · rw [max_eq_right h]; nlinarith [sq_nonneg (‖M (k + 1) ω‖ - peakNorm M k ω)]
      have hpk_sq_int : Integrable (fun ω => (peakNorm M k ω) ^ 2) P := by
        simpa only [sq] using integrable_mul_of_memLp_two hpk_L2 hpk_L2
      have hpk1_sq_int : Integrable (fun ω => (peakNorm M (k + 1) ω) ^ 2) P := by
        simpa only [sq] using integrable_mul_of_memLp_two hpk1_L2 hpk1_L2
      have hWXk1_int : Integrable (fun ω => W ω * X (k + 1) ω) P :=
        integrable_mul_of_memLp_two hW_L2 hXk1_L2
      have hWXN_int : Integrable (fun ω => W ω * X N ω) P :=
        integrable_mul_of_memLp_two hW_L2 hXN_L2
      have hpkXN_int : Integrable (fun ω => peakNorm M k ω * X N ω) P :=
        integrable_mul_of_memLp_two hpk_L2 hXN_L2
      have h1 : ∫ ω, (peakNorm M (k + 1) ω) ^ 2 ∂P ≤
          ∫ ω, (peakNorm M k ω) ^ 2 ∂P + 2 * ∫ ω, W ω * X (k + 1) ω ∂P := by
        calc ∫ ω, (peakNorm M (k + 1) ω) ^ 2 ∂P
            ≤ ∫ ω, ((peakNorm M k ω) ^ 2 + 2 * (W ω * X (k + 1) ω)) ∂P :=
              integral_mono hpk1_sq_int (hpk_sq_int.add (hWXk1_int.const_mul 2)) hpw
          _ = ∫ ω, (peakNorm M k ω) ^ 2 ∂P + 2 * ∫ ω, W ω * X (k + 1) ω ∂P := by
              rw [integral_add hpk_sq_int (hWXk1_int.const_mul 2), integral_const_mul]
      have h2 : ∫ ω, W ω * X (k + 1) ω ∂P ≤ ∫ ω, W ω * X N ω ∂P :=
        submartingale_mul_le_of_nonneg hX_sub hkN hXk1_L2 hXN_L2 hW_meas hW_L2 hW_nn
      have h3 : ∫ ω, peakNorm M k ω * X N ω ∂P + ∫ ω, W ω * X N ω ∂P =
          ∫ ω, peakNorm M (k + 1) ω * X N ω ∂P := by
        rw [← integral_add hpkXN_int hWXN_int]
        congr 1; ext ω; dsimp only [W]; ring
      linarith [ih hk_le]
  have hpN_L2 : MemLp (peakNorm M N) 2 P := peakNorm_memLp_two hM hL2 N le_rfl
  have hpN_sq_int : Integrable (fun ω => (peakNorm M N ω) ^ 2) P := by
    simpa only [sq] using integrable_mul_of_memLp_two hpN_L2 hpN_L2
  have hXN_sq_int : Integrable (fun ω => (X N ω) ^ 2) P := by
    simpa only [sq] using integrable_mul_of_memLp_two hXN_L2 hXN_L2
  have hpNXN_int : Integrable (fun ω => peakNorm M N ω * X N ω) P :=
    integrable_mul_of_memLp_two hpN_L2 hXN_L2
  have hquad : 2 * ∫ ω, peakNorm M N ω * X N ω ∂P ≤
      (1 / 2 : ℝ) * ∫ ω, (peakNorm M N ω) ^ 2 ∂P + 2 * ∫ ω, (X N ω) ^ 2 ∂P := by
    have hpw : ∀ ω, 2 * (peakNorm M N ω * X N ω) ≤
        (1 / 2 : ℝ) * (peakNorm M N ω) ^ 2 + 2 * (X N ω) ^ 2 := by
      intro ω
      nlinarith [sq_nonneg (peakNorm M N ω - 2 * X N ω)]
    calc 2 * ∫ ω, peakNorm M N ω * X N ω ∂P
        = ∫ ω, 2 * (peakNorm M N ω * X N ω) ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ((1 / 2 : ℝ) * (peakNorm M N ω) ^ 2 + 2 * (X N ω) ^ 2) ∂P :=
          integral_mono (hpNXN_int.const_mul 2)
            ((hpN_sq_int.const_mul (1 / 2)).add (hXN_sq_int.const_mul 2)) hpw
      _ = (1 / 2 : ℝ) * ∫ ω, (peakNorm M N ω) ^ 2 ∂P + 2 * ∫ ω, (X N ω) ^ 2 ∂P := by
          rw [integral_add (hpN_sq_int.const_mul (1 / 2)) (hXN_sq_int.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hreal_bound : ∫ ω, (peakNorm M N ω) ^ 2 ∂P ≤ 4 * ∫ ω, (X N ω) ^ 2 ∂P := by
    linarith [hstep N le_rfl, hquad]
  have hmax_eq : ∫⁻ ω, martingaleMax M N ω ^ (2 : ℝ) ∂P =
      ENNReal.ofReal (∫ ω, (peakNorm M N ω) ^ 2 ∂P) := by
    have hpw : ∀ ω, martingaleMax M N ω ^ (2 : ℝ) = ENNReal.ofReal ((peakNorm M N ω) ^ 2) := by
      intro ω
      rw [← ofReal_peakNorm_eq_martingaleMax,
        ENNReal.ofReal_rpow_of_nonneg (peakNorm_nonneg M N ω) (by positivity), Real.rpow_two]
    simp_rw [hpw]
    exact (ofReal_integral_eq_lintegral_ofReal hpN_sq_int
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  rw [hmax_eq, lintegral_enorm_sq_eq (hL2 N le_rfl)]
  calc ENNReal.ofReal (∫ ω, (peakNorm M N ω) ^ 2 ∂P)
      ≤ ENNReal.ofReal (4 * ∫ ω, (X N ω) ^ 2 ∂P) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = 4 * ENNReal.ofReal (∫ ω, ‖M N ω‖ ^ 2 ∂P) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        norm_num [X]

/-! ### Greedy `(λ / 2)`-stopping times for Lemma 2.1(b) -/

private def greedyTau {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | j + 1, ω =>
    if h : ∃ m, greedyTau M N lam j ω < m ∧ m ≤ N ∧
        lam / 2 < ‖M m ω - M (greedyTau M N lam j ω) ω‖
    then Nat.find h
    else N

private lemma greedyTau_le_N {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (j : ℕ) (ω : Ω) :
    greedyTau M N lam j ω ≤ N := by
  cases j with
  | zero => exact Nat.zero_le N
  | succ j =>
    dsimp only [greedyTau]
    split_ifs with h
    · exact (Nat.find_spec h).2.1
    · exact le_rfl

private lemma greedyTau_le_succ {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (j : ℕ) (ω : Ω) :
    greedyTau M N lam j ω ≤ greedyTau M N lam (j + 1) ω := by
  dsimp only [greedyTau]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact greedyTau_le_N M N lam j ω

private lemma greedyTau_mono {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (ω : Ω) :
    Monotone (fun j => greedyTau M N lam j ω) :=
  monotone_nat_of_le_succ fun j => greedyTau_le_succ M N lam j ω

private lemma min_le_greedyTau {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (j : ℕ) (ω : Ω) :
    min j N ≤ greedyTau M N lam j ω := by
  induction j with
  | zero => simp [greedyTau]
  | succ j ih =>
    dsimp only [greedyTau]
    split_ifs with h
    · have hlt := (Nat.find_spec h).1
      omega
    · exact min_le_right _ _

private lemma greedyTau_N {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (ω : Ω) :
    greedyTau M N lam N ω = N :=
  le_antisymm (greedyTau_le_N M N lam N ω) (by simpa using min_le_greedyTau M N lam N ω)

private lemma greedyTau_no_jump_before {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ)
    {j m : ℕ} {ω : Ω} (h1 : greedyTau M N lam j ω < m)
    (h2 : m < greedyTau M N lam (j + 1) ω) (hmN : m ≤ N) :
    ‖M m ω - M (greedyTau M N lam j ω) ω‖ ≤ lam / 2 := by
  by_contra hnot
  have hlt : lam / 2 < ‖M m ω - M (greedyTau M N lam j ω) ω‖ := lt_of_not_ge hnot
  have hex : ∃ m', greedyTau M N lam j ω < m' ∧ m' ≤ N ∧
      lam / 2 < ‖M m' ω - M (greedyTau M N lam j ω) ω‖ := ⟨m, h1, hmN, hlt⟩
  have hdef : greedyTau M N lam (j + 1) ω = Nat.find hex := by
    dsimp only [greedyTau]
    split_ifs with h
    · rfl
    · exact False.elim (h hex)
  rw [hdef] at h2
  exact Nat.find_min hex h2 ⟨h1, hmN, hlt⟩

private lemma greedyTau_witness_le {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ)
    {j m : ℕ} {ω : Ω} (h1 : greedyTau M N lam j ω < m) (hmN : m ≤ N)
    (hjump : lam / 2 < ‖M m ω - M (greedyTau M N lam j ω) ω‖) :
    greedyTau M N lam (j + 1) ω ≤ m ∧
      lam / 2 < ‖M (greedyTau M N lam (j + 1) ω) ω - M (greedyTau M N lam j ω) ω‖ := by
  have hex : ∃ m', greedyTau M N lam j ω < m' ∧ m' ≤ N ∧
      lam / 2 < ‖M m' ω - M (greedyTau M N lam j ω) ω‖ := ⟨m, h1, hmN, hjump⟩
  have hdef : greedyTau M N lam (j + 1) ω = Nat.find hex := by
    dsimp only [greedyTau]
    split_ifs with h
    · rfl
    · exact False.elim (h hex)
  rw [hdef]
  exact ⟨Nat.find_min' hex ⟨h1, hmN, hjump⟩, (Nat.find_spec hex).2.2⟩

private def greedyJumpSet {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (ω : Ω) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun j =>
    lam / 2 < ‖M (greedyTau M N lam j ω) ω - M (greedyTau M N lam (j - 1) ω) ω‖

private lemma jumpCount_set_le_N {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (ω : Ω) :
    ∀ J ∈ { J : ℕ | ∃ (s t : Fin J → ℕ),
      (∀ j : Fin J, s j < t j) ∧
      (∀ j : Fin J, t j ≤ N) ∧
      (∀ (j : Fin J) (h : j.1 + 1 < J), t j ≤ s ⟨j.1 + 1, h⟩) ∧
      (∀ j : Fin J, lam < ‖M (t j) ω - M (s j) ω‖) }, J ≤ N := by
  intro J hJ
  rcases hJ with ⟨s, t, hs_lt, ht_le, h_disj, _⟩
  cases J with
  | zero => exact Nat.zero_le N
  | succ k =>
    have hstep : ∀ i (hi : i < k + 1), i + 1 ≤ t ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi
        have := hs_lt ⟨0, hi⟩
        omega
      | succ i ih =>
        intro hi
        have hi' : i < k + 1 := Nat.lt_of_succ_lt hi
        have h1 : i + 1 ≤ t ⟨i, hi'⟩ := ih hi'
        have h2 : t ⟨i, hi'⟩ ≤ s ⟨i + 1, hi⟩ := h_disj ⟨i, hi'⟩ hi
        have h3 : s ⟨i + 1, hi⟩ < t ⟨i + 1, hi⟩ := hs_lt ⟨i + 1, hi⟩
        omega
    exact (hstep k (Nat.lt_succ_self k)).trans (ht_le ⟨k, Nat.lt_succ_self k⟩)

private lemma jumpCount_le_N {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) (lam : ℝ) (ω : Ω) :
    jumpCount M N lam ω ≤ N := by
  unfold jumpCount
  have h0 : (0 : ℕ) ∈ { J : ℕ | ∃ (s t : Fin J → ℕ),
      (∀ j : Fin J, s j < t j) ∧
      (∀ j : Fin J, t j ≤ N) ∧
      (∀ (j : Fin J) (h : j.1 + 1 < J), t j ≤ s ⟨j.1 + 1, h⟩) ∧
      (∀ j : Fin J, lam < ‖M (t j) ω - M (s j) ω‖) } :=
    ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  exact csSup_le ⟨0, h0⟩ (jumpCount_set_le_N M N lam ω)

private lemma jumpCount_le_greedyJumpCard {Ω : Type*} (M : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (ω : Ω) :
    jumpCount M N lam ω ≤ (greedyJumpSet M N lam ω).card := by
  unfold jumpCount
  have h0 : (0 : ℕ) ∈ { J : ℕ | ∃ (s t : Fin J → ℕ),
      (∀ j : Fin J, s j < t j) ∧
      (∀ j : Fin J, t j ≤ N) ∧
      (∀ (j : Fin J) (h : j.1 + 1 < J), t j ≤ s ⟨j.1 + 1, h⟩) ∧
      (∀ j : Fin J, lam < ‖M (t j) ω - M (s j) ω‖) } :=
    ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  refine csSup_le ⟨0, h0⟩ fun J hJ => ?_
  rcases hJ with ⟨s, t, hs_lt, ht_le, h_disj, h_jump⟩
  have ht_le_s : ∀ (r₁ r₂ : Fin J), r₁ < r₂ → t r₁ ≤ s r₂ := by
    have hnat : ∀ a b (hb : b < J) (hab : a < b),
        t ⟨a, hab.trans hb⟩ ≤ s ⟨b, hb⟩ := by
      intro a b
      induction b with
      | zero => intro _ hab; omega
      | succ b ih =>
        intro hb hab
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hab' | rfl
        · have hb' : b < J := Nat.lt_of_succ_lt hb
          exact (ih hb' hab').trans ((hs_lt ⟨b, hb'⟩).le.trans (h_disj ⟨b, hb'⟩ hb))
        · exact h_disj ⟨a, hab.trans hb⟩ hb
    intro r₁ r₂ hlt
    exact hnat r₁.1 r₂.1 r₂.2 hlt
  have hex : ∀ r : Fin J, ∃ j, 1 ≤ j ∧ j ≤ N ∧ s r < greedyTau M N lam j ω := by
    intro r
    refine ⟨N, hN, le_rfl, ?_⟩
    rw [greedyTau_N]
    exact (hs_lt r).trans_le (ht_le r)
  let f : Fin J → ℕ := fun r => Nat.find (hex r)
  have hf_spec : ∀ r : Fin J,
      f r ∈ greedyJumpSet M N lam ω ∧ s r < greedyTau M N lam (f r) ω ∧
        greedyTau M N lam (f r) ω ≤ t r := by
    intro r
    have hspec := Nat.find_spec (hex r)
    have hf1 : 1 ≤ f r := hspec.1
    have hfN : f r ≤ N := hspec.2.1
    have hsr_lt : s r < greedyTau M N lam (f r) ω := hspec.2.2
    have hprev_le : greedyTau M N lam (f r - 1) ω ≤ s r := by
      rcases eq_or_lt_of_le hf1 with heq | hgt
      · rw [← heq]
        simp [greedyTau]
      · have hlt_find : f r - 1 < Nat.find (hex r) := by
          change f r - 1 < f r
          omega
        have hmin := Nat.find_min (hex r) hlt_find
        have h1' : 1 ≤ f r - 1 := by omega
        have hN' : f r - 1 ≤ N := by omega
        by_contra hnot
        exact hmin ⟨h1', hN', lt_of_not_ge hnot⟩
    have hf_succ : (f r - 1) + 1 = f r := by omega
    have hno_s : ‖M (s r) ω - M (greedyTau M N lam (f r - 1) ω) ω‖ ≤ lam / 2 := by
      rcases eq_or_lt_of_le hprev_le with heq | hlt
      · rw [← heq, sub_self, norm_zero]
        linarith
      · refine greedyTau_no_jump_before M N lam hlt ?_ ((hs_lt r).le.trans (ht_le r))
        rwa [hf_succ]
    have htr_jump : lam / 2 < ‖M (t r) ω - M (greedyTau M N lam (f r - 1) ω) ω‖ := by
      have htri : ‖M (t r) ω - M (s r) ω‖ ≤
          ‖M (t r) ω - M (greedyTau M N lam (f r - 1) ω) ω‖ +
            ‖M (s r) ω - M (greedyTau M N lam (f r - 1) ω) ω‖ := by
        calc ‖M (t r) ω - M (s r) ω‖
            = ‖(M (t r) ω - M (greedyTau M N lam (f r - 1) ω) ω) -
                (M (s r) ω - M (greedyTau M N lam (f r - 1) ω) ω)‖ := by congr 1; ring
          _ ≤ ‖M (t r) ω - M (greedyTau M N lam (f r - 1) ω) ω‖ +
                ‖M (s r) ω - M (greedyTau M N lam (f r - 1) ω) ω‖ := norm_sub_le _ _
      linarith [h_jump r]
    have hwit := greedyTau_witness_le M N lam (hprev_le.trans_lt (hs_lt r)) (ht_le r) htr_jump
    rw [hf_succ] at hwit
    refine ⟨?_, hsr_lt, hwit.1⟩
    simp only [greedyJumpSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hf1, hfN⟩, hwit.2⟩
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin J)) := by
    intro r₁ _ r₂ _ hfeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hf_spec r₁).2.2
      have h2 := ht_le_s r₁ r₂ hlt
      have h3 := (hf_spec r₂).2.1
      rw [hfeq] at h1
      omega
    · have h1 := (hf_spec r₂).2.2
      have h2 := ht_le_s r₂ r₁ hgt
      have h3 := (hf_spec r₁).2.1
      rw [← hfeq] at h1
      omega
  simpa using Finset.card_le_card_of_injOn f (fun r _ => (hf_spec r).1) hinj

private lemma measurableSet_greedyTau_le {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℂ}
    (hM : Martingale M ℱ P) (N : ℕ) (lam : ℝ) (j : ℕ) :
    ∀ k, MeasurableSet[ℱ k] {ω | greedyTau M N lam j ω ≤ k} := by
  induction j with
  | zero =>
    intro k
    have : {ω : Ω | greedyTau M N lam 0 ω ≤ k} = Set.univ := by
      ext ω; simp [greedyTau]
    rw [this]
    exact MeasurableSet.univ
  | succ j ih =>
    intro k
    by_cases hkN : N ≤ k
    · have : {ω : Ω | greedyTau M N lam (j + 1) ω ≤ k} = Set.univ := by
        ext ω
        simp only [Set.mem_univ, iff_true]
        exact (greedyTau_le_N M N lam (j + 1) ω).trans hkN
      rw [this]
      exact MeasurableSet.univ
    · have hk_lt_N : k < N := Nat.lt_of_not_ge hkN
      have heq_a : ∀ a ≤ k, MeasurableSet[ℱ k] {ω | greedyTau M N lam j ω = a} := by
        intro a hak
        cases a with
        | zero =>
          have : {ω : Ω | greedyTau M N lam j ω = 0} = {ω | greedyTau M N lam j ω ≤ 0} := by
            ext ω; simp
          rw [this]
          exact ℱ.mono (Nat.zero_le k) _ (ih 0)
        | succ a =>
          have : {ω : Ω | greedyTau M N lam j ω = a + 1} =
              {ω | greedyTau M N lam j ω ≤ a + 1} \ {ω | greedyTau M N lam j ω ≤ a} := by
            ext ω
            change (greedyTau M N lam j ω = a + 1) ↔
              (greedyTau M N lam j ω ≤ a + 1 ∧ ¬ greedyTau M N lam j ω ≤ a)
            omega
          rw [this]
          exact (ℱ.mono hak _ (ih (a + 1))).diff
            (ℱ.mono (Nat.le_of_succ_le hak) _ (ih a))
      have hset : {ω : Ω | greedyTau M N lam (j + 1) ω ≤ k} =
          ⋃ m ∈ Finset.Iic k, ⋃ a ∈ Finset.Iio m,
            ({ω | greedyTau M N lam j ω = a} ∩ {ω | lam / 2 < ‖M m ω - M a ω‖}) := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_Iic, Finset.mem_Iio, Set.mem_inter_iff]
        constructor
        · intro (hle : greedyTau M N lam (j + 1) ω ≤ k)
          dsimp only [greedyTau] at hle
          split_ifs at hle with hex
          · refine ⟨Nat.find hex, hle, greedyTau M N lam j ω, (Nat.find_spec hex).1, rfl, ?_⟩
            exact (Nat.find_spec hex).2.2
          · omega
        · rintro ⟨m, hmk, a, ham, htau_eq : greedyTau M N lam j ω = a,
            hjump : lam / 2 < ‖M m ω - M a ω‖⟩
          have hmN : m ≤ N := hmk.trans hk_lt_N.le
          have hlt : greedyTau M N lam j ω < m := by omega
          have hjump' : lam / 2 < ‖M m ω - M (greedyTau M N lam j ω) ω‖ := by
            rwa [htau_eq]
          exact ((greedyTau_witness_le M N lam hlt hmN hjump').1).trans hmk
      rw [hset]
      refine Finset.measurableSet_biUnion _ fun m hm => ?_
      rw [Finset.mem_Iic] at hm
      refine Finset.measurableSet_biUnion _ fun a ha => ?_
      rw [Finset.mem_Iio] at ha
      have hak : a ≤ k := ha.le.trans hm
      have hg_sm : StronglyMeasurable[ℱ k] (fun ω => ‖M m ω - M a ω‖) :=
        (((hM.stronglyMeasurable m).mono (ℱ.mono hm)).sub
          ((hM.stronglyMeasurable a).mono (ℱ.mono hak))).norm
      have hg_meas : @Measurable Ω ℝ (ℱ k) _ (fun ω => ‖M m ω - M a ω‖) :=
        hg_sm.measurable
      exact (heq_a a hak).inter (hg_meas measurableSet_Ioi)

private lemma telescope_indicator_Icc (f : ℕ → ℂ) {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (if a < m ∧ m ≤ b then f m - f (m - 1) else 0) = f b - f a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    have hzero : ∀ m ∈ Finset.Icc 1 N,
        (if 0 < m ∧ m ≤ 0 then f m - f (m - 1) else 0) = 0 := by
      intro m _
      rw [ite_eq_right_iff]
      intro ⟨h1, h2⟩
      omega
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, sub_self]
  | succ b ih =>
    rcases Nat.of_le_succ hab with hab' | rfl
    · have hbN' : b ≤ N := Nat.le_of_succ_le hbN
      have hsplit : ∀ m ∈ Finset.Icc 1 N,
          (if a < m ∧ m ≤ b + 1 then f m - f (m - 1) else 0) =
            (if a < m ∧ m ≤ b then f m - f (m - 1) else 0) +
              (if m = b + 1 then f (b + 1) - f b else 0) := by
        intro m _
        by_cases h1 : a < m ∧ m ≤ b
        · have h2 : m ≠ b + 1 := by omega
          have h3 : a < m ∧ m ≤ b + 1 := ⟨h1.1, Nat.le_succ_of_le h1.2⟩
          simp [h1, h2, h3]
        · by_cases h2 : m = b + 1
          · subst h2
            have h3 : a < b + 1 ∧ b + 1 ≤ b + 1 := ⟨Nat.lt_succ_of_le hab', le_rfl⟩
            simp [h3]
          · have h3 : ¬ (a < m ∧ m ≤ b + 1) := by omega
            simp [h1, h2, h3]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih hab' hbN']
      have hmem : b + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos b, hbN⟩
      rw [Finset.sum_ite_eq' (Finset.Icc 1 N) (b + 1) (fun _ => f (b + 1) - f b)]
      simp only [hmem, ↓reduceIte]
      ring
    · have hzero : ∀ m ∈ Finset.Icc 1 N,
          (if b + 1 < m ∧ m ≤ b + 1 then f m - f (m - 1) else 0) = 0 := by
        intro m _
        rw [ite_eq_right_iff]
        intro ⟨h1, h2⟩
        omega
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, sub_self]

/-! ### Dyadic shells, measurability, and variation bounds for Lemma 2.1(c) -/

private lemma measurable_jumpCount {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℂ}
    (hM : Martingale M ℱ P) (N : ℕ) (lam : ℝ) :
    Measurable (fun ω => (jumpCount M N lam ω : ℝ≥0∞)) := by
  have hM_meas : ∀ m, Measurable (M m) := fun m =>
    ((hM.stronglyMeasurable m).mono (ℱ.le m)).measurable
  have hset_k : ∀ k ∈ Finset.Icc 1 N, MeasurableSet {ω | k ≤ jumpCount M N lam ω} := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have heq : {ω : Ω | k ≤ jumpCount M N lam ω} =
        ⋃ (s : Fin k → Fin (N + 1)) (t : Fin k → Fin (N + 1)),
          ({ω : Ω | (∀ j : Fin k, (s j).1 < (t j).1) ∧
              ∀ (j : Fin k) (h : j.1 + 1 < k), (t j).1 ≤ (s ⟨j.1 + 1, h⟩).1} ∩
            ⋂ j : Fin k, {ω : Ω | lam < ‖M (t j).1 ω - M (s j).1 ω‖}) := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      let S := { J : ℕ | ∃ (s t : Fin J → ℕ),
        (∀ j : Fin J, s j < t j) ∧
        (∀ j : Fin J, t j ≤ N) ∧
        (∀ (j : Fin J) (h : j.1 + 1 < J), t j ≤ s ⟨j.1 + 1, h⟩) ∧
        (∀ j : Fin J, lam < ‖M (t j) ω - M (s j) ω‖) }
      have hbdd : BddAbove S := ⟨N, jumpCount_set_le_N M N lam ω⟩
      constructor
      · intro (hkle : k ≤ jumpCount M N lam ω)
        have hlt : k - 1 < sSup S := by
          change k - 1 < jumpCount M N lam ω
          omega
        have hne : S.Nonempty := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0,
          fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
        obtain ⟨J, hJS, hJgt⟩ := exists_lt_of_lt_csSup hne hlt
        have hkJ : k ≤ J := by omega
        rcases hJS with ⟨s, t, hs_lt, ht_le, h_disj, h_jump⟩
        refine ⟨fun j => ⟨s ⟨j.1, j.2.trans_le hkJ⟩,
            Nat.lt_succ_of_le ((hs_lt _).le.trans (ht_le _))⟩,
          fun j => ⟨t ⟨j.1, j.2.trans_le hkJ⟩, Nat.lt_succ_of_le (ht_le _)⟩,
          ⟨fun j => hs_lt _, fun j hj => h_disj ⟨j.1, j.2.trans_le hkJ⟩ (hj.trans_le hkJ)⟩,
          fun j => h_jump _⟩
      · rintro ⟨s, t, ⟨hs_lt, h_disj⟩ :
            (∀ j : Fin k, (s j).1 < (t j).1) ∧
              ∀ (j : Fin k) (h : j.1 + 1 < k), (t j).1 ≤ (s ⟨j.1 + 1, h⟩).1,
            h_jump⟩
        have hkS : k ∈ S := ⟨fun j => (s j).1, fun j => (t j).1, hs_lt,
          fun j => Nat.lt_succ_iff.mp (t j).2, h_disj, h_jump⟩
        exact le_csSup hbdd hkS
    rw [heq]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => ?_
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => ?_)
    exact ((hM_meas (t j).1).sub (hM_meas (s j).1)).norm measurableSet_Ioi
  have hsum_eq : (fun ω => (jumpCount M N lam ω : ℝ≥0∞)) =
      fun ω => ∑ k ∈ Finset.Icc 1 N,
        ({ω' | k ≤ jumpCount M N lam ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    ext ω
    have hleN : jumpCount M N lam ω ≤ N := jumpCount_le_N M N lam ω
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        ({ω' | k ≤ jumpCount M N lam ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω) =
          if k ≤ jumpCount M N lam ω then 1 else 0 := by
      intro k _
      by_cases hk : k ≤ jumpCount M N lam ω <;> simp [hk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.Icc 1 N).filter (fun k => k ≤ jumpCount M N lam ω) =
        Finset.Icc 1 (jumpCount M N lam ω) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    have hcard : (jumpCount M N lam ω + 1 - 1 : ℕ) = jumpCount M N lam ω := by omega
    rw [hcard]
  rw [hsum_eq]
  exact Finset.measurable_sum _ fun k hk => measurable_const.indicator (hset_k k hk)

private lemma strictMono_fin_le_N {J N : ℕ} {m : Fin (J + 1) → ℕ}
    (hmN : m (Fin.last J) ≤ N) (hmono : StrictMono m) :
    J ≤ N ∧ ∀ i : Fin (J + 1), m i ≤ N := by
  have hid : ∀ k (hk : k < J + 1), k ≤ m ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < J + 1 := Nat.lt_of_succ_lt hk
      have h1 := ih hk'
      have h2 : m ⟨k, hk'⟩ < m ⟨k + 1, hk⟩ := hmono (by exact Nat.lt_succ_self k)
      omega
  refine ⟨(hid J (Nat.lt_succ_self J)).trans hmN, fun i => ?_⟩
  exact (hmono.monotone (Fin.le_last i)).trans hmN

private lemma rVariationFin_eq_iSup_fin (r : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    rVariationFin r N a =
      ⨆ (J : Fin (N + 1)) (_ : 1 ≤ J.1) (m : Fin (J.1 + 1) → Fin (N + 1))
        (_ : StrictMono fun i => (m i).1),
        (∑ j : Fin J.1, ‖a (m j.succ).1 - a (m j.castSucc).1‖ₑ ^ r) ^ (1 / r) := by
  unfold rVariationFin
  apply le_antisymm
  · refine iSup_le fun J => iSup_le fun hJ => iSup_le fun m =>
      iSup_le fun hmN => iSup_le fun hmono => ?_
    obtain ⟨hJN, hmi⟩ := strictMono_fin_le_N hmN hmono
    let J' : Fin (N + 1) := ⟨J, Nat.lt_succ_of_le hJN⟩
    let m' : Fin (J'.1 + 1) → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmi i)⟩
    refine le_trans ?_ (le_iSup _ J')
    refine le_trans ?_ (le_iSup _ hJ)
    refine le_trans ?_ (le_iSup _ m')
    exact le_iSup (fun (_ : StrictMono fun i => (m' i).1) =>
      (∑ j : Fin J'.1, ‖a (m' j.succ).1 - a (m' j.castSucc).1‖ₑ ^ r) ^ (1 / r)) hmono
  · refine iSup_le fun J' => iSup_le fun hJ => iSup_le fun m' => iSup_le fun hmono => ?_
    let m : Fin (J'.1 + 1) → ℕ := fun i => (m' i).1
    have hmN : m (Fin.last J'.1) ≤ N := Nat.lt_succ_iff.mp (m' (Fin.last J'.1)).2
    refine le_trans ?_ (le_iSup _ J'.1)
    refine le_trans ?_ (le_iSup _ hJ)
    refine le_trans ?_ (le_iSup _ m)
    refine le_trans ?_ (le_iSup _ hmN)
    exact le_iSup (fun (_ : StrictMono m) =>
      (∑ j : Fin J'.1, ‖a (m j.succ) - a (m j.castSucc)‖ₑ ^ r) ^ (1 / r)) hmono

private lemma measurable_rVariationFin {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℂ}
    (hM : Martingale M ℱ P) (r : ℝ) (N : ℕ) :
    Measurable (fun ω => rVariationFin r N (fun m => M m ω)) := by
  have hM_meas : ∀ m, Measurable (M m) := fun m =>
    ((hM.stronglyMeasurable m).mono (ℱ.le m)).measurable
  simp_rw [rVariationFin_eq_iSup_fin]
  refine Measurable.iSup fun J => Measurable.iSup fun _ =>
    Measurable.iSup fun m => Measurable.iSup fun _ => ?_
  refine (Finset.measurable_sum _ fun j _ => ?_).pow_const (1 / r)
  exact (((hM_meas (m j.succ).1).sub (hM_meas (m j.castSucc).1)).eNorm).pow_const r

private lemma rVariationFin_ne_top {Ω : Type*} (M : ℕ → Ω → ℂ) (N : ℕ) {r : ℝ} (hr : 0 < r)
    (ω : Ω) : rVariationFin r N (fun m => M m ω) ≠ ⊤ := by
  let B : ℝ≥0∞ := ((N : ℝ≥0∞) * ENNReal.ofReal ((2 * peakNorm M N ω) ^ r)) ^ (1 / r)
  have hB_lt : B < ⊤ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) ENNReal.ofReal_lt_top).ne
  refine ne_of_lt (lt_of_le_of_lt ?_ hB_lt)
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun _ => iSup_le fun m =>
    iSup_le fun hmN => iSup_le fun hmono => ?_
  obtain ⟨hJN, hmi⟩ := strictMono_fin_le_N hmN hmono
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      ‖M (m j.succ) ω - M (m j.castSucc) ω‖ₑ ^ r ≤
        ENNReal.ofReal ((2 * peakNorm M N ω) ^ r) := by
    intro j _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le)
    calc ‖M (m j.succ) ω - M (m j.castSucc) ω‖
        ≤ ‖M (m j.succ) ω‖ + ‖M (m j.castSucc) ω‖ := norm_sub_le _ _
      _ ≤ peakNorm M N ω + peakNorm M N ω :=
          add_le_add (norm_le_peakNorm M N _ (hmi j.succ) ω)
            (norm_le_peakNorm M N _ (hmi j.castSucc) ω)
      _ = 2 * peakNorm M N ω := by ring
  calc ∑ j : Fin J, ‖M (m j.succ) ω - M (m j.castSucc) ω‖ₑ ^ r
      ≤ ∑ _j : Fin J, ENNReal.ofReal ((2 * peakNorm M N ω) ^ r) := Finset.sum_le_sum hterm
    _ = (J : ℝ≥0∞) * ENNReal.ofReal ((2 * peakNorm M N ω) ^ r) := by
        simp
    _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ((2 * peakNorm M N ω) ^ r) := by
        gcongr

private lemma shell_card_le_jumpCount {Ω : Type*} (M : ℕ → Ω → ℂ) {J N : ℕ}
    {m : Fin (J + 1) → ℕ} (hmN : m (Fin.last J) ≤ N) (hmono : StrictMono m)
    (lam : ℝ) (ω : Ω) (F : Finset (Fin J))
    (hF : ∀ j ∈ F, lam < ‖M (m j.succ) ω - M (m j.castSucc) ω‖) :
    F.card ≤ jumpCount M N lam ω := by
  let K := F.card
  let e : Fin K ↪o Fin J := F.orderEmbOfFin rfl
  let s : Fin K → ℕ := fun i => m (e i).castSucc
  let t : Fin K → ℕ := fun i => m (e i).succ
  obtain ⟨_, hmi⟩ := strictMono_fin_le_N hmN hmono
  have hmem : K ∈ { J' : ℕ | ∃ (s' t' : Fin J' → ℕ),
      (∀ j : Fin J', s' j < t' j) ∧
      (∀ j : Fin J', t' j ≤ N) ∧
      (∀ (j : Fin J') (h : j.1 + 1 < J'), t' j ≤ s' ⟨j.1 + 1, h⟩) ∧
      (∀ j : Fin J', lam < ‖M (t' j) ω - M (s' j) ω‖) } := by
    refine ⟨s, t, fun _ => hmono Fin.castSucc_lt_succ,
      fun i => hmi (e i).succ, ?_, fun i => hF (e i) (Finset.orderEmbOfFin_mem F rfl i)⟩
    intro i hi
    have hlt : i < (⟨i.1 + 1, hi⟩ : Fin K) := Nat.lt_succ_self i.1
    have helt : e i < e ⟨i.1 + 1, hi⟩ := e.strictMono hlt
    have hle_fin : (e i).succ ≤ (e ⟨i.1 + 1, hi⟩).castSucc := helt
    exact hmono.monotone hle_fin
  exact le_csSup ⟨N, jumpCount_set_le_N M N lam ω⟩ hmem

private lemma markov_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c) {f : Ω → ℝ≥0∞}
    (hle : ∀ ω ∈ S, ENNReal.ofReal c ≤ f ω) :
    P S ≤ ENNReal.ofReal (c⁻¹) * ∫⁻ ω, f ω ∂P := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal c * P S ≤ ∫⁻ ω, f ω ∂P := by
    calc ENNReal.ofReal c * P S
        = ∫⁻ _ in S, ENNReal.ofReal c ∂P := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ ω in S, f ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hS] with ω hω using hle ω hω
      _ ≤ ∫⁻ ω, f ω ∂P := lintegral_mono' Measure.restrict_le_self le_rfl
  calc P S
      = ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) * P S := by
          rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * P S) := mul_assoc _ _ _
    _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ ω, f ω ∂P := mul_le_mul_right hmul _
    _ = ENNReal.ofReal (c⁻¹) * ∫⁻ ω, f ω ∂P := by
          rw [ENNReal.ofReal_inv_of_pos hc]

private lemma lepingleConst_nonneg {r : ℝ} (hr : 2 < r) : 0 ≤ lepingleConst r := by
  unfold lepingleConst
  have hden : 0 < (2 : ℝ) ^ (r - 2) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) :=
      Real.one_lt_rpow one_lt_two (by linarith : (0 : ℝ) < r - 2)
    linarith
  positivity

end Helpers

/-- **Lemma 2.1(a):** Doob's `L²` maximal inequality and orthogonal increment identity
for complex-valued discrete `L²` martingales with `M_0 = 0`. -/
theorem lemma_2_1_a {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    (hL2 : ∀ m ≤ N, MemLp (M m) 2 P) :
    (∫⁻ ω, martingaleMax M N ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤
      2 * (∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ∧
    (∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P) =
      ∑ m ∈ Finset.Icc 1 N, ∫⁻ ω, ‖M m ω - M (m - 1) ω‖ₑ ^ (2 : ℝ) ∂P := by
  have _ := hN
  refine ⟨?_, ?_⟩
  · have h4 : (4 : ℝ≥0∞) ^ ((1 : ℝ) / 2) = 2 := by
      have : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) := by norm_num
      rw [this, ← ENNReal.rpow_mul]
      norm_num
    calc (∫⁻ ω, martingaleMax M N ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2)
        ≤ (4 * ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (lintegral_martingaleMax_sq_le hM hL2) (by positivity)
      _ = 2 * (∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), h4]
  · rw [lintegral_enorm_sq_eq (hL2 N le_rfl), martingale_diff_orthog hM hM0 hL2,
      ENNReal.ofReal_sum_of_nonneg (fun m _ => integral_nonneg fun _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hdm_L2 : MemLp (fun ω => M m ω - M (m - 1) ω) 2 P :=
      (hL2 m hm.2).sub (hL2 (m - 1) ((Nat.sub_le m 1).trans hm.2))
    exact (lintegral_enorm_sq_eq hdm_L2).symm

/-- **Lemma 2.1(b):** `L²` disjoint-interval jump inequality
`λ² E[N_λ(M)] ≤ 4 ‖M_N‖_{L²}²` for every `λ > 0`. -/
theorem lemma_2_1_b {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    (hL2 : ∀ m ≤ N, MemLp (M m) 2 P) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (lam ^ 2) * ∫⁻ ω, (jumpCount M N lam ω : ℝ≥0∞) ∂P ≤
      4 * ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P := by
  let τ := greedyTau M N lam
  let A : ℕ → ℕ → Set Ω := fun j m => {ω | τ (j - 1) ω < m ∧ m ≤ τ j ω}
  let d : ℕ → Ω → ℂ := fun m ω => M m ω - M (m - 1) ω
  let D : ℕ → Ω → ℂ := fun j ω => M (τ j ω) ω - M (τ (j - 1) ω) ω
  have hA_meas : ∀ j m, 1 ≤ m → MeasurableSet[ℱ (m - 1)] (A j m) := by
    intro j m hm1
    have hset : A j m = {ω | τ (j - 1) ω ≤ m - 1} \ {ω | τ j ω ≤ m - 1} := by
      ext ω
      change (τ (j - 1) ω < m ∧ m ≤ τ j ω) ↔
        (τ (j - 1) ω ≤ m - 1 ∧ ¬ τ j ω ≤ m - 1)
      omega
    rw [hset]
    exact (measurableSet_greedyTau_le hM N lam (j - 1) (m - 1)).diff
      (measurableSet_greedyTau_le hM N lam j (m - 1))
  have hd_meas : ∀ m, StronglyMeasurable[ℱ m] (d m) := fun m =>
    (hM.stronglyMeasurable m).sub
      ((hM.stronglyMeasurable (m - 1)).mono (ℱ.mono (Nat.sub_le m 1)))
  have hd_L2 : ∀ m ≤ N, MemLp (d m) 2 P := fun m hmN =>
    (hL2 m hmN).sub (hL2 (m - 1) ((Nat.sub_le m 1).trans hmN))
  have hd_cond : ∀ m, P[d m | ℱ (m - 1)] =ᵐ[P] 0 := by
    intro m
    change P[M m - M (m - 1) | ℱ (m - 1)] =ᵐ[P] 0
    have h2 : P[M (m - 1) | ℱ (m - 1)] = M (m - 1) :=
      condExp_of_stronglyMeasurable (ℱ.le (m - 1)) (hM.stronglyMeasurable (m - 1))
        (hM.integrable (m - 1))
    filter_upwards [condExp_sub (hM.integrable m) (hM.integrable (m - 1)) (ℱ (m - 1)),
      hM.condExp_ae_eq (Nat.sub_le m 1)] with ω hsub h1
    simp [hsub, h1, h2]
  have hD_tele : ∀ j, 1 ≤ j → ∀ ω, D j ω = ∑ m ∈ Finset.Icc 1 N, (A j m).indicator (d m) ω := by
    intro j _ ω
    have hle : τ (j - 1) ω ≤ τ j ω := by
      have hsucc : (j - 1) + 1 = j := by omega
      simpa only [hsucc] using greedyTau_le_succ M N lam (j - 1) ω
    have hbN : τ j ω ≤ N := greedyTau_le_N M N lam j ω
    have hind : ∀ m ∈ Finset.Icc 1 N,
        (A j m).indicator (d m) ω =
          if τ (j - 1) ω < m ∧ m ≤ τ j ω then M m ω - M (m - 1) ω else 0 := by
      intro m _
      simp [A, d, Set.indicator_apply]
    rw [Finset.sum_congr rfl hind]
    exact (telescope_indicator_Icc (fun m => M m ω) hle hbN).symm
  have hD_props : ∀ j ∈ Finset.Icc 1 N,
      MemLp (D j) 2 P ∧
        ∫ ω, ‖D j ω‖ ^ 2 ∂P = ∑ m ∈ Finset.Icc 1 N, ∫ ω, ‖(A j m).indicator (d m) ω‖ ^ 2 ∂P := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let δ : ℕ → Ω → ℂ := fun m => (A j m).indicator (d m)
    have hδ_meas : ∀ m, 1 ≤ m → m ≤ N → StronglyMeasurable[ℱ m] (δ m) := by
      intro m hm1 _
      exact (hd_meas m).indicator (ℱ.mono (Nat.sub_le m 1) _ (hA_meas j m hm1))
    have hδ_L2 : ∀ m, 1 ≤ m → m ≤ N → MemLp (δ m) 2 P := by
      intro m hm1 hmN
      exact (hd_L2 m hmN).indicator ((ℱ.le (m - 1) _ (hA_meas j m hm1)).nullMeasurableSet)
    have hδ_cond : ∀ m, 1 ≤ m → m ≤ N → P[δ m | ℱ (m - 1)] =ᵐ[P] 0 := by
      intro m hm1 _
      have hd_int : Integrable (d m) P := (hM.integrable m).sub (hM.integrable (m - 1))
      filter_upwards [condExp_indicator hd_int (hA_meas j m hm1), hd_cond m] with ω h1 h2
      simp [δ, h1, h2]
    obtain ⟨_, hS_L2, hS_orth⟩ := sum_Icc_orthog_aux hδ_meas hδ_L2 hδ_cond N le_rfl
    have hDeq : D j = fun ω => ∑ m ∈ Finset.Icc 1 N, δ m ω := funext (hD_tele j hj.1)
    rw [hDeq]
    exact ⟨hS_L2, hS_orth⟩
  have hsum_D_le : ∑ j ∈ Finset.Icc 1 N, ∫ ω, ‖D j ω‖ ^ 2 ∂P ≤ ∫ ω, ‖M N ω‖ ^ 2 ∂P := by
    have hswap : ∑ j ∈ Finset.Icc 1 N, ∫ ω, ‖D j ω‖ ^ 2 ∂P =
        ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∫ ω, ‖(A j m).indicator (d m) ω‖ ^ 2 ∂P := by
      rw [Finset.sum_congr rfl (fun j hj => (hD_props j hj).2), Finset.sum_comm]
    rw [hswap, martingale_diff_orthog hM hM0 hL2]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hint_j : ∀ j ∈ Finset.Icc 1 N,
        Integrable (fun ω => ‖(A j m).indicator (d m) ω‖ ^ 2) P := by
      intro j _
      exact integrable_norm_sq_of_memLp_two
        ((hd_L2 m hm.2).indicator ((ℱ.le (m - 1) _ (hA_meas j m hm.1)).nullMeasurableSet))
    rw [← integral_finsetSum (Finset.Icc 1 N) hint_j]
    refine integral_mono (integrable_finsetSum _ hint_j)
      (integrable_norm_sq_of_memLp_two (hd_L2 m hm.2)) fun ω => ?_
    have hdisj : ((Finset.Icc 1 N).filter (fun j => ω ∈ A j m)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      rw [Finset.mem_filter] at hj₁ hj₂
      have h1 : τ (j₁ - 1) ω < m ∧ m ≤ τ j₁ ω := hj₁.2
      have h2 : τ (j₂ - 1) ω < m ∧ m ≤ τ j₂ ω := hj₂.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmono : τ j₁ ω ≤ τ (j₂ - 1) ω := greedyTau_mono M N lam ω (by omega)
        omega
      · have hmono : τ j₂ ω ≤ τ (j₁ - 1) ω := greedyTau_mono M N lam ω (by omega)
        omega
    have hsum_ind : ∑ j ∈ Finset.Icc 1 N, ‖(A j m).indicator (d m) ω‖ ^ 2 =
        (((Finset.Icc 1 N).filter (fun j => ω ∈ A j m)).card : ℝ) * ‖d m ω‖ ^ 2 := by
      have hterm : ∀ j ∈ Finset.Icc 1 N,
          ‖(A j m).indicator (d m) ω‖ ^ 2 = if ω ∈ A j m then ‖d m ω‖ ^ 2 else 0 := by
        intro j _
        by_cases hω : ω ∈ A j m <;> simp [hω]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ind]
    have hcard_le : (((Finset.Icc 1 N).filter (fun j => ω ∈ A j m)).card : ℝ) ≤ 1 := by
      exact_mod_cast hdisj
    nlinarith [sq_nonneg ‖d m ω‖]
  have hpw_enn : ∀ ω,
      ENNReal.ofReal (lam ^ 2) * (jumpCount M N lam ω : ℝ≥0∞) ≤
        4 * ∑ j ∈ Finset.Icc 1 N, ‖D j ω‖ₑ ^ (2 : ℝ) := by
    intro ω
    have hcard : (jumpCount M N lam ω : ℝ≥0∞) ≤ ((greedyJumpSet M N lam ω).card : ℝ≥0∞) := by
      exact_mod_cast jumpCount_le_greedyJumpCard M hN hlam ω
    have hlam4 : ENNReal.ofReal (lam ^ 2) = 4 * ENNReal.ofReal ((lam / 2) ^ 2) := by
      have : lam ^ 2 = 4 * (lam / 2) ^ 2 := by ring
      rw [this, ENNReal.ofReal_mul (by positivity)]
      norm_num
    have hsum_le : ENNReal.ofReal ((lam / 2) ^ 2) * ((greedyJumpSet M N lam ω).card : ℝ≥0∞) ≤
        ∑ j ∈ Finset.Icc 1 N, ‖D j ω‖ₑ ^ (2 : ℝ) := by
      have hconst : ENNReal.ofReal ((lam / 2) ^ 2) * ((greedyJumpSet M N lam ω).card : ℝ≥0∞) =
          ∑ _j ∈ greedyJumpSet M N lam ω, ENNReal.ofReal ((lam / 2) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst]
      calc ∑ _j ∈ greedyJumpSet M N lam ω, ENNReal.ofReal ((lam / 2) ^ 2)
          ≤ ∑ j ∈ greedyJumpSet M N lam ω, ‖D j ω‖ₑ ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [greedyJumpSet, Finset.mem_filter] at hj
            rw [enorm_sq_eq_ofReal]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hj.2.le)
        _ ≤ ∑ j ∈ Finset.Icc 1 N, ‖D j ω‖ₑ ^ (2 : ℝ) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc ENNReal.ofReal (lam ^ 2) * (jumpCount M N lam ω : ℝ≥0∞)
        ≤ ENNReal.ofReal (lam ^ 2) * ((greedyJumpSet M N lam ω).card : ℝ≥0∞) :=
          mul_le_mul_right hcard _
      _ = 4 * (ENNReal.ofReal ((lam / 2) ^ 2) * ((greedyJumpSet M N lam ω).card : ℝ≥0∞)) := by
          rw [hlam4, mul_assoc]
      _ ≤ 4 * ∑ j ∈ Finset.Icc 1 N, ‖D j ω‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_right hsum_le _
  have hD_aemeas : ∀ j ∈ Finset.Icc 1 N, AEMeasurable (fun ω => ‖D j ω‖ₑ ^ (2 : ℝ)) P := by
    intro j hj
    exact ((hD_props j hj).1.aestronglyMeasurable.eNorm).pow_const (2 : ℝ)
  calc ENNReal.ofReal (lam ^ 2) * ∫⁻ ω, (jumpCount M N lam ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ENNReal.ofReal (lam ^ 2) * (jumpCount M N lam ω : ℝ≥0∞) ∂P :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ω, 4 * ∑ j ∈ Finset.Icc 1 N, ‖D j ω‖ₑ ^ (2 : ℝ) ∂P :=
        lintegral_mono hpw_enn
    _ = 4 * ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω, ‖D j ω‖ₑ ^ (2 : ℝ) ∂P := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum' _ hD_aemeas]
    _ = 4 * ENNReal.ofReal (∑ j ∈ Finset.Icc 1 N, ∫ ω, ‖D j ω‖ ^ 2 ∂P) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun _ => sq_nonneg _)]
        congr 1
        exact Finset.sum_congr rfl fun j hj => lintegral_enorm_sq_eq (hD_props j hj).1
    _ ≤ 4 * ENNReal.ofReal (∫ ω, ‖M N ω‖ ^ 2 ∂P) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum_D_le) _
    _ = 4 * ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P := by
        rw [lintegral_enorm_sq_eq (hL2 N le_rfl)]

/-- **Lemma 2.1(c):** Weak-`L²` and `L¹` Lépingle `r`-variation inequalities (`r > 2`)
with explicit constant `C_r = 16 + 4 · 2^{2r} / (2^{r-2} - 1)`. -/
theorem lemma_2_1_c {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {M : ℕ → Ω → ℂ} (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    (hL2 : ∀ m ≤ N, MemLp (M m) 2 P) {r : ℝ} (hr : 2 < r) :
    (∀ α : ℝ, 0 < α →
      P { ω | ENNReal.ofReal α < rVariationFin r N (fun m => M m ω) } ≤
        ENNReal.ofReal (lepingleConst r / α ^ 2) * ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P) ∧
    (∫⁻ ω, rVariationFin r N (fun m => M m ω) ∂P ≤
      ENNReal.ofReal (1 + lepingleConst r) *
        (∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2)) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  let V : Ω → ℝ≥0∞ := fun ω => rVariationFin r N (fun m => M m ω)
  let I : ℝ≥0∞ := ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂P
  have hV_meas : Measurable V := measurable_rVariationFin hM r N
  have hMmax_meas : Measurable (martingaleMax M N) := by
    unfold martingaleMax
    exact Measurable.iSup fun m =>
      (((hM.stronglyMeasurable m.1).mono (ℱ.le m.1)).measurable).eNorm
  have hweak : ∀ α : ℝ, 0 < α →
      P { ω | ENNReal.ofReal α < V ω } ≤ ENNReal.ofReal (lepingleConst r / α ^ 2) * I := by
    intro α hα
    let E₁ : Set Ω := { ω | ENNReal.ofReal (α / 2) < martingaleMax M N ω }
    let E₂ : Set Ω := { ω | martingaleMax M N ω ≤ ENNReal.ofReal (α / 2) ∧
        ENNReal.ofReal α < V ω }
    have hE₁_meas : MeasurableSet E₁ := hMmax_meas measurableSet_Ioi
    have hE₂_meas : MeasurableSet E₂ :=
      (hMmax_meas measurableSet_Iic).inter (hV_meas measurableSet_Ioi)
    have hcov : { ω | ENNReal.ofReal α < V ω } ⊆ E₁ ∪ E₂ := by
      intro ω hω
      rcases lt_or_ge (ENNReal.ofReal (α / 2)) (martingaleMax M N ω) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨h2, hω⟩
    have hPE₁ : P E₁ ≤ ENNReal.ofReal (16 / α ^ 2) * I := by
      have hmark := markov_ennreal (P := P) hE₁_meas (sq_pos_of_pos (half_pos hα))
        (f := fun ω => martingaleMax M N ω ^ (2 : ℝ)) fun ω hω => by
          rw [← Real.rpow_two,
            ← ENNReal.ofReal_rpow_of_nonneg (half_pos hα).le (by positivity)]
          exact ENNReal.rpow_le_rpow hω.le (by positivity)
      calc P E₁
          ≤ ENNReal.ofReal (((α / 2) ^ 2)⁻¹) * ∫⁻ ω, martingaleMax M N ω ^ (2 : ℝ) ∂P := hmark
        _ ≤ ENNReal.ofReal (((α / 2) ^ 2)⁻¹) * (4 * I) :=
            mul_le_mul_right (lintegral_martingaleMax_sq_le hM hL2) _
        _ = ENNReal.ofReal (16 / α ^ 2) * I := by
            have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
            rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
    let C₂ : ℝ := (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1)
    have hPE₂ : P E₂ ≤ ENNReal.ofReal (C₂ / α ^ 2) * I := by
      let k₀ : ℤ := ⌈Real.logb 2 α⌉ - 1
      have hk₀_lt : (2 : ℝ) ^ (k₀ : ℝ) < α := by
        have h1 : (k₀ : ℝ) < Real.logb 2 α := by
          dsimp only [k₀]
          push_cast
          linarith [Int.ceil_lt_add_one (Real.logb 2 α)]
        calc (2 : ℝ) ^ (k₀ : ℝ) < (2 : ℝ) ^ (Real.logb 2 α) :=
              (Real.rpow_lt_rpow_left_iff one_lt_two).mpr h1
          _ = α := Real.rpow_logb two_pos one_lt_two.ne' hα
      let c_n : ℕ → ℝ := fun n => ((2 : ℝ) ^ ((k₀ : ℝ) - (n : ℝ) + 1)) ^ r
      let lam_n : ℕ → ℝ := fun n => (2 : ℝ) ^ ((k₀ : ℝ) - (n : ℝ))
      let Φ : Ω → ℝ≥0∞ := fun ω =>
        ∑' n : ℕ, ENNReal.ofReal (c_n n) * (jumpCount M N (lam_n n) ω : ℝ≥0∞)
      have hpw_E₂ : ∀ ω ∈ E₂, ENNReal.ofReal (α ^ r) ≤ Φ ω := by
        intro ω ⟨hmax_le, hV_gt⟩
        have hpeak_le : peakNorm M N ω ≤ α / 2 := by
          rw [← ofReal_peakNorm_eq_martingaleMax] at hmax_le
          exact (ENNReal.ofReal_le_ofReal_iff (half_pos hα).le).mp hmax_le
        unfold V rVariationFin at hV_gt
        simp only [lt_iSup_iff] at hV_gt
        rcases hV_gt with ⟨J, hJ, m, hmN, hmono, hsum_gt⟩
        obtain ⟨_, hmi⟩ := strictMono_fin_le_N hmN hmono
        let Δ : Fin J → ℝ := fun j => ‖M (m j.succ) ω - M (m j.castSucc) ω‖
        have hΔ_le : ∀ j : Fin J, Δ j ≤ α := by
          intro j
          calc ‖M (m j.succ) ω - M (m j.castSucc) ω‖
              ≤ ‖M (m j.succ) ω‖ + ‖M (m j.castSucc) ω‖ := norm_sub_le _ _
            _ ≤ peakNorm M N ω + peakNorm M N ω :=
                add_le_add (norm_le_peakNorm M N _ (hmi j.succ) ω)
                  (norm_le_peakNorm M N _ (hmi j.castSucc) ω)
            _ ≤ α / 2 + α / 2 := add_le_add hpeak_le hpeak_le
            _ = α := add_halves α
        have hsum_real_gt : α ^ r < ∑ j : Fin J, (Δ j) ^ r := by
          have heq_sum : ∑ j : Fin J, ‖M (m j.succ) ω - M (m j.castSucc) ω‖ₑ ^ r =
              ENNReal.ofReal (∑ j : Fin J, (Δ j) ^ r) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (norm_nonneg _) r)]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
          rw [heq_sum, ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) r) (by positivity)]
            at hsum_gt
          have hlt_pow : α < (∑ j : Fin J, (Δ j) ^ r) ^ (1 / r) :=
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα.le).mp hsum_gt
          calc α ^ r < ((∑ j : Fin J, (Δ j) ^ r) ^ (1 / r)) ^ r :=
                Real.rpow_lt_rpow hα.le hlt_pow hr0
            _ = ∑ j : Fin J, (Δ j) ^ r := by
                rw [← Real.rpow_mul
                  (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) r),
                  one_div_mul_cancel hr0.ne', Real.rpow_one]
        let F : ℕ → Finset (Fin J) := fun n =>
          Finset.univ.filter fun j => lam_n n < Δ j ∧ Δ j ≤ (2 : ℝ) ^ ((k₀ : ℝ) - (n : ℝ) + 1)
        let n_of : Fin J → ℕ := fun j =>
          if 0 < Δ j then (k₀ - (⌈Real.logb 2 (Δ j)⌉ - 1)).toNat else 0
        let M_max : ℕ := (Finset.univ.sup n_of) + 1
        have hj_shell : ∀ j : Fin J, 0 < Δ j →
            n_of j ∈ Finset.range M_max ∧ j ∈ F (n_of j) := by
          intro j hj_pos
          have hn_lt : n_of j < M_max :=
            Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))
          refine ⟨Finset.mem_range.mpr hn_lt, ?_⟩
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          let kj : ℤ := ⌈Real.logb 2 (Δ j)⌉ - 1
          have hkj_le : kj ≤ k₀ := by
            have hlog_le : Real.logb 2 (Δ j) ≤ Real.logb 2 α :=
              Real.logb_le_logb_of_le one_lt_two hj_pos (hΔ_le j)
            have hceil_le : ⌈Real.logb 2 (Δ j)⌉ ≤ ⌈Real.logb 2 α⌉ := Int.ceil_mono hlog_le
            dsimp only [kj, k₀]
            omega
          have hn_eq : (n_of j : ℤ) = k₀ - kj := by
            dsimp only [n_of, kj]
            simp only [hj_pos, ↓reduceIte]
            exact Int.toNat_of_nonneg (by omega)
          have hexp_eq : (k₀ : ℝ) - (n_of j : ℝ) = (kj : ℝ) := by
            have : (n_of j : ℝ) = ((n_of j : ℤ) : ℝ) := by norm_cast
            rw [this, hn_eq]
            push_cast
            ring
          dsimp only [lam_n]
          rw [hexp_eq]
          constructor
          · have h1 : (kj : ℝ) < Real.logb 2 (Δ j) := by
              dsimp only [kj]; push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 (Δ j))]
            calc (2 : ℝ) ^ (kj : ℝ) < (2 : ℝ) ^ (Real.logb 2 (Δ j)) :=
                  (Real.rpow_lt_rpow_left_iff one_lt_two).mpr h1
              _ = Δ j := Real.rpow_logb two_pos one_lt_two.ne' hj_pos
          · have h2 : Real.logb 2 (Δ j) ≤ (kj : ℝ) + 1 := by
              dsimp only [kj]; push_cast; linarith [Int.le_ceil (Real.logb 2 (Δ j))]
            calc Δ j = (2 : ℝ) ^ (Real.logb 2 (Δ j)) :=
                  (Real.rpow_logb two_pos one_lt_two.ne' hj_pos).symm
              _ ≤ (2 : ℝ) ^ ((kj : ℝ) + 1) :=
                  (Real.rpow_le_rpow_left_iff one_lt_two).mpr h2
        have hsum_shells : ∑ j : Fin J, (Δ j) ^ r ≤
            ∑ n ∈ Finset.range M_max, ((F n).card : ℝ) * c_n n := by
          have hpw_j : ∀ j ∈ (Finset.univ : Finset (Fin J)),
              (Δ j) ^ r ≤ ∑ n ∈ Finset.range M_max, if j ∈ F n then c_n n else 0 := by
            intro j _
            rcases eq_or_lt_of_le (norm_nonneg (M (m j.succ) ω - M (m j.castSucc) ω)) with h0 | hpos
            · have hΔ0 : Δ j = 0 := h0.symm
              rw [hΔ0, Real.zero_rpow hr0.ne']
              exact Finset.sum_nonneg fun n _ => by
                split_ifs <;> positivity
            · obtain ⟨hmem_r, hmem_F⟩ := hj_shell j hpos
              have hle_c : (Δ j) ^ r ≤ c_n (n_of j) := by
                simp only [F, Finset.mem_filter] at hmem_F
                exact Real.rpow_le_rpow hpos.le hmem_F.2.2 hr0.le
              calc (Δ j) ^ r ≤ if j ∈ F (n_of j) then c_n (n_of j) else 0 := by
                    simp only [hmem_F, ↓reduceIte]; exact hle_c
                _ ≤ ∑ n ∈ Finset.range M_max, if j ∈ F n then c_n n else 0 :=
                    Finset.single_le_sum (f := fun n => if j ∈ F n then c_n n else 0)
                      (fun n _ => by split_ifs <;> positivity) hmem_r
          calc ∑ j : Fin J, (Δ j) ^ r
              ≤ ∑ j : Fin J, ∑ n ∈ Finset.range M_max, if j ∈ F n then c_n n else 0 :=
                Finset.sum_le_sum hpw_j
            _ = ∑ n ∈ Finset.range M_max, ∑ j : Fin J, if j ∈ F n then c_n n else 0 :=
                Finset.sum_comm
            _ = ∑ n ∈ Finset.range M_max, ((F n).card : ℝ) * c_n n := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [← Finset.sum_filter]
                have hfilt : (Finset.univ : Finset (Fin J)).filter (· ∈ F n) = F n := by
                  ext j; simp
                rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        calc ENNReal.ofReal (α ^ r)
            ≤ ENNReal.ofReal (∑ n ∈ Finset.range M_max, ((F n).card : ℝ) * c_n n) :=
              ENNReal.ofReal_le_ofReal (hsum_real_gt.le.trans hsum_shells)
          _ = ∑ n ∈ Finset.range M_max, ENNReal.ofReal (c_n n) * ((F n).card : ℝ≥0∞) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [mul_comm ((F n).card : ℝ), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_natCast]
          _ ≤ ∑ n ∈ Finset.range M_max,
                ENNReal.ofReal (c_n n) * (jumpCount M N (lam_n n) ω : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun n _ => mul_le_mul_right ?_ _
              exact_mod_cast shell_card_le_jumpCount M hmN hmono (lam_n n) ω (F n) fun j hj => by
                simp only [F, Finset.mem_filter] at hj
                exact hj.2.1
          _ ≤ Φ ω := sum_le_tsum (Finset.range M_max)
      have hΦ_int : ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal (C₂ * α ^ (r - 2)) * I := by
        have hmeas_n : ∀ n : ℕ,
            AEMeasurable (fun ω => ENNReal.ofReal (c_n n) *
              (jumpCount M N (lam_n n) ω : ℝ≥0∞)) P :=
          fun n => (measurable_const.mul (measurable_jumpCount hM N (lam_n n))).aemeasurable
        rw [lintegral_tsum hmeas_n]
        let q : ℝ := (2 : ℝ) ^ (-(r - 2))
        have hq_nn : 0 ≤ q := Real.rpow_nonneg two_pos.le _
        have hq_lt1 : q < 1 := by
          dsimp only [q]
          exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
        have hterm_le : ∀ n : ℕ,
            ∫⁻ ω, ENNReal.ofReal (c_n n) * (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P ≤
              ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n) * I := by
          intro n
          have hlam_pos : 0 < lam_n n := Real.rpow_pos_of_pos two_pos _
          have hb := lemma_2_1_b hN hM hM0 hL2 hlam_pos
          have hlam_sq0 : ENNReal.ofReal ((lam_n n) ^ 2) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hlam_pos)).ne'
          have hlam_sq_top : ENNReal.ofReal ((lam_n n) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
          have hjc_le : ∫⁻ ω, (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P ≤
              ENNReal.ofReal (4 / (lam_n n) ^ 2) * I := by
            calc ∫⁻ ω, (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P
                = ((ENNReal.ofReal ((lam_n n) ^ 2))⁻¹ * ENNReal.ofReal ((lam_n n) ^ 2)) *
                    ∫⁻ ω, (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P := by
                    rw [ENNReal.inv_mul_cancel hlam_sq0 hlam_sq_top, one_mul]
              _ = (ENNReal.ofReal ((lam_n n) ^ 2))⁻¹ *
                    (ENNReal.ofReal ((lam_n n) ^ 2) *
                      ∫⁻ ω, (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P) := mul_assoc _ _ _
              _ ≤ (ENNReal.ofReal ((lam_n n) ^ 2))⁻¹ * (4 * I) := mul_le_mul_right hb _
              _ = ENNReal.ofReal (4 / (lam_n n) ^ 2) * I := by
                    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
                    rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hlam_pos), h4, ← mul_assoc,
                      ← ENNReal.ofReal_mul (by positivity)]
                    congr 2
                    ring
          have halg : c_n n * (4 / (lam_n n) ^ 2) =
              4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n := by
            dsimp only [c_n, lam_n, q]
            rw [← Real.rpow_two ((2 : ℝ) ^ ((k₀ : ℝ) - (n : ℝ))),
              ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(r - 2))) n, ← Real.rpow_mul two_pos.le]
            have hdiv : (2 : ℝ) ^ (((k₀ : ℝ) - (n : ℝ) + 1) * r) *
                (4 / (2 : ℝ) ^ (((k₀ : ℝ) - (n : ℝ)) * 2)) =
                4 * ((2 : ℝ) ^ (((k₀ : ℝ) - (n : ℝ) + 1) * r) /
                  (2 : ℝ) ^ (((k₀ : ℝ) - (n : ℝ)) * 2)) := by ring
            rw [hdiv, ← Real.rpow_sub two_pos, mul_assoc (4 : ℝ), mul_assoc (4 : ℝ),
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 2
            ring
          calc ∫⁻ ω, ENNReal.ofReal (c_n n) * (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P
              = ENNReal.ofReal (c_n n) * ∫⁻ ω, (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (c_n n) * (ENNReal.ofReal (4 / (lam_n n) ^ 2) * I) :=
                mul_le_mul_right hjc_le _
            _ = ENNReal.ofReal (c_n n * (4 / (lam_n n) ^ 2)) * I := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n) * I := by
                rw [halg]
        have hgeom_only : Summable (fun n : ℕ => q ^ n) :=
          summable_geometric_of_lt_one hq_nn hq_lt1
        have hgeom_sum : Summable (fun n : ℕ =>
            4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n) :=
          hgeom_only.mul_left _
        have htsum_bound : (∑' n : ℕ,
            4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n) ≤ C₂ * α ^ (r - 2) := by
          rw [hgeom_only.tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
          have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow one_lt_two hr2
          have hden_pos : 0 < (2 : ℝ) ^ (r - 2) - 1 := by linarith
          have h1mr : (1 - q)⁻¹ = (2 : ℝ) ^ (r - 2) / ((2 : ℝ) ^ (r - 2) - 1) := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.rpow_pos_of_pos two_pos _
            have hq_inv : q = ((2 : ℝ) ^ (r - 2))⁻¹ := Real.rpow_neg two_pos.le (r - 2)
            rw [hq_inv]
            field_simp [h2pos.ne', hden_pos.ne']
          rw [h1mr]
          have hk0_pow : (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) ≤ α ^ (r - 2) := by
            rw [Real.rpow_mul two_pos.le]
            exact Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le hk₀_lt.le hr2.le
          have h2r_le : (2 : ℝ) ^ r * (2 : ℝ) ^ (r - 2) ≤ (2 : ℝ) ^ (2 * r) := by
            rw [← Real.rpow_add two_pos]
            exact (Real.rpow_le_rpow_left_iff one_lt_two).mpr (by linarith)
          dsimp only [C₂]
          calc 4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) *
                ((2 : ℝ) ^ (r - 2) / ((2 : ℝ) ^ (r - 2) - 1))
              = (4 * ((2 : ℝ) ^ r * (2 : ℝ) ^ (r - 2)) * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2))) /
                  ((2 : ℝ) ^ (r - 2) - 1) := by ring
            _ ≤ (4 * (2 : ℝ) ^ (2 * r) * α ^ (r - 2)) / ((2 : ℝ) ^ (r - 2) - 1) := by
                refine div_le_div_of_nonneg_right ?_ hden_pos.le
                have h4_le : 4 * ((2 : ℝ) ^ r * (2 : ℝ) ^ (r - 2)) ≤ 4 * (2 : ℝ) ^ (2 * r) := by
                  linarith
                exact mul_le_mul h4_le hk0_pow (by positivity) (by positivity)
            _ = (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) * α ^ (r - 2) := by ring
        calc ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (c_n n) * (jumpCount M N (lam_n n) ω : ℝ≥0∞) ∂P
            ≤ ∑' n : ℕ,
                ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n) * I :=
              tsum_le_tsum hterm_le
          _ = (∑' n : ℕ,
                ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n)) * I :=
              ENNReal.tsum_mul_right
          _ = ENNReal.ofReal (∑' n : ℕ,
                4 * (2 : ℝ) ^ r * (2 : ℝ) ^ ((k₀ : ℝ) * (r - 2)) * q ^ n) * I := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom_sum]
          _ ≤ ENNReal.ofReal (C₂ * α ^ (r - 2)) * I :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal htsum_bound) I
      have hmark₂ := markov_ennreal (P := P) hE₂_meas (Real.rpow_pos_of_pos hα r) hpw_E₂
      have hC₂_nn : 0 ≤ C₂ := by
        dsimp only [C₂]
        have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow one_lt_two hr2
        have hden : 0 < (2 : ℝ) ^ (r - 2) - 1 := by linarith
        positivity
      calc P E₂
          ≤ ENNReal.ofReal ((α ^ r)⁻¹) * ∫⁻ ω, Φ ω ∂P := hmark₂
        _ ≤ ENNReal.ofReal ((α ^ r)⁻¹) * (ENNReal.ofReal (C₂ * α ^ (r - 2)) * I) :=
            mul_le_mul_right hΦ_int _
        _ = ENNReal.ofReal ((α ^ r)⁻¹ * (C₂ * α ^ (r - 2))) * I := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (C₂ / α ^ 2) * I := by
            congr 2
            have hpow : (α ^ r)⁻¹ * α ^ (r - 2) = (α ^ 2)⁻¹ := by
              rw [mul_comm, ← div_eq_mul_inv, ← Real.rpow_sub hα,
                show r - 2 - r = -(2 : ℝ) by ring, Real.rpow_neg hα.le, Real.rpow_two]
            calc (α ^ r)⁻¹ * (C₂ * α ^ (r - 2))
                = C₂ * ((α ^ r)⁻¹ * α ^ (r - 2)) := by ring
              _ = C₂ * (α ^ 2)⁻¹ := by rw [hpow]
              _ = C₂ / α ^ 2 := by ring
    have hC₂_nn : 0 ≤ C₂ := by
      dsimp only [C₂]
      have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow one_lt_two hr2
      have hden : 0 < (2 : ℝ) ^ (r - 2) - 1 := by linarith
      positivity
    calc P { ω | ENNReal.ofReal α < V ω }
        ≤ P (E₁ ∪ E₂) := measure_mono hcov
      _ ≤ P E₁ + P E₂ := measure_union_le E₁ E₂
      _ ≤ ENNReal.ofReal (16 / α ^ 2) * I + ENNReal.ofReal (C₂ / α ^ 2) * I :=
          add_le_add hPE₁ hPE₂
      _ = (ENNReal.ofReal (16 / α ^ 2) + ENNReal.ofReal (C₂ / α ^ 2)) * I := (add_mul _ _ _).symm
      _ = ENNReal.ofReal (lepingleConst r / α ^ 2) * I := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          unfold lepingleConst
          dsimp only [C₂]
          ring
  refine ⟨hweak, ?_⟩
  let v : Ω → ℝ := fun ω => (V ω).toReal
  have hv_meas : Measurable v := hV_meas.ennreal_toReal
  have hV_eq : ∀ ω, ENNReal.ofReal (v ω) = V ω :=
    fun ω => ENNReal.ofReal_toReal (rVariationFin_ne_top M N hr0 ω)
  have hlayer : ∫⁻ ω, V ω ∂P = ∫⁻ α in Set.Ioi (0 : ℝ), P { ω | ENNReal.ofReal α < V ω } := by
    calc ∫⁻ ω, V ω ∂P
        = ∫⁻ ω, ENNReal.ofReal (v ω) ∂P := by simp_rw [hV_eq]
      _ = ∫⁻ α in Set.Ioi (0 : ℝ), P { ω | α < v ω } :=
          lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
            hv_meas.aemeasurable
      _ = ∫⁻ α in Set.Ioi (0 : ℝ), P { ω | ENNReal.ofReal α < V ω } := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
          rw [Set.mem_Ioi] at hα
          congr 1
          ext ω
          change (α < v ω) ↔ (ENNReal.ofReal α < V ω)
          rw [← hV_eq ω, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα.le]
  rw [hlayer]
  have hI_lt_top : I < ⊤ := by
    dsimp only [I]
    rw [lintegral_enorm_sq_eq (hL2 N le_rfl)]
    exact ENNReal.ofReal_lt_top
  by_cases hI0 : I = 0
  · have hzero : ∫⁻ α in Set.Ioi (0 : ℝ), P { ω | ENNReal.ofReal α < V ω } = 0 := by
      have hcongr : ∫⁻ α in Set.Ioi (0 : ℝ), P { ω | ENNReal.ofReal α < V ω } =
          ∫⁻ _α in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
        have hle := hweak α hα
        rw [hI0, mul_zero] at hle
        exact le_antisymm hle zero_le
      rw [hcongr, lintegral_zero]
    rw [hzero]
    exact zero_le
  · let S : ℝ≥0∞ := I ^ ((1 : ℝ) / 2)
    have hS0 : S ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_lt_top.ne).ne'
    have hStop : S < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_lt_top.ne
    let A : ℝ := S.toReal
    have hA_pos : 0 < A := ENNReal.toReal_pos hS0 hStop.ne
    have hA_ofReal : ENNReal.ofReal A = S := ENNReal.ofReal_toReal hStop.ne
    have hA_sq : ENNReal.ofReal (A ^ 2) = I := by
      rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hA_pos.le (by positivity), hA_ofReal]
      dsimp only [S]
      rw [← ENNReal.rpow_mul]
      norm_num
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 A ∪ Set.Ioi A := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        rcases le_or_gt x A with hle | hgt
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr hgt
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact hA_pos.trans hx
    have hdisj : Disjoint (Set.Ioc 0 A) (Set.Ioi A) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => hx1.2.not_gt hx2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : ∫⁻ α in Set.Ioc 0 A, P { ω | ENNReal.ofReal α < V ω } ≤ ENNReal.ofReal A := by
      calc ∫⁻ α in Set.Ioc 0 A, P { ω | ENNReal.ofReal α < V ω }
          ≤ ∫⁻ _α in Set.Ioc 0 A, (1 : ℝ≥0∞) := lintegral_mono fun _ => prob_le_one
        _ = ENNReal.ofReal A := by
            rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
    have hCr_nn : 0 ≤ lepingleConst r := lepingleConst_nonneg hr
    have hpart2 : ∫⁻ α in Set.Ioi A, P { ω | ENNReal.ofReal α < V ω } ≤
        ENNReal.ofReal (lepingleConst r * A) := by
      have hmono : ∫⁻ α in Set.Ioi A, P { ω | ENNReal.ofReal α < V ω } ≤
          ∫⁻ α in Set.Ioi A,
            ENNReal.ofReal (lepingleConst r * A ^ 2) * ENNReal.ofReal (α ^ (-2 : ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
        rw [Set.mem_Ioi] at hα
        have hα_pos : 0 < α := hA_pos.trans hα
        calc P { ω | ENNReal.ofReal α < V ω }
            ≤ ENNReal.ofReal (lepingleConst r / α ^ 2) * I := hweak α hα_pos
          _ = ENNReal.ofReal (lepingleConst r / α ^ 2) * ENNReal.ofReal (A ^ 2) := by rw [hA_sq]
          _ = ENNReal.ofReal ((lepingleConst r / α ^ 2) * A ^ 2) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal ((lepingleConst r * A ^ 2) * α ^ (-2 : ℝ)) := by
              congr 1
              rw [Real.rpow_neg hα_pos.le, Real.rpow_two]
              ring
          _ = ENNReal.ofReal (lepingleConst r * A ^ 2) * ENNReal.ofReal (α ^ (-2 : ℝ)) :=
              ENNReal.ofReal_mul (by positivity)
      have hrpow_int : IntegrableOn (fun α : ℝ => α ^ (-2 : ℝ)) (Set.Ioi A) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hA_pos
      have hrpow_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi A)] fun α : ℝ => α ^ (-2 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
        exact Real.rpow_nonneg (hA_pos.trans hα).le _
      have hlint_rpow : ∫⁻ α in Set.Ioi A, ENNReal.ofReal (α ^ (-2 : ℝ)) =
          ENNReal.ofReal (A⁻¹) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hrpow_int hrpow_ae_nn,
          integral_Ioi_rpow_of_lt (by norm_num) hA_pos]
        congr 1
        have : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [this, Real.rpow_neg_one]
        ring
      calc ∫⁻ α in Set.Ioi A, P { ω | ENNReal.ofReal α < V ω }
          ≤ ∫⁻ α in Set.Ioi A,
              ENNReal.ofReal (lepingleConst r * A ^ 2) * ENNReal.ofReal (α ^ (-2 : ℝ)) := hmono
        _ = ENNReal.ofReal (lepingleConst r * A ^ 2) *
              ∫⁻ α in Set.Ioi A, ENNReal.ofReal (α ^ (-2 : ℝ)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (lepingleConst r * A ^ 2) * ENNReal.ofReal (A⁻¹) := by
            rw [hlint_rpow]
        _ = ENNReal.ofReal ((lepingleConst r * A ^ 2) * A⁻¹) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (lepingleConst r * A) := by
            congr 1
            field_simp [hA_pos.ne']
    calc (∫⁻ α in Set.Ioc 0 A, P { ω | ENNReal.ofReal α < V ω }) +
          (∫⁻ α in Set.Ioi A, P { ω | ENNReal.ofReal α < V ω })
        ≤ ENNReal.ofReal A + ENNReal.ofReal (lepingleConst r * A) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (A + lepingleConst r * A) :=
          (ENNReal.ofReal_add hA_pos.le (by positivity)).symm
      _ = ENNReal.ofReal ((1 + lepingleConst r) * A) := by
          congr 1; ring
      _ = ENNReal.ofReal (1 + lepingleConst r) * S := by
          rw [ENNReal.ofReal_mul (by positivity), hA_ofReal]

end MultilinearErgodic
end
