-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import MultilinearErgodic.Engines.Lepingle
public import MultilinearErgodic.Core.Shells
public import MultilinearErgodic.Core.PolySep
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Theorem 1.2: Pointwise Convergence and r-Variation for k-Linear Polynomial Ergodic Singular Integrals

Proves all three parts (a), (b), (c) of Theorem 1.2 from Lemmas 2.1, 3.1, and 3.2:
- (a) μ-a.e. and L² convergence of `H_R^+` and `H_R^-` (hence `H_R`), plus the L² maximal
  bound `‖sup_{R ≥ 1} |H_R^±|‖_{L²} ≤ C(k, P) C_K ∏ ‖f_j‖_{𝒟_log^2}`;
- (b) For every `r > 2`, L¹ `r`-variation bound `E[‖(H_R^±)_{R ≥ 1}‖_{V^r}] ≤ C(r, k, P) C_K ∏ ‖f_j‖_{𝒟_log^2}`
  and `‖(H_R)_{R ≥ 1}‖_{V^r} < ∞` μ-a.e.;
- (c) Raw principal-value `k`-linear ergodic Hilbert transform on `K`-systems with odd kernel `K`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-! ### 1. Measure Preservation of Iterates and Reduction of `HMinus` to `HPlus` -/

private lemma measurePreserving_iterNatEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    ∀ m : ℕ, MeasurePreserving (iterNatEquiv T m) μ μ
  | 0 => MeasurePreserving.id μ
  | m + 1 => hT.comp (measurePreserving_iterNatEquiv hT m)

private lemma measurePreserving_iterEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (iterEquiv T n) μ μ := by
  cases n with
  | ofNat m => exact measurePreserving_iterNatEquiv hT m
  | negSucc m => exact measurePreserving_iterNatEquiv (hT.symm T) (m + 1)

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma HPlus_eq_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) :
    HPlus F P K f R x =
      ∑ n ∈ Finset.Icc (1 : ℕ) R, K (n : ℤ) * deltaTerm F P f (n : ℤ) x := by
  simp [HPlus, HPlusMod, ePhase_zero]

private lemma HMinus_eq_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) :
    HMinus F P K f R x =
      ∑ n ∈ Finset.Icc (1 : ℕ) R, K (-(n : ℤ)) * deltaTerm F P f (-(n : ℤ)) x := by
  simp [HMinus, HMinusMod, ePhase_zero]

private def negPoly {k : ℕ} (P : Fin k → Polynomial ℚ) : Fin k → Polynomial ℚ :=
  fun j => (P j).comp (-Polynomial.X)

private def negKernel (K : ℤ → ℂ) : ℤ → ℂ :=
  fun n => K (-n)

private lemma eval_negPoly {k : ℕ} (P : Fin k → Polynomial ℚ) (j : Fin k) (n : ℤ) :
    (negPoly P j).eval (n : ℚ) = (P j).eval ((-n : ℤ) : ℚ) := by
  simp [negPoly, Polynomial.eval_comp]

private lemma evalInt_negPoly {k : ℕ} (P : Fin k → Polynomial ℚ) (j : Fin k) (n : ℤ) :
    evalInt (negPoly P j) n = evalInt (P j) (-n) := by
  simp [evalInt, eval_negPoly]

private lemma isAdmissiblePoly_negPoly {k : ℕ} {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) : IsAdmissiblePoly (negPoly P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j n
    rw [eval_negPoly]
    exact hP.1 j (-n)
  · intro j
    change 1 ≤ ((P j).comp (-Polynomial.X)).natDegree
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hP.2.1 j
  · intro i j hij
    have hsub : negPoly P i - negPoly P j = (P i - P j).comp (-Polynomial.X) := by
      simp [negPoly, Polynomial.sub_comp]
    rw [hsub, Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hP.2.2 i j hij

private lemma isSizeOneKernel_negKernel {K : ℤ → ℂ} {CK : ℝ}
    (hK : IsSizeOneKernel K CK) : IsSizeOneKernel (negKernel K) CK := by
  refine ⟨hK.1, fun n hn => ?_⟩
  have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
  have h := hK.2 (-n) hneg
  simpa [negKernel, Int.cast_neg, abs_neg] using h

private lemma HMinus_eq_HPlus_neg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) :
    HMinus F P K f R x = HPlus F (negPoly P) (negKernel K) f R x := by
  rw [HMinus_eq_sum, HPlus_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [negKernel, deltaTerm, evalInt_negPoly]

/-! ### 2. Minkowski Helpers, `rVariation` Calculus, Measurability, and Cauchy Criterion -/

private lemma lintegral_L2_finset_sum_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (g : ι → X → ℝ≥0∞) (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    (∫⁻ x, (∑ i ∈ s, g i x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∑ i ∈ s, (∫⁻ x, g i x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    have ha_m : AEMeasurable (g a) μ := hg a (Finset.mem_cons_self a s)
    have hs_m : ∀ i ∈ s, AEMeasurable (g i) μ :=
      fun i hi => hg i (Finset.mem_cons_of_mem hi)
    have hsum_m : AEMeasurable (fun x => ∑ i ∈ s, g i x) μ :=
      s.aemeasurable_fun_sum hs_m
    simp_rw [Finset.sum_cons]
    calc
      (∫⁻ x, (g a x + ∑ i ∈ s, g i x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ (∫⁻ x, g a x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) +
              (∫⁻ x, (∑ i ∈ s, g i x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
        ENNReal.lintegral_Lp_add_le ha_m hsum_m (by norm_num)
      _ ≤ (∫⁻ x, g a x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) +
            ∑ i ∈ s, (∫⁻ x, g i x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
        add_le_add le_rfl (ih hs_m)

private lemma rpow_iSup_nat {u : ℕ → ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (⨆ N : ℕ, u N) ^ p = ⨆ N : ℕ, (u N) ^ p := by
  apply le_antisymm
  · by_cases htop : (⨆ N : ℕ, (u N) ^ p) = ⊤
    · rw [htop]; exact le_top
    · have hp_inv : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
      calc
        (⨆ N : ℕ, u N) ^ p ≤ (((⨆ N : ℕ, (u N) ^ p) ^ (1 / p))) ^ p := by
          refine ENNReal.rpow_le_rpow (iSup_le fun N => ?_) hp.le
          calc
            u N = ((u N) ^ p) ^ (1 / p) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
            _ ≤ (⨆ M : ℕ, (u M) ^ p) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (le_iSup (fun M => (u M) ^ p) N) hp_inv
        _ = ⨆ N : ℕ, (u N) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · exact iSup_le fun N => ENNReal.rpow_le_rpow (le_iSup u N) hp.le

private lemma lintegral_L2_tsum_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ L, AEMeasurable (g L) μ) :
    (∫⁻ x, (∑' L : ℕ, g L x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∑' L : ℕ, (∫⁻ x, g L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  have hsup : ∀ x, (∑' L : ℕ, g L x) ^ (2 : ℝ) =
      ⨆ N : ℕ, (∑ L ∈ Finset.range N, g L x) ^ (2 : ℝ) := by
    intro x
    rw [ENNReal.tsum_eq_iSup_nat, rpow_iSup_nat (by norm_num)]
  simp_rw [hsup]
  have hm_N : ∀ N : ℕ, AEMeasurable (fun x => (∑ L ∈ Finset.range N, g L x) ^ (2 : ℝ)) μ :=
    fun N => ((Finset.range N).aemeasurable_fun_sum (fun L _ => hg L)).pow_const _
  have hmono_N : Monotone (fun (N : ℕ) x => (∑ L ∈ Finset.range N, g L x) ^ (2 : ℝ)) := by
    intro N₁ N₂ hle x
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hle)) (by norm_num)
  rw [lintegral_iSup' hm_N (ae_of_all μ fun x N₁ N₂ hle => hmono_N hle x)]
  rw [rpow_iSup_nat (by norm_num)]
  refine iSup_le fun N => ?_
  calc
    (∫⁻ x, (∑ L ∈ Finset.range N, g L x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
        ≤ ∑ L ∈ Finset.range N, (∫⁻ x, g L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
      lintegral_L2_finset_sum_le (Finset.range N) g (fun L _ => hg L)
    _ ≤ ∑' L : ℕ, (∫⁻ x, g L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
      sum_le_tsum (Finset.range N)

private lemma lintegral_le_L2_of_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (g : X → ℝ≥0∞) (hg : AEMeasurable g μ) :
    ∫⁻ x, g x ∂μ ≤ (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg aemeasurable_const
    (g := fun _ => (1 : ℝ≥0∞))
  simpa using h

private lemma enorm_Lp_le_L1 {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑ j ∈ s, u j ^ r) ^ (1 / r) ≤ ∑ j ∈ s, u j := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_inv_pos : 0 < 1 / r := one_div_pos.mpr hr_pos
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ENNReal.zero_rpow_of_pos hr_inv_pos]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    by_cases htop : ∑ j ∈ s, u j = ⊤
    · rw [htop, add_top]; exact le_top
    by_cases hatop : u a = ⊤
    · rw [hatop, top_add]; exact le_top
    set S := u a + ∑ j ∈ s, u j
    by_cases hS0 : S = 0
    · have hua0 : u a = 0 := le_antisymm ((le_add_right le_rfl).trans hS0.le) zero_le
      have hs0 : ∑ j ∈ s, u j = 0 := le_antisymm ((le_add_left le_rfl).trans hS0.le) zero_le
      have hs_r : (∑ j ∈ s, u j ^ r) ^ (1 / r) = 0 := le_antisymm (ih.trans hs0.le) zero_le
      have hsr0 : ∑ j ∈ s, u j ^ r = 0 := by
        calc
          ∑ j ∈ s, u j ^ r = ((∑ j ∈ s, u j ^ r) ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
          _ = 0 := by rw [hs_r, ENNReal.zero_rpow_of_pos hr_pos]
      rw [hua0, ENNReal.zero_rpow_of_pos hr_pos, hsr0, add_zero,
        ENNReal.zero_rpow_of_pos hr_inv_pos]
      exact zero_le
    · have h1 : u a ^ r + (∑ j ∈ s, u j) ^ r ≤ S ^ r := by
        have hle1 : u a ≤ S := le_add_right le_rfl
        have hle2 : ∑ j ∈ s, u j ≤ S := le_add_left le_rfl
        have hr1 : r = 1 + (r - 1) := by ring
        have hr_sub : 0 ≤ r - 1 := sub_nonneg.mpr hr
        calc
          u a ^ r + (∑ j ∈ s, u j) ^ r
              = u a * u a ^ (r - 1) + (∑ j ∈ s, u j) * (∑ j ∈ s, u j) ^ (r - 1) := by
                conv_lhs =>
                  rw [hr1, ENNReal.rpow_add_of_nonneg 1 (r - 1) zero_le_one hr_sub,
                    ENNReal.rpow_add_of_nonneg 1 (r - 1) zero_le_one hr_sub,
                    ENNReal.rpow_one, ENNReal.rpow_one]
          _ ≤ u a * S ^ (r - 1) + (∑ j ∈ s, u j) * S ^ (r - 1) :=
            add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow hle1 hr_sub) _)
              (mul_le_mul_right (ENNReal.rpow_le_rpow hle2 hr_sub) _)
          _ = S * S ^ (r - 1) := (add_mul _ _ _).symm
          _ = S ^ r := by
            conv_rhs =>
              rw [hr1, ENNReal.rpow_add_of_nonneg 1 (r - 1) zero_le_one hr_sub, ENNReal.rpow_one]
      have h2 : ∑ j ∈ s, u j ^ r ≤ (∑ j ∈ s, u j) ^ r := by
        calc
          ∑ j ∈ s, u j ^ r = ((∑ j ∈ s, u j ^ r) ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
          _ ≤ (∑ j ∈ s, u j) ^ r := ENNReal.rpow_le_rpow ih hr_pos.le
      calc
        (u a ^ r + ∑ j ∈ s, u j ^ r) ^ (1 / r)
            ≤ (S ^ r) ^ (1 / r) :=
              ENNReal.rpow_le_rpow ((add_le_add le_rfl h2).trans h1) hr_inv_pos.le
        _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]

private lemma rVariation_zero {r : ℝ} (hr : 0 < r) :
    rVariation r (fun _ => (0 : ℂ)) = 0 := by
  unfold rVariation
  have h1 : 0 < 1 / r := one_div_pos.mpr hr
  refine le_antisymm ?_ zero_le
  refine iSup_le fun J => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
  simp only [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr, Finset.sum_const_zero,
    ENNReal.zero_rpow_of_pos h1, le_rfl]

private lemma rVariation_const_mul {r : ℝ} (hr : 0 < r) (c : ℂ) (a : ℕ → ℂ) :
    rVariation r (fun R => c * a R) = ‖c‖ₑ * rVariation r a := by
  have hr_inv : 0 < 1 / r := one_div_pos.mpr hr
  unfold rVariation
  simp_rw [← mul_sub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← Finset.mul_sum,
    ENNReal.mul_rpow_of_nonneg _ _ hr_inv.le, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne',
    ENNReal.rpow_one]
  simp_rw [ENNReal.mul_iSup]

private lemma rVariation_add_le {r : ℝ} (hr : 1 ≤ r) (a b : ℕ → ℂ) :
    rVariation r (fun R => a R + b R) ≤ rVariation r a + rVariation r b := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_inv : 0 ≤ 1 / r := one_div_nonneg.mpr hr_pos.le
  unfold rVariation
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 => iSup_le fun hR => ?_
  calc
    (∑ j : Fin J, ‖(a (R j.succ) + b (R j.succ)) - (a (R j.castSucc) + b (R j.castSucc))‖ₑ ^ r) ^ (1 / r)
        ≤ (∑ j : Fin J, (‖a (R j.succ) - a (R j.castSucc)‖ₑ +
            ‖b (R j.succ) - b (R j.castSucc)‖ₑ) ^ r) ^ (1 / r) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => ?_) hr_inv
          refine ENNReal.rpow_le_rpow ?_ hr_pos.le
          have heq : (a (R j.succ) + b (R j.succ)) - (a (R j.castSucc) + b (R j.castSucc)) =
              (a (R j.succ) - a (R j.castSucc)) + (b (R j.succ) - b (R j.castSucc)) := by ring
          rw [heq]
          exact eNorm_add_le _ _
    _ ≤ (∑ j : Fin J, ‖a (R j.succ) - a (R j.castSucc)‖ₑ ^ r) ^ (1 / r) +
          (∑ j : Fin J, ‖b (R j.succ) - b (R j.castSucc)‖ₑ ^ r) ^ (1 / r) :=
      ENNReal.Lp_add_le Finset.univ _ _ hr
    _ ≤ rVariation r a + rVariation r b := by
      refine add_le_add ?_ ?_
      · exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le R <|
          le_iSup_of_le hR0 <| le_iSup_of_le hR le_rfl
      · exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le R <|
          le_iSup_of_le hR0 <| le_iSup_of_le hR le_rfl

private lemma rVariation_finset_sum_le {ι : Type*} {r : ℝ} (hr : 1 ≤ r)
    (s : Finset ι) (a : ι → ℕ → ℂ) :
    rVariation r (fun R => ∑ i ∈ s, a i R) ≤ ∑ i ∈ s, rVariation r (a i) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  induction s using Finset.cons_induction with
  | empty => simp [rVariation_zero hr_pos]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (rVariation_add_le hr (a i) (fun R => ∑ j ∈ s, a j R)).trans (add_le_add le_rfl ih)

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (g : ι → ℝ≥0∞)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma rVariation_le_tsum_of_tendsto {r : ℝ} (hr : 1 ≤ r)
    (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    (htend : ∀ R : ℕ, 1 ≤ R → Tendsto (fun N : ℕ => ∑ L ∈ Finset.range N, a L R) atTop (𝓝 (b R))) :
    rVariation r b ≤ ∑' L : ℕ, rVariation r (a L) := by
  unfold rVariation
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 => iSup_le fun hR => ?_
  have hR_ge1 : ∀ t : Fin (J + 1), 1 ≤ R t := fun t =>
    hR0.trans (hR.monotone (Fin.zero_le t))
  have hconv : Tendsto (fun N : ℕ =>
      (∑ j : Fin J, ‖(∑ L ∈ Finset.range N, a L (R j.succ)) -
        (∑ L ∈ Finset.range N, a L (R j.castSucc))‖ₑ ^ r) ^ (1 / r))
      atTop (𝓝 ((∑ j : Fin J, ‖b (R j.succ) - b (R j.castSucc)‖ₑ ^ r) ^ (1 / r))) := by
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    refine tendsto_finset_sum_ennreal Finset.univ _ _ fun j _ => ?_
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    exact (continuous_eNorm.tendsto _).comp
      ((htend (R j.succ) (hR_ge1 j.succ)).sub (htend (R j.castSucc) (hR_ge1 j.castSucc)))
  refine le_of_tendsto' hconv fun N => ?_
  have hpart : (∑ j : Fin J, ‖(∑ L ∈ Finset.range N, a L (R j.succ)) -
        (∑ L ∈ Finset.range N, a L (R j.castSucc))‖ₑ ^ r) ^ (1 / r) ≤
      rVariation r (fun m => ∑ L ∈ Finset.range N, a L m) := by
    unfold rVariation
    exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le R <|
      le_iSup_of_le hR0 <| le_iSup_of_le hR le_rfl
  calc
    (∑ j : Fin J, ‖(∑ L ∈ Finset.range N, a L (R j.succ)) -
        (∑ L ∈ Finset.range N, a L (R j.castSucc))‖ₑ ^ r) ^ (1 / r)
        ≤ rVariation r (fun m => ∑ L ∈ Finset.range N, a L m) := hpart
    _ ≤ ∑ L ∈ Finset.range N, rVariation r (a L) :=
      rVariation_finset_sum_le hr (Finset.range N) a
    _ ≤ ∑' L : ℕ, rVariation r (a L) :=
      sum_le_tsum (Finset.range N)

private lemma aemeasurable_rVariation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : ℝ) (a : ℕ → X → ℂ) (ha : ∀ R : ℕ, AEStronglyMeasurable (a R) μ) :
    AEMeasurable (fun x => rVariation r (fun R => a R x)) μ := by
  unfold rVariation
  refine AEMeasurable.iSup fun J => AEMeasurable.iSup fun _ =>
    AEMeasurable.iSup fun R => AEMeasurable.iSup fun _ => AEMeasurable.iSup fun _ => ?_
  refine (Finset.univ.aemeasurable_fun_sum fun j _ => ?_).pow_const _
  exact ((ha (R j.succ)).sub (ha (R j.castSucc))).eNorm.pow_const _

private lemma aemeasurable_rVariationFin {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : ℝ) (N : ℕ) (a : ℕ → X → ℂ) (ha : ∀ m : ℕ, AEStronglyMeasurable (a m) μ) :
    AEMeasurable (fun x => rVariationFin r N (fun m => a m x)) μ := by
  unfold rVariationFin
  refine AEMeasurable.iSup fun J => AEMeasurable.iSup fun _ =>
    AEMeasurable.iSup fun m => AEMeasurable.iSup fun _ => AEMeasurable.iSup fun _ => ?_
  refine (Finset.univ.aemeasurable_fun_sum fun j _ => ?_).pow_const _
  exact ((ha (m j.succ)).sub (ha (m j.castSucc))).eNorm.pow_const _

private lemma aemeasurable_martingaleMax {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (M : ℕ → X → ℂ) (N : ℕ) (hM : ∀ m : ℕ, AEStronglyMeasurable (M m) μ) :
    AEMeasurable (martingaleMax M N) μ := by
  unfold martingaleMax
  exact AEMeasurable.iSup fun m => (hM m.1).eNorm

private lemma aemeasurable_iSup_ge_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : ℕ → X → ℂ) (ha : ∀ R : ℕ, AEStronglyMeasurable (a R) μ) :
    AEMeasurable (fun x => ⨆ R : {R : ℕ // 1 ≤ R}, ‖a R.1 x‖ₑ) μ :=
  AEMeasurable.iSup fun R => (ha R.1).eNorm

private lemma rVariationFin_mono_N {r : ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (a : ℕ → ℂ) :
    rVariationFin r N₁ a ≤ rVariationFin r N₂ a := by
  unfold rVariationFin
  refine iSup_mono fun J => iSup_mono fun _ => iSup_mono fun m => ?_
  refine iSup_le fun hm => le_iSup_of_le (hm.trans hN) le_rfl

/-- Any monotone (not necessarily strictly monotone) partition up to `N` is bounded by
`rVariationFin r N a`. -/
private lemma rVariationFin_le_of_monotone {r : ℝ} (hr : 0 < r) {N : ℕ} (a : ℕ → ℂ) :
    ∀ (J : ℕ) (q : Fin (J + 1) → ℕ), Monotone q → q (Fin.last J) ≤ N →
      (∑ j : Fin J, ‖a (q j.succ) - a (q j.castSucc)‖ₑ ^ r) ^ (1 / r) ≤ rVariationFin r N a := by
  intro J
  induction J with
  | zero =>
    intro q _ _
    have h1 : 0 < 1 / r := one_div_pos.mpr hr
    rw [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.zero_rpow_of_pos h1]
    exact zero_le
  | succ J₀ ih =>
    intro q hmono hlast
    by_cases hstrict : StrictMono q
    · unfold rVariationFin
      exact le_iSup_of_le (J₀ + 1) <| le_iSup_of_le (Nat.succ_pos J₀) <|
        le_iSup_of_le q <| le_iSup_of_le hlast <| le_iSup_of_le hstrict le_rfl
    · have hex : ∃ i : Fin (J₀ + 1), q i.castSucc = q i.succ := by
        by_contra hno
        apply hstrict
        refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
        have hne : q i.castSucc ≠ q i.succ := fun heq => hno ⟨i, heq⟩
        exact lt_of_le_of_ne (hmono (Fin.castSucc_le_succ i)) hne
      rcases hex with ⟨i, hi_eq⟩
      let q' : Fin (J₀ + 1) → ℕ := q ∘ i.castSucc.succAbove
      have hq'_mono : Monotone q' := hmono.comp (Fin.strictMono_succAbove _).monotone
      have hq'_last : q' (Fin.last J₀) ≤ N := by
        change q (i.castSucc.succAbove (Fin.last J₀)) ≤ N
        have hlt : i.castSucc < (Fin.last J₀).succ := by
          rw [Fin.succ_last]
          exact Fin.castSucc_lt_last i
        rw [Fin.succAbove_of_lt_succ _ _ hlt, Fin.succ_last]
        exact hlast
      have hsum_eq : (∑ j : Fin (J₀ + 1), ‖a (q j.succ) - a (q j.castSucc)‖ₑ ^ r) =
          (∑ j : Fin J₀, ‖a (q' j.succ) - a (q' j.castSucc)‖ₑ ^ r) := by
        rw [Fin.sum_univ_succAbove _ i]
        have hzero : ‖a (q i.succ) - a (q i.castSucc)‖ₑ ^ r = 0 := by
          rw [hi_eq, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
        dsimp only [q', Function.comp_apply]
        by_cases hji : j.1 < i.1
        · have h1 : i.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt i j (show j.castSucc < i from hji)
          rw [h1]
          have h2 : i.castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc.castSucc < i.castSucc from hji)
          rw [h2]
          by_cases hjeq : j.1 + 1 = i.1
          · have h4 : i.castSucc ≤ j.succ.castSucc := show i.1 ≤ j.1 + 1 by omega
            rw [Fin.succAbove_of_le_castSucc _ _ h4]
            have h5 : j.succ.succ = i.succ := Fin.ext (by change j.1 + 2 = i.1 + 1; omega)
            have h6 : j.castSucc.succ = i.castSucc := Fin.ext hjeq
            rw [h5, h6, hi_eq]
          · have hlt2 : j.succ.castSucc < i.castSucc := show j.1 + 1 < i.1 by omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]
            rfl
        · have hge : i.1 ≤ j.1 := not_lt.mp hji
          have h1 : i.succAbove j = j.succ :=
            Fin.succAbove_of_le_castSucc i j (show i ≤ j.castSucc from hge)
          rw [h1]
          have h2 : i.castSucc.succAbove j.castSucc = j.castSucc.succ :=
            Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ j.castSucc.castSucc from hge)
          have h3 : i.castSucc.succAbove j.succ = j.succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ j.succ.castSucc by change i.1 ≤ j.1 + 1; omega)
          rw [h2, h3]
          rfl
      rw [hsum_eq]
      exact ih q' hq'_mono hq'_last

/-- Reversed martingale difference invariance of `rVariationFin`: if `u s = z N - z (N - s)` for
`0 ≤ s ≤ N`, then `rVariationFin r N u ≤ rVariationFin r N z`. -/
private lemma rVariationFin_rev_le {r : ℝ} {N : ℕ} (u z : ℕ → ℂ)
    (huz : ∀ s ≤ N, u s = z N - z (N - s)) :
    rVariationFin r N u ≤ rVariationFin r N z := by
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun hsN => iSup_le fun hs => ?_
  let t : Fin (J + 1) → ℕ := fun i => N - s (Fin.rev i)
  have hs_le : ∀ i : Fin (J + 1), s i ≤ N := fun i =>
    (hs.monotone (Fin.le_last i)).trans hsN
  have ht_last : t (Fin.last J) ≤ N := Nat.sub_le N _
  have ht_strict : StrictMono t := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
    have hrev_lt : Fin.rev j.succ < Fin.rev j.castSucc :=
      Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ
    have hslt : s (Fin.rev j.succ) < s (Fin.rev j.castSucc) := hs hrev_lt
    have hsle : s (Fin.rev j.castSucc) ≤ N := hs_le _
    dsimp [t]
    omega
  have hsum_eq : (∑ j : Fin J, ‖u (s j.succ) - u (s j.castSucc)‖ₑ ^ r) =
      (∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ₑ ^ r) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin J => ‖u (s j.succ) - u (s j.castSucc)‖ₑ ^ r)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖u (s (Fin.rev j).succ) - u (s (Fin.rev j).castSucc)‖ₑ ^ r =
      ‖z (t j.succ) - z (t j.castSucc)‖ₑ ^ r
    rw [huz _ (hs_le _), huz _ (hs_le _)]
    have h1 : Fin.rev j.succ = (Fin.rev j).castSucc := Fin.rev_succ j
    have h2 : Fin.rev j.castSucc = (Fin.rev j).succ := Fin.rev_castSucc j
    dsimp [t]
    rw [h1, h2]
    congr 2
    ring
  rw [hsum_eq]
  exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le t <|
    le_iSup_of_le ht_last <| le_iSup_of_le ht_strict le_rfl

/-- Any sequence `a : ℕ → ℂ` with finite `r`-variation (`r > 0`) is Cauchy, hence converges. -/
private lemma tendsto_of_rVariation_lt_top {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (hfin : rVariation r a < ⊤) : ∃ z : ℂ, Tendsto a atTop (𝓝 z) := by
  suffices hcauchy : CauchySeq a from cauchySeq_tendsto_of_complete hcauchy
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot
  have hbad' : ∃ ε > 0, ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ N, ε ≤ dist (a m) (a n) := by
    by_contra hgood
    apply hnot
    intro ε hε
    by_contra hN
    apply hgood
    refine ⟨ε, hε, fun N => ?_⟩
    by_contra hmn
    apply hN
    refine ⟨N, fun m hm n hn => lt_of_not_ge fun hge => hmn ⟨m, hm, n, hn, hge⟩⟩
  rcases hbad' with ⟨ε, hε, hbad⟩
  have hstep : ∀ N : ℕ, ∃ pq : ℕ × ℕ, N ≤ pq.1 ∧ pq.1 < pq.2 ∧ ε ≤ ‖a pq.2 - a pq.1‖ := by
    intro N
    rcases hbad N with ⟨m, hm, n, hn, hdist⟩
    have hne : m ≠ n := by
      intro heq; subst heq; rw [dist_self] at hdist; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(m, n), hm, hlt, ?_⟩
      rwa [dist_comm, Complex.dist_eq] at hdist
    · refine ⟨(n, m), hn, hgt, ?_⟩
      rwa [Complex.dist_eq] at hdist
  choose nextPQ hnext_ge hnext_lt hnext_norm using hstep
  let pqSeq : ℕ → ℕ × ℕ := fun k => Nat.rec (nextPQ 1) (fun _ prev => nextPQ (prev.2 + 1)) k
  have hpq_lt : ∀ k, (pqSeq k).1 < (pqSeq k).2 := by
    intro k; cases k <;> exact hnext_lt _
  have hpq_step : ∀ k, (pqSeq k).2 < (pqSeq (k + 1)).1 := fun k =>
    Nat.lt_of_succ_le (hnext_ge ((pqSeq k).2 + 1))
  have hpq_norm : ∀ k, ENNReal.ofReal ε ≤ ‖a (pqSeq k).2 - a (pqSeq k).1‖ₑ := by
    intro k
    have h : ε ≤ ‖a (pqSeq k).2 - a (pqSeq k).1‖ := by
      cases k <;> exact hnext_norm _
    calc
      ENNReal.ofReal ε ≤ ENNReal.ofReal ‖a (pqSeq k).2 - a (pqSeq k).1‖ :=
        ENNReal.ofReal_le_ofReal h
      _ = ‖a (pqSeq k).2 - a (pqSeq k).1‖ₑ := ofReal_norm _
  let Rseq : ℕ → ℕ := fun t => if t % 2 = 0 then (pqSeq (t / 2)).1 else (pqSeq (t / 2)).2
  have hR_strict : StrictMono Rseq := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    dsimp [Rseq]
    by_cases he : t % 2 = 0
    · have ho : (t + 1) % 2 ≠ 0 := by omega
      have hdiv : (t + 1) / 2 = t / 2 := by omega
      simp only [he, ↓reduceIte, ho, hdiv]
      exact hpq_lt (t / 2)
    · have he2 : (t + 1) % 2 = 0 := by omega
      have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
      simp only [he, ↓reduceIte, he2, hdiv]
      exact hpq_step (t / 2)
  have hR0 : 1 ≤ Rseq 0 := hnext_ge 1
  have hbound : ∀ K : ℕ, 1 ≤ K →
      (K : ℝ≥0∞) * (ENNReal.ofReal ε) ^ r ≤ (rVariation r a) ^ r := by
    intro K hK
    let Rfin : Fin (2 * K + 1) → ℕ := fun i => Rseq i.1
    have hRfin0 : 1 ≤ Rfin 0 := by
      have h0 : (0 : Fin (2 * K + 1)).1 = 0 := Nat.zero_mod _
      rw [show Rfin 0 = Rseq 0 from congrArg Rseq h0]
      exact hR0
    have h1 : (∑ j : Fin (2 * K), ‖a (Rfin j.succ) - a (Rfin j.castSucc)‖ₑ ^ r) ^ (1 / r) ≤
        rVariation r a := by
      unfold rVariation
      refine le_iSup_of_le (2 * K) <| le_iSup_of_le (by omega) <|
        le_iSup_of_le Rfin <| le_iSup_of_le hRfin0 <| le_iSup_of_le ?_ le_rfl
      exact fun i₁ i₂ hlt => hR_strict hlt
    have h2 : ∑ j : Fin (2 * K), ‖a (Rfin j.succ) - a (Rfin j.castSucc)‖ₑ ^ r ≤
        (rVariation r a) ^ r := by
      calc
        ∑ j : Fin (2 * K), ‖a (Rfin j.succ) - a (Rfin j.castSucc)‖ₑ ^ r
            = ((∑ j : Fin (2 * K), ‖a (Rfin j.succ) - a (Rfin j.castSucc)‖ₑ ^ r) ^ (1 / r)) ^ r := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
        _ ≤ (rVariation r a) ^ r := ENNReal.rpow_le_rpow h1 hr.le
    refine le_trans ?_ h2
    let emb : Fin K ↪ Fin (2 * K) :=
      ⟨fun k => ⟨2 * k.1, by omega⟩, fun k₁ k₂ h => by
         simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
    let term : Fin (2 * K) → ℝ≥0∞ := fun j => ‖a (Rfin j.succ) - a (Rfin j.castSucc)‖ₑ ^ r
    calc
      (K : ℝ≥0∞) * (ENNReal.ofReal ε) ^ r
          = ∑ _k : Fin K, (ENNReal.ofReal ε) ^ r := by simp
      _ ≤ ∑ k : Fin K, term (emb k) := by
        refine Finset.sum_le_sum fun k _ => ENNReal.rpow_le_rpow ?_ hr.le
        have hsucc : Rfin (emb k).succ = (pqSeq k.1).2 := by
          change Rseq (2 * k.1 + 1) = (pqSeq k.1).2
          dsimp [Rseq]
          have ho : (2 * k.1 + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
          simp only [ho, ↓reduceIte, hdiv]
        have hcast : Rfin (emb k).castSucc = (pqSeq k.1).1 := by
          change Rseq (2 * k.1) = (pqSeq k.1).1
          dsimp [Rseq]
          have he : (2 * k.1) % 2 = 0 := by omega
          have hdiv : (2 * k.1) / 2 = k.1 := by omega
          simp only [he, ↓reduceIte, hdiv]
        rw [hsucc, hcast]
        exact hpq_norm k.1
      _ = ∑ j ∈ Finset.univ.map emb, term j := (Finset.sum_map Finset.univ emb term).symm
      _ ≤ ∑ j : Fin (2 * K), term j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hVr_lt_top : (rVariation r a) ^ r < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hr.le hfin.ne
  have hεr_pos : 0 < ((ENNReal.ofReal ε) ^ r).toReal := by
    have h1 : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    have h2 : 0 < (ENNReal.ofReal ε) ^ r := ENNReal.rpow_pos h1 ENNReal.ofReal_ne_top
    have h3 : (ENNReal.ofReal ε) ^ r ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hr.le ENNReal.ofReal_ne_top).ne
    exact ENNReal.toReal_pos h2.ne' h3
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (((rVariation r a) ^ r).toReal / ((ENNReal.ofReal ε) ^ r).toReal)
  let K' := max K 1
  have hK'1 : 1 ≤ K' := le_max_right K 1
  have hle := hbound K' hK'1
  have htoReal := ENNReal.toReal_mono hVr_lt_top.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  have hlt_real : ((rVariation r a) ^ r).toReal < (K' : ℝ) * ((ENNReal.ofReal ε) ^ r).toReal := by
    have h1 : ((rVariation r a) ^ r).toReal / ((ENNReal.ofReal ε) ^ r).toReal < (K' : ℝ) :=
      hK_gt.trans_le (Nat.cast_le.mpr (le_max_left K 1))
    rwa [div_lt_iff₀ hεr_pos] at h1
  exact not_le_of_gt hlt_real htoReal

/-! ### 3. Multiscale Shell Decomposition and Elementary Products `W_{L,n}^{(i,S)}` -/

private def prevRing {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (g : X → ℂ) : ℕ → (X → ℂ)
  | 0 => 0
  | M + 1 => shellRing F g M

private def prevApprox {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (g : X → ℂ) : ℕ → (X → ℂ)
  | 0 => μ[g | F.tailSigma]
  | M + 1 => shellApprox F g M

private lemma prevApprox_eq_prevRing_add_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T) (g : X → ℂ) (L : ℕ) (x : X) :
    prevApprox F g L x = prevRing F g L x + μ[g | F.tailSigma] x := by
  cases L with
  | zero => simp [prevApprox, prevRing]
  | succ M => rfl

private lemma shellApprox_sub_prevApprox {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T) (g : X → ℂ) (L : ℕ) (x : X) :
    shellApprox F g L x - prevApprox F g L x = shellDelta F g L x := by
  cases L with
  | zero => simp [shellApprox, prevApprox, shellDelta]
  | succ M => rfl

/-- Elementary factor `g_j` at scale `L`, pivot `i ∈ Fin k`, and active set `S ⊆ Fin k`. -/
private def elemFactor {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (j : Fin k) : X → ℂ :=
  if j = i then shellDelta F (f i) L
  else if j ∈ S then
    if j < i then prevRing F (f j) L else shellRing F (f j) L
  else μ[f j | F.tailSigma]

/-- Elementary product `W_{L,n}^{(i,S)}(x) = ∏_j g_j(T^{P_j(n)} x)`. -/
private def elemProd {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (f : Fin k → X → ℂ) (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ) (x : X) : ℂ :=
  ∏ j : Fin k, elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)

/-- Scale-`L` product difference `Δ_{L,n}(x)`. -/
private def scaleDeltaTerm {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (f : Fin k → X → ℂ) (L : ℕ) (n : ℤ) (x : X) : ℂ :=
  (∏ j : Fin k, shellApprox F (f j) L (iterEquiv T (evalInt (P j) n) x)) -
    (∏ j : Fin k, prevApprox F (f j) L (iterEquiv T (evalInt (P j) n) x))

/-- Scale-`L` truncated singular integral `H_R^{(L)}(x)`. -/
private def HScale {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (L R : ℕ) (x : X) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) R, K (n : ℤ) * scaleDeltaTerm F P f L (n : ℤ) x

/-- Telescoping of finite products `∏_{j : Fin k} A j - ∏_{j : Fin k} B j`. -/
private lemma fin_prod_sub_prod {k : ℕ} (A B : Fin k → ℂ) :
    (∏ j : Fin k, A j) - (∏ j : Fin k, B j) =
      ∑ i : Fin k, (A i - B i) *
        ∏ j ∈ Finset.univ.erase i, (if j < i then B j else A j) := by
  let P : ℕ → ℂ := fun m => ∏ j : Fin k, if j.1 < m then B j else A j
  have hP0 : P 0 = ∏ j : Fin k, A j := by simp [P]
  have hPk : P k = ∏ j : Fin k, B j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [j.2]
  have htele : P 0 - P k = ∑ m ∈ Finset.range k, (P m - P (m + 1)) := by
    have : ∀ N : ℕ, P 0 - P N = ∑ m ∈ Finset.range N, (P m - P (m + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [Finset.sum_range_succ, ← ihN]
        ring
    exact this k
  rw [← hP0, ← hPk, htele, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [P]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi1 : ¬ (i.1 < i.1) := lt_irrefl _
  have hi2 : i.1 < i.1 + 1 := Nat.lt_succ_self _
  simp only [hi1, ↓reduceIte, hi2]
  have herase : (∏ x ∈ Finset.univ.erase i, if x.1 < i.1 + 1 then B x else A x) =
      (∏ x ∈ Finset.univ.erase i, if x < i then B x else A x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x.1 ≠ i.1 := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
    have hiff : (x.1 < i.1 + 1) ↔ (x < i) := by
      change (x.1 < i.1 + 1) ↔ (x.1 < i.1)
      omega
    simp only [hiff]
  have herase2 : (∏ x ∈ Finset.univ.erase i, if x.1 < i.1 then B x else A x) =
      (∏ x ∈ Finset.univ.erase i, if x < i then B x else A x) := rfl
  rw [herase, herase2, ← sub_mul]

/-- Exact algebraic decomposition of `scaleDeltaTerm` into `k · 2^{k-1}` elementary products. -/
private lemma scaleDeltaTerm_eq_sum_elemProd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (f : Fin k → X → ℂ) (L : ℕ) (n : ℤ) (x : X) :
    scaleDeltaTerm F P f L n x =
      ∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset,
        elemProd F P f L i (insert i t) n x := by
  unfold scaleDeltaTerm
  rw [fin_prod_sub_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shellApprox_sub_prevApprox]
  let u : Fin k → ℂ := fun j =>
    (if j < i then prevRing F (f j) L else shellRing F (f j) L) (iterEquiv T (evalInt (P j) n) x)
  let v : Fin k → ℂ := fun j =>
    (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x)
  have hfactor : ∀ j ∈ Finset.univ.erase i,
      (if j < i then prevApprox F (f j) L (iterEquiv T (evalInt (P j) n) x)
       else shellApprox F (f j) L (iterEquiv T (evalInt (P j) n) x)) = u j + v j := by
    intro j _
    by_cases hji : j < i
    · simp [hji, u, v, prevApprox_eq_prevRing_add_tail]
    · simp [hji, u, v, shellApprox]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_add u v (Finset.univ.erase i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hsub : t ⊆ Finset.univ.erase i := Finset.mem_powerset.mp ht
  unfold elemProd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp [elemFactor]
  · conv_rhs => rw [← Finset.prod_sdiff hsub, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj_ne : j ≠ i := Finset.ne_of_mem_erase (hsub hj)
      have hj_in : j ∈ insert i t := Finset.mem_insert_of_mem hj
      simp [elemFactor, hj_ne, hj_in, u]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj_er : j ∈ Finset.univ.erase i := (Finset.mem_sdiff.mp hj).1
      have hj_not_t : j ∉ t := (Finset.mem_sdiff.mp hj).2
      have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj_er
      have hj_not_in : j ∉ insert i t := by simp [hj_ne, hj_not_t]
      simp [elemFactor, hj_ne, hj_not_in, v]

/-- Partial sum over `L ∈ range N` of `scaleDeltaTerm` telescopes to `shellApprox(N-1) - tail`. -/
private lemma sum_scaleDeltaTerm_range {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (f : Fin k → X → ℂ) (N : ℕ) (n : ℤ) (x : X) :
    ∑ L ∈ Finset.range (N + 1), scaleDeltaTerm F P f L n x =
      (∏ j : Fin k, shellApprox F (f j) N (iterEquiv T (evalInt (P j) n) x)) -
        (∏ j : Fin k, (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x)) := by
  induction N with
  | zero =>
    simp [scaleDeltaTerm, prevApprox]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [scaleDeltaTerm, prevApprox]
    ring

/-- Almost-everywhere multiscale convergence `∑_{L=0}^N H_R^{(L)}(x) → H_R^+(x)` simultaneously
for all `R : ℕ`. -/
private lemma tendsto_sum_HScale_ae {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F 2 (f j)) :
    ∀ᵐ x ∂μ, ∀ R : ℕ,
      Tendsto (fun N : ℕ => ∑ L ∈ Finset.range N, HScale F P K f L R x)
        atTop (𝓝 (HPlus F P K f R x)) := by
  have hae_single : ∀ (n : ℤ) (j : Fin k), ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ => shellApprox F (f j) N (iterEquiv T (evalInt (P j) n) x))
        atTop (𝓝 (f j (iterEquiv T (evalInt (P j) n) x))) := by
    intro n j
    exact (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving.ae
      (lemma_3_1_comm_tendsto F (hf j)).2
  have hae_all : ∀ᵐ x ∂μ, ∀ (n : ℤ) (j : Fin k),
      Tendsto (fun N : ℕ => shellApprox F (f j) N (iterEquiv T (evalInt (P j) n) x))
        atTop (𝓝 (f j (iterEquiv T (evalInt (P j) n) x))) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => hae_single n j
  filter_upwards [hae_all] with x hx R
  suffices hsucc : Tendsto (fun N : ℕ => ∑ L ∈ Finset.range (N + 1), HScale F P K f L R x)
      atTop (𝓝 (HPlus F P K f R x)) by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hsucc
  have hswap : ∀ N : ℕ, ∑ L ∈ Finset.range (N + 1), HScale F P K f L R x =
      ∑ n ∈ Finset.Icc (1 : ℕ) R,
        K (n : ℤ) * ((∏ j : Fin k, shellApprox F (f j) N (iterEquiv T (evalInt (P j) (n : ℤ)) x)) -
          (∏ j : Fin k, (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) (n : ℤ)) x))) := by
    intro N
    unfold HScale
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum, sum_scaleDeltaTerm_range]
  simp_rw [hswap, HPlus_eq_sum]
  clear hswap
  induction Finset.Icc (1 : ℕ) R using Finset.cons_induction with
  | empty => simp
  | cons n s hn ih =>
    simp_rw [Finset.sum_cons]
    refine Tendsto.add ?_ ih
    refine tendsto_const_nhds.mul (Tendsto.sub ?_ tendsto_const_nhds)
    have hprod : ∀ S : Finset (Fin k),
        Tendsto (fun N : ℕ => ∏ j ∈ S, shellApprox F (f j) N (iterEquiv T (evalInt (P j) (n : ℤ)) x))
          atTop (𝓝 (∏ j ∈ S, f j (iterEquiv T (evalInt (P j) (n : ℤ)) x))) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons j S' hj ihS =>
        simp_rw [Finset.prod_cons]
        exact (hx (n : ℤ) j).mul ihS
    exact hprod Finset.univ

/-! ### 3b. Scale Weights `α_L` and Norm / Filtration Properties of `elemFactor` -/

private def alphaScale {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ) : ℕ → ℝ
  | 0 => 2
  | M + 1 => 2 * ∑ j : Fin k, symModulus F 2 (f j) (2 ^ M)

private lemma symModulus_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (p : ℝ≥0∞) (g : X → ℂ) (m : ℕ) :
    0 ≤ symModulus F p g m :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma alphaScale_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ) (L : ℕ) :
    0 ≤ alphaScale F f L := by
  cases L with
  | zero => norm_num [alphaScale]
  | succ M =>
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => symModulus_nonneg F 2 (f j) _)

private lemma summable_and_tsum_alphaScale {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F 2 (f j))
    (hnorm : ∀ j, logDiniNorm F 2 (f j) ≤ 1) :
    Summable (fun L : ℕ => ((L : ℝ) + 1) * alphaScale F f L) ∧
    (∑' L : ℕ, ((L : ℝ) + 1) * alphaScale F f L) ≤ 2 + 4 * (k : ℝ) := by
  have hshift_le : ∀ M : ℕ,
      (((M + 1 : ℕ) : ℝ) + 1) * alphaScale F f (M + 1) ≤
        4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M) := by
    intro M
    dsimp [alphaScale]
    have hsum_nn : 0 ≤ ∑ j : Fin k, symModulus F 2 (f j) (2 ^ M) :=
      Finset.sum_nonneg fun j _ => symModulus_nonneg F 2 (f j) _
    have hM : (((M + 1 : ℕ) : ℝ) + 1) * 2 ≤ 4 * ((M : ℝ) + 1) := by
      push_cast; linarith
    calc
      (((M + 1 : ℕ) : ℝ) + 1) * (2 * ∑ j : Fin k, symModulus F 2 (f j) (2 ^ M))
          = ((((M + 1 : ℕ) : ℝ) + 1) * 2) * ∑ j : Fin k, symModulus F 2 (f j) (2 ^ M) := by ring
      _ ≤ (4 * ((M : ℝ) + 1)) * ∑ j : Fin k, symModulus F 2 (f j) (2 ^ M) :=
        mul_le_mul_of_nonneg_right hM hsum_nn
      _ = 4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M) := by
        rw [mul_assoc, Finset.mul_sum]
  have hdom_summable : Summable (fun M : ℕ =>
      4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M)) :=
    (summable_sum fun j _ => (hf j).2).mul_left 4
  have hshift_summable : Summable (fun M : ℕ =>
      (((M + 1 : ℕ) : ℝ) + 1) * alphaScale F f (M + 1)) :=
    Summable.of_nonneg_of_le
      (fun M => mul_nonneg (by positivity) (alphaScale_nonneg F f (M + 1)))
      hshift_le hdom_summable
  have hfull_summable : Summable (fun L : ℕ => ((L : ℝ) + 1) * alphaScale F f L) :=
    (summable_nat_add_iff 1).mp hshift_summable
  refine ⟨hfull_summable, ?_⟩
  rw [hfull_summable.tsum_eq_zero_add]
  have h0 : (((0 : ℕ) : ℝ) + 1) * alphaScale F f 0 = 2 := by norm_num [alphaScale]
  rw [h0]
  have htsum_le : (∑' M : ℕ, (((M + 1 : ℕ) : ℝ) + 1) * alphaScale F f (M + 1)) ≤
      ∑' M : ℕ, 4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M) :=
    hshift_summable.tsum_le_tsum hshift_le hdom_summable
  have htsum_dom : (∑' M : ℕ, 4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M)) ≤
      4 * (k : ℝ) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => (hf j).2)]
    have hj_le : ∀ j : Fin k,
        (∑' M : ℕ, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M)) ≤ 1 := by
      intro j
      have h1 := hnorm j
      unfold logDiniNorm at h1
      have h2 : 0 ≤ (eLpNorm (f j) ⊤ μ).toReal := ENNReal.toReal_nonneg
      linarith
    calc
      4 * ∑ j : Fin k, ∑' M : ℕ, ((M : ℝ) + 1) * symModulus F 2 (f j) (2 ^ M)
          ≤ 4 * ∑ _j : Fin k, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj_le j) (by norm_num)
      _ = 4 * (k : ℝ) := by simp
  linarith

private lemma memLp_top_shellRing {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) (L : ℕ) :
    MemLp (shellRing F g L) ⊤ μ :=
  (hg.condExp (by simp)).sub (hg.condExp (by simp))

private lemma memLp_top_shellApprox {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) (L : ℕ) :
    MemLp (shellApprox F g L) ⊤ μ :=
  (memLp_top_shellRing F hg L).add (hg.condExp (by simp))

private lemma memLp_top_shellDelta {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) (L : ℕ) :
    MemLp (shellDelta F g L) ⊤ μ := by
  cases L with
  | zero => exact memLp_top_shellRing F hg 0
  | succ M => exact (memLp_top_shellApprox F hg (M + 1)).sub (memLp_top_shellApprox F hg M)

private lemma elemFactor_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    [IsFiniteMeasure μ] (F : CovariantFiltration μ T) {k : ℕ} {f : Fin k → X → ℂ}
    (hf : ∀ j, MemLp (f j) ⊤ μ) (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (j : Fin k) :
    MemLp (elemFactor F f L i S j) ⊤ μ := by
  unfold elemFactor
  split_ifs with h1 h2 h3
  · exact memLp_top_shellDelta F (hf i) L
  · cases L with
    | zero => exact memLp_top_const 0
    | succ M => exact memLp_top_shellRing F (hf j) M
  · exact memLp_top_shellRing F (hf j) L
  · exact (hf j).condExp (by simp)

private lemma elemFactor_in_S {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) :
    ∀ j ∈ S, StronglyMeasurable[F.sigma (2 ^ L : ℤ)] (elemFactor F f L i S j) ∧
      μ[elemFactor F f L i S j | F.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0 := by
  intro j hjS
  unfold elemFactor
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    have h := (lemma_3_1_comm F (hf i) L (p := 2) (Or.inl rfl)).2.1
    exact ⟨h.2.1, h.2.2.2⟩
  · simp only [hji, ↓reduceIte, hjS]
    by_cases hlt : j < i
    · simp only [hlt, ↓reduceIte]
      cases L with
      | zero =>
        change StronglyMeasurable[F.sigma (2 ^ 0 : ℤ)] (0 : X → ℂ) ∧
          μ[(0 : X → ℂ) | F.sigma (-(2 ^ 0 : ℤ))] =ᵐ[μ] 0
        exact ⟨stronglyMeasurable_zero, by simp⟩
      | succ M =>
        change StronglyMeasurable[F.sigma (2 ^ (M + 1) : ℤ)] (shellRing F (f j) M) ∧
          μ[shellRing F (f j) M | F.sigma (-(2 ^ (M + 1) : ℤ))] =ᵐ[μ] 0
        have hM := (lemma_3_1_comm F (hf j) M (p := 2) (Or.inl rfl)).2.1
        have hle_pos : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ M)
        have hle_neg : (-(2 ^ (M + 1) : ℤ)) ≤ (-(2 ^ M : ℤ)) := neg_le_neg hle_pos
        refine ⟨hM.1.mono (F.mono hle_pos), ?_⟩
        have htower := condExp_condExp_of_le (μ := μ) (f := shellRing F (f j) M)
          (F.mono hle_neg) (F.le_ambient _)
        exact htower.symm.trans ((condExp_congr_ae hM.2.2.1).trans (by simp))
    · simp only [hlt, ↓reduceIte]
      have h := (lemma_3_1_comm F (hf j) L (p := 2) (Or.inl rfl)).2.1
      exact ⟨h.1, h.2.2.1⟩

private lemma elemFactor_out_S {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (hiS : i ∈ S) :
    ∀ j ∉ S, StronglyMeasurable[F.tailSigma] (elemFactor F f L i S j) := by
  intro j hj_not_S
  have hji : j ≠ i := fun heq => hj_not_S (heq ▸ hiS)
  simp only [elemFactor, hji, ↓reduceIte, hj_not_S]
  exact stronglyMeasurable_condExp

private lemma aestronglyMeasurable_elemProd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) {f : Fin k → X → ℂ}
    (hf : ∀ j, MemLp (f j) ⊤ μ) (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ) :
    AEStronglyMeasurable (elemProd F P f L i S n) μ := by
  unfold elemProd
  have hprod : ∀ s : Finset (Fin k),
      AEStronglyMeasurable (fun x =>
        ∏ j ∈ s, elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)) μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [aestronglyMeasurable_const]
    | cons j s' hj ih =>
      simp_rw [Finset.prod_cons]
      have hj_m : AEStronglyMeasurable
          (fun x => elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)) μ :=
        (elemFactor_memLp_top F hf L i S j).aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving
      exact hj_m.mul ih
  exact hprod Finset.univ

private lemma ae_norm_le_of_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℂ} (hh : MemLp h ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (hle : (eLpNorm h ⊤ μ).toReal ≤ C) :
    ∀ᵐ y ∂μ, ‖h y‖ ≤ C := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup h μ] with y hy
  rw [← eLpNorm_exponent_top hh.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal hh.eLpNorm_lt_top.ne, ← ofReal_norm] at hy
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hy.trans (ENNReal.ofReal_le_ofReal hle))

private lemma norm_finset_prod_complex {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖∏ j ∈ s, u j‖ = ∏ j ∈ s, ‖u j‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]

private lemma finset_prod_le_pow {ι : Type*} (s : Finset ι) (u : ι → ℝ) {C : ℝ}
    (hu0 : ∀ j ∈ s, 0 ≤ u j) (huC : ∀ j ∈ s, u j ≤ C) :
    ∏ j ∈ s, u j ≤ C ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    have ha0 := hu0 a (Finset.mem_cons_self a s)
    have haC := huC a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ j ∈ s, u j :=
      Finset.prod_nonneg fun j hj => hu0 j (Finset.mem_cons_of_mem hj)
    have hC0 : 0 ≤ C := ha0.trans haC
    exact mul_le_mul haC (ih (fun j hj => hu0 j (Finset.mem_cons_of_mem hj))
      (fun j hj => huC j (Finset.mem_cons_of_mem hj))) hs0 hC0

/-- Key `L²` bound on each elementary product `W_{L,n}^{(i,S)}` under normalization `‖f_j‖_∞ ≤ 1`. -/
private lemma eLpNorm_elemProd_two_le {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) {f : Fin k → X → ℂ}
    (hf : ∀ j, MemLp (f j) ⊤ μ) (hlinf : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ 1)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ) :
    eLpNorm (elemProd F P f L i S n) 2 μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * alphaScale F f L) := by
  have hae_other : ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ x ∂μ, ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖ ≤ 2 := by
    intro j hj_er
    have hne : j ≠ i := Finset.ne_of_mem_erase hj_er
    suffices hy : ∀ᵐ y ∂μ, ‖elemFactor F f L i S j y‖ ≤ 2 from
      (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving.ae hy
    unfold elemFactor
    simp only [hne, ↓reduceIte]
    split_ifs with hjS hlt
    · cases L with
      | zero => exact ae_of_all μ fun _ => by simp [prevRing]
      | succ M =>
        refine ae_norm_le_of_memLp_top (memLp_top_shellRing F (hf j) M) (by norm_num) ?_
        have h1 := (lemma_3_1_comm F (hf j) M (p := ⊤) (Or.inr rfl)).1.2.1
        linarith [hlinf j]
    · refine ae_norm_le_of_memLp_top (memLp_top_shellRing F (hf j) L) (by norm_num) ?_
      have h1 := (lemma_3_1_comm F (hf j) L (p := ⊤) (Or.inr rfl)).1.2.1
      linarith [hlinf j]
    · refine ae_norm_le_of_memLp_top ((hf j).condExp le_top) (by norm_num) ?_
      have hle_e := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := F.tailSigma) (f j) le_top
      have hto := ENNReal.toReal_mono (hf j).eLpNorm_lt_top.ne hle_e
      linarith [hlinf j]
  have hae_fin : ∀ᵐ x ∂μ, ∀ j ∈ Finset.univ.erase i,
      ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖ ≤ 2 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hae_other
  let dom : X → ℂ := fun x =>
    (((2 : ℝ) ^ (k - 1) : ℝ) : ℂ) *
      shellDelta F (f i) L (iterEquiv T (evalInt (P i) n) x)
  have hpoint : ∀ᵐ x ∂μ, ‖elemProd F P f L i S n x‖ ≤ ‖dom x‖ := by
    filter_upwards [hae_fin] with x hx
    unfold elemProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), norm_mul,
      norm_finset_prod_complex]
    have hi_eq : elemFactor F f L i S i = shellDelta F (f i) L := by simp [elemFactor]
    rw [hi_eq]
    have hcard : (Finset.univ.erase i).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hprod_le : (∏ j ∈ Finset.univ.erase i,
        ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖) ≤ (2 : ℝ) ^ (k - 1) := by
      rw [← hcard]
      exact finset_prod_le_pow (Finset.univ.erase i) _ (fun _ _ => norm_nonneg _) hx
    dsimp [dom]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_comm ((2 : ℝ) ^ (k - 1))]
    exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
  have hW_aesm := aestronglyMeasurable_elemProd hT F P hf L i S n
  have hle_dom : eLpNorm (elemProd F P f L i S n) 2 μ ≤ eLpNorm dom 2 μ :=
    eLpNorm_mono_ae hW_aesm hpoint
  have hdom_eq : eLpNorm dom 2 μ =
      ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) * eLpNorm (shellDelta F (f i) L) 2 μ := by
    have hsmul : dom = (((2 : ℝ) ^ (k - 1) : ℝ) : ℂ) •
        (shellDelta F (f i) L ∘ iterEquiv T (evalInt (P i) n)) := rfl
    rw [hsmul, eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving
        (memLp_top_shellDelta F (hf i) L).aestronglyMeasurable
        (measurePreserving_iterEquiv hT (evalInt (P i) n))]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdelta_le : eLpNorm (shellDelta F (f i) L) 2 μ ≤ ENNReal.ofReal (alphaScale F f L) := by
    have hmem2 : MemLp (shellDelta F (f i) L) 2 μ :=
      (memLp_top_shellDelta F (hf i) L).mono_exponent le_top
    rw [← ENNReal.ofReal_toReal hmem2.eLpNorm_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    cases L with
    | zero =>
      have h0 := (lemma_3_1_comm F (hf i) 0 (p := 2) (Or.inl rfl)).2.2.1 rfl
      dsimp [alphaScale]
      linarith [hlinf i]
    | succ M =>
      have hM := (lemma_3_1_comm F (hf i) (M + 1) (p := 2) (Or.inl rfl)).2.2.2.1 M rfl
      dsimp [alphaScale]
      have hsingle : symModulus F 2 (f i) (2 ^ M) ≤
          ∑ j : Fin k, symModulus F 2 (f j) (2 ^ M) :=
        Finset.single_le_sum (fun j _ => symModulus_nonneg F 2 (f j) _) (Finset.mem_univ i)
      linarith
  calc
    eLpNorm (elemProd F P f L i S n) 2 μ ≤ eLpNorm dom 2 μ := hle_dom
    _ = ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) * eLpNorm (shellDelta F (f i) L) 2 μ := hdom_eq
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) * ENNReal.ofReal (alphaScale F f L) :=
      mul_le_mul_right hdelta_le _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * alphaScale F f L) :=
      (ENNReal.ofReal_mul (by positivity)).symm

private lemma memLp_two_elemProd {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) {f : Fin k → X → ℂ}
    (hf : ∀ j, MemLp (f j) ⊤ μ) (hlinf : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ 1)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ) :
    MemLp (elemProd F P f L i S n) 2 μ := by
  change inhmgELpNorm (elemProd F P f L i S n) 2 μ < ⊤
  rw [inhmgELpNorm_eq_eLpNorm one_le_two]
  exact (eLpNorm_elemProd_two_le hT F P hf hlinf L i S n).trans_lt ENNReal.ofReal_lt_top

private lemma lintegral_sq_elemProd_le {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) {f : Fin k → X → ℂ}
    (hf : ∀ j, MemLp (f j) ⊤ μ) (hlinf : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ 1)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ) :
    ∫⁻ x, ‖elemProd F P f L i S n x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) := by
  have h1 := eLpNorm_elemProd_two_le hT F P hf hlinf L i S n
  have haesm := aestronglyMeasurable_elemProd hT F P hf L i S n
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) haesm] at h1
  simp only [ENNReal.toReal_ofNat] at h1
  have hnn : 0 ≤ (2 : ℝ) ^ (k - 1) * alphaScale F f L :=
    mul_nonneg (by positivity) (alphaScale_nonneg F f L)
  calc
    ∫⁻ x, ‖elemProd F P f L i S n x‖ₑ ^ (2 : ℝ) ∂μ
        = ((∫⁻ x, ‖elemProd F P f L i S n x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * alphaScale F f L)) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_cast

/-! ### 4. Scale-`L` Horizon Split: Near Range and Far-Range Martingale Peeling -/

private lemma nat_le_two_pow (B : ℕ) : B ≤ 2 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma harmonic_two_pow_le (m : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 / (n : ℝ)) ≤ (m : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let s1 : Finset ℕ := Finset.Icc (1 : ℕ) (2 ^ m)
    let s2 : Finset ℕ := Finset.Ioc (2 ^ m) (2 ^ (m + 1))
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Icc] at h1
      rw [Finset.mem_Ioc] at h2
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) = s1 ∪ s2 := by
      ext n
      simp only [s1, s2, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    rw [hunion, Finset.sum_union hdisj]
    have htail : ∑ n ∈ s2, (1 / (n : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      calc
        ∑ n ∈ s2, (1 / (n : ℝ))
            ≤ ∑ _n ∈ s2, (1 / ((2 ^ m : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hle : (2 ^ m : ℕ) ≤ n := le_of_lt (Finset.mem_Ioc.mp hn).1
              exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr hle)
        _ = (s2.card : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
          dsimp [s2]
          rw [Nat.card_Ioc]
          have hsub : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by
            rw [pow_succ]; omega
          rw [hsub, mul_one_div_cancel hpos.ne']
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    exact add_le_add ih htail

private lemma inv_sq_arith_prog_sum_le {NL DL : ℕ} (hDL_pos : 0 < DL) (hDL_le : DL ≤ NL)
    (b M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) ≤ 2 / (DL : ℝ) ^ 2 := by
  have hDL_r : (0 : ℝ) < (DL : ℝ) := Nat.cast_pos.mpr hDL_pos
  have hNL_r : (0 : ℝ) < (NL : ℝ) := lt_of_lt_of_le hDL_r (Nat.cast_le.mpr hDL_le)
  have hstep1 : ∑ m ∈ Finset.range (M + 1), (1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.range (M + 1), (1 / ((NL : ℝ) + (m : ℝ) * (DL : ℝ)) ^ 2) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hA_pos : 0 < (NL : ℝ) + (m : ℝ) * (DL : ℝ) := by positivity
    have hle : (NL : ℝ) + (m : ℝ) * (DL : ℝ) ≤ ((NL + b + m * DL : ℕ) : ℝ) := by
      push_cast; linarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hA_pos)
      (pow_le_pow_left₀ hA_pos.le hle 2)
  have htele : ∀ K : ℕ,
      ∑ m ∈ Finset.range (K + 1), (1 / ((NL : ℝ) + (m : ℝ) * (DL : ℝ)) ^ 2) ≤
        1 / (NL : ℝ) ^ 2 +
          (1 / (DL : ℝ)) * (1 / (NL : ℝ) - 1 / ((NL : ℝ) + (K : ℝ) * (DL : ℝ))) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      set A : ℝ := (NL : ℝ) + (K : ℝ) * (DL : ℝ)
      have hA_pos : 0 < A := by positivity
      have hnext : (NL : ℝ) + ((K + 1 : ℕ) : ℝ) * (DL : ℝ) = A + (DL : ℝ) := by
        dsimp [A]; push_cast; ring
      rw [hnext]
      have hterm : 1 / (A + (DL : ℝ)) ^ 2 ≤ (1 / (DL : ℝ)) * (1 / A - 1 / (A + (DL : ℝ))) := by
        have hAD_pos : 0 < A + (DL : ℝ) := by linarith
        have hdiff : (1 / (DL : ℝ)) * (1 / A - 1 / (A + (DL : ℝ))) =
            1 / (A * (A + (DL : ℝ))) := by
          field_simp
          ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (mul_pos hA_pos hAD_pos) ?_
        nlinarith
      linarith
  have hM := htele M
  have hnonneg_last : 0 ≤ 1 / ((NL : ℝ) + (M : ℝ) * (DL : ℝ)) := by positivity
  have hDL_NL_r : (DL : ℝ) ≤ (NL : ℝ) := Nat.cast_le.mpr hDL_le
  have h1 : 1 / (NL : ℝ) ^ 2 ≤ 1 / (DL : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hDL_r) (pow_le_pow_left₀ hDL_r.le hDL_NL_r 2)
  have h2 : (1 / (DL : ℝ)) * (1 / (NL : ℝ) - 1 / ((NL : ℝ) + (M : ℝ) * (DL : ℝ))) ≤
      1 / (DL : ℝ) ^ 2 := by
    calc
      (1 / (DL : ℝ)) * (1 / (NL : ℝ) - 1 / ((NL : ℝ) + (M : ℝ) * (DL : ℝ)))
          ≤ (1 / (DL : ℝ)) * (1 / (NL : ℝ)) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ hnonneg_last) (by positivity)
      _ ≤ (1 / (DL : ℝ)) * (1 / (DL : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hDL_r hDL_NL_r) (by positivity)
      _ = 1 / (DL : ℝ) ^ 2 := by ring
  refine hstep1.trans (hM.trans ?_)
  exact (add_le_add h1 h2).trans_eq (by ring)

private def countMod (NL DL b R : ℕ) : ℕ :=
  if NL + b ≤ R then (R - (NL + b)) / DL + 1 else 0

private lemma lt_countMod_iff {NL DL b R m : ℕ} (hDL : 0 < DL) :
    m < countMod NL DL b R ↔ NL + b + m * DL ≤ R := by
  unfold countMod
  by_cases hle : NL + b ≤ R
  · simp only [hle, ↓reduceIte, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hDL]
    omega
  · simp only [hle, ↓reduceIte, Nat.not_lt_zero, false_iff]
    omega

private lemma countMod_mono (NL DL b : ℕ) : Monotone (countMod NL DL b) := by
  intro R₁ R₂ hR
  unfold countMod
  by_cases h1 : NL + b ≤ R₁
  · have h2 : NL + b ≤ R₂ := h1.trans hR
    simp only [h1, ↓reduceIte, h2]
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hR _)) 1
  · simp [h1]

private lemma countMod_le {NL DL b R : ℕ} :
    countMod NL DL b R ≤ R + 1 := by
  unfold countMod
  split_ifs with h
  · exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) 1
  · exact Nat.zero_le _

private lemma sum_Icc_eq_sum_mod {NL DL : ℕ} (hNL : 1 ≤ NL) (hDL : 0 < DL)
    (φ : ℕ → ℂ) (R : ℕ) :
    ∑ n ∈ Finset.Icc NL R, φ n =
      ∑ b ∈ Finset.range DL, ∑ m ∈ Finset.range (countMod NL DL b R), φ (NL + b + m * DL) := by
  induction R with
  | zero =>
    have hempty : Finset.Icc NL 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hc0 : countMod NL DL b 0 = 0 := by
      unfold countMod
      have : ¬ (NL + b ≤ 0) := by omega
      simp [this]
    rw [hc0, Finset.range_zero, Finset.sum_empty]
  | succ R ih =>
    by_cases hlt : R + 1 < NL
    · have he1 : Finset.Icc NL (R + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [he1, Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      have hc0 : countMod NL DL b (R + 1) = 0 := by
        unfold countMod
        have : ¬ (NL + b ≤ R + 1) := by omega
        simp [this]
      rw [hc0, Finset.range_zero, Finset.sum_empty]
    · have hle : NL ≤ R + 1 := not_lt.mp hlt
      have hIcc : Finset.Icc NL (R + 1) = insert (R + 1) (Finset.Icc NL R) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : R + 1 ∉ Finset.Icc NL R := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      let b₀ : ℕ := (R + 1 - NL) % DL
      let m₀ : ℕ := (R + 1 - NL) / DL
      have hb₀_mem : b₀ ∈ Finset.range DL := Finset.mem_range.mpr (Nat.mod_lt _ hDL)
      have hdecomp : NL + b₀ + m₀ * DL = R + 1 := by
        have h1 := Nat.mod_add_div (R + 1 - NL) DL
        have h2 : m₀ * DL = DL * ((R + 1 - NL) / DL) := mul_comm _ _
        dsimp [b₀]
        omega
      have hother : ∀ b ∈ Finset.range DL, b ≠ b₀ →
          countMod NL DL b (R + 1) = countMod NL DL b R := by
        intro b hb hne
        have hb_lt : b < DL := Finset.mem_range.mp hb
        apply le_antisymm
        · by_contra hgt
          have hlt_c : countMod NL DL b R < countMod NL DL b (R + 1) := not_le.mp hgt
          have hm_le : NL + b + (countMod NL DL b R) * DL ≤ R + 1 :=
            (lt_countMod_iff hDL).mp hlt_c
          have hm_not : ¬ (NL + b + (countMod NL DL b R) * DL ≤ R) := by
            rw [← lt_countMod_iff hDL]; exact lt_irrefl _
          have heq : NL + b + (countMod NL DL b R) * DL = R + 1 := by omega
          have hmod : (R + 1 - NL) % DL = b := by
            have h2 : R + 1 - NL = b + DL * (countMod NL DL b R) := by
              have : (countMod NL DL b R) * DL = DL * (countMod NL DL b R) := mul_comm _ _
              omega
            rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
          exact hne hmod.symm
        · exact countMod_mono NL DL b (Nat.le_succ R)
      have hb₀_R : countMod NL DL b₀ R = m₀ := by
        apply le_antisymm
        · by_contra hgt
          have hm₀_lt : m₀ < countMod NL DL b₀ R := not_le.mp hgt
          have hle_R : NL + b₀ + m₀ * DL ≤ R := (lt_countMod_iff hDL).mp hm₀_lt
          omega
        · by_cases hm0 : m₀ = 0
          · rw [hm0]; exact Nat.zero_le _
          · have hsub1 : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
            have hm_pred : NL + b₀ + (m₀ - 1) * DL ≤ R := by
              have hmul : (m₀ - 1) * DL + DL = m₀ * DL := by
                calc
                  (m₀ - 1) * DL + DL = (m₀ - 1 + 1) * DL := by ring
                  _ = m₀ * DL := by rw [hsub1]
              have h1 : (NL + b₀ + (m₀ - 1) * DL) + 1 ≤ R + 1 := by
                calc
                  (NL + b₀ + (m₀ - 1) * DL) + 1
                      ≤ (NL + b₀ + (m₀ - 1) * DL) + DL := Nat.add_le_add_left hDL _
                  _ = NL + b₀ + ((m₀ - 1) * DL + DL) := by ring
                  _ = NL + b₀ + m₀ * DL := by rw [hmul]
                  _ = R + 1 := hdecomp
              exact Nat.le_of_succ_le_succ h1
            have hlt_c : m₀ - 1 + 1 ≤ countMod NL DL b₀ R :=
              Nat.succ_le_of_lt ((lt_countMod_iff hDL).mpr hm_pred)
            rwa [hsub1] at hlt_c
      have hb₀_R1 : countMod NL DL b₀ (R + 1) = m₀ + 1 := by
        apply le_antisymm
        · by_contra hgt
          have hm1_lt : m₀ + 1 < countMod NL DL b₀ (R + 1) := not_le.mp hgt
          have hle_R1 : NL + b₀ + (m₀ + 1) * DL ≤ R + 1 := (lt_countMod_iff hDL).mp hm1_lt
          have : (m₀ + 1) * DL = m₀ * DL + DL := Nat.succ_mul m₀ DL
          omega
        · have hlt_c : m₀ < countMod NL DL b₀ (R + 1) :=
            (lt_countMod_iff hDL).mpr hdecomp.le
          omega
      rw [← Finset.add_sum_erase _ _ hb₀_mem]
      symm
      rw [← Finset.add_sum_erase _ _ hb₀_mem]
      have herase_eq : (∑ x ∈ (Finset.range DL).erase b₀,
          ∑ m ∈ Finset.range (countMod NL DL x (R + 1)), φ (NL + x + m * DL)) =
          (∑ x ∈ (Finset.range DL).erase b₀,
          ∑ m ∈ Finset.range (countMod NL DL x R), φ (NL + x + m * DL)) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hother b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)]
      rw [herase_eq, hb₀_R1, hb₀_R, Finset.sum_range_succ, hdecomp]
      ring

/-! ### 4b. One-Step Martingale Builder -/

private lemma martingale_of_step {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ m0) (d : ℕ → X → ℂ)
    (hd_int : ∀ m : ℕ, Integrable (d m) μ)
    (hd_meas : ∀ m : ℕ, StronglyMeasurable[𝒢 (m + 1)] (d m))
    (hd_zero : ∀ m : ℕ, μ[d m | 𝒢 m] =ᵐ[μ] 0) :
    Martingale (fun q x => ∑ m ∈ Finset.range q, d m x) 𝒢 μ := by
  let Z : ℕ → X → ℂ := fun q x => ∑ m ∈ Finset.range q, d m x
  have hZ_adapt : StronglyAdapted 𝒢 Z := by
    intro q
    have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m < q) →
        StronglyMeasurable[𝒢 q] (fun x => ∑ m ∈ s, d m x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact stronglyMeasurable_zero
      | cons m s hm ih =>
        intro hlt
        simp_rw [Finset.sum_cons]
        have hm_lt : m + 1 ≤ q := hlt m (Finset.mem_cons_self m s)
        exact ((hd_meas m).mono (𝒢.mono hm_lt)).add
          (ih fun r hr => hlt r (Finset.mem_cons_of_mem hr))
    exact hsum (Finset.range q) (fun m hm => Finset.mem_range.mp hm)
  have hZ_int : ∀ q : ℕ, Integrable (Z q) μ := by
    intro q
    induction q with
    | zero =>
      change Integrable (fun _ => (0 : ℂ)) μ
      exact integrable_zero _ _ _
    | succ q ih =>
      have heq : Z (q + 1) = Z q + d q := by
        ext x; simp [Z, Finset.sum_range_succ]
      rw [heq]
      exact ih.add (hd_int q)
  have hstep : ∀ q : ℕ, μ[Z (q + 1) | 𝒢 q] =ᵐ[μ] Z q := by
    intro q
    have heq : Z (q + 1) = Z q + d q := by
      ext x; simp [Z, Finset.sum_range_succ]
    rw [heq]
    have hadd := condExp_add (hZ_int q) (hd_int q) (𝒢 q)
    have hZq : μ[Z q | 𝒢 q] = Z q :=
      condExp_of_stronglyMeasurable (𝒢.le q) (hZ_adapt q) (hZ_int q)
    refine hadd.trans ?_
    rw [hZq]
    filter_upwards [hd_zero q] with x hx
    simp [hx]
  refine ⟨hZ_adapt, fun {i j} hij => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction t with
  | zero =>
    simp only [add_zero]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝒢.le i) (hZ_adapt i) (hZ_int i))
  | succ t ih =>
    have hle1 : 𝒢 i ≤ 𝒢 (i + t) := 𝒢.mono (Nat.le_add_right i t)
    have htower := condExp_condExp_of_le (μ := μ) (f := Z (i + (t + 1))) hle1 (𝒢.le (i + t))
    have hassoc : i + (t + 1) = (i + t) + 1 := by omega
    rw [hassoc] at htower ⊢
    exact htower.symm.trans ((condExp_congr_ae (hstep (i + t))).trans (ih (Nat.le_add_right i t)))

/-! ### 4c. Near-Range and Far-Range Bounds for Fixed `(L, i, S)` -/

/-- Near-range `L²` maximal and `L¹` `r`-variation bounds on `1 ≤ n < NL`. -/
private lemma near_range_bounds {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ)
    {K : ℤ → ℂ} (hK1 : IsSizeOneKernel K 1)
    {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    (hlinf : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ 1)
    (B_const : ℕ) (L NL : ℕ) (hNL_ge : 4 ≤ NL) (hNL_le : NL ≤ B_const * 2 ^ L)
    (i : Fin k) (S : Finset (Fin k)) :
    let S_near : ℕ → X → ℂ := fun R x =>
      ∑ n ∈ Finset.Icc 1 (min R (NL - 1)), K (n : ℤ) * elemProd F P f L i S (n : ℤ) x
    (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_near R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) * (2 : ℝ) ^ (k - 1) * alphaScale F f L) ∧
    ∀ {r : ℝ}, 1 ≤ r →
      (∫⁻ x, rVariation r (fun R => S_near R x) ∂μ) ≤
        ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) * (2 : ℝ) ^ (k - 1) * alphaScale F f L) := by
  intro S_near
  let g_term : ℕ → X → ℝ≥0∞ := fun n x => ‖K (n : ℤ) * elemProd F P f L i S (n : ℤ) x‖ₑ
  let NearDom : X → ℝ≥0∞ := fun x => ∑ n ∈ Finset.Icc 1 (NL - 1), g_term n x
  have hg_m : ∀ n : ℕ, AEMeasurable (g_term n) μ := fun n =>
    ((aestronglyMeasurable_elemProd hT F P hf L i S (n : ℤ)).const_mul (K (n : ℤ))).eNorm
  have hDom_m : AEMeasurable NearDom μ :=
    (Finset.Icc 1 (NL - 1)).aemeasurable_fun_sum (fun n _ => hg_m n)
  have hmax_le : ∀ x : X, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_near R.1 x‖ₑ) ≤ NearDom x := by
    intro x
    refine iSup_le fun R => ?_
    have hsub : Finset.Icc 1 (min R.1 (NL - 1)) ⊆ Finset.Icc 1 (NL - 1) :=
      Finset.Icc_subset_Icc_right (min_le_right _ _)
    calc
      ‖S_near R.1 x‖ₑ
          ≤ ∑ n ∈ Finset.Icc 1 (min R.1 (NL - 1)), g_term n x := by
            dsimp [S_near, g_term]
            exact eNorm_sum_le _ _
      _ ≤ NearDom x := Finset.sum_le_sum_of_subset hsub
  have hvar_le : ∀ {r : ℝ}, 1 ≤ r → ∀ x : X, rVariation r (fun R => S_near R x) ≤ NearDom x := by
    intro r hr x
    unfold rVariation
    refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 => iSup_le fun hR => ?_
    calc
      (∑ j : Fin J, ‖S_near (R j.succ) x - S_near (R j.castSucc) x‖ₑ ^ r) ^ (1 / r)
          ≤ ∑ j : Fin J, ‖S_near (R j.succ) x - S_near (R j.castSucc) x‖ₑ :=
            enorm_Lp_le_L1 Finset.univ _ hr
      _ ≤ NearDom x := by
        let slice : Fin J → Finset ℕ := fun j =>
          Finset.Ioc (min (R j.castSucc) (NL - 1)) (min (R j.succ) (NL - 1))
        have hdiff_eq : ∀ j : Fin J,
            S_near (R j.succ) x - S_near (R j.castSucc) x =
              ∑ n ∈ slice j, K (n : ℤ) * elemProd F P f L i S (n : ℤ) x := by
          intro j
          set A := min (R j.castSucc) (NL - 1)
          set B := min (R j.succ) (NL - 1)
          have hAB : A ≤ B := min_le_min_right _ (hR.monotone (Fin.castSucc_le_succ j))
          have hA1 : 1 ≤ A := le_min (hR0.trans (hR.monotone (Fin.zero_le j.castSucc))) (by omega)
          have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
            rw [Finset.disjoint_left]
            intro n h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
          have hunion : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          dsimp [S_near, slice]
          change (∑ n ∈ Finset.Icc 1 B, _) - (∑ n ∈ Finset.Icc 1 A, _) = ∑ n ∈ Finset.Ioc A B, _
          rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
        have hdisj_slices : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint slice := by
          intro j₁ _ j₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro n hn1 hn2
          rw [Finset.mem_Ioc] at hn1 hn2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle_idx : j₁.succ ≤ j₂.castSucc := hlt
            have hle_R : min (R j₁.succ) (NL - 1) ≤ min (R j₂.castSucc) (NL - 1) :=
              min_le_min_right _ (hR.monotone hle_idx)
            omega
          · have hle_idx : j₂.succ ≤ j₁.castSucc := hgt
            have hle_R : min (R j₂.succ) (NL - 1) ≤ min (R j₁.castSucc) (NL - 1) :=
              min_le_min_right _ (hR.monotone hle_idx)
            omega
        have hbiUnion_sub : Finset.univ.biUnion slice ⊆ Finset.Icc 1 (NL - 1) := by
          intro n hn
          rcases Finset.mem_biUnion.mp hn with ⟨j, _, hj⟩
          rw [Finset.mem_Ioc] at hj
          have h1 : 1 ≤ min (R j.castSucc) (NL - 1) :=
            le_min (hR0.trans (hR.monotone (Fin.zero_le j.castSucc))) (by omega)
          have h2 : min (R j.succ) (NL - 1) ≤ NL - 1 := min_le_right _ _
          rw [Finset.mem_Icc]; omega
        calc
          ∑ j : Fin J, ‖S_near (R j.succ) x - S_near (R j.castSucc) x‖ₑ
              ≤ ∑ j : Fin J, ∑ n ∈ slice j, g_term n x := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [hdiff_eq j]
                exact eNorm_sum_le _ _
          _ = ∑ n ∈ Finset.univ.biUnion slice, g_term n x :=
            (Finset.sum_biUnion hdisj_slices).symm
          _ ≤ NearDom x := Finset.sum_le_sum_of_subset hbiUnion_sub
  have hDom_L2 : (∫⁻ x, NearDom x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) * (2 : ℝ) ^ (k - 1) * alphaScale F f L) := by
    have h1 := lintegral_L2_finset_sum_le (Finset.Icc 1 (NL - 1)) g_term (fun n _ => hg_m n)
    have hterm_le : ∀ n ∈ Finset.Icc 1 (NL - 1),
        (∫⁻ x, g_term n x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal ((1 / (n : ℝ)) * ((2 : ℝ) ^ (k - 1) * alphaScale F f L)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hW_aesm : AEStronglyMeasurable (K (n : ℤ) • elemProd F P f L i S (n : ℤ)) μ :=
        (aestronglyMeasurable_elemProd hT F P hf L i S (n : ℤ)).const_smul (K (n : ℤ))
      have heq_norm : (∫⁻ x, g_term n x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
          eLpNorm (K (n : ℤ) • elemProd F P f L i S (n : ℤ)) 2 μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hW_aesm]
        simp [g_term]
      rw [heq_norm, eLpNorm_const_smul]
      have hKn : ‖K (n : ℤ)‖ₑ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnz : (n : ℤ) ≠ 0 := by omega
        have hk := hK1.2 (n : ℤ) hnz
        have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
        rwa [habs] at hk
      calc
        ‖K (n : ℤ)‖ₑ * eLpNorm (elemProd F P f L i S (n : ℤ)) 2 μ
            ≤ ENNReal.ofReal (1 / (n : ℝ)) *
                ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * alphaScale F f L) :=
              mul_le_mul' hKn (eLpNorm_elemProd_two_le hT F P hf hlinf L i S (n : ℤ))
        _ = ENNReal.ofReal ((1 / (n : ℝ)) * ((2 : ℝ) ^ (k - 1) * alphaScale F f L)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    have hharm : ∑ n ∈ Finset.Icc (1 : ℕ) (NL - 1), (1 / (n : ℝ)) ≤
        ((B_const : ℝ) + 1) * ((L : ℝ) + 1) := by
      have hNL_pow : NL - 1 ≤ 2 ^ (B_const + L) := by
        calc
          NL - 1 ≤ NL := Nat.sub_le NL 1
          _ ≤ B_const * 2 ^ L := hNL_le
          _ ≤ 2 ^ B_const * 2 ^ L := Nat.mul_le_mul_right _ (nat_le_two_pow B_const)
          _ = 2 ^ (B_const + L) := (pow_add 2 B_const L).symm
      calc
        ∑ n ∈ Finset.Icc (1 : ℕ) (NL - 1), (1 / (n : ℝ))
            ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (B_const + L)), (1 / (n : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right hNL_pow) (fun _ _ _ => by positivity)
        _ ≤ ((B_const + L : ℕ) : ℝ) + 1 := harmonic_two_pow_le (B_const + L)
        _ ≤ ((B_const : ℝ) + 1) * ((L : ℝ) + 1) := by
          push_cast
          have hBL : 0 ≤ (B_const : ℝ) * (L : ℝ) := by positivity
          linarith
    have hW_nn : 0 ≤ (2 : ℝ) ^ (k - 1) * alphaScale F f L :=
      mul_nonneg (by positivity) (alphaScale_nonneg F f L)
    calc
      (∫⁻ x, NearDom x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ ∑ n ∈ Finset.Icc 1 (NL - 1),
              ENNReal.ofReal ((1 / (n : ℝ)) * ((2 : ℝ) ^ (k - 1) * alphaScale F f L)) :=
            h1.trans (Finset.sum_le_sum hterm_le)
      _ = ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 (NL - 1), (1 / (n : ℝ))) *
            ((2 : ℝ) ^ (k - 1) * alphaScale F f L)) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      _ ≤ ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) *
            (2 : ℝ) ^ (k - 1) * alphaScale F f L) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right hharm hW_nn
          linarith
  refine ⟨?_, fun {r} hr => ?_⟩
  · calc
      (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_near R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ (∫⁻ x, NearDom x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow
              (lintegral_mono fun x => ENNReal.rpow_le_rpow (hmax_le x) (by norm_num))
              (by norm_num)
      _ ≤ ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) *
            (2 : ℝ) ^ (k - 1) * alphaScale F f L) := hDom_L2
  · calc
      ∫⁻ x, rVariation r (fun R => S_near R x) ∂μ
          ≤ ∫⁻ x, NearDom x ∂μ := lintegral_mono (hvar_le hr)
      _ ≤ (∫⁻ x, NearDom x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
        lintegral_le_L2_of_prob NearDom hDom_m
      _ ≤ ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) *
            (2 : ℝ) ^ (k - 1) * alphaScale F f L) := hDom_L2

/-- Far-range `L²` maximal and `L¹` `r`-variation bounds on `NL ≤ n ≤ R` via `lemma_3_2_peel_comm`,
Doob's maximal inequality (`lemma_2_1_a`), and Lépingle's `r`-variation inequality (`lemma_2_1_c`). -/
private lemma far_range_bounds {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    {K : ℤ → ℂ} (hK1 : IsSizeOneKernel K 1)
    {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    (hlinf : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ 1)
    (L NL : ℕ) (hNL_ge4 : 4 ≤ NL) (hNL1 : n0 ≤ NL)
    (hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ (NL : ℝ))
    (hDL_le : 2 ^ (L + 1) + 1 ≤ NL)
    (i : Fin k) (S : Finset (Fin k)) (hiS : i ∈ S) :
    let S_far : ℕ → X → ℂ := fun R x =>
      ∑ n ∈ Finset.Icc NL R, K (n : ℤ) * elemProd F P f L i S (n : ℤ) x
    (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_far R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L) ∧
    ∀ {r : ℝ}, 2 < r →
      (∫⁻ x, rVariation r (fun R => S_far R x) ∂μ) ≤
        ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L) := by
  intro S_far
  set DL : ℕ := 2 ^ (L + 1) + 1
  have hDL_pos : 0 < DL := by positivity
  have hDL_r_pos : (0 : ℝ) < (DL : ℝ) := Nat.cast_pos.mpr hDL_pos
  have hS_ne : S.Nonempty := ⟨i, hiS⟩
  let mmax : Fin k := (S.image σ.symm).max' (hS_ne.image _)
  let jstar : Fin k := σ mmax
  have hjstar : jstar ∈ S := by
    have hmem : mmax ∈ S.image σ.symm := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨j, hjS, hjeq⟩
    have : σ mmax = j := by rw [← hjeq, Equiv.apply_symm_apply]
    rwa [← this] at hjS
  have hjmax : ∀ j ∈ S, σ.symm j ≤ σ.symm jstar := by
    intro j hjS
    change σ.symm j ≤ σ.symm (σ mmax)
    rw [Equiv.symm_apply_apply]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hjS)
  let nm : ℕ → ℕ → ℤ := fun b m => (NL + b + m * DL : ℕ)
  let U : ℕ → ℕ → X → ℂ := fun b q x =>
    ∑ m ∈ Finset.range q, K (nm b m) * elemProd F P f L i S (nm b m) x
  have hU_aesm : ∀ b q : ℕ, AEStronglyMeasurable (U b q) μ := by
    intro b q
    induction q with
    | zero => exact aestronglyMeasurable_const
    | succ q ih =>
      have heq : U b (q + 1) = fun x =>
          U b q x + K (nm b q) * elemProd F P f L i S (nm b q) x := by
        ext x; simp [U, Finset.sum_range_succ]
      rw [heq]
      exact ih.add ((aestronglyMeasurable_elemProd hT F P hf L i S (nm b q)).const_mul _)
  have hSfar_eq : ∀ (R : ℕ) (x : X),
      S_far R x = ∑ b ∈ Finset.range DL, U b (countMod NL DL b R) x := by
    intro R x
    exact sum_Icc_eq_sum_mod (by omega) hDL_pos
      (fun n => K (n : ℤ) * elemProd F P f L i S (n : ℤ) x) R
  have hclass_fin : ∀ (b M : ℕ),
      ((∫⁻ x, martingaleMax (U b) (M + 1) x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ))) ∧
      (∀ {r : ℝ}, 2 < r →
        ∫⁻ x, rVariationFin r (M + 1) (fun s => U b s x) ∂μ ≤
          ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
            alphaScale F f L / (DL : ℝ))) := by
    intro b M
    have hpeel := lemma_3_2_peel_comm hT F n0 c0 σ hc0 hmono hsep L NL hNL1 hNL2
      S hS_ne jstar hjstar hjmax (elemFactor F f L i S)
      (fun j => elemFactor_memLp_top F hf L i S j)
      (elemFactor_in_S F hf L i S)
      (elemFactor_out_S F f L i S hiS) b
    let Y : ℕ → X → ℂ := fun m => elemProd F P f L i S (nm b m)
    have hY_meas : ∀ m : ℕ,
        AEStronglyMeasurable[F.sigma (evalInt (P jstar) (nm b m) + (2 ^ L : ℤ))] (Y m) μ :=
      fun m => (hpeel.1 m).1
    have hY_zero : ∀ m : ℕ,
        μ[Y m | F.sigma (evalInt (P jstar) (nm b m) - (2 ^ L : ℤ))] =ᵐ[μ] 0 :=
      fun m => (hpeel.1 m).2
    let Ymk : ℕ → X → ℂ := fun m => (hY_meas m).mk (Y m)
    have hYmk_sm : ∀ m : ℕ,
        StronglyMeasurable[F.sigma (evalInt (P jstar) (nm b m) + (2 ^ L : ℤ))] (Ymk m) :=
      fun m => (hY_meas m).stronglyMeasurable_mk
    have hYmk_ae : ∀ m : ℕ, Y m =ᵐ[μ] Ymk m := fun m => (hY_meas m).ae_eq_mk
    have hYmk_zero : ∀ m : ℕ,
        μ[Ymk m | F.sigma (evalInt (P jstar) (nm b m) - (2 ^ L : ℤ))] =ᵐ[μ] 0 :=
      fun m => (condExp_congr_ae (hYmk_ae m)).symm.trans (hY_zero m)
    let d : ℕ → X → ℂ := fun m x => K (nm b m) * Ymk m x
    let Umk : ℕ → X → ℂ := fun q x => ∑ m ∈ Finset.range q, d m x
    have hae_all_m : ∀ᵐ x ∂μ, ∀ m : ℕ, Y m x = Ymk m x := ae_all_iff.mpr hYmk_ae
    have hae_U_eq : ∀ᵐ x ∂μ, ∀ q : ℕ, U b q x = Umk q x := by
      filter_upwards [hae_all_m] with x hx q
      refine Finset.sum_congr rfl fun m _ => ?_
      change K (nm b m) * Y m x = K (nm b m) * Ymk m x
      rw [hx m]
    have hd_L2 : ∀ m : ℕ, MemLp (d m) 2 μ := by
      intro m
      have hYm2 : MemLp (Y m) 2 μ := memLp_two_elemProd hT F P hf hlinf L i S (nm b m)
      exact (hYm2.ae_eq (hYmk_ae m)).const_mul (K (nm b m))
    have hd_int : ∀ m : ℕ, Integrable (d m) μ := fun m => (hd_L2 m).integrable one_le_two
    have hd_sq_le : ∀ m : ℕ,
        ∫⁻ x, ‖d m x‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal ((1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) *
            ((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) := by
      intro m
      have hae_d : ∀ᵐ x ∂μ, ‖d m x‖ₑ ^ (2 : ℝ) =
          ‖K (nm b m)‖ₑ ^ (2 : ℝ) * ‖Y m x‖ₑ ^ (2 : ℝ) := by
        filter_upwards [hYmk_ae m] with x hx
        dsimp [d]
        rw [← hx, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [lintegral_congr_ae hae_d, lintegral_const_mul' _ _
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top).ne]
      have hK_sq : ‖K (nm b m)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) := by
        rw [← ofReal_norm]
        have hnz : nm b m ≠ 0 := by
          change ((NL + b + m * DL : ℕ) : ℤ) ≠ 0
          omega
        have hk := hK1.2 (nm b m) hnz
        have habs : |((nm b m : ℤ) : ℝ)| = ((NL + b + m * DL : ℕ) : ℝ) := by
          have hcast : ((nm b m : ℤ) : ℝ) = ((NL + b + m * DL : ℕ) : ℝ) := by
            change (((NL + b + m * DL : ℕ) : ℤ) : ℝ) = ((NL + b + m * DL : ℕ) : ℝ)
            exact Int.cast_natCast _
          rw [hcast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [habs] at hk
        calc
          (ENNReal.ofReal ‖K (nm b m)‖) ^ (2 : ℝ)
              ≤ (ENNReal.ofReal (1 / ((NL + b + m * DL : ℕ) : ℝ))) ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk) (by norm_num)
          _ = ENNReal.ofReal ((1 / ((NL + b + m * DL : ℕ) : ℝ)) ^ (2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
          _ = ENNReal.ofReal (1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) := by
            congr 1
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
      calc
        ‖K (nm b m)‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖Y m x‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ENNReal.ofReal (1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) *
                ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) :=
              mul_le_mul' hK_sq (lintegral_sq_elemProd_le hT F P hf hlinf L i S (nm b m))
        _ = ENNReal.ofReal ((1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) *
              ((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    have hsum_d_sq : ∑ m ∈ Finset.range (M + 1), ∫⁻ x, ‖d m x‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2) := by
      calc
        ∑ m ∈ Finset.range (M + 1), ∫⁻ x, ‖d m x‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ∑ m ∈ Finset.range (M + 1),
                ENNReal.ofReal ((1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2) *
                  ((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) :=
              Finset.sum_le_sum fun m _ => hd_sq_le m
        _ = ENNReal.ofReal ((∑ m ∈ Finset.range (M + 1),
              (1 / ((NL + b + m * DL : ℕ) : ℝ) ^ 2)) *
              ((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        _ ≤ ENNReal.ofReal ((2 / (DL : ℝ) ^ 2) *
              ((2 : ℝ) ^ (k - 1) * alphaScale F f L) ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (inv_sq_arith_prog_sum_le hDL_pos hDL_le b M) (sq_nonneg _))
        _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2) := by
          congr 1; ring
    have hsqrt_bound : (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2)) ^
        ((1 : ℝ) / 2) =
        ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
      have hA_nn : 0 ≤ (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ) :=
        div_nonneg (mul_nonneg (by positivity) (alphaScale_nonneg F f L)) hDL_r_pos.le
      have h2A_nn : 0 ≤ 2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2 := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg h2A_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hA_nn]
      ring
    have hsum_Icc_one : ∀ (u : ℕ → ℝ≥0∞) (K : ℕ),
        ∑ q ∈ Finset.Icc 1 (K + 1), u q = ∑ m ∈ Finset.range (K + 1), u (m + 1) := by
      intro u K
      induction K with
      | zero => simp
      | succ K ih =>
        have hIcc_succ : Finset.Icc 1 (K + 1 + 1) = insert (K + 1 + 1) (Finset.Icc 1 (K + 1)) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : K + 1 + 1 ∉ Finset.Icc 1 (K + 1) := by simp
        rw [hIcc_succ, Finset.sum_insert hnot, ih, add_comm]
        exact (Finset.sum_range_succ (fun m => u (m + 1)) (K + 1)).symm
    rcases hmono jstar with hinc | hdec
    · let seqA : ℕ → MeasurableSpace X
        | 0 => F.sigma (evalInt (P jstar) (nm b 0) - (2 ^ L : ℤ))
        | m + 1 => F.sigma (evalInt (P jstar) (nm b m) + (2 ^ L : ℤ))
      have hmonoA : Monotone seqA := by
        refine monotone_nat_of_le_succ fun q => ?_
        cases q with
        | zero =>
          change F.sigma (evalInt (P jstar) (nm b 0) - (2 ^ L : ℤ)) ≤
            F.sigma (evalInt (P jstar) (nm b 0) + (2 ^ L : ℤ))
          refine F.mono ?_
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          linarith
        | succ m =>
          change F.sigma (evalInt (P jstar) (nm b m) + (2 ^ L : ℤ)) ≤
            F.sigma (evalInt (P jstar) (nm b (m + 1)) + (2 ^ L : ℤ))
          have hstep_sig := hpeel.2.1 hinc (m + 1) (Nat.succ_pos m)
          simp only [Nat.add_sub_cancel] at hstep_sig
          refine hstep_sig.trans (F.mono ?_)
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          linarith
      let 𝒢A : Filtration ℕ m0 :=
        { seq := seqA
          mono' := hmonoA
          le' := fun q => by cases q <;> exact F.le_ambient _ }
      have hd_measA : ∀ m : ℕ, StronglyMeasurable[𝒢A (m + 1)] (d m) :=
        fun m => stronglyMeasurable_const.mul (hYmk_sm m)
      have hd_zeroA : ∀ m : ℕ, μ[d m | 𝒢A m] =ᵐ[μ] 0 := by
        intro m
        have hle_minus : 𝒢A m ≤ F.sigma (evalInt (P jstar) (nm b m) - (2 ^ L : ℤ)) := by
          cases m with
          | zero => exact le_rfl
          | succ m =>
            have h1 := hpeel.2.1 hinc (m + 1) (Nat.succ_pos m)
            simp only [Nat.add_sub_cancel] at h1
            exact h1
        have hdm_minus : μ[d m | F.sigma (evalInt (P jstar) (nm b m) - (2 ^ L : ℤ))] =ᵐ[μ] 0 := by
          have hsmul : d m = K (nm b m) • Ymk m := rfl
          rw [hsmul]
          exact (condExp_smul (K (nm b m)) (Ymk m) _).trans
            ((hYmk_zero m).mono fun x hx => by simp [hx])
        have htower := condExp_condExp_of_le (μ := μ) (f := d m) hle_minus (F.le_ambient _)
        exact htower.symm.trans ((condExp_congr_ae hdm_minus).trans (by simp))
      have hMartA : Martingale Umk 𝒢A μ :=
        martingale_of_step 𝒢A d hd_int hd_measA hd_zeroA
      have hUmk0 : Umk 0 = 0 := by ext x; simp [Umk]
      have hUmk_L2 : ∀ q ≤ M + 1, MemLp (Umk q) 2 μ := by
        intro q _
        induction q with
        | zero =>
          change MemLp (fun _ => (0 : ℂ)) 2 μ
          exact memLp_const 0
        | succ q ih =>
          have heq : Umk (q + 1) = Umk q + d q := by
            ext x; simp [Umk, Finset.sum_range_succ]
          rw [heq]
          exact (ih (by omega)).add (hd_L2 q)
      have h21a := lemma_2_1_a (Nat.succ_pos M) hMartA hUmk0 hUmk_L2
      have hZN_sq : ∫⁻ x, ‖Umk (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2) := by
        rw [h21a.2]
        have hreindex : ∑ q ∈ Finset.Icc 1 (M + 1),
            ∫⁻ x, ‖Umk q x - Umk (q - 1) x‖ₑ ^ (2 : ℝ) ∂μ =
            ∑ m ∈ Finset.range (M + 1), ∫⁻ x, ‖d m x‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [hsum_Icc_one _ M]
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1; ext x
          have hdiff : Umk (m + 1) x - Umk m x = d m x := by
            simp [Umk, Finset.sum_range_succ]
          simp only [Nat.add_sub_cancel, hdiff]
        rw [hreindex]
        exact hsum_d_sq
      have hZN_norm : (∫⁻ x, ‖Umk (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
        calc
          (∫⁻ x, ‖Umk (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
              ≤ (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2)) ^
                  ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hZN_sq (by norm_num)
          _ = ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
            hsqrt_bound
      refine ⟨?_, fun {r} hr => ?_⟩
      · have hae_max : ∀ᵐ x ∂μ,
            martingaleMax (U b) (M + 1) x ^ (2 : ℝ) = martingaleMax Umk (M + 1) x ^ (2 : ℝ) := by
          filter_upwards [hae_U_eq] with x hx
          congr 1
          unfold martingaleMax
          exact iSup_congr fun q => by rw [hx q.1]
        rw [lintegral_congr_ae hae_max]
        calc
          (∫⁻ x, martingaleMax Umk (M + 1) x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
              ≤ 2 * (∫⁻ x, ‖Umk (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := h21a.1
          _ ≤ ENNReal.ofReal 4 *
                ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
              have h24 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by norm_num
              exact mul_le_mul' h24 hZN_norm
          _ = ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
      · have h21c := (lemma_2_1_c (Nat.succ_pos M) hMartA hUmk0 hUmk_L2 hr).2
        have hae_var : ∀ᵐ x ∂μ,
            rVariationFin r (M + 1) (fun s => U b s x) =
              rVariationFin r (M + 1) (fun s => Umk s x) := by
          filter_upwards [hae_U_eq] with x hx
          have hfun : (fun s => U b s x) = (fun s => Umk s x) := funext hx
          rw [hfun]
        rw [lintegral_congr_ae hae_var]
        have hlep_nn : 0 ≤ 1 + lepingleConst r := by
          unfold lepingleConst
          have hpow : (1 : ℝ) < (2 : ℝ) ^ (r - 2) :=
            Real.one_lt_rpow (by norm_num) (by linarith)
          have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
            div_nonneg (by positivity) (by linarith)
          linarith
        calc
          ∫⁻ x, rVariationFin r (M + 1) (fun s => Umk s x) ∂μ
              ≤ ENNReal.ofReal (1 + lepingleConst r) *
                  (∫⁻ x, ‖Umk (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := h21c
          _ ≤ ENNReal.ofReal (1 + lepingleConst r) *
                ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
              mul_le_mul_right hZN_norm _
          _ = ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
                alphaScale F f L / (DL : ℝ)) := by
              rw [← ENNReal.ofReal_mul hlep_nn]
              congr 1; ring
    · let drev : ℕ → X → ℂ := fun t => if t ≤ M then d (M - t) else 0
      let Zrev : ℕ → X → ℂ := fun q x => ∑ t ∈ Finset.range q, drev t x
      let seqB : ℕ → MeasurableSpace X := fun q =>
        if q = 0 then F.sigma (evalInt (P jstar) (nm b M) - (2 ^ L : ℤ))
        else if q ≤ M + 1 then F.sigma (evalInt (P jstar) (nm b (M - (q - 1))) + (2 ^ L : ℤ))
        else F.sigma (evalInt (P jstar) (nm b 0) + (2 ^ L : ℤ))
      have hmonoB : Monotone seqB := by
        refine monotone_nat_of_le_succ fun q => ?_
        by_cases hq0 : q = 0
        · subst hq0
          change F.sigma (evalInt (P jstar) (nm b M) - (2 ^ L : ℤ)) ≤
            F.sigma (evalInt (P jstar) (nm b M) + (2 ^ L : ℤ))
          refine F.mono ?_
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          linarith
        · by_cases hqM : q < M + 1
          · have hqle1 : q ≤ M + 1 := hqM.le
            have hqle2 : q + 1 ≤ M + 1 := hqM
            have h1q : 1 ≤ q := Nat.pos_of_ne_zero hq0
            have hqM' : q ≤ M := by omega
            have hlhs : seqB q =
                F.sigma (evalInt (P jstar) (nm b (M - (q - 1))) + (2 ^ L : ℤ)) := by
              simp [seqB, hq0, hqle1]
            have hrhs : seqB (q + 1) =
                F.sigma (evalInt (P jstar) (nm b (M - q)) + (2 ^ L : ℤ)) := by
              simp [seqB, hqle2]
            rw [hlhs, hrhs]
            have hstep_sig := hpeel.2.2 hdec M q h1q hqM'
            refine hstep_sig.trans (F.mono ?_)
            have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
            linarith
          · by_cases hqeq : q = M + 1
            · subst hqeq
              have hnot2 : ¬ (M + 1 + 1 ≤ M + 1) := by omega
              have hlhs : seqB (M + 1) = F.sigma (evalInt (P jstar) (nm b 0) + (2 ^ L : ℤ)) := by
                simp [seqB]
              have hrhs : seqB (M + 1 + 1) = F.sigma (evalInt (P jstar) (nm b 0) + (2 ^ L : ℤ)) := by
                simp [seqB, hnot2]
              rw [hlhs, hrhs]
            · have hnot1 : ¬ (q ≤ M + 1) := by omega
              have hnot2 : ¬ (q + 1 ≤ M + 1) := by omega
              simp [seqB, hq0, hnot1, hnot2]
      let 𝒢B : Filtration ℕ m0 :=
        { seq := seqB
          mono' := hmonoB
          le' := fun q => by
            dsimp [seqB]
            split_ifs <;> exact F.le_ambient _ }
      have hdrev_int : ∀ t : ℕ, Integrable (drev t) μ := by
        intro t; dsimp [drev]; split_ifs
        · exact hd_int (M - t)
        · exact integrable_zero _ _ _
      have hdrev_meas : ∀ t : ℕ, StronglyMeasurable[𝒢B (t + 1)] (drev t) := by
        intro t
        dsimp [drev]
        by_cases htM : t ≤ M
        · simp only [htM, ↓reduceIte]
          have h1 : 𝒢B (t + 1) = F.sigma (evalInt (P jstar) (nm b (M - t)) + (2 ^ L : ℤ)) := by
            change seqB (t + 1) = _
            dsimp [seqB]
            have hle : t + 1 ≤ M + 1 := Nat.add_le_add_right htM 1
            simp [hle]
          rw [h1]
          exact stronglyMeasurable_const.mul (hYmk_sm (M - t))
        · simp only [htM, ↓reduceIte]
          exact stronglyMeasurable_zero
      have hdrev_zero : ∀ t : ℕ, μ[drev t | 𝒢B t] =ᵐ[μ] 0 := by
        intro t
        dsimp [drev]
        by_cases htM : t ≤ M
        · simp only [htM, ↓reduceIte]
          have hle_minus : 𝒢B t ≤ F.sigma (evalInt (P jstar) (nm b (M - t)) - (2 ^ L : ℤ)) := by
            change seqB t ≤ _
            dsimp [seqB]
            by_cases ht0 : t = 0
            · subst ht0; simp
            · have h1t : 1 ≤ t := Nat.pos_of_ne_zero ht0
              have htle1 : t ≤ M + 1 := htM.trans (Nat.le_succ M)
              simp only [ht0, ↓reduceIte, htle1]
              exact hpeel.2.2 hdec M t h1t htM
          have hdm_minus :
              μ[d (M - t) | F.sigma (evalInt (P jstar) (nm b (M - t)) - (2 ^ L : ℤ))] =ᵐ[μ] 0 := by
            have hsmul : d (M - t) = K (nm b (M - t)) • Ymk (M - t) := rfl
            rw [hsmul]
            exact (condExp_smul (K (nm b (M - t))) (Ymk (M - t)) _).trans
              ((hYmk_zero (M - t)).mono fun x hx => by simp [hx])
          have htower := condExp_condExp_of_le (μ := μ) (f := d (M - t)) hle_minus (F.le_ambient _)
          exact htower.symm.trans ((condExp_congr_ae hdm_minus).trans (by simp))
        · simp only [htM, ↓reduceIte]
          simp
      have hMartB : Martingale Zrev 𝒢B μ :=
        martingale_of_step 𝒢B drev hdrev_int hdrev_meas hdrev_zero
      have hZrev0 : Zrev 0 = 0 := by ext x; simp [Zrev]
      have hZrev_L2 : ∀ q ≤ M + 1, MemLp (Zrev q) 2 μ := by
        intro q _
        induction q with
        | zero =>
          change MemLp (fun _ => (0 : ℂ)) 2 μ
          exact memLp_const 0
        | succ q ih =>
          have heq : Zrev (q + 1) = Zrev q + drev q := by
            ext x; simp [Zrev, Finset.sum_range_succ]
          rw [heq]
          refine (ih (by omega)).add ?_
          dsimp [drev]
          split_ifs
          · exact hd_L2 (M - q)
          · exact memLp_const 0
      have h21a := lemma_2_1_a (Nat.succ_pos M) hMartB hZrev0 hZrev_L2
      have hZN_sq : ∫⁻ x, ‖Zrev (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2) := by
        rw [h21a.2]
        have hreindex : ∑ q ∈ Finset.Icc 1 (M + 1),
            ∫⁻ x, ‖Zrev q x - Zrev (q - 1) x‖ₑ ^ (2 : ℝ) ∂μ =
            ∑ m ∈ Finset.range (M + 1), ∫⁻ x, ‖d m x‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [hsum_Icc_one _ M]
          have hstep_eq : (∑ t ∈ Finset.range (M + 1),
              ∫⁻ x, ‖Zrev (t + 1) x - Zrev ((t + 1) - 1) x‖ₑ ^ (2 : ℝ) ∂μ) =
              ∑ t ∈ Finset.range (M + 1), ∫⁻ x, ‖d (M - t) x‖ₑ ^ (2 : ℝ) ∂μ := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            congr 1; ext x
            simp only [Nat.add_sub_cancel]
            have hdiff : Zrev (t + 1) x - Zrev t x = d (M - t) x := by
              simp [Zrev, Finset.sum_range_succ, drev, htM]
            rw [hdiff]
          rw [hstep_eq]
          exact Finset.sum_range_reflect (fun m => ∫⁻ x, ‖d m x‖ₑ ^ (2 : ℝ) ∂μ) (M + 1)
        rw [hreindex]
        exact hsum_d_sq
      have hZN_norm : (∫⁻ x, ‖Zrev (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
        calc
          (∫⁻ x, ‖Zrev (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
              ≤ (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) ^ 2)) ^
                  ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hZN_sq (by norm_num)
          _ = ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
            hsqrt_bound
      have hrev_id : ∀ (x : X) (s : ℕ), s ≤ M + 1 →
          Umk s x = Zrev (M + 1) x - Zrev (M + 1 - s) x := by
        intro x s hs
        induction s with
        | zero =>
          simp [Umk]
        | succ s ih =>
          have hsM : s ≤ M := Nat.lt_succ_iff.mp hs
          have ihs := ih (hsM.trans (Nat.le_succ M))
          have hU_succ : Umk (s + 1) x = Umk s x + d s x := by
            simp [Umk, Finset.sum_range_succ]
          have hsub_eq : M + 1 - s = (M - s) + 1 := by omega
          have hsub_eq2 : M + 1 - (s + 1) = M - s := by omega
          have hZ_succ : Zrev ((M - s) + 1) x = Zrev (M - s) x + d s x := by
            have h1 : M - s ≤ M := Nat.sub_le M s
            have h2 : M - (M - s) = s := Nat.sub_sub_self hsM
            simp [Zrev, Finset.sum_range_succ, drev, h1, h2]
          rw [hU_succ, ihs, hsub_eq, hsub_eq2, hZ_succ]
          ring
      refine ⟨?_, fun {r} hr => ?_⟩
      · have hae_max_le : ∀ᵐ x ∂μ,
            martingaleMax (U b) (M + 1) x ^ (2 : ℝ) ≤
              (2 * martingaleMax Zrev (M + 1) x) ^ (2 : ℝ) := by
          filter_upwards [hae_U_eq] with x hx
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          unfold martingaleMax
          refine iSup_le fun q => ?_
          have hq_le : q.1 ≤ M + 1 := Nat.lt_succ_iff.mp q.2
          rw [hx q.1, hrev_id x q.1 hq_le]
          have h1 : ‖Zrev (M + 1) x‖ₑ ≤ ⨆ m : Fin (M + 1 + 1), ‖Zrev m.1 x‖ₑ :=
            le_iSup (fun m : Fin (M + 1 + 1) => ‖Zrev m.1 x‖ₑ) ⟨M + 1, Nat.lt_succ_self _⟩
          have h2 : ‖Zrev (M + 1 - q.1) x‖ₑ ≤ ⨆ m : Fin (M + 1 + 1), ‖Zrev m.1 x‖ₑ :=
            le_iSup (fun m : Fin (M + 1 + 1) => ‖Zrev m.1 x‖ₑ) ⟨M + 1 - q.1, by omega⟩
          calc
            ‖Zrev (M + 1) x - Zrev (M + 1 - q.1) x‖ₑ
                ≤ ‖Zrev (M + 1) x‖ₑ + ‖Zrev (M + 1 - q.1) x‖ₑ := eNorm_sub_le
            _ ≤ (⨆ m : Fin (M + 1 + 1), ‖Zrev m.1 x‖ₑ) +
                  (⨆ m : Fin (M + 1 + 1), ‖Zrev m.1 x‖ₑ) := add_le_add h1 h2
            _ = 2 * ⨆ m : Fin (M + 1 + 1), ‖Zrev m.1 x‖ₑ := (two_mul _).symm
        calc
          (∫⁻ x, martingaleMax (U b) (M + 1) x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
              ≤ (∫⁻ x, (2 * martingaleMax Zrev (M + 1) x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
                ENNReal.rpow_le_rpow (lintegral_mono_ae hae_max_le) (by norm_num)
          _ = 2 * (∫⁻ x, martingaleMax Zrev (M + 1) x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
                simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
                rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)).ne,
                  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                  ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
          _ ≤ 2 * (2 * (∫⁻ x, ‖Zrev (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_right h21a.1 _
          _ = ENNReal.ofReal 4 * (∫⁻ x, ‖Zrev (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
            rw [← mul_assoc]
            congr 1; norm_num
          _ ≤ ENNReal.ofReal 4 *
                ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
              mul_le_mul_right hZN_norm _
          _ = ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
      · have h21c := (lemma_2_1_c (Nat.succ_pos M) hMartB hZrev0 hZrev_L2 hr).2
        have hae_var_le : ∀ᵐ x ∂μ,
            rVariationFin r (M + 1) (fun s => U b s x) ≤
              rVariationFin r (M + 1) (fun q => Zrev q x) := by
          filter_upwards [hae_U_eq] with x hx
          have hfun : (fun s => U b s x) = (fun s => Umk s x) := funext hx
          rw [hfun]
          exact rVariationFin_rev_le (fun s => Umk s x) (fun q => Zrev q x) (hrev_id x)
        have hlep_nn : 0 ≤ 1 + lepingleConst r := by
          unfold lepingleConst
          have hpow : (1 : ℝ) < (2 : ℝ) ^ (r - 2) :=
            Real.one_lt_rpow (by norm_num) (by linarith)
          have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
            div_nonneg (by positivity) (by linarith)
          linarith
        calc
          ∫⁻ x, rVariationFin r (M + 1) (fun s => U b s x) ∂μ
              ≤ ∫⁻ x, rVariationFin r (M + 1) (fun q => Zrev q x) ∂μ :=
                lintegral_mono_ae hae_var_le
          _ ≤ ENNReal.ofReal (1 + lepingleConst r) *
                (∫⁻ x, ‖Zrev (M + 1) x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := h21c
          _ ≤ ENNReal.ofReal (1 + lepingleConst r) *
                ENNReal.ofReal (Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
              mul_le_mul_right hZN_norm _
          _ = ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
                alphaScale F f L / (DL : ℝ)) := by
              rw [← ENNReal.ofReal_mul hlep_nn]
              congr 1; ring
  refine ⟨?_, fun {r} hr => ?_⟩
  · let g_b : ℕ → X → ℝ≥0∞ := fun b x =>
      ⨆ R : {R : ℕ // 1 ≤ R}, ‖U b (countMod NL DL b R.1) x‖ₑ
    have hg_b_m : ∀ b : ℕ, AEMeasurable (g_b b) μ := fun b =>
      aemeasurable_iSup_ge_one (fun R => U b (countMod NL DL b R))
        (fun R => hU_aesm b (countMod NL DL b R))
    have hgb_L2 : ∀ b ∈ Finset.range DL,
        (∫⁻ x, g_b b x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) := by
      intro b _
      have hle_sup : ∀ x : X, g_b b x ^ (2 : ℝ) ≤
          ⨆ M : ℕ, martingaleMax (U b) (M + 1) x ^ (2 : ℝ) := by
        intro x
        rw [← rpow_iSup_nat (by norm_num)]
        refine ENNReal.rpow_le_rpow (iSup_le fun R => ?_) (by norm_num)
        have hc_le : countMod NL DL b R.1 ≤ R.1 + 1 := countMod_le
        calc
          ‖U b (countMod NL DL b R.1) x‖ₑ
              ≤ martingaleMax (U b) (R.1 + 1) x :=
                le_iSup (fun q : Fin (R.1 + 1 + 1) => ‖U b q.1 x‖ₑ)
                  ⟨countMod NL DL b R.1, Nat.lt_succ_of_le hc_le⟩
          _ ≤ ⨆ M : ℕ, martingaleMax (U b) (M + 1) x :=
            le_iSup (fun M : ℕ => martingaleMax (U b) (M + 1) x) R.1
      have hm_M : ∀ M : ℕ, AEMeasurable (fun x => martingaleMax (U b) (M + 1) x ^ (2 : ℝ)) μ :=
        fun M => (aemeasurable_martingaleMax (U b) (M + 1) (hU_aesm b)).pow_const _
      have hmono_M : Monotone (fun (M : ℕ) x => martingaleMax (U b) (M + 1) x ^ (2 : ℝ)) := by
        intro M₁ M₂ hle x
        refine ENNReal.rpow_le_rpow (iSup_le fun q => ?_) (by norm_num)
        exact le_iSup (fun q' : Fin (M₂ + 1 + 1) => ‖U b q'.1 x‖ₑ)
          ⟨q.1, lt_of_lt_of_le q.2 (by omega)⟩
      calc
        (∫⁻ x, g_b b x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ (∫⁻ x, (⨆ M : ℕ, martingaleMax (U b) (M + 1) x ^ (2 : ℝ)) ∂μ) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow (lintegral_mono hle_sup) (by norm_num)
        _ = (⨆ M : ℕ, ∫⁻ x, martingaleMax (U b) (M + 1) x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
              rw [lintegral_iSup' hm_M (ae_of_all μ fun x M₁ M₂ hle => hmono_M hle x)]
        _ = ⨆ M : ℕ, (∫⁻ x, martingaleMax (U b) (M + 1) x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
              rpow_iSup_nat (by norm_num)
        _ ≤ ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
              iSup_le fun M => (hclass_fin b M).1
    have hpoint_far : ∀ x : X,
        (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_far R.1 x‖ₑ) ≤ ∑ b ∈ Finset.range DL, g_b b x := by
      intro x
      refine iSup_le fun R => ?_
      rw [hSfar_eq R.1 x]
      calc
        ‖∑ b ∈ Finset.range DL, U b (countMod NL DL b R.1) x‖ₑ
            ≤ ∑ b ∈ Finset.range DL, ‖U b (countMod NL DL b R.1) x‖ₑ := eNorm_sum_le _ _
        _ ≤ ∑ b ∈ Finset.range DL, g_b b x :=
          Finset.sum_le_sum fun b _ => le_iSup (fun R' : {R : ℕ // 1 ≤ R} =>
            ‖U b (countMod NL DL b R'.1) x‖ₑ) R
    calc
      (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_far R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ (∫⁻ x, (∑ b ∈ Finset.range DL, g_b b x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow
              (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpoint_far x) (by norm_num))
              (by norm_num)
      _ ≤ ∑ b ∈ Finset.range DL, (∫⁻ x, g_b b x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
        lintegral_L2_finset_sum_le (Finset.range DL) g_b (fun b _ => hg_b_m b)
      _ ≤ ∑ _b ∈ Finset.range DL,
            ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ)) :=
        Finset.sum_le_sum hgb_L2
      _ = ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L) := by
        have hnn : 0 ≤ 4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L / (DL : ℝ) :=
          div_nonneg (mul_nonneg (by positivity) (alphaScale_nonneg F f L)) hDL_r_pos.le
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hDL_r_pos.ne']
  · have hr_pos : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hvar_b : ∀ b ∈ Finset.range DL,
        ∫⁻ x, rVariation r (fun R => U b (countMod NL DL b R) x) ∂μ ≤
          ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
            alphaScale F f L / (DL : ℝ)) := by
      intro b _
      have hle_sup : ∀ x : X,
          rVariation r (fun R => U b (countMod NL DL b R) x) ≤
            ⨆ M : ℕ, rVariationFin r (M + 1) (fun s => U b s x) := by
        intro x
        unfold rVariation
        refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 => iSup_le fun hR => ?_
        let q : Fin (J + 1) → ℕ := fun t => countMod NL DL b (R t)
        have hq_mono : Monotone q := (countMod_mono NL DL b).comp hR.monotone
        let M₀ : ℕ := q (Fin.last J)
        have hq_last : q (Fin.last J) ≤ M₀ + 1 := Nat.le_succ M₀
        calc
          (∑ j : Fin J, ‖U b (q j.succ) x - U b (q j.castSucc) x‖ₑ ^ r) ^ (1 / r)
              ≤ rVariationFin r (M₀ + 1) (fun s => U b s x) :=
                rVariationFin_le_of_monotone hr_pos (fun s => U b s x) J q hq_mono hq_last
          _ ≤ ⨆ M : ℕ, rVariationFin r (M + 1) (fun s => U b s x) :=
            le_iSup (fun M : ℕ => rVariationFin r (M + 1) (fun s => U b s x)) M₀
      have hm_M : ∀ M : ℕ,
          AEMeasurable (fun x => rVariationFin r (M + 1) (fun s => U b s x)) μ :=
        fun M => aemeasurable_rVariationFin r (M + 1) (U b) (hU_aesm b)
      have hmono_M : Monotone (fun (M : ℕ) x => rVariationFin r (M + 1) (fun s => U b s x)) :=
        fun _ _ hle x => rVariationFin_mono_N (Nat.add_le_add_right hle 1) (fun s => U b s x)
      calc
        ∫⁻ x, rVariation r (fun R => U b (countMod NL DL b R) x) ∂μ
            ≤ ∫⁻ x, (⨆ M : ℕ, rVariationFin r (M + 1) (fun s => U b s x)) ∂μ :=
              lintegral_mono hle_sup
        _ = ⨆ M : ℕ, ∫⁻ x, rVariationFin r (M + 1) (fun s => U b s x) ∂μ :=
          lintegral_iSup' hm_M (ae_of_all μ fun x M₁ M₂ hle => hmono_M hle x)
        _ ≤ ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
              alphaScale F f L / (DL : ℝ)) :=
          iSup_le fun M => (hclass_fin b M).2 hr
    have hvar_sum_m : ∀ b ∈ Finset.range DL,
        AEMeasurable (fun x => rVariation r (fun R => U b (countMod NL DL b R) x)) μ :=
      fun b _ => aemeasurable_rVariation r (fun R => U b (countMod NL DL b R))
        (fun R => hU_aesm b (countMod NL DL b R))
    have hlintegral_sum : ∀ (s : Finset ℕ),
        (∀ b ∈ s, AEMeasurable (fun x => rVariation r (fun R => U b (countMod NL DL b R) x)) μ) →
        ∫⁻ x, (∑ b ∈ s, rVariation r (fun R => U b (countMod NL DL b R) x)) ∂μ =
          ∑ b ∈ s, ∫⁻ x, rVariation r (fun R => U b (countMod NL DL b R) x) ∂μ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hs
        simp_rw [Finset.sum_cons]
        rw [lintegral_add_left' (hs a (Finset.mem_cons_self a s)),
          ih (fun b hb => hs b (Finset.mem_cons_of_mem hb))]
    calc
      ∫⁻ x, rVariation r (fun R => S_far R x) ∂μ
          ≤ ∫⁻ x, ∑ b ∈ Finset.range DL,
              rVariation r (fun R => U b (countMod NL DL b R) x) ∂μ := by
            refine lintegral_mono fun x => ?_
            have hfun : (fun R => S_far R x) =
                (fun R => ∑ b ∈ Finset.range DL, U b (countMod NL DL b R) x) :=
              funext fun R => hSfar_eq R x
            rw [hfun]
            exact rVariation_finset_sum_le hr1 (Finset.range DL)
              (fun b R => U b (countMod NL DL b R) x)
      _ = ∑ b ∈ Finset.range DL,
            ∫⁻ x, rVariation r (fun R => U b (countMod NL DL b R) x) ∂μ :=
          hlintegral_sum (Finset.range DL) hvar_sum_m
      _ ≤ ∑ _b ∈ Finset.range DL,
            ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
              alphaScale F f L / (DL : ℝ)) :=
          Finset.sum_le_sum hvar_b
      _ = ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
            alphaScale F f L) := by
          have hlep_nn : 0 ≤ 1 + lepingleConst r := by
            unfold lepingleConst
            have hpow : (1 : ℝ) < (2 : ℝ) ^ (r - 2) :=
              Real.one_lt_rpow (by norm_num) (by linarith)
            have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
              div_nonneg (by positivity) (by linarith)
            linarith
          have hnn : 0 ≤ (1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
              alphaScale F f L / (DL : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlep_nn (by positivity))
              (by positivity)) (alphaScale_nonneg F f L)) hDL_r_pos.le
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn), Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hDL_r_pos.ne']

/-! ### 4d. Summing over `(i, S)` and Scales `L ≥ 0` (Normalized `HPlus` Bounds) -/

private lemma lintegral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (g : ι → X → ℝ≥0∞) (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    ∫⁻ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left' (hg a (Finset.mem_cons_self a s)),
      ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))]

private lemma ennreal_tsum_le_tsum {u v : ℕ → ℝ≥0∞} (h : ∀ L, u L ≤ v L) :
    ∑' L, u L ≤ ∑' L, v L := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono fun N => Finset.sum_le_sum fun L _ => h L

private lemma tsum_ofReal_mul_le {C₀ B : ℝ} (hC₀ : 0 ≤ C₀) {w : ℕ → ℝ}
    (hw0 : ∀ L, 0 ≤ w L) (hw : Summable w) (htsum : ∑' L, w L ≤ B) :
    (∑' L : ℕ, ENNReal.ofReal (C₀ * w L)) ≤ ENNReal.ofReal (C₀ * B) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun L _ => mul_nonneg hC₀ (hw0 L)), ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₀)
  exact (hw.sum_le_tsum (Finset.range N) (fun L _ => hw0 L)).trans htsum

private lemma aestronglyMeasurable_deltaTerm {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ) (n : ℤ) :
    AEStronglyMeasurable (deltaTerm F P f n) μ := by
  unfold deltaTerm
  have hprod1 : ∀ s : Finset (Fin k),
      AEStronglyMeasurable (fun x => ∏ j ∈ s, f j (iterEquiv T (evalInt (P j) n) x)) μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact aestronglyMeasurable_const
    | cons j s hj ih =>
      simp_rw [Finset.prod_cons]
      exact ((hf j).aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving).mul ih
  have hprod2 : ∀ s : Finset (Fin k),
      AEStronglyMeasurable (fun x =>
        ∏ j ∈ s, (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x)) μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact aestronglyMeasurable_const
    | cons j s hj ih =>
      simp_rw [Finset.prod_cons]
      have htail_m : AEStronglyMeasurable (μ[f j | F.tailSigma]) μ :=
        (stronglyMeasurable_condExp.mono F.tailSigma_le_ambient).aestronglyMeasurable
      exact (htail_m.comp_quasiMeasurePreserving
        (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving).mul ih
  exact (hprod1 Finset.univ).sub (hprod2 Finset.univ)

private lemma aestronglyMeasurable_HPlus {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ)
    {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ) (R : ℕ) :
    AEStronglyMeasurable (HPlus F P K f R) μ := by
  have heq : HPlus F P K f R = fun x =>
      ∑ n ∈ Finset.Icc (1 : ℕ) R, K (n : ℤ) * deltaTerm F P f (n : ℤ) x :=
    funext (HPlus_eq_sum F P K f R)
  rw [heq]
  induction Finset.Icc (1 : ℕ) R using Finset.cons_induction with
  | empty => exact aestronglyMeasurable_const
  | cons n s hn ih =>
    simp_rw [Finset.sum_cons]
    exact ((aestronglyMeasurable_deltaTerm hT F P hf (n : ℤ)).const_mul (K (n : ℤ))).add ih

/-- Normalized `L²` maximal bound and `L¹` `r`-variation bound for `HPlus` under
`IsSizeOneKernel K 1` and `∀ j, logDiniNorm F 2 (f j) ≤ 1`. -/
private lemma HPlus_normalized_bounds {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) :
    ∃ (Ca : ℝ) (Cb : ℝ → ℝ), 0 ≤ Ca ∧ (∀ r : ℝ, 2 < r → 0 ≤ Cb r) ∧
      ∀ {X : Type*} [_m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        {T : X ≃ᵐ X} (_hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
        {K : ℤ → ℂ} (_hK1 : IsSizeOneKernel K 1)
        {f : Fin k → X → ℂ} (_hf : ∀ j, InLogDini F 2 (f j))
        (_hnorm : ∀ j, logDiniNorm F 2 (f j) ≤ 1),
        ((∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal Ca) ∧
        (∀ {r : ℝ}, 2 < r →
          (∫⁻ x, rVariation r (fun R => HPlus F P K f R x) ∂μ) ≤ ENNReal.ofReal (Cb r)) := by
  obtain ⟨n0, c0, σ, hn0, hc0_pos, hc0_le, hmono, hsep⟩ := lemma_3_2_sep hk hP
  let B_const : ℕ := max (max n0 4) (Nat.ceil (4 / c0))
  have hB_ge4 : 4 ≤ B_const := le_trans (le_max_right n0 4) (le_max_left _ _)
  have hB_n0 : n0 ≤ B_const := le_trans (le_max_left n0 4) (le_max_left _ _)
  have hB_c0 : 4 / c0 ≤ (B_const : ℝ) :=
    (Nat.le_ceil (4 / c0)).trans (Nat.cast_le.mpr (le_max_right _ _))
  let C_elem_a : ℝ := (((B_const : ℝ) + 1) + 4 * Real.sqrt 2) * (2 : ℝ) ^ (k - 1)
  let C_scale_a : ℝ := (k : ℝ) * (2 : ℝ) ^ (k - 1) * C_elem_a
  let Ca : ℝ := C_scale_a * (2 + 4 * (k : ℝ))
  let C_elem_b : ℝ → ℝ := fun r =>
    (((B_const : ℝ) + 1) + (1 + lepingleConst r) * Real.sqrt 2) * (2 : ℝ) ^ (k - 1)
  let C_scale_b : ℝ → ℝ := fun r => (k : ℝ) * (2 : ℝ) ^ (k - 1) * C_elem_b r
  let Cb : ℝ → ℝ := fun r => C_scale_b r * (2 + 4 * (k : ℝ))
  have hCa_nn : 0 ≤ Ca := by positivity
  have hlep_nn : ∀ {r : ℝ}, 2 < r → 0 ≤ 1 + lepingleConst r := by
    intro r hr
    unfold lepingleConst
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (r - 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  have hCb_nn : ∀ r : ℝ, 2 < r → 0 ≤ Cb r := by
    intro r hr
    have h1 := hlep_nn hr
    dsimp [Cb, C_scale_b, C_elem_b]
    positivity
  refine ⟨Ca, Cb, hCa_nn, hCb_nn, ?_⟩
  intro X m0 μ _ T hT F K hK1 f hf hnorm
  have hf_top : ∀ j, MemLp (f j) ⊤ μ := fun j => (hf j).1
  have hlinf : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ 1 := by
    intro j
    have h1 := hnorm j
    unfold logDiniNorm at h1
    have h2 : 0 ≤ ∑' L : ℕ, ((L : ℝ) + 1) * symModulus F 2 (f j) (2 ^ L) :=
      tsum_nonneg fun L => mul_nonneg (by positivity) (symModulus_nonneg F 2 (f j) _)
    linarith
  obtain ⟨halpha_sum, halpha_tsum⟩ := summable_and_tsum_alphaScale F hf hnorm
  let S_elem : ℕ → Fin k → Finset (Fin k) → ℕ → X → ℂ := fun L i S R x =>
    ∑ n ∈ Finset.Icc (1 : ℕ) R, K (n : ℤ) * elemProd F P f L i S (n : ℤ) x
  have hSelem_aesm : ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (R : ℕ),
      AEStronglyMeasurable (S_elem L i S R) μ := by
    intro L i S R
    dsimp [S_elem]
    induction Finset.Icc (1 : ℕ) R using Finset.cons_induction with
    | empty => exact aestronglyMeasurable_const
    | cons n s hn ih =>
      simp_rw [Finset.sum_cons]
      exact ((aestronglyMeasurable_elemProd hT F P hf_top L i S (n : ℤ)).const_mul (K (n : ℤ))).add ih
  have hHScale_eq : ∀ (L R : ℕ) (x : X),
      HScale F P K f L R x =
        ∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset,
          S_elem L i (insert i t) R x := by
    intro L R x
    unfold HScale
    simp_rw [scaleDeltaTerm_eq_sum_elemProd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hHScale_aesm : ∀ (L R : ℕ), AEStronglyMeasurable (HScale F P K f L R) μ := by
    intro L R
    have heq : HScale F P K f L R = fun x =>
        ∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset, S_elem L i (insert i t) R x :=
      funext (hHScale_eq L R)
    rw [heq]
    have hsum_i : ∀ s : Finset (Fin k),
        AEStronglyMeasurable (fun x =>
          ∑ i ∈ s, ∑ t ∈ (Finset.univ.erase i).powerset, S_elem L i (insert i t) R x) μ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact aestronglyMeasurable_const
      | cons i s hi ih =>
        simp_rw [Finset.sum_cons]
        have hsum_t : ∀ p : Finset (Finset (Fin k)),
            AEStronglyMeasurable (fun x => ∑ t ∈ p, S_elem L i (insert i t) R x) μ := by
          intro p
          induction p using Finset.cons_induction with
          | empty => exact aestronglyMeasurable_const
          | cons t p ht ihp =>
            simp_rw [Finset.sum_cons]
            exact (hSelem_aesm L i (insert i t) R).add ihp
        exact (hsum_t _).add ih
    exact hsum_i Finset.univ
  -- Bounds for each elementary sum `S_elem L i S` (`i ∈ S`):
  have hSelem_bounds : ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S →
      ((∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_elem L i S R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L))) ∧
      (∀ {r : ℝ}, 2 < r →
        ∫⁻ x, rVariation r (fun R => S_elem L i S R x) ∂μ ≤
          ENNReal.ofReal (C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L))) := by
    intro L i S hiS
    let NL : ℕ := B_const * 2 ^ L
    have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hNL_ge4 : 4 ≤ NL := by
      calc 4 = 4 * 1 := by ring
        _ ≤ B_const * 2 ^ L := Nat.mul_le_mul hB_ge4 hpow1
    have hNL1 : n0 ≤ NL := by
      calc n0 = n0 * 1 := by ring
        _ ≤ B_const * 2 ^ L := Nat.mul_le_mul hB_n0 hpow1
    have hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ (NL : ℝ) := by
      dsimp [NL]; push_cast
      exact mul_le_mul_of_nonneg_right hB_c0 (by positivity)
    have hDL_le : 2 ^ (L + 1) + 1 ≤ NL := by
      calc
        2 ^ (L + 1) + 1 = 2 * 2 ^ L + 1 := by rw [pow_succ']
        _ ≤ 2 * 2 ^ L + 2 * 2 ^ L := Nat.add_le_add_left (by omega) _
        _ = 4 * 2 ^ L := by ring
        _ ≤ B_const * 2 ^ L := Nat.mul_le_mul_right _ hB_ge4
    have hnear := near_range_bounds hT F P hK1 hf_top hlinf B_const L NL hNL_ge4 le_rfl i S
    have hfar := far_range_bounds hT F n0 c0 σ hc0_pos hmono hsep hK1 hf_top hlinf
      L NL hNL_ge4 hNL1 hNL2 hDL_le i S hiS
    let S_near : ℕ → X → ℂ := fun R x =>
      ∑ n ∈ Finset.Icc (1 : ℕ) (min R (NL - 1)), K (n : ℤ) * elemProd F P f L i S (n : ℤ) x
    let S_far : ℕ → X → ℂ := fun R x =>
      ∑ n ∈ Finset.Icc NL R, K (n : ℤ) * elemProd F P f L i S (n : ℤ) x
    have hsplit : ∀ (R : ℕ) (x : X), S_elem L i S R x = S_near R x + S_far R x := by
      intro R x
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (min R (NL - 1))) (Finset.Icc NL R) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        rw [Finset.mem_Icc] at h1 h2
        have : min R (NL - 1) ≤ NL - 1 := min_le_right _ _
        omega
      have hunion : Finset.Icc (1 : ℕ) R =
          Finset.Icc (1 : ℕ) (min R (NL - 1)) ∪ Finset.Icc NL R := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      dsimp [S_elem, S_near, S_far]
      rw [hunion, Finset.sum_union hdisj]
    have hnear_aesm : ∀ R : ℕ, AEStronglyMeasurable (S_near R) μ := by
      intro R; dsimp [S_near]
      induction Finset.Icc (1 : ℕ) (min R (NL - 1)) using Finset.cons_induction with
      | empty => exact aestronglyMeasurable_const
      | cons n s hn ih =>
        simp_rw [Finset.sum_cons]
        exact ((aestronglyMeasurable_elemProd hT F P hf_top L i S (n : ℤ)).const_mul _).add ih
    have hfar_aesm : ∀ R : ℕ, AEStronglyMeasurable (S_far R) μ := by
      intro R; dsimp [S_far]
      induction Finset.Icc NL R using Finset.cons_induction with
      | empty => exact aestronglyMeasurable_const
      | cons n s hn ih =>
        simp_rw [Finset.sum_cons]
        exact ((aestronglyMeasurable_elemProd hT F P hf_top L i S (n : ℤ)).const_mul _).add ih
    have hL1_ge1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have halpha_nn : 0 ≤ alphaScale F f L := alphaScale_nonneg F f L
    refine ⟨?_, fun {r} hr => ?_⟩
    · have hmax_add : ∀ x : X,
          (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_elem L i S R.1 x‖ₑ) ≤
            (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_near R.1 x‖ₑ) +
              (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_far R.1 x‖ₑ) := by
        intro x
        refine iSup_le fun R => ?_
        rw [hsplit R.1 x]
        calc
          ‖S_near R.1 x + S_far R.1 x‖ₑ
              ≤ ‖S_near R.1 x‖ₑ + ‖S_far R.1 x‖ₑ := eNorm_add_le _ _
          _ ≤ (⨆ R' : {R : ℕ // 1 ≤ R}, ‖S_near R'.1 x‖ₑ) +
                (⨆ R' : {R : ℕ // 1 ≤ R}, ‖S_far R'.1 x‖ₑ) :=
            add_le_add (le_iSup (fun R' : {R : ℕ // 1 ≤ R} => ‖S_near R'.1 x‖ₑ) R)
              (le_iSup (fun R' : {R : ℕ // 1 ≤ R} => ‖S_far R'.1 x‖ₑ) R)
      calc
        (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_elem L i S R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ (∫⁻ x, ((⨆ R : {R : ℕ // 1 ≤ R}, ‖S_near R.1 x‖ₑ) +
                (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_far R.1 x‖ₑ)) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow
                (lintegral_mono fun x => ENNReal.rpow_le_rpow (hmax_add x) (by norm_num))
                (by norm_num)
        _ ≤ (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_near R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) +
              (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_far R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
          ENNReal.lintegral_Lp_add_le
            (aemeasurable_iSup_ge_one S_near hnear_aesm)
            (aemeasurable_iSup_ge_one S_far hfar_aesm) (by norm_num)
        _ ≤ ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) * (2 : ℝ) ^ (k - 1) * alphaScale F f L) +
              ENNReal.ofReal (4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L) :=
          add_le_add hnear.1 hfar.1
        _ ≤ ENNReal.ofReal (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [C_elem_a]
          have hmul : 4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L ≤
              4 * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * (((L : ℝ) + 1) * alphaScale F f L) := by
            have h1 : alphaScale F f L ≤ ((L : ℝ) + 1) * alphaScale F f L :=
              le_mul_of_one_le_left halpha_nn hL1_ge1
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
    · have hr1 : 1 ≤ r := by linarith
      calc
        ∫⁻ x, rVariation r (fun R => S_elem L i S R x) ∂μ
            ≤ ∫⁻ x, (rVariation r (fun R => S_near R x) +
                rVariation r (fun R => S_far R x)) ∂μ := by
              refine lintegral_mono fun x => ?_
              have hfun : (fun R => S_elem L i S R x) =
                  (fun R => S_near R x + S_far R x) := funext fun R => hsplit R x
              rw [hfun]
              exact rVariation_add_le hr1 _ _
        _ = (∫⁻ x, rVariation r (fun R => S_near R x) ∂μ) +
              (∫⁻ x, rVariation r (fun R => S_far R x) ∂μ) :=
            lintegral_add_left' (aemeasurable_rVariation r S_near hnear_aesm) _
        _ ≤ ENNReal.ofReal (((B_const : ℝ) + 1) * ((L : ℝ) + 1) * (2 : ℝ) ^ (k - 1) * alphaScale F f L) +
              ENNReal.ofReal ((1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L) :=
            add_le_add (hnear.2 hr1) (hfar.2 hr)
        _ ≤ ENNReal.ofReal (C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L)) := by
          have hl_nn := hlep_nn hr
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [C_elem_b]
          have hmul : (1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) * alphaScale F f L ≤
              (1 + lepingleConst r) * Real.sqrt 2 * (2 : ℝ) ^ (k - 1) *
                (((L : ℝ) + 1) * alphaScale F f L) := by
            have h1 : alphaScale F f L ≤ ((L : ℝ) + 1) * alphaScale F f L :=
              le_mul_of_one_le_left halpha_nn hL1_ge1
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
  -- Sum over `i : Fin k` and `t ∈ (Finset.univ.erase i).powerset` (`k · 2^{k-1}` terms) at scale `L`:
  have hScale_bounds : ∀ L : ℕ,
      ((∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HScale F P K f L R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (C_scale_a * (((L : ℝ) + 1) * alphaScale F f L))) ∧
      (∀ {r : ℝ}, 2 < r →
        ∫⁻ x, rVariation r (fun R => HScale F P K f L R x) ∂μ ≤
          ENNReal.ofReal (C_scale_b r * (((L : ℝ) + 1) * alphaScale F f L))) := by
    intro L
    have hcard_p : ∀ i : Fin k, (((Finset.univ.erase i).powerset).card : ℝ) = (2 : ℝ) ^ (k - 1) := by
      intro i
      rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      norm_cast
    have hw_nn : 0 ≤ ((L : ℝ) + 1) * alphaScale F f L :=
      mul_nonneg (by positivity) (alphaScale_nonneg F f L)
    refine ⟨?_, fun {r} hr => ?_⟩
    · let gi : Fin k → X → ℝ≥0∞ := fun i x =>
        ∑ t ∈ (Finset.univ.erase i).powerset,
          ⨆ R : {R : ℕ // 1 ≤ R}, ‖S_elem L i (insert i t) R.1 x‖ₑ
      have hgi_m : ∀ i : Fin k, AEMeasurable (gi i) μ := fun i =>
        ((Finset.univ.erase i).powerset).aemeasurable_fun_sum fun t _ =>
          aemeasurable_iSup_ge_one (S_elem L i (insert i t)) (hSelem_aesm L i (insert i t))
      have hpoint_L : ∀ x : X,
          (⨆ R : {R : ℕ // 1 ≤ R}, ‖HScale F P K f L R.1 x‖ₑ) ≤ ∑ i : Fin k, gi i x := by
        intro x
        refine iSup_le fun R => ?_
        rw [hHScale_eq L R.1 x]
        calc
          ‖∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset, S_elem L i (insert i t) R.1 x‖ₑ
              ≤ ∑ i : Fin k, ‖∑ t ∈ (Finset.univ.erase i).powerset, S_elem L i (insert i t) R.1 x‖ₑ :=
                eNorm_sum_le _ _
          _ ≤ ∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset, ‖S_elem L i (insert i t) R.1 x‖ₑ :=
                Finset.sum_le_sum fun i _ => eNorm_sum_le _ _
          _ ≤ ∑ i : Fin k, gi i x :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ =>
                  le_iSup (fun R' : {R : ℕ // 1 ≤ R} => ‖S_elem L i (insert i t) R'.1 x‖ₑ) R
      have hgi_L2 : ∀ i : Fin k,
          (∫⁻ x, gi i x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L))) := by
        intro i
        calc
          (∫⁻ x, gi i x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
              ≤ ∑ t ∈ (Finset.univ.erase i).powerset,
                  (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖S_elem L i (insert i t) R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^
                    ((1 : ℝ) / 2) :=
                lintegral_L2_finset_sum_le _ _ fun t _ =>
                  aemeasurable_iSup_ge_one (S_elem L i (insert i t)) (hSelem_aesm L i (insert i t))
          _ ≤ ∑ _t ∈ (Finset.univ.erase i).powerset,
                ENNReal.ofReal (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L)) :=
              Finset.sum_le_sum fun t _ =>
                (hSelem_bounds L i (insert i t) (Finset.mem_insert_self i t)).1
          _ = ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L))) := by
              have hnn : 0 ≤ C_elem_a * (((L : ℝ) + 1) * alphaScale F f L) := by
                dsimp [C_elem_a]; positivity
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn), Finset.sum_const,
                nsmul_eq_mul, hcard_p i]
      calc
        (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HScale F P K f L R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ (∫⁻ x, (∑ i : Fin k, gi i x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow
                (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpoint_L x) (by norm_num))
                (by norm_num)
        _ ≤ ∑ i : Fin k, (∫⁻ x, gi i x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
          lintegral_L2_finset_sum_le Finset.univ gi (fun i _ => hgi_m i)
        _ ≤ ∑ _i : Fin k,
              ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L))) :=
          Finset.sum_le_sum fun i _ => hgi_L2 i
        _ = ENNReal.ofReal (C_scale_a * (((L : ℝ) + 1) * alphaScale F f L)) := by
          have hnn : 0 ≤ (2 : ℝ) ^ (k - 1) * (C_elem_a * (((L : ℝ) + 1) * alphaScale F f L)) := by
            dsimp [C_elem_a]; positivity
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; dsimp [C_scale_a]; ring
    · have hr1 : 1 ≤ r := by linarith
      have hl_nn := hlep_nn hr
      calc
        ∫⁻ x, rVariation r (fun R => HScale F P K f L R x) ∂μ
            ≤ ∫⁻ x, (∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset,
                rVariation r (fun R => S_elem L i (insert i t) R x)) ∂μ := by
              refine lintegral_mono fun x => ?_
              have hfun : (fun R => HScale F P K f L R x) =
                  (fun R => ∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset,
                    S_elem L i (insert i t) R x) := funext fun R => hHScale_eq L R x
              rw [hfun]
              refine (rVariation_finset_sum_le hr1 Finset.univ _).trans ?_
              exact Finset.sum_le_sum fun i _ =>
                rVariation_finset_sum_le hr1 ((Finset.univ.erase i).powerset) _
        _ = ∑ i : Fin k, ∑ t ∈ (Finset.univ.erase i).powerset,
              ∫⁻ x, rVariation r (fun R => S_elem L i (insert i t) R x) ∂μ := by
            rw [lintegral_finset_sum_fun Finset.univ _ fun i _ =>
              ((Finset.univ.erase i).powerset).aemeasurable_fun_sum fun t _ =>
                aemeasurable_rVariation r _ (hSelem_aesm L i (insert i t))]
            refine Finset.sum_congr rfl fun i _ => ?_
            exact lintegral_finset_sum_fun ((Finset.univ.erase i).powerset) _ fun t _ =>
              aemeasurable_rVariation r _ (hSelem_aesm L i (insert i t))
        _ ≤ ∑ _i : Fin k, ∑ _t ∈ (Finset.univ.erase _i).powerset,
              ENNReal.ofReal (C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ =>
              (hSelem_bounds L i (insert i t) (Finset.mem_insert_self i t)).2 hr
        _ = ENNReal.ofReal (C_scale_b r * (((L : ℝ) + 1) * alphaScale F f L)) := by
            have hnn1 : 0 ≤ C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L) := by
              dsimp [C_elem_b]; positivity
            have hstep : ∀ i : Fin k,
                (∑ _t ∈ (Finset.univ.erase i).powerset,
                  ENNReal.ofReal (C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L))) =
                ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * (C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L))) := by
              intro i
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn1), Finset.sum_const,
                nsmul_eq_mul, hcard_p i]
            simp_rw [hstep]
            have hnn2 : 0 ≤ (2 : ℝ) ^ (k - 1) * (C_elem_b r * (((L : ℝ) + 1) * alphaScale F f L)) :=
              mul_nonneg (by positivity) hnn1
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn2), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1; dsimp [C_scale_b]; ring
  -- Now sum over all scales `L ≥ 0` using `tendsto_sum_HScale_ae`!
  have hae_conv := tendsto_sum_HScale_ae hT F P K hf
  have hw_nn : ∀ L : ℕ, 0 ≤ ((L : ℝ) + 1) * alphaScale F f L :=
    fun L => mul_nonneg (by positivity) (alphaScale_nonneg F f L)
  refine ⟨?_, fun {r} hr => ?_⟩
  · let ML : ℕ → X → ℝ≥0∞ := fun L x =>
      ⨆ R : {R : ℕ // 1 ≤ R}, ‖HScale F P K f L R.1 x‖ₑ
    have hML_m : ∀ L : ℕ, AEMeasurable (ML L) μ := fun L =>
      aemeasurable_iSup_ge_one (HScale F P K f L) (hHScale_aesm L)
    have hae_max_tsum : ∀ᵐ x ∂μ,
        (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ≤
          (∑' L : ℕ, ML L x) ^ (2 : ℝ) := by
      filter_upwards [hae_conv] with x hx
      refine ENNReal.rpow_le_rpow (iSup_le fun R => ?_) (by norm_num)
      have htend_norm : Tendsto (fun N : ℕ => ‖∑ L ∈ Finset.range N, HScale F P K f L R.1 x‖ₑ)
          atTop (𝓝 ‖HPlus F P K f R.1 x‖ₑ) :=
        (continuous_eNorm.tendsto _).comp (hx R.1)
      refine le_of_tendsto' htend_norm fun N => ?_
      calc
        ‖∑ L ∈ Finset.range N, HScale F P K f L R.1 x‖ₑ
            ≤ ∑ L ∈ Finset.range N, ‖HScale F P K f L R.1 x‖ₑ := eNorm_sum_le _ _
        _ ≤ ∑ L ∈ Finset.range N, ML L x :=
          Finset.sum_le_sum fun L _ =>
            le_iSup (fun R' : {R : ℕ // 1 ≤ R} => ‖HScale F P K f L R'.1 x‖ₑ) R
        _ ≤ ∑' L : ℕ, ML L x := sum_le_tsum (Finset.range N)
    have hCsa_nn : 0 ≤ C_scale_a := by dsimp [C_scale_a, C_elem_a]; positivity
    calc
      (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ (∫⁻ x, (∑' L : ℕ, ML L x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow (lintegral_mono_ae hae_max_tsum) (by norm_num)
      _ ≤ ∑' L : ℕ, (∫⁻ x, ML L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
        lintegral_L2_tsum_le ML hML_m
      _ ≤ ∑' L : ℕ, ENNReal.ofReal (C_scale_a * (((L : ℝ) + 1) * alphaScale F f L)) :=
        ennreal_tsum_le_tsum (fun L => (hScale_bounds L).1)
      _ ≤ ENNReal.ofReal Ca :=
        tsum_ofReal_mul_le hCsa_nn hw_nn halpha_sum halpha_tsum
  · have hr1 : 1 ≤ r := by linarith
    have hae_var_tsum : ∀ᵐ x ∂μ,
        rVariation r (fun R => HPlus F P K f R x) ≤
          ∑' L : ℕ, rVariation r (fun R => HScale F P K f L R x) := by
      filter_upwards [hae_conv] with x hx
      exact rVariation_le_tsum_of_tendsto hr1
        (fun L R => HScale F P K f L R x) (fun R => HPlus F P K f R x)
        (fun R _ => hx R)
    have hCsb_nn : 0 ≤ C_scale_b r := by
      have hl_nn := hlep_nn hr
      dsimp [C_scale_b, C_elem_b]; positivity
    calc
      ∫⁻ x, rVariation r (fun R => HPlus F P K f R x) ∂μ
          ≤ ∫⁻ x, (∑' L : ℕ, rVariation r (fun R => HScale F P K f L R x)) ∂μ :=
            lintegral_mono_ae hae_var_tsum
      _ = ∑' L : ℕ, ∫⁻ x, rVariation r (fun R => HScale F P K f L R x) ∂μ :=
        lintegral_tsum fun L => aemeasurable_rVariation r (HScale F P K f L) (hHScale_aesm L)
      _ ≤ ∑' L : ℕ, ENNReal.ofReal (C_scale_b r * (((L : ℝ) + 1) * alphaScale F f L)) :=
        ennreal_tsum_le_tsum (fun L => (hScale_bounds L).2 hr)
      _ ≤ ENNReal.ofReal (Cb r) :=
        tsum_ofReal_mul_le hCsb_nn hw_nn halpha_sum halpha_tsum

/-! ### 5. General Homogeneity / Rescaling, Convergence, and Proofs of Theorem 1.2(a),(b),(c) -/

private lemma logDiniNorm_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (p : ℝ≥0∞) (g : X → ℂ) :
    0 ≤ logDiniNorm F p g := by
  unfold logDiniNorm
  refine add_nonneg ENNReal.toReal_nonneg ?_
  exact tsum_nonneg fun L => mul_nonneg (by positivity) (symModulus_nonneg F p g _)

private lemma symModulus_pos_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) (m : ℕ) :
    symModulus F 2 (a • g) m = a * symModulus F 2 g m := by
  unfold symModulus
  have hg2 : MemLp g 2 μ := hg.mono_exponent le_top
  have h1_ae : (a • g - μ[a • g | F.sigma (m : ℤ)]) =ᵐ[μ]
      a • (g - μ[g | F.sigma (m : ℤ)]) := by
    filter_upwards [condExp_smul a g (F.sigma (m : ℤ))] with x hx
    simp only [Pi.sub_apply, Pi.smul_apply, hx]
    rw [smul_sub]
  have h2_ae : (μ[a • g | F.sigma (-(m : ℤ))] - μ[a • g | F.tailSigma]) =ᵐ[μ]
      a • (μ[g | F.sigma (-(m : ℤ))] - μ[g | F.tailSigma]) := by
    filter_upwards [condExp_smul a g (F.sigma (-(m : ℤ))),
      condExp_smul a g F.tailSigma] with x hx1 hx2
    simp only [Pi.sub_apply, Pi.smul_apply, hx1, hx2]
    rw [smul_sub]
  have hnorm_a : ‖a‖ₑ = ENNReal.ofReal a := by
    rw [← ofReal_norm, Real.norm_of_nonneg ha.le]
  rw [eLpNorm_congr_ae h1_ae, eLpNorm_congr_ae h2_ae, eLpNorm_const_smul, eLpNorm_const_smul,
    hnorm_a, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  ring

/-- General (unnormalized) `L²` maximal and `L¹` `r`-variation bounds for `HPlus`. -/
private lemma HPlus_general_bounds {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) :
    ∃ (Ca : ℝ) (Cb : ℝ → ℝ), 0 ≤ Ca ∧ (∀ r : ℝ, 2 < r → 0 ≤ Cb r) ∧
      ∀ {X : Type*} [_m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        {T : X ≃ᵐ X} (_hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
        {K : ℤ → ℂ} {CK : ℝ} (_hK : IsSizeOneKernel K CK)
        {f : Fin k → X → ℂ} (_hf : ∀ j, InLogDini F 2 (f j)),
        ((∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (Ca * CK * ∏ j : Fin k, logDiniNorm F 2 (f j))) ∧
        (∀ {r : ℝ}, 2 < r →
          (∫⁻ x, rVariation r (fun R => HPlus F P K f R x) ∂μ) ≤
            ENNReal.ofReal (Cb r * CK * ∏ j : Fin k, logDiniNorm F 2 (f j))) := by
  obtain ⟨Ca, Cb, hCa_nn, hCb_nn, hnorm_thm⟩ := HPlus_normalized_bounds hk hP
  refine ⟨Ca, Cb, hCa_nn, hCb_nn, ?_⟩
  intro X m0 μ _ T hT F K CK hK f hf
  set D : ℝ := CK * ∏ j : Fin k, logDiniNorm F 2 (f j)
  have hD_nn : 0 ≤ D :=
    mul_nonneg hK.1 (Finset.prod_nonneg fun j _ => logDiniNorm_nonneg F 2 (f j))
  by_cases hD0 : D = 0
  · -- Degenerate case `CK = 0` or some `logDiniNorm F 2 (f j₀) = 0`: `HPlus = 0` a.e.
    have hae_zero : ∀ᵐ x ∂μ, ∀ R : ℕ, HPlus F P K f R x = 0 := by
      rcases mul_eq_zero.mp hD0 with hCK0 | hprod0
      · refine ae_of_all μ fun x R => ?_
        rw [HPlus_eq_sum]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnz : (n : ℤ) ≠ 0 := by omega
        have hk_le := hK.2 (n : ℤ) hnz
        rw [hCK0, zero_div] at hk_le
        have hKn0 : K (n : ℤ) = 0 := norm_le_zero_iff.mp hk_le
        simp [hKn0]
      · obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
        have hlinf0 : (eLpNorm (f j₀) ⊤ μ).toReal ≤ 0 := by
          have h1 : logDiniNorm F 2 (f j₀) = 0 := hj₀
          unfold logDiniNorm at h1
          have h2 : 0 ≤ ∑' L : ℕ, ((L : ℝ) + 1) * symModulus F 2 (f j₀) (2 ^ L) :=
            tsum_nonneg fun L => mul_nonneg (by positivity) (symModulus_nonneg F 2 (f j₀) _)
          linarith
        have hfj0 : f j₀ =ᵐ[μ] 0 := by
          filter_upwards [ae_norm_le_of_memLp_top (hf j₀).1 le_rfl hlinf0] with y hy
          exact norm_le_zero_iff.mp hy
        have htail0 : μ[f j₀ | F.tailSigma] =ᵐ[μ] 0 :=
          (condExp_congr_ae hfj0).trans (by simp)
        have hae_n : ∀ n : ℤ, ∀ᵐ x ∂μ,
            f j₀ (iterEquiv T (evalInt (P j₀) n) x) = 0 ∧
              (μ[f j₀ | F.tailSigma]) (iterEquiv T (evalInt (P j₀) n) x) = 0 := by
          intro n
          have hpair : ∀ᵐ y ∂μ, f j₀ y = 0 ∧ (μ[f j₀ | F.tailSigma]) y = 0 := by
            filter_upwards [hfj0, htail0] with y hy1 hy2
            exact ⟨hy1, hy2⟩
          exact (measurePreserving_iterEquiv hT (evalInt (P j₀) n)).quasiMeasurePreserving.ae
            (p := fun y => f j₀ y = 0 ∧ (μ[f j₀ | F.tailSigma]) y = 0) hpair
        filter_upwards [ae_all_iff.mpr hae_n] with x hx R
        rw [HPlus_eq_sum]
        refine Finset.sum_eq_zero fun n _ => ?_
        have hdt0 : deltaTerm F P f (n : ℤ) x = 0 := by
          unfold deltaTerm
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (hx (n : ℤ)).1,
            Finset.prod_eq_zero (Finset.mem_univ j₀) (hx (n : ℤ)).2, sub_self]
        rw [hdt0, mul_zero]
    refine ⟨?_, fun {r} hr => ?_⟩
    · have hae_sup0 : ∀ᵐ x ∂μ,
          (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) = 0 := by
        filter_upwards [hae_zero] with x hx
        have h1 : (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) = 0 := by
          refine le_antisymm (iSup_le fun R => ?_) zero_le
          rw [hx R.1, eNorm_zero]
        rw [h1, ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [lintegral_congr_ae hae_sup0, lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
    · have hr_pos : 0 < r := by linarith
      have hae_var0 : ∀ᵐ x ∂μ, rVariation r (fun R => HPlus F P K f R x) = 0 := by
        filter_upwards [hae_zero] with x hx
        have hfun : (fun R => HPlus F P K f R x) = fun _ => (0 : ℂ) := funext hx
        rw [hfun, rVariation_zero hr_pos]
      rw [lintegral_congr_ae hae_var0, lintegral_zero]
      exact zero_le
  · -- Non-degenerate case `D > 0`: rescale `K` by `CK⁻¹` and `f j` by `(logDiniNorm F 2 (f j))⁻¹`!
    have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    have hCK_ne0 : CK ≠ 0 := fun h => hD0 (by simp [D, h])
    have hCK_pos : 0 < CK := lt_of_le_of_ne hK.1 (Ne.symm hCK_ne0)
    let c : Fin k → ℝ := fun j => logDiniNorm F 2 (f j)
    have hc_ne0 : ∀ j : Fin k, c j ≠ 0 := by
      intro j hj0
      apply hD0
      dsimp [D]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero]
    have hc_pos : ∀ j : Fin k, 0 < c j :=
      fun j => lt_of_le_of_ne (logDiniNorm_nonneg F 2 (f j)) (Ne.symm (hc_ne0 j))
    let K' : ℤ → ℂ := fun n => ((CK⁻¹ : ℝ) : ℂ) * K n
    let f' : Fin k → X → ℂ := fun j => (c j)⁻¹ • f j
    have hK'1 : IsSizeOneKernel K' 1 := by
      refine ⟨zero_le_one, fun n hn => ?_⟩
      dsimp [K']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hCK_pos.le)]
      calc
        CK⁻¹ * ‖K n‖ ≤ CK⁻¹ * (CK / |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left (hK.2 n hn) (inv_nonneg.mpr hCK_pos.le)
        _ = 1 / |(n : ℝ)| := by field_simp [hCK_pos.ne']
    have hf'_dini : ∀ j : Fin k, InLogDini F 2 (f' j) := by
      intro j
      have hcinv_pos : 0 < (c j)⁻¹ := inv_pos.mpr (hc_pos j)
      refine ⟨(hf j).1.const_smul _, ?_⟩
      have hfun : (fun L : ℕ => ((L : ℝ) + 1) * symModulus F 2 (f' j) (2 ^ L)) =
          fun L : ℕ => (c j)⁻¹ * (((L : ℝ) + 1) * symModulus F 2 (f j) (2 ^ L)) := by
        ext L
        dsimp [f']
        rw [symModulus_pos_smul F (hf j).1 hcinv_pos (2 ^ L)]
        ring
      rw [hfun]
      exact (hf j).2.mul_left (c j)⁻¹
    have hf'_norm : ∀ j : Fin k, logDiniNorm F 2 (f' j) ≤ 1 := by
      intro j
      have hcinv_pos : 0 < (c j)⁻¹ := inv_pos.mpr (hc_pos j)
      unfold logDiniNorm
      have htop_eq : (eLpNorm (f' j) ⊤ μ).toReal = (c j)⁻¹ * (eLpNorm (f j) ⊤ μ).toReal := by
        dsimp [f']
        rw [eLpNorm_const_smul, ← ofReal_norm,
          Real.norm_of_nonneg hcinv_pos.le, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hcinv_pos.le]
      have htsum_eq : (∑' L : ℕ, ((L : ℝ) + 1) * symModulus F 2 (f' j) (2 ^ L)) =
          (c j)⁻¹ * ∑' L : ℕ, ((L : ℝ) + 1) * symModulus F 2 (f j) (2 ^ L) := by
        have hfun : (fun L : ℕ => ((L : ℝ) + 1) * symModulus F 2 (f' j) (2 ^ L)) =
            fun L : ℕ => (c j)⁻¹ * (((L : ℝ) + 1) * symModulus F 2 (f j) (2 ^ L)) := by
          ext L
          dsimp [f']
          rw [symModulus_pos_smul F (hf j).1 hcinv_pos (2 ^ L)]
          ring
        rw [hfun, tsum_mul_left]
      rw [htop_eq, htsum_eq, ← mul_add]
      change (c j)⁻¹ * c j ≤ 1
      rw [inv_mul_cancel₀ (hc_pos j).ne']
    -- Relate `HPlus F P K f R x` and `(D : ℂ) * HPlus F P K' f' R x` simultaneously for all `R`:
    have hae_scale : ∀ᵐ x ∂μ, ∀ R : ℕ,
        HPlus F P K f R x = (D : ℂ) * HPlus F P K' f' R x := by
      have hae_tail_j : ∀ j : Fin k,
          μ[f j | F.tailSigma] =ᵐ[μ] (c j) • μ[f' j | F.tailSigma] := by
        intro j
        have hfj_eq : f j = (c j) • f' j := by
          funext y
          dsimp only [f', Pi.smul_apply]
          rw [smul_smul, mul_inv_cancel₀ (hc_pos j).ne', one_smul]
        conv_lhs => rw [hfj_eq]
        exact condExp_smul (c j) (f' j) F.tailSigma
      have hae_all_nj : ∀ (n : ℤ) (j : Fin k), ∀ᵐ x ∂μ,
          (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x) =
            ((c j : ℝ) : ℂ) * (μ[f' j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x) := by
        intro n j
        have h1 : ∀ᵐ y ∂μ, (μ[f j | F.tailSigma]) y =
            ((c j : ℝ) : ℂ) * (μ[f' j | F.tailSigma]) y := by
          filter_upwards [hae_tail_j j] with y hy
          rw [hy, Pi.smul_apply, Complex.real_smul]
        exact (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving.ae
          (p := fun y => (μ[f j | F.tailSigma]) y = ((c j : ℝ) : ℂ) * (μ[f' j | F.tailSigma]) y) h1
      filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => hae_all_nj n j] with x hx R
      rw [HPlus_eq_sum, HPlus_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hK_eq : K (n : ℤ) = (CK : ℂ) * K' (n : ℤ) := by
        dsimp [K']; rw [← mul_assoc]; norm_cast; rw [mul_inv_cancel₀ hCK_pos.ne', Complex.ofReal_one, one_mul]
      have hdt_eq : deltaTerm F P f (n : ℤ) x =
          ((∏ j : Fin k, c j : ℝ) : ℂ) * deltaTerm F P f' (n : ℤ) x := by
        unfold deltaTerm
        have hp1 : (∏ j : Fin k, f j (iterEquiv T (evalInt (P j) (n : ℤ)) x)) =
            ((∏ j : Fin k, c j : ℝ) : ℂ) *
              (∏ j : Fin k, f' j (iterEquiv T (evalInt (P j) (n : ℤ)) x)) := by
          rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [f', Pi.smul_apply]
          rw [Complex.real_smul, ← mul_assoc]
          norm_cast
          rw [mul_inv_cancel₀ (hc_pos j).ne', Complex.ofReal_one, one_mul]
        have hp2 : (∏ j : Fin k, (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) (n : ℤ)) x)) =
            ((∏ j : Fin k, c j : ℝ) : ℂ) *
              (∏ j : Fin k, (μ[f' j | F.tailSigma]) (iterEquiv T (evalInt (P j) (n : ℤ)) x)) := by
          rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => hx (n : ℤ) j
        rw [hp1, hp2, ← mul_sub]
      rw [hK_eq, hdt_eq]
      dsimp [D, c]
      push_cast
      ring
    have hnorm_res := hnorm_thm hT F hK'1 hf'_dini hf'_norm
    have hD_enorm : ‖(D : ℂ)‖ₑ = ENNReal.ofReal D := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
    refine ⟨?_, fun {r} hr => ?_⟩
    · have hae_sup : ∀ᵐ x ∂μ,
          (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) =
            (ENNReal.ofReal D ^ (2 : ℝ)) *
              (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K' f' R.1 x‖ₑ) ^ (2 : ℝ) := by
        filter_upwards [hae_scale] with x hx
        have h1 : (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) =
            ENNReal.ofReal D * (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K' f' R.1 x‖ₑ) := by
          rw [ENNReal.mul_iSup]
          refine iSup_congr fun R => ?_
          rw [hx R.1, eNorm_mul, hD_enorm]
        rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [lintegral_congr_ae hae_sup,
        lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
      calc
        ENNReal.ofReal D *
            (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K' f' R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ ENNReal.ofReal D * ENNReal.ofReal Ca := mul_le_mul_right hnorm_res.1 _
        _ = ENNReal.ofReal (Ca * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
          rw [← ENNReal.ofReal_mul hD_pos.le]
          congr 1; dsimp [D, c]; ring
    · have hr_pos : 0 < r := by linarith
      have hae_var : ∀ᵐ x ∂μ,
          rVariation r (fun R => HPlus F P K f R x) =
            ENNReal.ofReal D * rVariation r (fun R => HPlus F P K' f' R x) := by
        filter_upwards [hae_scale] with x hx
        have hfun : (fun R => HPlus F P K f R x) =
            fun R => (D : ℂ) * HPlus F P K' f' R x := funext hx
        rw [hfun, rVariation_const_mul hr_pos, hD_enorm]
      rw [lintegral_congr_ae hae_var, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        ENNReal.ofReal D * ∫⁻ x, rVariation r (fun R => HPlus F P K' f' R x) ∂μ
            ≤ ENNReal.ofReal D * ENNReal.ofReal (Cb r) := mul_le_mul_right (hnorm_res.2 hr) _
        _ = ENNReal.ofReal (Cb r * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
          rw [← ENNReal.ofReal_mul hD_pos.le]
          congr 1; dsimp [D, c]; ring

/-- Pointwise `μ`-a.e. and `L²` convergence of `HPlus`, deduced from finite `3`-variation a.e.
and dominated convergence via the `L²` maximal function. -/
private lemma HPlus_convergence {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F 2 (f j)) :
    ∃ Lplus : X → ℂ,
      MemLp Lplus 2 μ ∧
      (∀ R : ℕ, 1 ≤ R → MemLp (HPlus F P K f R) 2 μ) ∧
      (∀ᵐ x ∂μ, Tendsto (fun R => HPlus F P K f R x) atTop (𝓝 (Lplus x))) ∧
      Tendsto (fun R => (eLpNorm (HPlus F P K f R - Lplus) 2 μ).toReal) atTop (𝓝 0) := by
  obtain ⟨Ca, Cb, _, _, hgen⟩ := HPlus_general_bounds hk hP
  have hbounds := hgen hT F hK hf
  have hf_top : ∀ j, MemLp (f j) ⊤ μ := fun j => (hf j).1
  have hHP_aesm : ∀ R : ℕ, AEStronglyMeasurable (HPlus F P K f R) μ :=
    fun R => aestronglyMeasurable_HPlus hT F P K hf_top R
  -- 1. Finite `3`-variation a.e. implies `HPlus F P K f R x` converges `μ`-a.e.:
  have hvar3_int : (∫⁻ x, rVariation 3 (fun R => HPlus F P K f R x) ∂μ) ≠ ⊤ :=
    ((hbounds.2 (by norm_num : (2 : ℝ) < 3)).trans_lt ENNReal.ofReal_lt_top).ne
  have hae_fin_var3 : ∀ᵐ x ∂μ, rVariation 3 (fun R => HPlus F P K f R x) < ⊤ :=
    ae_lt_top' (aemeasurable_rVariation 3 (HPlus F P K f) hHP_aesm) hvar3_int
  let Lplus : X → ℂ := fun x => limUnder atTop (fun R => HPlus F P K f R x)
  have hae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun R => HPlus F P K f R x) atTop (𝓝 (Lplus x)) := by
    filter_upwards [hae_fin_var3] with x hx
    exact tendsto_nhds_limUnder (tendsto_of_rVariation_lt_top (by norm_num : (0 : ℝ) < 3) hx)
  have hLplus_aesm : AEStronglyMeasurable Lplus μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hHP_aesm hae_tendsto
  -- 2. Square-integrable maximal function `G(x) := sup_{R ≥ 1} ‖HPlus_R(x)‖ₑ`:
  let G : X → ℝ≥0∞ := fun x => ⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ
  have hG_sq_lt_top : ∫⁻ x, G x ^ (2 : ℝ) ∂μ < ⊤ := by
    have h1 := hbounds.1
    have h2 : ((∫⁻ x, G x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h1.trans_lt ENNReal.ofReal_lt_top).ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at h2
  have hHP_memLp : ∀ R : ℕ, 1 ≤ R → MemLp (HPlus F P K f R) 2 μ := by
    intro R hR
    change inhmgELpNorm (HPlus F P K f R) 2 μ < ⊤
    rw [inhmgELpNorm_eq_eLpNorm one_le_two,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) (hHP_aesm R)]
    simp only [ENNReal.toReal_ofNat]
    have hle : ∫⁻ x, ‖HPlus F P K f R x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, G x ^ (2 : ℝ) ∂μ :=
      lintegral_mono fun x => ENNReal.rpow_le_rpow
        (le_iSup (fun R' : {R : ℕ // 1 ≤ R} => ‖HPlus F P K f R'.1 x‖ₑ) ⟨R, hR⟩) (by norm_num)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hle.trans_lt hG_sq_lt_top).ne
  have hae_Lplus_le_G : ∀ᵐ x ∂μ, ‖Lplus x‖ₑ ≤ G x := by
    filter_upwards [hae_tendsto] with x hx
    have ht_shift : Tendsto (fun n : ℕ => ‖HPlus F P K f (n + 1) x‖ₑ) atTop (𝓝 ‖Lplus x‖ₑ) :=
      ((continuous_eNorm.tendsto _).comp hx).comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto' ht_shift fun n =>
      le_iSup (fun R : {R : ℕ // 1 ≤ R} => ‖HPlus F P K f R.1 x‖ₑ) ⟨n + 1, Nat.succ_pos n⟩
  have hLplus_memLp : MemLp Lplus 2 μ := by
    change inhmgELpNorm Lplus 2 μ < ⊤
    rw [inhmgELpNorm_eq_eLpNorm one_le_two,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hLplus_aesm]
    simp only [ENNReal.toReal_ofNat]
    have hle : ∫⁻ x, ‖Lplus x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, G x ^ (2 : ℝ) ∂μ :=
      lintegral_mono_ae (hae_Lplus_le_G.mono fun x hx => ENNReal.rpow_le_rpow hx (by norm_num))
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hle.trans_lt hG_sq_lt_top).ne
  -- 3. Dominated convergence in `L²` for `HPlus (n + 1) - Lplus`:
  have hL2_shift : Tendsto (fun n : ℕ =>
      ∫⁻ x, ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    let bound : X → ℝ≥0∞ := fun x => 4 * G x ^ (2 : ℝ)
    have hbound_fin : ∫⁻ x, bound x ∂μ ≠ ⊤ := by
      dsimp [bound]
      rw [lintegral_const_mul' _ _ (by norm_num)]
      exact (ENNReal.mul_lt_top (by norm_num) hG_sq_lt_top).ne
    have hF_meas : ∀ n : ℕ,
        AEMeasurable (fun x => ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ)) μ :=
      fun n => ((hHP_aesm (n + 1)).sub hLplus_aesm).eNorm.pow_const _
    have h_dom : ∀ n : ℕ,
        (fun x => ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ)) ≤ᵐ[μ] bound := by
      intro n
      filter_upwards [hae_Lplus_le_G] with x hx
      have h1 : ‖HPlus F P K f (n + 1) x‖ₑ ≤ G x :=
        le_iSup (fun R : {R : ℕ // 1 ≤ R} => ‖HPlus F P K f R.1 x‖ₑ) ⟨n + 1, Nat.succ_pos n⟩
      calc
        ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ)
            ≤ (‖HPlus F P K f (n + 1) x‖ₑ + ‖Lplus x‖ₑ) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow eNorm_sub_le (by norm_num)
        _ ≤ (G x + G x) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (add_le_add h1 hx) (by norm_num)
        _ = bound x := by
          dsimp [bound]
          rw [← two_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          norm_num
    have h_lim : ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ => ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
      filter_upwards [hae_tendsto] with x hx
      have hsub0 : Tendsto (fun n : ℕ => HPlus F P K f (n + 1) x - Lplus x) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => HPlus F P K f (n + 1) x) atTop (𝓝 (Lplus x)) :=
          hx.comp (tendsto_add_atTop_nat 1)
        rw [← sub_self (Lplus x)]
        exact h1.sub tendsto_const_nhds
      have he0 : (0 : ℝ≥0∞) = ‖(0 : ℂ)‖ₑ ^ (2 : ℝ) := by
        simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [he0]
      exact (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto 0).comp hsub0)
    have hdct := tendsto_lintegral_of_dominated_convergence' bound hF_meas h_dom hbound_fin h_lim
    simpa using hdct
  have hL2_tendsto : Tendsto (fun R : ℕ =>
      (eLpNorm (HPlus F P K f R - Lplus) 2 μ).toReal) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hfun : (fun n : ℕ => (eLpNorm (HPlus F P K f (n + 1) - Lplus) 2 μ).toReal) =
        fun n : ℕ => ((∫⁻ x, ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)).toReal := by
      ext n
      congr 1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
        ((hHP_aesm (n + 1)).sub hLplus_aesm)]
      simp
    rw [hfun]
    have hrpow0 : Tendsto (fun n : ℕ =>
        (∫⁻ x, ‖HPlus F P K f (n + 1) x - Lplus x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      conv_rhs => rw [h0]
      exact (ENNReal.continuous_rpow_const.tendsto 0).comp hL2_shift
    have htoReal0 : (0 : ℝ) = (0 : ℝ≥0∞).toReal := by simp
    rw [htoReal0]
    exact (ENNReal.continuousOn_toReal.continuousAt
      (IsOpen.mem_nhds isOpen_compl_singleton ENNReal.zero_ne_top)).tendsto.comp hrpow0
  exact ⟨Lplus, hLplus_memLp, hHP_memLp, hae_tendsto, hL2_tendsto⟩

/-- **Theorem 1.2(a):** Pointwise `μ`-a.e. and `L²` convergence of `H_R^+`, `H_R^-`, and `H_R`,
together with the `L²` maximal bound with constant depending only on `k` and `P`. -/
theorem theorem_1_2_a {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        {T : X ≃ᵐ X} (_ : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
        {K : ℤ → ℂ} {CK : ℝ} (_ : IsSizeOneKernel K CK)
        {f : Fin k → X → ℂ} (_ : ∀ j, InLogDini F 2 (f j)),
        (∃ Lplus Lminus : X → ℂ,
          MemLp Lplus 2 μ ∧ MemLp Lminus 2 μ ∧
          (∀ᵐ x ∂μ, Tendsto (fun R => HPlus F P K f R x) atTop (𝓝 (Lplus x))) ∧
          (∀ᵐ x ∂μ, Tendsto (fun R => HMinus F P K f R x) atTop (𝓝 (Lminus x))) ∧
          (∀ᵐ x ∂μ, Tendsto (fun R => H F P K f R x) atTop (𝓝 (Lplus x + Lminus x))) ∧
          Tendsto (fun R => (eLpNorm (HPlus F P K f R - Lplus) 2 μ).toReal) atTop (𝓝 0) ∧
          Tendsto (fun R => (eLpNorm (HMinus F P K f R - Lminus) 2 μ).toReal) atTop (𝓝 0) ∧
          Tendsto (fun R => (eLpNorm (H F P K f R - (Lplus + Lminus)) 2 μ).toReal) atTop (𝓝 0)) ∧
        (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) ∧
        (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HMinus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
  have hP_neg : IsAdmissiblePoly (negPoly P) := isAdmissiblePoly_negPoly hP
  obtain ⟨Ca_pos, _, hCa_pos_nn, _, hgen_pos⟩ := HPlus_general_bounds hk hP
  obtain ⟨Ca_neg, _, hCa_neg_nn, _, hgen_neg⟩ := HPlus_general_bounds hk hP_neg
  let C : ℝ := max Ca_pos Ca_neg
  refine ⟨C, le_trans hCa_pos_nn (le_max_left _ _), ?_⟩
  intro X m0 μ _ T hT F K CK hK f hf
  have hK_neg : IsSizeOneKernel (negKernel K) CK := isSizeOneKernel_negKernel hK
  obtain ⟨Lplus, hLp_mem, hHP_mem, hLp_ae, hLp_L2⟩ := HPlus_convergence hT F hk hP hK hf
  obtain ⟨Lminus, hLm_mem, hHM_mem_pos, hLm_ae_pos, hLm_L2_pos⟩ :=
    HPlus_convergence hT F hk hP_neg hK_neg hf
  have hHM_eq : ∀ R : ℕ, HMinus F P K f R = HPlus F (negPoly P) (negKernel K) f R :=
    fun R => funext (HMinus_eq_HPlus_neg F P K f R)
  have hLm_ae : ∀ᵐ x ∂μ, Tendsto (fun R => HMinus F P K f R x) atTop (𝓝 (Lminus x)) := by
    simpa only [HMinus_eq_HPlus_neg] using hLm_ae_pos
  have hLm_L2 : Tendsto (fun R => (eLpNorm (HMinus F P K f R - Lminus) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [hHM_eq] using hLm_L2_pos
  have hH_ae : ∀ᵐ x ∂μ, Tendsto (fun R => H F P K f R x) atTop (𝓝 (Lplus x + Lminus x)) := by
    filter_upwards [hLp_ae, hLm_ae] with x hx1 hx2
    exact hx1.add hx2
  have hH_L2 : Tendsto (fun R => (eLpNorm (H F P K f R - (Lplus + Lminus)) 2 μ).toReal)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1_shift : Tendsto (fun n : ℕ => (eLpNorm (HPlus F P K f (n + 1) - Lplus) 2 μ).toReal)
        atTop (𝓝 0) := hLp_L2.comp (tendsto_add_atTop_nat 1)
    have h2_shift : Tendsto (fun n : ℕ => (eLpNorm (HMinus F P K f (n + 1) - Lminus) 2 μ).toReal)
        atTop (𝓝 0) := hLm_L2.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
      (by simpa using h1_shift.add h2_shift)
    have hsub_eq : H F P K f (n + 1) - (Lplus + Lminus) =
        (HPlus F P K f (n + 1) - Lplus) + (HMinus F P K f (n + 1) - Lminus) := by
      ext x; unfold H; simp [Pi.sub_apply, Pi.add_apply]; ring
    rw [hsub_eq]
    have hm1 : MemLp (HPlus F P K f (n + 1) - Lplus) 2 μ :=
      (hHP_mem (n + 1) (Nat.succ_pos n)).sub hLp_mem
    have hm2 : MemLp (HMinus F P K f (n + 1) - Lminus) 2 μ := by
      rw [hHM_eq (n + 1)]
      exact (hHM_mem_pos (n + 1) (Nat.succ_pos n)).sub hLm_mem
    have htri := eLpNorm_add_le (f := HPlus F P K f (n + 1) - Lplus)
      (g := HMinus F P K f (n + 1) - Lminus) (μ := μ) one_le_two
    have hsum_ne_top : eLpNorm (HPlus F P K f (n + 1) - Lplus) 2 μ +
        eLpNorm (HMinus F P K f (n + 1) - Lminus) 2 μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_lt_top.ne, hm2.eLpNorm_lt_top.ne⟩
    rw [← ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono hsum_ne_top htri
  have hD_nn : 0 ≤ CK * ∏ j : Fin k, logDiniNorm F 2 (f j) :=
    mul_nonneg hK.1 (Finset.prod_nonneg fun j _ => logDiniNorm_nonneg F 2 (f j))
  refine ⟨⟨Lplus, Lminus, hLp_mem, hLm_mem, hLp_ae, hLm_ae, hH_ae, hLp_L2, hLm_L2, hH_L2⟩, ?_, ?_⟩
  · calc
      (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HPlus F P K f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ ENNReal.ofReal (Ca_pos * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) :=
            (hgen_pos hT F hK hf).1
      _ ≤ ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (le_max_left Ca_pos Ca_neg) hD_nn
        linarith
  · simp_rw [HMinus_eq_HPlus_neg]
    calc
      (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R},
          ‖HPlus F (negPoly P) (negKernel K) f R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ ENNReal.ofReal (Ca_neg * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) :=
            (hgen_neg hT F hK_neg hf).1
      _ ≤ ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (le_max_right Ca_pos Ca_neg) hD_nn
        linarith

/-- **Theorem 1.2(b):** `L¹` `r`-variation bound for `H_R^+` and `H_R^-` (`r > 2`)
with constant depending only on `r, k, P`, and `μ`-a.e. finiteness of `‖(H_R)‖_{V^r}`. -/
theorem theorem_1_2_b {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) {r : ℝ} (hr : 2 < r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        {T : X ≃ᵐ X} (_ : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
        {K : ℤ → ℂ} {CK : ℝ} (_ : IsSizeOneKernel K CK)
        {f : Fin k → X → ℂ} (_ : ∀ j, InLogDini F 2 (f j)),
        (∫⁻ x, rVariation r (fun R => HPlus F P K f R x) ∂μ) ≤
          ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) ∧
        (∫⁻ x, rVariation r (fun R => HMinus F P K f R x) ∂μ) ≤
          ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) ∧
        (∀ᵐ x ∂μ, rVariation r (fun R => H F P K f R x) < ⊤) := by
  have hP_neg : IsAdmissiblePoly (negPoly P) := isAdmissiblePoly_negPoly hP
  obtain ⟨_, Cb_pos, _, hCb_pos_nn, hgen_pos⟩ := HPlus_general_bounds hk hP
  obtain ⟨_, Cb_neg, _, hCb_neg_nn, hgen_neg⟩ := HPlus_general_bounds hk hP_neg
  let C : ℝ := max (Cb_pos r) (Cb_neg r)
  refine ⟨C, le_trans (hCb_pos_nn r hr) (le_max_left _ _), ?_⟩
  intro X _m0 μ _ T hT F K CK hK f hf
  have hK_neg : IsSizeOneKernel (negKernel K) CK := isSizeOneKernel_negKernel hK
  have hf_top : ∀ j, MemLp (f j) ⊤ μ := fun j => (hf j).1
  have hD_nn : 0 ≤ CK * ∏ j : Fin k, logDiniNorm F 2 (f j) :=
    mul_nonneg hK.1 (Finset.prod_nonneg fun j _ => logDiniNorm_nonneg F 2 (f j))
  have hb_pos : (∫⁻ x, rVariation r (fun R => HPlus F P K f R x) ∂μ) ≤
      ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
    calc
      (∫⁻ x, rVariation r (fun R => HPlus F P K f R x) ∂μ)
          ≤ ENNReal.ofReal (Cb_pos r * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) :=
            (hgen_pos hT F hK hf).2 hr
      _ ≤ ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (le_max_left (Cb_pos r) (Cb_neg r)) hD_nn
        linarith
  have hb_neg : (∫⁻ x, rVariation r (fun R => HMinus F P K f R x) ∂μ) ≤
      ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
    simp_rw [HMinus_eq_HPlus_neg]
    calc
      (∫⁻ x, rVariation r (fun R => HPlus F (negPoly P) (negKernel K) f R x) ∂μ)
          ≤ ENNReal.ofReal (Cb_neg r * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) :=
            (hgen_neg hT F hK_neg hf).2 hr
      _ ≤ ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (le_max_right (Cb_pos r) (Cb_neg r)) hD_nn
        linarith
  have hae_fin_pos : ∀ᵐ x ∂μ, rVariation r (fun R => HPlus F P K f R x) < ⊤ :=
    ae_lt_top' (aemeasurable_rVariation r (HPlus F P K f)
      (fun R => aestronglyMeasurable_HPlus hT F P K hf_top R))
      (hb_pos.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_fin_neg : ∀ᵐ x ∂μ, rVariation r (fun R => HMinus F P K f R x) < ⊤ := by
    have hm : AEMeasurable (fun x => rVariation r (fun R => HMinus F P K f R x)) μ := by
      simp_rw [HMinus_eq_HPlus_neg]
      exact aemeasurable_rVariation r (HPlus F (negPoly P) (negKernel K) f)
        (fun R => aestronglyMeasurable_HPlus hT F (negPoly P) (negKernel K) hf_top R)
    exact ae_lt_top' hm (hb_neg.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hb_pos, hb_neg, ?_⟩
  have hr1 : 1 ≤ r := by linarith
  filter_upwards [hae_fin_pos, hae_fin_neg] with x hx1 hx2
  calc
    rVariation r (fun R => H F P K f R x)
        ≤ rVariation r (fun R => HPlus F P K f R x) +
            rVariation r (fun R => HMinus F P K f R x) :=
          rVariation_add_le hr1 _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hx1, hx2⟩

/-! ### 5b. `K`-Systems, Constant Tail Conditional Expectations, and Theorem 1.2(c) -/

/-- Any real function measurable with respect to a `{0, 1}` sub-σ-algebra on a probability space
is almost everywhere constant. -/
private lemma ae_eq_const_of_zero_one_real {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m0)
    (h01 : ∀ s : Set X, MeasurableSet[m] s → μ s = 0 ∨ μ s = 1)
    {φ : X → ℝ} (hφ : Measurable[m] φ) :
    ∃ c : ℝ, φ =ᵐ[μ] fun _ => c := by
  have hm_Iic : ∀ c : ℝ, MeasurableSet[m] { x : X | φ x ≤ c } :=
    fun c => hφ measurableSet_Iic
  have hm0_Iic : ∀ c : ℝ, MeasurableSet[m0] { x : X | φ x ≤ c } :=
    fun c => hm _ (hm_Iic c)
  have hgt_zero_of_one : ∀ c : ℝ, μ { x : X | φ x ≤ c } = 1 → μ { x : X | c < φ x } = 0 := by
    intro c hc1
    have hcompl : { x : X | c < φ x } = ({ x : X | φ x ≤ c })ᶜ := by
      ext x; simp
    rw [hcompl, @measure_compl X m0 μ _ (hm0_Iic c) (measure_ne_top μ _), hc1, measure_univ, tsub_self]
  let A : Set ℝ := { c : ℝ | μ { x : X | φ x ≤ c } = 1 }
  have hA_ne : A.Nonempty := by
    let s : ℕ → Set X := fun n => { x : X | φ x ≤ (n : ℝ) }
    have hs_mono : Monotone s := by
      intro n₁ n₂ hle x hx
      exact le_trans (show φ x ≤ (n₁ : ℝ) from hx) (Nat.cast_le.mpr hle)
    have hs_union : (⋃ n : ℕ, s n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      show ∃ i : ℕ, φ x ≤ (i : ℝ)
      exact exists_nat_ge (φ x)
    have htend : Tendsto (fun n : ℕ => μ (s n)) atTop (𝓝 1) := by
      have h1 := tendsto_measure_iUnion_atTop hs_mono (μ := μ)
      rwa [hs_union, measure_univ] at h1
    have hev : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0∞) < μ (s n) :=
      htend.eventually (lt_mem_nhds zero_lt_one)
    obtain ⟨N, hN_pos⟩ := hev.exists
    rcases h01 (s N) (hm_Iic (N : ℝ)) with h0 | h1
    · exfalso; exact hN_pos.ne' h0
    · exact ⟨(N : ℝ), h1⟩
  have hA_bdd : BddBelow A := by
    let t : ℕ → Set X := fun n => { x : X | -(n : ℝ) ≤ φ x }
    have ht_mono : Monotone t := by
      intro n₁ n₂ hle x hx
      have : -(n₂ : ℝ) ≤ -(n₁ : ℝ) := neg_le_neg (Nat.cast_le.mpr hle)
      exact this.trans (show -(n₁ : ℝ) ≤ φ x from hx)
    have ht_union : (⋃ n : ℕ, t n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      show ∃ i : ℕ, -(i : ℝ) ≤ φ x
      obtain ⟨n, hn⟩ := exists_nat_ge (-φ x)
      exact ⟨n, by linarith⟩
    have htend : Tendsto (fun n : ℕ => μ (t n)) atTop (𝓝 1) := by
      have h1 := tendsto_measure_iUnion_atTop ht_mono (μ := μ)
      rwa [ht_union, measure_univ] at h1
    obtain ⟨M, hM_pos⟩ := (htend.eventually (lt_mem_nhds zero_lt_one)).exists
    refine ⟨-(M : ℝ), fun c hc => ?_⟩
    by_contra hlt
    have hc_lt : c < -(M : ℝ) := not_le.mp hlt
    have hsub : t M ⊆ { x : X | c < φ x } := fun x hx => lt_of_lt_of_le hc_lt hx
    have hle0 : μ (t M) ≤ 0 := (measure_mono hsub).trans (hgt_zero_of_one c hc).le
    exact (not_lt_of_ge hle0) hM_pos
  let c₀ : ℝ := sInf A
  have hlow : ∀ n : ℕ, μ { x : X | φ x ≤ c₀ - 1 / ((n : ℝ) + 1) } = 0 := by
    intro n
    have hnot : c₀ - 1 / ((n : ℝ) + 1) ∉ A := by
      intro hmem
      have hle : c₀ ≤ c₀ - 1 / ((n : ℝ) + 1) := csInf_le hA_bdd hmem
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases h01 _ (hm_Iic _) with h0 | h1
    · exact h0
    · exact absurd h1 hnot
  have hhigh : ∀ n : ℕ, μ { x : X | c₀ + 1 / ((n : ℝ) + 1) ≤ φ x } = 0 := by
    intro n
    have hlt_add : sInf A < c₀ + 1 / ((n : ℝ) + 1) := by
      dsimp [c₀]
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨a, haA, ha_lt⟩ := (csInf_lt_iff hA_bdd hA_ne).mp hlt_add
    have hsub : { x : X | c₀ + 1 / ((n : ℝ) + 1) ≤ φ x } ⊆ { x : X | a < φ x } :=
      fun x hx => lt_of_lt_of_le ha_lt hx
    exact measure_mono_null hsub (hgt_zero_of_one a haA)
  refine ⟨c₀, ?_⟩
  rw [EventuallyEq, ae_iff]
  have hsub_ne : { x : X | ¬ φ x = c₀ } ⊆
      (⋃ n : ℕ, { x : X | φ x ≤ c₀ - 1 / ((n : ℝ) + 1) }) ∪
        (⋃ n : ℕ, { x : X | c₀ + 1 / ((n : ℝ) + 1) ≤ φ x }) := by
    intro x hx
    change φ x ≠ c₀ at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · left
      rw [Set.mem_iUnion]
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c₀ - φ x))
      refine ⟨n, ?_⟩
      show φ x ≤ c₀ - 1 / ((n : ℝ) + 1)
      have hd_pos : 0 < c₀ - φ x := sub_pos.mpr hlt
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / (c₀ - φ x) < (n : ℝ) + 1 := by linarith
      have h2 : 1 / ((n : ℝ) + 1) < c₀ - φ x :=
        (div_lt_iff₀ hn1_pos).mpr ((div_lt_iff₀ hd_pos).mp h1 |>.trans_eq (mul_comm _ _))
      linarith
    · right
      rw [Set.mem_iUnion]
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (φ x - c₀))
      refine ⟨n, ?_⟩
      show c₀ + 1 / ((n : ℝ) + 1) ≤ φ x
      have hd_pos : 0 < φ x - c₀ := sub_pos.mpr hgt
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / (φ x - c₀) < (n : ℝ) + 1 := by linarith
      have h2 : 1 / ((n : ℝ) + 1) < φ x - c₀ :=
        (div_lt_iff₀ hn1_pos).mpr ((div_lt_iff₀ hd_pos).mp h1 |>.trans_eq (mul_comm _ _))
      linarith
  exact measure_mono_null hsub_ne
    (measure_union_null (measure_iUnion_null hlow) (measure_iUnion_null hhigh))

/-- On a `K`-system, `μ[g | F.tailSigma] =ᵐ[μ] fun _ => ∫ x, g x ∂μ`. -/
private lemma isKSystem_condExp_tail_ae_eq {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (hKsys : F.IsKSystem)
    (g : X → ℂ) :
    μ[g | F.tailSigma] =ᵐ[μ] fun _ => ∫ x, g x ∂μ := by
  let h : X → ℂ := μ[g | F.tailSigma]
  have hh_sm : StronglyMeasurable[F.tailSigma] h := stronglyMeasurable_condExp
  have hre_m : Measurable[F.tailSigma] (fun x => (h x).re) :=
    (Complex.continuous_re.comp_stronglyMeasurable hh_sm).measurable
  have him_m : Measurable[F.tailSigma] (fun x => (h x).im) :=
    (Complex.continuous_im.comp_stronglyMeasurable hh_sm).measurable
  obtain ⟨cre, hre_ae⟩ := ae_eq_const_of_zero_one_real F.tailSigma_le_ambient hKsys hre_m
  obtain ⟨cim, him_ae⟩ := ae_eq_const_of_zero_one_real F.tailSigma_le_ambient hKsys him_m
  let c : ℂ := ⟨cre, cim⟩
  have hh_const : h =ᵐ[μ] fun _ => c := by
    filter_upwards [hre_ae, him_ae] with x hx1 hx2
    exact Complex.ext hx1 hx2
  have hc_eq : c = ∫ x, g x ∂μ := by
    have hint_eq : ∫ x, h x ∂μ = ∫ _x : X, c ∂μ := integral_congr_ae hh_const
    rw [integral_condExp F.tailSigma_le_ambient, integral_const] at hint_eq
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, one_smul] at hint_eq
    exact hint_eq.symm
  rwa [hc_eq] at hh_const

/-- **Theorem 1.2(c):** Raw principal-value `k`-linear polynomial ergodic Hilbert
transform on `K`-systems with an odd size-1 kernel `K`. -/
theorem theorem_1_2_c {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T) (hKsys : F.IsKSystem)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK) (hKodd : IsOddKernel K)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F 2 (f j)) :
    (∀ R : ℕ, 1 ≤ R → HRaw T P K f R =ᵐ[μ] H F P K f R) ∧
    (∃ L : X → ℂ, MemLp L 2 μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun R => HRaw T P K f R x) atTop (𝓝 (L x))) ∧
      Tendsto (fun R => (eLpNorm (HRaw T P K f R - L) 2 μ).toReal) atTop (𝓝 0)) ∧
    (∀ r : ℝ, 2 < r → ∀ᵐ x ∂μ, rVariation r (fun R => HRaw T P K f R x) < ⊤) := by
  -- 1. Prove simultaneous a.e. equality `∀ᵐ x ∂μ, ∀ R : ℕ, HRaw T P K f R x = H F P K f R x`:
  have htail_j : ∀ j : Fin k, μ[f j | F.tailSigma] =ᵐ[μ] fun _ => ∫ y, f j y ∂μ :=
    fun j => isKSystem_condExp_tail_ae_eq F hKsys (f j)
  have hae_nj : ∀ (n : ℤ) (j : Fin k), ∀ᵐ x ∂μ,
      (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x) = ∫ y, f j y ∂μ :=
    fun n j => (measurePreserving_iterEquiv hT (evalInt (P j) n)).quasiMeasurePreserving.ae
      (htail_j j)
  have hae_all_R : ∀ᵐ x ∂μ, ∀ R : ℕ, HRaw T P K f R x = H F P K f R x := by
    filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => hae_nj n j] with x hx R
    unfold HRaw H
    rw [HPlus_eq_sum, HMinus_eq_sum]
    let cprod : ℂ := ∏ j : Fin k, ∫ y, f j y ∂μ
    have hdt_pos : ∀ n : ℕ,
        deltaTerm F P f (n : ℤ) x =
          (∏ j : Fin k, f j (iterEquiv T (evalInt (P j) (n : ℤ)) x)) - cprod := by
      intro n; unfold deltaTerm; congr 1
      exact Finset.prod_congr rfl fun j _ => hx (n : ℤ) j
    have hdt_neg : ∀ n : ℕ,
        deltaTerm F P f (-(n : ℤ)) x =
          (∏ j : Fin k, f j (iterEquiv T (evalInt (P j) (-(n : ℤ))) x)) - cprod := by
      intro n; unfold deltaTerm; congr 1
      exact Finset.prod_congr rfl fun j _ => hx (-(n : ℤ)) j
    simp_rw [hdt_pos, hdt_neg, mul_sub, Finset.sum_sub_distrib]
    have hcancel : (∑ n ∈ Finset.Icc (1 : ℕ) R, K (n : ℤ) * cprod) +
        (∑ n ∈ Finset.Icc (1 : ℕ) R, K (-(n : ℤ)) * cprod) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hKodd n hn1, ← add_mul, add_neg_cancel, zero_mul]
    linear_combination hcancel
  -- 2. Apply Theorems 1.2(a) and 1.2(b):
  refine ⟨fun R _ => hae_all_R.mono fun x hx => hx R, ?_, ?_⟩
  · obtain ⟨C, _, h12a⟩ := theorem_1_2_a hk hP
    obtain ⟨⟨Lplus, Lminus, hLp_mem, hLm_mem, _, _, hH_ae, _, _, hH_L2⟩, _, _⟩ :=
      h12a hT F hK hf
    refine ⟨Lplus + Lminus, hLp_mem.add hLm_mem, ?_, ?_⟩
    · filter_upwards [hae_all_R, hH_ae] with x hx_eq hx_lim
      have hfun : (fun R => HRaw T P K f R x) = fun R => H F P K f R x := funext hx_eq
      rwa [hfun]
    · have hnorm_eq : ∀ R : ℕ,
          eLpNorm (HRaw T P K f R - (Lplus + Lminus)) 2 μ =
            eLpNorm (H F P K f R - (Lplus + Lminus)) 2 μ := by
        intro R
        refine eLpNorm_congr_ae ?_
        filter_upwards [hae_all_R] with x hx
        simp [Pi.sub_apply, hx R]
      simpa only [hnorm_eq] using hH_L2
  · intro r hr
    obtain ⟨C, _, h12b⟩ := theorem_1_2_b hk hP hr
    have hH_var := (h12b hT F hK hf).2.2
    filter_upwards [hae_all_R, hH_var] with x hx_eq hx_fin
    have hfun : (fun R => HRaw T P K f R x) = fun R => H F P K f R x := funext hx_eq
    rwa [hfun]

end MultilinearErgodic
end
