-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Lemma 2.2: Complex Scalar Azuma–Hoeffding and Multivariate Polynomial η-Nets

Self-contained proofs of:
- (a) Complex scalar Azuma–Hoeffding inequality `P(|∑ d_j| > η) ≤ 4 exp(-η² / (4 σ²))`;
- (b) Multivariate polynomial `η`-net covering bound on `[0, 1)^{M_{d,p}}` with
  `M_{d,p} = choose(p + d, d)`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

private lemma two_pow_mul_factorial_le_double_factorial (k : ℕ) :
    2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.pow_succ, Nat.factorial_succ]
    have h2 : 2 ^ k * 2 * ((k + 1) * k.factorial) = (2 * k + 2) * (2 ^ k * k.factorial) := by ring
    rw [h2]
    have h3 : 2 ^ k * k.factorial ≤ (2 * k + 1) * (2 * k).factorial :=
      ih.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.mul_le_mul_left (2 * k + 2) h3

private lemma cosh_le_exp_sq_div_two (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  rw [Real.cosh_eq]
  have h1 : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y)
  have h2 : HasSum (fun n : ℕ => (-y) ^ n / (n.factorial : ℝ)) (Real.exp (-y)) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-y))
  have hsum : HasSum (fun n : ℕ => (y ^ n / (n.factorial : ℝ) + (-y) ^ n / (n.factorial : ℝ)) / 2)
      ((Real.exp y + Real.exp (-y)) / 2) := (h1.add h2).div_const 2
  have hexp : HasSum (fun k : ℕ => (y ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (y ^ 2 / 2)) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (y ^ 2 / 2))
  let g : ℕ → ℝ := fun n => if Even n then (y ^ 2 / 2) ^ (n / 2) / ((n / 2).factorial : ℝ) else 0
  have hg : HasSum g (Real.exp (y ^ 2 / 2)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    rw [← hinj.hasSum_iff]
    · convert hexp using 1
      ext k
      simp [g]
    · intro n hn
      simp only [Set.mem_range, not_exists] at hn
      have hodd : ¬ Even n := by
        rintro ⟨k, hk⟩
        exact hn k (by omega)
      simp [g, hodd]
  refine hasSum_le (fun n => ?_) hsum hg
  by_cases hev : Even n
  · rcases hev with ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by ring
    rw [h2k]
    simp only [g, even_two, Even.mul_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
    have hneg : (-y) ^ (2 * k) = y ^ (2 * k) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [hneg]
    have hlhs : (y ^ (2 * k) / ((2 * k).factorial : ℝ) + y ^ (2 * k) / ((2 * k).factorial : ℝ)) / 2 =
        y ^ (2 * k) / ((2 * k).factorial : ℝ) := by ring
    rw [hlhs]
    have hrhs : (y ^ 2 / 2) ^ k / (k.factorial : ℝ) = y ^ (2 * k) / ((2 ^ k * k.factorial : ℕ) : ℝ) := by
      rw [div_pow, div_div, ← pow_mul]
      push_cast
      ring
    rw [hrhs]
    have hy : 0 ≤ y ^ (2 * k) := by rw [pow_mul]; positivity
    have hpos : (0 : ℝ) < ((2 ^ k * k.factorial : ℕ) : ℝ) := by positivity
    have hle : ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ ((2 * k).factorial : ℝ) := by
      exact_mod_cast two_pow_mul_factorial_le_double_factorial k
    exact div_le_div_of_nonneg_left hy hpos hle
  · simp only [g, hev, ↓reduceIte]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_pow, neg_div, add_neg_cancel, zero_div]

private lemma hoeffding_exp_bound {t c x : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ c) :
    Real.exp (t * x) ≤ Real.exp (t ^ 2 * c ^ 2 / 2) +
      (if c = 0 then 0 else Real.sinh (t * c) / c) * x := by
  by_cases hc0 : c = 0
  · subst hc0
    have hx0 : x = 0 := abs_nonpos_iff.mp hx
    subst hx0
    simp
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    simp only [hc0, ↓reduceIte]
    have hle : -c ≤ x ∧ x ≤ c := abs_le.mp hx
    set α : ℝ := (c + x) / (2 * c)
    set β : ℝ := (c - x) / (2 * c)
    have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
    have hαβ : α + β = 1 := by
      simp only [α, β]
      field_simp
      ring
    have hcomb : α * (t * c) + β * (-(t * c)) = t * x := by
      simp only [α, β]
      field_simp
      ring
    have hconv := convexOn_exp.2 (Set.mem_univ (t * c)) (Set.mem_univ (-(t * c))) hα hβ hαβ
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    have hid : α * Real.exp (t * c) + β * Real.exp (-(t * c)) =
        Real.cosh (t * c) + (Real.sinh (t * c) / c) * x := by
      rw [Real.cosh_eq, Real.sinh_eq]
      simp only [α, β]
      field_simp
      ring
    rw [hid] at hconv
    have hcosh : Real.cosh (t * c) ≤ Real.exp (t ^ 2 * c ^ 2 / 2) := by
      have h := cosh_le_exp_sq_div_two (t * c)
      simpa [mul_pow] using h
    linarith

private lemma real_azuma_mgf {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {J : ℕ}
    {u : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hmeas : ∀ j ∈ Finset.Icc 1 J, StronglyMeasurable[ℱ j] (u j))
    (hzero : ∀ j ∈ Finset.Icc 1 J, P[u j | ℱ (j - 1)] =ᵐ[P] 0)
    (hc_nonneg : ∀ j ∈ Finset.Icc 1 J, 0 ≤ c j)
    (hbound : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, |u j ω| ≤ c j)
    (t : ℝ) :
    ∀ n ≤ J,
      ∫ ω, Real.exp (t * ∑ j ∈ Finset.Icc 1 n, u j ω) ∂P ≤
        Real.exp (t ^ 2 / 2 * ∑ j ∈ Finset.Icc 1 n, (c j) ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [measureReal_def]
  | succ n ih =>
    intro hnJ
    have hn_le : n ≤ J := Nat.le_of_succ_le hnJ
    have hih := ih hn_le
    have hmem_succ : n + 1 ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨by omega, hnJ⟩
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    set S : Ω → ℝ := fun ω => ∑ j ∈ Finset.Icc 1 n, u j ω
    set X : Ω → ℝ := fun ω => Real.exp (t * S ω)
    set Y : Ω → ℝ := u (n + 1)
    set k : ℝ := if c (n + 1) = 0 then 0 else Real.sinh (t * c (n + 1)) / c (n + 1)
    have hS_meas : StronglyMeasurable[ℱ n] S := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun j hj => ?_
      have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hjJ : j ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hj_le.trans hn_le⟩
      exact (hmeas j hjJ).mono (ℱ.mono hj_le)
    have hX_meas : StronglyMeasurable[ℱ n] X :=
      Real.continuous_exp.comp_stronglyMeasurable (hS_meas.const_mul t)
    have hX_meas0 : StronglyMeasurable X := hX_meas.mono (ℱ.le n)
    have hY_meas0 : StronglyMeasurable Y := (hmeas (n + 1) hmem_succ).mono (ℱ.le (n + 1))
    have hS_bound : ∀ᵐ ω ∂P, |S ω| ≤ ∑ j ∈ Finset.Icc 1 n, c j := by
      have hall : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.Icc 1 n : Set ℕ), |u j ω| ≤ c j :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj =>
          hbound j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hn_le⟩)
      filter_upwards [hall] with ω hω
      calc |∑ j ∈ Finset.Icc 1 n, u j ω|
          ≤ ∑ j ∈ Finset.Icc 1 n, |u j ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 n, c j := Finset.sum_le_sum fun j hj => hω j hj
    set B : ℝ := Real.exp (|t| * ∑ j ∈ Finset.Icc 1 n, c j)
    have hX_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ B := by
      filter_upwards [hS_bound] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      calc t * S ω ≤ |t * S ω| := le_abs_self _
        _ = |t| * |S ω| := abs_mul t (S ω)
        _ ≤ |t| * ∑ j ∈ Finset.Icc 1 n, c j := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    have hX_int : Integrable X P :=
      Integrable.of_bound hX_meas0.aestronglyMeasurable B hX_bound
    have hY_bound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c (n + 1) := by
      filter_upwards [hbound (n + 1) hmem_succ] with ω hω
      simpa [Real.norm_eq_abs] using hω
    have hY_int : Integrable Y P :=
      Integrable.of_bound hY_meas0.aestronglyMeasurable (c (n + 1)) hY_bound
    have hXY_int : Integrable (fun ω => X ω * Y ω) P := by
      refine Integrable.of_bound (hX_meas0.mul hY_meas0).aestronglyMeasurable (B * c (n + 1)) ?_
      filter_upwards [hX_bound, hY_bound] with ω h1 h2
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hexpY_bound : ∀ᵐ ω ∂P, ‖X ω * Real.exp (t * Y ω)‖ ≤ B * Real.exp (|t| * c (n + 1)) := by
      filter_upwards [hX_bound, hbound (n + 1) hmem_succ] with ω h1 h2
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos (t * Y ω)).le]
      refine mul_le_mul h1 ?_ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      calc t * Y ω ≤ |t * Y ω| := le_abs_self _
        _ = |t| * |Y ω| := abs_mul t (Y ω)
        _ ≤ |t| * c (n + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    have hLHS_int : Integrable (fun ω => X ω * Real.exp (t * Y ω)) P :=
      Integrable.of_bound
        (hX_meas0.mul (Real.continuous_exp.comp_stronglyMeasurable (hY_meas0.const_mul t))).aestronglyMeasurable
        (B * Real.exp (|t| * c (n + 1))) hexpY_bound
    have hRHS_int : Integrable
        (fun ω => Real.exp (t ^ 2 * c (n + 1) ^ 2 / 2) * X ω + k * (X ω * Y ω)) P :=
      (hX_int.const_mul _).add (hXY_int.const_mul _)
    have hpt : ∀ᵐ ω ∂P,
        X ω * Real.exp (t * Y ω) ≤
          Real.exp (t ^ 2 * c (n + 1) ^ 2 / 2) * X ω + k * (X ω * Y ω) := by
      filter_upwards [hbound (n + 1) hmem_succ] with ω hω
      have hb := hoeffding_exp_bound (t := t) (hc_nonneg (n + 1) hmem_succ) hω
      have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_pos (t * S ω)).le
      linarith
    have hint_XY_zero : ∫ ω, X ω * Y ω ∂P = 0 := by
      rw [← integral_condExp (ℱ.le n)]
      have hce : P[fun ω => X ω * Y ω | ℱ n] =ᵐ[P] fun ω => X ω * P[Y | ℱ n] ω :=
        condExp_mul_of_stronglyMeasurable_left hX_meas hXY_int hY_int
      have h0 : P[Y | ℱ n] =ᵐ[P] 0 := by
        simpa [Y] using hzero (n + 1) hmem_succ
      have hce0 : P[fun ω => X ω * Y ω | ℱ n] =ᵐ[P] 0 := by
        filter_upwards [hce, h0] with ω h1 h2
        simp [h1, h2]
      rw [integral_congr_ae hce0]
      exact integral_zero Ω ℝ
    have hstep : ∫ ω, Real.exp (t * ∑ j ∈ Finset.Icc 1 (n + 1), u j ω) ∂P =
        ∫ ω, X ω * Real.exp (t * Y ω) ∂P := by
      congr 1
      ext ω
      simp only [X, Y, S]
      rw [hIcc, Finset.sum_insert hnotmem, mul_add, Real.exp_add, mul_comm]
    rw [hstep]
    calc ∫ ω, X ω * Real.exp (t * Y ω) ∂P
        ≤ ∫ ω, (Real.exp (t ^ 2 * c (n + 1) ^ 2 / 2) * X ω + k * (X ω * Y ω)) ∂P :=
          integral_mono_ae hLHS_int hRHS_int hpt
      _ = Real.exp (t ^ 2 * c (n + 1) ^ 2 / 2) * (∫ ω, X ω ∂P) + k * (∫ ω, X ω * Y ω ∂P) := by
          rw [integral_add (hX_int.const_mul _) (hXY_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = Real.exp (t ^ 2 * c (n + 1) ^ 2 / 2) * (∫ ω, X ω ∂P) := by
          rw [hint_XY_zero, mul_zero, add_zero]
      _ ≤ Real.exp (t ^ 2 * c (n + 1) ^ 2 / 2) *
            Real.exp (t ^ 2 / 2 * ∑ j ∈ Finset.Icc 1 n, (c j) ^ 2) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 / 2 * ∑ j ∈ Finset.Icc 1 (n + 1), (c j) ^ 2) := by
          rw [← Real.exp_add, hIcc, Finset.sum_insert hnotmem]
          congr 1
          ring

private lemma real_azuma_upper_tail {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {J : ℕ}
    {u : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hmeas : ∀ j ∈ Finset.Icc 1 J, StronglyMeasurable[ℱ j] (u j))
    (hzero : ∀ j ∈ Finset.Icc 1 J, P[u j | ℱ (j - 1)] =ᵐ[P] 0)
    (hc_nonneg : ∀ j ∈ Finset.Icc 1 J, 0 ≤ c j)
    (hbound : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, |u j ω| ≤ c j)
    (hσ : 0 < ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    P { ω | lam < ∑ j ∈ Finset.Icc 1 J, u j ω } ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2) / (2 * ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2))) := by
  set σ2 : ℝ := ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2
  set t : ℝ := lam / σ2
  have ht : 0 < t := div_pos hlam hσ
  set S : Ω → ℝ := fun ω => ∑ j ∈ Finset.Icc 1 J, u j ω
  have hS_meas : StronglyMeasurable S := by
    refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 J) fun j hj =>
      (hmeas j hj).mono (ℱ.le j)
  have hS_bound : ∀ᵐ ω ∂P, |S ω| ≤ ∑ j ∈ Finset.Icc 1 J, c j := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.Icc 1 J : Set ℕ), |u j ω| ≤ c j :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj => hbound j hj
    filter_upwards [hall] with ω hω
    calc |∑ j ∈ Finset.Icc 1 J, u j ω|
        ≤ ∑ j ∈ Finset.Icc 1 J, |u j ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 J, c j := Finset.sum_le_sum fun j hj => hω j hj
  have hexp_int : Integrable (fun ω => Real.exp (t * S ω)) P := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_stronglyMeasurable (hS_meas.const_mul t)).aestronglyMeasurable
      (Real.exp (|t| * ∑ j ∈ Finset.Icc 1 J, c j)) ?_
    filter_upwards [hS_bound] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc t * S ω ≤ |t * S ω| := le_abs_self _
      _ = |t| * |S ω| := abs_mul t (S ω)
      _ ≤ |t| * ∑ j ∈ Finset.Icc 1 J, c j := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
  have hsub : { ω | lam < S ω } ⊆ { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) } := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => (Real.exp_pos (t * S ω)).le) hexp_int (Real.exp (t * lam))
  have hmgf := real_azuma_mgf hmeas hzero hc_nonneg hbound t J le_rfl
  have htoReal : (P { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) }).toReal ≤
      Real.exp (-(lam ^ 2) / (2 * σ2)) := by
    have hmul : Real.exp (t * lam) * (P { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) }).toReal ≤
        Real.exp (t ^ 2 / 2 * σ2) := by
      have h' : Real.exp (t * lam) * (P.real { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) }) ≤
          Real.exp (t ^ 2 / 2 * σ2) := hmarkov.trans hmgf
      simpa [measureReal_def] using h'
    have hdiv : (P { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) }).toReal ≤
        Real.exp (t ^ 2 / 2 * σ2) / Real.exp (t * lam) :=
      (le_div_iff₀' (Real.exp_pos (t * lam))).mpr hmul
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    simp only [t]
    field_simp [hσ.ne']
    ring
  calc P { ω | lam < S ω }
      ≤ P { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) } := measure_mono hsub
    _ = ENNReal.ofReal (P { ω | Real.exp (t * lam) ≤ Real.exp (t * S ω) }).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(lam ^ 2) / (2 * σ2))) :=
        ENNReal.ofReal_le_ofReal htoReal

private lemma condExp_clm_eq_zero {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (_hm : m ≤ m0)
    (L : ℂ →L[ℝ] ℝ) {f : Ω → ℂ} (hf : Integrable f P) (hzero : P[f | m] =ᵐ[P] 0) :
    P[fun ω => L (f ω) | m] =ᵐ[P] 0 := by
  have hcomm := L.comp_condExp_comm (m := m) hf
  filter_upwards [hcomm, hzero] with ω h1 h2
  change P[L ∘ f | m] ω = 0
  have h1' : P[L ∘ f | m] ω = L (P[f | m] ω) := h1.symm
  rw [h1', h2]
  simp

/-- **Lemma 2.2(a):** Complex scalar Azuma–Hoeffding concentration inequality. -/
theorem lemma_2_2_a {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {J : ℕ}
    {d : ℕ → Ω → ℂ} {c : ℕ → ℝ}
    (hmeas : ∀ j ∈ Finset.Icc 1 J, StronglyMeasurable[ℱ j] (d j))
    (hzero : ∀ j ∈ Finset.Icc 1 J, P[d j | ℱ (j - 1)] =ᵐ[P] 0)
    (hc_nonneg : ∀ j ∈ Finset.Icc 1 J, 0 ≤ c j)
    (hbound : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, ‖d j ω‖ ≤ c j)
    (hσ : 0 < ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2)
    {η : ℝ} (hη : 0 < η) :
    P { ω | η < ‖∑ j ∈ Finset.Icc 1 J, d j ω‖ } ≤
      ENNReal.ofReal (4 * Real.exp (-(η ^ 2) / (4 * ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2))) := by
  set σ2 : ℝ := ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2
  set lam : ℝ := η / Real.sqrt 2
  have hlam : 0 < lam := div_pos hη (Real.sqrt_pos.mpr (by norm_num))
  have hint_d : ∀ j ∈ Finset.Icc 1 J, Integrable (d j) P := fun j hj =>
    Integrable.of_bound ((hmeas j hj).mono (ℱ.le j)).aestronglyMeasurable (c j) (hbound j hj)
  have hre_meas : ∀ j ∈ Finset.Icc 1 J, StronglyMeasurable[ℱ j] (fun ω => (d j ω).re) :=
    fun j hj => Complex.continuous_re.comp_stronglyMeasurable (hmeas j hj)
  have him_meas : ∀ j ∈ Finset.Icc 1 J, StronglyMeasurable[ℱ j] (fun ω => (d j ω).im) :=
    fun j hj => Complex.continuous_im.comp_stronglyMeasurable (hmeas j hj)
  have hre_zero : ∀ j ∈ Finset.Icc 1 J, P[fun ω => (d j ω).re | ℱ (j - 1)] =ᵐ[P] 0 :=
    fun j hj => condExp_clm_eq_zero (ℱ.le (j - 1)) Complex.reCLM (hint_d j hj) (hzero j hj)
  have him_zero : ∀ j ∈ Finset.Icc 1 J, P[fun ω => (d j ω).im | ℱ (j - 1)] =ᵐ[P] 0 :=
    fun j hj => condExp_clm_eq_zero (ℱ.le (j - 1)) Complex.imCLM (hint_d j hj) (hzero j hj)
  have hre_bound : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, |(d j ω).re| ≤ c j := fun j hj => by
    filter_upwards [hbound j hj] with ω hω
    exact (Complex.abs_re_le_norm (d j ω)).trans hω
  have him_bound : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, |(d j ω).im| ≤ c j := fun j hj => by
    filter_upwards [hbound j hj] with ω hω
    exact (Complex.abs_im_le_norm (d j ω)).trans hω
  have hnre_zero : ∀ j ∈ Finset.Icc 1 J, P[fun ω => -(d j ω).re | ℱ (j - 1)] =ᵐ[P] 0 := by
    intro j hj
    exact (condExp_neg (fun ω => (d j ω).re) (ℱ (j - 1))).trans (by
      filter_upwards [hre_zero j hj] with ω hω; simp [hω])
  have hnim_zero : ∀ j ∈ Finset.Icc 1 J, P[fun ω => -(d j ω).im | ℱ (j - 1)] =ᵐ[P] 0 := by
    intro j hj
    exact (condExp_neg (fun ω => (d j ω).im) (ℱ (j - 1))).trans (by
      filter_upwards [him_zero j hj] with ω hω; simp [hω])
  have h1 := real_azuma_upper_tail hre_meas hre_zero hc_nonneg hre_bound hσ hlam
  have h2 := real_azuma_upper_tail (fun j hj => (hre_meas j hj).neg) hnre_zero hc_nonneg
    (fun j hj => by filter_upwards [hre_bound j hj] with ω hω; simpa using hω) hσ hlam
  have h3 := real_azuma_upper_tail him_meas him_zero hc_nonneg him_bound hσ hlam
  have h4 := real_azuma_upper_tail (fun j hj => (him_meas j hj).neg) hnim_zero hc_nonneg
    (fun j hj => by filter_upwards [him_bound j hj] with ω hω; simpa using hω) hσ hlam
  have hsub : { ω | η < ‖∑ j ∈ Finset.Icc 1 J, d j ω‖ } ⊆
      ({ ω | lam < ∑ j ∈ Finset.Icc 1 J, (d j ω).re } ∪
       { ω | lam < ∑ j ∈ Finset.Icc 1 J, -(d j ω).re }) ∪
      ({ ω | lam < ∑ j ∈ Finset.Icc 1 J, (d j ω).im } ∪
       { ω | lam < ∑ j ∈ Finset.Icc 1 J, -(d j ω).im }) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcontra
    push Not at hcontra
    rcases hcontra with ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩
    set z : ℂ := ∑ j ∈ Finset.Icc 1 J, d j ω
    have hzre : z.re = ∑ j ∈ Finset.Icc 1 J, (d j ω).re := by simp [z]
    have hzim : z.im = ∑ j ∈ Finset.Icc 1 J, (d j ω).im := by simp [z]
    have hr_abs : |z.re| ≤ lam := abs_le.mpr ⟨by
      have : -z.re ≤ lam := by simpa [hzre, Finset.sum_neg_distrib] using hr2
      linarith, by simpa [hzre] using hr1⟩
    have hi_abs : |z.im| ≤ lam := abs_le.mpr ⟨by
      have : -z.im ≤ lam := by simpa [hzim, Finset.sum_neg_distrib] using hi2
      linarith, by simpa [hzim] using hi1⟩
    have hsq : ‖z‖ ^ 2 ≤ η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hr2' : z.re * z.re ≤ lam ^ 2 := by
        rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg z.re]) hr_abs
      have hi2' : z.im * z.im ≤ lam ^ 2 := by
        rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg z.im]) hi_abs
      have hlam2 : lam ^ 2 = η ^ 2 / 2 := by
        simp only [lam, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hnorm : ‖z‖ ≤ η := by
      nlinarith [norm_nonneg z, hη]
    exact not_lt_of_ge hnorm hω
  have hexp_eq : -(lam ^ 2) / (2 * σ2) = -(η ^ 2) / (4 * σ2) := by
    simp only [lam, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  set E : ℝ := Real.exp (-(η ^ 2) / (4 * σ2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  rw [hexp_eq] at h1 h2 h3 h4
  calc P { ω | η < ‖∑ j ∈ Finset.Icc 1 J, d j ω‖ }
      ≤ P (({ ω | lam < ∑ j ∈ Finset.Icc 1 J, (d j ω).re } ∪
            { ω | lam < ∑ j ∈ Finset.Icc 1 J, -(d j ω).re }) ∪
           ({ ω | lam < ∑ j ∈ Finset.Icc 1 J, (d j ω).im } ∪
            { ω | lam < ∑ j ∈ Finset.Icc 1 J, -(d j ω).im })) := measure_mono hsub
    _ ≤ (P { ω | lam < ∑ j ∈ Finset.Icc 1 J, (d j ω).re } +
         P { ω | lam < ∑ j ∈ Finset.Icc 1 J, -(d j ω).re }) +
        (P { ω | lam < ∑ j ∈ Finset.Icc 1 J, (d j ω).im } +
         P { ω | lam < ∑ j ∈ Finset.Icc 1 J, -(d j ω).im }) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (ENNReal.ofReal E + ENNReal.ofReal E) + (ENNReal.ofReal E + ENNReal.ofReal E) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = ENNReal.ofReal (4 * E) := by
        rw [← ENNReal.ofReal_add hE hE, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-! ### Part (b): Multivariate Polynomial `η`-Net -/

private def multiIdxFinset (d p : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : Fin d => Finset.range (p + 1))).image
    Finsupp.equivFunOnFinite.symm).filter (fun α => α.sum (fun _ k => k) ≤ p)

private lemma mem_multiIdxFinset {d p : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ multiIdxFinset d p ↔ α.sum (fun _ k => k) ≤ p := by
  simp only [multiIdxFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨⟨fun i => α i, ?_, ?_⟩, hsum⟩
    · intro i
      have hle : α i ≤ α.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only
      omega
    · ext i; simp

private lemma card_multiIdxFinset (d p : ℕ) :
    (multiIdxFinset d p).card = Nat.choose (p + d) d := by
  induction d generalizing p with
  | zero =>
    have hsub : multiIdxFinset 0 p = {0} := by
      ext α
      simp [mem_multiIdxFinset, Subsingleton.elim α 0]
    simp [hsub]
  | succ d ihd =>
    induction p with
    | zero =>
      have hsub : multiIdxFinset (d + 1) 0 = {0} := by
        ext α
        simp only [mem_multiIdxFinset, Nat.le_zero, Finset.mem_singleton]
        constructor
        · intro h
          ext i
          have hle : α i ≤ α.sum (fun _ k => k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [FunLike.coe_zero, Pi.zero_apply]
          omega
        · rintro rfl; simp
      simp [hsub]
    | succ p ihp =>
      have hsplit : multiIdxFinset (d + 1) (p + 1) =
          (multiIdxFinset (d + 1) (p + 1)).filter (fun α => α 0 = 0) ∪
          (multiIdxFinset (d + 1) (p + 1)).filter (fun α => α 0 ≠ 0) :=
        (Finset.filter_union_filter_not_eq _ _).symm
      have hdisj : Disjoint
          ((multiIdxFinset (d + 1) (p + 1)).filter (fun α => α 0 = 0))
          ((multiIdxFinset (d + 1) (p + 1)).filter (fun α => α 0 ≠ 0)) :=
        Finset.disjoint_filter_filter_not _ _ _
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hcard0 : ((multiIdxFinset (d + 1) (p + 1)).filter (fun α => α 0 = 0)).card =
          (multiIdxFinset d (p + 1)).card := by
        refine Finset.card_bij
          (fun α _ => Finsupp.equivFunOnFinite.symm (fun i : Fin d => α i.succ))
          ?_ ?_ ?_
        · intro α hα
          simp only [Finset.mem_filter, mem_multiIdxFinset] at hα ⊢
          have hsum_eq : (Finsupp.equivFunOnFinite.symm (fun i : Fin d => α i.succ)).sum
              (fun _ k => k) = α.sum (fun _ k => k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Fin.sum_univ_succ, hα.2, zero_add]
            rfl
          rw [hsum_eq]
          exact hα.1
        · intro α hα β hβ heq
          simp only [Finset.mem_filter] at hα hβ
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [hα.2, hβ.2]
          · exact congrArg (fun f : Fin d →₀ ℕ => f j) heq
        · intro β hβ
          rw [mem_multiIdxFinset] at hβ
          let α : Fin (d + 1) →₀ ℕ :=
            Finsupp.equivFunOnFinite.symm (Fin.cases 0 (fun j => β j))
          refine ⟨α, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_multiIdxFinset]
            refine ⟨?_, by simp [α]⟩
            have hsum_eq : α.sum (fun _ k => k) = β.sum (fun _ k => k) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
                Fin.sum_univ_succ]
              simp [α]
            rw [hsum_eq]
            exact hβ
          · ext j; simp [α]
      have hcard1 : ((multiIdxFinset (d + 1) (p + 1)).filter (fun α => α 0 ≠ 0)).card =
          (multiIdxFinset (d + 1) p).card := by
        refine Finset.card_bij
          (fun α _ => Finsupp.equivFunOnFinite.symm (fun i : Fin (d + 1) =>
            if i = 0 then α 0 - 1 else α i))
          ?_ ?_ ?_
        · intro α hα
          simp only [Finset.mem_filter, mem_multiIdxFinset] at hα ⊢
          have hsum_eq : (Finsupp.equivFunOnFinite.symm (fun i : Fin (d + 1) =>
              if i = 0 then α 0 - 1 else α i)).sum (fun _ k => k) + 1 = α.sum (fun _ k => k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ↓reduceIte, Fin.succ_ne_zero]
            have hpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
            omega
          omega
        · intro α hα β hβ heq
          simp only [Finset.mem_filter] at hα hβ
          ext i
          have hi := congrArg (fun f : Fin (d + 1) →₀ ℕ => f i) heq
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hi
          by_cases h0 : i = 0
          · subst h0
            simp only [↓reduceIte] at hi
            have ha : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
            have hb : 1 ≤ β 0 := Nat.pos_of_ne_zero hβ.2
            omega
          · simpa [h0] using hi
        · intro β hβ
          rw [mem_multiIdxFinset] at hβ
          let α : Fin (d + 1) →₀ ℕ :=
            Finsupp.equivFunOnFinite.symm (fun i : Fin (d + 1) =>
              if i = 0 then β 0 + 1 else β i)
          refine ⟨α, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_multiIdxFinset]
            refine ⟨?_, by simp [α]⟩
            have hsum_eq : α.sum (fun _ k => k) = β.sum (fun _ k => k) + 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
                Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp only [α, Finsupp.equivFunOnFinite_symm_apply_apply, ↓reduceIte, Fin.succ_ne_zero]
              omega
            omega
          · ext i
            by_cases h0 : i = 0
            · subst h0; simp [α]
            · simp [α, h0]
      rw [hcard0, hcard1, ihd (p + 1), ihp]
      have hchoose : Nat.choose (p + 1 + (d + 1)) (d + 1) =
          Nat.choose (p + 1 + d) d + Nat.choose (p + (d + 1)) (d + 1) := by
        have h1 : p + 1 + (d + 1) = (p + 1 + d) + 1 := by omega
        have h2 : p + (d + 1) = p + 1 + d := by omega
        rw [h1, h2, Nat.choose_succ_succ]
      rw [hchoose]

private lemma ePhase_add_int (t : ℝ) (k : ℤ) : ePhase (t + (k : ℝ)) = ePhase t := by
  simp only [ePhase]
  push_cast
  rw [mul_add, Complex.exp_add]
  have hk : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
    have heq : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

private lemma norm_ePhase_sub_le (a b : ℝ) :
    ‖ePhase a - ePhase b‖ ≤ 2 * Real.pi * |a - b| := by
  have hdiff : ePhase a - ePhase b = ePhase b * (ePhase (a - b) - 1) := by
    rw [mul_sub, mul_one]
    congr 1
    simp only [ePhase]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hdiff, norm_mul]
  have hnorm_b : ‖ePhase b‖ = 1 := by
    simp only [ePhase]
    have heq : (2 : ℂ) * Real.pi * Complex.I * (b : ℂ) = ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_b, one_mul]
  set θ : ℝ := 2 * Real.pi * (a - b)
  have heq : ePhase (a - b) = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [ePhase, θ]; push_cast; ring_nf
  rw [heq, Complex.exp_mul_I]
  have hsq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 ≤ θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    have hid : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hsc2 := Real.cos_sq_add_sin_sq (θ / 2)
        linarith
      nlinarith
    rw [hid]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2))]) hsin
    linarith
  have habs : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ≤ |θ| := by
    rw [← sq_abs θ] at hsq
    nlinarith [norm_nonneg (Complex.cos θ + Complex.sin θ * Complex.I - 1), abs_nonneg θ]
  simpa [θ, abs_mul, abs_of_pos Real.pi_pos] using habs

private lemma totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (p : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ p) :
    (∑ i ∈ s, f i).totalDegree ≤ p := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Lemma 2.2(b):** Multivariate polynomial `η`-net covering bound on
`{n ∈ ℤᵈ : ‖n‖_∞ ≤ R}` for polynomials of total degree `≤ p`. -/
theorem lemma_2_2_b {d p R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ 𝒩 : Finset (MvPolynomial (Fin d) ℝ),
      (∀ Q ∈ 𝒩, Q.totalDegree ≤ p) ∧
      (𝒩.card : ℝ) ≤
        (1 + 4 * Real.pi * ((Nat.choose (p + d) d : ℕ) : ℝ) * (R : ℝ) ^ p / δ) ^
          (Nat.choose (p + d) d) ∧
      ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ p →
        ∃ Q' ∈ 𝒩, ∀ n : Fin d → ℤ, linfNormZd n ≤ R →
          ‖ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) Q) -
            ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) Q')‖ ≤ δ := by
  let _ := hd
  let _ := hδ1
  set S : Finset (Fin d →₀ ℕ) := multiIdxFinset d p
  have hScard : S.card = Nat.choose (p + d) d := card_multiIdxFinset d p
  have hMpos : 0 < Nat.choose (p + d) d := by
    rw [← hScard]
    exact Finset.card_pos.mpr ⟨0, mem_multiIdxFinset.mpr (by simp)⟩
  set M : ℕ := Nat.choose (p + d) d
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  set A : ℝ := 2 * Real.pi * (M : ℝ) * (R : ℝ) ^ p / δ
  have hApos : 0 < A := by positivity
  set L : ℕ := Nat.ceil A
  have hLpos : 0 < L := Nat.ceil_pos.mpr hApos
  have hLA : A ≤ (L : ℝ) := Nat.le_ceil A
  have hL_le : (L : ℝ) ≤ 1 + 4 * Real.pi * (M : ℝ) * (R : ℝ) ^ p / δ := by
    have hlt : (L : ℝ) < A + 1 := Nat.ceil_lt_add_one hApos.le
    have h2A : 2 * A = 4 * Real.pi * (M : ℝ) * (R : ℝ) ^ p / δ := by
      simp only [A]; ring
    linarith
  let gridPt : (S → Fin L) → MvPolynomial (Fin d) ℝ := fun g =>
    ∑ α : S, MvPolynomial.monomial α.1 (((g α : ℝ) + 1 / 2) / (L : ℝ))
  let 𝒩 : Finset (MvPolynomial (Fin d) ℝ) := Finset.univ.image gridPt
  refine ⟨𝒩, ?_, ?_, ?_⟩
  · intro Q' hQ'
    rcases Finset.mem_image.mp hQ' with ⟨g, _, rfl⟩
    refine totalDegree_sum_le Finset.univ _ p fun α _ => ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (mem_multiIdxFinset.mp α.2)
  · have hcard_nat : 𝒩.card ≤ L ^ M := by
      calc 𝒩.card ≤ (Finset.univ : Finset (S → Fin L)).card := Finset.card_image_le
        _ = Fintype.card (S → Fin L) := Finset.card_univ
        _ = L ^ S.card := by simp
        _ = L ^ M := by rw [hScard]
    calc (𝒩.card : ℝ) ≤ ((L ^ M : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (L : ℝ) ^ M := by push_cast; rfl
      _ ≤ (1 + 4 * Real.pi * (M : ℝ) * (R : ℝ) ^ p / δ) ^ M :=
          pow_le_pow_left₀ (by positivity) hL_le M
  · intro Q hQ
    let g : S → Fin L := fun α =>
      let r : ℝ := Int.fract (Q.coeff α.1)
      have hr0 : 0 ≤ r := Int.fract_nonneg _
      have hr1 : r < 1 := Int.fract_lt_one _
      have hfl : Nat.floor (r * (L : ℝ)) < L := by
        rw [Nat.floor_lt (mul_nonneg hr0 (by positivity))]
        have hLreal : (0 : ℝ) < (L : ℝ) := by positivity
        nlinarith
      ⟨Nat.floor (r * (L : ℝ)), hfl⟩
    refine ⟨gridPt g, Finset.mem_image_of_mem gridPt (Finset.mem_univ g), ?_⟩
    intro n hn
    have hsupp : Q.support ⊆ S := by
      intro α hα
      rw [mem_multiIdxFinset]
      exact (MvPolynomial.le_totalDegree hα).trans hQ
    have hQ_eval : MvPolynomial.eval (fun q => (n q : ℝ)) Q =
        ∑ α : S, Q.coeff α.1 * ∏ q : Fin d, (n q : ℝ) ^ (α.1 q) := by
      rw [MvPolynomial.eval_eq', Finset.sum_subset hsupp (fun α _ hα => by
        simp [MvPolynomial.notMem_support_iff.mp hα])]
      rw [← Finset.sum_coe_sort S]
    have hQ'_eval : MvPolynomial.eval (fun q => (n q : ℝ)) (gridPt g) =
        ∑ α : S, (((g α : ℝ) + 1 / 2) / (L : ℝ)) * ∏ q : Fin d, (n q : ℝ) ^ (α.1 q) := by
      simp only [gridPt, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    let K_int : ℤ := ∑ α : S, Int.floor (Q.coeff α.1) * ∏ q : Fin d, (n q) ^ (α.1 q)
    let err : ℝ := ∑ α : S, (Int.fract (Q.coeff α.1) - ((g α : ℝ) + 1 / 2) / (L : ℝ)) *
      ∏ q : Fin d, (n q : ℝ) ^ (α.1 q)
    have hdecomp : MvPolynomial.eval (fun q => (n q : ℝ)) Q =
        (MvPolynomial.eval (fun q => (n q : ℝ)) (gridPt g) + err) + (K_int : ℝ) := by
      rw [hQ_eval, hQ'_eval]
      have hKcast : (K_int : ℝ) = ∑ α : S, (Int.floor (Q.coeff α.1) : ℝ) *
          ∏ q : Fin d, (n q : ℝ) ^ (α.1 q) := by
        simp only [K_int, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow]
      rw [hKcast]
      simp only [err]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hfl_fr := Int.fract_add_floor (Q.coeff α.1)
      linear_combination -hfl_fr * (∏ q : Fin d, (n q : ℝ) ^ (α.1 q))
    rw [hdecomp, ePhase_add_int]
    have hnorm := norm_ePhase_sub_le (MvPolynomial.eval (fun q => (n q : ℝ)) (gridPt g) + err)
      (MvPolynomial.eval (fun q => (n q : ℝ)) (gridPt g))
    rw [add_sub_cancel_left] at hnorm
    have herr_le : |err| ≤ (M : ℝ) * (1 / (2 * (L : ℝ))) * (R : ℝ) ^ p := by
      have hterm : ∀ α : S,
          |(Int.fract (Q.coeff α.1) - ((g α : ℝ) + 1 / 2) / (L : ℝ)) *
            ∏ q : Fin d, (n q : ℝ) ^ (α.1 q)| ≤
          (1 / (2 * (L : ℝ))) * (R : ℝ) ^ p := by
        intro α
        rw [abs_mul]
        have h1 : |Int.fract (Q.coeff α.1) - ((g α : ℝ) + 1 / 2) / (L : ℝ)| ≤
            1 / (2 * (L : ℝ)) := by
          have hLreal : (0 : ℝ) < (L : ℝ) := by positivity
          have hr0 : 0 ≤ Int.fract (Q.coeff α.1) := Int.fract_nonneg _
          have hlo : (g α : ℝ) ≤ Int.fract (Q.coeff α.1) * (L : ℝ) :=
            Nat.floor_le (mul_nonneg hr0 hLreal.le)
          have hhi : Int.fract (Q.coeff α.1) * (L : ℝ) < (g α : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hid : (Int.fract (Q.coeff α.1) - ((g α : ℝ) + 1 / 2) / (L : ℝ)) * (2 * (L : ℝ)) =
              2 * (Int.fract (Q.coeff α.1) * (L : ℝ) - (g α : ℝ)) - 1 := by
            field_simp [hLreal.ne']
            ring
          rw [abs_le]
          constructor
          · rw [← neg_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
            linarith
          · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
            linarith
        have h2 : |∏ q : Fin d, (n q : ℝ) ^ (α.1 q)| ≤ (R : ℝ) ^ p := by
          rw [Finset.abs_prod]
          calc ∏ q : Fin d, |(n q : ℝ) ^ (α.1 q)|
              = ∏ q : Fin d, |(n q : ℝ)| ^ (α.1 q) := by
                refine Finset.prod_congr rfl fun q _ => abs_pow _ _
            _ ≤ ∏ q : Fin d, (R : ℝ) ^ (α.1 q) := by
                have hq_le : ∀ q : Fin d, |(n q : ℝ)| ^ (α.1 q) ≤ (R : ℝ) ^ (α.1 q) := by
                  intro q
                  apply pow_le_pow_left₀ (abs_nonneg _)
                  have hq : (n q).natAbs ≤ R := by
                    have hle : (n q).natAbs ≤ linfNormZd n :=
                      Finset.le_sup (f := fun r => (n r).natAbs) (Finset.mem_univ q)
                    exact hle.trans hn
                  have habs : |(n q : ℝ)| = ((n q).natAbs : ℝ) := by
                    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                  rw [habs]
                  exact_mod_cast hq
                have hprod_le : ∀ (t : Finset (Fin d)),
                    ∏ q ∈ t, |(n q : ℝ)| ^ (α.1 q) ≤ ∏ q ∈ t, (R : ℝ) ^ (α.1 q) := by
                  intro t
                  induction t using Finset.induction with
                  | empty => simp
                  | insert a s ha ih =>
                    rw [Finset.prod_insert ha, Finset.prod_insert ha]
                    exact mul_le_mul (hq_le a) ih
                      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
                exact hprod_le Finset.univ
            _ = (R : ℝ) ^ (∑ q : Fin d, α.1 q) := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ (R : ℝ) ^ p := by
                have hdeg : ∑ q : Fin d, α.1 q ≤ p := by
                  have hm := mem_multiIdxFinset.mp α.2
                  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hm
                exact pow_le_pow_right₀ (by exact_mod_cast hR) hdeg
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      calc |err| ≤ ∑ α : S, |(Int.fract (Q.coeff α.1) - ((g α : ℝ) + 1 / 2) / (L : ℝ)) *
              ∏ q : Fin d, (n q : ℝ) ^ (α.1 q)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : S, (1 / (2 * (L : ℝ))) * (R : ℝ) ^ p :=
            Finset.sum_le_sum fun α _ => hterm α
        _ = (M : ℝ) * (1 / (2 * (L : ℝ))) * (R : ℝ) ^ p := by
            simp [Finset.sum_const, hScard, mul_assoc]
    have hLreal : (0 : ℝ) < (L : ℝ) := by positivity
    calc ‖ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) (gridPt g) + err) -
            ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) (gridPt g))‖
        ≤ 2 * Real.pi * |err| := hnorm
      _ ≤ 2 * Real.pi * ((M : ℝ) * (1 / (2 * (L : ℝ))) * (R : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left herr_le (by positivity)
      _ = (Real.pi * (M : ℝ) * (R : ℝ) ^ p) / (L : ℝ) := by
          field_simp [hLreal.ne']
      _ ≤ (Real.pi * (M : ℝ) * (R : ℝ) ^ p) / A := by
          exact div_le_div_of_nonneg_left (by positivity) hApos hLA
      _ = δ / 2 := by
          simp only [A]
          have hpiM : Real.pi * (M : ℝ) * (R : ℝ) ^ p ≠ 0 := by positivity
          field_simp [hpiM, hδ0.ne']
      _ ≤ δ := by linarith

end MultilinearErgodic
end
