-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import MultilinearErgodic.Hyperfinite
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Theorem 1.6: Four Sharpness Counterexamples

Proves all four sharpness counterexamples (a)–(d) of Theorem 1.6 completely concretely:
- (a) Necessity of odd-kernel cancellation on the constant mode `f_j ≡ 1`;
- (b) Necessity of pairwise non-constant polynomial differences on the two-sided
  Bernoulli shift `({±1}^ℤ, Unif^{⊗ℤ}, T)` for `P_1(n) = n, P_2(n) = n + b` (both
  zero-tail `x_0, x_{-b}` and nonzero-tail `1 + x_0, 1 + x_{-b}`);
- (c) Necessity of tail subtraction on the Bernoulli shift crossed with an irrational
  rotation on `𝕋 = ℝ/ℤ` (`f_1(x, z) = e(2z)`, `f_2(x, z) = e(-z)`);
- (d) Logarithmic barrier to naive `L^∞` triangle-inequality approximation AND the
  explicit `2`-adic sign construction `ω_m = (-1)^{ν_2(|m|)+1}` (`m ≤ -1`) refuting
  operator-norm convergence of `H_R^{nc}(0)` (showing projection cutoffs are indispensable).
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology Classical Pointwise
open MeasureTheory Filter Set ProbabilityTheory

namespace MultilinearErgodic

/-! ### Helper Lemmas: Harmonic Sums and Polynomial Integer Evaluations -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (R : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) R, g n = ∑ i ∈ Finset.range R, g (i + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hset : Finset.Icc (1 : ℕ) (R + 1) = insert (R + 1) (Finset.Icc (1 : ℕ) R) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : R + 1 ∉ Finset.Icc (1 : ℕ) R := by simp
    rw [hset, Finset.sum_insert hnot, ih, Finset.sum_range_succ, add_comm]

private lemma tendsto_harmonic_Icc :
    Tendsto (fun R : ℕ => ∑ n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) / (n : ℝ)) atTop atTop := by
  have heq : (fun R : ℕ => ∑ n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) / (n : ℝ)) =
      (fun R : ℕ => ∑ i ∈ Finset.range R, (1 / ((i : ℝ) + 1) : ℝ)) := by
    ext R
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rfl
  rw [heq]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

private lemma evalInt_X (n : ℤ) : evalInt Polynomial.X n = n := by
  simp [evalInt]

private lemma evalInt_X_add_C (b n : ℤ) :
    evalInt (Polynomial.X + Polynomial.C (b : ℚ)) n = n + b := by
  unfold evalInt
  have h : (Polynomial.X + Polynomial.C (b : ℚ)).eval (n : ℚ) = ((n + b : ℤ) : ℚ) := by
    simp
  rw [h, Rat.num_intCast]

private lemma evalInt_two_mul_X (n : ℤ) :
    evalInt (2 * Polynomial.X) n = 2 * n := by
  unfold evalInt
  have h : (2 * Polynomial.X : Polynomial ℚ).eval (n : ℚ) = ((2 * n : ℤ) : ℚ) := by
    simp
  rw [h, Rat.num_intCast]

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

/-! ### Part (a): Odd-Kernel Cancellation -/

/-- **Theorem 1.6(a):** Necessity of odd-kernel cancellation on the constant mode `f_j ≡ 1`. -/
theorem theorem_1_6_a {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P) :
    let f : Fin k → X → ℂ := fun _ _ => 1
    let K1 : ℤ → ℂ := fun n => if 1 ≤ n then (1 : ℂ) / (n : ℂ) else 0
    let Kodd : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
    (∀ j, InLogDini F ⊤ (f j)) ∧
    (∀ x : X, Tendsto (fun R : ℕ =>
      (∑ n ∈ Finset.Icc (1 : ℕ) R,
        K1 (n : ℤ) * ∏ j : Fin k, f j (iterEquiv T (evalInt (P j) (n : ℤ)) x)).re)
      atTop atTop) ∧
    (∀ (R : ℕ) (x : X), HRaw T P Kodd f R x = 0) := by
  have _ := hk
  have _ := hP
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨memLp_top_const (1 : ℂ), ?_⟩
    have hzero : (fun L : ℕ => ((L : ℝ) + 1) *
        symModulus F ⊤ (fun _ : X => (1 : ℂ)) (2 ^ L)) = 0 := by
      ext L
      unfold symModulus
      rw [condExp_const (F.le_ambient ((2 ^ L : ℕ) : ℤ)) (1 : ℂ),
        condExp_const (F.le_ambient (-((2 ^ L : ℕ) : ℤ))) (1 : ℂ),
        condExp_const F.tailSigma_le_ambient (1 : ℂ), sub_self, eLpNorm_zero]
      simp
    rw [hzero]
    exact summable_zero
  · intro x
    refine tendsto_harmonic_Icc.congr fun R => ?_
    symm
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ (n : ℤ) := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    rw [ite_eq_left hn1, Finset.prod_const_one, mul_one]
    have hcast : ((1 : ℂ) / ((n : ℤ) : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  · intro R x
    unfold HRaw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hne2 : -(n : ℤ) ≠ 0 := by omega
    simp [hn0, hne2, div_neg]

/-! ### Two-Sided Bernoulli Shift Infrastructure for Parts (b) and (c) -/

private def bernBase : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure bernBase where
  measure_univ := by
    simp only [bernBase, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private abbrev BernSpace : Type := ℤ → Bool

private def bernMeas : Measure BernSpace :=
  Measure.infinitePi (fun _ : ℤ => bernBase)

private instance : IsProbabilityMeasure bernMeas := by
  unfold bernMeas; infer_instance

private def bernShift : BernSpace ≃ᵐ BernSpace :=
  MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.addRight (1 : ℤ)).symm

private lemma bernShift_apply (x : BernSpace) (j : ℤ) :
    bernShift x j = x (j + 1) := by
  change (Equiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.addRight (1 : ℤ)).symm x) j = x (j + 1)
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

private lemma bernShift_symm_apply (x : BernSpace) (j : ℤ) :
    bernShift.symm x j = x (j - 1) := by
  have h := bernShift_apply (bernShift.symm x) (j - 1)
  have h2 : (j - 1) + 1 = j := by ring
  rw [h2, MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

private lemma bernShift_mp : MeasurePreserving bernShift bernMeas bernMeas :=
  ⟨bernShift.measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => bernBase) (Equiv.addRight (1 : ℤ)).symm⟩

private lemma iterNatEquiv_mp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (m : ℕ) :
    MeasurePreserving (iterNatEquiv T m) μ μ := by
  induction m with
  | zero => exact MeasurePreserving.id μ
  | succ m ih => exact hT.comp ih

private lemma iterEquiv_mp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (iterEquiv T n) μ μ := by
  cases n with
  | ofNat m => exact iterNatEquiv_mp hT m
  | negSucc m => exact iterNatEquiv_mp (hT.symm T) (m + 1)

private lemma iterNatEquiv_bernShift (m : ℕ) (x : BernSpace) (j : ℤ) :
    iterNatEquiv bernShift m x j = x (j + (m : ℤ)) := by
  induction m generalizing j with
  | zero => simp [iterNatEquiv]
  | succ m ih =>
    change bernShift (iterNatEquiv bernShift m x) j = _
    rw [bernShift_apply, ih]
    congr 1; push_cast; ring

private lemma iterNatEquiv_bernShift_symm (m : ℕ) (x : BernSpace) (j : ℤ) :
    iterNatEquiv bernShift.symm m x j = x (j - (m : ℤ)) := by
  induction m generalizing j with
  | zero => simp [iterNatEquiv]
  | succ m ih =>
    change bernShift.symm (iterNatEquiv bernShift.symm m x) j = _
    rw [bernShift_symm_apply, ih]
    congr 1; push_cast; ring

private lemma iterEquiv_bernShift (n : ℤ) (x : BernSpace) (j : ℤ) :
    iterEquiv bernShift n x j = x (j + n) := by
  cases n with
  | ofNat m => exact iterNatEquiv_bernShift m x j
  | negSucc m =>
    change iterNatEquiv bernShift.symm (m + 1) x j = _
    rw [iterNatEquiv_bernShift_symm]
    exact congrArg x (by omega)

@[instance_reducible]
private def coordSigma (j : ℤ) : MeasurableSpace BernSpace :=
  MeasurableSpace.comap (fun x : BernSpace => x j) inferInstance

private lemma coordSigma_le (j : ℤ) :
    coordSigma j ≤ (inferInstance : MeasurableSpace BernSpace) :=
  (measurable_pi_apply j).comap_le

@[instance_reducible]
private def bernSigma (m : ℤ) : MeasurableSpace BernSpace :=
  ⨆ (j : ℤ) (_ : j ≤ m), coordSigma j

private lemma bernSigma_le (m : ℤ) :
    bernSigma m ≤ (inferInstance : MeasurableSpace BernSpace) :=
  iSup₂_le fun j _ => coordSigma_le j

private lemma bernSigma_mono : Monotone bernSigma :=
  fun _ _ hm => iSup₂_le fun j hj => le_iSup₂_of_le j (hj.trans hm) le_rfl

private lemma bernSigma_comap_shift (m : ℤ) :
    (bernSigma m).comap bernShift = bernSigma (m + 1) := by
  unfold bernSigma
  rw [MeasurableSpace.comap_iSup]
  conv_lhs =>
    arg 1; ext j
    rw [MeasurableSpace.comap_iSup]
  have hcoord : ∀ j : ℤ, (coordSigma j).comap bernShift = coordSigma (j + 1) := by
    intro j
    unfold coordSigma
    rw [MeasurableSpace.comap_comp]
    congr 1
    ext x
    exact bernShift_apply x j
  simp_rw [hcoord]
  refine le_antisymm (iSup₂_le fun j hj => le_iSup₂_of_le (j + 1) (by omega) le_rfl)
    (iSup₂_le fun k hk => ?_)
  have h1 : k = (k - 1) + 1 := by ring
  rw [h1]
  exact le_iSup₂_of_le (k - 1) (by omega) le_rfl

private lemma bernSigma_iSup :
    (⨆ m : ℤ, bernSigma m) = (inferInstance : MeasurableSpace BernSpace) := by
  refine le_antisymm (iSup_le bernSigma_le) ?_
  change (⨆ j : ℤ, coordSigma j) ≤ _
  exact iSup_le fun j => le_iSup_of_le j (le_iSup₂_of_le j le_rfl le_rfl)

private lemma aeEqSigma_of_eq {X : Type*} {m0 m₁ m₂ : MeasurableSpace X} (μ : @Measure X m0)
    (h : m₁ = m₂) : @AeEqSigma X m0 μ m₁ m₂ := by
  subst h
  exact ⟨fun s hs => ⟨s, hs, Filter.Eventually.of_forall fun _ => Iff.rfl⟩,
    fun t ht => ⟨t, ht, Filter.Eventually.of_forall fun _ => Iff.rfl⟩⟩

private def bernFiltration : CovariantFiltration bernMeas bernShift where
  sigma := bernSigma
  le_ambient := bernSigma_le
  mono := bernSigma_mono
  covariant := fun m => aeEqSigma_of_eq bernMeas (bernSigma_comap_shift m)
  generates := aeEqSigma_of_eq bernMeas bernSigma_iSup

private lemma bern_iIndep : iIndep coordSigma bernMeas :=
  iIndepFun_infinitePi (P := fun _ : ℤ => bernBase)
    (X := fun _ (b : Bool) => b) (fun _ => measurable_id)

private lemma bernTail_le_limsup_atBot :
    bernFiltration.tailSigma ≤ Filter.limsup coordSigma atBot := by
  rw [Filter.limsup_eq_iInf_iSup]
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨m, hm⟩ := Filter.mem_atBot_sets.mp hs
  exact (bernFiltration.tailSigma_le m).trans
    (iSup₂_le fun j hj => le_iSup₂_of_le j (hm j hj) le_rfl)

private lemma bernFiltration_isKSystem : bernFiltration.IsKSystem := by
  intro s hs
  exact measure_zero_or_one_of_measurableSet_limsup_atBot coordSigma_le bern_iIndep
    (bernTail_le_limsup_atBot s hs)

private def spinR (x : BernSpace) (m : ℤ) : ℝ :=
  if x m then 1 else -1

private def spin (x : BernSpace) (m : ℤ) : ℂ :=
  if x m then 1 else -1

private lemma spin_eq_ofReal (x : BernSpace) (m : ℤ) :
    spin x m = (spinR x m : ℂ) := by
  unfold spin spinR
  split_ifs <;> simp

private lemma spinR_sq (x : BernSpace) (m : ℤ) :
    spinR x m * spinR x m = 1 := by
  unfold spinR; split_ifs <;> norm_num

private lemma spin_sq (x : BernSpace) (m : ℤ) :
    spin x m * spin x m = 1 := by
  unfold spin; split_ifs <;> norm_num

private lemma abs_spinR (x : BernSpace) (m : ℤ) :
    |spinR x m| = 1 := by
  unfold spinR; split_ifs <;> norm_num

private lemma norm_spin (x : BernSpace) (m : ℤ) :
    ‖spin x m‖ = 1 := by
  unfold spin; split_ifs <;> simp

private lemma spin_stronglyMeasurable_coord (m : ℤ) :
    StronglyMeasurable[coordSigma m] (fun x : BernSpace => spin x m) := by
  have hm : Measurable[coordSigma m] (fun x : BernSpace => x m) :=
    _root_.comap_measurable (fun x : BernSpace => x m)
  have hb : Measurable (fun b : Bool => if b then (1 : ℂ) else -1) := measurable_of_finite _
  exact (hb.comp hm).stronglyMeasurable

private lemma spinR_measurable (m : ℤ) :
    Measurable (fun x : BernSpace => spinR x m) := by
  have hb : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) := measurable_of_finite _
  exact hb.comp (measurable_pi_apply m)

private lemma spin_memLp_top (m : ℤ) :
    MemLp (fun x : BernSpace => spin x m) ⊤ bernMeas :=
  memLp_top_of_bound (spin_stronglyMeasurable_coord m |>.mono (coordSigma_le m)).aestronglyMeasurable
    1 (ae_of_all _ fun x => by rw [norm_spin])

private lemma memLp_integrable_of_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f ⊤ μ) : Integrable f μ :=
  (hf.mono_exponent le_top).integrable le_rfl

private lemma integral_bernBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂bernBase = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  unfold bernBase
  have h1 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma integral_spin_zero (m : ℤ) :
    ∫ x, spin x m ∂bernMeas = 0 := by
  unfold bernMeas
  let φ : Bool → ℂ := fun b => if b then 1 else -1
  change ∫ x, φ (x m) ∂Measure.infinitePi (fun _ : ℤ => bernBase) = 0
  rw [← integral_map (measurable_pi_apply m).aemeasurable
    (measurable_of_finite φ).aestronglyMeasurable,
    Measure.infinitePi_map_eval, integral_bernBase]
  simp [φ]

private lemma indep_coord_bernSigma {m k : ℤ} (hkm : k < m) :
    Indep (coordSigma m) (bernSigma k) bernMeas := by
  have hdisj : Disjoint ({m} : Set ℤ) (Set.Iic k) := by
    simp only [Set.disjoint_singleton_left, Set.mem_Iic]; omega
  have hind := indep_iSup_of_disjoint coordSigma_le bern_iIndep hdisj
  refine indep_of_indep_of_le_left hind ?_
  exact le_iSup₂_of_le m (Set.mem_singleton m) le_rfl

private lemma condExp_spin_of_lt {m k : ℤ} (hkm : k < m) :
    bernMeas[fun x : BernSpace => spin x m | bernSigma k] =ᵐ[bernMeas] 0 := by
  have h := condExp_indep_eq (coordSigma_le m) (bernSigma_le k)
    (spin_stronglyMeasurable_coord m) (indep_coord_bernSigma hkm)
  filter_upwards [h] with x hx
  rw [hx, integral_spin_zero m]; rfl

private lemma condExp_spin_tail (m : ℤ) :
    bernMeas[fun x : BernSpace => spin x m | bernFiltration.tailSigma] =ᵐ[bernMeas] 0 := by
  have hind : Indep (coordSigma m) bernFiltration.tailSigma bernMeas :=
    indep_of_indep_of_le_right (indep_coord_bernSigma (by omega : m - 1 < m))
      (bernFiltration.tailSigma_le (m - 1))
  have h := condExp_indep_eq (coordSigma_le m) bernFiltration.tailSigma_le_ambient
    (spin_stronglyMeasurable_coord m) hind
  filter_upwards [h] with x hx
  rw [hx, integral_spin_zero m]; rfl

private lemma condExp_spin_of_le {m k : ℤ} (hmk : m ≤ k) :
    bernMeas[fun x : BernSpace => spin x m | bernSigma k] = fun x => spin x m :=
  condExp_of_stronglyMeasurable (bernSigma_le k)
    ((spin_stronglyMeasurable_coord m).mono (le_iSup₂_of_le m hmk le_rfl))
    (memLp_integrable_of_top (spin_memLp_top m))

private lemma symModulus_spin_eq_zero {m : ℤ} {M : ℕ} (hM : m.natAbs < M) :
    symModulus bernFiltration ⊤ (fun x => spin x m) M = 0 := by
  unfold symModulus
  have hm1 : m ≤ (M : ℤ) := by omega
  have hm2 : -(M : ℤ) < m := by omega
  have h1 : bernMeas[fun x : BernSpace => spin x m | bernFiltration.sigma (M : ℤ)] =
      fun x => spin x m := condExp_spin_of_le hm1
  have h2 : (bernMeas[fun x : BernSpace => spin x m | bernFiltration.sigma (-(M : ℤ))] -
      bernMeas[fun x : BernSpace => spin x m | bernFiltration.tailSigma]) =ᵐ[bernMeas] 0 := by
    filter_upwards [condExp_spin_of_lt hm2, condExp_spin_tail m] with x hx1 hx2
    change bernMeas[fun x => spin x m | bernSigma (-(M : ℤ))] x -
      bernMeas[fun x => spin x m | bernFiltration.tailSigma] x = 0
    rw [hx1, hx2]; simp
  rw [h1, sub_self, eLpNorm_zero, eLpNorm_congr_ae h2, eLpNorm_zero]
  simp

private lemma inLogDini_spin (m : ℤ) :
    InLogDini bernFiltration ⊤ (fun x => spin x m) := by
  refine ⟨spin_memLp_top m, ?_⟩
  refine summable_of_ne_finset_zero (s := Finset.range (m.natAbs + 1)) fun L hL => ?_
  have hL' : m.natAbs < 2 ^ L := by
    simp only [Finset.mem_range, not_lt] at hL
    exact lt_of_lt_of_le (by omega : m.natAbs < L) Nat.lt_two_pow_self.le
  rw [symModulus_spin_eq_zero hL', mul_zero]

private lemma inLogDini_one_add_spin (m : ℤ) :
    InLogDini bernFiltration ⊤ (fun x => (1 : ℂ) + spin x m) := by
  have hmem1 : MemLp (fun _ : BernSpace => (1 : ℂ)) ⊤ bernMeas := memLp_top_const 1
  have hmemS : MemLp (fun x : BernSpace => spin x m) ⊤ bernMeas := spin_memLp_top m
  refine ⟨hmem1.add hmemS, ?_⟩
  refine summable_of_ne_finset_zero (s := Finset.range (m.natAbs + 1)) fun L hL => ?_
  have hL' : m.natAbs < 2 ^ L := by
    simp only [Finset.mem_range, not_lt] at hL
    exact lt_of_lt_of_le (by omega : m.natAbs < L) Nat.lt_two_pow_self.le
  set M : ℕ := 2 ^ L
  have hint1 : Integrable (fun _ : BernSpace => (1 : ℂ)) bernMeas := integrable_const 1
  have hintS : Integrable (fun x : BernSpace => spin x m) bernMeas := memLp_integrable_of_top hmemS
  have hadd_pos := condExp_add hint1 hintS (bernFiltration.sigma (M : ℤ))
  have hadd_neg := condExp_add hint1 hintS (bernFiltration.sigma (-(M : ℤ)))
  have hadd_tail := condExp_add hint1 hintS bernFiltration.tailSigma
  have hm1 : m ≤ (M : ℤ) := by omega
  have hm2 : -(M : ℤ) < m := by omega
  have hdiff1 : ((fun x : BernSpace => (1 : ℂ) + spin x m) -
      bernMeas[fun x : BernSpace => (1 : ℂ) + spin x m | bernFiltration.sigma (M : ℤ)]) =ᵐ[bernMeas] 0 := by
    filter_upwards [hadd_pos] with x hx
    change (1 + spin x m) -
      bernMeas[((fun _ : BernSpace => (1 : ℂ)) + (fun x => spin x m)) | bernFiltration.sigma (M : ℤ)] x = 0
    rw [hx]
    change (1 + spin x m) - (bernMeas[fun _ => (1 : ℂ) | bernSigma (M : ℤ)] x +
      bernMeas[fun x => spin x m | bernSigma (M : ℤ)] x) = 0
    rw [condExp_const (bernSigma_le _) (1 : ℂ), condExp_spin_of_le hm1]
    ring
  have hdiff2 : (bernMeas[fun x : BernSpace => (1 : ℂ) + spin x m | bernFiltration.sigma (-(M : ℤ))] -
      bernMeas[fun x : BernSpace => (1 : ℂ) + spin x m | bernFiltration.tailSigma]) =ᵐ[bernMeas] 0 := by
    filter_upwards [hadd_neg, hadd_tail, condExp_spin_of_lt hm2, condExp_spin_tail m]
      with x hx1 hx2 hs1 hs2
    change bernMeas[((fun _ : BernSpace => (1 : ℂ)) + (fun x => spin x m)) | bernFiltration.sigma (-(M : ℤ))] x -
      bernMeas[((fun _ : BernSpace => (1 : ℂ)) + (fun x => spin x m)) | bernFiltration.tailSigma] x = 0
    rw [hx1, hx2]
    change (bernMeas[fun _ => (1 : ℂ) | bernSigma (-(M : ℤ))] x +
        bernMeas[fun x => spin x m | bernSigma (-(M : ℤ))] x) -
      (bernMeas[fun _ => (1 : ℂ) | bernFiltration.tailSigma] x +
        bernMeas[fun x => spin x m | bernFiltration.tailSigma] x) = 0
    rw [condExp_const (bernSigma_le _) (1 : ℂ),
      condExp_const bernFiltration.tailSigma_le_ambient (1 : ℂ), hs1, hs2]
    simp
  unfold symModulus
  rw [eLpNorm_congr_ae hdiff1, eLpNorm_congr_ae hdiff2, eLpNorm_zero]
  simp

/-! ### Elementary L² + Borel–Cantelli Divergence for `∑ 1/n + 2 ∑ spin_n / n` -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset s fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    simp_rw [Finset.sum_cons]
    rw [integral_add ha hs, ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))]

private lemma integral_spinR_mul_eq_zero {n m : ℤ} (hnm : n ≠ m) :
    ∫ x, spinR x n * spinR x m ∂bernMeas = 0 := by
  have hind : IndepFun (fun x : BernSpace => spinR x n) (fun x : BernSpace => spinR x m) bernMeas := by
    have hi := iIndepFun_infinitePi (P := fun _ : ℤ => bernBase)
      (X := fun _ (b : Bool) => if b then (1 : ℝ) else -1) (fun _ => measurable_of_finite _)
    exact hi.indepFun hnm
  have hint_zero : ∀ k : ℤ, ∫ x, spinR x k ∂bernMeas = 0 := by
    intro k
    unfold bernMeas
    let φ : Bool → ℝ := fun b => if b then 1 else -1
    change ∫ x, φ (x k) ∂Measure.infinitePi (fun _ : ℤ => bernBase) = 0
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite φ).aestronglyMeasurable,
      Measure.infinitePi_map_eval, integral_bernBase]
    simp [φ]
  rw [hind.integral_fun_mul_eq_mul_integral (spinR_measurable n).aestronglyMeasurable
    (spinR_measurable m).aestronglyMeasurable, hint_zero n, zero_mul]

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    cases N with
    | zero =>
      have h1 : Finset.Icc (1 : ℕ) 1 = {1} := by ext x; simp
      rw [h1]; norm_num
    | succ M =>
      suffices h : ∑ n ∈ Finset.Icc (1 : ℕ) (M + 2), (1 : ℝ) / ((n : ℝ) ^ 2) ≤
          2 - 1 / ((M : ℝ) + 2) by
        have hpos : (0 : ℝ) ≤ 1 / ((M : ℝ) + 2) := by positivity
        linarith
      induction M with
      | zero =>
        have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by ext x; simp; omega
        rw [h12]; norm_num
      | succ K ihK =>
        have hset2 : Finset.Icc (1 : ℕ) (K + 3) = insert (K + 3) (Finset.Icc (1 : ℕ) (K + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : K + 3 ∉ Finset.Icc (1 : ℕ) (K + 2) := by simp
        rw [hset2, Finset.sum_insert hnot2]
        have hterm : (1 : ℝ) / (((K + 3 : ℕ) : ℝ) ^ 2) ≤
            1 / ((K : ℝ) + 2) - 1 / ((K : ℝ) + 3) := by
          have hk2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
          have hk3 : (0 : ℝ) < (K : ℝ) + 3 := by positivity
          have hcast : ((K + 3 : ℕ) : ℝ) = (K : ℝ) + 3 := by push_cast; ring
          rw [hcast, div_sub_div _ _ hk2.ne' hk3.ne', one_mul, mul_one]
          have hsub : ((K : ℝ) + 3) - ((K : ℝ) + 2) = 1 := by ring
          rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hcast2 : ((K + 1 : ℕ) : ℝ) + 2 = (K : ℝ) + 3 := by push_cast; ring
        rw [hcast2]
        linarith

private def spinPartial (R : ℕ) (x : BernSpace) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) R, spinR x (n : ℤ) / (n : ℝ)

private lemma spinPartial_measurable (R : ℕ) : Measurable (spinPartial R) := by
  unfold spinPartial
  refine Finset.measurable_sum _ fun n _ => ?_
  exact (spinR_measurable (n : ℤ)).div_const _

private lemma spinPartial_integrable_sq (R : ℕ) :
    Integrable (fun x => (spinPartial R x) ^ 2) bernMeas := by
  refine Integrable.of_bound (spinPartial_measurable R |>.pow_const 2).aestronglyMeasurable
    (((R : ℝ) + 1) ^ 2) (ae_of_all _ fun x => ?_)
  have hb : |spinPartial R x| ≤ (R : ℝ) + 1 := by
    unfold spinPartial
    calc |∑ n ∈ Finset.Icc (1 : ℕ) R, spinR x (n : ℤ) / (n : ℝ)|
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) R, |spinR x (n : ℤ) / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          rw [abs_div, abs_spinR, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
          exact div_le_one_of_le₀ hn1 (by positivity)
      _ ≤ (R : ℝ) + 1 := by simp [Nat.card_Icc]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg (spinPartial R x)]

private lemma integral_spinPartial_sq_le_two (R : ℕ) :
    ∫ x, (spinPartial R x) ^ 2 ∂bernMeas ≤ 2 := by
  have hexp : (fun x : BernSpace => (spinPartial R x) ^ 2) =
      fun x => ∑ n ∈ Finset.Icc (1 : ℕ) R, ∑ m ∈ Finset.Icc (1 : ℕ) R,
        (spinR x (n : ℤ) * spinR x (m : ℤ)) / ((n : ℝ) * (m : ℝ)) := by
    ext x
    unfold spinPartial
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hint_term : ∀ n m : ℕ,
      Integrable (fun x : BernSpace => (spinR x (n : ℤ) * spinR x (m : ℤ)) / ((n : ℝ) * (m : ℝ))) bernMeas := by
    intro n m
    refine Integrable.of_bound
      (((spinR_measurable (n : ℤ)).mul (spinR_measurable (m : ℤ))).div_const _).aestronglyMeasurable
      (1 / |(n : ℝ) * (m : ℝ)|) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_spinR, abs_spinR, mul_one]
  rw [hexp, integral_sum_finset _ (fun n _ => integrable_sum_finset _ (fun m _ => hint_term n m))]
  have hdiag : ∀ n ∈ Finset.Icc (1 : ℕ) R,
      ∫ x, (∑ m ∈ Finset.Icc (1 : ℕ) R,
        (spinR x (n : ℤ) * spinR x (m : ℤ)) / ((n : ℝ) * (m : ℝ))) ∂bernMeas =
      (1 : ℝ) / ((n : ℝ) ^ 2) := by
    intro n hn
    rw [integral_sum_finset _ (fun m _ => hint_term n m)]
    rw [Finset.sum_eq_single n]
    · have hsq : (fun x : BernSpace => (spinR x (n : ℤ) * spinR x (n : ℤ)) / ((n : ℝ) * (n : ℝ))) =
          fun _ => (1 : ℝ) / ((n : ℝ) ^ 2) := by
        ext x; rw [spinR_sq, sq]
      rw [hsq, integral_const]; simp
    · intro m _ hmn
      have hne : (n : ℤ) ≠ (m : ℤ) := by omega
      have hdiv : (fun x : BernSpace => (spinR x (n : ℤ) * spinR x (m : ℤ)) / ((n : ℝ) * (m : ℝ))) =
          fun x => (spinR x (n : ℤ) * spinR x (m : ℤ)) * (1 / ((n : ℝ) * (m : ℝ))) := by
        ext x; ring
      rw [hdiv, integral_mul_const, integral_spinR_mul_eq_zero hne, zero_mul]
    · intro hnot; exact absurd hn hnot
  rw [Finset.sum_congr rfl hdiag]
  exact sum_inv_sq_le_two R

private lemma harmonic_dyadic_lower (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set A : Finset ℕ := Finset.Icc (1 : ℕ) (2 ^ k)
    set B : Finset ℕ := Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) = A ∪ B := by
      ext x; simp only [A, B, Finset.mem_Icc, Finset.mem_union]
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A, B, Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 / 2 : ℝ) ≤ ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
      calc (1 / 2 : ℝ)
        _ = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _n ∈ B, ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc]
            have hcard : 2 ^ (k + 1) + 1 - (2 ^ k + 1) = 2 ^ k := by rw [pow_succ]; omega
            rw [hcard, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_mem := Finset.mem_Icc.mp hn
            have hn_le : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn_mem.2
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              have h1 := hn_mem.1
              exact_mod_cast (by omega : 0 < n)
            exact one_div_le_one_div_of_le hn_pos hn_le
    have hcast : ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 / 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma spinPartial_dyadic_osc {k R : ℕ} (h1 : 2 ^ k ≤ R) (h2 : R < 2 ^ (k + 1))
    (x : BernSpace) :
    |spinPartial R x - spinPartial (2 ^ k) x| ≤ 1 := by
  have hsplit : Finset.Icc (1 : ℕ) R =
      Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) R := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1) R) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hdiff : spinPartial R x - spinPartial (2 ^ k) x =
      ∑ n ∈ Finset.Icc (2 ^ k + 1) R, spinR x (n : ℤ) / (n : ℝ) := by
    unfold spinPartial
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff]
  set C : Finset ℕ := Finset.Icc (2 ^ k + 1) R
  calc |∑ n ∈ C, spinR x (n : ℤ) / (n : ℝ)|
    _ ≤ ∑ n ∈ C, |spinR x (n : ℤ) / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ C, ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_ge : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (by omega : 2 ^ k ≤ n)
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        rw [abs_div, abs_spinR, abs_of_pos (lt_of_lt_of_le h2k_pos hn_ge)]
        exact one_div_le_one_div_of_le h2k_pos hn_ge
    _ ≤ 1 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((R + 1 - (2 ^ k + 1) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
          exact_mod_cast (by rw [pow_succ] at h2; omega : R + 1 - (2 ^ k + 1) ≤ 2 ^ k)
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (by field_simp; rfl)

private lemma ae_tendsto_harmonic_add_two_spinPartial :
    ∀ᵐ x ∂bernMeas,
      Tendsto (fun R : ℕ =>
        (∑ n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) / (n : ℝ)) + 2 * spinPartial R x)
        atTop atTop := by
  let bad : ℕ → Set BernSpace := fun k => { x : BernSpace | ((k : ℝ) / 8) ≤ |spinPartial (2 ^ k) x| }
  have hbound_bad : ∀ k : ℕ, 1 ≤ k → bernMeas (bad k) ≤ ENNReal.ofReal (128 / ((k : ℝ) ^ 2)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) / 8 := by positivity
    have hsub : bad k ⊆ { x : BernSpace |
        ENNReal.ofReal (((k : ℝ) / 8) ^ 2) ≤ ENNReal.ofReal ((spinPartial (2 ^ k) x) ^ 2) } := by
      intro x hx
      simp only [bad, mem_ofPred_eq] at hx ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (spinPartial (2 ^ k) x)]
      nlinarith
    calc bernMeas (bad k)
      _ ≤ bernMeas { x : BernSpace |
            ENNReal.ofReal (((k : ℝ) / 8) ^ 2) ≤ ENNReal.ofReal ((spinPartial (2 ^ k) x) ^ 2) } :=
          measure_mono hsub
      _ ≤ (∫⁻ x, ENNReal.ofReal ((spinPartial (2 ^ k) x) ^ 2) ∂bernMeas) /
            ENNReal.ofReal (((k : ℝ) / 8) ^ 2) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hk_pos)).ne')
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact mul_meas_ge_le_lintegral₀
            ((spinPartial_measurable (2 ^ k)).pow_const 2).ennreal_ofReal.aemeasurable _
      _ ≤ ENNReal.ofReal 2 / ENNReal.ofReal (((k : ℝ) / 8) ^ 2) := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal (spinPartial_integrable_sq (2 ^ k))
            (ae_of_all _ fun x => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (integral_spinPartial_sq_le_two (2 ^ k))
      _ = ENNReal.ofReal (128 / ((k : ℝ) ^ 2)) := by
          rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hk_pos)]
          congr 1; field_simp; ring
  let boundR : ℕ → ℝ := fun k => (if k = 0 then (1 : ℝ) else 0) + 128 * (((k : ℝ) ^ 2)⁻¹)
  have hboundR_nonneg : ∀ k : ℕ, 0 ≤ boundR k := by
    intro k; unfold boundR; split_ifs <;> positivity
  have hboundR_summable : Summable boundR := by
    refine (summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)).add
      ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 128)
    simp only [Finset.mem_singleton] at hk
    simp [hk]
  have hle_boundR : ∀ k : ℕ, bernMeas (bad k) ≤ ENNReal.ofReal (boundR k) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simpa [boundR] using (prob_le_one : bernMeas (bad 0) ≤ 1)
    · refine (hbound_bad k (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      simp [boundR, hk0, div_eq_mul_inv]
  have hsum_ne_top : (∑' k : ℕ, bernMeas (bad k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ne_of_lt (lt_of_eq_of_lt
      (ENNReal.ofReal_tsum_of_nonneg hboundR_nonneg hboundR_summable).symm ENNReal.ofReal_lt_top)) ?_
    exact tsum_le_tsum hle_boundR
  have hbc : bernMeas (Filter.limsup bad atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae_not_limsup : ∀ᵐ x ∂bernMeas, x ∉ Filter.limsup bad atTop := by
    rw [ae_iff]; simpa using hbc
  filter_upwards [hae_not_limsup] with x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
  simp only [iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] at hx
  obtain ⟨K0, hK0'⟩ := hx
  have hK0 : ∀ k : ℕ, K0 ≤ k → |spinPartial (2 ^ k) x| < (k : ℝ) / 8 := by
    intro k hk
    have hnot : x ∉ bad k := fun hmem => hK0' k hk hmem
    simp only [bad, mem_ofPred_eq, not_le] at hnot
    exact hnot
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨K1, hK1_gt⟩ := exists_nat_gt (max (K0 : ℝ) (4 * (B + 2)))
  have hK0_le : K0 ≤ K1 := by
    have : (K0 : ℝ) < (K1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK1_gt
    exact_mod_cast this.le
  have hB_le : B ≤ (K1 : ℝ) / 4 - 2 := by
    have : 4 * (B + 2) < (K1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK1_gt
    linarith
  refine ⟨2 ^ K1, fun R hR => ?_⟩
  have hR_ne : R ≠ 0 := by
    have : 1 ≤ 2 ^ K1 := Nat.one_le_two_pow
    omega
  set k := Nat.log 2 R
  have hk_low : 2 ^ k ≤ R := Nat.pow_log_le_self 2 hR_ne
  have hk_high : R < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two R
  have hK1_le_k : K1 ≤ k := by
    have hpow_lt : 2 ^ K1 < 2 ^ (k + 1) := lt_of_le_of_lt hR hk_high
    have hlt := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt
    omega
  have hspin_k : |spinPartial (2 ^ k) x| < (k : ℝ) / 8 := hK0 k (hK0_le.trans hK1_le_k)
  have hosc : |spinPartial R x - spinPartial (2 ^ k) x| ≤ 1 :=
    spinPartial_dyadic_osc hk_low hk_high x
  have hspin_R : -((k : ℝ) / 8 + 1) ≤ spinPartial R x := by
    have h1 := neg_le_of_abs_le hspin_k.le
    have h2 := neg_le_of_abs_le hosc
    linarith
  have hharm_R : (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) / (n : ℝ) := by
    refine (harmonic_dyadic_lower k).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk_low)
      (fun n _ _ => by positivity)
  have hK1_cast : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK1_le_k
  linarith

/-! ### Part (b): Pairwise Non-Constant Polynomial Differences -/

/-- **Theorem 1.6(b):** Necessity of pairwise non-constant polynomial differences on the
two-sided Bernoulli shift `({±1}^ℤ, Unif^{⊗ℤ}, T)` for every constant shift `b ∈ ℤ`. -/
theorem theorem_1_6_b (b : ℤ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (_ : MeasurePreserving T μ μ) (F : CovariantFiltration μ T),
      F.IsKSystem ∧
      let P : Fin 2 → Polynomial ℚ := ![Polynomial.X, Polynomial.X + Polynomial.C (b : ℚ)]
      let K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
      (∃ f : Fin 2 → X → ℂ,
        (∀ j, InLogDini F ⊤ (f j)) ∧
        (∀ j, μ[f j | F.tailSigma] =ᵐ[μ] 0) ∧
        (∀ᵐ x ∂μ, Tendsto (fun R => (HPlus F P K f R x).re) atTop atTop)) ∧
      (∃ g : Fin 2 → X → ℂ,
        (∀ j, InLogDini F ⊤ (g j)) ∧
        (∀ j, μ[g j | F.tailSigma] =ᵐ[μ] (fun _ => (1 : ℂ))) ∧
        (∀ᵐ x ∂μ, Tendsto (fun R => (HPlus F P K g R x).re) atTop atTop)) := by
  refine ⟨BernSpace, inferInstance, bernMeas, inferInstance, bernShift, bernShift_mp,
    bernFiltration, bernFiltration_isKSystem, ?_⟩
  dsimp only
  set P : Fin 2 → Polynomial ℚ := ![Polynomial.X, Polynomial.X + Polynomial.C (b : ℚ)]
  set K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
  have hspin_iter : ∀ (z m : ℤ) (x : BernSpace),
      spin (iterEquiv bernShift z x) m = spin x (m + z) := by
    intro z m x
    simp only [spin, iterEquiv_bernShift]
  refine ⟨?_, ?_⟩
  · let f : Fin 2 → BernSpace → ℂ := ![fun x => spin x 0, fun x => spin x (-b)]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact inLogDini_spin 0
      · exact inLogDini_spin (-b)
    · intro j; fin_cases j
      · exact condExp_spin_tail 0
      · exact condExp_spin_tail (-b)
    · have hae_tail0 : ∀ᵐ x ∂bernMeas, ∀ n : ℕ,
          (bernMeas[f 0 | bernFiltration.tailSigma])
            (iterEquiv bernShift (evalInt (P 0) (n : ℤ)) x) = 0 := by
        rw [ae_all_iff]
        intro n
        exact (iterEquiv_mp bernShift_mp (evalInt (P 0) (n : ℤ))).quasiMeasurePreserving.ae_eq_comp
          (condExp_spin_tail 0)
      filter_upwards [hae_tail0] with x hx0
      refine tendsto_harmonic_Icc.congr fun R => ?_
      symm
      unfold HPlus HPlusMod
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hne : (n : ℤ) ≠ 0 := by omega
      have hephase : ePhase ((0 : Polynomial ℝ).eval (n : ℝ)) = 1 := by simp [ePhase_zero]
      have hdelta : deltaTerm bernFiltration P f (n : ℤ) x = 1 := by
        unfold deltaTerm
        rw [Fin.prod_univ_two, Fin.prod_univ_two, hx0 n, zero_mul, sub_zero]
        change spin (iterEquiv bernShift (evalInt Polynomial.X (n : ℤ)) x) 0 *
          spin (iterEquiv bernShift (evalInt (Polynomial.X + Polynomial.C (b : ℚ)) (n : ℤ)) x) (-b) = 1
        rw [evalInt_X, evalInt_X_add_C, hspin_iter, hspin_iter]
        have e1 : 0 + (n : ℤ) = (n : ℤ) := by ring
        have e2 : -b + ((n : ℤ) + b) = (n : ℤ) := by ring
        rw [e1, e2, spin_sq]
      rw [hephase, hdelta, mul_one, mul_one]
      simp only [K, hne, ↓reduceIte]
      have hcast : ((1 : ℂ) / ((n : ℤ) : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
  · let g : Fin 2 → BernSpace → ℂ :=
      ![fun x => (1 : ℂ) + spin x 0, fun x => (1 : ℂ) + spin x (-b)]
    have hg_tail : ∀ j : Fin 2,
        bernMeas[g j | bernFiltration.tailSigma] =ᵐ[bernMeas] (fun _ => (1 : ℂ)) := by
      have htail_m : ∀ m : ℤ,
          bernMeas[fun x : BernSpace => (1 : ℂ) + spin x m | bernFiltration.tailSigma] =ᵐ[bernMeas]
          (fun _ => (1 : ℂ)) := by
        intro m
        have hadd := condExp_add (integrable_const (1 : ℂ))
          (memLp_integrable_of_top (spin_memLp_top m)) bernFiltration.tailSigma
        filter_upwards [hadd, condExp_spin_tail m] with x hx hs
        change bernMeas[((fun _ : BernSpace => (1 : ℂ)) + (fun x => spin x m)) | bernFiltration.tailSigma] x = 1
        rw [hx]
        change bernMeas[fun _ => (1 : ℂ) | bernFiltration.tailSigma] x +
          bernMeas[fun x => spin x m | bernFiltration.tailSigma] x = 1
        rw [condExp_const bernFiltration.tailSigma_le_ambient (1 : ℂ), hs]
        simp
      intro j; fin_cases j
      · exact htail_m 0
      · exact htail_m (-b)
    refine ⟨g, ?_, hg_tail, ?_⟩
    · intro j; fin_cases j
      · exact inLogDini_one_add_spin 0
      · exact inLogDini_one_add_spin (-b)
    · have hae_tail0 : ∀ᵐ x ∂bernMeas, ∀ n : ℕ,
          (bernMeas[g 0 | bernFiltration.tailSigma])
            (iterEquiv bernShift (evalInt (P 0) (n : ℤ)) x) = 1 := by
        rw [ae_all_iff]
        intro n
        exact (iterEquiv_mp bernShift_mp (evalInt (P 0) (n : ℤ))).quasiMeasurePreserving.ae_eq_comp
          (hg_tail 0)
      have hae_tail1 : ∀ᵐ x ∂bernMeas, ∀ n : ℕ,
          (bernMeas[g 1 | bernFiltration.tailSigma])
            (iterEquiv bernShift (evalInt (P 1) (n : ℤ)) x) = 1 := by
        rw [ae_all_iff]
        intro n
        exact (iterEquiv_mp bernShift_mp (evalInt (P 1) (n : ℤ))).quasiMeasurePreserving.ae_eq_comp
          (hg_tail 1)
      filter_upwards [ae_tendsto_harmonic_add_two_spinPartial, hae_tail0, hae_tail1]
        with x hxt hx0 hx1
      refine hxt.congr fun R => ?_
      symm
      unfold HPlus HPlusMod
      rw [Complex.re_sum]
      have hterm : ∀ n ∈ Finset.Icc (1 : ℕ) R,
          (K (n : ℤ) * ePhase ((0 : Polynomial ℝ).eval (n : ℝ)) *
            deltaTerm bernFiltration P g (n : ℤ) x).re =
          (1 : ℝ) / (n : ℝ) + 2 * (spinR x (n : ℤ) / (n : ℝ)) := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hne : (n : ℤ) ≠ 0 := by omega
        have hephase : ePhase ((0 : Polynomial ℝ).eval (n : ℝ)) = 1 := by simp [ePhase_zero]
        have hdelta : deltaTerm bernFiltration P g (n : ℤ) x =
            (((1 : ℝ) + 2 * spinR x (n : ℤ) : ℝ) : ℂ) := by
          unfold deltaTerm
          rw [Fin.prod_univ_two, Fin.prod_univ_two, hx0 n, hx1 n, mul_one]
          change ((1 : ℂ) + spin (iterEquiv bernShift (evalInt Polynomial.X (n : ℤ)) x) 0) *
            ((1 : ℂ) + spin (iterEquiv bernShift (evalInt (Polynomial.X + Polynomial.C (b : ℚ)) (n : ℤ)) x) (-b)) -
            1 = _
          rw [evalInt_X, evalInt_X_add_C, hspin_iter, hspin_iter]
          have e1 : 0 + (n : ℤ) = (n : ℤ) := by ring
          have e2 : -b + ((n : ℤ) + b) = (n : ℤ) := by ring
          rw [e1, e2]
          calc ((1 : ℂ) + spin x (n : ℤ)) * ((1 : ℂ) + spin x (n : ℤ)) - 1
            _ = (spin x (n : ℤ) * spin x (n : ℤ)) + 2 * spin x (n : ℤ) := by ring
            _ = 1 + 2 * (spinR x (n : ℤ) : ℂ) := by rw [spin_sq, spin_eq_ofReal]
            _ = (((1 : ℝ) + 2 * spinR x (n : ℤ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hephase, mul_one, hdelta]
        simp only [K, hne, ↓reduceIte]
        have hcast : ((1 : ℂ) / ((n : ℤ) : ℂ)) * (((1 : ℝ) + 2 * spinR x (n : ℤ) : ℝ) : ℂ) =
            ((((1 : ℝ) / (n : ℝ)) * (1 + 2 * spinR x (n : ℤ)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.ofReal_re]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

/-! ### Part (c): Tail Subtraction on Bernoulli Shift × Rotation -/

private lemma comap_sup_of_leftInverse {X : Type*} (A B : MeasurableSpace X)
    (f finv : X → X) (h1 : finv ∘ f = id) (h2 : f ∘ finv = id) :
    (A ⊔ B).comap f = A.comap f ⊔ B.comap f := by
  refine le_antisymm ?_ (sup_le (MeasurableSpace.comap_mono le_sup_left)
    (MeasurableSpace.comap_mono le_sup_right))
  have hA : A ≤ (A.comap f ⊔ B.comap f).comap finv := by
    have heq : A = (A.comap f).comap finv := by
      rw [MeasurableSpace.comap_comp, h2, MeasurableSpace.comap_id]
    exact heq.le.trans (MeasurableSpace.comap_mono le_sup_left)
  have hB : B ≤ (A.comap f ⊔ B.comap f).comap finv := by
    have heq : B = (B.comap f).comap finv := by
      rw [MeasurableSpace.comap_comp, h2, MeasurableSpace.comap_id]
    exact heq.le.trans (MeasurableSpace.comap_mono le_sup_right)
  have hAB := MeasurableSpace.comap_mono (g := f) (sup_le hA hB)
  rwa [MeasurableSpace.comap_comp, h1, MeasurableSpace.comap_id] at hAB

/-- **Theorem 1.6(c):** Necessity of tail subtraction on a Bernoulli shift crossed with an
irrational rotation on `𝕋 = ℝ / ℤ`. -/
theorem theorem_1_6_c :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (_ : MeasurePreserving T μ μ) (F : CovariantFiltration μ T)
      (f : Fin 2 → X → ℂ),
      let P : Fin 2 → Polynomial ℚ := ![Polynomial.X, 2 * Polynomial.X]
      let K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
      ¬ F.IsKSystem ∧
      (∀ j, ∫ x, f j x ∂μ = 0) ∧
      (∀ j, InLogDini F ⊤ (f j)) ∧
      (∀ j, StronglyMeasurable[F.tailSigma] (f j)) ∧
      (∀ x : X, Tendsto (fun R : ℕ =>
        ‖∑ n ∈ Finset.Icc (1 : ℕ) R,
          K (n : ℤ) * ∏ j : Fin 2, f j (iterEquiv T (evalInt (P j) (n : ℤ)) x)‖)
        atTop atTop) ∧
      (∀ R : ℕ, HPlus F P K f R =ᵐ[μ] 0) := by
  let hT1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let Circle1 := AddCircle (1 : ℝ)
  let μC : Measure Circle1 := @AddCircle.haarAddCircle (1 : ℝ) hT1
  let X := BernSpace × Circle1
  let μ : Measure X := bernMeas.prod μC
  let αrot : Circle1 := ((Real.sqrt 2 : ℝ) : Circle1)
  let Trot : Circle1 ≃ᵐ Circle1 :=
    { toEquiv := Equiv.addRight αrot
      measurable_toFun := measurable_add_const αrot
      measurable_invFun := measurable_sub_const αrot }
  have hTrot_mp : MeasurePreserving Trot μC μC := measurePreserving_add_right μC αrot
  let T : X ≃ᵐ X := bernShift.prodCongr Trot
  have hT_mp : MeasurePreserving T μ μ := bernShift_mp.prod hTrot_mp
  let mC : MeasurableSpace Circle1 := inferInstance
  let sigX : ℤ → MeasurableSpace X :=
    fun m => (bernSigma m).comap Prod.fst ⊔ mC.comap Prod.snd
  have hsig_le : ∀ m : ℤ, sigX m ≤ (inferInstance : MeasurableSpace X) := by
    intro m
    exact sup_le ((MeasurableSpace.comap_mono (bernSigma_le m)).trans measurable_fst.comap_le)
      measurable_snd.comap_le
  have hsig_mono : Monotone sigX :=
    fun _ _ hm => sup_le_sup_right (MeasurableSpace.comap_mono (bernSigma_mono hm)) _
  have hsig_cov : ∀ m : ℤ, (sigX m).comap T = sigX (m + 1) := by
    intro m
    change ((bernSigma m).comap Prod.fst ⊔ mC.comap Prod.snd).comap T =
      (bernSigma (m + 1)).comap Prod.fst ⊔ mC.comap Prod.snd
    rw [comap_sup_of_leftInverse ((bernSigma m).comap Prod.fst) (mC.comap Prod.snd)
      (T : X → X) (T.symm : X → X) (funext T.symm_apply_apply) (funext T.apply_symm_apply)]
    congr 1
    · rw [MeasurableSpace.comap_comp]
      have hc : (Prod.fst ∘ (T : X → X)) = (bernShift ∘ Prod.fst) := rfl
      rw [hc, ← MeasurableSpace.comap_comp, bernSigma_comap_shift]
    · rw [MeasurableSpace.comap_comp]
      have hc : (Prod.snd ∘ (T : X → X)) = (Trot ∘ Prod.snd) := rfl
      rw [hc, ← MeasurableSpace.comap_comp]
      have hTrot_comap : mC.comap Trot = mC := by
        refine le_antisymm Trot.measurable.comap_le ?_
        have h1 : mC = (mC.comap Trot.symm).comap Trot := by
          rw [MeasurableSpace.comap_comp]
          have hc2 : (Trot.symm ∘ Trot) = id := funext Trot.symm_apply_apply
          rw [hc2, MeasurableSpace.comap_id]
        exact h1.le.trans (MeasurableSpace.comap_mono Trot.symm.measurable.comap_le)
      rw [hTrot_comap]
  have hsig_iSup : (⨆ m : ℤ, sigX m) = (inferInstance : MeasurableSpace X) := by
    refine le_antisymm (iSup_le hsig_le) ?_
    change (inferInstance : MeasurableSpace BernSpace).comap Prod.fst ⊔ mC.comap Prod.snd ≤ _
    refine sup_le ?_ (le_iSup_of_le 0 le_sup_right)
    rw [← bernSigma_iSup, MeasurableSpace.comap_iSup]
    exact iSup_le fun m => le_iSup_of_le m le_sup_left
  let F : CovariantFiltration μ T :=
    { sigma := sigX
      le_ambient := hsig_le
      mono := hsig_mono
      covariant := fun m => aeEqSigma_of_eq μ (hsig_cov m)
      generates := aeEqSigma_of_eq μ hsig_iSup }
  let f : Fin 2 → X → ℂ :=
    ![fun p => @AddCircle.fourier (1 : ℝ) 2 p.2,
      fun p => @AddCircle.fourier (1 : ℝ) (-1) p.2]
  have hf_tail : ∀ j : Fin 2, StronglyMeasurable[F.tailSigma] (f j) := by
    have hle : mC.comap Prod.snd ≤ F.tailSigma := le_iInf fun m => le_sup_right
    have hsnd : Measurable[mC.comap Prod.snd] (Prod.snd : X → Circle1) :=
      _root_.comap_measurable (Prod.snd : X → Circle1)
    intro j; fin_cases j
    · exact ((@AddCircle.fourier (1 : ℝ) 2).continuous.stronglyMeasurable.comp_measurable hsnd).mono hle
    · exact ((@AddCircle.fourier (1 : ℝ) (-1)).continuous.stronglyMeasurable.comp_measurable hsnd).mono hle
  have hf_memLp : ∀ j : Fin 2, MemLp (f j) ⊤ μ := by
    intro j
    refine memLp_top_of_bound
      ((hf_tail j).mono F.tailSigma_le_ambient).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    fin_cases j <;> exact (Circle.norm_coe _).le
  have hf_dini : ∀ j : Fin 2, InLogDini F ⊤ (f j) := by
    intro j
    refine ⟨hf_memLp j, ?_⟩
    have hint : Integrable (f j) μ := memLp_integrable_of_top (hf_memLp j)
    have hzero : (fun L : ℕ => ((L : ℝ) + 1) * symModulus F ⊤ (f j) (2 ^ L)) = 0 := by
      ext L
      unfold symModulus
      rw [condExp_of_stronglyMeasurable (F.le_ambient _)
            ((hf_tail j).mono (F.tailSigma_le _)) hint,
          condExp_of_stronglyMeasurable (F.le_ambient _)
            ((hf_tail j).mono (F.tailSigma_le _)) hint,
          condExp_of_stronglyMeasurable F.tailSigma_le_ambient (hf_tail j) hint,
          sub_self, eLpNorm_zero]
      simp
    rw [hzero]; exact summable_zero
  have hiter_snd : ∀ (z : ℤ) (p : X), (iterEquiv T z p).2 = p.2 + z • αrot := by
    have hnat : ∀ (m : ℕ) (p : X), (iterNatEquiv T m p).2 = p.2 + (m : ℤ) • αrot := by
      intro m
      induction m with
      | zero => intro p; simp [iterNatEquiv]
      | succ m ih =>
        intro p
        change (iterNatEquiv T m p).2 + αrot = _
        rw [ih p, add_assoc]
        have h1 := add_zsmul αrot (m : ℤ) (1 : ℤ)
        simpa using congrArg (p.2 + ·) h1.symm
    have hnat_symm : ∀ (m : ℕ) (p : X), (iterNatEquiv T.symm m p).2 = p.2 - (m : ℤ) • αrot := by
      intro m
      induction m with
      | zero => intro p; simp [iterNatEquiv]
      | succ m ih =>
        intro p
        change (iterNatEquiv T.symm m p).2 - αrot = _
        rw [ih p, sub_sub]
        have h1 := add_zsmul αrot (m : ℤ) (1 : ℤ)
        simpa using congrArg (p.2 - ·) h1.symm
    intro z p
    cases z with
    | ofNat m => exact hnat m p
    | negSucc m =>
      change (iterNatEquiv T.symm (m + 1) p).2 = _
      rw [hnat_symm (m + 1) p, sub_eq_add_neg]
      have hneg : (Int.negSucc m) = -((m + 1 : ℕ) : ℤ) := rfl
      rw [hneg, neg_zsmul]
  let rotEquiv : ℝ → (X ≃ᵐ X) := fun c =>
    (MeasurableEquiv.refl BernSpace).prodCongr
      { toEquiv := Equiv.addRight (c : Circle1)
        measurable_toFun := measurable_add_const (c : Circle1)
        measurable_invFun := measurable_sub_const (c : Circle1) }
  have hrot_shift : ∀ (c : ℝ), MeasurePreserving (rotEquiv c) μ μ := fun c =>
    (MeasurePreserving.id bernMeas).prod (measurePreserving_add_right μC (c : Circle1))
  have hfourier_add : ∀ (n : ℤ) (z : Circle1) (c : ℝ),
      (@AddCircle.fourier (1 : ℝ) n (z + (c : Circle1)) : ℂ) =
        (@AddCircle.fourier (1 : ℝ) n z : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (c : ℂ)) := by
    intro n z c
    rw [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      ← AddCircle.fourier_apply, ← AddCircle.fourier_apply]
    congr 1
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hf_mean_zero : ∀ j : Fin 2, ∫ p, f j p ∂μ = 0 := by
    intro j
    fin_cases j
    · have hmp := hrot_shift (1 / 4 : ℝ)
      have hneg : ∀ p : X, f 0 (rotEquiv (1 / 4 : ℝ) p) = -f 0 p := by
        intro p
        change (@AddCircle.fourier (1 : ℝ) 2 (p.2 + ((1 / 4 : ℝ) : Circle1)) : ℂ) =
          -(@AddCircle.fourier (1 : ℝ) 2 p.2 : ℂ)
        rw [hfourier_add 2 p.2 (1 / 4 : ℝ)]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) = -1 := by
          have : 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = Real.pi * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_pi_mul_I]
        rw [hexp]; ring
      have heq : ∫ p, f 0 p ∂μ = -(∫ p, f 0 p ∂μ) := by
        calc ∫ p, f 0 p ∂μ
            = ∫ p, f 0 (rotEquiv (1 / 4 : ℝ) p) ∂μ := (hmp.integral_comp' (f 0)).symm
          _ = ∫ p, (-f 0 p) ∂μ := by simp_rw [hneg]
          _ = -(∫ p, f 0 p ∂μ) := integral_neg _
      have h2 : (2 : ℂ) * (∫ p, f 0 p ∂μ) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have hmp := hrot_shift (1 / 2 : ℝ)
      have hneg : ∀ p : X, f 1 (rotEquiv (1 / 2 : ℝ) p) = -f 1 p := by
        intro p
        change (@AddCircle.fourier (1 : ℝ) (-1) (p.2 + ((1 / 2 : ℝ) : Circle1)) : ℂ) =
          -(@AddCircle.fourier (1 : ℝ) (-1) p.2 : ℂ)
        rw [hfourier_add (-1) p.2 (1 / 2 : ℝ)]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
          have : 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
            push_cast; ring
          rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hexp]; ring
      have heq : ∫ p, f 1 p ∂μ = -(∫ p, f 1 p ∂μ) := by
        calc ∫ p, f 1 p ∂μ
            = ∫ p, f 1 (rotEquiv (1 / 2 : ℝ) p) ∂μ := (hmp.integral_comp' (f 1)).symm
          _ = ∫ p, (-f 1 p) ∂μ := by simp_rw [hneg]
          _ = -(∫ p, f 1 p ∂μ) := integral_neg _
      have h2 : (2 : ℂ) * (∫ p, f 1 p ∂μ) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnot_K : ¬ F.IsKSystem := by
    intro hKsys
    let A : Set X := {p : X | 0 < (f 0 p).re}
    have hA_tail : MeasurableSet[F.tailSigma] A := by
      have hm : Measurable[F.tailSigma] (fun p : X => (f 0 p).re) :=
        Complex.continuous_re.measurable.comp (hf_tail 0).measurable
      exact measurableSet_lt measurable_const hm
    have hA_meas : MeasurableSet A := F.tailSigma_le_ambient A hA_tail
    let S1 : X → X := rotEquiv (1 / 8 : ℝ)
    let S2 : X → X := rotEquiv (1 / 4 : ℝ)
    let S3 : X → X := rotEquiv (3 / 8 : ℝ)
    have hfS2 : ∀ p : X, f 0 (S2 p) = -f 0 p := by
      intro p
      change (@AddCircle.fourier (1 : ℝ) 2 (p.2 + ((1 / 4 : ℝ) : Circle1)) : ℂ) =
        -(@AddCircle.fourier (1 : ℝ) 2 p.2 : ℂ)
      rw [hfourier_add 2 p.2 (1 / 4 : ℝ)]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) = -1 := by
        have : 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_pi_mul_I]
      rw [hexp]; ring
    have hfS1 : ∀ p : X, f 0 (S1 p) = Complex.I * f 0 p := by
      intro p
      change (@AddCircle.fourier (1 : ℝ) 2 (p.2 + ((1 / 8 : ℝ) : Circle1)) : ℂ) =
        Complex.I * (@AddCircle.fourier (1 : ℝ) 2 p.2 : ℂ)
      rw [hfourier_add 2 p.2 (1 / 8 : ℝ)]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 8 : ℝ) : ℂ)) = Complex.I := by
        have : 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 8 : ℝ) : ℂ) = (Real.pi / 2) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_pi_div_two_mul_I]
      rw [hexp, mul_comm]
    have hfS3 : ∀ p : X, f 0 (S3 p) = -Complex.I * f 0 p := by
      intro p
      change (@AddCircle.fourier (1 : ℝ) 2 (p.2 + ((3 / 8 : ℝ) : Circle1)) : ℂ) =
        -Complex.I * (@AddCircle.fourier (1 : ℝ) 2 p.2 : ℂ)
      rw [hfourier_add 2 p.2 (3 / 8 : ℝ)]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((3 / 8 : ℝ) : ℂ)) = -Complex.I := by
        have : 2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((3 / 8 : ℝ) : ℂ) =
            Real.pi * Complex.I + (Real.pi / 2) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
      rw [hexp, mul_comm]
    have hpre1 : μ (S1 ⁻¹' A) = μ A := (hrot_shift (1 / 8 : ℝ)).measure_preimage hA_meas.nullMeasurableSet
    have hpre2 : μ (S2 ⁻¹' A) = μ A := (hrot_shift (1 / 4 : ℝ)).measure_preimage hA_meas.nullMeasurableSet
    have hpre3 : μ (S3 ⁻¹' A) = μ A := (hrot_shift (3 / 8 : ℝ)).measure_preimage hA_meas.nullMeasurableSet
    rcases hKsys A hA_tail with h0 | h1
    · have hcov : Set.univ ⊆ A ∪ (S1 ⁻¹' A) ∪ (S2 ⁻¹' A) ∪ (S3 ⁻¹' A) := by
        intro p _
        have hnorm : ‖f 0 p‖ = 1 := Circle.norm_coe _
        have hne : f 0 p ≠ 0 := by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
        have hre_or_im : (f 0 p).re ≠ 0 ∨ (f 0 p).im ≠ 0 := by
          by_contra hboth
          push Not at hboth
          exact hne (Complex.ext hboth.1 hboth.2)
        rcases hre_or_im with hre | him
        · rcases lt_or_gt_of_ne hre with hlt | hgt
          · exact Or.inl (Or.inr (by show 0 < (f 0 (S2 p)).re; rw [hfS2, Complex.neg_re]; linarith))
          · exact Or.inl (Or.inl (Or.inl hgt))
        · rcases lt_or_gt_of_ne him with hlt | hgt
          · exact Or.inl (Or.inl (Or.inr (by show 0 < (f 0 (S1 p)).re; rw [hfS1, Complex.I_mul_re]; linarith)))
          · exact Or.inr (by show 0 < (f 0 (S3 p)).re; rw [hfS3, neg_mul, Complex.neg_re, Complex.I_mul_re]; linarith)
      have h1_le : (1 : ℝ≥0∞) ≤ μ A + μ (S1 ⁻¹' A) + μ (S2 ⁻¹' A) + μ (S3 ⁻¹' A) := by
        calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
          _ ≤ μ (A ∪ (S1 ⁻¹' A) ∪ (S2 ⁻¹' A) ∪ (S3 ⁻¹' A)) := measure_mono hcov
          _ ≤ μ (A ∪ (S1 ⁻¹' A) ∪ (S2 ⁻¹' A)) + μ (S3 ⁻¹' A) := measure_union_le _ _
          _ ≤ (μ (A ∪ (S1 ⁻¹' A)) + μ (S2 ⁻¹' A)) + μ (S3 ⁻¹' A) := by gcongr; exact measure_union_le _ _
          _ ≤ (μ A + μ (S1 ⁻¹' A) + μ (S2 ⁻¹' A)) + μ (S3 ⁻¹' A) := by gcongr; exact measure_union_le _ _
      rw [hpre1, hpre2, hpre3, h0] at h1_le
      norm_num at h1_le
    · have hdisj : Disjoint A (S2 ⁻¹' A) := by
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hgt : 0 < (f 0 p).re := hp1
        have hlt : 0 < (f 0 (S2 p)).re := hp2
        rw [hfS2, Complex.neg_re] at hlt
        linarith
      have hsum_le : μ A + μ (S2 ⁻¹' A) ≤ 1 := by
        rw [← measure_union hdisj (hA_meas.preimage (hrot_shift (1 / 4 : ℝ)).measurable)]
        exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
      rw [hpre2, h1] at hsum_le
      simp [one_add_one_eq_two] at hsum_le
  refine ⟨X, inferInstance, μ, inferInstance, T, hT_mp, F, f, ?_⟩
  dsimp only
  set P : Fin 2 → Polynomial ℚ := ![Polynomial.X, 2 * Polynomial.X]
  set K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
  refine ⟨hnot_K, hf_mean_zero, hf_dini, hf_tail, ?_, ?_⟩
  · intro p
    refine tendsto_harmonic_Icc.congr fun R => ?_
    symm
    have hterm : ∀ n ∈ Finset.Icc (1 : ℕ) R,
        K (n : ℤ) * ∏ j : Fin 2, f j (iterEquiv T (evalInt (P j) (n : ℤ)) p) =
        (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * (@AddCircle.toCircle (1 : ℝ) p.2 : ℂ) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hne : (n : ℤ) ≠ 0 := by omega
      rw [Fin.prod_univ_two]
      change K (n : ℤ) *
        (@AddCircle.fourier (1 : ℝ) 2 (iterEquiv T (evalInt Polynomial.X (n : ℤ)) p).2 *
         @AddCircle.fourier (1 : ℝ) (-1) (iterEquiv T (evalInt (2 * Polynomial.X) (n : ℤ)) p).2) = _
      rw [evalInt_X, evalInt_two_mul_X, hiter_snd, hiter_snd]
      have hab : (2 : ℤ) • (p.2 + (n : ℤ) • αrot) + (-1 : ℤ) • (p.2 + (2 * (n : ℤ)) • αrot) =
          p.2 := by
        rw [two_zsmul, neg_one_zsmul, two_mul, add_zsmul]
        abel
      simp only [K, hne, ↓reduceIte, AddCircle.fourier_apply, ← Circle.coe_mul,
        ← AddCircle.toCircle_add, hab]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, norm_mul, Circle.norm_coe, mul_one,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg fun n _ => by positivity
  · intro R
    refine ae_of_all _ fun p => ?_
    unfold HPlus HPlusMod
    refine Finset.sum_eq_zero fun n _ => ?_
    have hdelta : deltaTerm F P f (n : ℤ) p = 0 := by
      unfold deltaTerm
      have hc0 : μ[f 0 | F.tailSigma] = f 0 :=
        condExp_of_stronglyMeasurable F.tailSigma_le_ambient (hf_tail 0)
          (memLp_integrable_of_top (hf_memLp 0))
      have hc1 : μ[f 1 | F.tailSigma] = f 1 :=
        condExp_of_stronglyMeasurable F.tailSigma_le_ambient (hf_tail 1)
          (memLp_integrable_of_top (hf_memLp 1))
      rw [Fin.prod_univ_two, Fin.prod_univ_two, hc0, hc1, sub_self]
    rw [hdelta, mul_zero]

/-! ### Part (d): 2-Adic Sign Barrier and Concrete Noncommutative `FilteredFiniteVNA` -/

private lemma twoAdicSign_sq (m : ℤ) : twoAdicSign m * twoAdicSign m = 1 := by
  unfold twoAdicSign
  split_ifs
  · norm_num
  · rw [← pow_add, ← two_mul, pow_mul]
    norm_num

private lemma twoAdicSign_ident (n : ℤ) (hn : n ≠ 0) :
    twoAdicSign n * twoAdicSign (2 * n) / (n : ℝ) = 1 / |(n : ℝ)| := by
  by_cases hpos : 0 ≤ n
  · have hpos2 : 0 ≤ 2 * n := by omega
    have hgt : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_ne hpos hn.symm)
    simp [twoAdicSign, hpos, hpos2, abs_of_pos hgt]
  · have hneg2 : ¬ (0 ≤ 2 * n) := by omega
    have hlt : (n : ℝ) < 0 := by exact_mod_cast (not_le.mp hpos)
    unfold twoAdicSign
    rw [ite_eq_right hpos, ite_eq_right hneg2]
    have hnat : (2 * n).natAbs = 2 * n.natAbs := by
      rw [Int.natAbs_mul]; rfl
    have hne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hval : padicValNat 2 (2 * n.natAbs) = padicValNat 2 n.natAbs + 1 := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def]
      exact multiplicity_base_mul one_lt_two hne
    rw [hnat, hval]
    set v := padicValNat 2 n.natAbs
    have hpow : (-1 : ℝ) ^ (v + 1) * (-1 : ℝ) ^ (v + 1 + 1) = -1 := by
      rw [← pow_add]
      have hexp : (v + 1) + (v + 1 + 1) = 2 * v + 3 := by ring
      rw [hexp, pow_add, pow_mul]
      norm_num
    rw [hpow, abs_of_neg hlt, div_neg, neg_div]

namespace HyperCounterexample

open MultilinearErgodic.Hyperfinite

/-- Word with Pauli `σ_z` (`3`) on every site in `A` and identity (`0`) elsewhere. -/
noncomputable def zWord (A : Finset ℤ) : Word :=
  Finsupp.onFinset A (fun k => if k ∈ A then (3 : Pauli) else 0) (by
    intro k hk
    by_contra hnot
    simp [hnot] at hk)

lemma zWord_apply (A : Finset ℤ) (k : ℤ) :
    zWord A k = if k ∈ A then (3 : Pauli) else 0 := rfl

lemma zWord_eq_zero_iff (A : Finset ℤ) : zWord A = 0 ↔ A = ∅ := by
  constructor
  · intro h
    ext k
    simp only [Finset.notMem_empty, iff_false]
    intro hk
    have hval := congrArg (fun w : Word => w k) h
    simp [zWord_apply, hk] at hval
  · rintro rfl
    ext k
    simp [zWord_apply]

lemma wordMul_single3_zWord (k : ℤ) (A : Finset ℤ) :
    wordMul (Finsupp.single k (3 : Pauli)) (zWord A) = zWord (symmDiff A {k}) := by
  apply Finsupp.ext
  intro j
  rw [wordMul_apply, zWord_apply, zWord_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [Finsupp.single_eq_same, Finset.mem_symmDiff, Finset.mem_singleton, true_and,
      not_true_eq_false, and_false]
    by_cases hk : j ∈ A
    · simp only [hk, ↓reduceIte, not_true_eq_false]; exact pauliMul_self 3
    · simp only [hk, ↓reduceIte, not_false_eq_true]; exact pauliMul_zero_right 3
  · simp only [Finsupp.single_eq_of_ne hjk, Finset.mem_symmDiff,
      Finset.mem_singleton, hjk, false_and, or_false, not_false_eq_true, and_true]
    exact pauliMul_zero_left _

lemma wordPhase_single3_zWord (k : ℤ) (A : Finset ℤ) :
    wordPhase (Finsupp.single k (3 : Pauli)) (zWord A) = 1 := by
  rw [wordPhase_eq_prod_of_subset (s := {k}) Finsupp.support_single_subset]
  rw [Finset.prod_singleton, Finsupp.single_eq_same, zWord_apply]
  by_cases hk : k ∈ A <;> simp [hk, pauliPhase]

lemma leftOp_single3_basisVec_zWord (k : ℤ) (A : Finset ℤ) :
    leftOp (Finsupp.single k (3 : Pauli)) (basisVec (zWord A)) =
      basisVec (zWord (symmDiff A {k})) := by
  rw [leftOp_basisVec, wordPhase_single3_zWord, one_smul, wordMul_single3_zWord]

/-- Finite-support tensor eigenvector of `σ_z^{(k)}` with eigenvalue `twoAdicSign k`
for every `k ∈ I`. -/
noncomputable def signVec (I : Finset ℤ) : HyperHilb :=
  ∑ A ∈ I.powerset, (((∏ m ∈ A, twoAdicSign m : ℝ)) : ℂ) • basisVec (zWord A)

lemma signVec_apply_zero (I : Finset ℤ) : (signVec I) (0 : Word) = 1 := by
  unfold signVec
  have hsum : ∀ (S : Finset (Finset ℤ)) (g : Finset ℤ → HyperHilb),
      (∑ A ∈ S, g A) (0 : Word) = ∑ A ∈ S, (g A) (0 : Word) := by
    intro S g
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
  rw [hsum]
  rw [Finset.sum_eq_single (∅ : Finset ℤ)]
  · rw [(zWord_eq_zero_iff ∅).mpr rfl]
    simp [basisVec, lp.single_apply]
  · intro A _ hAne
    have hzw : zWord A ≠ 0 := by rwa [ne_eq, zWord_eq_zero_iff]
    simp [basisVec, lp.single_apply, hzw.symm]
  · intro hnot
    exact absurd (Finset.empty_mem_powerset I) hnot

lemma norm_signVec_pos (I : Finset ℤ) : 0 < ‖signVec I‖ := by
  have hne : signVec I ≠ 0 := by
    intro h
    have h0 := congrArg (fun ψ : HyperHilb => ψ (0 : Word)) h
    rw [signVec_apply_zero] at h0
    simp at h0
  exact norm_pos_iff.mpr hne

lemma prod_twoAdicSign_symmDiff (A : Finset ℤ) (k : ℤ) :
    ∏ m ∈ symmDiff A {k}, twoAdicSign m = twoAdicSign k * ∏ m ∈ A, twoAdicSign m := by
  by_cases hk : k ∈ A
  · have hsd : symmDiff A {k} = A.erase k := by
      ext m
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hmk : m = k
      · subst hmk; simp [hk]
      · simp [hmk]
    rw [hsd]
    have hmul := Finset.mul_prod_erase A twoAdicSign hk
    calc ∏ m ∈ A.erase k, twoAdicSign m
        = (twoAdicSign k * twoAdicSign k) * ∏ m ∈ A.erase k, twoAdicSign m := by
          rw [twoAdicSign_sq, one_mul]
      _ = twoAdicSign k * (twoAdicSign k * ∏ m ∈ A.erase k, twoAdicSign m) := by ring
      _ = twoAdicSign k * ∏ m ∈ A, twoAdicSign m := by rw [hmul]
  · have hsd : symmDiff A {k} = insert k A := by
      ext m
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hmk : m = k
      · subst hmk; simp [hk]
      · simp [hmk]
    rw [hsd, Finset.prod_insert hk]

lemma leftOp_single3_signVec {I : Finset ℤ} {k : ℤ} (hk : k ∈ I) :
    leftOp (Finsupp.single k (3 : Pauli)) (signVec I) =
      ((twoAdicSign k : ℝ) : ℂ) • signVec I := by
  unfold signVec
  rw [map_sum, Finset.smul_sum]
  have hbij : ∀ A ∈ I.powerset, symmDiff A {k} ∈ I.powerset := by
    intro A hA
    rw [Finset.mem_powerset] at hA ⊢
    intro m hm
    rw [Finset.mem_symmDiff, Finset.mem_singleton] at hm
    rcases hm with ⟨hmA, _⟩ | ⟨rfl, _⟩
    · exact hA hmA
    · exact hk
  refine Finset.sum_bij (fun A _ => symmDiff A {k}) hbij ?_ ?_ ?_
  · intro A _ B _ hEq
    have h1 := congrArg (fun S => symmDiff S {k}) hEq
    simpa [symmDiff_symmDiff_cancel_right] using h1
  · intro B hB
    exact ⟨symmDiff B {k}, hbij B hB, by simp [symmDiff_symmDiff_cancel_right]⟩
  · intro A _
    rw [map_smul, leftOp_single3_basisVec_zWord, smul_smul]
    congr 1
    rw [prod_twoAdicSign_symmDiff, Complex.ofReal_mul]
    have hsq : ((twoAdicSign k : ℝ) : ℂ) * ((twoAdicSign k : ℝ) : ℂ) = 1 := by
      exact_mod_cast twoAdicSign_sq k
    calc (((∏ m ∈ A, twoAdicSign m : ℝ)) : ℂ)
        = (((twoAdicSign k : ℝ) : ℂ) * ((twoAdicSign k : ℝ) : ℂ)) *
            (((∏ m ∈ A, twoAdicSign m : ℝ)) : ℂ) := by rw [hsq, one_mul]
      _ = ((twoAdicSign k : ℝ) : ℂ) *
            (((twoAdicSign k : ℝ) : ℂ) * (((∏ m ∈ A, twoAdicSign m : ℝ)) : ℂ)) := by ring

lemma ncDeltaTerm_pauliZ0 (n : ℤ) :
    let P : Fin 2 → Polynomial ℚ := ![Polynomial.X, 2 * Polynomial.X]
    (ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] n : HyperH →L[ℂ] HyperH) =
      leftOp (Finsupp.single n (3 : Pauli)) * leftOp (Finsupp.single (2 * n) (3 : Pauli)) := by
  dsimp only
  unfold ncDeltaTerm orderedProd
  have hE : hyperFilteredVNA.E_tail pauliZ0 = 0 := by
    rcases hyperTrivialTail (hyperFilteredVNA.E_tail pauliZ0)
      (hyperFilteredVNA.isCondExp_tail.mem_sub pauliZ0) with ⟨c, hc⟩
    have htau := hyperFilteredVNA.isCondExp_tail.trace_eq (1 : VNAElem hyperFilteredVNA.M)
      (Subalgebra.one_mem _) pauliZ0
    rw [one_mul, one_mul, pauliZ0_tau, hc, map_smul, smul_eq_mul, hyperFilteredVNA.τ_one,
      mul_one] at htau
    rw [hc, htau, zero_smul]
  have hfr : List.finRange 2 = [0, 1] := rfl
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, one_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, evalInt_X, evalInt_two_mul_X, hE, map_zero, zero_mul, sub_zero]
  change (iterStarAlgEquiv hyperFilteredVNA.α n pauliZ0 : HyperH →L[ℂ] HyperH) *
      (iterStarAlgEquiv hyperFilteredVNA.α (2 * n) pauliZ0 : HyperH →L[ℂ] HyperH) = _
  rw [iterAlpha_pauliZ0, iterAlpha_pauliZ0]

lemma norm_HNCMod_diff_lower (R1 R2 : ℕ) (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) :
    let P : Fin 2 → Polynomial ℚ := ![Polynomial.X, 2 * Polynomial.X]
    let K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
    2 * ∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ) ≤
      ‖HNCMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R2 -
        HNCMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R1‖ := by
  dsimp only
  set P : Fin 2 → Polynomial ℚ := ![Polynomial.X, 2 * Polynomial.X]
  set K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
  set D : VNAElem hyperFilteredVNA.M :=
    HNCMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R2 -
      HNCMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R1
  have hIcc_union : Finset.Icc (1 : ℕ) R2 = Finset.Icc (1 : ℕ) R1 ∪ Finset.Icc (R1 + 1) R2 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc (1 : ℕ) R1) (Finset.Icc (R1 + 1) R2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hD_eq : D =
      (∑ n ∈ Finset.Icc (R1 + 1) R2,
        (K (n : ℤ) * ePhase ((0 : Polynomial ℝ).eval (n : ℝ))) •
          ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (n : ℤ)) +
      (∑ n ∈ Finset.Icc (R1 + 1) R2,
        (K (-(n : ℤ)) * ePhase ((0 : Polynomial ℝ).eval (-(n : ℝ)))) •
          ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (-(n : ℤ))) := by
    change (HNCPlusMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R2 +
            HNCMinusMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R2) -
           (HNCPlusMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R1 +
            HNCMinusMod hyperFilteredVNA P K ![pauliZ0, pauliZ0] 0 R1) = _
    unfold HNCPlusMod HNCMinusMod
    rw [hIcc_union, Finset.sum_union hIcc_disj, Finset.sum_union hIcc_disj]
    abel
  let I : Finset ℤ := Finset.Icc (-(2 * (R2 : ℤ))) (2 * (R2 : ℤ))
  let ψ : HyperHilb := signVec I
  have hψ_pos : 0 < ‖ψ‖ := norm_signVec_pos I
  have hsum_apply : ∀ (S : Finset ℕ) (g : ℕ → VNAElem hyperFilteredVNA.M),
      ((∑ n ∈ S, g n : VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ =
        ∑ n ∈ S, ((g n : VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ := by
    intro S g
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change ((g a : HyperH →L[ℂ] HyperH) ψ +
        ((∑ n ∈ s, g n : VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ) = _
      rw [ih]
  have heig : (D : HyperH →L[ℂ] HyperH) ψ =
      (((2 * ∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ) : ℝ)) : ℂ) • ψ := by
    rw [hD_eq]
    change (((∑ n ∈ Finset.Icc (R1 + 1) R2,
        (K (n : ℤ) * ePhase ((0 : Polynomial ℝ).eval (n : ℝ))) •
          ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (n : ℤ) :
          VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ) +
      (((∑ n ∈ Finset.Icc (R1 + 1) R2,
        (K (-(n : ℤ)) * ePhase ((0 : Polynomial ℝ).eval (-(n : ℝ)))) •
          ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (-(n : ℤ)) :
          VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ) = _
    rw [hsum_apply, hsum_apply]
    have hpos_term : ∀ n ∈ Finset.Icc (R1 + 1) R2,
        (((K (n : ℤ) * ePhase ((0 : Polynomial ℝ).eval (n : ℝ))) •
          ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (n : ℤ) :
          VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ =
        (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) • ψ := by
      intro n hn
      have hn_mem := Finset.mem_Icc.mp hn
      have hne : (n : ℤ) ≠ 0 := by omega
      have hn_in : (n : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2n_in : 2 * (n : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      change (K (n : ℤ) * ePhase ((0 : Polynomial ℝ).eval (n : ℝ))) •
        ((ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (n : ℤ) : HyperH →L[ℂ] HyperH) ψ) = _
      rw [ncDeltaTerm_pauliZ0, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        leftOp_single3_signVec h2n_in, map_smul, leftOp_single3_signVec hn_in, smul_smul]
      have heph : ePhase ((0 : Polynomial ℝ).eval (n : ℝ)) = 1 := by simp [ePhase_zero]
      rw [heph, mul_one, smul_smul]
      simp only [K, hne, ↓reduceIte]
      congr 1
      have hid := twoAdicSign_ident (n : ℤ) hne
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Int.cast_natCast, abs_of_pos hn_pos] at hid
      have hcast : ((1 : ℂ) / ((n : ℤ) : ℂ)) *
          ((twoAdicSign (2 * (n : ℤ)) : ℝ) : ℂ) * ((twoAdicSign (n : ℤ) : ℝ) : ℂ) =
          (((twoAdicSign (n : ℤ) * twoAdicSign (2 * (n : ℤ)) / (n : ℝ) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hcast, hid]
    have hneg_term : ∀ n ∈ Finset.Icc (R1 + 1) R2,
        (((K (-(n : ℤ)) * ePhase ((0 : Polynomial ℝ).eval (-(n : ℝ)))) •
          ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (-(n : ℤ)) :
          VNAElem hyperFilteredVNA.M) : HyperH →L[ℂ] HyperH) ψ =
        (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) • ψ := by
      intro n hn
      have hn_mem := Finset.mem_Icc.mp hn
      have hne : -(n : ℤ) ≠ 0 := by omega
      have hn_in : -(n : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2n_in : 2 * (-(n : ℤ)) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      change (K (-(n : ℤ)) * ePhase ((0 : Polynomial ℝ).eval (-(n : ℝ)))) •
        ((ncDeltaTerm hyperFilteredVNA P ![pauliZ0, pauliZ0] (-(n : ℤ)) : HyperH →L[ℂ] HyperH) ψ) = _
      rw [ncDeltaTerm_pauliZ0, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        leftOp_single3_signVec h2n_in, map_smul, leftOp_single3_signVec hn_in, smul_smul]
      have heph : ePhase ((0 : Polynomial ℝ).eval (-(n : ℝ))) = 1 := by simp [ePhase_zero]
      rw [heph, mul_one, smul_smul]
      simp only [K, hne, ↓reduceIte]
      congr 1
      have hid := twoAdicSign_ident (-(n : ℤ)) hne
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hn_pos] at hid
      have hcast : ((1 : ℂ) / ((-(n : ℤ) : ℤ) : ℂ)) *
          ((twoAdicSign (2 * (-(n : ℤ))) : ℝ) : ℂ) * ((twoAdicSign (-(n : ℤ)) : ℝ) : ℂ) =
          (((twoAdicSign (-(n : ℤ)) * twoAdicSign (2 * (-(n : ℤ))) / (-(n : ℝ)) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hcast, hid]
    rw [Finset.sum_congr rfl hpos_term, Finset.sum_congr rfl hneg_term,
      ← Finset.sum_smul, ← add_smul]
    congr 1
    rw [← Complex.ofReal_sum]
    push_cast; ring
  have hop := (D : HyperH →L[ℂ] HyperH).le_opNorm ψ
  rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => by positivity))] at hop
  exact le_of_mul_le_mul_right hop hψ_pos

end HyperCounterexample

/-- **Theorem 1.6(d):** Logarithmic divergence of harmonic sums (naive `L^∞` barrier)
and the explicit `2`-adic sign lower bound `≥ 2 ∑_{R_1 < n ≤ R_2} 1/n → +∞` refuting
operator-norm Cauchy convergence of `H_R^{nc}(0)` in the concrete noncommutative
tensor Bernoulli shift `⨂_ℤ (M₂(ℂ), tr₂)` (`Hyperfinite.hyperFilteredVNA`) with
site-`0` Pauli observable `u = σ_z^{(0)}`. -/
theorem theorem_1_6_d :
    -- (0) Naive L^∞ perturbation barrier: δ log(R + 1) ≤ δ ∑_{n=1}^R 1/n → +∞
    (∀ δ : ℝ, 0 < δ → ∀ R : ℕ,
      δ * Real.log ((R : ℝ) + 1) ≤ δ * ∑ n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) / (n : ℝ)) ∧
    -- (i) Explicit 2-adic sign identity ω_n ω_{2n} / n = 1/|n| for all n ≠ 0
    (∀ n : ℤ, n ≠ 0 → twoAdicSign n * twoAdicSign (2 * n) / (n : ℝ) = 1 / |(n : ℝ)|) ∧
    -- (ii) Divergence of the two-sided difference along the 2-adic sign configuration
    (∀ R1 : ℕ, 1 ≤ R1 →
      Tendsto (fun R2 : ℕ =>
        |∑ n ∈ Finset.Icc (R1 + 1) R2,
            (twoAdicSign (n : ℤ) * twoAdicSign (2 * (n : ℤ)) / (n : ℝ)) +
         ∑ n ∈ Finset.Icc (R1 + 1) R2,
            (twoAdicSign (-(n : ℤ)) * twoAdicSign (2 * (-(n : ℤ))) / (-(n : ℝ)))|)
        atTop atTop) ∧
    -- (iii) Concrete noncommutative FilteredFiniteVNA witness ⨂_ℤ (M₂(ℂ), tr₂) with
    -- site-0 finite-support observable u = σ_z^{(0)} ∈ 𝒟_log^∞, τ(u) = 0, yet
    -- H_R^{nc}(0) fails to be Cauchy in operator norm
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
       (V : FilteredFiniteVNA H) (u : VNAElem V.M),
      (∃ a b : VNAElem V.M, a * b ≠ b * a) ∧
      V.HasTrivialTail ∧
      ((u : H →L[ℂ] H) ∈ V.filt 0 ∧ V.E_filt (-1) u = 0) ∧
      IsSelfAdjoint u ∧ u * u = 1 ∧ V.τ u = 0 ∧ InNCLogDini V u ∧
      let P : Fin 2 → Polynomial ℚ := ![Polynomial.X, 2 * Polynomial.X]
      let K : ℤ → ℂ := fun n => if n = 0 then 0 else (1 : ℂ) / (n : ℂ)
      ∀ R1 : ℕ, 1 ≤ R1 →
        Tendsto (fun R2 : ℕ =>
          ‖HNCMod V P K ![u, u] 0 R2 - HNCMod V P K ![u, u] 0 R1‖)
          atTop atTop) := by
  have hlog_le : ∀ R : ℕ,
      Real.log ((R : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc (1 : ℕ) R, (1 : ℝ) / (n : ℝ) := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      have hIcc : Finset.Icc (1 : ℕ) (R + 1) = insert (R + 1) (Finset.Icc (1 : ℕ) R) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : R + 1 ∉ Finset.Icc (1 : ℕ) R := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) + 1 := by positivity
      have hstep : Real.log (((R + 1 : ℕ) : ℝ) + 1) - Real.log ((R : ℝ) + 1) ≤
          (1 : ℝ) / ((R + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hpos2.ne' hpos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos)
        have hsub : (((R + 1 : ℕ) : ℝ) + 1) / ((R : ℝ) + 1) - 1 =
            (1 : ℝ) / ((R + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith
  have hdiv_tail : ∀ R1 : ℕ,
      Tendsto (fun R2 : ℕ => 2 * ∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ)) atTop atTop := by
    intro R1
    have hsplit : ∀ᶠ R2 : ℕ in atTop,
        2 * (∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ)) =
        2 * (∑ n ∈ Finset.Icc (1 : ℕ) R2, (1 : ℝ) / (n : ℝ)) -
        2 * (∑ n ∈ Finset.Icc (1 : ℕ) R1, (1 : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop R1] with R2 hR2
      have hu : Finset.Icc (1 : ℕ) R2 = Finset.Icc (1 : ℕ) R1 ∪ Finset.Icc (R1 + 1) R2 := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc (1 : ℕ) R1) (Finset.Icc (R1 + 1) R2) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hu, Finset.sum_union hd]; ring
    refine Tendsto.congr' (EventuallyEq.symm hsplit) ?_
    exact (tendsto_harmonic_Icc.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  refine ⟨fun δ hδ R => mul_le_mul_of_nonneg_left (hlog_le R) hδ.le, twoAdicSign_ident, ?_, ?_⟩
  · intro R1 _hR1
    have hterm : ∀ R2 : ℕ,
        |∑ n ∈ Finset.Icc (R1 + 1) R2,
            (twoAdicSign (n : ℤ) * twoAdicSign (2 * (n : ℤ)) / (n : ℝ)) +
         ∑ n ∈ Finset.Icc (R1 + 1) R2,
            (twoAdicSign (-(n : ℤ)) * twoAdicSign (2 * (-(n : ℤ))) / (-(n : ℝ)))| =
        2 * ∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ) := by
      intro R2
      have h1 : ∑ n ∈ Finset.Icc (R1 + 1) R2,
          (twoAdicSign (n : ℤ) * twoAdicSign (2 * (n : ℤ)) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hne : (n : ℤ) ≠ 0 := by omega
        have hpos : (0 : ℝ) < (n : ℝ) := by positivity
        simpa [abs_of_pos hpos] using twoAdicSign_ident (n : ℤ) hne
      have h2 : ∑ n ∈ Finset.Icc (R1 + 1) R2,
          (twoAdicSign (-(n : ℤ)) * twoAdicSign (2 * (-(n : ℤ))) / (-(n : ℝ))) =
          ∑ n ∈ Finset.Icc (R1 + 1) R2, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hne : -(n : ℤ) ≠ 0 := by omega
        have hpos : (0 : ℝ) < (n : ℝ) := by positivity
        have hid := twoAdicSign_ident (-(n : ℤ)) hne
        simpa [Int.cast_neg, abs_neg, abs_of_pos hpos] using hid
      rw [h1, h2, ← two_mul, abs_of_nonneg]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun n _ => by positivity)
    simp_rw [hterm]
    exact hdiv_tail R1
  · refine ⟨Hyperfinite.HyperH, inferInstance, inferInstance, inferInstance,
      Hyperfinite.hyperFilteredVNA, Hyperfinite.pauliZ0,
      Hyperfinite.hyperFilteredVNA_noncommutative,
      Hyperfinite.hyperTrivialTail,
      ⟨Hyperfinite.pauliZ0_mem_filt_zero, Hyperfinite.pauliZ0_E_filt_neg_one⟩,
      Hyperfinite.pauliZ0_isSelfAdjoint, Hyperfinite.pauliZ0_sq,
      Hyperfinite.pauliZ0_tau, Hyperfinite.pauliZ0_inNCLogDini, ?_⟩
    dsimp only
    intro R1 hR1
    refine Filter.tendsto_atTop_mono' atTop ?_ (hdiv_tail R1)
    filter_upwards [eventually_ge_atTop R1] with R2 hR12
    exact HyperCounterexample.norm_HNCMod_diff_lower R1 R2 hR1 hR12

end MultilinearErgodic
end
