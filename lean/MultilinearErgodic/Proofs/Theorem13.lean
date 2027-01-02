-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import MultilinearErgodic.Engines.AzumaNet
public import MultilinearErgodic.Core.Shells
public import MultilinearErgodic.Core.PolySep
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Theorem 1.3: Simultaneous All-Degree Multilinear Polynomial Carleson Convergence

Proves on a single `μ`-full-measure set `X₀ ⊆ X` simultaneously for every `x ∈ X₀`
and every degree `d ≥ 0`:
- (a) Uniform Cauchy convergence of `H_R^±(x; Q)` over all `Q ∈ ℝ[X]` with `deg Q ≤ d`
  (and hence existence of `lim_{R→∞} H_R^±(x; Q)` and `lim_{R→∞} H_R(x; Q)` for all `Q ∈ ℝ[X]`);
- (b) Finiteness of the maximal multilinear polynomial Carleson operator over `deg Q ≤ d`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-! ### Stage 1: Elementary Numerical Bounds, Shell Decomposition, and Base Full-Measure Set -/

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma dyadic_inv_sum_le_one (r : ℕ) :
    ∑ n ∈ Finset.Icc (2 ^ r : ℕ) (2 ^ (r + 1) - 1), (1 / (n : ℝ)) ≤ 1 := by
  let I : Finset ℕ := Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1)
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hle : ∀ n ∈ I, (1 / (n : ℝ)) ≤ 1 / (2 ^ r : ℝ) := by
    intro n hn
    have hn1 : 2 ^ r ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : (2 ^ r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact one_div_le_one_div_of_le h2r_pos hn_le
  calc
    ∑ n ∈ I, (1 / (n : ℝ))
      ≤ ∑ _n ∈ I, (1 / (2 ^ r : ℝ)) := Finset.sum_le_sum hle
    _ = (I.card : ℝ) * (1 / (2 ^ r : ℝ)) := by simp
    _ = 1 := by
        have hcard : I.card = 2 ^ r := by
          dsimp [I]
          rw [Nat.card_Icc]
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
          omega
        rw [hcard]
        push_cast
        exact mul_one_div_cancel (ne_of_gt h2r_pos)

private lemma inv_sq_res_sum_le (L r b M : ℕ) (hr : 2 * L + 2 ≤ r) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    ∑ m ∈ Finset.range (M + 1), (1 / ((2 ^ r + b + m * DL : ℕ) : ℝ) ^ 2) ≤
      2 / ((2 ^ r : ℝ) * ((2 ^ (L + 1) + 1 : ℕ) : ℝ)) := by
  intro DL
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hDL_pos_nat : 0 < DL := by dsimp [DL]; positivity
  have hDL_pos : (0 : ℝ) < (DL : ℝ) := by exact_mod_cast hDL_pos_nat
  have hDL_le_2r_nat : DL ≤ 2 ^ r := by
    have h1 : L + 2 ≤ r := by omega
    have h2 : 2 ^ (L + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : DL ≤ 2 ^ (L + 2) := by
      dsimp [DL]
      have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      have : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
      omega
    exact h3.trans h2
  have hDL_le_2r : (DL : ℝ) ≤ (2 ^ r : ℝ) := by exact_mod_cast hDL_le_2r_nat
  rw [Finset.sum_range_succ']
  have h0 : (1 / ((2 ^ r + b + 0 * DL : ℕ) : ℝ) ^ 2) ≤ 1 / ((2 ^ r : ℝ) * (DL : ℝ)) := by
    have hle1 : (2 ^ r : ℝ) ≤ ((2 ^ r + b + 0 * DL : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ r ≤ 2 ^ r + b + 0 * DL)
    have hle2 : (2 ^ r : ℝ) * (DL : ℝ) ≤ ((2 ^ r + b + 0 * DL : ℕ) : ℝ) ^ 2 := by
      calc
        (2 ^ r : ℝ) * (DL : ℝ) ≤ (2 ^ r : ℝ) * (2 ^ r : ℝ) :=
          mul_le_mul_of_nonneg_left hDL_le_2r (le_of_lt h2r_pos)
        _ = (2 ^ r : ℝ) ^ 2 := by ring
        _ ≤ ((2 ^ r + b + 0 * DL : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt h2r_pos) hle1 2
    exact one_div_le_one_div_of_le (mul_pos h2r_pos hDL_pos) hle2
  let u : ℕ → ℝ := fun k => (2 ^ r : ℝ) + (k : ℝ) * (DL : ℝ)
  have hu_pos : ∀ k : ℕ, 0 < u k := by
    intro k
    dsimp [u]
    positivity
  have hterm : ∀ k ∈ Finset.range M,
      (1 / ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) ^ 2) ≤
        (1 / (DL : ℝ)) * (1 / u k - 1 / u (k + 1)) := by
    intro k _
    have hu_le : u (k + 1) ≤ ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) := by
      dsimp [u]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) b]
    have hprod_le : u k * u (k + 1) ≤ ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) ^ 2 := by
      have hk_le : u k ≤ u (k + 1) := by
        dsimp [u]
        push_cast
        linarith
      calc
        u k * u (k + 1) ≤ u (k + 1) * u (k + 1) :=
          mul_le_mul_of_nonneg_right hk_le (le_of_lt (hu_pos (k + 1)))
        _ = u (k + 1) ^ 2 := by ring
        _ ≤ ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (hu_pos (k + 1))) hu_le 2
    have htel : (1 / (DL : ℝ)) * (1 / u k - 1 / u (k + 1)) = 1 / (u k * u (k + 1)) := by
      have huk_ne : u k ≠ 0 := ne_of_gt (hu_pos k)
      have huk1_ne : u (k + 1) ≠ 0 := ne_of_gt (hu_pos (k + 1))
      have hDL_ne : (DL : ℝ) ≠ 0 := ne_of_gt hDL_pos
      have hdiff : u (k + 1) - u k = (DL : ℝ) := by
        dsimp [u]
        push_cast
        ring
      rw [div_sub_div 1 1 huk_ne huk1_ne]
      simp only [one_mul, mul_one, hdiff]
      field_simp
    rw [htel]
    exact one_div_le_one_div_of_le (mul_pos (hu_pos k) (hu_pos (k + 1))) hprod_le
  have hsum : ∑ k ∈ Finset.range M, (1 / ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) ^ 2) ≤
      1 / ((2 ^ r : ℝ) * (DL : ℝ)) := by
    calc
      ∑ k ∈ Finset.range M, (1 / ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range M, ((1 / (DL : ℝ)) * (1 / u k - 1 / u (k + 1))) :=
          Finset.sum_le_sum hterm
      _ = (1 / (DL : ℝ)) * ∑ k ∈ Finset.range M, (1 / u k - 1 / u (k + 1)) := by
          rw [← Finset.mul_sum]
      _ = (1 / (DL : ℝ)) * (1 / u 0 - 1 / u M) := by
          rw [Finset.sum_range_sub' (fun k => 1 / u k) M]
      _ ≤ (1 / (DL : ℝ)) * (1 / u 0) := by
          have : 0 ≤ 1 / u M := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / ((2 ^ r : ℝ) * (DL : ℝ)) := by
          have hu0 : u 0 = (2 ^ r : ℝ) := by dsimp [u]; ring
          rw [hu0]
          ring
  calc
    (∑ k ∈ Finset.range M, 1 / ((2 ^ r + b + (k + 1) * DL : ℕ) : ℝ) ^ 2) +
        1 / ((2 ^ r + b + 0 * DL : ℕ) : ℝ) ^ 2
      ≤ 1 / ((2 ^ r : ℝ) * (DL : ℝ)) + 1 / ((2 ^ r : ℝ) * (DL : ℝ)) := add_le_add hsum h0
    _ = 2 / ((2 ^ r : ℝ) * (DL : ℝ)) := by ring

private lemma iterNatEquiv_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) (m : ℕ) :
    MeasurePreserving (iterNatEquiv e m) μ μ := by
  induction m with
  | zero => exact MeasurePreserving.id μ
  | succ m ih => exact he.comp ih

private lemma iterEquiv_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (iterEquiv T n) μ μ := by
  cases n with
  | ofNat m => exact iterNatEquiv_measurePreserving hT m
  | negSucc m => exact iterNatEquiv_measurePreserving (hT.symm T) (m + 1)

private lemma memLp_top_shellRing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) (L : ℕ) :
    MemLp (shellRing F g L) ⊤ μ :=
  (hg.condExp le_top).sub (hg.condExp le_top)

private lemma memLp_top_shellApprox {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) (L : ℕ) :
    MemLp (shellApprox F g L) ⊤ μ :=
  (memLp_top_shellRing F hg L).add (hg.condExp le_top)

private lemma memLp_top_shellDelta {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T) {g : X → ℂ} (hg : MemLp g ⊤ μ) (L : ℕ) :
    MemLp (shellDelta F g L) ⊤ μ := by
  cases L with
  | zero => exact memLp_top_shellRing F hg 0
  | succ M => exact (memLp_top_shellApprox F hg (M + 1)).sub (memLp_top_shellApprox F hg M)

private lemma ae_norm_le_of_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℂ} (hh : MemLp h ⊤ μ) {B : ℝ} (hB : (eLpNorm h ⊤ μ).toReal ≤ B) :
    ∀ᵐ x ∂μ, ‖h x‖ ≤ B := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup h μ] with x hx
  have hx' : ‖h x‖ₑ ≤ eLpNorm h ⊤ μ := by
    rwa [eLpNorm_exponent_top hh.aestronglyMeasurable]
  have h1 : (‖h x‖ₑ).toReal ≤ (eLpNorm h ⊤ μ).toReal :=
    ENNReal.toReal_mono hh.eLpNorm_ne_top hx'
  simpa using h1.trans hB

private lemma tendsto_finset_prod_complex {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℂ) (v : ι → ℂ)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (v i))) :
    Tendsto (fun N => ∏ i ∈ s, u i N) atTop (𝓝 (∏ i ∈ s, v i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

/-- `0`-indexed dyadic approximation sequence (`0 ↦ E[g | 𝒯]`, `L + 1 ↦ g^{(L)}`). -/
private def approxAt {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (g : X → ℂ) : ℕ → X → ℂ
  | 0 => μ[g | F.tailSigma]
  | L + 1 => shellApprox F g L

private lemma approxAt_succ_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (g : X → ℂ) (L : ℕ) (x : X) :
    approxAt F g (L + 1) x - approxAt F g L x = shellDelta F g L x := by
  cases L with
  | zero =>
    change (shellRing F g 0 x + (μ[g | F.tailSigma]) x) - (μ[g | F.tailSigma]) x =
      shellRing F g 0 x
    ring
  | succ M => rfl

/-- Centered ring factor for off-diagonal coordinate `j ≠ i` at scale `L`. -/
private def ringFactor {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ) (L : ℕ) (i j : Fin k) : X → ℂ :=
  if j < i then
    match L with
    | 0 => 0
    | M + 1 => shellRing F (f j) M
  else
    shellRing F (f j) L

private lemma approxAt_eq_ringFactor_add_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ)
    (L : ℕ) (i j : Fin k) (x : X) :
    (if j < i then approxAt F (f j) L x else approxAt F (f j) (L + 1) x) =
      ringFactor F f L i j x + (μ[f j | F.tailSigma]) x := by
  unfold ringFactor
  split_ifs with hji
  · cases L with
    | zero => simp [approxAt]
    | succ M => rfl
  · rfl

/-- Subsets `S ⊆ Fin k` containing `i`. -/
private def elemSets (k : ℕ) (i : Fin k) : Finset (Finset (Fin k)) :=
  Finset.univ.powerset.filter (fun S => i ∈ S)

/-- Single-coordinate observable in the elementary product `W_{L, n}^{(i, S)}`. -/
private def elemFactor {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ) (L : ℕ)
    (i : Fin k) (S : Finset (Fin k)) (j : Fin k) : X → ℂ :=
  if j = i then shellDelta F (f i) L
  else if j ∈ S then ringFactor F f L i j
  else μ[f j | F.tailSigma]

/-- Elementary shifted product `W_{L, n}^{(i, S)}(x)`. -/
private def elemProd {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (f : Fin k → X → ℂ) (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ) (x : X) : ℂ :=
  ∏ j : Fin k, elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)

private lemma prod_sub_prod_fin {k : ℕ} (A B : Fin k → ℂ) :
    (∏ j : Fin k, B j) - (∏ j : Fin k, A j) =
      ∑ i : Fin k, (B i - A i) * ∏ j ∈ Finset.univ.erase i, (if j < i then A j else B j) := by
  let C : ℕ → ℂ := fun m => ∏ j : Fin k, (if (j : ℕ) < m then A j else B j)
  have hC0 : C 0 = ∏ j : Fin k, B j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  have hCk : C k = ∏ j : Fin k, A j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [j.isLt]
  rw [← hC0, ← hCk, ← Finset.sum_range_sub' C k, ← Fin.sum_univ_eq_sum_range (fun m => C m - C (m + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : C (i : ℕ) = B i * ∏ j ∈ Finset.univ.erase i, (if j < i then A j else B j) := by
    dsimp [C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : ¬((i : ℕ) < (i : ℕ)) := Nat.lt_irrefl _
    simp only [hi, ↓reduceIte]
    rfl
  have h2 : C ((i : ℕ) + 1) = A i * ∏ j ∈ Finset.univ.erase i, (if j < i then A j else B j) := by
    dsimp [C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (i : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_self _
    simp only [hi, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h =>
      (Finset.ne_of_mem_erase hj) (Fin.ext h)
    have hiff : ((j : ℕ) < (i : ℕ) + 1) ↔ (j < i) := by
      rw [Fin.lt_def]
      omega
    simp [hiff]
  rw [h1, h2, ← sub_mul]

private lemma expand_erase_prod {k : ℕ} (i : Fin k) (d : ℂ) (u v : Fin k → ℂ) :
    d * (∏ j ∈ Finset.univ.erase i, (u j + v j)) =
      ∑ S ∈ elemSets k i, ∏ j : Fin k, (if j = i then d else if j ∈ S then u j else v j) := by
  rw [Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T _
    simp [elemSets]
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hi₁ : i ∉ T₁ := fun hi =>
      (Finset.notMem_erase i Finset.univ) (Finset.mem_powerset.mp hT₁ hi)
    have hi₂ : i ∉ T₂ := fun hi =>
      (Finset.notMem_erase i Finset.univ) (Finset.mem_powerset.mp hT₂ hi)
    have h1 := congrArg (fun S : Finset (Fin k) => S.erase i) hEq
    simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h1
  · intro S hS
    simp only [elemSets, Finset.mem_filter, Finset.mem_powerset] at hS
    refine ⟨S.erase i, ?_, Finset.insert_erase hS.2⟩
    rw [Finset.mem_powerset]
    exact Finset.erase_subset_erase i (Finset.subset_univ S)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have hsplit : Finset.univ.erase i = T ∪ ((Finset.univ.erase i) \ T) :=
      (Finset.union_sdiff_of_subset hT).symm
    have hdisj : Disjoint T ((Finset.univ.erase i) \ T) := Finset.disjoint_sdiff
    conv_rhs => rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase (hT hj)
      simp [hji, hj]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_sdiff] at hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj.1
      simp [hji, hj.2]

private lemma prod_approxAt_succ_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (f : Fin k → X → ℂ) (L : ℕ) (n : ℤ) (x : X) :
    (∏ j : Fin k, approxAt F (f j) (L + 1) (iterEquiv T (evalInt (P j) n) x)) -
      (∏ j : Fin k, approxAt F (f j) L (iterEquiv T (evalInt (P j) n) x)) =
      ∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x := by
  rw [prod_sub_prod_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [approxAt_succ_sub]
  have hrew : (∏ j ∈ Finset.univ.erase i,
      (if j < i then approxAt F (f j) L (iterEquiv T (evalInt (P j) n) x)
       else approxAt F (f j) (L + 1) (iterEquiv T (evalInt (P j) n) x))) =
      ∏ j ∈ Finset.univ.erase i,
        (ringFactor F f L i j (iterEquiv T (evalInt (P j) n) x) +
          (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    exact approxAt_eq_ringFactor_add_tail F f L i j (iterEquiv T (evalInt (P j) n) x)
  rw [hrew, expand_erase_prod]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold elemProd elemFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with hji <;> simp [hji]

private lemma elemFactor_peel_props {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (hi : i ∈ S) :
    (∀ j : Fin k, MemLp (elemFactor F f L i S j) ⊤ μ) ∧
    (∀ j ∈ S, StronglyMeasurable[F.sigma (2 ^ L : ℤ)] (elemFactor F f L i S j) ∧
      μ[elemFactor F f L i S j | F.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0) ∧
    (∀ j ∉ S, StronglyMeasurable[F.tailSigma] (elemFactor F f L i S j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold elemFactor
    split_ifs with hji hjS
    · exact memLp_top_shellDelta F (hf i) L
    · unfold ringFactor
      split_ifs with hlt
      · cases L with
        | zero => exact MemLp.zero
        | succ M => exact memLp_top_shellRing F (hf j) M
      · exact memLp_top_shellRing F (hf j) L
    · exact (hf j).condExp le_top
  · intro j hjS
    unfold elemFactor
    split_ifs with hji
    · have h31 := (lemma_3_1_comm F (hf i) L (Or.inr rfl)).2.1
      exact ⟨h31.2.1, h31.2.2.2⟩
    · unfold ringFactor
      split_ifs with hlt
      · cases L with
        | zero =>
          exact ⟨stronglyMeasurable_const, by simp⟩
        | succ M =>
          have h31 := (lemma_3_1_comm F (hf j) M (Or.inr rfl)).2.1
          have hle_pos : F.sigma (2 ^ M : ℤ) ≤ F.sigma (2 ^ (M + 1) : ℤ) := by
            apply F.mono
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
          have hle_neg : F.sigma (-(2 ^ (M + 1) : ℤ)) ≤ F.sigma (-(2 ^ M : ℤ)) := by
            apply F.mono
            have : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
            omega
          refine ⟨h31.1.mono hle_pos, ?_⟩
          have htower :
              μ[μ[shellRing F (f j) M | F.sigma (-(2 ^ M : ℤ))] | F.sigma (-(2 ^ (M + 1) : ℤ))] =ᵐ[μ]
                μ[shellRing F (f j) M | F.sigma (-(2 ^ (M + 1) : ℤ))] :=
            condExp_condExp_of_le hle_neg (F.le_ambient _)
          calc
            μ[shellRing F (f j) M | F.sigma (-(2 ^ (M + 1) : ℤ))]
              =ᵐ[μ] μ[μ[shellRing F (f j) M | F.sigma (-(2 ^ M : ℤ))] | F.sigma (-(2 ^ (M + 1) : ℤ))] :=
                htower.symm
            _ =ᵐ[μ] μ[(0 : X → ℂ) | F.sigma (-(2 ^ (M + 1) : ℤ))] :=
                condExp_congr_ae h31.2.2.1
            _ =ᵐ[μ] 0 := by simp
      · have h31 := (lemma_3_1_comm F (hf j) L (Or.inr rfl)).2.1
        exact ⟨h31.1, h31.2.2.1⟩
  · intro j hjS
    have hji : j ≠ i := fun h => hjS (h ▸ hi)
    unfold elemFactor
    simp only [hji, hjS, ↓reduceIte]
    exact stronglyMeasurable_condExp

/-- Scale amplitude `β_L`: `2 M_f` at `L = 0`, and `2 ∑_j ω_∞(f_j; 2^M)` at `L = M + 1`. -/
private def scaleBeta {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ) (Mf : ℝ) : ℕ → ℝ
  | 0 => 2 * Mf
  | M + 1 => 2 * ∑ j : Fin k, symModulus F ⊤ (f j) (2 ^ M)

private lemma symModulus_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (p : ℝ≥0∞) (g : X → ℂ) (m : ℕ) :
    0 ≤ symModulus F p g m := by
  unfold symModulus
  positivity

private lemma scaleBeta_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (f : Fin k → X → ℂ) {Mf : ℝ} (hMf : 0 ≤ Mf) (L : ℕ) :
    0 ≤ scaleBeta F f Mf L := by
  cases L with
  | zero => dsimp [scaleBeta]; linarith
  | succ M =>
    dsimp [scaleBeta]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => symModulus_nonneg F ⊤ (f j) _)

private lemma summable_mul_scaleBeta {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} {f : Fin k → X → ℂ}
    (hf : ∀ j, InLogDini F ⊤ (f j)) (Mf : ℝ) :
    Summable (fun L : ℕ => ((L : ℝ) + 1) * scaleBeta F f Mf L) := by
  rw [← summable_nat_add_iff 1]
  have hsum : Summable (fun M : ℕ => 4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F ⊤ (f j) (2 ^ M)) :=
    (summable_sum fun j _ => (hf j).2).mul_left 4
  refine Summable.of_nonneg_of_le (fun M => ?_) (fun M => ?_) hsum
  · have h1 : 0 ≤ ((M + 1 : ℕ) : ℝ) + 1 := by positivity
    have h2 : 0 ≤ scaleBeta F f Mf (M + 1) := by
      dsimp [scaleBeta]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => symModulus_nonneg F ⊤ (f j) _)
    exact mul_nonneg h1 h2
  · dsimp [scaleBeta]
    have hM : (((M + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((M : ℝ) + 1) := by
      push_cast
      linarith
    have hnonneg : 0 ≤ ∑ j : Fin k, symModulus F ⊤ (f j) (2 ^ M) :=
      Finset.sum_nonneg fun j _ => symModulus_nonneg F ⊤ (f j) _
    calc
      (((M + 1 : ℕ) : ℝ) + 1) * (2 * ∑ j : Fin k, symModulus F ⊤ (f j) (2 ^ M))
        ≤ (2 * ((M : ℝ) + 1)) * (2 * ∑ j : Fin k, symModulus F ⊤ (f j) (2 ^ M)) :=
          mul_le_mul_of_nonneg_right hM (mul_nonneg (by norm_num) hnonneg)
      _ = 4 * ∑ j : Fin k, ((M : ℝ) + 1) * symModulus F ⊤ (f j) (2 ^ M) := by
          rw [← Finset.mul_sum]
          ring

private lemma summable_scaleBeta {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} {f : Fin k → X → ℂ}
    (hf : ∀ j, InLogDini F ⊤ (f j)) {Mf : ℝ} (hMf : 0 ≤ Mf) :
    Summable (scaleBeta F f Mf) := by
  refine Summable.of_nonneg_of_le (scaleBeta_nonneg F f hMf) (fun L => ?_)
    (summable_mul_scaleBeta F hf Mf)
  have h1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) L]
  simpa using mul_le_mul_of_nonneg_right h1 (scaleBeta_nonneg F f hMf L)

private lemma exists_omega_base {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T)
    {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Polynomial ℚ)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F ⊤ (f j))
    (Mf : ℝ) (hMf1 : 1 ≤ Mf) (hMf_bd : ∀ j, (eLpNorm (f j) ⊤ μ).toReal ≤ Mf) :
    ∀ᵐ x ∂μ,
      (∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S → ∀ n : ℤ,
        ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) ∧
      (∀ n : ℤ,
        HasSum (fun L : ℕ => ∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x)
          (deltaTerm F P f n x)) := by
  have _ := hk
  have hMf0 : 0 ≤ Mf := by linarith
  have hae_single : ∀ (j : Fin k) (L : ℕ), ∀ᵐ y ∂μ,
      ‖(μ[f j | F.tailSigma]) y‖ ≤ Mf ∧
      ‖shellRing F (f j) L y‖ ≤ 2 * Mf ∧
      ‖shellDelta F (f j) L y‖ ≤ scaleBeta F f Mf L ∧
      ‖f j y - shellApprox F (f j) L y‖ ≤ symModulus F ⊤ (f j) (2 ^ L) := by
    intro j L
    have hmem := (hf j).1
    have h31 := lemma_3_1_comm F hmem L (Or.inr rfl)
    have h_tail : ∀ᵐ y ∂μ, ‖(μ[f j | F.tailSigma]) y‖ ≤ Mf := by
      refine ae_norm_le_of_memLp_top (hmem.condExp le_top) ?_
      have hle := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := F.tailSigma) (f j) le_top
      exact (ENNReal.toReal_mono hmem.eLpNorm_ne_top hle).trans (hMf_bd j)
    have h_ring : ∀ᵐ y ∂μ, ‖shellRing F (f j) L y‖ ≤ 2 * Mf :=
      ae_norm_le_of_memLp_top (memLp_top_shellRing F hmem L)
        (h31.1.2.1.trans (mul_le_mul_of_nonneg_left (hMf_bd j) (by norm_num)))
    have h_delta : ∀ᵐ y ∂μ, ‖shellDelta F (f j) L y‖ ≤ scaleBeta F f Mf L := by
      cases L with
      | zero =>
        refine ae_norm_le_of_memLp_top (memLp_top_shellDelta F hmem 0) ?_
        dsimp [scaleBeta]
        exact (h31.2.2.1 rfl).trans (mul_le_mul_of_nonneg_left (hMf_bd j) (by norm_num))
      | succ M =>
        refine ae_norm_le_of_memLp_top (memLp_top_shellDelta F hmem (M + 1)) ?_
        dsimp [scaleBeta]
        have hle : symModulus F ⊤ (f j) (2 ^ M) ≤ ∑ r : Fin k, symModulus F ⊤ (f r) (2 ^ M) :=
          Finset.single_le_sum (fun r _ => symModulus_nonneg F ⊤ (f r) _) (Finset.mem_univ j)
        exact (h31.2.2.2.1 M rfl).trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    have h_diff : ∀ᵐ y ∂μ, ‖f j y - shellApprox F (f j) L y‖ ≤ symModulus F ⊤ (f j) (2 ^ L) :=
      ae_norm_le_of_memLp_top (hmem.sub (memLp_top_shellApprox F hmem L)) h31.2.2.2.2
    filter_upwards [h_tail, h_ring, h_delta, h_diff] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hae_all : ∀ᵐ x ∂μ, ∀ (m : ℤ) (j : Fin k) (L : ℕ),
      let y := iterEquiv T m x
      ‖(μ[f j | F.tailSigma]) y‖ ≤ Mf ∧
      ‖shellRing F (f j) L y‖ ≤ 2 * Mf ∧
      ‖shellDelta F (f j) L y‖ ≤ scaleBeta F f Mf L ∧
      ‖f j y - shellApprox F (f j) L y‖ ≤ symModulus F ⊤ (f j) (2 ^ L) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro L
    exact (iterEquiv_measurePreserving hT m).quasiMeasurePreserving.ae (hae_single j L)
  filter_upwards [hae_all] with x hx
  have hprod_bound : ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (n : ℤ),
      ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L := by
    intro L i S n
    unfold elemProd
    rw [Complex.norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_bd : ‖elemFactor F f L i S i (iterEquiv T (evalInt (P i) n) x)‖ ≤
        scaleBeta F f Mf L := by
      unfold elemFactor
      simp only [↓reduceIte]
      exact (hx (evalInt (P i) n) i L).2.2.1
    have hj_bd : ∀ j ∈ Finset.univ.erase i,
        ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖ ≤ 2 * Mf := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      unfold elemFactor
      simp only [hji, ↓reduceIte]
      split_ifs with hjS
      · unfold ringFactor
        split_ifs with hlt
        · cases L with
          | zero =>
            change ‖(0 : ℂ)‖ ≤ 2 * Mf
            rw [norm_zero]
            linarith
          | succ M => exact (hx (evalInt (P j) n) j M).2.1
        · exact (hx (evalInt (P j) n) j L).2.1
      · exact (hx (evalInt (P j) n) j L).1.trans (by linarith)
    have hprod_bd : (∏ j ∈ Finset.univ.erase i,
        ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖) ≤ (2 * Mf) ^ (k - 1) := by
      calc
        (∏ j ∈ Finset.univ.erase i,
            ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖)
          ≤ ∏ _j ∈ Finset.univ.erase i, (2 * Mf) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hj_bd
        _ = (2 * Mf) ^ (k - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    calc
      ‖elemFactor F f L i S i (iterEquiv T (evalInt (P i) n) x)‖ *
          (∏ j ∈ Finset.univ.erase i,
            ‖elemFactor F f L i S j (iterEquiv T (evalInt (P j) n) x)‖)
        ≤ scaleBeta F f Mf L * (2 * Mf) ^ (k - 1) :=
          mul_le_mul hi_bd hprod_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (scaleBeta_nonneg F f hMf0 L)
      _ = (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L := mul_comm _ _
  refine ⟨fun L i S _ n => hprod_bound L i S n, ?_⟩
  intro n
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have htel : ∀ N : ℕ,
        (∑ L ∈ Finset.range N, ∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x) =
          (∏ j : Fin k, approxAt F (f j) N (iterEquiv T (evalInt (P j) n) x)) -
            (∏ j : Fin k, (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x)) := by
      intro N
      have hstep : ∀ L ∈ Finset.range N,
          (∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x) =
            (∏ j : Fin k, approxAt F (f j) (L + 1) (iterEquiv T (evalInt (P j) n) x)) -
              (∏ j : Fin k, approxAt F (f j) L (iterEquiv T (evalInt (P j) n) x)) := by
        intro L _
        exact (prod_approxAt_succ_sub F P f L n x).symm
      rw [Finset.sum_congr rfl hstep,
        Finset.sum_range_sub (fun L => ∏ j : Fin k, approxAt F (f j) L (iterEquiv T (evalInt (P j) n) x)) N]
      rfl
    simp_rw [htel]
    unfold deltaTerm
    refine Tendsto.sub ?_ tendsto_const_nhds
    refine tendsto_finset_prod_complex Finset.univ _ _ fun j _ => ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    have hmod_zero : Tendsto (fun L : ℕ => symModulus F ⊤ (f j) (2 ^ L)) atTop (𝓝 0) := by
      have hsum_mod : Summable (fun L : ℕ => symModulus F ⊤ (f j) (2 ^ L)) := by
        refine Summable.of_nonneg_of_le (fun L => symModulus_nonneg F ⊤ (f j) _) (fun L => ?_) (hf j).2
        have h1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) L]
        simpa using mul_le_mul_of_nonneg_right h1 (symModulus_nonneg F ⊤ (f j) (2 ^ L))
      exact hsum_mod.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hmod_zero ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := hmod_zero ε hε
    refine ⟨N0, fun L hL => ?_⟩
    have hbd := (hx (evalInt (P j) n) j L).2.2.2
    have hlt := hN0 L hL
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (symModulus_nonneg F ⊤ (f j) _)] at hlt
    change dist (shellApprox F (f j) L (iterEquiv T (evalInt (P j) n) x))
      (f j (iterEquiv T (evalInt (P j) n) x)) < ε
    rw [dist_comm, dist_eq_norm]
    exact hbd.trans_lt hlt
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun L => ?_)
      ((summable_scaleBeta F hf hMf0).mul_left ((k * 2 ^ k : ℝ) * (2 * Mf) ^ (k - 1)))
    calc
      ‖∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x‖
        ≤ ∑ i : Fin k, ‖∑ S ∈ elemSets k i, elemProd F P f L i S n x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ∑ S ∈ elemSets k i, ‖elemProd F P f L i S n x‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ∑ _S ∈ elemSets k i, ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ => hprod_bound L i S n
      _ ≤ ((k * 2 ^ k : ℝ) * (2 * Mf) ^ (k - 1)) * scaleBeta F f Mf L := by
        have hcard_S : ∀ i : Fin k, ((elemSets k i).card : ℝ) ≤ (2 ^ k : ℝ) := by
          intro i
          have h1 : (elemSets k i).card ≤ (Finset.univ : Finset (Fin k)).powerset.card :=
            Finset.card_filter_le _ _
          have h2 : (Finset.univ : Finset (Fin k)).powerset.card = 2 ^ k := by simp
          exact_mod_cast (h1.trans_eq h2)
        have hconst_nonneg : 0 ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L :=
          mul_nonneg (pow_nonneg (by linarith) _) (scaleBeta_nonneg F f hMf0 L)
        calc
          (∑ i : Fin k, ∑ _S ∈ elemSets k i, ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L))
            = ∑ i : Fin k, ((elemSets k i).card : ℝ) * ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) := by
              simp
          _ ≤ ∑ _i : Fin k, (2 ^ k : ℝ) * ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcard_S i) hconst_nonneg
          _ = ((k * 2 ^ k : ℝ) * (2 * Mf) ^ (k - 1)) * scaleBeta F f Mf L := by
              simp
              ring

/-! ### Stage 2: 1D Polynomial Phase Net, Far-Range Martingale Peeling, and Azuma Bound -/

private def polyToMv1 (Q : Polynomial ℝ) : MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) Q

private lemma polyToMv1_eval (Q : Polynomial ℝ) (t : ℝ) :
    MvPolynomial.eval (fun _ : Fin 1 => t) (polyToMv1 Q) = Q.eval t := by
  change (MvPolynomial.aeval (fun _ : Fin 1 => t))
    ((Polynomial.aeval (MvPolynomial.X (0 : Fin 1))) Q) = (Polynomial.aeval (R := ℝ) t) Q
  have hhom : (MvPolynomial.aeval (fun _ : Fin 1 => t)).comp
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))) = Polynomial.aeval (R := ℝ) t := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun hhom Q

private lemma polyToMv1_totalDegree_le (Q : Polynomial ℝ) :
    (polyToMv1 Q).totalDegree ≤ Q.natDegree := by
  have hsum : polyToMv1 Q =
      ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * (MvPolynomial.X (0 : Fin 1)) ^ m := by
    unfold polyToMv1
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    simp [map_sum]
  rw [hsum]
  refine (MvPolynomial.totalDegree_finsetSum Q.support _).trans ?_
  refine Finset.sup_le fun m hm => ?_
  have hm_le : m ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp m hm
  calc
    (MvPolynomial.C (Q.coeff m) * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ m).totalDegree
      ≤ (MvPolynomial.C (Q.coeff m) : MvPolynomial (Fin 1) ℝ).totalDegree +
          ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ m).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + m * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact add_le_add le_rfl
          (MvPolynomial.totalDegree_pow (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) m)
    _ ≤ m := by
        rw [MvPolynomial.totalDegree_X (R := ℝ)]
        omega
    _ ≤ Q.natDegree := hm_le

private lemma exists_poly_net_1d (d R : ℕ) (hR : 1 ≤ R) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ 𝒩 : Finset (MvPolynomial (Fin 1) ℝ),
      (𝒩.card : ℝ) ≤
        (1 + 4 * Real.pi * ((d + 1 : ℕ) : ℝ) * (R : ℝ) ^ d / δ) ^ (d + 1) ∧
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ∃ Q' ∈ 𝒩, ∀ n : ℕ, n ≤ R →
          ‖ePhase (Q.eval (n : ℝ)) -
            ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q')‖ ≤ δ := by
  obtain ⟨𝒩, _, hcard, hnet⟩ := lemma_2_2_b (d := 1) (p := d) (R := R) le_rfl hR hδ0 hδ1
  rw [Nat.choose_one_right (d + 1)] at hcard
  refine ⟨𝒩, hcard, fun Q hQd => ?_⟩
  obtain ⟨Q', hQ'mem, hQ'approx⟩ :=
    hnet (polyToMv1 Q) ((polyToMv1_totalDegree_le Q).trans hQd)
  refine ⟨Q', hQ'mem, fun n hn => ?_⟩
  let nvec : Fin 1 → ℤ := fun _ => (n : ℤ)
  have hnorm : linfNormZd nvec ≤ R := by
    unfold linfNormZd
    refine Finset.sup_le fun _ _ => ?_
    simpa [nvec] using hn
  have h1 := hQ'approx nvec hnorm
  have heval : MvPolynomial.eval (fun q : Fin 1 => (nvec q : ℝ)) (polyToMv1 Q) = Q.eval (n : ℝ) := by
    simpa [nvec] using polyToMv1_eval Q (n : ℝ)
  have heval' : MvPolynomial.eval (fun q : Fin 1 => (nvec q : ℝ)) Q' =
      MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q' := by
    simp [nvec]
  rwa [heval, heval'] at h1

/-- Bridge from `AEStronglyMeasurable[ℱ j]` martingale differences to `lemma_2_2_a`. -/
private lemma azuma_of_ae_measurable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {J : ℕ}
    {d_raw : ℕ → Ω → ℂ} {c : ℕ → ℝ}
    (hmeas : ∀ j ∈ Finset.Icc 1 J, AEStronglyMeasurable[ℱ j] (d_raw j) P)
    (hzero : ∀ j ∈ Finset.Icc 1 J, P[d_raw j | ℱ (j - 1)] =ᵐ[P] 0)
    (hc_nonneg : ∀ j ∈ Finset.Icc 1 J, 0 ≤ c j)
    (hbound : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, ‖d_raw j ω‖ ≤ c j)
    (hσ : 0 < ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2)
    {η : ℝ} (hη : 0 < η) :
    P { ω | η < ‖∑ j ∈ Finset.Icc 1 J, d_raw j ω‖ } ≤
      ENNReal.ofReal (4 * Real.exp (-(η ^ 2) / (4 * ∑ j ∈ Finset.Icc 1 J, (c j) ^ 2))) := by
  let d : ℕ → Ω → ℂ := fun j =>
    if hj : j ∈ Finset.Icc 1 J then (hmeas j hj).mk (d_raw j) else 0
  have hd_eq : ∀ j ∈ Finset.Icc 1 J, d_raw j =ᵐ[P] d j := by
    intro j hj
    dsimp [d]
    simp only [hj, ↓reduceDIte]
    exact (hmeas j hj).ae_eq_mk
  have hd_meas : ∀ j ∈ Finset.Icc 1 J, StronglyMeasurable[ℱ j] (d j) := by
    intro j hj
    dsimp [d]
    simp only [hj, ↓reduceDIte]
    exact (hmeas j hj).stronglyMeasurable_mk
  have hd_zero : ∀ j ∈ Finset.Icc 1 J, P[d j | ℱ (j - 1)] =ᵐ[P] 0 := by
    intro j hj
    exact (condExp_congr_ae (hd_eq j hj).symm).trans (hzero j hj)
  have hd_bd : ∀ j ∈ Finset.Icc 1 J, ∀ᵐ ω ∂P, ‖d j ω‖ ≤ c j := by
    intro j hj
    filter_upwards [hbound j hj, hd_eq j hj] with ω h1 h2
    rwa [← h2]
  have hsum_ae : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 J, d_raw j ω = d j ω := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ Finset.Icc 1 J
    · filter_upwards [hd_eq j hj] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun _ h => (hj h).elim
  have hset_ae :
      ({ ω | η < ‖∑ j ∈ Finset.Icc 1 J, d_raw j ω‖ } : Set Ω) =ᵐ[P]
        { ω | η < ‖∑ j ∈ Finset.Icc 1 J, d j ω‖ } := by
    filter_upwards [hsum_ae] with ω hω
    have hsum_eq : (∑ j ∈ Finset.Icc 1 J, d_raw j ω) = ∑ j ∈ Finset.Icc 1 J, d j ω :=
      Finset.sum_congr rfl fun j hj => hω j hj
    simp [hsum_eq]
  rw [measure_congr hset_ae]
  exact lemma_2_2_a hd_meas hd_zero hc_nonneg hd_bd hσ hη

private lemma residue_filter_eq_image (r R DL b : ℕ) (hDL : 0 < DL) (hb : b < DL)
    (hRb : 2 ^ r + b ≤ R) :
    let M : ℕ := (R - (2 ^ r + b)) / DL
    (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b) =
      (Finset.range (M + 1)).image (fun m => 2 ^ r + b + m * DL) := by
  intro M
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hn1, hn2⟩, hmod⟩
    let m : ℕ := (n - 2 ^ r) / DL
    have hdiv : (n - 2 ^ r) % DL + DL * m = n - 2 ^ r := Nat.mod_add_div (n - 2 ^ r) DL
    have hn_eq : 2 ^ r + b + m * DL = n := by
      rw [hmod, mul_comm] at hdiv
      omega
    have hm_le : m ≤ M := by
      dsimp [M]
      rw [Nat.le_div_iff_mul_le hDL]
      omega
    exact ⟨m, Nat.lt_succ_of_le hm_le, hn_eq⟩
  · rintro ⟨m, hm, rfl⟩
    have hm_le : m ≤ M := Nat.le_of_lt_succ hm
    have hmul : m * DL ≤ R - (2 ^ r + b) :=
      (Nat.mul_le_mul_right DL hm_le).trans (Nat.div_mul_le_self _ _)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsub : (2 ^ r + b + m * DL) - 2 ^ r = b + m * DL := by omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private lemma azuma_exponent_lower_bound (L r : ℕ) (hr : 2 * L + 2 ≤ r)
    {Abeta σ_sq : ℝ} (hAbeta : 0 < Abeta) (hσ_pos : 0 < σ_sq)
    (hσ_le : σ_sq ≤ Abeta ^ 2 * (2 / ((2 ^ r : ℝ) * ((2 ^ (L + 1) + 1 : ℕ) : ℝ)))) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let η : ℝ := (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) * Abeta
    let lam : ℝ := η / (4 * (DL : ℝ))
    (2 : ℝ) ^ ((r : ℝ) / 4) / 512 ≤ (lam ^ 2) / (4 * σ_sq) := by
  have _ := hAbeta
  intro DL η lam
  have hDL_pos : (0 : ℝ) < (DL : ℝ) := by dsimp [DL]; positivity
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have h4σ_pos : (0 : ℝ) < 4 * σ_sq := by positivity
  rw [le_div_iff₀ h4σ_pos]
  have hDL_le : (DL : ℝ) ≤ 4 * (2 ^ L : ℝ) := by
    dsimp [DL]
    have h1 : (1 : ℝ) ≤ (2 ^ L : ℝ) := by
      exact_mod_cast (Nat.one_le_two_pow (n := L))
    push_cast
    rw [pow_succ]
    linarith
  have hexp_le : (r : ℝ) / 4 + ((L : ℝ) - (r : ℝ)) ≤ -(((r : ℝ) - (L : ℝ)) / 2) := by
    have h2L : 2 * (L : ℝ) ≤ (r : ℝ) := by
      have : 2 * L ≤ r := by omega
      exact_mod_cast this
    linarith
  have hrpow_le :
      (2 : ℝ) ^ ((r : ℝ) / 4) * ((2 ^ L : ℝ) / (2 ^ r : ℝ)) ≤
        ((2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4))) ^ 2 := by
    have h1 : (2 ^ L : ℝ) / (2 ^ r : ℝ) = (2 : ℝ) ^ ((L : ℝ) - (r : ℝ)) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast]
    have h2 : ((2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4))) ^ 2 =
        (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 2)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  calc
    ((2 : ℝ) ^ ((r : ℝ) / 4) / 512) * (4 * σ_sq)
      ≤ ((2 : ℝ) ^ ((r : ℝ) / 4) / 512) *
          (4 * (Abeta ^ 2 * (2 / ((2 ^ r : ℝ) * (DL : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ_le (by norm_num)) (by positivity)
    _ = ((2 : ℝ) ^ ((r : ℝ) / 4) / (2 ^ r : ℝ)) *
          ((4 * (DL : ℝ)) / (256 * (DL : ℝ) ^ 2)) * Abeta ^ 2 := by
        field_simp
        ring
    _ ≤ ((2 : ℝ) ^ ((r : ℝ) / 4) / (2 ^ r : ℝ)) *
          ((4 * (4 * (2 ^ L : ℝ))) / (256 * (DL : ℝ) ^ 2)) * Abeta ^ 2 := by
        have hnum : (4 * (DL : ℝ)) / (256 * (DL : ℝ) ^ 2) ≤
            (4 * (4 * (2 ^ L : ℝ))) / (256 * (DL : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ ((r : ℝ) / 4) * ((2 ^ L : ℝ) / (2 ^ r : ℝ))) *
          (Abeta ^ 2 / (16 * (DL : ℝ) ^ 2)) := by
        field_simp
        ring
    _ ≤ (((2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4))) ^ 2) *
          (Abeta ^ 2 / (16 * (DL : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hrpow_le (by positivity)
    _ = lam ^ 2 := by
        dsimp [lam, η]
        ring

/-- Azuma concentration on a single residue slice `{n ∈ [2^r, R] : (n - 2^r) % D_L = b}`. -/
private lemma azuma_residue_slice_bound {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T)
    {k : ℕ} {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    {K : ℤ → ℂ} {CK1 : ℝ} (hCK1 : 1 ≤ CK1)
    (hK : ∀ n : ℤ, n ≠ 0 → ‖K n‖ ≤ CK1 / |(n : ℝ)|)
    {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf)
    (hae_prod : ∀ᵐ x ∂μ, ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S → ∀ n : ℤ,
      ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L)
    (L r : ℕ) (hr_quad : 2 * L + 2 ≤ r) (hr_n0 : n0 ≤ 2 ^ r)
    (hr_sep : (4 / c0) * (2 ^ L : ℝ) ≤ (2 ^ r : ℝ))
    (hβ : 0 < scaleBeta F f Mf L)
    (i : Fin k) (S : Finset (Fin k)) (hi : i ∈ S)
    (φ : ℕ → ℝ) (R : ℕ) (hR : 2 ^ r ≤ R) (b : ℕ) (hb : b < 2 ^ (L + 1) + 1) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let A : ℝ := CK1 * (2 * Mf) ^ (k - 1)
    let η : ℝ := (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) * (A * scaleBeta F f Mf L)
    let lam : ℝ := η / (4 * (DL : ℝ))
    μ { x | lam < ‖∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
        K (n : ℤ) * ePhase (φ n) * elemProd F P f L i S (n : ℤ) x‖ } ≤
      ENNReal.ofReal (4 * Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512))) := by
  have _ := hR
  intro DL A η lam
  have hDL_pos_nat : 0 < DL := by dsimp [DL]; positivity
  have hDL_pos : (0 : ℝ) < (DL : ℝ) := by exact_mod_cast hDL_pos_nat
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hAbeta_pos : 0 < A * scaleBeta F f Mf L := mul_pos hA_pos hβ
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hlam_pos : 0 < lam := div_pos hη_pos (by positivity)
  by_cases hRb : 2 ^ r + b ≤ R
  · let M : ℕ := (R - (2 ^ r + b)) / DL
    let nm : ℕ → ℕ := fun m => 2 ^ r + b + m * DL
    let α : ℕ → ℂ := fun m => K (nm m : ℤ) * ePhase (φ (nm m))
    let Y : ℕ → X → ℂ := fun m x => elemProd F P f L i S (nm m : ℤ) x
    have hslice_eq : ∀ x : X,
        (∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
          K (n : ℤ) * ePhase (φ n) * elemProd F P f L i S (n : ℤ) x) =
          ∑ m ∈ Finset.range (M + 1), α m * Y m x := by
      intro x
      rw [residue_filter_eq_image r R DL b hDL_pos_nat hb hRb]
      refine Finset.sum_image fun m₁ _ m₂ _ hEq => ?_
      change 2 ^ r + b + m₁ * DL = 2 ^ r + b + m₂ * DL at hEq
      have hmul : m₁ * DL = m₂ * DL := by omega
      exact Nat.eq_of_mul_eq_mul_right hDL_pos_nat hmul
    simp_rw [hslice_eq]
    have hnm_pos : ∀ m : ℕ, 0 < nm m := fun m => by
      dsimp [nm]
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have hα_bd : ∀ m : ℕ, ‖α m‖ ≤ CK1 / (nm m : ℝ) := by
      intro m
      dsimp [α]
      rw [norm_mul, ePhase_norm, mul_one]
      have hne : (nm m : ℤ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (hnm_pos m))
      have h1 := hK (nm m : ℤ) hne
      have habs : |((nm m : ℤ) : ℝ)| = (nm m : ℝ) := by
        push_cast
        exact abs_of_pos (by exact_mod_cast hnm_pos m)
      rwa [habs] at h1
    have hY_term_bd : ∀ m : ℕ, ∀ᵐ x ∂μ,
        ‖α m * Y m x‖ ≤ (A * scaleBeta F f Mf L) / (nm m : ℝ) := by
      intro m
      filter_upwards [hae_prod] with x hx
      rw [norm_mul]
      have h1 := hα_bd m
      have h2 := hx L i S hi (nm m : ℤ)
      calc
        ‖α m‖ * ‖Y m x‖
          ≤ (CK1 / (nm m : ℝ)) * ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (A * scaleBeta F f Mf L) / (nm m : ℝ) := by
            dsimp [A]
            ring
    have hS_ne : S.Nonempty := ⟨i, hi⟩
    let m_max : Fin k := (S.image σ.symm).max' (hS_ne.image σ.symm)
    let jstar : Fin k := σ m_max
    have hjstar : jstar ∈ S := by
      have hmem : m_max ∈ S.image σ.symm := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨j, hjS, hEq⟩
      have : jstar = j := by
        dsimp [jstar]
        rw [← hEq, Equiv.apply_symm_apply]
      rwa [this]
    have hjmax : ∀ j ∈ S, σ.symm j ≤ σ.symm jstar := by
      intro j hjS
      dsimp [jstar]
      rw [Equiv.symm_apply_apply]
      exact Finset.le_max' (S.image σ.symm) (σ.symm j) (Finset.mem_image_of_mem _ hjS)
    have hpeel_props := elemFactor_peel_props F hf L i S hi
    have hpeel := lemma_3_2_peel_comm hT F n0 c0 σ hc0 hmono hsep L (2 ^ r) hr_n0
      (by simpa using hr_sep) S hS_ne jstar hjstar hjmax (elemFactor F f L i S)
      hpeel_props.1 hpeel_props.2.1 hpeel_props.2.2 b
    let a : ℕ → ℤ := fun m => evalInt (P jstar) (nm m : ℤ)
    have hY_mz : ∀ m : ℕ,
        AEStronglyMeasurable[F.sigma (a m + (2 ^ L : ℤ))] (Y m) μ ∧
        μ[Y m | F.sigma (a m - (2 ^ L : ℤ))] =ᵐ[μ] 0 := hpeel.1
    have ha_le_self : ∀ m : ℕ, F.sigma (a m - (2 ^ L : ℤ)) ≤ F.sigma (a m + (2 ^ L : ℤ)) := by
      intro m
      apply F.mono
      have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
      omega
    let σ_sq : ℝ := ∑ m ∈ Finset.range (M + 1), ((A * scaleBeta F f Mf L) / (nm m : ℝ)) ^ 2
    have hσ_pos : 0 < σ_sq := by
      dsimp [σ_sq]
      rw [Finset.sum_range_succ']
      have h0_pos : 0 < ((A * scaleBeta F f Mf L) / (nm 0 : ℝ)) ^ 2 := by
        have : (0 : ℝ) < (nm 0 : ℝ) := by exact_mod_cast hnm_pos 0
        positivity
      have hrest : 0 ≤ ∑ k ∈ Finset.range M, ((A * scaleBeta F f Mf L) / (nm (k + 1) : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hσ_le : σ_sq ≤
        (A * scaleBeta F f Mf L) ^ 2 * (2 / ((2 ^ r : ℝ) * (DL : ℝ))) := by
      have heq : σ_sq =
          (A * scaleBeta F f Mf L) ^ 2 *
            ∑ m ∈ Finset.range (M + 1), (1 / (nm m : ℝ) ^ 2) := by
        dsimp [σ_sq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (inv_sq_res_sum_le L r b M hr_quad) (by positivity)
    have hexp_bd :
        ENNReal.ofReal (4 * Real.exp (-(lam ^ 2) / (4 * σ_sq))) ≤
          ENNReal.ofReal (4 * Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512))) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hlow := azuma_exponent_lower_bound L r hr_quad hAbeta_pos hσ_pos hσ_le
      have hrew : -(lam ^ 2) / (4 * σ_sq) = -((lam ^ 2) / (4 * σ_sq)) := neg_div _ _
      rw [hrew]
      linarith
    rcases hmono jstar with hinc | hdec
    · -- Case A: P_{j*} strictly increasing
      let fseq : ℕ → MeasurableSpace X := fun j =>
        match j with
        | 0 => F.sigma (a 0 - (2 ^ L : ℤ))
        | m + 1 => F.sigma (a m + (2 ^ L : ℤ))
      have hfseq_step : ∀ j : ℕ, fseq j ≤ fseq (j + 1) := by
        intro j
        cases j with
        | zero => exact ha_le_self 0
        | succ m =>
          exact (hpeel.2.1 hinc (m + 1) (Nat.succ_pos m)).trans (ha_le_self (m + 1))
      let ℱ : Filtration ℕ m0 :=
        { seq := fseq
          mono' := monotone_nat_of_le_succ hfseq_step
          le' := fun j => by cases j <;> exact F.le_ambient _ }
      let d_raw : ℕ → X → ℂ := fun j =>
        if j = 0 then 0 else fun x => α (j - 1) * Y (j - 1) x
      let c : ℕ → ℝ := fun j =>
        if j = 0 then 0 else (A * scaleBeta F f Mf L) / (nm (j - 1) : ℝ)
      have hsum_d : ∀ x : X,
          (∑ m ∈ Finset.range (M + 1), α m * Y m x) =
            ∑ j ∈ Finset.Icc 1 (M + 1), d_raw j x := by
        intro x
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_Icc]
          omega
        · intro m₁ _ m₂ _ h; omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; simp [d_raw]
      have hsum_c : (∑ j ∈ Finset.Icc 1 (M + 1), (c j) ^ 2) = σ_sq := by
        symm
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; simp [c]
      simp_rw [hsum_d]
      refine (azuma_of_ae_measurable (ℱ := ℱ) (J := M + 1) (d_raw := d_raw) (c := c)
        ?_ ?_ ?_ ?_ (by rwa [hsum_c]) hlam_pos).trans ?_
      · intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_ne : j ≠ 0 := by omega
        have hEq : ℱ j = F.sigma (a (j - 1) + (2 ^ L : ℤ)) := by
          cases j with
          | zero => contradiction
          | succ m => rfl
        have hd_j : d_raw j = fun x => α (j - 1) * Y (j - 1) x := by
          dsimp [d_raw]; simp only [hj_ne, ↓reduceIte]
        rw [hd_j, hEq]
        exact (hY_mz (j - 1)).1.const_mul (α (j - 1))
      · intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_ne : j ≠ 0 := by omega
        have hd_j : d_raw j = (α (j - 1)) • Y (j - 1) := by
          dsimp [d_raw]; simp only [hj_ne, ↓reduceIte]; rfl
        rw [hd_j]
        have hsub : ℱ (j - 1) ≤ F.sigma (a (j - 1) - (2 ^ L : ℤ)) := by
          cases j with
          | zero => contradiction
          | succ m =>
            cases m with
            | zero => exact le_rfl
            | succ m' => exact hpeel.2.1 hinc (m' + 1) (Nat.succ_pos m')
        have hY0 : μ[Y (j - 1) | ℱ (j - 1)] =ᵐ[μ] 0 := by
          have htower :
              μ[μ[Y (j - 1) | F.sigma (a (j - 1) - (2 ^ L : ℤ))] | ℱ (j - 1)] =ᵐ[μ]
                μ[Y (j - 1) | ℱ (j - 1)] :=
            condExp_condExp_of_le hsub (F.le_ambient _)
          calc
            μ[Y (j - 1) | ℱ (j - 1)]
              =ᵐ[μ] μ[μ[Y (j - 1) | F.sigma (a (j - 1) - (2 ^ L : ℤ))] | ℱ (j - 1)] := htower.symm
            _ =ᵐ[μ] μ[(0 : X → ℂ) | ℱ (j - 1)] := condExp_congr_ae (hY_mz (j - 1)).2
            _ =ᵐ[μ] 0 := by simp
        calc
          μ[(α (j - 1)) • Y (j - 1) | ℱ (j - 1)]
            =ᵐ[μ] (α (j - 1)) • μ[Y (j - 1) | ℱ (j - 1)] := condExp_smul (α (j - 1)) _ _
          _ =ᵐ[μ] (α (j - 1)) • (0 : X → ℂ) := hY0.const_smul (α (j - 1))
          _ =ᵐ[μ] 0 := by simp
      · intro j hj
        have hj_ne : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        dsimp [c]
        simp only [hj_ne, ↓reduceIte]
        have : (0 : ℝ) < (nm (j - 1) : ℝ) := by exact_mod_cast hnm_pos (j - 1)
        positivity
      · intro j hj
        have hj_ne : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        have hd_j : d_raw j = fun x => α (j - 1) * Y (j - 1) x := by
          dsimp [d_raw]; simp only [hj_ne, ↓reduceIte]
        have hc_j : c j = (A * scaleBeta F f Mf L) / (nm (j - 1) : ℝ) := by
          dsimp [c]; simp only [hj_ne, ↓reduceIte]
        rw [hd_j, hc_j]
        exact hY_term_bd (j - 1)
      · rwa [hsum_c]
    · -- Case B: P_{j*} strictly decreasing (reversed order m = M + 1 - j)
      let fseq : ℕ → MeasurableSpace X := fun j =>
        if j = 0 then F.sigma (a M - (2 ^ L : ℤ))
        else if j ≤ M + 1 then F.sigma (a (M + 1 - j) + (2 ^ L : ℤ))
        else F.sigma (a 0 + (2 ^ L : ℤ))
      have hfseq_step : ∀ j : ℕ, fseq j ≤ fseq (j + 1) := by
        intro j
        by_cases hj0 : j = 0
        · subst hj0
          have hf0 : fseq 0 = F.sigma (a M - (2 ^ L : ℤ)) := rfl
          have hf1 : fseq 1 = F.sigma (a M + (2 ^ L : ℤ)) := by
            dsimp [fseq]
          rw [hf0, hf1]
          exact ha_le_self M
        · by_cases hjM : j ≤ M
          · have hj1 : 1 ≤ j := by omega
            have hj_le1 : j ≤ M + 1 := by omega
            have hj1_le : j + 1 ≤ M + 1 := by omega
            dsimp [fseq]
            simp only [hj0, hj_le1, hj1_le, ↓reduceIte]
            have hidx1 : M + 1 - j = M - (j - 1) := by omega
            have hidx2 : M + 1 - (j + 1) = M - j := by omega
            rw [hidx1, hidx2]
            exact (hpeel.2.2 hdec M j hj1 hjM).trans (ha_le_self (M - j))
          · have hj1_nle : ¬(j + 1 ≤ M + 1) := by omega
            by_cases hjeq : j = M + 1
            · subst hjeq
              have hf1 : fseq (M + 1) = F.sigma (a 0 + (2 ^ L : ℤ)) := by
                dsimp [fseq]
                simp
              have hf2 : fseq (M + 1 + 1) = F.sigma (a 0 + (2 ^ L : ℤ)) := by
                dsimp [fseq]
                simp
              rw [hf1, hf2]
            · have hj_nle : ¬(j ≤ M + 1) := by omega
              dsimp [fseq]
              simp only [hj0, hj_nle, hj1_nle, ↓reduceIte, le_refl]
      let ℱ : Filtration ℕ m0 :=
        { seq := fseq
          mono' := monotone_nat_of_le_succ hfseq_step
          le' := fun j => by
            dsimp [fseq]
            split_ifs <;> exact F.le_ambient _ }
      let d_raw : ℕ → X → ℂ := fun j =>
        if 1 ≤ j ∧ j ≤ M + 1 then (fun x => α (M + 1 - j) * Y (M + 1 - j) x) else 0
      let c : ℕ → ℝ := fun j =>
        if 1 ≤ j ∧ j ≤ M + 1 then (A * scaleBeta F f Mf L) / (nm (M + 1 - j) : ℝ) else 0
      have hsum_d : ∀ x : X,
          (∑ m ∈ Finset.range (M + 1), α m * Y m x) =
            ∑ j ∈ Finset.Icc 1 (M + 1), d_raw j x := by
        intro x
        refine Finset.sum_bij (fun m _ => M + 1 - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ hm₁ m₂ hm₂ h
          rw [Finset.mem_range] at hm₁ hm₂
          omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨M + 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          rw [Finset.mem_range] at hm
          have hcond : 1 ≤ M + 1 - m ∧ M + 1 - m ≤ M + 1 := by omega
          have hrev : M + 1 - (M + 1 - m) = m := by omega
          have hd_m : d_raw (M + 1 - m) = fun y => α m * Y m y := by
            dsimp [d_raw]; simp only [hcond.1, hcond.2, and_self, ↓reduceIte, hrev]
          rw [hd_m]
      have hsum_c : (∑ j ∈ Finset.Icc 1 (M + 1), (c j) ^ 2) = σ_sq := by
        symm
        refine Finset.sum_bij (fun m _ => M + 1 - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨M + 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          rw [Finset.mem_range] at hm
          have hcond : 1 ≤ M + 1 - m ∧ M + 1 - m ≤ M + 1 := by omega
          have hrev : M + 1 - (M + 1 - m) = m := by omega
          dsimp [c]
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte, hrev]
      simp_rw [hsum_d]
      refine (azuma_of_ae_measurable (ℱ := ℱ) (J := M + 1) (d_raw := d_raw) (c := c)
        ?_ ?_ ?_ ?_ (by rwa [hsum_c]) hlam_pos).trans ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hj_ne : j ≠ 0 := by omega
        have hEq : ℱ j = F.sigma (a (M + 1 - j) + (2 ^ L : ℤ)) := by
          change fseq j = _
          dsimp [fseq]
          simp only [hj_ne, hj'.2, ↓reduceIte]
        have hd_j : d_raw j = fun x => α (M + 1 - j) * Y (M + 1 - j) x := by
          dsimp [d_raw]; simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
        rw [hd_j, hEq]
        exact (hY_mz (M + 1 - j)).1.const_mul (α (M + 1 - j))
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hd_j : d_raw j = (α (M + 1 - j)) • Y (M + 1 - j) := by
          dsimp [d_raw]; simp only [hj'.1, hj'.2, and_self, ↓reduceIte]; rfl
        rw [hd_j]
        have hsub : ℱ (j - 1) ≤ F.sigma (a (M + 1 - j) - (2 ^ L : ℤ)) := by
          change fseq (j - 1) ≤ _
          by_cases hj1 : j = 1
          · subst hj1
            dsimp [fseq]
            simp
          · have hjm1_ne : j - 1 ≠ 0 := by omega
            have hjm1_le : j - 1 ≤ M + 1 := by omega
            dsimp [fseq]
            simp only [hjm1_ne, hjm1_le, ↓reduceIte]
            let q : ℕ := j - 1
            have hq1 : 1 ≤ q := by dsimp [q]; omega
            have hqM : q ≤ M := by dsimp [q]; omega
            have hidx1 : M + 1 - (j - 1) = M - (q - 1) := by dsimp [q]; omega
            have hidx2 : M + 1 - j = M - q := by dsimp [q]; omega
            rw [hidx1, hidx2]
            exact hpeel.2.2 hdec M q hq1 hqM
        have hY0 : μ[Y (M + 1 - j) | ℱ (j - 1)] =ᵐ[μ] 0 := by
          have htower :
              μ[μ[Y (M + 1 - j) | F.sigma (a (M + 1 - j) - (2 ^ L : ℤ))] | ℱ (j - 1)] =ᵐ[μ]
                μ[Y (M + 1 - j) | ℱ (j - 1)] :=
            condExp_condExp_of_le hsub (F.le_ambient _)
          calc
            μ[Y (M + 1 - j) | ℱ (j - 1)]
              =ᵐ[μ] μ[μ[Y (M + 1 - j) | F.sigma (a (M + 1 - j) - (2 ^ L : ℤ))] | ℱ (j - 1)] :=
                htower.symm
            _ =ᵐ[μ] μ[(0 : X → ℂ) | ℱ (j - 1)] := condExp_congr_ae (hY_mz (M + 1 - j)).2
            _ =ᵐ[μ] 0 := by simp
        calc
          μ[(α (M + 1 - j)) • Y (M + 1 - j) | ℱ (j - 1)]
            =ᵐ[μ] (α (M + 1 - j)) • μ[Y (M + 1 - j) | ℱ (j - 1)] :=
              condExp_smul (α (M + 1 - j)) _ _
          _ =ᵐ[μ] (α (M + 1 - j)) • (0 : X → ℂ) := hY0.const_smul (α (M + 1 - j))
          _ =ᵐ[μ] 0 := by simp
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        dsimp [c]
        simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
        have : (0 : ℝ) < (nm (M + 1 - j) : ℝ) := by exact_mod_cast hnm_pos (M + 1 - j)
        positivity
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hd_j : d_raw j = fun x => α (M + 1 - j) * Y (M + 1 - j) x := by
          dsimp [d_raw]; simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
        have hc_j : c j = (A * scaleBeta F f Mf L) / (nm (M + 1 - j) : ℝ) := by
          dsimp [c]; simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
        rw [hd_j, hc_j]
        exact hY_term_bd (M + 1 - j)
      · rwa [hsum_c]
  · -- Empty residue slice when R < 2^r + b
    have hempty : (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hlt : n - 2 ^ r < DL := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have hset :
        ({ x | lam < ‖∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
          K (n : ℤ) * ePhase (φ n) * elemProd F P f L i S (n : ℤ) x‖ } : Set X) = ∅ := by
      ext x
      simp [hempty, not_lt.mpr (le_of_lt hlam_pos)]
    rw [hset, measure_empty]
    simp

/-! ### Stage 3: Dyadic Block Bad Events, Borel–Cantelli, and Positive Carleson Theorem -/

private def blockProbBound (d r : ℕ) : ℝ :=
  4 * (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) *
    (2 : ℝ) ^ (((d + 1) ^ 2 + 2) * (r + 1)) *
    Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512))

private lemma blockProbBound_nonneg (d r : ℕ) : 0 ≤ blockProbBound d r := by
  unfold blockProbBound
  positivity

private lemma exists_dyadic_block_bad_event {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T)
    {k : ℕ} {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    {K : ℤ → ℂ} {CK1 : ℝ} (hCK1 : 1 ≤ CK1)
    (hK : ∀ n : ℤ, n ≠ 0 → ‖K n‖ ≤ CK1 / |(n : ℝ)|)
    {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf)
    (Ω_base : Set X) (hΩ_ae : ∀ᵐ x ∂μ, x ∈ Ω_base)
    (hΩ_prod : ∀ x ∈ Ω_base, ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S → ∀ n : ℤ,
      ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L)
    (d L r : ℕ) (hr_quad : 2 * L + 2 ≤ r) (hr_n0 : n0 ≤ 2 ^ r)
    (hr_sep : (4 / c0) * (2 ^ L : ℝ) ≤ (2 ^ r : ℝ))
    (i : Fin k) (S : Finset (Fin k)) (hi : i ∈ S) :
    let A : ℝ := CK1 * (2 * Mf) ^ (k - 1)
    let η : ℝ := (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) * (A * scaleBeta F f Mf L)
    ∃ E : Set X,
      μ E ≤ ENNReal.ofReal (blockProbBound d r) ∧
      ∀ x ∈ Ω_base, x ∉ E →
        ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 ≤ 2 ^ (r + 1) - 1 →
          ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ ≤ η := by
  intro A η
  have hMf0 : 0 ≤ Mf := by linarith
  have hβ_nn : 0 ≤ scaleBeta F f Mf L := scaleBeta_nonneg F f hMf0 L
  by_cases hβ0 : scaleBeta F f Mf L = 0
  · refine ⟨∅, by simp, fun x hx _ R1 R2 _ _ _ Q _ => ?_⟩
    have hη0 : η = 0 := by dsimp [η]; rw [hβ0]; ring
    rw [hη0]
    calc
      ‖∑ n ∈ Finset.Icc R1 R2,
          K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖
        ≤ ∑ n ∈ Finset.Icc R1 R2,
            ‖K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc R1 R2, (0 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_mul]
          have hw0 : ‖elemProd F P f L i S (n : ℤ) x‖ ≤ 0 := by
            simpa [hβ0] using hΩ_prod x hx L i S hi (n : ℤ)
          have hw_eq : ‖elemProd F P f L i S (n : ℤ) x‖ = 0 :=
            le_antisymm hw0 (norm_nonneg _)
          rw [hw_eq, mul_zero]
      _ = 0 := by simp
  · have hβ_pos : 0 < scaleBeta F f Mf L := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
    let DL : ℕ := 2 ^ (L + 1) + 1
    have hDL_pos_nat : 0 < DL := by dsimp [DL]; positivity
    have hDL_pos : (0 : ℝ) < (DL : ℝ) := by exact_mod_cast hDL_pos_nat
    let δ : ℝ := (1 / 8 : ℝ) * (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4))
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    have hδ1 : δ < 1 := by
      have hLr : (L : ℝ) ≤ (r : ℝ) := by
        have : L ≤ r := by omega
        exact_mod_cast this
      have hexp_nonpos : -(((r : ℝ) - (L : ℝ)) / 4) ≤ 0 := by linarith
      have hrpow_le1 : (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_nonpos
      dsimp [δ]
      linarith
    obtain ⟨𝒩, hcard, hnet⟩ :=
      exists_poly_net_1d d (2 ^ (r + 1)) Nat.one_le_two_pow hδ0 hδ1
    let lam : ℝ := η / (4 * (DL : ℝ))
    let Ir : Finset ℕ := Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1)
    let badSlice : MvPolynomial (Fin 1) ℝ → ℕ → ℕ → Set X := fun Q' R b =>
      { x | lam < ‖∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
          K (n : ℤ) * ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q') *
            elemProd F P f L i S (n : ℤ) x‖ }
    let E : Set X :=
      ⋃ Q' ∈ 𝒩, ⋃ R ∈ Ir, ⋃ b ∈ Finset.range DL, badSlice Q' R b
    have hae_prod : ∀ᵐ x ∂μ, ∀ (L' : ℕ) (i' : Fin k) (S' : Finset (Fin k)), i' ∈ S' → ∀ n : ℤ,
        ‖elemProd F P f L' i' S' n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L' := by
      filter_upwards [hΩ_ae] with x hx
      exact hΩ_prod x hx
    refine ⟨E, ?_, ?_⟩
    · -- Union bound on μ E
      let p0 : ℝ := 4 * Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512))
      have hp0_nn : 0 ≤ p0 := by dsimp [p0]; positivity
      have hslice_bd : ∀ Q' ∈ 𝒩, ∀ R ∈ Ir, ∀ b ∈ Finset.range DL,
          μ (badSlice Q' R b) ≤ ENNReal.ofReal p0 := by
        intro Q' _ R hR b hb
        have hR1 : 2 ^ r ≤ R := (Finset.mem_Icc.mp hR).1
        have hb1 : b < DL := Finset.mem_range.mp hb
        exact azuma_residue_slice_bound hT F n0 c0 σ hc0 hmono hsep hCK1 hK hf hMf1
          hae_prod L r hr_quad hr_n0 hr_sep hβ_pos i S hi
          (fun n => MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q') R hR1 b hb1
      have hIr_card : Ir.card = 2 ^ r := by
        dsimp [Ir]
        rw [Nat.card_Icc]
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      have hunion :
          μ E ≤ ENNReal.ofReal ((𝒩.card : ℝ) * (2 ^ r : ℝ) * (DL : ℝ) * p0) := by
        calc
          μ E ≤ ∑ Q' ∈ 𝒩, μ (⋃ R ∈ Ir, ⋃ b ∈ Finset.range DL, badSlice Q' R b) :=
            measure_biUnion_finset_le _ _
          _ ≤ ∑ Q' ∈ 𝒩, ∑ R ∈ Ir, μ (⋃ b ∈ Finset.range DL, badSlice Q' R b) :=
            Finset.sum_le_sum fun Q' _ => measure_biUnion_finset_le _ _
          _ ≤ ∑ Q' ∈ 𝒩, ∑ R ∈ Ir, ∑ b ∈ Finset.range DL, μ (badSlice Q' R b) :=
            Finset.sum_le_sum fun Q' _ => Finset.sum_le_sum fun R _ =>
              measure_biUnion_finset_le _ _
          _ ≤ ∑ _Q' ∈ 𝒩, ∑ _R ∈ Ir, ∑ _b ∈ Finset.range DL, ENNReal.ofReal p0 :=
            Finset.sum_le_sum fun Q' hQ' => Finset.sum_le_sum fun R hR =>
              Finset.sum_le_sum fun b hb => hslice_bd Q' hQ' R hR b hb
          _ = (𝒩.card : ℝ≥0∞) * ((Ir.card : ℝ≥0∞) * ((DL : ℝ≥0∞) * ENNReal.ofReal p0)) := by
            simp
          _ = ENNReal.ofReal ((𝒩.card : ℝ) * (2 ^ r : ℝ) * (DL : ℝ) * p0) := by
            rw [hIr_card]
            have hc1 : (𝒩.card : ℝ≥0∞) = ENNReal.ofReal (𝒩.card : ℝ) :=
              (ENNReal.ofReal_natCast 𝒩.card).symm
            have hc2 : ((2 ^ r : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ r : ℝ) := by
              rw [← ENNReal.ofReal_natCast (2 ^ r)]
              push_cast
              rfl
            have hc3 : (DL : ℝ≥0∞) = ENNReal.ofReal (DL : ℝ) :=
              (ENNReal.ofReal_natCast DL).symm
            rw [hc1, hc2, hc3,
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
      refine hunion.trans (ENNReal.ofReal_le_ofReal ?_)
      -- Bound (𝒩.card : ℝ) * 2^r * DL
      have hinv_δ : 1 / δ ≤ 8 * ((2 ^ (r + 1) : ℕ) : ℝ) := by
        have hEq : 1 / δ = 8 * (2 : ℝ) ^ (((r : ℝ) - (L : ℝ)) / 4) := by
          rw [div_eq_iff (ne_of_gt hδ0)]
          dsimp [δ]
          have hmul_rpow :
              (2 : ℝ) ^ (((r : ℝ) - (L : ℝ)) / 4) *
                (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
          calc
            (1 : ℝ) = 8 * (1 / 8 : ℝ) * 1 := by norm_num
            _ = 8 * (1 / 8 : ℝ) *
                  ((2 : ℝ) ^ (((r : ℝ) - (L : ℝ)) / 4) *
                    (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4))) := by rw [hmul_rpow]
            _ = 8 * (2 : ℝ) ^ (((r : ℝ) - (L : ℝ)) / 4) *
                  (1 / 8 * (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4))) := by ring
        rw [hEq]
        have hcast_pow : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
        rw [hcast_pow]
        have hexp : ((r : ℝ) - (L : ℝ)) / 4 ≤ ((r + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) L]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
      have hbase :
          1 + 4 * Real.pi * ((d + 1 : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ) ^ d / δ ≤
            (129 * ((d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((d + 1) * (r + 1)) := by
        have hpi : 4 * Real.pi ≤ 16 := by linarith [Real.pi_le_four]
        have hd1_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le d))
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d + 1) * (r + 1)) :=
          one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have h1_le : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d + 1) * (r + 1)) := by
          simpa using mul_le_mul hd1_ge1 hpow_ge1 (by norm_num) (by positivity)
        have hpow_eq :
            (((2 ^ (r + 1) : ℕ) : ℝ) ^ d) * ((2 ^ (r + 1) : ℕ) : ℝ) =
              (2 : ℝ) ^ ((d + 1) * (r + 1)) := by
          push_cast
          rw [← pow_mul, add_mul, one_mul, pow_add]
          ring
        have hterm2 :
            4 * Real.pi * ((d + 1 : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ) ^ d / δ ≤
              128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d + 1) * (r + 1)) := by
          rw [div_eq_mul_one_div]
          calc
            (4 * Real.pi * ((d + 1 : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ) ^ d) * (1 / δ)
              ≤ (16 * ((d + 1 : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ) ^ d) *
                  (8 * ((2 ^ (r + 1) : ℕ) : ℝ)) := by
                refine mul_le_mul ?_ hinv_δ (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hpi (by positivity)) (by positivity)
            _ = 128 * ((d + 1 : ℕ) : ℝ) *
                  ((((2 ^ (r + 1) : ℕ) : ℝ) ^ d) * ((2 ^ (r + 1) : ℕ) : ℝ)) := by ring
            _ = 128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d + 1) * (r + 1)) := by rw [hpow_eq]
        linarith
      have hcard_bd :
          (𝒩.card : ℝ) ≤
            (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) * (2 : ℝ) ^ ((d + 1) ^ 2 * (r + 1)) := by
        calc
          (𝒩.card : ℝ)
            ≤ (1 + 4 * Real.pi * ((d + 1 : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ) ^ d / δ) ^ (d + 1) :=
              hcard
          _ ≤ ((129 * ((d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((d + 1) * (r + 1))) ^ (d + 1) :=
              pow_le_pow_left₀ (by positivity) hbase (d + 1)
          _ = (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) * (2 : ℝ) ^ ((d + 1) ^ 2 * (r + 1)) := by
              rw [mul_pow, ← pow_mul]
              congr 2
              ring
      have h2r_DL_bd : (2 ^ r : ℝ) * (DL : ℝ) ≤ (2 : ℝ) ^ (2 * (r + 1)) := by
        have hDL_le_nat : DL ≤ 2 ^ (r + 1) := by
          dsimp [DL]
          have h1 : L + 2 ≤ r + 1 := by omega
          have h2 : 2 ^ (L + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) h1
          have h3 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
          have h4 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
          omega
        have h1 : (2 ^ r : ℝ) ≤ (2 : ℝ) ^ (r + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
        have h2 : (DL : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
          have : (DL : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hDL_le_nat
          simpa using this
        calc
          (2 ^ r : ℝ) * (DL : ℝ)
            ≤ (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * (r + 1)) := by
              rw [← pow_add]
              congr 1
              ring
      calc
        (𝒩.card : ℝ) * (2 ^ r : ℝ) * (DL : ℝ) * p0
          = (𝒩.card : ℝ) * ((2 ^ r : ℝ) * (DL : ℝ)) * p0 := by ring
        _ ≤ ((129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) * (2 : ℝ) ^ ((d + 1) ^ 2 * (r + 1))) *
              ((2 : ℝ) ^ (2 * (r + 1))) * p0 := by
            refine mul_le_mul_of_nonneg_right ?_ hp0_nn
            exact mul_le_mul hcard_bd h2r_DL_bd (by positivity) (by positivity)
        _ = blockProbBound d r := by
            unfold blockProbBound
            dsimp [p0]
            have hpow_comb :
                (2 : ℝ) ^ ((d + 1) ^ 2 * (r + 1)) * (2 : ℝ) ^ (2 * (r + 1)) =
                  (2 : ℝ) ^ (((d + 1) ^ 2 + 2) * (r + 1)) := by
              rw [← pow_add]
              congr 1
              ring
            calc
              (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) * (2 : ℝ) ^ ((d + 1) ^ 2 * (r + 1)) *
                  (2 : ℝ) ^ (2 * (r + 1)) * (4 * Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512)))
                = 4 * (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) *
                    ((2 : ℝ) ^ ((d + 1) ^ 2 * (r + 1)) * (2 : ℝ) ^ (2 * (r + 1))) *
                    Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512)) := by ring
              _ = 4 * (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) *
                    (2 : ℝ) ^ (((d + 1) ^ 2 + 2) * (r + 1)) *
                    Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512)) := by rw [hpow_comb]
    · -- Deterministic consequence on Ω_base \ E
      intro x hxΩ hxE R1 R2 hR1 hR12 hR2 Q hQd
      obtain ⟨Q', hQ'mem, hQ'approx⟩ := hnet Q hQd
      let φ' : ℕ → ℝ := fun n => MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q'
      have hprefix : ∀ R ∈ Ir,
          ‖∑ n ∈ Finset.Icc (2 ^ r) R,
            K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ ≤ η / 4 := by
        intro R hR
        have hfib :
            (∑ n ∈ Finset.Icc (2 ^ r) R,
              K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x) =
              ∑ b ∈ Finset.range DL,
                ∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ hDL_pos_nat)) _
        rw [hfib]
        calc
          ‖∑ b ∈ Finset.range DL,
              ∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖
            ≤ ∑ b ∈ Finset.range DL,
                ‖∑ n ∈ (Finset.Icc (2 ^ r) R).filter (fun n => (n - 2 ^ r) % DL = b),
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _b ∈ Finset.range DL, lam := by
              refine Finset.sum_le_sum fun b hb => ?_
              refine le_of_not_gt fun hgt => hxE ?_
              dsimp [E]
              exact Set.mem_biUnion hQ'mem
                (Set.mem_biUnion hR (Set.mem_biUnion hb hgt))
          _ = η / 4 := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              dsimp [lam]
              field_simp
      have hQ'_interval :
          ‖∑ n ∈ Finset.Icc R1 R2,
            K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ ≤ η / 2 := by
        have hη_nn : 0 ≤ η := by dsimp [η, A]; positivity
        have hR2_mem : R2 ∈ Ir := Finset.mem_Icc.mpr ⟨hR1.trans hR12, hR2⟩
        by_cases hEq : R1 = 2 ^ r
        · subst hEq
          exact (hprefix R2 hR2_mem).trans (by linarith)
        · have hlt : 2 ^ r < R1 := lt_of_le_of_ne hR1 (Ne.symm hEq)
          have hR1m1_mem : R1 - 1 ∈ Ir := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hunion_Icc : Finset.Icc (2 ^ r) R2 =
              Finset.Icc (2 ^ r) (R1 - 1) ∪ Finset.Icc R1 R2 := by
            ext n
            simp only [Finset.mem_Icc, Finset.mem_union]
            omega
          have hdisj_Icc : Disjoint (Finset.Icc (2 ^ r) (R1 - 1)) (Finset.Icc R1 R2) := by
            rw [Finset.disjoint_left]
            intro n hn1 hn2
            rw [Finset.mem_Icc] at hn1 hn2
            omega
          have hsub :
              (∑ n ∈ Finset.Icc R1 R2,
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x) =
                (∑ n ∈ Finset.Icc (2 ^ r) R2,
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x) -
                (∑ n ∈ Finset.Icc (2 ^ r) (R1 - 1),
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x) := by
            rw [hunion_Icc, Finset.sum_union hdisj_Icc]
            abel
          rw [hsub]
          calc
            ‖(∑ n ∈ Finset.Icc (2 ^ r) R2,
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x) -
              (∑ n ∈ Finset.Icc (2 ^ r) (R1 - 1),
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)‖
              ≤ ‖∑ n ∈ Finset.Icc (2 ^ r) R2,
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ +
                ‖∑ n ∈ Finset.Icc (2 ^ r) (R1 - 1),
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ :=
                norm_sub_le _ _
            _ ≤ η / 4 + η / 4 := add_le_add (hprefix R2 hR2_mem) (hprefix (R1 - 1) hR1m1_mem)
            _ = η / 2 := by ring
      have hnet_err :
          ‖(∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x) -
            (∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)‖ ≤ η / 8 := by
        rw [← Finset.sum_sub_distrib]
        have hsub_Ir : Finset.Icc R1 R2 ⊆ Ir := fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢
          exact ⟨hR1.trans hn.1, hn.2.trans hR2⟩
        calc
          ‖∑ n ∈ Finset.Icc R1 R2,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x -
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)‖
            ≤ ∑ n ∈ Finset.Icc R1 R2,
                ‖K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x -
                  K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc R1 R2, ((A * scaleBeta F f Mf L * δ) * (1 / (n : ℝ))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn_Ir := hsub_Ir hn
              have hn_ge1 : 1 ≤ n := Nat.one_le_two_pow.trans (Finset.mem_Icc.mp hn_Ir).1
              have hn_le : n ≤ 2 ^ (r + 1) := ((Finset.mem_Icc.mp hn_Ir).2).trans (Nat.sub_le _ _)
              have hrew :
                  K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x -
                    K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x =
                  K (n : ℤ) * (ePhase (Q.eval (n : ℝ)) - ePhase (φ' n)) *
                    elemProd F P f L i S (n : ℤ) x := by ring
              rw [hrew, norm_mul, norm_mul]
              have hKn : ‖K (n : ℤ)‖ ≤ CK1 / (n : ℝ) := by
                have hne : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                have h1 := hK (n : ℤ) hne
                have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by
                  push_cast
                  exact abs_of_pos (by exact_mod_cast (by omega : 0 < n))
                rwa [habs] at h1
              have hph : ‖ePhase (Q.eval (n : ℝ)) - ePhase (φ' n)‖ ≤ δ := hQ'approx n hn_le
              have hw : ‖elemProd F P f L i S (n : ℤ) x‖ ≤
                  (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L :=
                hΩ_prod x hxΩ L i S hi (n : ℤ)
              have h12 : ‖K (n : ℤ)‖ * ‖ePhase (Q.eval (n : ℝ)) - ePhase (φ' n)‖ ≤
                  (CK1 / (n : ℝ)) * δ :=
                mul_le_mul hKn hph (norm_nonneg _) (by positivity)
              calc
                (‖K (n : ℤ)‖ * ‖ePhase (Q.eval (n : ℝ)) - ePhase (φ' n)‖) *
                    ‖elemProd F P f L i S (n : ℤ) x‖
                  ≤ ((CK1 / (n : ℝ)) * δ) * ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) :=
                    mul_le_mul h12 hw (norm_nonneg _) (by positivity)
                _ = (A * scaleBeta F f Mf L * δ) * (1 / (n : ℝ)) := by
                    dsimp [A]
                    ring
          _ ≤ ∑ n ∈ Ir, ((A * scaleBeta F f Mf L * δ) * (1 / (n : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Ir fun _ _ _ => by positivity
          _ = (A * scaleBeta F f Mf L * δ) * ∑ n ∈ Ir, (1 / (n : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (A * scaleBeta F f Mf L * δ) * 1 :=
              mul_le_mul_of_nonneg_left (dyadic_inv_sum_le_one r) (by positivity)
          _ = η / 8 := by
              dsimp [η, δ]
              ring
      have hη_nn : 0 ≤ η := by dsimp [η, A]; positivity
      have hdecomp :
          (∑ n ∈ Finset.Icc R1 R2,
            K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x) =
          ((∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x) -
            (∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)) +
          (∑ n ∈ Finset.Icc R1 R2,
            K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x) := by abel
      rw [hdecomp]
      calc
        ‖((∑ n ∈ Finset.Icc R1 R2,
            K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x) -
          (∑ n ∈ Finset.Icc R1 R2,
            K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)) +
          (∑ n ∈ Finset.Icc R1 R2,
            K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)‖
          ≤ ‖(∑ n ∈ Finset.Icc R1 R2,
                K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x) -
              (∑ n ∈ Finset.Icc R1 R2,
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x)‖ +
            ‖∑ n ∈ Finset.Icc R1 R2,
                K (n : ℤ) * ePhase (φ' n) * elemProd F P f L i S (n : ℤ) x‖ :=
            norm_add_le _ _
        _ ≤ η / 8 + η / 2 := add_le_add hnet_err hQ'_interval
        _ ≤ η := by linarith

private lemma sq_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2m1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc
      (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ m ^ 2 + m ^ 2 := add_le_add le_rfl h2m1
      _ = 2 * m ^ 2 := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma summable_bad_event_bound (k d : ℕ) :
    Summable (fun r : ℕ => (((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (d + 1) ^ 2 + 2 := ⟨_, rfl⟩
  obtain ⟨K_const, hK_const⟩ :
      ∃ K_const : ℝ, K_const = ((k * 2 ^ k : ℕ) : ℝ) * 4 * (129 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) :=
    ⟨_, rfl⟩
  have hK_nn : 0 ≤ K_const := by rw [hK_const]; positivity
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 4096 * (D + 2) + 4 := ⟨_, rfl⟩
  let Rd : ℕ := 4 * M0
  rw [← summable_nat_add_iff Rd]
  have hgeom : Summable (fun s : ℕ => K_const * (Real.exp (-1)) ^ s) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left K_const
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) hgeom
  · exact mul_nonneg (by positivity) (blockProbBound_nonneg d _)
  · obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = s + Rd := ⟨_, rfl⟩
    rw [← hr_def]
    have hr_ge : 4 * M0 ≤ r := by
      rw [hr_def]
      exact Nat.le_add_left Rd s
    let m : ℕ := r / 4
    have hm_ge : M0 ≤ m := by
      dsimp [m]
      omega
    have hm4 : 4 ≤ m := by
      have h4M0 : 4 ≤ M0 := by rw [hM0]; exact Nat.le_add_left 4 _
      exact h4M0.trans hm_ge
    have hr1_le : r + 1 ≤ 8 * m := by
      have h1 : r < 4 * (m + 1) := by dsimp [m]; omega
      omega
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    have hr1_pow : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have hnat : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hpoly_exp :
        ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D * (r + 1)) ≤
          Real.exp (((D + 1) * (r + 1) : ℕ) : ℝ) := by
      calc
        ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D * (r + 1))
          ≤ (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (D * (r + 1)) :=
            mul_le_mul_of_nonneg_right hr1_pow (by positivity)
        _ = (2 : ℝ) ^ ((D + 1) * (r + 1)) := by
            rw [← pow_add]
            congr 1
            ring
        _ ≤ (Real.exp 1) ^ ((D + 1) * (r + 1)) :=
            pow_le_pow_left₀ (by norm_num) h2_le_exp1 _
        _ = Real.exp (((D + 1) * (r + 1) : ℕ) : ℝ) := by
            rw [← Real.exp_natCast_mul, mul_one]
    have h2r4_ge :
        512 * (((D + 2) * (r + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := by
      have hm_le_r4 : (m : ℝ) ≤ (r : ℝ) / 4 := by
        have h4m : 4 * m ≤ r := Nat.mul_div_le r 4
        have h4m_r : (4 : ℝ) * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast h4m
        linarith
      have hsq_nat : m ^ 2 ≤ 2 ^ m := sq_le_two_pow m hm4
      have hsq_real : ((m : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := by
        calc
          (m : ℝ) ^ 2 = ((m ^ 2 : ℕ) : ℝ) := by norm_cast
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hsq_nat
          _ = (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]; norm_cast
          _ ≤ (2 : ℝ) ^ ((r : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_r4
      have hm_big : (4096 : ℝ) * ((D + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hnat : 4096 * (D + 2) ≤ m :=
          (by rw [hM0]; exact Nat.le_add_right _ 4 : 4096 * (D + 2) ≤ M0).trans hm_ge
        exact_mod_cast hnat
      have hr1_real : ((r + 1 : ℕ) : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hr1_le
      calc
        512 * (((D + 2) * (r + 1) : ℕ) : ℝ)
          = 512 * ((D + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 512 * ((D + 2 : ℕ) : ℝ) * (8 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hr1_real (by positivity)
        _ = (4096 * ((D + 2 : ℕ) : ℝ)) * (m : ℝ) := by ring
        _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hm_big (by positivity)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := hsq_real
    have hexp_diff :
        (((D + 1) * (r + 1) : ℕ) : ℝ) - (2 : ℝ) ^ ((r : ℝ) / 4) / 512 ≤ -(s : ℝ) := by
      have hdiv : (((D + 2) * (r + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) / 4) / 512 := by
        linarith
      have hs_le : (s : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
        have : s ≤ r + 1 := by rw [hr_def]; exact (Nat.le_add_right s Rd).trans (Nat.le_succ _)
        exact_mod_cast this
      have hexpand : (((D + 2) * (r + 1) : ℕ) : ℝ) =
          (((D + 1) * (r + 1) : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      linarith
    have hfactor :
        (((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r =
          K_const * (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D * (r + 1))) *
            Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512)) := by
      unfold blockProbBound
      rw [hK_const, ← hD]
      push_cast
      ring
    calc
      (((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r
        = K_const * (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D * (r + 1))) *
            Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512)) := hfactor
      _ ≤ K_const * Real.exp (((D + 1) * (r + 1) : ℕ) : ℝ) *
            Real.exp (-((2 : ℝ) ^ ((r : ℝ) / 4) / 512)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly_exp hK_nn) (by positivity)
      _ = K_const * Real.exp ((((D + 1) * (r + 1) : ℕ) : ℝ) -
            (2 : ℝ) ^ ((r : ℝ) / 4) / 512) := by
          rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ K_const * Real.exp (-(s : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_diff) hK_nn
      _ = K_const * (Real.exp (-1)) ^ s := by
          rw [← Real.exp_natCast_mul]
          congr 2
          ring

private lemma sum_Icc_eq_sum_dyadic_blocks {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc N1 N2, g n) =
      ∑ r ∈ Finset.range (N2 + 1),
        ∑ n ∈ Finset.Icc (max N1 (2 ^ r)) (min N2 (2 ^ (r + 1) - 1)), g n := by
  let block : ℕ → Finset ℕ := fun r =>
    Finset.Icc (max N1 (2 ^ r)) (min N2 (2 ^ (r + 1) - 1))
  have hdisj : Set.PairwiseDisjoint (Finset.range (N2 + 1) : Set ℕ) block := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn1 hn2
    dsimp [block] at hn1 hn2
    rw [Finset.mem_Icc] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      have hpos : 1 ≤ 2 ^ (r₁ + 1) := Nat.one_le_two_pow
      have h1 : n ≤ 2 ^ (r₁ + 1) - 1 := hn1.2.trans (min_le_right _ _)
      have h2 : 2 ^ r₂ ≤ n := (le_max_right _ _).trans hn2.1
      omega
    · have hpow : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      have hpos : 1 ≤ 2 ^ (r₂ + 1) := Nat.one_le_two_pow
      have h1 : n ≤ 2 ^ (r₂ + 1) - 1 := hn2.2.trans (min_le_right _ _)
      have h2 : 2 ^ r₁ ≤ n := (le_max_right _ _).trans hn1.1
      omega
  have hbiU : (Finset.range (N2 + 1)).biUnion block = Finset.Icc N1 N2 := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, block, Finset.mem_Icc]
    constructor
    · rintro ⟨r, _, h1, h2⟩
      exact ⟨(le_max_left _ _).trans h1, h2.trans (min_le_left _ _)⟩
    · rintro ⟨hn1, hn2⟩
      have hn_ne : n ≠ 0 := by omega
      let r : ℕ := Nat.log 2 n
      have hlo : 2 ^ r ≤ n := Nat.pow_log_le_self 2 hn_ne
      have hhi : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hr_le : r ≤ N2 := by
        have hr_lt_pow : r < 2 ^ r := Nat.lt_two_pow_self
        omega
      exact ⟨r, Nat.lt_succ_of_le hr_le, max_le hn1 hlo, le_min hn2 (by omega)⟩
  rw [← hbiU, Finset.sum_biUnion hdisj]

private lemma finset_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, q ^ m ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q, Finset.sum_mul]
  have hrew : ∀ m ∈ Finset.range N, q ^ m * (1 - q) = q ^ m - q ^ (m + 1) := by
    intro m _
    ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_range_sub' (fun m => q ^ m) N, pow_zero]
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  linarith

private lemma hasSum_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℂ) (v : ι → ℂ)
    (hu : ∀ i ∈ s, HasSum (u i) (v i)) :
    HasSum (fun L => ∑ i ∈ s, u i L) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

/-- Scale-`L` interval sum `∑_{i, S} ∑_{n = N1}^{N2} K(n) e(Q(n)) W_{L, n}^{(i, S)}(x)`. -/
private def scaleIntervalSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (f : Fin k → X → ℂ)
    (x : X) (L : ℕ) (Q : Polynomial ℝ) (N1 N2 : ℕ) : ℂ :=
  ∑ i : Fin k, ∑ S ∈ elemSets k i,
    ∑ n ∈ Finset.Icc N1 N2,
      K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x

private lemma scaleIntervalSum_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (f : Fin k → X → ℂ)
    (CK1 Mf : ℝ) (hCK1 : 1 ≤ CK1) (hMf1 : 1 ≤ Mf)
    (hK1 : ∀ n : ℤ, n ≠ 0 → ‖K n‖ ≤ CK1 / |(n : ℝ)|)
    (r0 : ℕ) (hr0_ge2 : 2 ≤ r0)
    (x : X) (d r_star : ℕ)
    (hx_prod : ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S → ∀ n : ℤ,
      ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L)
    (hx_good : ∀ (L r : ℕ), 2 * L + r0 ≤ r → r_star ≤ r →
      ∀ (i : Fin k) (S : Finset (Fin k)), i ∈ S →
        ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 ≤ 2 ^ (r + 1) - 1 →
          ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ ≤
              (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) *
                (CK1 * (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L))
    (L N1 N2 : ℕ) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2)
    (Q : Polynomial ℝ) (hQd : Q.natDegree ≤ d) :
    let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    let C_geom : ℝ := 1 / (1 - q)
    let A : ℝ := CK1 * (2 * Mf) ^ (k - 1)
    ‖scaleIntervalSum F P K f x L Q N1 N2‖ ≤
      ((k * 2 ^ k : ℕ) : ℝ) * A *
        ((((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) + C_geom) * scaleBeta F f Mf L ∧
    (∀ r1 : ℕ, max (2 * L + r0) r_star ≤ r1 → 2 ^ r1 ≤ N1 →
      ‖scaleIntervalSum F P K f x L Q N1 N2‖ ≤
        q ^ (r1 - L) * (((k * 2 ^ k : ℕ) : ℝ) * C_geom * A * scaleBeta F f Mf L)) := by
  have _ := hN12
  have hMf0 : 0 ≤ Mf := by linarith
  intro q C_geom A
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let r_L : ℕ → ℕ := fun L' => 2 * L' + r0
  have hrL_quad : ∀ L' : ℕ, 2 * L' + 2 ≤ r_L L' := fun L' => by dsimp [r_L]; omega
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(1 / 4 : ℝ) < 0)
    simpa using hlt
  have hC_geom_nn : 0 ≤ C_geom := by
    dsimp [C_geom]
    have : 0 < 1 - q := by linarith
    positivity
  have helem : ∀ (i : Fin k) (S : Finset (Fin k)), i ∈ S →
      ‖∑ n ∈ Finset.Icc N1 N2,
          K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ ≤
        ((((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) + C_geom) *
          (A * scaleBeta F f Mf L) ∧
      (∀ r1 : ℕ, max (r_L L) r_star ≤ r1 → 2 ^ r1 ≤ N1 →
        ‖∑ n ∈ Finset.Icc N1 N2,
            K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ ≤
          q ^ (r1 - L) * C_geom * (A * scaleBeta F f Mf L)) := by
    intro i S hi
    let term : ℕ → ℂ := fun n =>
      K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x
    have hterm_bd : ∀ n : ℕ, 1 ≤ n → ‖term n‖ ≤ (A * scaleBeta F f Mf L) * (1 / (n : ℝ)) := by
      intro n hn1
      dsimp [term]
      rw [norm_mul, norm_mul, ePhase_norm, mul_one]
      have hKn : ‖K (n : ℤ)‖ ≤ CK1 / (n : ℝ) := by
        have hne : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have h1 := hK1 (n : ℤ) hne
        have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by
          push_cast
          exact abs_of_pos (by exact_mod_cast (by omega : 0 < n))
        rwa [habs] at h1
      have hw := hx_prod L i S hi (n : ℤ)
      calc
        ‖K (n : ℤ)‖ * ‖elemProd F P f L i S (n : ℤ) x‖
          ≤ (CK1 / (n : ℝ)) * ((2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) :=
            mul_le_mul hKn hw (norm_nonneg _) (by positivity)
        _ = (A * scaleBeta F f Mf L) * (1 / (n : ℝ)) := by
            dsimp [A]
            ring
    let blockSum : ℕ → ℂ := fun r =>
      ∑ n ∈ Finset.Icc (max N1 (2 ^ r)) (min N2 (2 ^ (r + 1) - 1)), term n
    have hpart : (∑ n ∈ Finset.Icc N1 N2, term n) =
        ∑ r ∈ Finset.range (N2 + 1), blockSum r :=
      sum_Icc_eq_sum_dyadic_blocks hN1 term
    have hblock_triv : ∀ r : ℕ, ‖blockSum r‖ ≤ A * scaleBeta F f Mf L := by
      intro r
      let Ir : Finset ℕ := Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1)
      let Jr : Finset ℕ := Finset.Icc (max N1 (2 ^ r)) (min N2 (2 ^ (r + 1) - 1))
      have hsub : Jr ⊆ Ir := fun n hn => by
        dsimp [Jr, Ir] at hn ⊢
        rw [Finset.mem_Icc] at hn ⊢
        exact ⟨(le_max_right _ _).trans hn.1, hn.2.trans (min_le_right _ _)⟩
      have hAbeta_nn : 0 ≤ A * scaleBeta F f Mf L :=
        mul_nonneg (le_of_lt hA_pos) (scaleBeta_nonneg F f hMf0 L)
      calc
        ‖blockSum r‖
          ≤ ∑ n ∈ Jr, ‖term n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Jr, ((A * scaleBeta F f Mf L) * (1 / (n : ℝ))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := hN1.trans ((le_max_left _ _).trans (Finset.mem_Icc.mp hn).1)
            exact hterm_bd n hn1
        _ ≤ ∑ n ∈ Ir, ((A * scaleBeta F f Mf L) * (1 / (n : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg hAbeta_nn (by positivity)
        _ = (A * scaleBeta F f Mf L) * ∑ n ∈ Ir, (1 / (n : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (A * scaleBeta F f Mf L) * 1 :=
            mul_le_mul_of_nonneg_left (dyadic_inv_sum_le_one r) hAbeta_nn
        _ = A * scaleBeta F f Mf L := mul_one _
    have hblock_good : ∀ r : ℕ, max (r_L L) r_star ≤ r →
        ‖blockSum r‖ ≤ q ^ (r - L) * (A * scaleBeta F f Mf L) := by
      intro r hr
      have hrL : r_L L ≤ r := (le_max_left _ _).trans hr
      have hrs : r_star ≤ r := (le_max_right _ _).trans hr
      have hLr : L ≤ r := by
        have := hrL_quad L
        omega
      have hAbeta_nn : 0 ≤ A * scaleBeta F f Mf L :=
        mul_nonneg (le_of_lt hA_pos) (scaleBeta_nonneg F f hMf0 L)
      by_cases hnonempty : max N1 (2 ^ r) ≤ min N2 (2 ^ (r + 1) - 1)
      · have hgood := hx_good L r hrL hrs i S hi
          (max N1 (2 ^ r)) (min N2 (2 ^ (r + 1) - 1))
          (le_max_right _ _) hnonempty (min_le_right _ _) Q hQd
        have hq_eq : (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) = q ^ (r - L) := by
          dsimp [q]
          rw [← Real.rpow_natCast _ (r - L), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Nat.cast_sub hLr]
          congr 1
          ring
        rwa [hq_eq] at hgood
      · have hempty : Finset.Icc (max N1 (2 ^ r)) (min N2 (2 ^ (r + 1) - 1)) = ∅ :=
          Finset.Icc_eq_empty hnonempty
        dsimp [blockSum]
        rw [hempty, Finset.sum_empty, norm_zero]
        exact mul_nonneg (pow_nonneg hq0 _) hAbeta_nn
    have hfar_tail : ∀ r1 : ℕ, max (r_L L) r_star ≤ r1 →
        (∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => r1 ≤ r), ‖blockSum r‖) ≤
          q ^ (r1 - L) * C_geom * (A * scaleBeta F f Mf L) := by
      intro r1 hr1
      have hLr1 : L ≤ r1 := by
        have : r_L L ≤ r1 := (le_max_left _ _).trans hr1
        have := hrL_quad L
        omega
      have hAbeta_nn : 0 ≤ A * scaleBeta F f Mf L :=
        mul_nonneg (le_of_lt hA_pos) (scaleBeta_nonneg F f hMf0 L)
      let Fset := (Finset.range (N2 + 1)).filter (fun r => r1 ≤ r)
      have hsum_q : (∑ r ∈ Fset, q ^ (r - r1)) ≤ C_geom := by
        have himg_sub : Fset.image (fun r => r - r1) ⊆ Finset.range (N2 + 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨r, hrF, rfl⟩
          have hr_lt : r < N2 + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hrF).1
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun r => r - r1) (Fset : Set ℕ) := by
          intro a ha b hb hab
          dsimp at hab
          have ha1 : r1 ≤ a := (Finset.mem_filter.mp ha).2
          have hb1 : r1 ≤ b := (Finset.mem_filter.mp hb).2
          omega
        calc
          (∑ r ∈ Fset, q ^ (r - r1))
            = ∑ m ∈ Fset.image (fun r => r - r1), q ^ m :=
              (Finset.sum_image hinj).symm
          _ ≤ ∑ m ∈ Finset.range (N2 + 1), q ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => pow_nonneg hq0 _
          _ ≤ C_geom := finset_geom_sum_le hq0 hq1 (N2 + 1)
      calc
        (∑ r ∈ Fset, ‖blockSum r‖)
          ≤ ∑ r ∈ Fset, (q ^ (r - L) * (A * scaleBeta F f Mf L)) := by
            refine Finset.sum_le_sum fun r hrF => ?_
            exact hblock_good r (hr1.trans (Finset.mem_filter.mp hrF).2)
        _ = (q ^ (r1 - L) * (A * scaleBeta F f Mf L)) * ∑ r ∈ Fset, q ^ (r - r1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hrF => ?_
            have hr1_le_r : r1 ≤ r := (Finset.mem_filter.mp hrF).2
            have hsub_add : r - L = (r1 - L) + (r - r1) := by omega
            rw [hsub_add, pow_add]
            ring
        _ ≤ (q ^ (r1 - L) * (A * scaleBeta F f Mf L)) * C_geom :=
            mul_le_mul_of_nonneg_left hsum_q (mul_nonneg (pow_nonneg hq0 _) hAbeta_nn)
        _ = q ^ (r1 - L) * C_geom * (A * scaleBeta F f Mf L) := by ring
    refine ⟨?_, ?_⟩
    · let r_cut : ℕ := max (r_L L) r_star
      have hAbeta_nn : 0 ≤ A * scaleBeta F f Mf L :=
        mul_nonneg (le_of_lt hA_pos) (scaleBeta_nonneg F f hMf0 L)
      rw [hpart]
      calc
        ‖∑ r ∈ Finset.range (N2 + 1), blockSum r‖
          ≤ ∑ r ∈ Finset.range (N2 + 1), ‖blockSum r‖ := norm_sum_le _ _
        _ = (∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => ¬(r_cut ≤ r)), ‖blockSum r‖) +
            (∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => r_cut ≤ r), ‖blockSum r‖) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N2 + 1)) (fun r => r_cut ≤ r),
              add_comm]
        _ ≤ (((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) * (A * scaleBeta F f Mf L) +
              C_geom * (A * scaleBeta F f Mf L) := by
            refine add_le_add ?_ ?_
            · have hsub_cut : (Finset.range (N2 + 1)).filter (fun r => ¬(r_cut ≤ r)) ⊆
                  Finset.range r_cut := by
                intro r hr
                have hlt : r < r_cut := Nat.lt_of_not_le (Finset.mem_filter.mp hr).2
                exact Finset.mem_range.mpr hlt
              have hrcut_le : (r_cut : ℝ) ≤ ((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1) := by
                have hnat : r_cut ≤ (r0 + r_star + 2) * (L + 1) := by
                  have h1 : r_cut ≤ r_L L + r_star :=
                    max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
                  dsimp [r_L] at h1
                  nlinarith
                exact_mod_cast hnat
              calc
                (∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => ¬(r_cut ≤ r)), ‖blockSum r‖)
                  ≤ ∑ _r ∈ (Finset.range (N2 + 1)).filter (fun r => ¬(r_cut ≤ r)),
                      (A * scaleBeta F f Mf L) :=
                    Finset.sum_le_sum fun r _ => hblock_triv r
                _ ≤ ∑ _r ∈ Finset.range r_cut, (A * scaleBeta F f Mf L) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_cut fun _ _ _ => hAbeta_nn
                _ = (r_cut : ℝ) * (A * scaleBeta F f Mf L) := by simp
                _ ≤ (((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) * (A * scaleBeta F f Mf L) :=
                    mul_le_mul_of_nonneg_right hrcut_le hAbeta_nn
            · have h1 := hfar_tail r_cut le_rfl
              have hpow1 : q ^ (r_cut - L) ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
              calc
                (∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => r_cut ≤ r), ‖blockSum r‖)
                  ≤ q ^ (r_cut - L) * C_geom * (A * scaleBeta F f Mf L) := h1
                _ ≤ 1 * C_geom * (A * scaleBeta F f Mf L) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hpow1 hC_geom_nn) hAbeta_nn
                _ = C_geom * (A * scaleBeta F f Mf L) := by ring
        _ = ((((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) + C_geom) *
              (A * scaleBeta F f Mf L) := by ring
    · intro r1 hr1 h2r1
      rw [hpart]
      have hlow_zero : ∀ r < r1, blockSum r = 0 := by
        intro r hr_lt
        have hgt : min N2 (2 ^ (r + 1) - 1) < max N1 (2 ^ r) := by
          have hpow : 2 ^ (r + 1) ≤ 2 ^ r1 :=
            Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hr_lt)
          have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
          have h1 : min N2 (2 ^ (r + 1) - 1) ≤ 2 ^ (r + 1) - 1 := min_le_right _ _
          have h2 : 2 ^ r1 ≤ max N1 (2 ^ r) := h2r1.trans (le_max_left _ _)
          omega
        dsimp [blockSum]
        rw [Finset.Icc_eq_empty (not_le.mpr hgt), Finset.sum_empty]
      have hfilter_eq :
          (∑ r ∈ Finset.range (N2 + 1), blockSum r) =
            ∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => r1 ≤ r), blockSum r := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N2 + 1)) (fun r => r1 ≤ r)]
        have hzero :
            (∑ r ∈ (Finset.range (N2 + 1)).filter (fun r => ¬(r1 ≤ r)), blockSum r) = 0 :=
          Finset.sum_eq_zero fun r hr => hlow_zero r (Nat.lt_of_not_le (Finset.mem_filter.mp hr).2)
        rw [hzero, add_zero]
      rw [hfilter_eq]
      exact (norm_sum_le _ _).trans (hfar_tail r1 hr1)
  have hScard : ∀ i : Fin k, ((elemSets k i).card : ℝ) ≤ (2 ^ k : ℝ) := fun i => by
    have h1 : (elemSets k i).card ≤ (Finset.univ : Finset (Fin k)).powerset.card :=
      Finset.card_filter_le _ _
    have h2 : (Finset.univ : Finset (Fin k)).powerset.card = 2 ^ k := by simp
    exact_mod_cast (h1.trans_eq h2)
  have hAbeta_nn : 0 ≤ A * scaleBeta F f Mf L :=
    mul_nonneg (le_of_lt hA_pos) (scaleBeta_nonneg F f hMf0 L)
  refine ⟨?_, ?_⟩
  · let c1 : ℝ :=
      ((((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) + C_geom) * (A * scaleBeta F f Mf L)
    have hc1_nn : 0 ≤ c1 := mul_nonneg (by positivity) hAbeta_nn
    calc
      ‖scaleIntervalSum F P K f x L Q N1 N2‖
        ≤ ∑ i : Fin k, ∑ S ∈ elemSets k i,
            ‖∑ n ∈ Finset.Icc N1 N2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin k, ∑ _S ∈ elemSets k i, c1 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS => ?_
          exact (helem i S (Finset.mem_filter.mp hS).2).1
      _ ≤ ∑ _i : Fin k, (2 ^ k : ℝ) * c1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hScard i) hc1_nn
      _ = ((k * 2 ^ k : ℕ) : ℝ) * A *
            ((((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) + C_geom) * scaleBeta F f Mf L := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [c1]
          push_cast
          ring
  · intro r1 hr1 h2r1
    let c2 : ℝ := q ^ (r1 - L) * C_geom * (A * scaleBeta F f Mf L)
    have hc2_nn : 0 ≤ c2 :=
      mul_nonneg (mul_nonneg (pow_nonneg hq0 _) hC_geom_nn) hAbeta_nn
    calc
      ‖scaleIntervalSum F P K f x L Q N1 N2‖
        ≤ ∑ i : Fin k, ∑ S ∈ elemSets k i,
            ‖∑ n ∈ Finset.Icc N1 N2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin k, ∑ _S ∈ elemSets k i, c2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS => ?_
          exact (helem i S (Finset.mem_filter.mp hS).2).2 r1 hr1 h2r1
      _ ≤ ∑ _i : Fin k, (2 ^ k : ℝ) * c2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hScard i) hc2_nn
      _ = q ^ (r1 - L) * (((k * 2 ^ k : ℕ) : ℝ) * C_geom * A * scaleBeta F f Mf L) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [c2]
          push_cast
          ring

private lemma scaleIntervalSum_hasSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (f : Fin k → X → ℂ)
    (x : X)
    (hx_hasSum : ∀ n : ℤ,
      HasSum (fun L : ℕ => ∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x)
        (deltaTerm F P f n x))
    (Q : Polynomial ℝ) (N1 N2 : ℕ) :
    HasSum (fun L : ℕ => scaleIntervalSum F P K f x L Q N1 N2)
      (∑ n ∈ Finset.Icc N1 N2,
        K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * deltaTerm F P f (n : ℤ) x) := by
  have h1 : ∀ n ∈ Finset.Icc N1 N2,
      HasSum (fun L : ℕ =>
        ∑ i : Fin k, ∑ S ∈ elemSets k i,
          K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x)
        (K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * deltaTerm F P f (n : ℤ) x) := by
    intro n _
    have hbase := (hx_hasSum (n : ℤ)).mul_left (K (n : ℤ) * ePhase (Q.eval (n : ℝ)))
    refine hbase.congr_fun fun L => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  refine (hasSum_finset_sum (Finset.Icc N1 N2) _ _ h1).congr_fun fun L => ?_
  unfold scaleIntervalSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- Purely deterministic multiscale Carleson convergence and maximal finiteness at a single good point `x`. -/
private lemma carleson_of_good_point {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {k : ℕ} (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (f : Fin k → X → ℂ)
    (hf : ∀ j, InLogDini F ⊤ (f j))
    (CK1 Mf : ℝ) (hCK1 : 1 ≤ CK1) (hMf1 : 1 ≤ Mf)
    (hK1 : ∀ n : ℤ, n ≠ 0 → ‖K n‖ ≤ CK1 / |(n : ℝ)|)
    (r0 : ℕ) (hr0_ge2 : 2 ≤ r0)
    (x : X) (d r_star : ℕ)
    (hx_prod : ∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S → ∀ n : ℤ,
      ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L)
    (hx_hasSum : ∀ n : ℤ,
      HasSum (fun L : ℕ => ∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x)
        (deltaTerm F P f n x))
    (hx_good : ∀ (L r : ℕ), 2 * L + r0 ≤ r → r_star ≤ r →
      ∀ (i : Fin k) (S : Finset (Fin k)), i ∈ S →
        ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 ≤ 2 ^ (r + 1) - 1 →
          ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ ≤
              (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) *
                (CK1 * (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L)) :
    (∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
      ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ‖HPlusMod F P K f Q R2 x - HPlusMod F P K f Q R1 x‖ < ε) ∧
    (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
      ‖HPlusMod F P K f Q R x‖ ≤ B) := by
  have hMf0 : 0 ≤ Mf := by linarith
  let A : ℝ := CK1 * (2 * Mf) ^ (k - 1)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(1 / 4 : ℝ) < 0)
    simpa using hlt
  let C_geom : ℝ := 1 / (1 - q)
  have hC_geom_nn : 0 ≤ C_geom := by
    dsimp [C_geom]
    have : 0 < 1 - q := by linarith
    positivity
  let g_bound : ℕ → ℝ := fun L =>
    ((k * 2 ^ k : ℕ) : ℝ) * A *
      ((((r0 + r_star + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) + C_geom) * scaleBeta F f Mf L
  have hg_bound_nn : ∀ L : ℕ, 0 ≤ g_bound L := fun L => by
    dsimp [g_bound]
    exact mul_nonneg (by positivity) (scaleBeta_nonneg F f hMf0 L)
  have hg_bound_sum : Summable g_bound := by
    have hs1 : Summable (fun L : ℕ =>
        (((k * 2 ^ k : ℕ) : ℝ) * A * ((r0 + r_star + 2 : ℕ) : ℝ)) *
          (((L : ℝ) + 1) * scaleBeta F f Mf L)) :=
      (summable_mul_scaleBeta F hf Mf).mul_left _
    have hs2 : Summable (fun L : ℕ =>
        (((k * 2 ^ k : ℕ) : ℝ) * A * C_geom) * scaleBeta F f Mf L) :=
      (summable_scaleBeta F hf hMf0).mul_left _
    refine (hs1.add hs2).congr fun L => ?_
    dsimp [g_bound]
    ring
  refine ⟨?_, ?_⟩
  · intro ε hε
    have htail_tendsto :
        Tendsto (fun N : ℕ => ∑' m : ℕ, g_bound (m + N)) atTop (𝓝 0) := by
      have hEq : ∀ N : ℕ,
          (∑' m : ℕ, g_bound (m + N)) =
            (∑' L : ℕ, g_bound L) - ∑ L ∈ Finset.range N, g_bound L := by
        intro N
        have hshift : Summable (fun m : ℕ => g_bound (m + N)) :=
          (summable_nat_add_iff N).mpr hg_bound_sum
        have hsplit := hshift.hasSum.sum_range_add.tsum_eq
        linarith only [hsplit]
      simp_rw [hEq]
      have hlim := (tendsto_const_nhds (x := ∑' L : ℕ, g_bound L)).sub
        hg_bound_sum.tendsto_sum_tsum_nat
      rwa [sub_self] at hlim
    rw [Metric.tendsto_atTop] at htail_tendsto
    obtain ⟨L0, hN_scale⟩ := htail_tendsto (ε / 2) (half_pos hε)
    have htail_lt : (∑' m : ℕ, g_bound (m + (L0 + 1))) < ε / 2 := by
      have h1 := hN_scale (L0 + 1) (Nat.le_succ L0)
      have hnn : 0 ≤ ∑' m : ℕ, g_bound (m + (L0 + 1)) :=
        tsum_nonneg fun m => hg_bound_nn (m + (L0 + 1))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
      exact h1
    let S_fin : ℝ :=
      ∑ L ∈ Finset.range (L0 + 1),
        (((k * 2 ^ k : ℕ) : ℝ) * C_geom * A * scaleBeta F f Mf L)
    have hS_fin_nn : 0 ≤ S_fin :=
      Finset.sum_nonneg fun L _ =>
        mul_nonneg (by positivity) (scaleBeta_nonneg F f hMf0 L)
    let C_fin : ℝ := 1 + S_fin
    have hC_fin_pos : 0 < C_fin := add_pos_of_pos_of_nonneg zero_lt_one hS_fin_nn
    have hq_tendsto : Tendsto (fun m : ℕ => q ^ m * C_fin) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C_fin
    rw [Metric.tendsto_atTop] at hq_tendsto
    obtain ⟨m_pow, hm_pow⟩ := hq_tendsto (ε / 2) (half_pos hε)
    let r1 : ℕ := max (max (2 * L0 + r0) r_star) (L0 + m_pow)
    have hr1_cut : ∀ L ∈ Finset.range (L0 + 1), max (2 * L + r0) r_star ≤ r1 := by
      intro L hL
      have hLL0 : L ≤ L0 := Nat.le_of_lt_succ (Finset.mem_range.mp hL)
      have hrL_mono : 2 * L + r0 ≤ 2 * L0 + r0 := by omega
      exact (max_le_max hrL_mono le_rfl).trans (le_max_left _ _)
    have hr1_pow : q ^ (r1 - L0) * C_fin < ε / 2 := by
      have hm_le : m_pow ≤ r1 - L0 := by
        have : L0 + m_pow ≤ r1 := le_max_right _ _
        omega
      have h1 := hm_pow (r1 - L0) hm_le
      have hnn : 0 ≤ q ^ (r1 - L0) * C_fin :=
        mul_nonneg (pow_nonneg hq0 _) (le_of_lt hC_fin_pos)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
      exact h1
    refine ⟨2 ^ r1, Nat.one_le_two_pow, fun R1 R2 hR1 hR12 Q hQd => ?_⟩
    by_cases hEq : R1 = R2
    · subst hEq
      simpa using hε
    · have hlt : R1 < R2 := lt_of_le_of_ne hR12 hEq
      have hN1_ge1 : 1 ≤ R1 + 1 := by omega
      have hN12 : R1 + 1 ≤ R2 := by omega
      have h2r1_le : 2 ^ r1 ≤ R1 + 1 := hR1.trans (Nat.le_succ R1)
      have hdiff_eq :
          HPlusMod F P K f Q R2 x - HPlusMod F P K f Q R1 x =
            ∑ n ∈ Finset.Icc (R1 + 1) R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * deltaTerm F P f (n : ℤ) x := by
        unfold HPlusMod
        have hunion : Finset.Icc 1 R2 = Finset.Icc 1 R1 ∪ Finset.Icc (R1 + 1) R2 := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_union]
          have : 1 ≤ R1 := Nat.one_le_two_pow.trans hR1
          omega
        have hdisj : Disjoint (Finset.Icc 1 R1) (Finset.Icc (R1 + 1) R2) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          rw [Finset.mem_Icc] at hn1 hn2
          omega
        rw [hunion, Finset.sum_union hdisj]
        abel
      rw [hdiff_eq, ← (scaleIntervalSum_hasSum F P K f x hx_hasSum Q (R1 + 1) R2).tsum_eq]
      let u : ℕ → ℂ := fun L => scaleIntervalSum F P K f x L Q (R1 + 1) R2
      have hu_bd : ∀ L : ℕ, ‖u L‖ ≤ g_bound L := fun L =>
        (scaleIntervalSum_bounds F P K f CK1 Mf hCK1 hMf1 hK1 r0 hr0_ge2 x d r_star
          hx_prod hx_good L (R1 + 1) R2 hN1_ge1 hN12 Q hQd).1
      have hsum_norm : Summable (fun L : ℕ => ‖u L‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_bd hg_bound_sum
      have hsum_u : Summable u := hsum_norm.of_norm
      have hshift_u : Summable (fun m : ℕ => u (m + (L0 + 1))) :=
        (summable_nat_add_iff (L0 + 1)).mpr hsum_u
      have hshift_norm : Summable (fun m : ℕ => ‖u (m + (L0 + 1))‖) :=
        (summable_nat_add_iff (L0 + 1)).mpr hsum_norm
      have hshift_g : Summable (fun m : ℕ => g_bound (m + (L0 + 1))) :=
        (summable_nat_add_iff (L0 + 1)).mpr hg_bound_sum
      have hsplit_u :
          (∑' L : ℕ, u L) =
            (∑ L ∈ Finset.range (L0 + 1), u L) +
              (∑' m : ℕ, u (m + (L0 + 1))) :=
        hshift_u.hasSum.sum_range_add.tsum_eq
      change ‖∑' L : ℕ, u L‖ < ε
      rw [hsplit_u]
      have hfin_bd :
          ‖∑ L ∈ Finset.range (L0 + 1), u L‖ < ε / 2 := by
        have h1 :
            ‖∑ L ∈ Finset.range (L0 + 1), u L‖ ≤
              q ^ (r1 - L0) * C_fin := by
          calc
            ‖∑ L ∈ Finset.range (L0 + 1), u L‖
              ≤ ∑ L ∈ Finset.range (L0 + 1), ‖u L‖ := norm_sum_le _ _
            _ ≤ ∑ L ∈ Finset.range (L0 + 1),
                  (q ^ (r1 - L0) * (((k * 2 ^ k : ℕ) : ℝ) * C_geom * A * scaleBeta F f Mf L)) := by
                refine Finset.sum_le_sum fun L hL => ?_
                have hbd :=
                  (scaleIntervalSum_bounds F P K f CK1 Mf hCK1 hMf1 hK1 r0 hr0_ge2 x d r_star
                    hx_prod hx_good L (R1 + 1) R2 hN1_ge1 hN12 Q hQd).2
                    r1 (hr1_cut L hL) h2r1_le
                have hsub_ge : r1 - L0 ≤ r1 - L := by
                  have hLL0 : L ≤ L0 := Nat.le_of_lt_succ (Finset.mem_range.mp hL)
                  omega
                have hq_mono : q ^ (r1 - L) ≤ q ^ (r1 - L0) :=
                  pow_le_pow_of_le_one hq0 (le_of_lt hq1) hsub_ge
                exact hbd.trans (mul_le_mul_of_nonneg_right hq_mono
                  (mul_nonneg (by positivity) (scaleBeta_nonneg F f hMf0 L)))
            _ = q ^ (r1 - L0) * S_fin := by
                dsimp [S_fin]
                rw [← Finset.mul_sum]
            _ ≤ q ^ (r1 - L0) * C_fin :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pow_nonneg hq0 _)
        exact h1.trans_lt hr1_pow
      have htail_bd :
          ‖∑' m : ℕ, u (m + (L0 + 1))‖ < ε / 2 := by
        have h1 :
            ‖∑' m : ℕ, u (m + (L0 + 1))‖ ≤
              ∑' m : ℕ, g_bound (m + (L0 + 1)) :=
          (norm_tsum_le_tsum_norm hshift_norm).trans
            (hshift_norm.tsum_le_tsum (fun m => hu_bd (m + (L0 + 1))) hshift_g)
        exact h1.trans_lt htail_lt
      exact (norm_add_le _ _).trans_lt ((add_lt_add hfin_bd htail_bd).trans_eq (add_halves ε))
  · refine ⟨∑' L : ℕ, g_bound L, fun R hR Q hQd => ?_⟩
    unfold HPlusMod
    rw [← (scaleIntervalSum_hasSum F P K f x hx_hasSum Q 1 R).tsum_eq]
    let u : ℕ → ℂ := fun L => scaleIntervalSum F P K f x L Q 1 R
    have hu_bd : ∀ L : ℕ, ‖u L‖ ≤ g_bound L := fun L =>
      (scaleIntervalSum_bounds F P K f CK1 Mf hCK1 hMf1 hK1 r0 hr0_ge2 x d r_star
        hx_prod hx_good L 1 R le_rfl hR Q hQd).1
    have hsum_norm : Summable (fun L : ℕ => ‖u L‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_bd hg_bound_sum
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum hu_bd hg_bound_sum)

/-- Positive one-sided version of Theorem 1.3 (`HPlusMod`). -/
private theorem theorem_1_3_plus {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F ⊤ (f j)) :
    ∃ X0 : Set X, μ X0ᶜ = 0 ∧
      ∀ x ∈ X0, ∀ d : ℕ,
        (∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖HPlusMod F P K f Q R2 x - HPlusMod F P K f Q R1 x‖ < ε) ∧
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ‖HPlusMod F P K f Q R x‖ ≤ B) := by
  obtain ⟨n0, c0, σ, _, hc0, _, hmono, hsep⟩ := lemma_3_2_sep hk hP
  let CK1 : ℝ := max CK 1
  have hCK1 : 1 ≤ CK1 := le_max_right CK 1
  have hK1 : ∀ n : ℤ, n ≠ 0 → ‖K n‖ ≤ CK1 / |(n : ℝ)| := by
    intro n hn
    refine (hK.2 n hn).trans ?_
    exact div_le_div_of_nonneg_right (le_max_left CK 1) (abs_nonneg _)
  let Mf : ℝ :=
    max 1 ((Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun j => (eLpNorm (f j) ⊤ μ).toReal))
  have hMf1 : 1 ≤ Mf := le_max_left _ _
  have hMf_bd : ∀ j : Fin k, (eLpNorm (f j) ⊤ μ).toReal ≤ Mf := fun j =>
    (Finset.le_sup' (fun r : Fin k => (eLpNorm (f r) ⊤ μ).toReal) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  have hf_mem : ∀ j, MemLp (f j) ⊤ μ := fun j => (hf j).1
  let Ω_base : Set X :=
    { x |
      (∀ (L : ℕ) (i : Fin k) (S : Finset (Fin k)), i ∈ S → ∀ n : ℤ,
        ‖elemProd F P f L i S n x‖ ≤ (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) ∧
      (∀ n : ℤ,
        HasSum (fun L : ℕ => ∑ i : Fin k, ∑ S ∈ elemSets k i, elemProd F P f L i S n x)
          (deltaTerm F P f n x)) }
  have hΩ_ae : ∀ᵐ x ∂μ, x ∈ Ω_base :=
    exists_omega_base hT F hk P hf Mf hMf1 hMf_bd
  let r0 : ℕ := max n0 (Nat.ceil (4 / c0)) + 2
  have hr0_ge2 : 2 ≤ r0 := Nat.le_add_left 2 _
  let r_L : ℕ → ℕ := fun L => 2 * L + r0
  have hrL_quad : ∀ L : ℕ, 2 * L + 2 ≤ r_L L := fun L => by dsimp [r_L]; omega
  have hrL_n0 : ∀ L r : ℕ, r_L L ≤ r → n0 ≤ 2 ^ r := by
    intro L r hr
    have h1 : n0 ≤ r := by
      have : n0 ≤ r0 := (le_max_left _ _).trans (Nat.le_add_right _ 2)
      dsimp [r_L] at hr
      omega
    exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hrL_sep : ∀ L r : ℕ, r_L L ≤ r → (4 / c0) * (2 ^ L : ℝ) ≤ (2 ^ r : ℝ) := by
    intro L r hr
    have hceil_nat : Nat.ceil (4 / c0) ≤ 2 ^ r0 :=
      ((le_max_right n0 _).trans (Nat.le_add_right _ 2)).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    have hceil : 4 / c0 ≤ (2 ^ r0 : ℝ) :=
      (Nat.le_ceil (4 / c0)).trans (by exact_mod_cast hceil_nat)
    have hpow : 2 ^ (L + r0) ≤ 2 ^ r :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [r_L] at hr; omega)
    calc
      (4 / c0) * (2 ^ L : ℝ)
        ≤ (2 ^ r0 : ℝ) * (2 ^ L : ℝ) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = ((2 ^ (L + r0) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
      _ ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hpow
      _ = (2 ^ r : ℝ) := by push_cast; rfl
  let E_bad : ℕ → ℕ → ℕ → Fin k → Finset (Fin k) → Set X := fun d L r i S =>
    if h : r_L L ≤ r ∧ i ∈ S then
      Classical.choose (exists_dyadic_block_bad_event hT F n0 c0 σ hc0 hmono hsep
        hCK1 hK1 hf_mem hMf1 Ω_base hΩ_ae (fun x hx => hx.1)
        d L r ((hrL_quad L).trans h.1) (hrL_n0 L r h.1) (hrL_sep L r h.1) i S h.2)
    else ∅
  have hE_bad_prob : ∀ d L r i S,
      μ (E_bad d L r i S) ≤ ENNReal.ofReal (blockProbBound d r) := by
    intro d L r i S
    dsimp [E_bad]
    split_ifs with h
    · exact (Classical.choose_spec (exists_dyadic_block_bad_event hT F n0 c0 σ hc0 hmono hsep
        hCK1 hK1 hf_mem hMf1 Ω_base hΩ_ae (fun x hx => hx.1)
        d L r ((hrL_quad L).trans h.1) (hrL_n0 L r h.1) (hrL_sep L r h.1) i S h.2)).1
    · simp
  have hE_bad_good : ∀ d L r i S, r_L L ≤ r → i ∈ S →
      ∀ x ∈ Ω_base, x ∉ E_bad d L r i S →
        ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 ≤ 2 ^ (r + 1) - 1 →
          ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖∑ n ∈ Finset.Icc R1 R2,
              K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * elemProd F P f L i S (n : ℤ) x‖ ≤
              (2 : ℝ) ^ (-(((r : ℝ) - (L : ℝ)) / 4)) *
                (CK1 * (2 * Mf) ^ (k - 1) * scaleBeta F f Mf L) := by
    intro d L r i S hr hi x hxΩ hxE
    have hcond : r_L L ≤ r ∧ i ∈ S := ⟨hr, hi⟩
    have hxE' : x ∉ Classical.choose (exists_dyadic_block_bad_event hT F n0 c0 σ hc0 hmono hsep
        hCK1 hK1 hf_mem hMf1 Ω_base hΩ_ae (fun x hx => hx.1)
        d L r ((hrL_quad L).trans hr) (hrL_n0 L r hr) (hrL_sep L r hr) i S hi) := by
      simpa [E_bad, hcond] using hxE
    exact (Classical.choose_spec (exists_dyadic_block_bad_event hT F n0 c0 σ hc0 hmono hsep
      hCK1 hK1 hf_mem hMf1 Ω_base hΩ_ae (fun x hx => hx.1)
      d L r ((hrL_quad L).trans hr) (hrL_n0 L r hr) (hrL_sep L r hr) i S hi)).2 x hxΩ hxE'
  let E_r : ℕ → ℕ → Set X := fun d r =>
    ⋃ L ∈ (Finset.range (r + 1)).filter (fun L => r_L L ≤ r),
      ⋃ i ∈ (Finset.univ : Finset (Fin k)), ⋃ S ∈ elemSets k i, E_bad d L r i S
  have hEr_ae : ∀ d : ℕ, ∀ᵐ x ∂μ, ∀ᶠ r in atTop, x ∉ E_r d r := by
    intro d
    apply ae_eventually_notMem
    have hEr_le : ∀ r : ℕ,
        μ (E_r d r) ≤ ENNReal.ofReal ((((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r) := by
      intro r
      let Lset := (Finset.range (r + 1)).filter (fun L => r_L L ≤ r)
      have hLcard : Lset.card ≤ r + 1 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range (r + 1))
      have hScard : ∀ i : Fin k, (elemSets k i).card ≤ 2 ^ k := fun i =>
        (Finset.card_filter_le _ _).trans_eq (by simp)
      let p_enn : ℝ≥0∞ := ENNReal.ofReal (blockProbBound d r)
      calc
        μ (E_r d r)
          ≤ ∑ L ∈ Lset, μ (⋃ i ∈ (Finset.univ : Finset (Fin k)),
              ⋃ S ∈ elemSets k i, E_bad d L r i S) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ L ∈ Lset, ∑ i ∈ (Finset.univ : Finset (Fin k)),
              μ (⋃ S ∈ elemSets k i, E_bad d L r i S) :=
            Finset.sum_le_sum fun L _ => measure_biUnion_finset_le _ _
        _ ≤ ∑ L ∈ Lset, ∑ i ∈ (Finset.univ : Finset (Fin k)),
              ∑ S ∈ elemSets k i, μ (E_bad d L r i S) :=
            Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun i _ =>
              measure_biUnion_finset_le _ _
        _ ≤ ∑ _L ∈ Lset, ∑ i ∈ (Finset.univ : Finset (Fin k)),
              ∑ _S ∈ elemSets k i, p_enn :=
            Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun S _ => hE_bad_prob d L r i S
        _ ≤ ENNReal.ofReal ((((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r) := by
            have h1 : ∀ i : Fin k,
                (∑ _S ∈ elemSets k i, p_enn) ≤ ((2 ^ k : ℕ) : ℝ≥0∞) * p_enn := by
              intro i
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard i) bot_le
            have h2 :
                (∑ _L ∈ Lset, ∑ i ∈ (Finset.univ : Finset (Fin k)),
                  ∑ _S ∈ elemSets k i, p_enn) ≤
                (((r + 1 : ℕ) : ℝ≥0∞) * ((k : ℝ≥0∞) * (((2 ^ k : ℕ) : ℝ≥0∞) * p_enn))) := by
              calc
                (∑ _L ∈ Lset, ∑ i ∈ (Finset.univ : Finset (Fin k)),
                    ∑ _S ∈ elemSets k i, p_enn)
                  ≤ ∑ _L ∈ Lset, ∑ _i ∈ (Finset.univ : Finset (Fin k)),
                      (((2 ^ k : ℕ) : ℝ≥0∞) * p_enn) :=
                    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => h1 i
                _ = (Lset.card : ℝ≥0∞) * ((k : ℝ≥0∞) * (((2 ^ k : ℕ) : ℝ≥0∞) * p_enn)) := by
                    simp
                _ ≤ ((r + 1 : ℕ) : ℝ≥0∞) * ((k : ℝ≥0∞) * (((2 ^ k : ℕ) : ℝ≥0∞) * p_enn)) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hLcard) bot_le
            refine h2.trans_eq ?_
            have hnat : ((r + 1 : ℕ) : ℝ≥0∞) * (k : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞) =
                ENNReal.ofReal (((r + 1) * k * 2 ^ k : ℕ) : ℝ) := by
              rw [ENNReal.ofReal_natCast]
              norm_cast
            dsimp [p_enn]
            rw [← mul_assoc, ← mul_assoc, hnat, ← ENNReal.ofReal_mul (by positivity)]
    have hsum := summable_bad_event_bound k d
    have htsum_eq :
        (∑' r : ℕ, ENNReal.ofReal ((((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r)) =
          ENNReal.ofReal (∑' r : ℕ, (((r + 1) * k * 2 ^ k : ℕ) : ℝ) * blockProbBound d r) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun r => mul_nonneg (by positivity) (blockProbBound_nonneg d r)) hsum).symm
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hEr_le)
    rw [htsum_eq]
    exact ENNReal.ofReal_ne_top
  have hX0_ae : ∀ᵐ x ∂μ, x ∈ Ω_base ∧ ∀ d : ℕ, ∃ r_star : ℕ, ∀ r ≥ r_star, x ∉ E_r d r := by
    have hall : ∀ᵐ x ∂μ, ∀ d : ℕ, ∃ r_star : ℕ, ∀ r ≥ r_star, x ∉ E_r d r := by
      rw [ae_all_iff]
      intro d
      filter_upwards [hEr_ae d] with x hx
      exact Filter.eventually_atTop.mp hx
    filter_upwards [hΩ_ae, hall] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  let X0 : Set X :=
    { x | x ∈ Ω_base ∧ ∀ d : ℕ, ∃ r_star : ℕ, ∀ r ≥ r_star, x ∉ E_r d r }
  have hμX0 : μ X0ᶜ = 0 := ae_iff.mp hX0_ae
  refine ⟨X0, hμX0, fun x hx d => ?_⟩
  rcases hx with ⟨hxΩ, hxd⟩
  obtain ⟨r_star, hr_star⟩ := hxd d
  refine carleson_of_good_point F P K f hf CK1 Mf hCK1 hMf1 hK1 r0 hr0_ge2 x d r_star
    hxΩ.1 hxΩ.2 fun L r hrL hrs i S hi R1 R2 hR1 hR12 hR2 Q hQd => ?_
  have hx_not_Er : x ∉ E_r d r := hr_star r hrs
  have hLr : L ≤ r := by
    have := hrL_quad L
    omega
  have hx_not_Ebad : x ∉ E_bad d L r i S := by
    intro hmem
    apply hx_not_Er
    dsimp [E_r]
    have hLmem : L ∈ (Finset.range (r + 1)).filter (fun L' => r_L L' ≤ r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hLr), hrL⟩
    have hSmem : S ∈ elemSets k i := by simp [elemSets, hi]
    exact Set.mem_biUnion hLmem
      (Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion hSmem hmem))
  exact hE_bad_good d L r i S hrL hi x hxΩ hx_not_Ebad R1 R2 hR1 hR12 hR2 Q hQd

/-! ### Stage 4: Reflection Reduction (`HMinusMod` to `HPlusMod`), Completeness, and Theorem 1.3 -/

private def negPolyQ (p : Polynomial ℚ) : Polynomial ℚ :=
  p.comp (-Polynomial.X)

private def negPolyR (q : Polynomial ℝ) : Polynomial ℝ :=
  q.comp (-Polynomial.X)

private def negKernel (K : ℤ → ℂ) : ℤ → ℂ :=
  fun n => K (-n)

private lemma negPolyQ_involutive (p : Polynomial ℚ) : negPolyQ (negPolyQ p) = p := by
  unfold negPolyQ
  rw [Polynomial.comp_assoc]
  simp

private lemma negPolyQ_natDegree_le (p : Polynomial ℚ) : (negPolyQ p).natDegree ≤ p.natDegree := by
  unfold negPolyQ
  calc
    (p.comp (-Polynomial.X)).natDegree
      ≤ p.natDegree * (-Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_comp_le
    _ = p.natDegree := by simp

private lemma negPolyQ_natDegree (p : Polynomial ℚ) : (negPolyQ p).natDegree = p.natDegree := by
  apply le_antisymm (negPolyQ_natDegree_le p)
  calc
    p.natDegree = (negPolyQ (negPolyQ p)).natDegree := by rw [negPolyQ_involutive]
    _ ≤ (negPolyQ p).natDegree := negPolyQ_natDegree_le (negPolyQ p)

private lemma negPolyR_natDegree_le (q : Polynomial ℝ) : (negPolyR q).natDegree ≤ q.natDegree := by
  unfold negPolyR
  calc
    (q.comp (-Polynomial.X)).natDegree
      ≤ q.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_comp_le
    _ = q.natDegree := by simp

private lemma negPolyR_eval (q : Polynomial ℝ) (t : ℝ) : (negPolyR q).eval t = q.eval (-t) := by
  simp [negPolyR, Polynomial.eval_comp]

private lemma evalInt_negPolyQ (p : Polynomial ℚ) (n : ℤ) :
    evalInt (negPolyQ p) n = evalInt p (-n) := by
  unfold evalInt negPolyQ
  congr 1
  simp [Polynomial.eval_comp]

private lemma isAdmissiblePoly_neg {k : ℕ} {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) : IsAdmissiblePoly (fun j => negPolyQ (P j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j n
    obtain ⟨z, hz⟩ := hP.1 j (-n)
    refine ⟨z, ?_⟩
    simpa [negPolyQ, Polynomial.eval_comp] using hz
  · intro j
    rw [negPolyQ_natDegree]
    exact hP.2.1 j
  · intro i j hij
    have hsub : negPolyQ (P i) - negPolyQ (P j) = negPolyQ (P i - P j) := by
      simp [negPolyQ, Polynomial.sub_comp]
    rw [hsub, negPolyQ_natDegree]
    exact hP.2.2 i j hij

private lemma isSizeOneKernel_neg {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK) :
    IsSizeOneKernel (negKernel K) CK := by
  refine ⟨hK.1, fun n hn => ?_⟩
  have h1 := hK.2 (-n) (neg_ne_zero.mpr hn)
  simpa [negKernel] using h1

private lemma HMinusMod_eq_HPlusMod_neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (Q : Polynomial ℝ) (R : ℕ) (x : X) :
    HMinusMod F P K f Q R x =
      HPlusMod F (fun j => negPolyQ (P j)) (negKernel K) f (negPolyR Q) R x := by
  unfold HMinusMod HPlusMod
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [negKernel, negPolyR_eval, deltaTerm, evalInt_negPolyQ]

private lemma exists_tendsto_of_cauchy_nat {a : ℕ → ℂ}
    (hC : ∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
      ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ‖a R2 - a R1‖ < ε) :
    ∃ L : ℂ, Tendsto a atTop (𝓝 L) := by
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R0, _, hR0⟩ := hC ε hε
    refine ⟨R0, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_comm, dist_eq_norm]
      exact hR0 m n hm hmn
    · rw [dist_eq_norm]
      exact hR0 n m hn hnm
  exact cauchySeq_tendsto_of_complete hcauchy

/-- **Theorem 1.3:** Simultaneous all-degree multilinear polynomial Carleson uniform
Cauchy convergence and a.e. maximal finiteness on `𝒟_log^∞`. -/
theorem theorem_1_3 {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDini F ⊤ (f j)) :
    ∃ X0 : Set X, μ X0ᶜ = 0 ∧
      ∀ x ∈ X0, ∀ d : ℕ,
        -- (a) Uniform Cauchy convergence over deg Q ≤ d for both H^+ and H^-
        (∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖HPlusMod F P K f Q R2 x - HPlusMod F P K f Q R1 x‖ < ε ∧
            ‖HMinusMod F P K f Q R2 x - HMinusMod F P K f Q R1 x‖ < ε) ∧
        -- (a') Pointwise convergence for every Q of degree ≤ d
        (∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          (∃ Lp : ℂ, Tendsto (fun R => HPlusMod F P K f Q R x) atTop (𝓝 Lp)) ∧
          (∃ Lm : ℂ, Tendsto (fun R => HMinusMod F P K f Q R x) atTop (𝓝 Lm)) ∧
          (∃ L : ℂ, Tendsto (fun R => HMod F P K f Q R x) atTop (𝓝 L))) ∧
        -- (b) A.e. finiteness of maximal polynomial Carleson operator
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ‖HPlusMod F P K f Q R x‖ ≤ B ∧ ‖HMinusMod F P K f Q R x‖ ≤ B) := by
  obtain ⟨X0_pos, hμ_pos, h_pos⟩ := theorem_1_3_plus hT F hk hP hK hf
  obtain ⟨X0_neg, hμ_neg, h_neg⟩ :=
    theorem_1_3_plus hT F hk (isAdmissiblePoly_neg hP) (isSizeOneKernel_neg hK) hf
  let X0 : Set X := X0_pos ∩ X0_neg
  have hμ : μ X0ᶜ = 0 := by
    change μ (X0_pos ∩ X0_neg)ᶜ = 0
    rw [compl_inter]
    exact measure_union_null hμ_pos hμ_neg
  refine ⟨X0, hμ, fun x hx d => ?_⟩
  rcases hx with ⟨hx_pos, hx_neg⟩
  rcases h_pos x hx_pos d with ⟨hCauchy_pos, ⟨B_pos, hB_pos⟩⟩
  rcases h_neg x hx_neg d with ⟨hCauchy_neg, ⟨B_neg, hB_neg⟩⟩
  have hCauchy_both : ∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
      ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ‖HPlusMod F P K f Q R2 x - HPlusMod F P K f Q R1 x‖ < ε ∧
        ‖HMinusMod F P K f Q R2 x - HMinusMod F P K f Q R1 x‖ < ε := by
    intro ε hε
    obtain ⟨R0p, hR0p1, hR0p⟩ := hCauchy_pos ε hε
    obtain ⟨R0m, _, hR0m⟩ := hCauchy_neg ε hε
    refine ⟨max R0p R0m, hR0p1.trans (le_max_left _ _), fun R1 R2 hR1 hR12 Q hQd => ?_⟩
    refine ⟨hR0p R1 R2 ((le_max_left _ _).trans hR1) hR12 Q hQd, ?_⟩
    rw [HMinusMod_eq_HPlusMod_neg, HMinusMod_eq_HPlusMod_neg]
    exact hR0m R1 R2 ((le_max_right _ _).trans hR1) hR12 (negPolyR Q)
      ((negPolyR_natDegree_le Q).trans hQd)
  refine ⟨hCauchy_both, ?_, ?_⟩
  · intro Q hQd
    obtain ⟨Lp, hLp⟩ := exists_tendsto_of_cauchy_nat fun ε hε => by
      obtain ⟨R0, hR01, hR0⟩ := hCauchy_both ε hε
      exact ⟨R0, hR01, fun R1 R2 hR1 hR12 => (hR0 R1 R2 hR1 hR12 Q hQd).1⟩
    obtain ⟨Lm, hLm⟩ := exists_tendsto_of_cauchy_nat fun ε hε => by
      obtain ⟨R0, hR01, hR0⟩ := hCauchy_both ε hε
      exact ⟨R0, hR01, fun R1 R2 hR1 hR12 => (hR0 R1 R2 hR1 hR12 Q hQd).2⟩
    refine ⟨⟨Lp, hLp⟩, ⟨Lm, hLm⟩, ⟨Lp + Lm, ?_⟩⟩
    unfold HMod
    exact hLp.add hLm
  · refine ⟨max B_pos B_neg, fun R hR Q hQd => ?_⟩
    refine ⟨(hB_pos R hR Q hQd).trans (le_max_left _ _), ?_⟩
    rw [HMinusMod_eq_HPlusMod_neg]
    exact (hB_neg R hR (negPolyR Q) ((negPolyR_natDegree_le Q).trans hQd)).trans
      (le_max_right _ _)

end MultilinearErgodic
end
