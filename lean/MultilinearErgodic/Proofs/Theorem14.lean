-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import MultilinearErgodic.Engines.Lepingle
public import MultilinearErgodic.Engines.AzumaNet
public import MultilinearErgodic.Core.Shells
public import MultilinearErgodic.Core.PolySep
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Theorem 1.4: Higher-Dimensional `ℤᵈ` Multilinear Calderón–Zygmund Singular Integrals
and Multivariate Polynomial Carleson Operators

Proves parts (a) and (b) of Theorem 1.4 via the disjoint cone partition
`ℤᵈ \ {0} = ⨆_{q=1}^d C_q`, reflection symmetry, and coordinate-directed slab martingales.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-! ### Stage 1: Phase Helpers, Cone Partition, Reflection Symmetry, and Slab Bounds -/

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma linfNormZd_le_iff {d R : ℕ} {n : Fin d → ℤ} :
    linfNormZd n ≤ R ↔ ∀ q : Fin d, (n q).natAbs ≤ R := by
  simp [linfNormZd]

private lemma le_linfNormZd {d : ℕ} (n : Fin d → ℤ) (q : Fin d) :
    (n q).natAbs ≤ linfNormZd n :=
  Finset.le_sup (f := fun r : Fin d => (n r).natAbs) (Finset.mem_univ q)

private lemma linfNormZd_neg {d : ℕ} (n : Fin d → ℤ) :
    linfNormZd (-n) = linfNormZd n := by
  simp [linfNormZd]

private lemma mem_cubeAnnulus_iff {d R : ℕ} {n : Fin d → ℤ} :
    n ∈ cubeAnnulus d R ↔ 1 ≤ linfNormZd n ∧ linfNormZd n ≤ R := by
  simp only [cubeAnnulus, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    linfNormZd_le_iff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h2, fun q => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun q => ?_, h1⟩⟩
  · have := h1 q; omega
  · have := h2 q; omega

/-- Coordinate cone `{n ∈ cubeAnnulus d R : |n_q| = ‖n‖_∞ and ∀ r < q, |n_r| < ‖n‖_∞}`. -/
private def coneCoord (d : ℕ) (q : Fin d) (R : ℕ) : Finset (Fin d → ℤ) :=
  (cubeAnnulus d R).filter (fun n =>
    (n q).natAbs = linfNormZd n ∧ ∀ r : Fin d, r < q → (n r).natAbs < linfNormZd n)

/-- Positive half-cone `C_q^+(R)`. -/
private def conePos (d : ℕ) (q : Fin d) (R : ℕ) : Finset (Fin d → ℤ) :=
  (cubeAnnulus d R).filter (fun n =>
    n q = (linfNormZd n : ℤ) ∧ ∀ r : Fin d, r < q → (n r).natAbs < (n q).natAbs)

/-- Negative half-cone `C_q^-(R)`. -/
private def coneNeg (d : ℕ) (q : Fin d) (R : ℕ) : Finset (Fin d → ℤ) :=
  (cubeAnnulus d R).filter (fun n =>
    n q = -(linfNormZd n : ℤ) ∧ ∀ r : Fin d, r < q → (n r).natAbs < (n q).natAbs)

private lemma cubeAnnulus_eq_biUnion_coneCoord (d R : ℕ) :
    cubeAnnulus d R = (Finset.univ : Finset (Fin d)).biUnion (fun q => coneCoord d q R) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, coneCoord, Finset.mem_filter]
  refine ⟨fun hn => ?_, fun ⟨_, h⟩ => h.1⟩
  have h1 : 1 ≤ linfNormZd n := (mem_cubeAnnulus_iff.mp hn).1
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have : linfNormZd n = 0 := by simp [linfNormZd, h0]
    omega
  obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun r : Fin d => (n r).natAbs)
  change linfNormZd n = (n r0).natAbs at hr0
  let A : Finset (Fin d) := Finset.univ.filter (fun r => (n r).natAbs = linfNormZd n)
  have hAne : A.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0.symm⟩⟩
  let q : Fin d := A.min' hAne
  have hqA : q ∈ A := Finset.min'_mem A hAne
  refine ⟨q, hn, (Finset.mem_filter.mp hqA).2, fun r hr => ?_⟩
  have hr_not : r ∉ A := fun hrA => not_le_of_gt hr (Finset.min'_le A r hrA)
  have hne_r : (n r).natAbs ≠ linfNormZd n := by
    intro heq
    exact hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
  exact lt_of_le_of_ne (le_linfNormZd n r) hne_r

private lemma pairwiseDisjoint_coneCoord (d R : ℕ) :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (fun q => coneCoord d q R) := by
  intro q1 _ q2 _ hne
  change Disjoint (coneCoord d q1 R) (coneCoord d q2 R)
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  simp only [coneCoord, Finset.mem_filter] at hn1 hn2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hn2.2.2 q1 hlt; omega
  · have := hn1.2.2 q2 hgt; omega

private lemma coneCoord_filter_pos (d : ℕ) (q : Fin d) (R : ℕ) :
    (coneCoord d q R).filter (fun n => 0 < n q) = conePos d q R := by
  ext n
  simp only [coneCoord, conePos, Finset.mem_filter]
  refine ⟨fun ⟨⟨hn, hq, hlt⟩, hpos⟩ => ⟨hn, ?_, ?_⟩, fun ⟨hn, hq, hlt⟩ => ⟨⟨hn, ?_, ?_⟩, ?_⟩⟩
  · omega
  · simpa [hq] using hlt
  · omega
  · have h1 : (n q).natAbs = linfNormZd n := by omega
    simpa [h1] using hlt
  · have h1 : 1 ≤ linfNormZd n := (mem_cubeAnnulus_iff.mp hn).1
    omega

private lemma coneCoord_filter_not_pos (d : ℕ) (q : Fin d) (R : ℕ) :
    (coneCoord d q R).filter (fun n => ¬ 0 < n q) = coneNeg d q R := by
  ext n
  simp only [coneCoord, coneNeg, Finset.mem_filter]
  refine ⟨fun ⟨⟨hn, hq, hlt⟩, hneg⟩ => ⟨hn, ?_, ?_⟩, fun ⟨hn, hq, hlt⟩ => ⟨⟨hn, ?_, ?_⟩, ?_⟩⟩
  · have h1 : 1 ≤ linfNormZd n := (mem_cubeAnnulus_iff.mp hn).1
    omega
  · simpa [hq] using hlt
  · omega
  · have h1 : (n q).natAbs = linfNormZd n := by omega
    simpa [h1] using hlt
  · have h1 : 1 ≤ linfNormZd n := (mem_cubeAnnulus_iff.mp hn).1
    omega

private lemma sum_cubeAnnulus_eq_sum_cones {M : Type*} [AddCommMonoid M]
    (d R : ℕ) (Φ : (Fin d → ℤ) → M) :
    ∑ n ∈ cubeAnnulus d R, Φ n =
      ∑ q : Fin d, ((∑ n ∈ conePos d q R, Φ n) + (∑ n ∈ coneNeg d q R, Φ n)) := by
  rw [cubeAnnulus_eq_biUnion_coneCoord d R,
    Finset.sum_biUnion (pairwiseDisjoint_coneCoord d R)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← coneCoord_filter_pos d q R, ← coneCoord_filter_not_pos d q R,
    Finset.sum_filter_add_sum_filter_not]

private lemma neg_mem_conePos_iff {d : ℕ} {q : Fin d} {R : ℕ} {n : Fin d → ℤ} :
    -n ∈ conePos d q R ↔ n ∈ coneNeg d q R := by
  simp only [conePos, coneNeg, Finset.mem_filter, mem_cubeAnnulus_iff, linfNormZd_neg,
    Pi.neg_apply, Int.natAbs_neg]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩⟩

private lemma sum_coneNeg_eq_sum_conePos {M : Type*} [AddCommMonoid M]
    (d : ℕ) (q : Fin d) (R : ℕ) (Φ : (Fin d → ℤ) → M) :
    ∑ n ∈ coneNeg d q R, Φ n = ∑ m ∈ conePos d q R, Φ (-m) := by
  refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
  · intro n hn
    exact neg_mem_conePos_iff.mpr hn
  · intro n1 _ n2 _ h
    exact neg_injective h
  · intro m hm
    refine ⟨-m, ?_, neg_neg m⟩
    rw [← neg_mem_conePos_iff, neg_neg]
    exact hm
  · intro n _
    rw [neg_neg]

/-- Hyperplane slab `S_{q, s} := {n ∈ C_q^+(s) : n_q = s}` at level `s ≥ 1`. -/
private def slab (d : ℕ) (q : Fin d) (s : ℕ) : Finset (Fin d → ℤ) :=
  (conePos d q s).filter (fun n => n q = (s : ℤ))

private lemma mem_slab_iff {d : ℕ} {q : Fin d} {s : ℕ} {n : Fin d → ℤ} :
    n ∈ slab d q s ↔
      1 ≤ s ∧ linfNormZd n = s ∧ n q = (s : ℤ) ∧ ∀ r : Fin d, r < q → (n r).natAbs < s := by
  simp only [slab, conePos, Finset.mem_filter, mem_cubeAnnulus_iff]
  refine ⟨fun ⟨⟨⟨h1, h2⟩, hq, hlt⟩, hqs⟩ => ?_, fun ⟨hs, hnorm, hqs, hlt⟩ => ?_⟩
  · have hnorm : linfNormZd n = s := by omega
    refine ⟨by omega, hnorm, hqs, fun r hr => ?_⟩
    have := hlt r hr; omega
  · refine ⟨⟨⟨by omega, by omega⟩, by omega, fun r hr => ?_⟩, hqs⟩
    have := hlt r hr; omega

private lemma conePos_eq_biUnion_slab (d : ℕ) (q : Fin d) (R : ℕ) :
    conePos d q R = (Finset.Icc 1 R).biUnion (fun s => slab d q s) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_slab_iff, conePos, Finset.mem_filter,
    mem_cubeAnnulus_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hq, hlt⟩ => ?_, fun ⟨s, ⟨hs1, hsR⟩, _, hnorm, hqs, hlt⟩ => ?_⟩
  · refine ⟨linfNormZd n, ⟨h1, h2⟩, h1, rfl, hq, fun r hr => ?_⟩
    have := hlt r hr; omega
  · refine ⟨⟨by omega, by omega⟩, by omega, fun r hr => ?_⟩
    have := hlt r hr; omega

private lemma pairwiseDisjoint_slab (d : ℕ) (q : Fin d) (R : ℕ) :
    ((Finset.Icc 1 R : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun s => slab d q s) := by
  intro s1 _ s2 _ hne
  change Disjoint (slab d q s1) (slab d q s2)
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  rw [mem_slab_iff] at hn1 hn2
  omega

private lemma sum_conePos_eq_sum_slabs {M : Type*} [AddCommMonoid M]
    (d : ℕ) (q : Fin d) (R : ℕ) (Φ : (Fin d → ℤ) → M) :
    ∑ n ∈ conePos d q R, Φ n = ∑ s ∈ Finset.Icc 1 R, ∑ n ∈ slab d q s, Φ n := by
  rw [conePos_eq_biUnion_slab d q R, Finset.sum_biUnion (pairwiseDisjoint_slab d q R)]

private lemma card_slab_le {d : ℕ} (_hd : 1 ≤ d) (q : Fin d) {s : ℕ} (hs : 1 ≤ s) :
    (slab d q s).card ≤ (3 * s) ^ (d - 1) := by
  let Box : Finset ({r : Fin d // r ≠ q} → ℤ) :=
    Fintype.piFinset (fun _ : {r : Fin d // r ≠ q} => Finset.Icc (-(s : ℤ)) (s : ℤ))
  let proj : (Fin d → ℤ) → ({r : Fin d // r ≠ q} → ℤ) := fun n r => n r.1
  have hinj : Set.InjOn proj (slab d q s) := by
    intro n1 hn1 n2 hn2 heq
    rw [Finset.mem_coe, mem_slab_iff] at hn1 hn2
    ext r
    by_cases hr : r = q
    · subst hr; omega
    · exact congrFun heq ⟨r, hr⟩
  have hmaps : Set.MapsTo proj (slab d q s) Box := by
    intro n hn
    rw [Finset.mem_coe, mem_slab_iff] at hn
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_Icc]
    have hle : (n r.1).natAbs ≤ s := hn.2.1 ▸ le_linfNormZd n r.1
    change -(s : ℤ) ≤ n r.1 ∧ n r.1 ≤ (s : ℤ)
    omega
  have hcard1 : (slab d q s).card ≤ Box.card :=
    Finset.card_le_card_of_injOn proj hmaps hinj
  have hcard_box : Box.card = (2 * s + 1) ^ (d - 1) := by
    simp only [Box, Fintype.card_piFinset, Finset.prod_const]
    have hIcc : (Finset.Icc (-(s : ℤ)) (s : ℤ)).card = 2 * s + 1 := by
      rw [Int.card_Icc]
      omega
    have hsub : (Finset.univ : Finset {r : Fin d // r ≠ q}).card = d - 1 := by
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hIcc, hsub]
  calc (slab d q s).card ≤ Box.card := hcard1
    _ = (2 * s + 1) ^ (d - 1) := hcard_box
    _ ≤ (3 * s) ^ (d - 1) := Nat.pow_le_pow_left (by omega) (d - 1)

private lemma sum_slab_norm_kernel_le {d : ℕ} (hd : 1 ≤ d) (q : Fin d) {s : ℕ} (hs : 1 ≤ s)
    {K : (Fin d → ℤ) → ℂ} {CK : ℝ} (hK : IsSizeDKernel d K CK) :
    ∑ n ∈ slab d q s, ‖K n‖ ≤ (3 : ℝ) ^ (d - 1) * CK / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_each : ∀ n ∈ slab d q s, ‖K n‖ ≤ CK / ((s : ℝ) ^ d) := by
    intro n hn
    rw [mem_slab_iff] at hn
    have hnz : linfNormZd n ≠ 0 := by omega
    simpa [hn.2.1] using hK.2 n hnz
  calc ∑ n ∈ slab d q s, ‖K n‖
      ≤ ∑ _n ∈ slab d q s, (CK / ((s : ℝ) ^ d)) := Finset.sum_le_sum h_each
    _ = ((slab d q s).card : ℝ) * (CK / ((s : ℝ) ^ d)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((3 * s) ^ (d - 1) : ℕ) : ℝ) * (CK / ((s : ℝ) ^ d)) := by
        gcongr
        · exact div_nonneg hK.1 (pow_nonneg hs_pos.le d)
        · exact_mod_cast card_slab_le hd q hs
    _ = (3 : ℝ) ^ (d - 1) * CK / (s : ℝ) := by
        push_cast
        rw [mul_pow]
        have hd_eq : (s : ℝ) ^ d = (s : ℝ) ^ (d - 1) * (s : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
        rw [hd_eq]
        have hpow_ne : (s : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hs_pos.ne'
        field_simp [hpow_ne, hs_pos.ne']

/-! ### Reflection Helpers and Positive-Cone Truncated Operator -/

private def negC {k : ℕ} (c : Fin k → ℤ) : Fin k → ℤ := fun j => -c j

private def negK {d : ℕ} (K : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ := fun n => K (-n)

private def negQ {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ s ∈ Q.support, MvPolynomial.monomial s ((-1 : ℝ) ^ (s.sum fun _ e => e) * Q.coeff s)

private lemma negC_nz {k : ℕ} {c : Fin k → ℤ} (hc : ∀ j, c j ≠ 0) :
    ∀ j, negC c j ≠ 0 :=
  fun j => neg_ne_zero.mpr (hc j)

private lemma negC_inj {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective c) :
    Function.Injective (negC c) :=
  fun _ _ h => hc (neg_injective h)

private lemma negK_isSizeDKernel {d : ℕ} {K : (Fin d → ℤ) → ℂ} {CK : ℝ}
    (hK : IsSizeDKernel d K CK) : IsSizeDKernel d (negK K) CK := by
  refine ⟨hK.1, fun n hn => ?_⟩
  have hn' : linfNormZd (-n) ≠ 0 := by rwa [linfNormZd_neg]
  simpa [negK, linfNormZd_neg] using hK.2 (-n) hn'

private lemma negQ_zero {d : ℕ} : negQ (0 : MvPolynomial (Fin d) ℝ) = 0 := by
  simp [negQ]

private lemma totalDegree_negQ_le {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) :
    (negQ Q).totalDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff] at hm
  have hmQ : m ∈ Q.support := by
    by_contra hnot
    apply hm
    unfold negQ
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hms
    · subst hms; exact absurd hs hnot
    · rfl
  exact Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ e => e) hmQ

private lemma eval_negQ {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) (v : Fin d → ℝ) :
    MvPolynomial.eval v (negQ Q) = MvPolynomial.eval (-v) Q := by
  unfold negQ
  rw [map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ s.support, (-v i) ^ s i) =
      (-1 : ℝ) ^ (s.sum fun _ e => e) * ∏ i ∈ s.support, v i ^ s i := by
    have h1 : ∀ i ∈ s.support, (-v i) ^ s i = (-1 : ℝ) ^ s i * v i ^ s i := by
      intro i _
      rw [← mul_pow, neg_one_mul]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  simp only [Pi.neg_apply, Finsupp.prod]
  rw [hprod]
  ring

/-- Positive half-cone truncated operator `H_{R, q}^{(d), +}(x; Q)`. -/
private def HPosCone {d k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d) (q : Fin d)
    (c : Fin k → ℤ) (K : (Fin d → ℤ) → ℂ) (f : Fin k → X → ℂ)
    (Q : MvPolynomial (Fin d) ℝ) (R : ℕ) (x : X) : ℂ :=
  ∑ n ∈ conePos d q R,
    K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q) *
      ((∏ j : Fin k, f j (A.act (fun r => c j * n r) x)) -
       (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x)))

private lemma HZd_eq_sum_HPosCone {d k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (c : Fin k → ℤ) (K : (Fin d → ℤ) → ℂ) (f : Fin k → X → ℂ)
    (Q : MvPolynomial (Fin d) ℝ) (R : ℕ) (x : X) :
    HZd F hd c K f Q R x =
      ∑ q : Fin d, (HPosCone F hd q c K f Q R x +
        HPosCone F hd q (negC c) (negK K) f (negQ Q) R x) := by
  unfold HZd
  rw [sum_cubeAnnulus_eq_sum_cones d R]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [sum_coneNeg_eq_sum_conePos d q R]
  unfold HPosCone
  refine Finset.sum_congr rfl fun m _ => ?_
  have hev : MvPolynomial.eval (fun r => ((-m) r : ℝ)) Q =
      MvPolynomial.eval (fun r => (m r : ℝ)) (negQ Q) := by
    rw [eval_negQ]
    exact congrArg (fun v => MvPolynomial.eval v Q) (by ext r; simp)
  have hact : ∀ j : Fin k, (fun r : Fin d => c j * (-m) r) =
      (fun r : Fin d => negC c j * m r) := by
    intro j
    ext r
    simp [negC]
  simp only [hev, hact, negK]

/-! ### Elementary Numerical Series Bounds (Dyadic Harmonic and Residue Inverse-Square) -/

private lemma harmonic_dyadic_le (M : ℕ) :
    ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ M - 1), (1 / (s : ℝ)) ≤ (M : ℝ) := by
  let block : ℕ → Finset ℕ := fun m => Finset.Ico (2 ^ m) (2 ^ (m + 1))
  let hfun : ℕ → ℝ := fun s => 1 / (s : ℝ)
  have hsub : Finset.Icc (1 : ℕ) (2 ^ M - 1) ⊆ (Finset.range M).biUnion block := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs_lt : s < 2 ^ M := by
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      omega
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 s, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hs_lt
    · simp only [block, Finset.mem_Ico]
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) s⟩
  have hdisj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint block := by
    intro m1 _ m2 _ hne
    change Disjoint (block m1) (block m2)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [block, Finset.mem_Ico] at hs1 hs2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m1 + 1) ≤ 2 ^ m2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ (m2 + 1) ≤ 2 ^ m1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hblock_le : ∀ m : ℕ, ∑ s ∈ block m, hfun s ≤ 1 := by
    intro m
    have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have heach : ∀ s ∈ block m, hfun s ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by
      intro s hs
      simp only [block, Finset.mem_Ico] at hs
      exact one_div_le_one_div_of_le hpow_pos (by exact_mod_cast hs.1)
    calc ∑ s ∈ block m, hfun s
        ≤ ∑ _s ∈ block m, (1 / ((2 ^ m : ℕ) : ℝ)) := Finset.sum_le_sum heach
      _ = ((block m).card : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          simp only [block, Nat.card_Ico]
          have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
          rw [hcard]
          exact mul_one_div_cancel hpow_pos.ne'
  calc ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ M - 1), hfun s
      ≤ ∑ s ∈ (Finset.range M).biUnion block, hfun s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by dsimp [hfun]; positivity)
    _ = ∑ m ∈ Finset.range M, ∑ s ∈ block m, hfun s := Finset.sum_biUnion hdisj
    _ ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum (fun m _ => hblock_le m)
    _ = (M : ℝ) := by simp

private lemma arith_prog_inv_sq_sum_le {s0 DL : ℕ} (hs0 : 1 ≤ s0) (hDL : 1 ≤ DL) (J : ℕ) :
    ∑ m ∈ Finset.range J, (1 / ((s0 + m * DL : ℝ) ^ 2)) ≤
      1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)) := by
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDL_pos : (0 : ℝ) < (DL : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases J with _ | M
  · simp; positivity
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  suffices htail : ∑ n ∈ Finset.range M, (1 / ((s0 + ((n + 1 : ℕ) : ℝ) * DL) ^ 2)) ≤
      1 / ((s0 : ℝ) * (DL : ℝ)) by linarith
  have hterm : ∀ n : ℕ, 1 / ((s0 + ((n + 1 : ℕ) : ℝ) * DL) ^ 2) ≤
      (1 / (DL : ℝ)) * (1 / (s0 + (n : ℝ) * DL) - 1 / (s0 + ((n + 1 : ℕ) : ℝ) * DL)) := by
    intro n
    have ha : (0 : ℝ) < (s0 : ℝ) + (n : ℝ) * (DL : ℝ) := by positivity
    have hb : (0 : ℝ) < (s0 : ℝ) + ((n + 1 : ℕ) : ℝ) * (DL : ℝ) := by positivity
    have hrhs : (1 / (DL : ℝ)) * (1 / (s0 + (n : ℝ) * DL) - 1 / (s0 + ((n + 1 : ℕ) : ℝ) * DL)) =
        1 / ((s0 + (n : ℝ) * DL) * (s0 + ((n + 1 : ℕ) : ℝ) * DL)) := by
      field_simp [hDL_pos.ne', ha.ne', hb.ne']
      push_cast
      ring
    rw [hrhs]
    refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ hb.le
    push_cast
    linarith
  calc ∑ n ∈ Finset.range M, (1 / ((s0 + ((n + 1 : ℕ) : ℝ) * DL) ^ 2))
      ≤ ∑ n ∈ Finset.range M,
          ((1 / (DL : ℝ)) * (1 / (s0 + (n : ℝ) * DL) - 1 / (s0 + ((n + 1 : ℕ) : ℝ) * DL))) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = (1 / (DL : ℝ)) *
          ∑ n ∈ Finset.range M, (1 / (s0 + (n : ℝ) * DL) - 1 / (s0 + ((n + 1 : ℕ) : ℝ) * DL)) := by
        rw [← Finset.mul_sum]
    _ = (1 / (DL : ℝ)) * (1 / (s0 : ℝ) - 1 / (s0 + (M : ℝ) * DL)) := by
        rw [Finset.sum_range_sub' (fun n : ℕ => 1 / ((s0 : ℝ) + (n : ℝ) * (DL : ℝ))) M]
        simp
    _ ≤ (1 / (DL : ℝ)) * (1 / (s0 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hM_pos : (0 : ℝ) ≤ 1 / ((s0 : ℝ) + (M : ℝ) * (DL : ℝ)) := by positivity
        linarith
    _ = 1 / ((s0 : ℝ) * (DL : ℝ)) := by ring

private lemma residue_inv_sq_sum_le {s0 DL R b : ℕ} (hs0 : 1 ≤ s0) (hDL : 1 ≤ DL) :
    ∑ s ∈ (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b), (1 / (s : ℝ)) ^ 2 ≤
      1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)) := by
  let S := (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b)
  let J := R / DL + 1
  let φ : ℕ → ℕ := fun s => (s - s0) / DL
  let g : ℕ → ℝ := fun m => 1 / ((s0 + m * DL : ℝ) ^ 2)
  have hmaps : Set.MapsTo φ S (Finset.range J) := by
    intro s hs
    simp only [S, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
    rw [Finset.mem_range]
    have hdiv : (s - s0) / DL ≤ R / DL := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn φ S := by
    intro s1 hs1 s2 hs2 hdiv
    simp only [S, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs1 hs2 hdiv
    have h1 : s1 - s0 = DL * ((s1 - s0) / DL) + (s1 - s0) % DL := (Nat.div_add_mod _ _).symm
    have h2 : s2 - s0 = DL * ((s2 - s0) / DL) + (s2 - s0) % DL := (Nat.div_add_mod _ _).symm
    rw [hdiv, hs1.2] at h1
    rw [hs2.2] at h2
    have hsub_eq : s1 - s0 = s2 - s0 := h1.trans h2.symm
    omega
  calc ∑ s ∈ S, (1 / (s : ℝ)) ^ 2
      ≤ ∑ s ∈ S, g (φ s) := by
        refine Finset.sum_le_sum fun s hs => ?_
        simp only [S, φ, g, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        have hle : s0 + ((s - s0) / DL) * DL ≤ s := by
          have h1 : DL * ((s - s0) / DL) + (s - s0) % DL = s - s0 := Nat.div_add_mod (s - s0) DL
          have h2 : ((s - s0) / DL) * DL = DL * ((s - s0) / DL) := Nat.mul_comm _ _
          omega
        have hpos : (0 : ℝ) < ((s0 + ((s - s0) / DL) * DL : ℕ) : ℝ) ^ 2 := by positivity
        have hsr : ((s0 + ((s - s0) / DL) * DL : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hle
        rw [one_div_pow]
        have hcast : ((s0 + ((s - s0) / DL) * DL : ℕ) : ℝ) =
            (s0 : ℝ) + (((s - s0) / DL : ℕ) : ℝ) * (DL : ℝ) := by push_cast; ring
        rw [← hcast]
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hsr 2)
    _ = ∑ m ∈ S.image φ, g m := (Finset.sum_image hinj).symm
    _ ≤ ∑ m ∈ Finset.range J, g m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [g]; positivity)
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        exact hmaps hs
    _ ≤ 1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)) :=
        arith_prog_inv_sq_sum_le hs0 hDL J

/-! ### Stage 2: `AeEqSigma`, Coordinate Filtrations, Multiscale Shells, and Slab Peeling -/

private lemma mp_symm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) : MeasurePreserving e.symm μ μ := by
  refine ⟨e.symm.measurable, ?_⟩
  conv_lhs => rw [← he.map_eq]
  rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]

private lemma aeEqSigma_refl {X : Type*} {m : MeasurableSpace X} [m0 : MeasurableSpace X]
    (μ : Measure X) : AeEqSigma μ m m :=
  ⟨fun s hs => ⟨s, hs, Filter.Eventually.of_forall fun _ => Iff.rfl⟩,
   fun t ht => ⟨t, ht, Filter.Eventually.of_forall fun _ => Iff.rfl⟩⟩

private lemma aeEqSigma_symm {X : Type*} {m1 m2 : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} (h : AeEqSigma μ m1 m2) : AeEqSigma μ m2 m1 :=
  ⟨fun s hs => let ⟨t, ht, hst⟩ := h.2 s hs; ⟨t, ht, hst.symm⟩,
   fun t ht => let ⟨s, hs, hst⟩ := h.1 t ht; ⟨s, hs, hst.symm⟩⟩

private lemma aeEqSigma_trans {X : Type*} {m1 m2 m3 : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} (h12 : AeEqSigma μ m1 m2) (h23 : AeEqSigma μ m2 m3) :
    AeEqSigma μ m1 m3 := by
  refine ⟨fun s hs => ?_, fun u hu => ?_⟩
  · obtain ⟨t, ht, hst⟩ := h12.1 s hs
    obtain ⟨u, hu, htu⟩ := h23.1 t ht
    exact ⟨u, hu, hst.trans htu⟩
  · obtain ⟨t, ht, htu⟩ := h23.2 u hu
    obtain ⟨s, hs, hst⟩ := h12.2 t ht
    exact ⟨s, hs, hst.trans htu⟩

private lemma aeEqSigma_comap {X : Type*} {m1 m2 : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} (h : AeEqSigma μ m1 m2)
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) :
    AeEqSigma μ (m1.comap e) (m2.comap e) := by
  refine ⟨fun s hs => ?_, fun t ht => ?_⟩
  · rcases (show ∃ s0, MeasurableSet[m1] s0 ∧ e ⁻¹' s0 = s from hs) with ⟨s0, hs0, rfl⟩
    obtain ⟨t0, ht0, hst⟩ := h.1 s0 hs0
    exact ⟨e ⁻¹' t0, ⟨t0, ht0, rfl⟩, he.quasiMeasurePreserving.ae hst⟩
  · rcases (show ∃ t0, MeasurableSet[m2] t0 ∧ e ⁻¹' t0 = t from ht) with ⟨t0, ht0, rfl⟩
    obtain ⟨s0, hs0, hst⟩ := h.2 t0 ht0
    exact ⟨e ⁻¹' s0, ⟨s0, hs0, rfl⟩, he.quasiMeasurePreserving.ae hst⟩

private lemma aeEqSigma_aestronglyMeasurable {X : Type*} {m1 m2 : MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X}
    (h : AeEqSigma μ m1 m2) {f : X → ℂ} (hf : AEStronglyMeasurable[m1] f μ) :
    AEStronglyMeasurable[m2] f μ := by
  have hind : ∀ (c : ℂ) (s : Set X), MeasurableSet[m1] s →
      AEStronglyMeasurable[m2] (s.indicator (Function.const X c)) μ := by
    intro c s hs
    obtain ⟨t, ht, hst⟩ := h.1 s hs
    have htm : StronglyMeasurable[m2] (t.indicator (Function.const X c)) :=
      stronglyMeasurable_const.indicator ht
    have heq : (s.indicator (Function.const X c)) =ᵐ[μ] (t.indicator (Function.const X c)) := by
      filter_upwards [hst] with x hx
      by_cases hxs : x ∈ s
      · simp [hxs, hx.mp hxs]
      · simp [hxs, mt hx.mpr hxs]
    exact htm.aestronglyMeasurable.congr heq.symm
  have hsf : ∀ φ : @SimpleFunc X m1 ℂ, AEStronglyMeasurable[m2] φ μ := by
    intro φ
    refine @SimpleFunc.induction X ℂ m1 _ (fun ψ => AEStronglyMeasurable[m2] ψ μ) ?_ ?_ φ
    · intro c s hs
      simpa [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, Set.piecewise_eq_indicator] using
        hind c s hs
    · intro φ1 φ2 _ h1 h2
      exact h1.add h2
  have hsm : ∀ g : X → ℂ, StronglyMeasurable[m1] g → AEStronglyMeasurable[m2] g μ := by
    intro g ⟨fs, hfs⟩
    choose hn hhn_sm hhn_ae using fun n : ℕ => hsf (fs n)
    have hlim_sm : StronglyMeasurable[m2] (fun x => limUnder atTop (fun n => hn n x)) := by
      let _ : MeasurableSpace X := m2
      exact StronglyMeasurable.limUnder hhn_sm
    refine ⟨fun x => limUnder atTop (fun n => hn n x), hlim_sm, ?_⟩
    filter_upwards [ae_all_iff.mpr hhn_ae] with x hx
    have htend : Tendsto (fun n => hn n x) atTop (𝓝 (g x)) := by
      simpa only [← hx] using hfs x
    exact htend.limUnder_eq.symm
  rcases hf with ⟨g, hg, hfg⟩
  exact (hsm g hg).congr hfg.symm

private lemma aeEqSigma_condExp_ae_eq {X : Type*} {m1 m2 : MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hm1 : m1 ≤ m0) (hm2 : m2 ≤ m0) (h : AeEqSigma μ m1 m2) (f : X → ℂ) :
    μ[f | m1] =ᵐ[μ] μ[f | m2] := by
  by_cases hf : Integrable f μ
  · have : IsFiniteMeasure (μ.trim hm2) := isFiniteMeasure_trim hm2
    refine ae_eq_condExp_of_forall_setIntegral_eq hm2 hf
      (fun _ _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      (aeEqSigma_aestronglyMeasurable h stronglyMeasurable_condExp.aestronglyMeasurable)
    obtain ⟨t, ht, hts⟩ := h.2 s hs
    rw [setIntegral_congr_set hts.symm, setIntegral_condExp hm1 hf ht, setIntegral_congr_set hts]
  · rw [condExp_of_not_integrable hf, condExp_of_not_integrable hf]

private lemma integrable_comp_mp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (f ∘ e) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving he)

private lemma condExp_comp_equiv {X : Type*} {m : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hm : m ≤ m0)
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) {f : X → ℂ} (hf : Integrable f μ) :
    μ[f ∘ e | m.comap e] =ᵐ[μ] (μ[f | m]) ∘ e := by
  have hmc : m.comap e ≤ m0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact e.measurable (hm s hs)
  have : IsFiniteMeasure (μ.trim hmc) := isFiniteMeasure_trim hmc
  have hf_comp : Integrable (f ∘ e) μ := integrable_comp_mp he hf
  have hg_comp : Integrable ((μ[f | m]) ∘ e) μ := integrable_comp_mp he integrable_condExp
  have hsm_comp : StronglyMeasurable[m.comap e] ((μ[f | m]) ∘ e) :=
    stronglyMeasurable_condExp.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmc hf_comp
    (fun _ _ _ => hg_comp.integrableOn) (fun s hs _ => ?_)
    hsm_comp.aestronglyMeasurable).symm
  rcases (show ∃ t, MeasurableSet[m] t ∧ e ⁻¹' t = s from hs) with ⟨t, ht, rfl⟩
  have hchg : ∀ h : X → ℂ, Integrable h μ →
      ∫ x in e ⁻¹' t, (h ∘ e) x ∂μ = ∫ y in t, h y ∂μ := by
    intro h hh
    have hmt : MeasurableSet[m0] t := hm t ht
    have hpre : MeasurableSet[m0] (e ⁻¹' t) := e.measurable hmt
    have h1 : ∫ x in e ⁻¹' t, (h ∘ e) x ∂μ = ∫ x, (t.indicator h) (e x) ∂μ := by
      rw [← integral_indicator hpre]
      congr 1
    have h2 : ∫ y, (t.indicator h) y ∂μ = ∫ y, (t.indicator h) y ∂(Measure.map e μ) := by
      rw [he.map_eq]
    have hasm_map : AEStronglyMeasurable (t.indicator h) (Measure.map e μ) := by
      rw [he.map_eq]
      exact hh.aestronglyMeasurable.indicator hmt
    rw [h1, ← integral_indicator hmt, h2, integral_map e.measurable.aemeasurable hasm_map]
  rw [hchg (μ[f | m]) integrable_condExp, setIntegral_condExp hm hf ht, ← hchg f hf]

/-! ### `ℤᵈ`-Action Measure Preservation and Filtration Shifts -/

private lemma mp_iterNatEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    ∀ m : ℕ, MeasurePreserving (iterNatEquiv T m) μ μ
  | 0 => MeasurePreserving.id μ
  | m + 1 => hT.comp (mp_iterNatEquiv hT m)

private lemma mp_iterEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    ∀ z : ℤ, MeasurePreserving (iterEquiv T z) μ μ
  | Int.ofNat m => mp_iterNatEquiv hT m
  | Int.negSucc m => mp_iterNatEquiv (mp_symm hT) (m + 1)

private lemma mp_act {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : ZdAction d μ) (v : Fin d → ℤ) : MeasurePreserving (A.act v) μ μ := by
  unfold ZdAction.act
  let step : (X ≃ᵐ X) → Fin d → (X ≃ᵐ X) := fun a r => a.trans (iterEquiv (A.gen r) (v r))
  have hfold : ∀ (l : List (Fin d)) (acc : X ≃ᵐ X), MeasurePreserving acc μ μ →
      MeasurePreserving (l.foldl step acc : X ≃ᵐ X) μ μ := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons r rs ih =>
        intro acc hacc
        exact ih (step acc r) ((mp_iterEquiv (A.mp r) (v r)).comp hacc)
  exact hfold (List.finRange d) (MeasurableEquiv.refl X) (MeasurePreserving.id μ)

private lemma comap_symm_shift {X : Type*} {sigma : ℤ → MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (hcov : ∀ m : ℤ, AeEqSigma μ ((sigma m).comap T) (sigma (m + 1))) (m : ℤ) :
    AeEqSigma μ ((sigma m).comap T.symm) (sigma (m - 1)) := by
  have h1 := aeEqSigma_comap (hcov (m - 1)) (mp_symm hT)
  have hcomp : ((sigma (m - 1)).comap T).comap T.symm = sigma (m - 1) := by
    rw [MeasurableSpace.comap_comp]
    have : (T : X → X) ∘ (T.symm : X → X) = id := T.self_comp_symm
    rw [this, MeasurableSpace.comap_id]
  rw [hcomp, sub_add_cancel] at h1
  exact aeEqSigma_symm h1

private lemma comap_iterNat_shift {X : Type*} {sigma : ℤ → MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {δ : ℤ} (hcov : ∀ m : ℤ, AeEqSigma μ ((sigma m).comap T) (sigma (m + δ))) :
    ∀ (k : ℕ) (m : ℤ), AeEqSigma μ ((sigma m).comap (iterNatEquiv T k)) (sigma (m + (k : ℤ) * δ))
  | 0, m => by
      have h0 : (sigma m).comap (iterNatEquiv T 0) = sigma m := MeasurableSpace.comap_id
      rw [h0, Nat.cast_zero, zero_mul, add_zero]
      exact aeEqSigma_refl μ
  | k + 1, m => by
      have hcomp : (sigma m).comap (iterNatEquiv T (k + 1)) =
          ((sigma m).comap T).comap (iterNatEquiv T k) := by
        change (sigma m).comap ((T : X → X) ∘ (iterNatEquiv T k : X → X)) = _
        rw [MeasurableSpace.comap_comp]
      rw [hcomp]
      have h1 := aeEqSigma_comap (hcov m) (mp_iterNatEquiv hT k)
      have h2 := comap_iterNat_shift hT hcov k (m + δ)
      have heq : m + δ + (k : ℤ) * δ = m + ((k + 1 : ℕ) : ℤ) * δ := by push_cast; ring
      rw [heq] at h2
      exact aeEqSigma_trans h1 h2

private lemma comap_iterEquiv_coord {d : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (q r : Fin d) (z m : ℤ) :
    AeEqSigma μ ((F.sigma q m).comap (iterEquiv (A.gen r) z))
      (F.sigma q (m + if r = q then z else 0)) := by
  by_cases hrq : r = q
  · subst hrq
    simp only [↓reduceIte]
    cases z with
    | ofNat k =>
        change AeEqSigma μ ((F.sigma r m).comap (iterNatEquiv (A.gen r) k))
          (F.sigma r (m + (k : ℤ)))
        simpa using comap_iterNat_shift (A.mp r) (δ := 1)
          (fun a => F.covariant_self r a) k m
    | negSucc k =>
        change AeEqSigma μ ((F.sigma r m).comap (iterNatEquiv (A.gen r).symm (k + 1)))
          (F.sigma r (m + Int.negSucc k))
        have hsym := comap_symm_shift (A.mp r) (F.covariant_self r)
        have h := comap_iterNat_shift (mp_symm (A.mp r)) (δ := -1)
          (fun a => by simpa [sub_eq_add_neg] using hsym a) (k + 1) m
        have heq : m + ((k + 1 : ℕ) : ℤ) * (-1) = m + Int.negSucc k := by omega
        rwa [heq] at h
  · simp only [hrq, ↓reduceIte, add_zero]
    have hinv : ∀ a : ℤ, AeEqSigma μ ((F.sigma q a).comap (A.gen r)) (F.sigma q a) :=
      fun a => F.invariant_other q r a hrq
    cases z with
    | ofNat k =>
        change AeEqSigma μ ((F.sigma q m).comap (iterNatEquiv (A.gen r) k)) (F.sigma q m)
        simpa using comap_iterNat_shift (A.mp r) (δ := 0)
          (fun a => by simpa using hinv a) k m
    | negSucc k =>
        change AeEqSigma μ ((F.sigma q m).comap (iterNatEquiv (A.gen r).symm (k + 1)))
          (F.sigma q m)
        have hinv_sym : ∀ a : ℤ,
            AeEqSigma μ ((F.sigma q a).comap (A.gen r).symm) (F.sigma q a) := by
          intro a
          have h1 := aeEqSigma_comap (hinv a) (mp_symm (A.mp r))
          have hcomp : ((F.sigma q a).comap (A.gen r)).comap (A.gen r).symm = F.sigma q a := by
            rw [MeasurableSpace.comap_comp, (A.gen r).self_comp_symm, MeasurableSpace.comap_id]
          rw [hcomp] at h1
          exact aeEqSigma_symm h1
        simpa using comap_iterNat_shift (mp_symm (A.mp r)) (δ := 0)
          (fun a => by simpa using hinv_sym a) (k + 1) m

private lemma comap_sigma_act {d : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d) (v : Fin d → ℤ) (a : ℤ) :
    AeEqSigma μ ((F.sigma q a).comap (A.act v)) (F.sigma q (a + v q)) := by
  unfold ZdAction.act
  let step : (X ≃ᵐ X) → Fin d → (X ≃ᵐ X) := fun b r => b.trans (iterEquiv (A.gen r) (v r))
  have hfold : ∀ (l : List (Fin d)) (acc : X ≃ᵐ X), MeasurePreserving acc μ μ →
      ∀ m : ℤ,
        AeEqSigma μ ((F.sigma q m).comap (l.foldl step acc : X ≃ᵐ X))
          ((F.sigma q (m + (l.map (fun r => if r = q then v r else 0)).sum)).comap acc) := by
    intro l
    induction l with
    | nil =>
        intro acc _ m
        simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
        exact aeEqSigma_refl μ
    | cons r rs ih =>
        intro acc hacc m
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        let nextAcc : X ≃ᵐ X := step acc r
        have hmp_next : MeasurePreserving nextAcc μ μ :=
          (mp_iterEquiv (A.mp r) (v r)).comp hacc
        have h1 := ih nextAcc hmp_next m
        let M : ℤ := m + (rs.map (fun r' => if r' = q then v r' else 0)).sum
        have hcomp : (F.sigma q M).comap nextAcc =
            ((F.sigma q M).comap (iterEquiv (A.gen r) (v r))).comap acc := by
          change (F.sigma q M).comap ((iterEquiv (A.gen r) (v r) : X → X) ∘ (acc : X → X)) = _
          rw [MeasurableSpace.comap_comp]
        have h2 := aeEqSigma_comap (comap_iterEquiv_coord F q r (v r) M) hacc
        have heq : M + (if r = q then v r else 0) =
            m + ((if r = q then v r else 0) +
              (rs.map (fun r' => if r' = q then v r' else 0)).sum) := by
          dsimp [M]; ring
        rw [heq] at h2
        rw [show m + (rs.map (fun r' => if r' = q then v r' else 0)).sum = M from rfl, hcomp] at h1
        exact aeEqSigma_trans h1 h2
  have h0 := hfold (List.finRange d) (MeasurableEquiv.refl X) (MeasurePreserving.id μ) a
  have hsum : ((List.finRange d).map (fun r => if r = q then v r else 0)).sum = v q := by
    rw [← Fin.sum_univ_def]
    simp
  have hrefl : (F.sigma q (a + v q)).comap (MeasurableEquiv.refl X) = F.sigma q (a + v q) :=
    MeasurableSpace.comap_id
  rw [hsum, hrefl] at h0
  exact h0

/-- The `q`-th 1D `CovariantFiltration` extracted from `F : CoordFiltrations A`. -/
private def coordFiltration {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d) :
    CovariantFiltration μ (A.gen q) where
  sigma := F.sigma q
  le_ambient := F.le_ambient q
  mono := F.mono q
  covariant := F.covariant_self q
  generates := F.generates q

private lemma aeEq_iInf_of_forall {X : Type*} {sigma : ℤ → MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X}
    (hmono : Monotone sigma) {u : Set X}
    (hu : ∀ m : ℤ, ∃ t : Set X, MeasurableSet[sigma m] t ∧ u =ᵐ[μ] t) :
    ∃ t : Set X, MeasurableSet[⨅ m : ℤ, sigma m] t ∧ u =ᵐ[μ] t := by
  choose t ht_meas htu using fun k : ℕ => hu (-(k : ℤ))
  let A : ℕ → Set X := fun n => ⋃ k : ℕ, ⋃ (_ : n ≤ k), t k
  let t_inf : Set X := ⋂ n : ℕ, A n
  have hA_anti : Antitone A := by
    intro n1 n2 hn x hx
    simp only [A, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨k, hk, hxk⟩
    exact ⟨k, le_trans hn hk, hxk⟩
  refine ⟨t_inf, ?_, ?_⟩
  · rw [MeasurableSpace.measurableSet_iInf]
    intro m
    let N : ℕ := m.natAbs
    have hshift : t_inf = ⋂ n : ℕ, A (n + N) := by
      ext x
      simp only [t_inf, Set.mem_iInter]
      refine ⟨fun h n => h (n + N), fun h n => ?_⟩
      by_cases hN : N ≤ n
      · have := h (n - N)
        rwa [Nat.sub_add_cancel hN] at this
      · exact hA_anti (Nat.le_of_not_le hN) (by simpa using h 0)
    rw [hshift]
    refine @MeasurableSet.iInter _ _ (sigma m) _ _ fun n =>
      @MeasurableSet.iUnion _ _ (sigma m) _ _ fun k =>
      @MeasurableSet.iUnion _ _ (sigma m) _ _ fun hnk => ?_
    have hle : -(k : ℤ) ≤ m := by
      have : N ≤ k := by omega
      dsimp [N] at this
      omega
    exact hmono hle _ (ht_meas k)
  · have hae_all : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∈ u ↔ x ∈ t k :=
      ae_all_iff.mpr htu
    filter_upwards [hae_all] with x hx
    simp only [t_inf, A, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun hxu n => ⟨n, le_rfl, (hx n).mp hxu⟩, fun h => ?_⟩
    rcases h 0 with ⟨k, _, hxk⟩
    exact (hx k).mpr hxk

private lemma comap_sigma_act_symm {d : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d) (v : Fin d → ℤ) (a : ℤ) :
    AeEqSigma μ ((F.sigma q a).comap (A.act v).symm) (F.sigma q (a - v q)) := by
  have h1 := aeEqSigma_comap (comap_sigma_act F q v (a - v q)) (mp_symm (mp_act A v))
  have hcomp : ((F.sigma q (a - v q)).comap (A.act v)).comap (A.act v).symm =
      F.sigma q (a - v q) := by
    rw [MeasurableSpace.comap_comp, (A.act v).self_comp_symm, MeasurableSpace.comap_id]
  rw [hcomp, sub_add_cancel] at h1
  exact aeEqSigma_symm h1

private lemma comap_tail_act {d : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d) (v : Fin d → ℤ) :
    AeEqSigma μ (((coordFiltration F q).tailSigma).comap (A.act v))
      (coordFiltration F q).tailSigma := by
  refine ⟨fun s hs => ?_, fun t ht => ?_⟩
  · rcases (show ∃ s0, MeasurableSet[(coordFiltration F q).tailSigma] s0 ∧
        (A.act v) ⁻¹' s0 = s from hs) with ⟨s0, hs0, rfl⟩
    rw [CovariantFiltration.tailSigma, MeasurableSpace.measurableSet_iInf] at hs0
    refine aeEq_iInf_of_forall (F.mono q) fun m => ?_
    have hm : MeasurableSet[(F.sigma q (m - v q)).comap (A.act v)] ((A.act v) ⁻¹' s0) :=
      ⟨s0, hs0 (m - v q), rfl⟩
    obtain ⟨t, ht, hst⟩ := (comap_sigma_act F q v (m - v q)).1 _ hm
    rw [sub_add_cancel] at ht
    exact ⟨t, ht, hst⟩
  · rw [CovariantFiltration.tailSigma, MeasurableSpace.measurableSet_iInf] at ht
    have hsym : ∃ s0 : Set X, MeasurableSet[(coordFiltration F q).tailSigma] s0 ∧
        (A.act v).symm ⁻¹' t =ᵐ[μ] s0 := by
      refine aeEq_iInf_of_forall (F.mono q) fun m => ?_
      have hm : MeasurableSet[(F.sigma q (m + v q)).comap (A.act v).symm]
          ((A.act v).symm ⁻¹' t) := ⟨t, ht (m + v q), rfl⟩
      obtain ⟨s1, hs1, hts1⟩ := (comap_sigma_act_symm F q v (m + v q)).1 _ hm
      rw [add_sub_cancel_right] at hs1
      exact ⟨s1, hs1, hts1⟩
    obtain ⟨s0, hs0, hts0⟩ := hsym
    have hpre : ∀ᵐ x ∂μ, (A.act v) x ∈ (A.act v).symm ⁻¹' t ↔ (A.act v) x ∈ s0 :=
      (mp_act A v).quasiMeasurePreserving.ae hts0
    refine ⟨(A.act v) ⁻¹' s0, ⟨s0, hs0, rfl⟩, ?_⟩
    filter_upwards [hpre] with x hx
    simpa using hx.symm

private lemma coord_tail_aeEq {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d) (q : Fin d) :
    AeEqSigma μ (coordFiltration F q).tailSigma (F.tailSigma hd) :=
  F.common_tail q ⟨0, hd⟩

private lemma coord_tail_condExp_ae_eq {d : ℕ} {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ZdAction d μ} (F : CoordFiltrations A)
    (hd : 1 ≤ d) (q : Fin d) (f : X → ℂ) :
    μ[f | (coordFiltration F q).tailSigma] =ᵐ[μ] μ[f | F.tailSigma hd] :=
  aeEqSigma_condExp_ae_eq (coordFiltration F q).tailSigma_le_ambient
    ((iInf_le (F.sigma ⟨0, hd⟩) 0).trans (F.le_ambient ⟨0, hd⟩ 0))
    (coord_tail_aeEq F hd q) f

private lemma symModulus_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (Fq : CovariantFiltration μ T) (p : ℝ≥0∞) (f : X → ℂ) (m : ℕ) :
    0 ≤ symModulus Fq p f m :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma symModulusZd_nonneg {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (p : ℝ≥0∞) (f : X → ℂ) (m : ℕ) :
    0 ≤ symModulusZd F hd p f m := by
  unfold symModulusZd
  exact le_trans (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Finset.le_sup' (fun q : Fin d =>
      (eLpNorm (f - μ[f | F.sigma q (m : ℤ)]) p μ).toReal +
        (eLpNorm (μ[f | F.sigma q (-(m : ℤ))] - μ[f | F.tailSigma hd]) p μ).toReal)
      (Finset.mem_univ ⟨0, hd⟩))

private lemma coord_symModulus_le {d : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (q : Fin d) (p : ℝ≥0∞) (f : X → ℂ) (m : ℕ) :
    symModulus (coordFiltration F q) p f m ≤ symModulusZd F hd p f m := by
  unfold symModulus symModulusZd
  have hsigma : (coordFiltration F q).sigma = F.sigma q := rfl
  rw [hsigma]
  have hcongr : eLpNorm (μ[f | F.sigma q (-(m : ℤ))] -
      μ[f | (coordFiltration F q).tailSigma]) p μ =
      eLpNorm (μ[f | F.sigma q (-(m : ℤ))] - μ[f | F.tailSigma hd]) p μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [coord_tail_condExp_ae_eq F hd q f] with x hx
    simp [hx]
  rw [hcongr]
  exact Finset.le_sup' (fun r : Fin d =>
    (eLpNorm (f - μ[f | F.sigma r (m : ℤ)]) p μ).toReal +
      (eLpNorm (μ[f | F.sigma r (-(m : ℤ))] - μ[f | F.tailSigma hd]) p μ).toReal)
    (Finset.mem_univ q)

private lemma coord_inLogDini {d : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (q : Fin d) {p : ℝ≥0∞} {f : X → ℂ} (hf : InLogDiniZd F hd p f) :
    InLogDini (coordFiltration F q) p f := by
  refine ⟨hf.1, Summable.of_nonneg_of_le (fun L => ?_) (fun L => ?_) hf.2⟩
  · exact mul_nonneg (by positivity) (symModulus_nonneg _ _ _ _)
  · exact mul_le_mul_of_nonneg_left (coord_symModulus_le F hd q p f (2 ^ L)) (by positivity)

/-! ### Multiscale Elementary Product Expansion -/

private def ringExt {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (Fq : CovariantFiltration μ T) (f : X → ℂ) : ℕ → X → ℂ
  | 0 => 0
  | L + 1 => shellRing Fq f L

private def approxExt {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (Fq : CovariantFiltration μ T) (f : X → ℂ) : ℕ → X → ℂ
  | 0 => μ[f | Fq.tailSigma]
  | L + 1 => shellApprox Fq f L

private lemma approxExt_eq_ringExt_add_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (Fq : CovariantFiltration μ T) (f : X → ℂ) (M : ℕ) :
    approxExt Fq f M = ringExt Fq f M + μ[f | Fq.tailSigma] := by
  cases M with
  | zero => ext x; simp [approxExt, ringExt]
  | succ L => rfl

private lemma approxExt_succ_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (Fq : CovariantFiltration μ T) (f : X → ℂ) (L : ℕ) :
    approxExt Fq f (L + 1) - approxExt Fq f L = shellDelta Fq f L := by
  cases L with
  | zero =>
      ext x
      simp [approxExt, shellApprox, shellDelta]
  | succ M => rfl

/-- The `k · 2^{k-1}` elementary index pairs `(i, S)` with `i ∈ S ⊆ Fin k`. -/
private def elemPairs (k : ℕ) : Finset (Σ _i : Fin k, Finset (Fin k)) :=
  (Finset.univ : Finset (Fin k)).sigma (fun i =>
    (Finset.univ : Finset (Fin k)).powerset.filter (fun S => i ∈ S))

private lemma card_elemPairs {k : ℕ} (_hk : 1 ≤ k) :
    (elemPairs k).card = k * 2 ^ (k - 1) := by
  unfold elemPairs
  rw [Finset.card_sigma]
  have hcard : ∀ i : Fin k,
      ((Finset.univ : Finset (Fin k)).powerset.filter (fun S => i ∈ S)).card = 2 ^ (k - 1) := by
    intro i
    have hbij : ((Finset.univ : Finset (Fin k)).powerset.filter (fun S => i ∈ S)).card =
        ((Finset.univ.erase i).powerset).card := by
      refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase i (Finset.subset_univ S)
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
        rw [← Finset.insert_erase hS1.2, ← Finset.insert_erase hS2.2, heq]
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨insert i T, ?_, Finset.erase_insert (fun hi => (Finset.mem_erase.mp (hT hi)).1 rfl)⟩
        simp
    rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [Finset.sum_congr rfl (fun i _ => hcard i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private def elemFactor {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    {k : ℕ} (Fq : CovariantFiltration μ T) (f : Fin k → X → ℂ)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (j : Fin k) : X → ℂ :=
  if j = i then shellDelta Fq (f j) L
  else if j ∈ S then (if j < i then ringExt Fq (f j) L else ringExt Fq (f j) (L + 1))
  else μ[f j | Fq.tailSigma]

private lemma prod_sub_prod_eq_sum_fin {k : ℕ} (A B : Fin k → ℂ) :
    (∏ j : Fin k, B j) - (∏ j : Fin k, A j) =
      ∑ i : Fin k, (B i - A i) *
        ∏ j ∈ Finset.univ.erase i, (if j < i then A j else B j) := by
  let P : ℕ → ℂ := fun m => ∏ j : Fin k, if j.1 < m then A j else B j
  have hP0 : P 0 = ∏ j : Fin k, B j := rfl
  have hPk : P k = ∏ j : Fin k, A j := by
    dsimp [P]; refine Finset.prod_congr rfl fun j _ => if_pos j.2
  rw [← hP0, ← hPk, ← Finset.sum_range_sub' P k, ← Fin.sum_univ_eq_sum_range (fun m => P m - P (m + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : P i.1 = B i * ∏ j ∈ Finset.univ.erase i, (if j < i then A j else B j) := by
    dsimp [P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [if_neg (lt_irrefl i.1)]
    rfl
  have h2 : P (i.1 + 1) = A i * ∏ j ∈ Finset.univ.erase i, (if j < i then A j else B j) := by
    dsimp [P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [if_pos (Nat.lt_succ_self i.1)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hiff : (j.1 < i.1 + 1) ↔ (j < i) := by
      rw [Fin.lt_def]; omega
    by_cases hlt : j < i
    · rw [if_pos (hiff.mpr hlt), if_pos hlt]
    · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
  rw [h1, h2, ← sub_mul]

private lemma prod_approxExt_sub_eq_sum_elemPairs {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} {k : ℕ} (Fq : CovariantFiltration μ T)
    (f : Fin k → X → ℂ) (L : ℕ) (pt : Fin k → X) :
    (∏ j : Fin k, approxExt Fq (f j) (L + 1) (pt j)) -
      (∏ j : Fin k, approxExt Fq (f j) L (pt j)) =
      ∑ p ∈ elemPairs k, ∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (pt j) := by
  rw [prod_sub_prod_eq_sum_fin, elemPairs, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfactor : ∀ j ∈ Finset.univ.erase i,
      (if j < i then approxExt Fq (f j) L (pt j) else approxExt Fq (f j) (L + 1) (pt j)) =
        (if j < i then ringExt Fq (f j) L (pt j) else ringExt Fq (f j) (L + 1) (pt j)) +
          μ[f j | Fq.tailSigma] (pt j) := by
    intro j _
    split_ifs <;> simp [approxExt_eq_ringExt_add_tail]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T _
    simp
  · intro T1 hT1 T2 hT2 heq
    rw [Finset.mem_powerset] at hT1 hT2
    have hi1 : i ∉ T1 := fun h => (Finset.mem_erase.mp (hT1 h)).1 rfl
    have hi2 : i ∉ T2 := fun h => (Finset.mem_erase.mp (hT2 h)).1 rfl
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    refine ⟨S.erase i, Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ S)),
      Finset.insert_erase hS.2⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hhead : approxExt Fq (f i) (L + 1) (pt i) - approxExt Fq (f i) L (pt i) =
        elemFactor Fq f L i (insert i T) i (pt i) := by
      have := congrFun (approxExt_succ_sub Fq (f i) L) (pt i)
      simpa [elemFactor] using this
    rw [hhead]
    dsimp only
    congr 1
    have hpart : Finset.univ.erase i = T ∪ ((Finset.univ.erase i) \ T) :=
      (Finset.union_sdiff_of_subset hT).symm
    have hdisj : Disjoint T ((Finset.univ.erase i) \ T) := disjoint_sdiff_self_right
    conv_rhs => rw [hpart, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjne : j ≠ i := fun h => hiT (h ▸ hj)
      simp only [elemFactor, hjne, ↓reduceIte, Finset.mem_insert, hj, or_true]
      split_ifs <;> rfl
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_sdiff, Finset.mem_erase] at hj
      simp [elemFactor, hj.1.1, hj.2]

private lemma ringExt_props {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (Fq : CovariantFiltration μ T)
    {g : X → ℂ} (hg : MemLp g ⊤ μ) (L M : ℕ) (hML : M ≤ L + 1) :
    MemLp (ringExt Fq g M) ⊤ μ ∧
    (eLpNorm (ringExt Fq g M) ⊤ μ).toReal ≤ 2 * (eLpNorm g ⊤ μ).toReal ∧
    StronglyMeasurable[Fq.sigma (2 ^ L : ℤ)] (ringExt Fq g M) ∧
    μ[ringExt Fq g M | Fq.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0 := by
  cases M with
  | zero =>
      have h0 : (eLpNorm (ringExt Fq g 0) ⊤ μ).toReal ≤ 2 * (eLpNorm g ⊤ μ).toReal := by
        simp only [ringExt, eLpNorm_zero, ENNReal.toReal_zero]
        exact mul_nonneg zero_le_two ENNReal.toReal_nonneg
      refine ⟨MemLp.zero, h0, stronglyMeasurable_zero, ?_⟩
      change μ[(0 : X → ℂ) | Fq.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0
      rw [condExp_zero]
  | succ L' =>
      have hL' : L' ≤ L := Nat.le_of_succ_le_succ hML
      have h31 := lemma_3_1_comm Fq hg L' (p := 2) (Or.inl rfl)
      have hmem : MemLp (shellRing Fq g L') ⊤ μ := by
        unfold shellRing
        exact (MemLp.condExp le_top hg).sub (MemLp.condExp le_top hg)
      have hle_pos : (2 ^ L' : ℤ) ≤ (2 ^ L : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hL'
      have hle_neg : -(2 ^ L : ℤ) ≤ -(2 ^ L' : ℤ) := neg_le_neg hle_pos
      have hsm : StronglyMeasurable[Fq.sigma (2 ^ L : ℤ)] (shellRing Fq g L') :=
        h31.2.1.1.mono (Fq.mono hle_pos)
      have hzero : μ[shellRing Fq g L' | Fq.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0 := by
        have htower := condExp_condExp_of_le (Fq.mono hle_neg) (Fq.le_ambient _)
          (f := shellRing Fq g L') (μ := μ)
        refine htower.symm.trans ?_
        refine (condExp_congr_ae h31.2.1.2.2.1).trans ?_
        rw [condExp_zero]
      exact ⟨hmem, h31.1.2.1, hsm, hzero⟩

private lemma elemFactor_props {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {k : ℕ} (Fq : CovariantFiltration μ T)
    {f : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ)
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (hiS : i ∈ S) :
    (∀ j : Fin k, MemLp (elemFactor Fq f L i S j) ⊤ μ) ∧
    (∀ j ∈ S, StronglyMeasurable[Fq.sigma (2 ^ L : ℤ)] (elemFactor Fq f L i S j) ∧
      μ[elemFactor Fq f L i S j | Fq.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0) ∧
    (∀ j ∉ S, StronglyMeasurable[Fq.tailSigma] (elemFactor Fq f L i S j)) ∧
    (∀ j : Fin k, j ≠ i →
      (eLpNorm (elemFactor Fq f L i S j) ⊤ μ).toReal ≤ 2 * (eLpNorm (f j) ⊤ μ).toReal) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    unfold elemFactor
    split_ifs with hji hjS hlt
    · subst hji
      have hring : ∀ M : ℕ, MemLp (shellRing Fq (f j) M) ⊤ μ := fun M =>
        (MemLp.condExp le_top (hf j)).sub (MemLp.condExp le_top (hf j))
      have happ : ∀ M : ℕ, MemLp (shellApprox Fq (f j) M) ⊤ μ := fun M =>
        (hring M).add (MemLp.condExp le_top (hf j))
      cases L with
      | zero => exact hring 0
      | succ M => exact (happ (M + 1)).sub (happ M)
    · exact (ringExt_props Fq (hf j) L L (Nat.le_succ L)).1
    · exact (ringExt_props Fq (hf j) L (L + 1) le_rfl).1
    · exact MemLp.condExp le_top (hf j)
  · intro j hjS
    unfold elemFactor
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have h31 := lemma_3_1_comm Fq (hf j) L (p := 2) (Or.inl rfl)
      exact ⟨h31.2.1.2.1, h31.2.1.2.2.2⟩
    · simp only [hji, ↓reduceIte, hjS]
      split_ifs with hlt
      · exact ⟨(ringExt_props Fq (hf j) L L (Nat.le_succ L)).2.2.1,
               (ringExt_props Fq (hf j) L L (Nat.le_succ L)).2.2.2⟩
      · exact ⟨(ringExt_props Fq (hf j) L (L + 1) le_rfl).2.2.1,
               (ringExt_props Fq (hf j) L (L + 1) le_rfl).2.2.2⟩
  · intro j hjS
    have hji : j ≠ i := fun h => hjS (h ▸ hiS)
    unfold elemFactor
    simp only [hji, ↓reduceIte, hjS]
    exact stronglyMeasurable_condExp
  · intro j hji
    unfold elemFactor
    simp only [hji, ↓reduceIte]
    split_ifs with hjS hlt
    · exact (ringExt_props Fq (hf j) L L (Nat.le_succ L)).2.1
    · exact (ringExt_props Fq (hf j) L (L + 1) le_rfl).2.1
    · have hle : eLpNorm (μ[f j | Fq.tailSigma]) ⊤ μ ≤ eLpNorm (f j) ⊤ μ :=
        eLpNorm_condExp_le_eLpNorm (f j) le_top
      have h1 := ENNReal.toReal_mono (hf j).eLpNorm_lt_top.ne hle
      have hnn : 0 ≤ (eLpNorm (f j) ⊤ μ).toReal := ENNReal.toReal_nonneg
      linarith

/-! ### Coordinate-Directed Slab Peeling Lemma -/

private lemma ae_norm_le_eLpNorm_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : MemLp g ⊤ μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ (eLpNorm g ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  have hlt : eLpNorm g ⊤ μ < ⊤ := hg.eLpNorm_lt_top
  simpa using ENNReal.toReal_mono hlt.ne (hx.trans eLpNormEssSup_le_eLpNorm_top)

private lemma memLp_top_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g1 g2 : X → ℂ} (h1 : MemLp g1 ⊤ μ) (h2 : MemLp g2 ⊤ μ) :
    MemLp (fun x => g1 x * g2 x) ⊤ μ := by
  refine memLp_top_of_bound (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable)
    ((eLpNorm g1 ⊤ μ).toReal * (eLpNorm g2 ⊤ μ).toReal) ?_
  filter_upwards [ae_norm_le_eLpNorm_top h1, ae_norm_le_eLpNorm_top h2] with x hx1 hx2
  rw [norm_mul]
  exact mul_le_mul hx1 hx2 (norm_nonneg _) ENNReal.toReal_nonneg

private lemma memLp_top_prod {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ι : Type*} (I : Finset ι) {g : ι → X → ℂ}
    (hg : ∀ j ∈ I, MemLp (g j) ⊤ μ) :
    MemLp (fun x => ∏ j ∈ I, g j x) ⊤ μ := by
  induction I using Finset.induction_on with
  | empty =>
      simpa using (memLp_const (1 : ℂ) : MemLp (fun _ : X => (1 : ℂ)) ⊤ μ)
  | insert a I ha ih =>
      have h1 : MemLp (g a) ⊤ μ := hg a (Finset.mem_insert_self a I)
      have h2 : MemLp (fun x => ∏ j ∈ I, g j x) ⊤ μ :=
        ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      have hmul := memLp_top_mul h1 h2
      have hfn : (fun x => g a x * ∏ j ∈ I, g j x) = (fun x => ∏ j ∈ insert a I, g j x) := by
        ext x; rw [Finset.prod_insert ha]
      rwa [← hfn]

private lemma slab_peel {d k : ℕ} {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d)
    {c : Fin k → ℤ} (hc_inj : Function.Injective c)
    (L : ℕ) (S : Finset (Fin k)) (jstar : Fin k) (hjstar : jstar ∈ S)
    (hjmax : ∀ j ∈ S, c j ≤ c jstar)
    (g : Fin k → X → ℂ) (hg_bd : ∀ j, MemLp (g j) ⊤ μ)
    (hg_in : ∀ j ∈ S, StronglyMeasurable[F.sigma q (2 ^ L : ℤ)] (g j) ∧
      μ[g j | F.sigma q (-(2 ^ L : ℤ))] =ᵐ[μ] 0)
    (hg_out : ∀ j ∉ S, StronglyMeasurable[(coordFiltration F q).tailSigma] (g j))
    (α : (Fin d → ℤ) → ℂ) {s : ℕ} (hs : 4 * 2 ^ L ≤ s) :
    let Ys : X → ℂ := fun x =>
      ∑ n ∈ slab d q s, α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)
    MemLp Ys ⊤ μ ∧
    AEStronglyMeasurable[F.sigma q (c jstar * (s : ℤ) + (2 ^ L : ℤ))] Ys μ ∧
    μ[Ys | F.sigma q (c jstar * (s : ℤ) - (2 ^ L : ℤ))] =ᵐ[μ] 0 := by
  intro Ys
  let Fq := coordFiltration F q
  let Mplus : ℤ := c jstar * (s : ℤ) + (2 ^ L : ℤ)
  let Mminus : ℤ := c jstar * (s : ℤ) - (2 ^ L : ℤ)
  have hterm_bd : ∀ n : Fin d → ℤ,
      MemLp (fun x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) ⊤ μ := by
    intro n
    have hprod : MemLp (fun x => ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) ⊤ μ :=
      memLp_top_prod Finset.univ (fun j _ =>
        (hg_bd j).comp_measurePreserving (mp_act A (fun r => c j * n r)))
    exact memLp_top_mul (memLp_const (α n)) hprod
  have hYs_bd : MemLp Ys ⊤ μ := by
    dsimp [Ys]
    induction (slab d q s) using Finset.induction_on with
    | empty =>
        change MemLp (0 : X → ℂ) ⊤ μ
        exact MemLp.zero
    | insert n T hn ih =>
        have hadd := (hterm_bd n).add ih
        have hfn : ((fun x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) +
            (fun x => ∑ m ∈ T, α m * ∏ j : Fin k, g j (A.act (fun r => c j * m r) x))) =
            (fun x => ∑ m ∈ insert n T, α m * ∏ j : Fin k, g j (A.act (fun r => c j * m r) x)) := by
          ext x; simp [Finset.sum_insert hn]
        rwa [← hfn]
  have hfactor_meas : ∀ (n : Fin d → ℤ), n ∈ slab d q s → ∀ j : Fin k,
      (j ∈ S → AEStronglyMeasurable[F.sigma q (c j * (s : ℤ) + (2 ^ L : ℤ))]
        (fun x => g j (A.act (fun r => c j * n r) x)) μ) ∧
      (j ∉ S → AEStronglyMeasurable[Fq.tailSigma]
        (fun x => g j (A.act (fun r => c j * n r) x)) μ) := by
    intro n hn j
    have hnq : n q = (s : ℤ) := (mem_slab_iff.mp hn).2.2.1
    let e := A.act (fun r => c j * n r)
    refine ⟨fun hjS => ?_, fun hjS => ?_⟩
    · have hsm : StronglyMeasurable[(F.sigma q (2 ^ L : ℤ)).comap e] (g j ∘ e) :=
        (hg_in j hjS).1.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
      have hsh := comap_sigma_act F q (fun r => c j * n r) (2 ^ L : ℤ)
      have heq : (2 ^ L : ℤ) + c j * n q = c j * (s : ℤ) + (2 ^ L : ℤ) := by
        rw [hnq]; ring
      rw [heq] at hsh
      exact aeEqSigma_aestronglyMeasurable hsh hsm.aestronglyMeasurable
    · have hsm : StronglyMeasurable[Fq.tailSigma.comap e] (g j ∘ e) :=
        (hg_out j hjS).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
      exact aeEqSigma_aestronglyMeasurable (comap_tail_act F q (fun r => c j * n r))
        hsm.aestronglyMeasurable
  have hterm_meas : ∀ n ∈ slab d q s,
      AEStronglyMeasurable[F.sigma q Mplus]
        (fun x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) μ := by
    intro n hn
    have hprod : AEStronglyMeasurable[F.sigma q Mplus]
        (fun x => ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) μ := by
      have hall : ∀ (I : Finset (Fin k)),
          AEStronglyMeasurable[F.sigma q Mplus]
            (fun x => ∏ j ∈ I, g j (A.act (fun r => c j * n r) x)) μ := by
        intro I
        induction I using Finset.induction_on with
        | empty =>
            simpa using (stronglyMeasurable_const :
              StronglyMeasurable[F.sigma q Mplus] (fun _ : X => (1 : ℂ))).aestronglyMeasurable
        | insert j I hjI ih =>
            have hj_m : AEStronglyMeasurable[F.sigma q Mplus]
                (fun x => g j (A.act (fun r => c j * n r) x)) μ := by
              by_cases hjS : j ∈ S
              · have hle : c j * (s : ℤ) + (2 ^ L : ℤ) ≤ Mplus := by
                  dsimp [Mplus]
                  have := hjmax j hjS
                  have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
                  nlinarith
                exact ((hfactor_meas n hn j).1 hjS).mono (F.mono q hle)
              · exact ((hfactor_meas n hn j).2 hjS).mono (Fq.tailSigma_le Mplus)
            have hmul := hj_m.mul ih
            have hfn : ((fun x => g j (A.act (fun r => c j * n r) x)) *
                (fun x => ∏ j' ∈ I, g j' (A.act (fun r => c j' * n r) x))) =
                (fun x => ∏ j' ∈ insert j I, g j' (A.act (fun r => c j' * n r) x)) := by
              ext x; simp [Finset.prod_insert hjI]
            rwa [← hfn]
      exact hall Finset.univ
    have hsmul := (stronglyMeasurable_const :
      StronglyMeasurable[F.sigma q Mplus] (fun _ : X => α n)).aestronglyMeasurable.mul hprod
    exact hsmul
  have hYs_meas : AEStronglyMeasurable[F.sigma q Mplus] Ys μ := by
    dsimp [Ys]
    have hall : ∀ (T : Finset (Fin d → ℤ)), T ⊆ slab d q s →
        AEStronglyMeasurable[F.sigma q Mplus]
          (fun x => ∑ n ∈ T, α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) μ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          intro _
          change AEStronglyMeasurable[F.sigma q Mplus] (0 : X → ℂ) μ
          exact stronglyMeasurable_zero.aestronglyMeasurable
      | insert n T hn ih =>
          intro hsub
          have hadd := (hterm_meas n (hsub (Finset.mem_insert_self n T))).add
            (ih (fun m hm => hsub (Finset.mem_insert_of_mem hm)))
          have hfn : ((fun x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) +
              (fun x => ∑ m ∈ T, α m * ∏ j : Fin k, g j (A.act (fun r => c j * m r) x))) =
              (fun x => ∑ m ∈ insert n T, α m * ∏ j : Fin k, g j (A.act (fun r => c j * m r) x)) := by
            ext x; simp [Finset.sum_insert hn]
          rwa [← hfn]
    exact hall (slab d q s) Finset.Subset.rfl
  have hterm_zero : ∀ n ∈ slab d q s,
      μ[fun x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x) | F.sigma q Mminus]
        =ᵐ[μ] 0 := by
    intro n hn
    have hnq : n q = (s : ℤ) := (mem_slab_iff.mp hn).2.2.1
    let h_act : Fin k → X → ℂ := fun j x => g j (A.act (fun r => c j * n r) x)
    let P_other : X → ℂ := fun x => ∏ j ∈ Finset.univ.erase jstar, h_act j x
    have hP_meas : AEStronglyMeasurable[F.sigma q Mminus] P_other μ := by
      have hall : ∀ (I : Finset (Fin k)), I ⊆ Finset.univ.erase jstar →
          AEStronglyMeasurable[F.sigma q Mminus] (fun x => ∏ j ∈ I, h_act j x) μ := by
        intro I
        induction I using Finset.induction_on with
        | empty =>
            intro _
            simpa using (stronglyMeasurable_const :
              StronglyMeasurable[F.sigma q Mminus] (fun _ : X => (1 : ℂ))).aestronglyMeasurable
        | insert j I hjI ih =>
            intro hsub
            have hj_ne : j ≠ jstar :=
              (Finset.mem_erase.mp (hsub (Finset.mem_insert_self j I))).1
            have hj_m : AEStronglyMeasurable[F.sigma q Mminus] (h_act j) μ := by
              by_cases hjS : j ∈ S
              · have hlt : c j < c jstar :=
                  lt_of_le_of_ne (hjmax j hjS) (fun heq => hj_ne (hc_inj heq))
                have hgap : (4 : ℤ) * (2 ^ L : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
                have hle : c j * (s : ℤ) + (2 ^ L : ℤ) ≤ Mminus := by
                  dsimp [Mminus]
                  have hpow : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
                  nlinarith
                exact ((hfactor_meas n hn j).1 hjS).mono (F.mono q hle)
              · exact ((hfactor_meas n hn j).2 hjS).mono (Fq.tailSigma_le Mminus)
            have hmul := hj_m.mul (ih (fun m hm => hsub (Finset.mem_insert_of_mem hm)))
            have hfn : (h_act j * fun x => ∏ j' ∈ I, h_act j' x) =
                (fun x => ∏ j' ∈ insert j I, h_act j' x) := by
              ext x; simp [Finset.prod_insert hjI]
            rwa [← hfn]
      exact hall (Finset.univ.erase jstar) Finset.Subset.rfl
    have hP_bd : MemLp P_other ⊤ μ :=
      memLp_top_prod (Finset.univ.erase jstar) (fun j _ =>
        (hg_bd j).comp_measurePreserving (mp_act A (fun r => c j * n r)))
    have hjstar_bd : MemLp (h_act jstar) ⊤ μ :=
      (hg_bd jstar).comp_measurePreserving (mp_act A (fun r => c jstar * n r))
    have hjstar_zero : μ[h_act jstar | F.sigma q Mminus] =ᵐ[μ] 0 := by
      let e := A.act (fun r => c jstar * n r)
      have hsh := comap_sigma_act F q (fun r => c jstar * n r) (-(2 ^ L : ℤ))
      have heq : -(2 ^ L : ℤ) + c jstar * n q = Mminus := by
        dsimp [Mminus]; rw [hnq]; ring
      rw [heq] at hsh
      have hmc_le : (F.sigma q (-(2 ^ L : ℤ))).comap e ≤ m0 := by
        intro w hw
        rcases (show ∃ u, MeasurableSet[F.sigma q (-(2 ^ L : ℤ))] u ∧ e ⁻¹' u = w from hw)
          with ⟨u, hu, rfl⟩
        exact e.measurable (F.le_ambient q _ u hu)
      have hce1 := aeEqSigma_condExp_ae_eq hmc_le (F.le_ambient q Mminus) hsh (h_act jstar)
      have hce2 := condExp_comp_equiv (F.le_ambient q (-(2 ^ L : ℤ)))
        (mp_act A (fun r => c jstar * n r)) ((hg_bd jstar).integrable le_top)
      refine hce1.symm.trans (hce2.trans ?_)
      exact (mp_act A (fun r => c jstar * n r)).quasiMeasurePreserving.ae (hg_in jstar hjstar).2
    have hsplit : (fun x => ∏ j : Fin k, h_act j x) = P_other * h_act jstar := by
      ext x
      dsimp [P_other, h_act]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ jstar)]
    have hprod_int : Integrable (P_other * h_act jstar) μ :=
      (memLp_top_mul hP_bd hjstar_bd).integrable le_top
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hP_meas hprod_int (hjstar_bd.integrable le_top)
    have hprod_zero : μ[fun x => ∏ j : Fin k, h_act j x | F.sigma q Mminus] =ᵐ[μ] 0 := by
      rw [hsplit]
      refine hpull.trans ?_
      filter_upwards [hjstar_zero] with x hx
      simp [hx]
    have hsmul := condExp_smul (α n) (fun x => ∏ j : Fin k, h_act j x) (F.sigma q Mminus) (μ := μ)
    refine hsmul.trans ?_
    filter_upwards [hprod_zero] with x hx
    simp [hx]
  have hYs_zero : μ[Ys | F.sigma q Mminus] =ᵐ[μ] 0 := by
    have hfn : Ys = ∑ n ∈ slab d q s,
        (fun x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x)) := by
      ext x; simp [Ys]
    rw [hfn]
    have hsum := condExp_finsetSum (s := slab d q s)
      (f := fun n x => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) x))
      (fun n _ => (hterm_bd n).integrable le_top) (F.sigma q Mminus) (μ := μ)
    refine hsum.trans ?_
    have hae_all : ∀ᵐ x ∂μ, ∀ n ∈ slab d q s,
        (μ[fun y => α n * ∏ j : Fin k, g j (A.act (fun r => c j * n r) y) |
          F.sigma q Mminus]) x = 0 :=
      (ae_ball_iff (slab d q s).countable_toSet).mpr hterm_zero
    filter_upwards [hae_all] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero hx
  exact ⟨hYs_bd, hYs_meas, hYs_zero⟩

/-! ### Stage 3a: `rVariation` / `rVariationFin` Toolkit and Residue-Class Martingale Engine -/

private lemma rpow_sum_le_sum {ι : Type*} (s : Finset ι) (A : ι → ℝ≥0∞)
    {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, A i ^ r) ^ (1 / r) ≤ ∑ i ∈ s, A i := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hsub : ∀ T : Finset ι, T ⊆ s →
      (∑ i ∈ s, (if i ∈ T then A i else 0) ^ r) ^ (1 / r) ≤ ∑ i ∈ T, A i := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        have h0 : ∑ i ∈ s, (if i ∈ (∅ : Finset ι) then A i else 0) ^ r = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [ENNReal.zero_rpow_of_pos hr0]
        rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]
        exact zero_le
    | insert a T ha ih =>
        intro hTs
        have hsplit : ∀ i ∈ s, (if i ∈ insert a T then A i else 0) =
            (if i = a then A a else 0) + (if i ∈ T then A i else 0) := by
          intro i _
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        calc (∑ i ∈ s, (if i ∈ insert a T then A i else 0) ^ r) ^ (1 / r)
            = (∑ i ∈ s, ((if i = a then A a else 0) + (if i ∈ T then A i else 0)) ^ r) ^ (1 / r) := by
              congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hsplit i hi]
          _ ≤ (∑ i ∈ s, (if i = a then A a else 0) ^ r) ^ (1 / r) +
                (∑ i ∈ s, (if i ∈ T then A i else 0) ^ r) ^ (1 / r) :=
              ENNReal.Lp_add_le s _ _ hr
          _ ≤ A a + ∑ i ∈ T, A i := by
              gcongr
              · have ha_mem : a ∈ s := hTs (Finset.mem_insert_self a T)
                have hsingle : ∑ i ∈ s, (if i = a then A a else 0) ^ r = A a ^ r := by
                  rw [← Finset.add_sum_erase s _ ha_mem]
                  have hrest : ∑ x ∈ s.erase a, (if x = a then A a else 0) ^ r = 0 := by
                    refine Finset.sum_eq_zero fun x hx => ?_
                    rw [if_neg (Finset.mem_erase.mp hx).1, ENNReal.zero_rpow_of_pos hr0]
                  rw [if_pos rfl, hrest, add_zero]
                rw [hsingle, ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
              · exact ih (fun x hx => hTs (Finset.mem_insert_of_mem hx))
          _ = ∑ i ∈ insert a T, A i := (Finset.sum_insert ha).symm
  have hrew : (∑ i ∈ s, A i ^ r) = ∑ i ∈ s, (if i ∈ s then A i else 0) ^ r :=
    Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
  rw [hrew]
  exact hsub s Finset.Subset.rfl

private lemma rVariation_le_iSup_rVariationFin (r : ℝ) (a : ℕ → ℂ) :
    rVariation r a ≤ ⨆ N : ℕ, rVariationFin r N a := by
  unfold rVariation
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun _ => iSup_le fun hR => ?_
  refine le_iSup_of_le (R (Fin.last J)) ?_
  unfold rVariationFin
  exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le R (le_iSup_of_le le_rfl
    (le_iSup_of_le hR le_rfl))))

private lemma rVariationFin_mono_N (r : ℝ) {N1 N2 : ℕ} (hN : N1 ≤ N2) (a : ℕ → ℂ) :
    rVariationFin r N1 a ≤ rVariationFin r N2 a := by
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun m => iSup_le fun hmN => iSup_le fun hm => ?_
  exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le m (le_iSup_of_le (hmN.trans hN)
    (le_iSup_of_le hm le_rfl))))

private lemma strictMono_fin_le {J : ℕ} {m : Fin (J + 1) → ℕ} (hm : StrictMono m) :
    ∀ k : Fin (J + 1), k.1 ≤ m k := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      have hn : n < J + 1 := Nat.lt_of_succ_lt hk
      have hlt : m ⟨n, hn⟩ < m ⟨n + 1, hk⟩ := hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have hprev : n ≤ m ⟨n, hn⟩ := ih hn
      dsimp only
      omega

private lemma aemeasurable_rVariationFin {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : ℝ) (N : ℕ) {a : ℕ → X → ℂ} (ha : ∀ m ≤ N, AEMeasurable (a m) μ) :
    AEMeasurable (fun x => rVariationFin r N (fun m => a m x)) μ := by
  let Idx := Σ (J : Fin (N + 1)), (Fin (J.1 + 1) → Fin (N + 1))
  have heq : (fun x => rVariationFin r N (fun m => a m x)) =
      fun x => ⨆ c : Idx,
        if 1 ≤ c.1.1 ∧ StrictMono (fun k => (c.2 k).1) then
          (∑ j : Fin c.1.1, ‖a (c.2 j.succ).1 x - a (c.2 j.castSucc).1 x‖ₑ ^ r) ^ (1 / r)
        else 0 := by
    ext x
    apply le_antisymm
    · unfold rVariationFin
      refine iSup_le fun J => iSup_le fun hJ => iSup_le fun m => iSup_le fun hmN =>
        iSup_le fun hm => ?_
      have hJN : J < N + 1 := by
        have := strictMono_fin_le hm (Fin.last J)
        simp only [Fin.val_last] at this
        omega
      let mFin : Fin (J + 1) → Fin (N + 1) := fun k =>
        ⟨m k, Nat.lt_succ_of_le ((hm.monotone (Fin.le_last k)).trans hmN)⟩
      let c : Idx := ⟨⟨J, hJN⟩, mFin⟩
      refine le_iSup_of_le c ?_
      have hcond : 1 ≤ c.1.1 ∧ StrictMono (fun k => (c.2 k).1) := ⟨hJ, hm⟩
      rw [if_pos hcond]
    · refine iSup_le fun c => ?_
      split_ifs with hc
      · unfold rVariationFin
        let mNat : Fin (c.1.1 + 1) → ℕ := fun k => (c.2 k).1
        have hmN : mNat (Fin.last c.1.1) ≤ N := Nat.le_of_lt_succ (c.2 _).2
        exact le_iSup_of_le c.1.1 (le_iSup_of_le hc.1 (le_iSup_of_le mNat
          (le_iSup_of_le hmN (le_iSup_of_le hc.2 le_rfl))))
      · exact zero_le
  rw [heq]
  refine AEMeasurable.iSup fun c => ?_
  by_cases hc : 1 ≤ c.1.1 ∧ StrictMono (fun k => (c.2 k).1)
  · have hfn : (fun x =>
        if 1 ≤ c.1.1 ∧ StrictMono (fun k => (c.2 k).1) then
          (∑ j : Fin c.1.1, ‖a (c.2 j.succ).1 x - a (c.2 j.castSucc).1 x‖ₑ ^ r) ^ (1 / r)
        else 0) =
        fun x => (∑ j : Fin c.1.1, ‖a (c.2 j.succ).1 x - a (c.2 j.castSucc).1 x‖ₑ ^ r) ^ (1 / r) := by
      ext x; simp [hc]
    rw [hfn]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun j _ => ?_).pow_const (1 / r)
    exact ((ha _ (Nat.le_of_lt_succ (c.2 j.succ).2)).sub
      (ha _ (Nat.le_of_lt_succ (c.2 j.castSucc).2))).eNorm.pow_const r
  · have hfn : (fun x =>
        if 1 ≤ c.1.1 ∧ StrictMono (fun k => (c.2 k).1) then
          (∑ j : Fin c.1.1, ‖a (c.2 j.succ).1 x - a (c.2 j.castSucc).1 x‖ₑ ^ r) ^ (1 / r)
        else 0) = fun _ => 0 := by
      ext x; simp [hc]
    rw [hfn]
    exact aemeasurable_const

private lemma rVariationFin_monotone_chain_le {r : ℝ} (hr : 0 < r) (N : ℕ) (a : ℕ → ℂ) :
    ∀ (J : ℕ), 1 ≤ J → ∀ (m : Fin (J + 1) → ℕ), Monotone m → m (Fin.last J) ≤ N →
      (∑ j : Fin J, ‖a (m j.succ) - a (m j.castSucc)‖ₑ ^ r) ^ (1 / r) ≤ rVariationFin r N a := by
  intro J
  induction J with
  | zero => intro h; omega
  | succ K ih =>
      intro _ m hm hmN
      by_cases hstrict : StrictMono m
      · unfold rVariationFin
        exact le_iSup_of_le (K + 1) (le_iSup_of_le (Nat.succ_pos K) (le_iSup_of_le m
          (le_iSup_of_le hmN (le_iSup_of_le hstrict le_rfl))))
      · have hex : ∃ i : Fin (K + 1), m i.castSucc = m i.succ := by
          by_contra hno
          apply hstrict
          refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
          have hne : m i.castSucc ≠ m i.succ := fun h => hno ⟨i, h⟩
          exact lt_of_le_of_ne (hm (Fin.castSucc_le_succ i)) hne
        rcases hex with ⟨i0, hi0⟩
        rcases K with _ | K'
        · have h01 : m 1 = m 0 := by
            fin_cases i0
            exact hi0.symm
          have hzero : (∑ j : Fin 1, ‖a (m j.succ) - a (m j.castSucc)‖ₑ ^ r) ^ (1 / r) = 0 := by
            rw [Fin.sum_univ_one]
            change (‖a (m 1) - a (m 0)‖ₑ ^ r) ^ (1 / r) = 0
            rw [h01, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr,
              ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]
          rw [hzero]
          exact zero_le
        · let m' : Fin ((K' + 1) + 1) → ℕ := fun k =>
            if k.1 ≤ i0.1 then m ⟨k.1, by omega⟩ else m ⟨k.1 + 1, by omega⟩
          have hm'_mono : Monotone m' := by
            intro k1 k2 hk
            dsimp [m']
            split_ifs with h1 h2 h2
            · exact hm (Fin.mk_le_mk.mpr hk)
            · exact hm (Fin.mk_le_mk.mpr (by omega))
            · omega
            · exact hm (Fin.mk_le_mk.mpr (by omega))
          have hm'_last : m' (Fin.last (K' + 1)) ≤ N := by
            dsimp [m']
            split_ifs <;> exact (hm (Fin.le_last _)).trans hmN
          have hsum_eq : (∑ j : Fin (K' + 2), ‖a (m j.succ) - a (m j.castSucc)‖ₑ ^ r) =
              ∑ j : Fin (K' + 1), ‖a (m' j.succ) - a (m' j.castSucc)‖ₑ ^ r := by
            rw [Fin.sum_univ_succAbove _ i0]
            have hzero : ‖a (m i0.succ) - a (m i0.castSucc)‖ₑ ^ r = 0 := by
              rw [hi0, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr]
            rw [hzero, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j.1 < i0.1
            · have h_sa : i0.succAbove j = j.castSucc :=
                Fin.succAbove_of_castSucc_lt i0 j (Fin.mk_lt_mk.mpr hj)
              have hm1 : m' j.succ = m j.castSucc.succ := by
                dsimp [m']
                have hle : j.1 + 1 ≤ i0.1 := by omega
                rw [if_pos hle]
                rfl
              have hm2 : m' j.castSucc = m j.castSucc.castSucc := by
                dsimp [m']
                have hle : j.1 ≤ i0.1 := by omega
                rw [if_pos hle]
                rfl
              rw [h_sa, hm1, hm2]
            · have hge : i0.1 ≤ j.1 := Nat.le_of_not_lt hj
              have h_sa : i0.succAbove j = j.succ :=
                Fin.succAbove_of_le_castSucc i0 j (Fin.mk_le_mk.mpr hge)
              have hm1 : m' j.succ = m j.succ.succ := by
                dsimp [m']
                have hnot : ¬ (j.1 + 1 ≤ i0.1) := by omega
                rw [if_neg hnot]
                rfl
              rw [h_sa, hm1]
              by_cases hjeq : j.1 = i0.1
              · have hm2 : m' j.castSucc = m i0.castSucc := by
                  dsimp [m']
                  have hle : j.1 ≤ i0.1 := by omega
                  rw [if_pos hle]
                  congr 1; ext; exact hjeq
                have hm2' : m j.succ.castSucc = m i0.succ := by
                  congr 1; ext; dsimp; omega
                rw [hm2, hm2', hi0]
              · have hm2 : m' j.castSucc = m j.succ.castSucc := by
                  dsimp [m']
                  have hnot : ¬ (j.1 ≤ i0.1) := by omega
                  rw [if_neg hnot]
                  rfl
                rw [hm2]
          rw [hsum_eq]
          exact ih (Nat.succ_pos K') m' hm'_mono hm'_last

private lemma rVariationFin_comp_mono {r : ℝ} (hr : 0 < r) {N1 N2 : ℕ}
    (a : ℕ → ℂ) {φ : ℕ → ℕ} (hφ : Monotone φ) (hN : φ N1 ≤ N2) :
    rVariationFin r N1 (fun m => a (φ m)) ≤ rVariationFin r N2 a := by
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun m => iSup_le fun hmN =>
    iSup_le fun hm => ?_
  exact rVariationFin_monotone_chain_le hr N2 a J hJ (φ ∘ m)
    (hφ.comp hm.monotone) ((hφ hmN).trans hN)

private lemma rVariationFin_rev_le {r : ℝ} (_hr : 0 < r) (N : ℕ) (Z : ℕ → ℂ) :
    rVariationFin r N (fun t => Z N - Z (N - t)) ≤ rVariationFin r N Z := by
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun m => iSup_le fun hmN =>
    iSup_le fun hm => ?_
  let m' : Fin (J + 1) → ℕ := fun k => N - m ⟨J - k.1, by omega⟩
  have hm'_N : m' (Fin.last J) ≤ N := by dsimp [m']; omega
  have hm'_strict : StrictMono m' := by
    intro k1 k2 hk
    dsimp [m']
    have hidx : (⟨J - k2.1, by omega⟩ : Fin (J + 1)) < ⟨J - k1.1, by omega⟩ := by
      rw [Fin.mk_lt_mk]; omega
    have hlt := hm hidx
    have hle : m ⟨J - k1.1, by omega⟩ ≤ N :=
      (hm.monotone (Fin.le_last _)).trans hmN
    omega
  let revJ : Equiv.Perm (Fin J) :=
    { toFun := fun j => ⟨J - 1 - j.1, by omega⟩
      invFun := fun j => ⟨J - 1 - j.1, by omega⟩
      left_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega
      right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
  have hsum : (∑ j : Fin J,
      ‖(Z N - Z (N - m j.succ)) - (Z N - Z (N - m j.castSucc))‖ₑ ^ r) =
      ∑ j' : Fin J, ‖Z (m' j'.succ) - Z (m' j'.castSucc)‖ₑ ^ r := by
    conv_rhs => rw [← Equiv.sum_comp revJ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : m' (revJ j).succ = N - m j.castSucc := by
      dsimp [m', revJ]
      congr 2
      ext
      dsimp
      omega
    have h2 : m' (revJ j).castSucc = N - m j.succ := by
      dsimp [m', revJ]
      congr 2
      ext
      dsimp
      omega
    rw [h1, h2]
    have hsub : (Z N - Z (N - m j.succ)) - (Z N - Z (N - m j.castSucc)) =
        Z (N - m j.castSucc) - Z (N - m j.succ) := by ring
    rw [hsub]
  rw [hsum]
  exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le m' (le_iSup_of_le hm'_N
    (le_iSup_of_le hm'_strict le_rfl))))

private lemma rVariationFin_add_le {r : ℝ} (hr : 1 ≤ r) (N : ℕ) (a b : ℕ → ℂ) :
    rVariationFin r N (fun m => a m + b m) ≤ rVariationFin r N a + rVariationFin r N b := by
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun m => iSup_le fun hmN =>
    iSup_le fun hm => ?_
  calc (∑ j : Fin J, ‖(a (m j.succ) + b (m j.succ)) - (a (m j.castSucc) + b (m j.castSucc))‖ₑ ^ r) ^
        (1 / r)
      ≤ (∑ j : Fin J, (‖a (m j.succ) - a (m j.castSucc)‖ₑ +
          ‖b (m j.succ) - b (m j.castSucc)‖ₑ) ^ r) ^ (1 / r) := by
        gcongr with j
        have heq : (a (m j.succ) + b (m j.succ)) - (a (m j.castSucc) + b (m j.castSucc)) =
            (a (m j.succ) - a (m j.castSucc)) + (b (m j.succ) - b (m j.castSucc)) := by ring
        rw [heq]
        exact eNorm_add_le _ _
    _ ≤ (∑ j : Fin J, ‖a (m j.succ) - a (m j.castSucc)‖ₑ ^ r) ^ (1 / r) +
          (∑ j : Fin J, ‖b (m j.succ) - b (m j.castSucc)‖ₑ ^ r) ^ (1 / r) :=
        ENNReal.Lp_add_le Finset.univ _ _ hr
    _ ≤ rVariationFin r N a + rVariationFin r N b := by
        gcongr
        · exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le m (le_iSup_of_le hmN
            (le_iSup_of_le hm le_rfl))))
        · exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le m (le_iSup_of_le hmN
            (le_iSup_of_le hm le_rfl))))

private lemma rVariationFin_finset_sum_le {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (N : ℕ) (a : ι → ℕ → ℂ) :
    rVariationFin r N (fun m => ∑ i ∈ s, a i m) ≤ ∑ i ∈ s, rVariationFin r N (a i) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  induction s using Finset.induction_on with
  | empty =>
      unfold rVariationFin
      refine iSup_le fun J => iSup_le fun _ => iSup_le fun m => iSup_le fun _ =>
        iSup_le fun _ => ?_
      have h0 : ∑ j : Fin J, ‖(0 : ℂ) - 0‖ₑ ^ r = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr0]
      simp only [Finset.sum_empty, h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0), zero_le]
  | insert i0 s hi0 ih =>
      simp_rw [Finset.sum_insert hi0]
      exact (rVariationFin_add_le hr N (a i0) (fun m => ∑ i ∈ s, a i m)).trans (by gcongr)

private lemma rVariation_add_le {r : ℝ} (hr : 1 ≤ r) (a b : ℕ → ℂ) :
    rVariation r (fun m => a m + b m) ≤ rVariation r a + rVariation r b := by
  unfold rVariation
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 =>
    iSup_le fun hR => ?_
  calc (∑ j : Fin J, ‖(a (R j.succ) + b (R j.succ)) - (a (R j.castSucc) + b (R j.castSucc))‖ₑ ^ r) ^
        (1 / r)
      ≤ (∑ j : Fin J, (‖a (R j.succ) - a (R j.castSucc)‖ₑ +
          ‖b (R j.succ) - b (R j.castSucc)‖ₑ) ^ r) ^ (1 / r) := by
        gcongr with j
        have heq : (a (R j.succ) + b (R j.succ)) - (a (R j.castSucc) + b (R j.castSucc)) =
            (a (R j.succ) - a (R j.castSucc)) + (b (R j.succ) - b (R j.castSucc)) := by ring
        rw [heq]
        exact eNorm_add_le _ _
    _ ≤ (∑ j : Fin J, ‖a (R j.succ) - a (R j.castSucc)‖ₑ ^ r) ^ (1 / r) +
          (∑ j : Fin J, ‖b (R j.succ) - b (R j.castSucc)‖ₑ ^ r) ^ (1 / r) :=
        ENNReal.Lp_add_le Finset.univ _ _ hr
    _ ≤ rVariation r a + rVariation r b := by
        gcongr
        · exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le R (le_iSup_of_le hR0
            (le_iSup_of_le hR le_rfl))))
        · exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le R (le_iSup_of_le hR0
            (le_iSup_of_le hR le_rfl))))

private lemma rVariation_finset_sum_le {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (a : ι → ℕ → ℂ) :
    rVariation r (fun m => ∑ i ∈ s, a i m) ≤ ∑ i ∈ s, rVariation r (a i) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  induction s using Finset.induction_on with
  | empty =>
      unfold rVariation
      refine iSup_le fun J => iSup_le fun _ => iSup_le fun R => iSup_le fun _ =>
        iSup_le fun _ => ?_
      have h0 : ∑ j : Fin J, ‖(0 : ℂ) - 0‖ₑ ^ r = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr0]
      simp only [Finset.sum_empty, h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0), zero_le]
  | insert i0 s hi0 ih =>
      simp_rw [Finset.sum_insert hi0]
      exact (rVariation_add_le hr (a i0) (fun m => ∑ i ∈ s, a i m)).trans (by gcongr)

private lemma rVariation_near_le_sum_norm {r : ℝ} (hr : 1 ≤ r) (N : ℕ) (y : ℕ → ℂ) :
    rVariation r (fun R => ∑ s ∈ Finset.Icc 1 (min R N), y s) ≤
      ∑ s ∈ Finset.Icc 1 N, ‖y s‖ₑ := by
  unfold rVariation
  refine iSup_le fun J => iSup_le fun _ => iSup_le fun R => iSup_le fun _ =>
    iSup_le fun hR => ?_
  let u : Fin (J + 1) → ℕ := fun k => min (R k) N
  have hu_mono : Monotone u := fun _ _ h => min_le_min_right N (hR.monotone h)
  let I : Fin J → Finset ℕ := fun j => Finset.Ioc (u j.castSucc) (u j.succ)
  have hinc : ∀ j : Fin J,
      ‖(∑ s ∈ Finset.Icc 1 (u j.succ), y s) - (∑ s ∈ Finset.Icc 1 (u j.castSucc), y s)‖ₑ ≤
        ∑ s ∈ I j, ‖y s‖ₑ := by
    intro j
    have hle : u j.castSucc ≤ u j.succ := hu_mono (Fin.castSucc_le_succ j)
    have hunion : Finset.Icc 1 (u j.succ) = Finset.Icc 1 (u j.castSucc) ∪ I j := by
      ext s
      simp only [I, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (u j.castSucc)) (I j) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [I, Finset.mem_Icc, Finset.mem_Ioc] at hs1 hs2
      omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    exact eNorm_sum_le (I j) y
  have hdisj_I : ((Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint I := by
    intro j1 _ j2 _ hne
    change Disjoint (I j1) (I j2)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [I, Finset.mem_Ioc] at hs1 hs2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : u j1.succ ≤ u j2.castSucc := hu_mono (Fin.succ_le_castSucc_iff.mpr hlt)
      omega
    · have : u j2.succ ≤ u j1.castSucc := hu_mono (Fin.succ_le_castSucc_iff.mpr hgt)
      omega
  have hsub_I : Finset.univ.biUnion I ⊆ Finset.Icc 1 N := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_Ioc] at hs
    rcases hs with ⟨j, hs1, hs2⟩
    rw [Finset.mem_Icc]
    have : u j.succ ≤ N := min_le_right _ _
    omega
  calc (∑ j : Fin J, ‖(∑ s ∈ Finset.Icc 1 (u j.succ), y s) -
          (∑ s ∈ Finset.Icc 1 (u j.castSucc), y s)‖ₑ ^ r) ^ (1 / r)
      ≤ (∑ j : Fin J, (∑ s ∈ I j, ‖y s‖ₑ) ^ r) ^ (1 / r) := by
        gcongr with j
        exact hinc j
    _ ≤ ∑ j : Fin J, ∑ s ∈ I j, ‖y s‖ₑ := rpow_sum_le_sum Finset.univ _ hr
    _ = ∑ s ∈ Finset.univ.biUnion I, ‖y s‖ₑ := (Finset.sum_biUnion hdisj_I).symm
    _ ≤ ∑ s ∈ Finset.Icc 1 N, ‖y s‖ₑ := Finset.sum_le_sum_of_subset hsub_I

/-! ### Residue-Class Martingale and Azuma–Hoeffding Engine -/

private def countRes (s0 DL b R : ℕ) : ℕ :=
  if R < s0 + b then 0 else (R - (s0 + b)) / DL + 1

private lemma countRes_mono (s0 DL b : ℕ) : Monotone (countRes s0 DL b) := by
  intro R1 R2 hR
  unfold countRes
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hR _)) 1

private lemma filter_residue_eq_image_range {s0 DL b : ℕ} (hDL : 1 ≤ DL) (hb : b < DL) (R : ℕ) :
    (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b) =
      (Finset.range (countRes s0 DL b R)).image (fun m => s0 + b + m * DL) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, countRes]
  split_ifs with hlt
  · refine ⟨fun ⟨⟨hs0, hsR⟩, hmod⟩ => ?_, fun ⟨m, hm, _⟩ => by simp at hm⟩
    have : b ≤ s - s0 := hmod ▸ Nat.mod_le (s - s0) DL
    omega
  · have hge : s0 + b ≤ R := Nat.le_of_not_lt hlt
    refine ⟨fun ⟨⟨hs0, hsR⟩, hmod⟩ => ?_, fun ⟨m, hm, hsm⟩ => ?_⟩
    · let m := (s - s0) / DL
      have hdiv_eq : s - s0 = DL * m + b := by
        have := (Nat.div_add_mod (s - s0) DL).symm
        rwa [hmod] at this
      have hs_eq : s0 + b + m * DL = s := by
        have : m * DL = DL * m := Nat.mul_comm m DL
        omega
      have hm_le : m ≤ (R - (s0 + b)) / DL := by
        have h1 : m * DL ≤ R - (s0 + b) := by omega
        exact (Nat.le_div_iff_mul_le hDL).mpr h1
      exact ⟨m, Nat.lt_succ_of_le hm_le, hs_eq⟩
    · subst hsm
      have hm_le : m ≤ (R - (s0 + b)) / DL := Nat.le_of_lt_succ hm
      have hmul : m * DL ≤ R - (s0 + b) :=
        (Nat.le_div_iff_mul_le hDL).mp hm_le
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hsub : s0 + b + m * DL - s0 = b + DL * m := by
        have : m * DL = DL * m := Nat.mul_comm m DL
        omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private lemma sum_filter_residue_eq_sum_range {M : Type*} [AddCommMonoid M]
    {s0 DL b : ℕ} (hDL : 1 ≤ DL) (hb : b < DL) (R : ℕ) (Φ : ℕ → M) :
    ∑ s ∈ (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b), Φ s =
      ∑ m ∈ Finset.range (countRes s0 DL b R), Φ (s0 + b + m * DL) := by
  rw [filter_residue_eq_image_range hDL hb R, Finset.sum_image]
  intro m1 _ m2 _ heq
  dsimp only at heq
  have : m1 * DL = m2 * DL := by omega
  exact Nat.eq_of_mul_eq_mul_right hDL this

private lemma build_diff_martingale {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (N : ℕ)
    (U : ℕ → X → ℂ)
    (hU_bd : ∀ m < N, MemLp (U m) ⊤ μ)
    (hU_meas : ∀ m < N, AEStronglyMeasurable[ℱ (m + 1)] (U m) μ)
    (hU_zero : ∀ m < N, μ[U m | ℱ m] =ᵐ[μ] 0) :
    ∃ (d Z : ℕ → X → ℂ),
      (∀ t x, Z t x = ∑ j ∈ Finset.Icc 1 t, d j x) ∧
      Martingale Z ℱ μ ∧
      Z 0 = 0 ∧
      (∀ t : ℕ, MemLp (Z t) 2 μ) ∧
      (∀ j ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ j] (d j)) ∧
      (∀ j ∈ Finset.Icc 1 N, μ[d j | ℱ (j - 1)] =ᵐ[μ] 0) ∧
      (∀ j ∈ Finset.Icc 1 N, d j =ᵐ[μ] U (j - 1)) ∧
      (∀ᵐ x ∂μ, ∀ t ≤ N, Z t x = ∑ m ∈ Finset.range t, U m x) := by
  let d : ℕ → X → ℂ := fun j => if 1 ≤ j ∧ j ≤ N then μ[U (j - 1) | ℱ j] else 0
  let Z : ℕ → X → ℂ := fun t x => ∑ j ∈ Finset.Icc 1 t, d j x
  have hd_sm : ∀ j : ℕ, StronglyMeasurable[ℱ j] (d j) := by
    intro j
    dsimp [d]
    split_ifs
    · exact stronglyMeasurable_condExp
    · exact stronglyMeasurable_zero
  have hd_ae : ∀ j ∈ Finset.Icc 1 N, d j =ᵐ[μ] U (j - 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_cond : 1 ≤ j ∧ j ≤ N := hj
    have hdj : d j = μ[U (j - 1) | ℱ j] := by
      dsimp [d]; simp [hj_cond]
    rw [hdj]
    have hm : j - 1 < N := by omega
    have hidx : j - 1 + 1 = j := by omega
    have : IsFiniteMeasure (μ.trim (ℱ.le j)) := isFiniteMeasure_trim (ℱ.le j)
    have hmeas : AEStronglyMeasurable[ℱ (j - 1 + 1)] (U (j - 1)) μ := hU_meas (j - 1) hm
    rw [hidx] at hmeas
    exact condExp_of_aestronglyMeasurable' (ℱ.le j) hmeas ((hU_bd (j - 1) hm).integrable le_top)
  have hd_zero_all : ∀ i : ℕ, μ[d (i + 1) | ℱ i] =ᵐ[μ] 0 := by
    intro i
    by_cases hi : i < N
    · have hj : i + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine (condExp_congr_ae (hd_ae (i + 1) hj)).trans ?_
      simpa using hU_zero i hi
    · have h0 : d (i + 1) = 0 := by
        dsimp [d]
        have hnot : ¬ (i + 1 ≤ N) := by omega
        simp [hnot]
      rw [h0, condExp_zero]
  have hd_mem2 : ∀ j : ℕ, MemLp (d j) 2 μ := by
    intro j
    dsimp [d]
    split_ifs with hj
    · have hm : j - 1 < N := by omega
      exact ((MemLp.condExp le_top (hU_bd (j - 1) hm)).mono_exponent le_top)
    · exact MemLp.zero
  have hZ_adp : StronglyAdapted ℱ Z := by
    intro t
    have hall : ∀ (T : Finset ℕ), T ⊆ Finset.Icc 1 t →
        StronglyMeasurable[ℱ t] (fun x => ∑ j ∈ T, d j x) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact stronglyMeasurable_zero
      | insert j T hj ih =>
          intro hsub
          have hjt : j ≤ t := (Finset.mem_Icc.mp (hsub (Finset.mem_insert_self j T))).2
          have h1 : StronglyMeasurable[ℱ t] (d j) := (hd_sm j).mono (ℱ.mono hjt)
          have h2 := ih (fun k hk => hsub (Finset.mem_insert_of_mem hk))
          have hadd := h1.add h2
          have hfn : (d j + fun x => ∑ k ∈ T, d k x) = (fun x => ∑ k ∈ insert j T, d k x) := by
            ext x; simp [Finset.sum_insert hj]
          rwa [← hfn]
    exact hall (Finset.Icc 1 t) Finset.Subset.rfl
  have hZ_mem2 : ∀ t : ℕ, MemLp (Z t) 2 μ := by
    intro t
    have hall : ∀ (T : Finset ℕ), MemLp (fun x => ∑ j ∈ T, d j x) 2 μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact MemLp.zero
      | insert j T hj ih =>
          have hadd := (hd_mem2 j).add ih
          have hfn : (d j + fun x => ∑ k ∈ T, d k x) = (fun x => ∑ k ∈ insert j T, d k x) := by
            ext x; simp [Finset.sum_insert hj]
          rwa [← hfn]
    exact hall (Finset.Icc 1 t)
  have hZ_mart : Martingale Z ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hZ_adp
      (fun t => (hZ_mem2 t).integrable one_le_two) fun i => ?_
    have hdiff : Z (i + 1) - Z i = d (i + 1) := by
      ext x
      dsimp [Z]
      have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : i + 1 ∉ Finset.Icc 1 i := by simp
      rw [hIcc, Finset.sum_insert hnot]
      ring
    rw [hdiff]
    exact hd_zero_all i
  have hZ0 : Z 0 = 0 := by
    ext x; simp [Z]
  have hae_Z : ∀ᵐ x ∂μ, ∀ t ≤ N, Z t x = ∑ m ∈ Finset.range t, U m x := by
    have hae_d : ∀ᵐ x ∂μ, ∀ j ∈ Finset.Icc 1 N, d j x = U (j - 1) x :=
      (ae_ball_iff (Finset.Icc 1 N).countable_toSet).mpr hd_ae
    filter_upwards [hae_d] with x hx t ht
    dsimp [Z]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_Icc] at hj1 hj2; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact hx j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans ht⟩)
  refine ⟨d, Z, fun _ _ => rfl, hZ_mart, hZ0, hZ_mem2, fun j _ => hd_sm j, ?_, hd_ae, hae_Z⟩
  intro j hj
  rw [Finset.mem_Icc] at hj
  have h1 : (j - 1) + 1 = j := by omega
  simpa [h1] using hd_zero_all (j - 1)

private lemma residue_martingale_and_azuma {d : ℕ} {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A : ZdAction d μ} (F : CoordFiltrations A)
    (q : Fin d) (L : ℕ) {s0 : ℕ} (hs0 : 4 * 2 ^ L ≤ s0) {b : ℕ} (hb : b < 2 ^ (L + 1) + 1)
    {z_star : ℤ} (hz_nz : z_star ≠ 0)
    (Y : ℕ → X → ℂ)
    (hY_bd : ∀ s, s0 ≤ s → MemLp (Y s) ⊤ μ)
    (hY_meas : ∀ s, s0 ≤ s →
      AEStronglyMeasurable[F.sigma q (z_star * (s : ℤ) + (2 ^ L : ℤ))] (Y s) μ)
    (hY_zero : ∀ s, s0 ≤ s →
      μ[Y s | F.sigma q (z_star * (s : ℤ) - (2 ^ L : ℤ))] =ᵐ[μ] 0)
    (R_max : ℕ) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let I_max : Finset ℕ := (Finset.Icc s0 R_max).filter (fun s => (s - s0) % DL = b)
    let Pres : ℕ → X → ℂ := fun R x =>
      ∑ s ∈ (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b), Y s x
    ((∫⁻ x, (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      4 * (∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) ∧
    (∀ r : ℝ, 2 < r →
      ∫⁻ x, rVariationFin r R_max (fun R => Pres R x) ∂μ ≤
        ENNReal.ofReal (1 + lepingleConst r) *
          (∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) ∧
    (∀ (c_bd : ℕ → ℝ) (η : ℝ), 0 < η →
      (∀ s ∈ I_max, 0 < c_bd s) →
      (∀ s ∈ I_max, ∀ᵐ x ∂μ, ‖Y s x‖ ≤ c_bd s) →
      μ {x | η < ‖Pres R_max x‖} ≤
        ENNReal.ofReal (4 * Real.exp (-(η ^ 2) / (4 * ∑ s ∈ I_max, (c_bd s) ^ 2)))) := by
  intro DL I_max Pres
  have hDL : 1 ≤ DL := by dsimp [DL]; omega
  let sm : ℕ → ℕ := fun m => s0 + b + m * DL
  have hsm_ge : ∀ m : ℕ, s0 ≤ sm m := fun m => by dsimp [sm]; omega
  let N : ℕ := countRes s0 DL b R_max
  let Pstep : ℕ → X → ℂ := fun t x => ∑ m ∈ Finset.range (min t N), Y (sm m) x
  have hPres_eq : ∀ R ≤ R_max, ∀ x : X, Pres R x = Pstep (countRes s0 DL b R) x := by
    intro R hR x
    dsimp [Pres, Pstep]
    rw [sum_filter_residue_eq_sum_range hDL hb R (fun s => Y s x)]
    have hle : countRes s0 DL b R ≤ N := countRes_mono s0 DL b hR
    rw [min_eq_left hle]
  have hsum_Imax : ∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ =
      ∑ m ∈ Finset.range N, ∫⁻ x, ‖Y (sm m) x‖ₑ ^ (2 : ℝ) ∂μ :=
    sum_filter_residue_eq_sum_range hDL hb R_max (fun s => ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ)
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hPres_zero : ∀ R ≤ R_max, ∀ x : X, Pres R x = 0 := by
      intro R hR x
      rw [hPres_eq R hR x]
      simp [Pstep, hN0]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : ∀ x : X, (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) ^ (2 : ℝ) = 0 := by
        intro x
        have : (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) = 0 := by
          refine le_antisymm (iSup_le fun R => ?_) zero_le
          simp [hPres_zero R.1 (Nat.le_of_lt_succ R.2) x]
        rw [this, ENNReal.zero_rpow_of_pos zero_lt_two]
      simp [h0]
    · intro r hr
      have hr0 : 0 < r := by linarith
      have h0 : ∀ x : X, rVariationFin r R_max (fun R => Pres R x) = 0 := by
        intro x
        unfold rVariationFin
        refine le_antisymm
          (iSup_le fun J => iSup_le fun _ => iSup_le fun m => iSup_le fun hmN =>
            iSup_le fun hm => ?_) zero_le
        have hsum0 : ∑ j : Fin J, ‖Pres (m j.succ) x - Pres (m j.castSucc) x‖ₑ ^ r = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : m j.succ ≤ R_max := (hm.monotone (Fin.le_last _)).trans hmN
          have h2 : m j.castSucc ≤ R_max := (hm.monotone (Fin.le_last _)).trans hmN
          simp [hPres_zero _ h1 x, hPres_zero _ h2 x, ENNReal.zero_rpow_of_pos hr0]
        rw [hsum0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]
      simp [h0]
    · intro c_bd η hη _ _
      have hempty : {x : X | η < ‖Pres R_max x‖} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
          hPres_zero R_max le_rfl x, norm_zero]
        exact hη.le
      simp [hempty]
  · obtain ⟨M, hNM⟩ : ∃ M : ℕ, N = M + 1 := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    rcases lt_or_gt_of_ne hz_nz with hz_neg | hz_pos
    · -- Reversed martingale case: `z_star < 0`
      let idx : ℕ → ℤ := fun j =>
        if j = 0 then z_star * (sm M : ℤ) - (2 ^ L : ℤ)
        else if j ≤ N then z_star * (sm (M - (j - 1)) : ℤ) + (2 ^ L : ℤ)
        else z_star * (sm 0 : ℤ) + (2 ^ L : ℤ)
      have hidx_step : ∀ m : ℕ, m < M →
          z_star * (sm (M - m) : ℤ) + (2 ^ L : ℤ) ≤
            z_star * (sm (M - (m + 1)) : ℤ) - (2 ^ L : ℤ) := by
        intro m hm
        have hdiff : (sm (M - m) : ℤ) - (sm (M - (m + 1)) : ℤ) = (DL : ℤ) := by
          have hsub : M - m = (M - (m + 1)) + 1 := by omega
          dsimp [sm]
          rw [hsub]
          push_cast
          ring
        have hDL_eq : (DL : ℤ) = 2 * (2 ^ L : ℤ) + 1 := by
          dsimp [DL]; push_cast; ring
        have hz1 : z_star ≤ -1 := by omega
        have hpow : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
        nlinarith
      have hidx_mono : Monotone idx := by
        refine monotone_nat_of_le_succ fun j => ?_
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : 1 ≤ N := by omega
          have hidx0 : idx 0 = z_star * (sm M : ℤ) - (2 ^ L : ℤ) := rfl
          have hidx1 : idx 1 = z_star * (sm M : ℤ) + (2 ^ L : ℤ) := by simp [idx, h1]
          rw [hidx0, hidx1]
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          linarith
        · by_cases hjM : j ≤ M
          · have hj1 : j ≤ N := by omega
            have hj2 : j + 1 ≤ N := by omega
            have hj1_nz : j + 1 ≠ 0 := by omega
            simp only [idx, hj0, hj1, hj1_nz, hj2, ↓reduceIte, Nat.add_sub_cancel]
            have hm_lt : j - 1 < M := by omega
            have hsub : j = (j - 1) + 1 := by omega
            have hle := hidx_step (j - 1) hm_lt
            rw [← hsub] at hle
            have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
            linarith
          · by_cases hjN : j = N
            · subst hjN
              have hnot : ¬ (N + 1 ≤ N) := by omega
              have hnz1 : N ≠ 0 := by omega
              have hnz2 : N + 1 ≠ 0 := by omega
              have hsub : M - (N - 1) = 0 := by omega
              simp only [idx, hnz1, le_rfl, hnz2, hnot, ↓reduceIte, hsub]
            · have hnot1 : ¬ (j ≤ N) := by omega
              have hnot2 : ¬ (j + 1 ≤ N) := by omega
              simp [idx, hj0, hnot1, hnot2]
      let ℱ : Filtration ℕ m0 :=
        { seq := fun j => F.sigma q (idx j)
          mono' := fun _ _ h => F.mono q (hidx_mono h)
          le' := fun j => F.le_ambient q (idx j) }
      let U : ℕ → X → ℂ := fun m => Y (sm (M - m))
      have hU_bd : ∀ m < N, MemLp (U m) ⊤ μ := fun m _ => hY_bd _ (hsm_ge _)
      have hU_meas : ∀ m < N, AEStronglyMeasurable[ℱ (m + 1)] (U m) μ := by
        intro m hm
        have hm1 : m + 1 ≤ N := by omega
        have hidx_eq : idx (m + 1) = z_star * (sm (M - m) : ℤ) + (2 ^ L : ℤ) := by
          simp [idx, hm1]
        change AEStronglyMeasurable[F.sigma q (idx (m + 1))] (Y (sm (M - m))) μ
        rw [hidx_eq]
        exact hY_meas _ (hsm_ge _)
      have hU_zero : ∀ m < N, μ[U m | ℱ m] =ᵐ[μ] 0 := by
        intro m hm
        have hle : idx m ≤ z_star * (sm (M - m) : ℤ) - (2 ^ L : ℤ) := by
          by_cases hm0 : m = 0
          · subst hm0; simp [idx]
          · have hm_le : m ≤ N := by omega
            have hm_lt : m - 1 < M := by omega
            have h1 := hidx_step (m - 1) hm_lt
            have hsub : (m - 1) + 1 = m := by omega
            rw [hsub] at h1
            simpa [idx, hm0, hm_le] using h1
        have htower := condExp_condExp_of_le (F.mono q hle) (F.le_ambient q _)
          (f := Y (sm (M - m))) (μ := μ)
        refine htower.symm.trans ?_
        refine (condExp_congr_ae (hY_zero _ (hsm_ge _))).trans ?_
        rw [condExp_zero]
      obtain ⟨d, Z, hZ_def, hZ_mart, hZ0, hZ_mem2, hd_sm, hd_zero, hd_ae, hae_Z⟩ :=
        build_diff_martingale ℱ N U hU_bd hU_meas hU_zero
      have hPstep_rev : ∀ᵐ x ∂μ, ∀ t ≤ N, Pstep t x = Z N x - Z (N - t) x := by
        filter_upwards [hae_Z] with x hx t ht
        dsimp [Pstep]
        rw [min_eq_left ht, hx N le_rfl, hx (N - t) (Nat.sub_le N t)]
        have hrev_all : ∑ m ∈ Finset.range N, U m x = ∑ k ∈ Finset.range N, Y (sm k) x := by
          refine Finset.sum_bij (fun m _ => M - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
          · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_range] at hm1 hm2; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨M - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        have hrev_sub : ∑ m ∈ Finset.range (N - t), U m x =
            ∑ k ∈ Finset.Ico t N, Y (sm k) x := by
          refine Finset.sum_bij (fun m _ => M - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
          · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_range] at hm1 hm2; omega
          · intro k hk; rw [Finset.mem_Ico] at hk
            exact ⟨M - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hrev_all, hrev_sub, ← Finset.sum_range_add_sum_Ico (fun k => Y (sm k) x) ht]
        ring
      have h21a := lemma_2_1_a hNpos hZ_mart hZ0 (fun m _ => hZ_mem2 m)
      have hZN_L2 : ∫⁻ x, ‖Z N x‖ₑ ^ (2 : ℝ) ∂μ =
          ∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [h21a.2, hsum_Imax]
        have hdiff_eq : ∀ j ∈ Finset.Icc 1 N,
            ∫⁻ x, ‖Z j x - Z (j - 1) x‖ₑ ^ (2 : ℝ) ∂μ =
              ∫⁻ x, ‖U (j - 1) x‖ₑ ^ (2 : ℝ) ∂μ := by
          intro j hj
          have hsub : ∀ x : X, Z j x - Z (j - 1) x = d j x := by
            intro x
            rw [hZ_def, hZ_def]
            rw [Finset.mem_Icc] at hj
            have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : j ∉ Finset.Icc 1 (j - 1) := by simp; omega
            rw [hIcc, Finset.sum_insert hnot]
            ring
          simp_rw [hsub]
          refine lintegral_congr_ae ?_
          filter_upwards [hd_ae j hj] with x hx
          rw [hx]
        rw [Finset.sum_congr rfl hdiff_eq]
        refine Finset.sum_bij (fun j _ => M - (j - 1)) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨M - k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      refine ⟨?_, ?_, ?_⟩
      · have hmax_le : ∀ᵐ x ∂μ,
            (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) ^ (2 : ℝ) ≤
              (2 * martingaleMax Z N x) ^ (2 : ℝ) := by
          filter_upwards [hPstep_rev] with x hx
          gcongr
          refine iSup_le fun R => ?_
          have hR : R.1 ≤ R_max := Nat.le_of_lt_succ R.2
          have hcR : countRes s0 DL b R.1 ≤ N := countRes_mono s0 DL b hR
          rw [hPres_eq R.1 hR x, hx _ hcR]
          calc ‖Z N x - Z (N - countRes s0 DL b R.1) x‖ₑ
              ≤ ‖Z N x‖ₑ + ‖Z (N - countRes s0 DL b R.1) x‖ₑ := eNorm_sub_le
            _ ≤ martingaleMax Z N x + martingaleMax Z N x := by
                gcongr
                · exact le_iSup_of_le ⟨N, Nat.lt_succ_self N⟩ le_rfl
                · exact le_iSup_of_le ⟨N - countRes s0 DL b R.1, by omega⟩ le_rfl
            _ = 2 * martingaleMax Z N x := (two_mul _).symm
        calc (∫⁻ x, (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ (∫⁻ x, (2 * martingaleMax Z N x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow (lintegral_mono_ae hmax_le) (by norm_num)
          _ = 2 * (∫⁻ x, martingaleMax Z N x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
              rw [lintegral_const_mul' _ _ (by norm_num),
                ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
                ← ENNReal.rpow_mul]
              norm_num
          _ ≤ 2 * (2 * (∫⁻ x, ‖Z N x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)) := by
              gcongr; exact h21a.1
          _ = 4 * (∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
              rw [hZN_L2, ← mul_assoc]; norm_num
      · intro r hr
        have hr0 : 0 < r := by linarith
        have h21c := (lemma_2_1_c hNpos hZ_mart hZ0 (fun m _ => hZ_mem2 m) hr).2
        have hvar_le : ∀ᵐ x ∂μ,
            rVariationFin r R_max (fun R => Pres R x) ≤ rVariationFin r N (fun t => Z t x) := by
          filter_upwards [hPstep_rev] with x hx
          have heq : rVariationFin r R_max (fun R => Pres R x) =
              rVariationFin r R_max (fun R => Pstep (countRes s0 DL b R) x) := by
            unfold rVariationFin
            refine iSup_congr fun J => iSup_congr fun _ => iSup_congr fun m =>
              iSup_congr fun hmN => iSup_congr fun hm => ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : m j.succ ≤ R_max := (hm.monotone (Fin.le_last _)).trans hmN
            have h2 : m j.castSucc ≤ R_max := (hm.monotone (Fin.le_last _)).trans hmN
            dsimp only
            rw [hPres_eq _ h1 x, hPres_eq _ h2 x]
          rw [heq]
          refine (rVariationFin_comp_mono hr0 (fun t => Pstep t x)
            (countRes_mono s0 DL b) le_rfl).trans ?_
          have heq2 : rVariationFin r N (fun t => Pstep t x) =
              rVariationFin r N (fun t => Z N x - Z (N - t) x) := by
            unfold rVariationFin
            refine iSup_congr fun J => iSup_congr fun _ => iSup_congr fun m =>
              iSup_congr fun hmN => iSup_congr fun hm => ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : m j.succ ≤ N := (hm.monotone (Fin.le_last _)).trans hmN
            have h2 : m j.castSucc ≤ N := (hm.monotone (Fin.le_last _)).trans hmN
            dsimp only
            rw [hx _ h1, hx _ h2]
          rw [heq2]
          exact rVariationFin_rev_le hr0 N (fun t => Z t x)
        calc ∫⁻ x, rVariationFin r R_max (fun R => Pres R x) ∂μ
            ≤ ∫⁻ x, rVariationFin r N (fun t => Z t x) ∂μ := lintegral_mono_ae hvar_le
          _ ≤ ENNReal.ofReal (1 + lepingleConst r) *
                (∫⁻ x, ‖Z N x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := h21c
          _ = ENNReal.ofReal (1 + lepingleConst r) *
                (∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
              rw [hZN_L2]
      · intro c_bd η hη hc_pos hc_bd
        let c_j : ℕ → ℝ := fun j => c_bd (sm (M - (j - 1)))
        have hmem_I : ∀ j ∈ Finset.Icc 1 N, sm (M - (j - 1)) ∈ I_max := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          dsimp [I_max]
          rw [filter_residue_eq_image_range hDL hb R_max]
          exact Finset.mem_image.mpr ⟨M - (j - 1), Finset.mem_range.mpr (by omega), rfl⟩
        have hc_nn : ∀ j ∈ Finset.Icc 1 N, 0 ≤ c_j j := fun j hj =>
          (hc_pos _ (hmem_I j hj)).le
        have hd_bd : ∀ j ∈ Finset.Icc 1 N, ∀ᵐ x ∂μ, ‖d j x‖ ≤ c_j j := by
          intro j hj
          filter_upwards [hd_ae j hj, hc_bd _ (hmem_I j hj)] with x hx1 hx2
          rwa [hx1]
        have hsum_c : ∑ j ∈ Finset.Icc 1 N, (c_j j) ^ 2 = ∑ s ∈ I_max, (c_bd s) ^ 2 := by
          dsimp [I_max]
          rw [sum_filter_residue_eq_sum_range hDL hb R_max (fun s => (c_bd s) ^ 2)]
          refine Finset.sum_bij (fun j _ => M - (j - 1)) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨M - k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have hσ_pos : 0 < ∑ j ∈ Finset.Icc 1 N, (c_j j) ^ 2 := by
          have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hNpos⟩
          exact lt_of_lt_of_le (sq_pos_of_pos (hc_pos _ (hmem_I 1 h1)))
            (Finset.single_le_sum (fun j _ => sq_nonneg (c_j j)) h1)
        have haz := lemma_2_2_a hd_sm hd_zero hc_nn hd_bd hσ_pos hη
        have hae_eq : Pres R_max =ᵐ[μ] (fun x => ∑ j ∈ Finset.Icc 1 N, d j x) := by
          filter_upwards [hPstep_rev] with x hx
          rw [hPres_eq R_max le_rfl x, show countRes s0 DL b R_max = N from rfl,
            hx N le_rfl, Nat.sub_self, show Z 0 x = 0 from congrFun hZ0 x, sub_zero, hZ_def]
        have hmeas_eq : μ {x | η < ‖Pres R_max x‖} =
            μ {x | η < ‖∑ j ∈ Finset.Icc 1 N, d j x‖} := by
          refine measure_congr ?_
          filter_upwards [hae_eq] with x hx
          simp [hx]
        rw [hmeas_eq, ← hsum_c]
        exact haz
    · -- Forward martingale case: `0 < z_star`
      let idx : ℕ → ℤ := fun j =>
        if j = 0 then z_star * (sm 0 : ℤ) - (2 ^ L : ℤ)
        else z_star * (sm (j - 1) : ℤ) + (2 ^ L : ℤ)
      have hidx_step : ∀ m : ℕ,
          z_star * (sm m : ℤ) + (2 ^ L : ℤ) ≤
            z_star * (sm (m + 1) : ℤ) - (2 ^ L : ℤ) := by
        intro m
        have hdiff : (sm (m + 1) : ℤ) - (sm m : ℤ) = (DL : ℤ) := by
          dsimp [sm]; push_cast; ring
        have hDL_eq : (DL : ℤ) = 2 * (2 ^ L : ℤ) + 1 := by
          dsimp [DL]; push_cast; ring
        have hz1 : 1 ≤ z_star := by omega
        have hpow : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
        nlinarith
      have hidx_mono : Monotone idx := by
        refine monotone_nat_of_le_succ fun j => ?_
        by_cases hj0 : j = 0
        · subst hj0
          have hidx0 : idx 0 = z_star * (sm 0 : ℤ) - (2 ^ L : ℤ) := rfl
          have hidx1 : idx 1 = z_star * (sm 0 : ℤ) + (2 ^ L : ℤ) := rfl
          rw [hidx0, hidx1]
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          linarith
        · have hj1 : j + 1 ≠ 0 := by omega
          simp only [idx, hj0, hj1, ↓reduceIte, Nat.add_sub_cancel]
          have hsub : (j - 1) + 1 = j := by omega
          have hle := hidx_step (j - 1)
          rw [hsub] at hle
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          linarith
      let ℱ : Filtration ℕ m0 :=
        { seq := fun j => F.sigma q (idx j)
          mono' := fun _ _ h => F.mono q (hidx_mono h)
          le' := fun j => F.le_ambient q (idx j) }
      let U : ℕ → X → ℂ := fun m => Y (sm m)
      have hU_bd : ∀ m < N, MemLp (U m) ⊤ μ := fun m _ => hY_bd _ (hsm_ge _)
      have hU_meas : ∀ m < N, AEStronglyMeasurable[ℱ (m + 1)] (U m) μ := by
        intro m _
        have hidx_eq : idx (m + 1) = z_star * (sm m : ℤ) + (2 ^ L : ℤ) := by
          simp [idx]
        change AEStronglyMeasurable[F.sigma q (idx (m + 1))] (Y (sm m)) μ
        rw [hidx_eq]
        exact hY_meas _ (hsm_ge _)
      have hU_zero : ∀ m < N, μ[U m | ℱ m] =ᵐ[μ] 0 := by
        intro m _
        have hle : idx m ≤ z_star * (sm m : ℤ) - (2 ^ L : ℤ) := by
          by_cases hm0 : m = 0
          · subst hm0; simp [idx]
          · have h1 := hidx_step (m - 1)
            have hsub : (m - 1) + 1 = m := by omega
            rw [hsub] at h1
            simpa [idx, hm0] using h1
        have htower := condExp_condExp_of_le (F.mono q hle) (F.le_ambient q _)
          (f := Y (sm m)) (μ := μ)
        refine htower.symm.trans ?_
        refine (condExp_congr_ae (hY_zero _ (hsm_ge _))).trans ?_
        rw [condExp_zero]
      obtain ⟨d, Z, hZ_def, hZ_mart, hZ0, hZ_mem2, hd_sm, hd_zero, hd_ae, hae_Z⟩ :=
        build_diff_martingale ℱ N U hU_bd hU_meas hU_zero
      have hPstep_fwd : ∀ᵐ x ∂μ, ∀ t ≤ N, Pstep t x = Z t x := by
        filter_upwards [hae_Z] with x hx t ht
        dsimp [Pstep]
        rw [min_eq_left ht, hx t ht]
      have h21a := lemma_2_1_a hNpos hZ_mart hZ0 (fun m _ => hZ_mem2 m)
      have hZN_L2 : ∫⁻ x, ‖Z N x‖ₑ ^ (2 : ℝ) ∂μ =
          ∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [h21a.2, hsum_Imax]
        have hdiff_eq : ∀ j ∈ Finset.Icc 1 N,
            ∫⁻ x, ‖Z j x - Z (j - 1) x‖ₑ ^ (2 : ℝ) ∂μ =
              ∫⁻ x, ‖U (j - 1) x‖ₑ ^ (2 : ℝ) ∂μ := by
          intro j hj
          have hsub : ∀ x : X, Z j x - Z (j - 1) x = d j x := by
            intro x
            rw [hZ_def, hZ_def]
            rw [Finset.mem_Icc] at hj
            have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : j ∉ Finset.Icc 1 (j - 1) := by simp; omega
            rw [hIcc, Finset.sum_insert hnot]
            ring
          simp_rw [hsub]
          refine lintegral_congr_ae ?_
          filter_upwards [hd_ae j hj] with x hx
          rw [hx]
        rw [Finset.sum_congr rfl hdiff_eq]
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      refine ⟨?_, ?_, ?_⟩
      · have hmax_le : ∀ᵐ x ∂μ,
            (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) ^ (2 : ℝ) ≤
              martingaleMax Z N x ^ (2 : ℝ) := by
          filter_upwards [hPstep_fwd] with x hx
          gcongr
          refine iSup_le fun R => ?_
          have hR : R.1 ≤ R_max := Nat.le_of_lt_succ R.2
          have hcR : countRes s0 DL b R.1 ≤ N := countRes_mono s0 DL b hR
          rw [hPres_eq R.1 hR x, hx _ hcR]
          exact le_iSup_of_le ⟨countRes s0 DL b R.1, Nat.lt_succ_of_le hcR⟩ le_rfl
        calc (∫⁻ x, (⨆ R : Fin (R_max + 1), ‖Pres R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ (∫⁻ x, martingaleMax Z N x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow (lintegral_mono_ae hmax_le) (by norm_num)
          _ ≤ 2 * (∫⁻ x, ‖Z N x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := h21a.1
          _ ≤ 4 * (∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
              rw [hZN_L2]; gcongr; norm_num
      · intro r hr
        have hr0 : 0 < r := by linarith
        have h21c := (lemma_2_1_c hNpos hZ_mart hZ0 (fun m _ => hZ_mem2 m) hr).2
        have hvar_le : ∀ᵐ x ∂μ,
            rVariationFin r R_max (fun R => Pres R x) ≤ rVariationFin r N (fun t => Z t x) := by
          filter_upwards [hPstep_fwd] with x hx
          have heq : rVariationFin r R_max (fun R => Pres R x) =
              rVariationFin r R_max (fun R => Pstep (countRes s0 DL b R) x) := by
            unfold rVariationFin
            refine iSup_congr fun J => iSup_congr fun _ => iSup_congr fun m =>
              iSup_congr fun hmN => iSup_congr fun hm => ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : m j.succ ≤ R_max := (hm.monotone (Fin.le_last _)).trans hmN
            have h2 : m j.castSucc ≤ R_max := (hm.monotone (Fin.le_last _)).trans hmN
            dsimp only
            rw [hPres_eq _ h1 x, hPres_eq _ h2 x]
          rw [heq]
          refine (rVariationFin_comp_mono hr0 (fun t => Pstep t x)
            (countRes_mono s0 DL b) le_rfl).trans ?_
          have heq2 : rVariationFin r N (fun t => Pstep t x) =
              rVariationFin r N (fun t => Z t x) := by
            unfold rVariationFin
            refine iSup_congr fun J => iSup_congr fun _ => iSup_congr fun m =>
              iSup_congr fun hmN => iSup_congr fun hm => ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : m j.succ ≤ N := (hm.monotone (Fin.le_last _)).trans hmN
            have h2 : m j.castSucc ≤ N := (hm.monotone (Fin.le_last _)).trans hmN
            dsimp only
            rw [hx _ h1, hx _ h2]
          rw [heq2]
        calc ∫⁻ x, rVariationFin r R_max (fun R => Pres R x) ∂μ
            ≤ ∫⁻ x, rVariationFin r N (fun t => Z t x) ∂μ := lintegral_mono_ae hvar_le
          _ ≤ ENNReal.ofReal (1 + lepingleConst r) *
                (∫⁻ x, ‖Z N x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := h21c
          _ = ENNReal.ofReal (1 + lepingleConst r) *
                (∑ s ∈ I_max, ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
              rw [hZN_L2]
      · intro c_bd η hη hc_pos hc_bd
        let c_j : ℕ → ℝ := fun j => c_bd (sm (j - 1))
        have hmem_I : ∀ j ∈ Finset.Icc 1 N, sm (j - 1) ∈ I_max := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          dsimp [I_max]
          rw [filter_residue_eq_image_range hDL hb R_max]
          exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hc_nn : ∀ j ∈ Finset.Icc 1 N, 0 ≤ c_j j := fun j hj =>
          (hc_pos _ (hmem_I j hj)).le
        have hd_bd : ∀ j ∈ Finset.Icc 1 N, ∀ᵐ x ∂μ, ‖d j x‖ ≤ c_j j := by
          intro j hj
          filter_upwards [hd_ae j hj, hc_bd _ (hmem_I j hj)] with x hx1 hx2
          rwa [hx1]
        have hsum_c : ∑ j ∈ Finset.Icc 1 N, (c_j j) ^ 2 = ∑ s ∈ I_max, (c_bd s) ^ 2 := by
          dsimp [I_max]
          rw [sum_filter_residue_eq_sum_range hDL hb R_max (fun s => (c_bd s) ^ 2)]
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Icc] at hj1 hj2; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have hσ_pos : 0 < ∑ j ∈ Finset.Icc 1 N, (c_j j) ^ 2 := by
          have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hNpos⟩
          exact lt_of_lt_of_le (sq_pos_of_pos (hc_pos _ (hmem_I 1 h1)))
            (Finset.single_le_sum (fun j _ => sq_nonneg (c_j j)) h1)
        have haz := lemma_2_2_a hd_sm hd_zero hc_nn hd_bd hσ_pos hη
        have hae_eq : Pres R_max =ᵐ[μ] (fun x => ∑ j ∈ Finset.Icc 1 N, d j x) := by
          filter_upwards [hPstep_fwd] with x hx
          rw [hPres_eq R_max le_rfl x, show countRes s0 DL b R_max = N from rfl, hx N le_rfl, hZ_def]
        have hmeas_eq : μ {x | η < ‖Pres R_max x‖} =
            μ {x | η < ‖∑ j ∈ Finset.Icc 1 N, d j x‖} := by
          refine measure_congr ?_
          filter_upwards [hae_eq] with x hx
          simp [hx]
        rw [hmeas_eq, ← hsum_c]
        exact haz

/-! ### Stage 3b: Proof of Theorem 1.4(a) -/

private lemma ofReal_norm_eq_eNorm_aux (w : ℂ) : ENNReal.ofReal ‖w‖ = ‖w‖ₑ := by
  simpa using ENNReal.ofReal_toReal (eNorm_ne_top : ‖w‖ₑ ≠ ⊤)

private lemma rVariationFin_near_le_sum_norm {r : ℝ} (hr : 1 ≤ r) (N M : ℕ) (y : ℕ → ℂ) :
    rVariationFin r N (fun R => ∑ s ∈ Finset.Icc 1 (min R M), y s) ≤
      ∑ s ∈ Finset.Icc 1 M, ‖y s‖ₑ := by
  unfold rVariationFin
  refine iSup_le fun J => iSup_le fun _ => iSup_le fun m => iSup_le fun _ =>
    iSup_le fun hm => ?_
  let u : Fin (J + 1) → ℕ := fun k => min (m k) M
  have hu_mono : Monotone u := fun _ _ h => min_le_min_right M (hm.monotone h)
  let I : Fin J → Finset ℕ := fun j => Finset.Ioc (u j.castSucc) (u j.succ)
  have hinc : ∀ j : Fin J,
      ‖(∑ s ∈ Finset.Icc 1 (u j.succ), y s) - (∑ s ∈ Finset.Icc 1 (u j.castSucc), y s)‖ₑ ≤
        ∑ s ∈ I j, ‖y s‖ₑ := by
    intro j
    have hle : u j.castSucc ≤ u j.succ := hu_mono (Fin.castSucc_le_succ j)
    have hunion : Finset.Icc 1 (u j.succ) = Finset.Icc 1 (u j.castSucc) ∪ (I j).filter (1 ≤ ·) := by
      ext s
      simp only [I, Finset.mem_Icc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (u j.castSucc)) ((I j).filter (1 ≤ ·)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [I, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hs1 hs2
      omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    exact (eNorm_sum_le _ y).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hdisj_I : ((Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint I := by
    intro j1 _ j2 _ hne
    change Disjoint (I j1) (I j2)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [I, Finset.mem_Ioc] at hs1 hs2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : u j1.succ ≤ u j2.castSucc := hu_mono (Fin.succ_le_castSucc_iff.mpr hlt)
      omega
    · have : u j2.succ ≤ u j1.castSucc := hu_mono (Fin.succ_le_castSucc_iff.mpr hgt)
      omega
  have hsub_empty : ∀ s ∈ Finset.univ.biUnion I, 1 ≤ s := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_Ioc] at hs
    rcases hs with ⟨_, hs1, _⟩
    omega
  have hsub_I : Finset.univ.biUnion I ⊆ Finset.Icc 1 M := by
    intro s hs
    have hs1 := hsub_empty s hs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_Ioc] at hs
    rcases hs with ⟨j, _, hs2⟩
    rw [Finset.mem_Icc]
    have : u j.succ ≤ M := min_le_right _ _
    omega
  calc (∑ j : Fin J, ‖(∑ s ∈ Finset.Icc 1 (u j.succ), y s) -
          (∑ s ∈ Finset.Icc 1 (u j.castSucc), y s)‖ₑ ^ r) ^ (1 / r)
      ≤ (∑ j : Fin J, (∑ s ∈ I j, ‖y s‖ₑ) ^ r) ^ (1 / r) := by
        gcongr with j
        exact hinc j
    _ ≤ ∑ j : Fin J, ∑ s ∈ I j, ‖y s‖ₑ := rpow_sum_le_sum Finset.univ _ hr
    _ = ∑ s ∈ Finset.univ.biUnion I, ‖y s‖ₑ := (Finset.sum_biUnion hdisj_I).symm
    _ ≤ ∑ s ∈ Finset.Icc 1 M, ‖y s‖ₑ := Finset.sum_le_sum_of_subset hsub_I

private lemma rVariation_hasSum_le {r : ℝ} (hr : 1 ≤ r) {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ}
    (h : ∀ R : ℕ, 1 ≤ R → HasSum (fun L : ℕ => a L R) (b R)) :
    rVariation r b ≤ ∑' L : ℕ, rVariation r (a L) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  unfold rVariation
  refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 =>
    iSup_le fun hR => ?_
  have hR_ge1 : ∀ k : Fin (J + 1), 1 ≤ R k :=
    fun k => hR0.trans (hR.monotone (Fin.zero_le k))
  have hconv_ofReal : ∀ z : Fin J → ℂ,
      (∑ j : Fin J, ‖z j‖ₑ ^ r) ^ (1 / r) =
        ENNReal.ofReal ((∑ j : Fin J, ‖z j‖ ^ r) ^ (1 / r)) := by
    intro z
    have hsum_nn : 0 ≤ ∑ j : Fin J, ‖z j‖ ^ r :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) r
    rw [← ENNReal.ofReal_rpow_of_nonneg hsum_nn (one_div_pos.mpr hr0).le,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (norm_nonneg _) r)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm_eq_eNorm_aux]
  let zN : ℕ → Fin J → ℂ := fun N j =>
    ∑ L ∈ Finset.range N, (a L (R j.succ) - a L (R j.castSucc))
  let zInf : Fin J → ℂ := fun j => b (R j.succ) - b (R j.castSucc)
  rw [hconv_ofReal zInf]
  have htend : Tendsto (fun N : ℕ => ENNReal.ofReal ((∑ j : Fin J, ‖zN N j‖ ^ r) ^ (1 / r)))
      atTop (𝓝 (ENNReal.ofReal ((∑ j : Fin J, ‖zInf j‖ ^ r) ^ (1 / r)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine (tendsto_finsetSum Finset.univ fun j _ => ?_).rpow_const
      (Or.inr (one_div_pos.mpr hr0).le)
    have hdiff : HasSum (fun L : ℕ => a L (R j.succ) - a L (R j.castSucc)) (zInf j) :=
      (h (R j.succ) (hR_ge1 _)).sub (h (R j.castSucc) (hR_ge1 _))
    exact hdiff.tendsto_sum_nat.norm.rpow_const (Or.inr hr0.le)
  refine le_of_tendsto' htend fun N => ?_
  rw [← hconv_ofReal (zN N)]
  have hstep1 : (∑ j : Fin J, ‖zN N j‖ₑ ^ r) ^ (1 / r) ≤
      rVariation r (fun m => ∑ L ∈ Finset.range N, a L m) := by
    unfold rVariation
    have hrew : ∀ j : Fin J, zN N j =
        (∑ L ∈ Finset.range N, a L (R j.succ)) - (∑ L ∈ Finset.range N, a L (R j.castSucc)) := by
      intro j; simp [zN, Finset.sum_sub_distrib]
    simp_rw [hrew]
    exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le R (le_iSup_of_le hR0
      (le_iSup_of_le hR le_rfl))))
  exact hstep1.trans ((rVariation_finset_sum_le (Finset.range N) hr a).trans
    (ENNReal.sum_le_tsum (Finset.range N)))

private def supNorm {X : Type*} (G : ℕ → X → ℂ) (x : X) : ℝ≥0∞ :=
  ⨆ R : {R : ℕ // 1 ≤ R}, ‖G R.1 x‖ₑ

private def l2Sup {X : Type*} [MeasurableSpace X] (μ : Measure X) (G : ℕ → X → ℂ) : ℝ≥0∞ :=
  (∫⁻ x, supNorm G x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)

private lemma aemeasurable_supNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → X → ℂ} (hG : ∀ R : ℕ, 1 ≤ R → AEStronglyMeasurable (G R) μ) :
    AEMeasurable (supNorm G) μ :=
  AEMeasurable.iSup fun R => (hG R.1 R.2).aemeasurable.eNorm

private lemma l2Sup_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G1 G2 : ℕ → X → ℂ}
    (h1 : ∀ R : ℕ, 1 ≤ R → AEStronglyMeasurable (G1 R) μ)
    (h2 : ∀ R : ℕ, 1 ≤ R → AEStronglyMeasurable (G2 R) μ) :
    l2Sup μ (fun R x => G1 R x + G2 R x) ≤ l2Sup μ G1 + l2Sup μ G2 := by
  have hpt : ∀ x : X, supNorm (fun R y => G1 R y + G2 R y) x ≤ supNorm G1 x + supNorm G2 x := by
    intro x
    unfold supNorm
    refine iSup_le fun R => (eNorm_add_le _ _).trans ?_
    gcongr
    · exact le_iSup_of_le R le_rfl
    · exact le_iSup_of_le R le_rfl
  calc l2Sup μ (fun R x => G1 R x + G2 R x)
      ≤ (∫⁻ x, (supNorm G1 x + supNorm G2 x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
        unfold l2Sup
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
        exact ENNReal.rpow_le_rpow (hpt x) zero_le_two
    _ ≤ l2Sup μ G1 + l2Sup μ G2 :=
        ENNReal.lintegral_Lp_add_le (aemeasurable_supNorm h1) (aemeasurable_supNorm h2) one_le_two

private lemma l2Sup_finset_sum_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {G : ι → ℕ → X → ℂ}
    (hG : ∀ i ∈ s, ∀ R : ℕ, 1 ≤ R → AEStronglyMeasurable (G i R) μ) :
    l2Sup μ (fun R x => ∑ i ∈ s, G i R x) ≤ ∑ i ∈ s, l2Sup μ (G i) := by
  induction s using Finset.induction_on with
  | empty =>
      have h0 : ∀ x : X, supNorm (fun (_ : ℕ) (_ : X) => (0 : ℂ)) x ^ (2 : ℝ) = 0 := by
        intro x
        have : supNorm (fun (_ : ℕ) (_ : X) => (0 : ℂ)) x = 0 := by
          unfold supNorm
          exact le_antisymm (iSup_le fun _ => by simp) zero_le
        rw [this, ENNReal.zero_rpow_of_pos zero_lt_two]
      unfold l2Sup
      simp [h0]
  | insert i0 s hi0 ih =>
      have hsum_meas : ∀ R : ℕ, 1 ≤ R → AEStronglyMeasurable (fun x => ∑ i ∈ s, G i R x) μ := by
        intro R hR
        have hall : ∀ (T : Finset ι), T ⊆ s →
            AEStronglyMeasurable (fun x => ∑ i ∈ T, G i R x) μ := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; exact stronglyMeasurable_zero.aestronglyMeasurable
          | insert a T ha ihT =>
              intro hTs
              have h1 := hG a (Finset.mem_insert_of_mem (hTs (Finset.mem_insert_self a T))) R hR
              have h2 := ihT (fun b hb => hTs (Finset.mem_insert_of_mem hb))
              have hadd := h1.add h2
              have hfn : (G a R + fun x => ∑ i ∈ T, G i R x) =
                  (fun x => ∑ i ∈ insert a T, G i R x) := by
                ext x; simp [Finset.sum_insert ha]
              rwa [← hfn]
        exact hall s Finset.Subset.rfl
      have hrew : (fun R x => ∑ i ∈ insert i0 s, G i R x) =
          (fun R x => G i0 R x + ∑ i ∈ s, G i R x) := by
        ext R x; simp [Finset.sum_insert hi0]
      rw [hrew, Finset.sum_insert hi0]
      exact (l2Sup_add_le (hG i0 (Finset.mem_insert_self i0 s)) hsum_meas).trans
        (add_le_add le_rfl (ih (fun i hi => hG i (Finset.mem_insert_of_mem hi))))

private lemma l2_tsum_nonneg_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M : ℕ → X → ℝ≥0∞} (hM : ∀ L : ℕ, AEMeasurable (M L) μ) :
    (∫⁻ x, (∑' L : ℕ, M L x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∑' L : ℕ, (∫⁻ x, M L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  let F : ℕ → X → ℝ≥0∞ := fun N x => ∑ L ∈ Finset.range N, M L x
  have hF_meas : ∀ N : ℕ, AEMeasurable (F N) μ :=
    fun N => Finset.aemeasurable_fun_sum (Finset.range N) (fun L _ => hM L)
  have hF_l2 : ∀ N : ℕ,
      (∫⁻ x, F N x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ∑ L ∈ Finset.range N, (∫⁻ x, M L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
    intro N
    induction N with
    | zero =>
        have h0 : ∀ x : X, F 0 x ^ (2 : ℝ) = 0 := by
          intro x; simp [F]
        simp [h0]
    | succ n ih =>
        have hsplit : F (n + 1) = F n + M n := by
          ext x; simp [F, Finset.sum_range_succ]
        rw [hsplit, Finset.sum_range_succ]
        exact (ENNReal.lintegral_Lp_add_le (hF_meas n) (hM n) one_le_two).trans
          (add_le_add ih le_rfl)
  let S : ℝ≥0∞ := ∑' L : ℕ, (∫⁻ x, M L x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
  have hF_sq : ∀ N : ℕ, ∫⁻ x, F N x ^ (2 : ℝ) ∂μ ≤ S ^ (2 : ℝ) := by
    intro N
    have h1 : (∫⁻ x, F N x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤ S :=
      (hF_l2 N).trans (ENNReal.sum_le_tsum (Finset.range N))
    have h2 := ENNReal.rpow_le_rpow h1 zero_le_two
    rwa [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  have hlim_eq : ∀ x : X, (∑' L : ℕ, M L x) ^ (2 : ℝ) =
      liminf (fun N : ℕ => F N x ^ (2 : ℝ)) atTop := by
    intro x
    have ht : Tendsto (fun N : ℕ => F N x) atTop (𝓝 (∑' L : ℕ, M L x)) :=
      ENNReal.tendsto_nat_tsum (fun L => M L x)
    have hmul : Tendsto (fun N : ℕ => F N x * F N x) atTop
        (𝓝 ((∑' L : ℕ, M L x) * (∑' L : ℕ, M L x))) := by
      by_cases h0 : (∑' L : ℕ, M L x) = 0
      · exact ENNReal.Tendsto.mul ht (Or.inr (by simp [h0])) ht (Or.inr (by simp [h0]))
      · exact ENNReal.Tendsto.mul ht (Or.inl h0) ht (Or.inl h0)
    have hsq : ∀ u : ℝ≥0∞, u ^ (2 : ℝ) = u * u := by
      intro u
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
    simp_rw [hsq]
    exact hmul.liminf_eq.symm
  have hint_le : ∫⁻ x, (∑' L : ℕ, M L x) ^ (2 : ℝ) ∂μ ≤ S ^ (2 : ℝ) := by
    simp_rw [hlim_eq]
    refine (lintegral_liminf_le' (fun N => (hF_meas N).pow_const 2)).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hF_sq)
  have hrpow := ENNReal.rpow_le_rpow hint_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  rwa [← ENNReal.rpow_mul, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one]
    at hrpow

private lemma tsum_sup_convergence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]
    (G : ℕ → ℕ → X → ℂ) (Hop : ℕ → X → ℂ)
    (hG_meas : ∀ L R : ℕ, AEStronglyMeasurable (G L R) μ)
    (hH_meas : ∀ R : ℕ, AEStronglyMeasurable (Hop R) μ)
    (hH_zero : Hop 0 = 0)
    (hH_tendsto : ∀ᵐ x ∂μ, ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℕ => ∑ L ∈ Finset.range N, G L R x) atTop (𝓝 (Hop R x)))
    (hG_lim : ∀ L : ℕ, ∃ g_lim : X → ℂ, ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => G L R x) atTop (𝓝 (g_lim x)))
    {B : ℝ} (hB : 0 ≤ B)
    (hM_sum : ∑' L : ℕ, l2Sup μ (G L) ≤ ENNReal.ofReal B)
    (hV_sum : ∀ r : ℝ, 2 < r →
      ∑' L : ℕ, ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ∂μ < ⊤) :
    (∃ L_lim : X → ℂ, MemLp L_lim 2 μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun R : ℕ => Hop R x) atTop (𝓝 (L_lim x))) ∧
      Tendsto (fun R : ℕ => (eLpNorm (Hop R - L_lim) 2 μ).toReal) atTop (𝓝 0)) ∧
    l2Sup μ Hop ≤ ENNReal.ofReal B ∧
    (∀ r : ℝ, 2 < r → ∫⁻ x, rVariation r (fun R => Hop R x) ∂μ < ⊤) := by
  let M : ℕ → X → ℝ≥0∞ := fun L x => supNorm (G L) x
  let Mtot : X → ℝ≥0∞ := fun x => ∑' L : ℕ, M L x
  have hM_aem : ∀ L : ℕ, AEMeasurable (M L) μ :=
    fun L => aemeasurable_supNorm (fun R _ => hG_meas L R)
  have hMtot_aem : AEMeasurable Mtot μ := AEMeasurable.tsum hM_aem
  have hMtot_l2 : (∫⁻ x, Mtot x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal B :=
    (l2_tsum_nonneg_le hM_aem).trans hM_sum
  have hMtot_sq_lt : ∫⁻ x, Mtot x ^ (2 : ℝ) ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_le_rpow hMtot_l2 zero_le_two
    rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one] at h1
    exact lt_of_le_of_lt h1 (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)
  have hMtot_fin_ae : ∀ᵐ x ∂μ, Mtot x < ⊤ := by
    have hae_sq : ∀ᵐ x ∂μ, Mtot x ^ (2 : ℝ) < ⊤ :=
      ae_lt_top' (hMtot_aem.pow_const 2) hMtot_sq_lt.ne
    filter_upwards [hae_sq] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [htop] at hx
  have hH_tsum : ∀ᵐ x ∂μ, ∀ R : ℕ, 1 ≤ R → HasSum (fun L : ℕ => G L R x) (Hop R x) := by
    filter_upwards [hH_tendsto, hMtot_fin_ae] with x htend hfin R hR
    have hML_ne : ∀ L : ℕ, M L x ≠ ⊤ :=
      fun L => ne_of_lt (lt_of_le_of_lt (le_tsum (fun n => M n x) L) hfin)
    have hsum_M : Summable (fun L : ℕ => (M L x).toReal) :=
      ENNReal.summable_toReal hfin.ne
    have hG_bd : ∀ L : ℕ, ‖G L R x‖ ≤ (M L x).toReal := by
      intro L
      have h1 : ‖G L R x‖ₑ ≤ M L x := le_iSup_of_le ⟨R, hR⟩ le_rfl
      simpa using ENNReal.toReal_mono (hML_ne L) h1
    have hsum_G : Summable (fun L : ℕ => G L R x) :=
      Summable.of_norm_bounded hsum_M hG_bd
    have huniq : ∑' L : ℕ, G L R x = Hop R x :=
      tendsto_nhds_unique hsum_G.hasSum.tendsto_sum_nat (htend R hR)
    rw [← huniq]
    exact hsum_G.hasSum
  have hsup_le_Mtot : ∀ᵐ x ∂μ, supNorm Hop x ≤ Mtot x := by
    filter_upwards [hH_tsum] with x hx
    unfold supNorm
    refine iSup_le fun R => ?_
    have hhas : HasSum (fun L : ℕ => G L R.1 x) (Hop R.1 x) := hx R.1 R.2
    have htend : Tendsto (fun N : ℕ => ‖∑ L ∈ Finset.range N, G L R.1 x‖ₑ)
        atTop (𝓝 ‖Hop R.1 x‖ₑ) := by
      have hcont : Continuous (fun z : ℂ => ‖z‖ₑ) := by
        have : (fun z : ℂ => ‖z‖ₑ) = fun z => ENNReal.ofReal ‖z‖ := by
          ext z; exact (ofReal_norm_eq_eNorm_aux z).symm
        rw [this]
        exact ENNReal.continuous_ofReal.comp continuous_norm
      exact (hcont.tendsto _).comp hhas.tendsto_sum_nat
    refine le_of_tendsto' htend fun N => ?_
    calc ‖∑ L ∈ Finset.range N, G L R.1 x‖ₑ
        ≤ ∑ L ∈ Finset.range N, ‖G L R.1 x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ L ∈ Finset.range N, M L x := by
          refine Finset.sum_le_sum fun L _ => ?_
          exact le_iSup_of_le R le_rfl
      _ ≤ Mtot x := ENNReal.sum_le_tsum (Finset.range N)
  have hl2_Hop : l2Sup μ Hop ≤ ENNReal.ofReal B := by
    calc l2Sup μ Hop
        ≤ (∫⁻ x, Mtot x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
          unfold l2Sup
          refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
          filter_upwards [hsup_le_Mtot] with x hx
          exact ENNReal.rpow_le_rpow hx zero_le_two
      _ ≤ ENNReal.ofReal B := hMtot_l2
  have hvar_Hop : ∀ r : ℝ, 2 < r → ∫⁻ x, rVariation r (fun R => Hop R x) ∂μ < ⊤ := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith
    have hpt : ∀ᵐ x ∂μ, rVariation r (fun R => Hop R x) ≤
        ∑' L : ℕ, ⨆ N : ℕ, rVariationFin r N (fun R => G L R x) := by
      filter_upwards [hH_tsum] with x hx
      refine (rVariation_hasSum_le hr1 hx).trans ?_
      exact ENNReal.tsum_le_tsum fun L => rVariation_le_iSup_rVariationFin r (fun R => G L R x)
    have hmeas_V : ∀ L : ℕ, AEMeasurable
        (fun x => ⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) μ :=
      fun L => AEMeasurable.iSup fun N =>
        aemeasurable_rVariationFin r N (fun m _ => (hG_meas L m).aemeasurable)
    calc ∫⁻ x, rVariation r (fun R => Hop R x) ∂μ
        ≤ ∫⁻ x, (∑' L : ℕ, ⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ∂μ :=
          lintegral_mono_ae hpt
      _ = ∑' L : ℕ, ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ∂μ :=
          lintegral_tsum hmeas_V
      _ < ⊤ := hV_sum r hr
  choose glim hglim using hG_lim
  let L_lim : X → ℂ := fun x => ∑' L : ℕ, glim L x
  have hae_conv : ∀ᵐ x ∂μ,
      Tendsto (fun R : ℕ => Hop R x) atTop (𝓝 (L_lim x)) ∧ ‖L_lim x‖ₑ ≤ Mtot x := by
    filter_upwards [hH_tsum, hMtot_fin_ae, ae_all_iff.mpr hglim] with x htsum hfin hgl
    have hML_ne : ∀ L : ℕ, M L x ≠ ⊤ :=
      fun L => ne_of_lt (lt_of_le_of_lt (le_tsum (fun n => M n x) L) hfin)
    have hsum_M : Summable (fun L : ℕ => (M L x).toReal) :=
      ENNReal.summable_toReal hfin.ne
    have hG_bd : ∀ (L R : ℕ), 1 ≤ R → ‖G L R x‖ ≤ (M L x).toReal := by
      intro L R hR
      have h1 : ‖G L R x‖ₑ ≤ M L x := le_iSup_of_le ⟨R, hR⟩ le_rfl
      simpa using ENNReal.toReal_mono (hML_ne L) h1
    have hgl_bd : ∀ L : ℕ, ‖glim L x‖ ≤ (M L x).toReal := by
      intro L
      have ht_norm : Tendsto (fun R : ℕ => ‖G L (R + 1) x‖) atTop (𝓝 ‖glim L x‖) :=
        ((tendsto_add_atTop_iff_nat 1).mpr (hgl L)).norm
      exact le_of_tendsto' ht_norm fun R => hG_bd L (R + 1) (Nat.succ_pos R)
    have hsum_gl : Summable (fun L : ℕ => glim L x) :=
      Summable.of_norm_bounded hsum_M hgl_bd
    have hL_le : ‖L_lim x‖ₑ ≤ Mtot x := by
      have h1 : ‖L_lim x‖ ≤ ∑' L : ℕ, (M L x).toReal :=
        (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgl_bd hsum_M)).trans
          (Summable.tsum_le_tsum hgl_bd
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgl_bd hsum_M) hsum_M)
      rw [← ofReal_norm_eq_eNorm_aux]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [← ENNReal.tsum_toReal_eq hML_ne, ENNReal.ofReal_toReal hfin.ne]
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε => ?_, hL_le⟩
    have htail_zero : Tendsto (fun N : ℕ => ∑' k : ℕ, (M (k + N) x).toReal) atTop (𝓝 0) := by
      have hhas := hsum_M.hasSum
      have ht := hsum_M.tendsto_sum_tsum_nat
      have heq : ∀ N : ℕ, ∑' k : ℕ, (M (k + N) x).toReal =
          (∑' L : ℕ, (M L x).toReal) - ∑ L ∈ Finset.range N, (M L x).toReal := by
        intro N
        rw [← Summable.sum_add_tsum_nat_add N hsum_M]
        ring
      simp_rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' L : ℕ, (M L x).toReal)).sub ht
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htail_zero) (ε / 4) (by linarith)
    have htail_lt : ∑' k : ℕ, (M (k + N0) x).toReal < ε / 4 := by
      have h0 := hN0 N0 le_rfl
      have hnn : 0 ≤ ∑' k : ℕ, (M (k + N0) x).toReal :=
        tsum_nonneg fun _ => ENNReal.toReal_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
      exact h0
    have hfin_sum : Tendsto (fun R : ℕ => ∑ L ∈ Finset.range N0, G L R x)
        atTop (𝓝 (∑ L ∈ Finset.range N0, glim L x)) :=
      tendsto_finsetSum (Finset.range N0) fun L _ => hgl L
    obtain ⟨R1, hR1⟩ := (Metric.tendsto_atTop.mp hfin_sum) (ε / 2) (by linarith)
    refine ⟨max 1 R1, fun R hR => ?_⟩
    have hR_ge1 : 1 ≤ R := (le_max_left 1 R1).trans hR
    have hR_geR1 : R1 ≤ R := (le_max_right 1 R1).trans hR
    have hsum_GR : Summable (fun L : ℕ => G L R x) := (htsum R hR_ge1).summable
    have hHop_eq : Hop R x = (∑ L ∈ Finset.range N0, G L R x) + ∑' k : ℕ, G (k + N0) R x := by
      rw [← (htsum R hR_ge1).tsum_eq, ← Summable.sum_add_tsum_nat_add N0 hsum_GR]
    have hL_eq : L_lim x = (∑ L ∈ Finset.range N0, glim L x) + ∑' k : ℕ, glim (k + N0) x := by
      dsimp [L_lim]
      rw [← Summable.sum_add_tsum_nat_add N0 hsum_gl]
    rw [dist_eq_norm, hHop_eq, hL_eq]
    have hsplit : ((∑ L ∈ Finset.range N0, G L R x) + ∑' k : ℕ, G (k + N0) R x) -
        ((∑ L ∈ Finset.range N0, glim L x) + ∑' k : ℕ, glim (k + N0) x) =
        ((∑ L ∈ Finset.range N0, G L R x) - ∑ L ∈ Finset.range N0, glim L x) +
          (∑' k : ℕ, G (k + N0) R x) - (∑' k : ℕ, glim (k + N0) x) := by ring
    rw [hsplit]
    have h1 : ‖(∑ L ∈ Finset.range N0, G L R x) - ∑ L ∈ Finset.range N0, glim L x‖ < ε / 2 := by
      simpa [dist_eq_norm] using hR1 R hR_geR1
    have hsum_shift : Summable (fun k : ℕ => (M (k + N0) x).toReal) :=
      (summable_nat_add_iff N0).mpr hsum_M
    have h2 : ‖∑' k : ℕ, G (k + N0) R x‖ ≤ ∑' k : ℕ, (M (k + N0) x).toReal := by
      have hnb : Summable (fun k : ℕ => ‖G (k + N0) R x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => hG_bd (k + N0) R hR_ge1) hsum_shift
      exact (norm_tsum_le_tsum_norm hnb).trans
        (Summable.tsum_le_tsum (fun k => hG_bd (k + N0) R hR_ge1) hnb hsum_shift)
    have h3 : ‖∑' k : ℕ, glim (k + N0) x‖ ≤ ∑' k : ℕ, (M (k + N0) x).toReal := by
      have hnb : Summable (fun k : ℕ => ‖glim (k + N0) x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => hgl_bd (k + N0)) hsum_shift
      exact (norm_tsum_le_tsum_norm hnb).trans
        (Summable.tsum_le_tsum (fun k => hgl_bd (k + N0)) hnb hsum_shift)
    have htri1 := norm_sub_le
      (((∑ L ∈ Finset.range N0, G L R x) - ∑ L ∈ Finset.range N0, glim L x) +
        ∑' k : ℕ, G (k + N0) R x)
      (∑' k : ℕ, glim (k + N0) x)
    have htri2 := norm_add_le
      ((∑ L ∈ Finset.range N0, G L R x) - ∑ L ∈ Finset.range N0, glim L x)
      (∑' k : ℕ, G (k + N0) R x)
    linarith
  have hae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => Hop R x) atTop (𝓝 (L_lim x)) :=
    hae_conv.mono fun _ h => h.1
  have hL_asm : AEStronglyMeasurable L_lim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hH_meas hae_tendsto
  have hL_mem2 : MemLp L_lim 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hL_asm]
    simp only [ENNReal.toReal_ofNat]
    have hle : ∫⁻ x, ‖L_lim x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, Mtot x ^ (2 : ℝ) ∂μ := by
      refine lintegral_mono_ae (hae_conv.mono fun x hx => ?_)
      exact ENNReal.rpow_le_rpow hx.2 zero_le_two
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hle hMtot_sq_lt).ne
  have hl2_tendsto : Tendsto (fun R : ℕ => (eLpNorm (Hop R - L_lim) 2 μ).toReal)
      atTop (𝓝 0) := by
    let Fdiff : ℕ → X → ℝ≥0∞ := fun R x => ‖Hop R x - L_lim x‖ₑ ^ (2 : ℝ)
    let dom : X → ℝ≥0∞ := fun x => 4 * Mtot x ^ (2 : ℝ)
    have hdom_fin : ∫⁻ x, dom x ∂μ ≠ ⊤ := by
      dsimp [dom]
      rw [lintegral_const_mul' _ _ (by norm_num)]
      exact ENNReal.mul_ne_top (by norm_num) hMtot_sq_lt.ne
    have hF_meas : ∀ R : ℕ, AEMeasurable (Fdiff R) μ :=
      fun R => (((hH_meas R).sub hL_asm).aemeasurable.eNorm).pow_const 2
    have hF_bd : ∀ R : ℕ, Fdiff R ≤ᵐ[μ] dom := by
      intro R
      filter_upwards [hsup_le_Mtot, hae_conv] with x hsup hx
      dsimp [Fdiff, dom]
      have hHR : ‖Hop R x‖ₑ ≤ Mtot x := by
        rcases Nat.eq_zero_or_pos R with rfl | hRpos
        · simp [hH_zero]
        · exact (le_iSup_of_le ⟨R, hRpos⟩ le_rfl).trans hsup
      calc ‖Hop R x - L_lim x‖ₑ ^ (2 : ℝ)
          ≤ (‖Hop R x‖ₑ + ‖L_lim x‖ₑ) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow eNorm_sub_le zero_le_two
        _ ≤ (Mtot x + Mtot x) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow (add_le_add hHR hx.2) zero_le_two
        _ = 4 * Mtot x ^ (2 : ℝ) := by
            rw [← two_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
            norm_num
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => Fdiff R x) atTop (𝓝 0) := by
      filter_upwards [hae_tendsto] with x hx
      dsimp [Fdiff]
      have hsub : Tendsto (fun R : ℕ => ‖Hop R x - L_lim x‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℕ => ‖Hop R x - L_lim x‖) atTop (𝓝 0) := by
          simpa using (hx.sub (tendsto_const_nhds (x := L_lim x))).norm
        simpa using h1.rpow_const (Or.inr zero_le_two)
      have heq : ∀ R : ℕ, ‖Hop R x - L_lim x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖Hop R x - L_lim x‖ ^ (2 : ℝ)) := by
        intro R
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ofReal_norm_eq_eNorm_aux]
      simp_rw [heq]
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hsub
    have hdct := tendsto_lintegral_of_dominated_convergence' dom hF_meas hF_bd hdom_fin hF_lim
    simp only [lintegral_zero] at hdct
    have heLp : ∀ R : ℕ, (eLpNorm (Hop R - L_lim) 2 μ).toReal =
        ((∫⁻ x, Fdiff R x ∂μ) ^ ((1 : ℝ) / 2)).toReal := by
      intro R
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hH_meas R).sub hL_asm)]
      simp [Fdiff]
    simp_rw [heLp]
    have hrpow_t : Tendsto (fun R : ℕ => (∫⁻ x, Fdiff R x ∂μ) ^ ((1 : ℝ) / 2))
        atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2).tendsto 0).comp hdct
      rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)] at hc
      exact hc
    have htoReal_t : Tendsto (fun R : ℕ => ((∫⁻ x, Fdiff R x ∂μ) ^ ((1 : ℝ) / 2)).toReal)
        atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hrpow_t
    simpa using htoReal_t
  exact ⟨⟨L_lim, hL_mem2, hae_tendsto, hl2_tendsto⟩, hl2_Hop, hvar_Hop⟩

private lemma logDiniNormZd_bounds {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (p : ℝ≥0∞) {g : X → ℂ} (_hg : InLogDiniZd F hd p g) :
    0 ≤ logDiniNormZd F hd p g ∧
    (eLpNorm g ⊤ μ).toReal ≤ logDiniNormZd F hd p g ∧
    ∑' L : ℕ, ((L : ℝ) + 1) * symModulusZd F hd p g (2 ^ L) ≤ logDiniNormZd F hd p g := by
  have htsum_nn : 0 ≤ ∑' L : ℕ, ((L : ℝ) + 1) * symModulusZd F hd p g (2 ^ L) :=
    tsum_nonneg fun L => mul_nonneg (by positivity) (symModulusZd_nonneg F hd p g (2 ^ L))
  have htop_nn : 0 ≤ (eLpNorm g ⊤ μ).toReal := ENNReal.toReal_nonneg
  unfold logDiniNormZd
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma ae_prod_norm_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (I : Finset ι) (g : ι → X → ℂ) (b : ι → ℝ)
    (hb_nn : ∀ j ∈ I, 0 ≤ b j)
    (hg_bd : ∀ j ∈ I, ∀ᵐ x ∂μ, ‖g j x‖ ≤ b j) :
    ∀ᵐ x ∂μ, ‖∏ j ∈ I, g j x‖ ≤ ∏ j ∈ I, b j := by
  induction I using Finset.induction_on with
  | empty =>
      filter_upwards with x
      simp
  | insert a I ha ih =>
      have h1 := hg_bd a (Finset.mem_insert_self a I)
      have h2 := ih (fun j hj => hb_nn j (Finset.mem_insert_of_mem hj))
        (fun j hj => hg_bd j (Finset.mem_insert_of_mem hj))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul]
      exact mul_le_mul hx1 hx2 (norm_nonneg _)
        (hb_nn a (Finset.mem_insert_self a I))

private lemma eLpNorm_two_mul_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P g : X → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (hP_asm : AEStronglyMeasurable P μ) (hg_asm : AEStronglyMeasurable g μ)
    (hP_bd : ∀ᵐ x ∂μ, ‖P x‖ ≤ C) :
    eLpNorm (fun x => P x * g x) 2 μ ≤ ENNReal.ofReal C * eLpNorm g 2 μ := by
  change eLpNorm (P * g) 2 μ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hP_asm.mul hg_asm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_asm]
  simp only [ENNReal.toReal_ofNat]
  have hae : ∀ᵐ x ∂μ, ‖P x * g x‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal C ^ (2 : ℝ)) * ‖g x‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hP_bd] with x hx
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    gcongr
    rw [← ofReal_norm_eq_eNorm_aux]
    exact ENNReal.ofReal_le_ofReal hx
  calc (∫⁻ x, ‖P x * g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      ≤ (∫⁻ x, (ENNReal.ofReal C ^ (2 : ℝ)) * ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae hae) (by norm_num)
    _ = ENNReal.ofReal C * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top).ne,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / (2 : ℝ)) = 1 by norm_num, ENNReal.rpow_one]

private lemma elem_slab_L2_and_process {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d)
    {c : Fin k → ℤ} (hc_nz : ∀ j, c j ≠ 0) (hc_inj : Function.Injective c)
    {K : (Fin d → ℤ) → ℂ} {CK : ℝ} (hK : IsSizeDKernel d K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDiniZd F hd 2 (f j))
    (L : ℕ) (i : Fin k) (S : Finset (Fin k)) (hiS : i ∈ S) :
    let Fq := coordFiltration F q
    let γ : ℝ := match L with
      | 0 => 2 * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)
      | M + 1 => 2 * symModulusZd F hd 2 (f i) (2 ^ M) *
          ∏ j ∈ Finset.univ.erase i, logDiniNormZd F hd 2 (f j)
    let BL : ℝ := (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1) * γ
    let Y : ℕ → X → ℂ := fun s x =>
      ∑ n ∈ slab d q s, K n * ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * n r) x)
    let SR : ℕ → X → ℂ := fun R x => ∑ s ∈ Finset.Icc 1 R, Y s x
    0 ≤ BL ∧
    (∀ R : ℕ, MemLp (SR R) ⊤ μ) ∧
    l2Sup μ SR ≤ ENNReal.ofReal (10 * ((L : ℝ) + 1) * BL) ∧
    (∀ r : ℝ, 2 < r →
      ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => SR R x)) ∂μ ≤
        ENNReal.ofReal ((2 * ((L : ℝ) + 1) + 2 * (1 + lepingleConst r)) * BL)) ∧
    (∃ g_lim : X → ℂ, ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => SR R x) atTop (𝓝 (g_lim x))) := by
  intro Fq γ BL Y SR
  have hN_nn : ∀ j : Fin k, 0 ≤ logDiniNormZd F hd 2 (f j) :=
    fun j => (logDiniNormZd_bounds F hd 2 (hf j)).1
  have hN_top : ∀ j : Fin k, (eLpNorm (f j) ⊤ μ).toReal ≤ logDiniNormZd F hd 2 (f j) :=
    fun j => (logDiniNormZd_bounds F hd 2 (hf j)).2.1
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]
    cases L with
    | zero => exact mul_nonneg zero_le_two (Finset.prod_nonneg fun j _ => hN_nn j)
    | succ M =>
        exact mul_nonneg (mul_nonneg zero_le_two (symModulusZd_nonneg F hd 2 (f i) (2 ^ M)))
          (Finset.prod_nonneg fun j _ => hN_nn j)
  have hBL_nn : 0 ≤ BL := by
    dsimp [BL]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK.1) (by positivity)) hγ_nn
  have hef := elemFactor_props Fq (fun j => (hf j).1) L i S hiS
  have hS_ne : S.Nonempty := ⟨i, hiS⟩
  obtain ⟨jstar, hjstar, hjmax⟩ := Finset.exists_max_image S c hS_ne
  have hY_mem_top : ∀ s : ℕ, MemLp (Y s) ⊤ μ := by
    intro s
    dsimp [Y]
    induction (slab d q s) using Finset.induction_on with
    | empty => exact MemLp.zero
    | insert n T hn ih =>
        have hprod := memLp_top_prod Finset.univ (fun j _ =>
          (hef.1 j).comp_measurePreserving (mp_act A (fun r => c j * n r)))
        have hadd := (memLp_top_mul (memLp_const (K n)) hprod).add ih
        have hfn : ((fun x => K n * ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * n r) x)) +
            (fun x => ∑ m ∈ T, K m * ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * m r) x))) =
            (fun x => ∑ m ∈ insert n T, K m * ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * m r) x)) := by
          ext x; simp [Finset.sum_insert hn]
        rwa [← hfn]
  have hSR_mem_top : ∀ R : ℕ, MemLp (SR R) ⊤ μ := by
    intro R
    dsimp [SR]
    induction (Finset.Icc 1 R) using Finset.induction_on with
    | empty => exact MemLp.zero
    | insert s T hs ih =>
        have hadd := (hY_mem_top s).add ih
        have hfn : (Y s + fun x => ∑ m ∈ T, Y m x) = (fun x => ∑ m ∈ insert s T, Y m x) := by
          ext x; simp [Finset.sum_insert hs]
        rwa [← hfn]
  have hW_L2 : ∀ n : Fin d → ℤ,
      eLpNorm (fun x => ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * n r) x)) 2 μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (k - 1) * γ) := by
    intro n
    let h_act : Fin k → X → ℂ := fun j x => elemFactor Fq f L i S j (A.act (fun r => c j * n r) x)
    let P_other : X → ℂ := fun x => ∏ j ∈ Finset.univ.erase i, h_act j x
    have hsplit : (fun x => ∏ j : Fin k, h_act j x) = (fun x => P_other x * h_act i x) := by
      ext x
      dsimp [P_other]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    rw [hsplit]
    have hP_bd : ∀ᵐ x ∂μ,
        ‖P_other x‖ ≤ (2 : ℝ) ^ (k - 1) * ∏ j ∈ Finset.univ.erase i, logDiniNormZd F hd 2 (f j) := by
      have heach : ∀ j ∈ Finset.univ.erase i,
          ∀ᵐ x ∂μ, ‖h_act j x‖ ≤ 2 * logDiniNormZd F hd 2 (f j) := by
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hmem_j : MemLp (h_act j) ⊤ μ :=
          (hef.1 j).comp_measurePreserving (mp_act A (fun r => c j * n r))
        have heq_norm : eLpNorm (h_act j) ⊤ μ = eLpNorm (elemFactor Fq f L i S j) ⊤ μ :=
          eLpNorm_comp_measurePreserving (hef.1 j).aestronglyMeasurable
            (mp_act A (fun r => c j * n r))
        filter_upwards [ae_norm_le_eLpNorm_top hmem_j] with x hx
        rw [heq_norm] at hx
        exact hx.trans ((hef.2.2.2 j hne).trans (mul_le_mul_of_nonneg_left (hN_top j) zero_le_two))
      have hprod_ae := ae_prod_norm_le (Finset.univ.erase i) h_act
        (fun j => 2 * logDiniNormZd F hd 2 (f j))
        (fun j _ => mul_nonneg zero_le_two (hN_nn j)) heach
      have hcard : (Finset.univ.erase i).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      filter_upwards [hprod_ae] with x hx
      dsimp [P_other]
      have hconst : ∏ _j ∈ Finset.univ.erase i, (2 * logDiniNormZd F hd 2 (f _j)) =
          (2 : ℝ) ^ (k - 1) * ∏ j ∈ Finset.univ.erase i, logDiniNormZd F hd 2 (f j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rwa [hconst] at hx
    have hP_mem : MemLp P_other ⊤ μ :=
      memLp_top_prod (Finset.univ.erase i) (fun j _ =>
        (hef.1 j).comp_measurePreserving (mp_act A (fun r => c j * n r)))
    have hi_mem : MemLp (h_act i) ⊤ μ :=
      (hef.1 i).comp_measurePreserving (mp_act A (fun r => c i * n r))
    have hi_L2_eq : eLpNorm (h_act i) 2 μ = eLpNorm (shellDelta Fq (f i) L) 2 μ := by
      have hcomp : eLpNorm (fun x => elemFactor Fq f L i S i (A.act (fun r => c i * n r) x)) 2 μ =
          eLpNorm (elemFactor Fq f L i S i) 2 μ :=
        eLpNorm_comp_measurePreserving (hef.1 i).aestronglyMeasurable
          (mp_act A (fun r => c i * n r))
      have helem : elemFactor Fq f L i S i = shellDelta Fq (f i) L := by simp [elemFactor]
      dsimp [h_act]
      rw [helem] at hcomp ⊢
      exact hcomp
    have hi_L2_bd : eLpNorm (shellDelta Fq (f i) L) 2 μ ≤
        ENNReal.ofReal (match L with
          | 0 => 2 * logDiniNormZd F hd 2 (f i)
          | M + 1 => 2 * symModulusZd F hd 2 (f i) (2 ^ M)) := by
      have h31 := lemma_3_1_comm Fq (hf i).1 L (p := 2) (Or.inl rfl)
      have hfin : eLpNorm (shellDelta Fq (f i) L) 2 μ ≠ ⊤ := by
        have : elemFactor Fq f L i S i = shellDelta Fq (f i) L := by simp [elemFactor]
        rw [← this]
        exact ((hef.1 i).mono_exponent le_top).eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      cases L with
      | zero => exact (h31.2.2.1 rfl).trans (mul_le_mul_of_nonneg_left (hN_top i) zero_le_two)
      | succ M =>
          exact (h31.2.2.2.1 M rfl).trans
            (mul_le_mul_of_nonneg_left (coord_symModulus_le F hd q 2 (f i) (2 ^ M)) zero_le_two)
    have hmul_le := eLpNorm_two_mul_bdd
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hN_nn j))
      hP_mem.aestronglyMeasurable hi_mem.aestronglyMeasurable hP_bd
    rw [hi_L2_eq] at hmul_le
    refine hmul_le.trans ((mul_le_mul_right hi_L2_bd _).trans ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hN_nn j))]
    refine ENNReal.ofReal_le_ofReal ?_
    cases L with
    | zero =>
        dsimp [γ]
        have hprod_all : (∏ j ∈ Finset.univ.erase i, logDiniNormZd F hd 2 (f j)) *
            logDiniNormZd F hd 2 (f i) = ∏ j : Fin k, logDiniNormZd F hd 2 (f j) :=
          Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
        refine le_of_eq ?_
        calc ((2 : ℝ) ^ (k - 1) * ∏ j ∈ Finset.univ.erase i, logDiniNormZd F hd 2 (f j)) *
              (2 * logDiniNormZd F hd 2 (f i))
            = (2 : ℝ) ^ (k - 1) * (2 * ((∏ j ∈ Finset.univ.erase i, logDiniNormZd F hd 2 (f j)) *
                logDiniNormZd F hd 2 (f i))) := by ring
          _ = (2 : ℝ) ^ (k - 1) * (2 * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)) := by
              rw [hprod_all]
    | succ M =>
        dsimp [γ]
        linarith
  have hY_L2 : ∀ s : ℕ, 1 ≤ s →
      eLpNorm (Y s) 2 μ ≤ ENNReal.ofReal (BL / (s : ℝ)) ∧
      ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((BL / (s : ℝ)) ^ 2) := by
    intro s hs
    have hsum_fn : Y s = ∑ n ∈ slab d q s,
        (fun x => K n * ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * n r) x)) := by
      ext x; simp [Y]
    have heLp : eLpNorm (Y s) 2 μ ≤ ENNReal.ofReal (BL / (s : ℝ)) := by
      rw [hsum_fn]
      refine (eLpNorm_sum_le (p := 2) one_le_two).trans ?_
      have hterm : ∀ n ∈ slab d q s,
          eLpNorm (fun x => K n * ∏ j : Fin k, elemFactor Fq f L i S j (A.act (fun r => c j * n r) x)) 2 μ ≤
            ENNReal.ofReal (‖K n‖ * ((2 : ℝ) ^ (k - 1) * γ)) := by
        intro n _
        have h1 := eLpNorm_two_mul_bdd (norm_nonneg (K n))
          stronglyMeasurable_const.aestronglyMeasurable
          (memLp_top_prod Finset.univ (fun j _ =>
            (hef.1 j).comp_measurePreserving (mp_act A (fun r => c j * n r)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => le_rfl)
        refine h1.trans ((mul_le_mul_right (hW_L2 n) _).trans ?_)
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (by positivity) hγ_nn)), ← Finset.sum_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (∑ n ∈ slab d q s, ‖K n‖) * ((2 : ℝ) ^ (k - 1) * γ)
          ≤ ((3 : ℝ) ^ (d - 1) * CK / (s : ℝ)) * ((2 : ℝ) ^ (k - 1) * γ) :=
            mul_le_mul_of_nonneg_right (sum_slab_norm_kernel_le hd q hs hK)
              (mul_nonneg (by positivity) hγ_nn)
        _ = BL / (s : ℝ) := by dsimp [BL]; ring
    refine ⟨heLp, ?_⟩
    have hl_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (hY_mem_top s).aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat] at hl_eq
    rw [hl_eq] at heLp
    have hsq := ENNReal.rpow_le_rpow heLp zero_le_two
    rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hBL_nn (Nat.cast_nonneg s)) zero_le_two,
      show (BL / (s : ℝ)) ^ (2 : ℝ) = (BL / (s : ℝ)) ^ 2 by norm_cast] at hsq
    exact hsq
  have hY_peel : ∀ s : ℕ, 4 * 2 ^ L ≤ s →
      MemLp (Y s) ⊤ μ ∧
      AEStronglyMeasurable[F.sigma q (c jstar * (s : ℤ) + (2 ^ L : ℤ))] (Y s) μ ∧
      μ[Y s | F.sigma q (c jstar * (s : ℤ) - (2 ^ L : ℤ))] =ᵐ[μ] 0 :=
    fun s hs => slab_peel F q hc_inj L S jstar hjstar hjmax (elemFactor Fq f L i S)
      hef.1 hef.2.1 hef.2.2.1 K hs
  let NL : ℕ := 4 * 2 ^ L
  let DL : ℕ := 2 ^ (L + 1) + 1
  have hpowL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hNL1 : 1 ≤ NL := by dsimp [NL]; omega
  have hDL_pos : 1 ≤ DL := by dsimp [DL]; omega
  have hDL_le_NL : DL ≤ NL := by
    dsimp [DL, NL]; rw [pow_succ']; omega
  -- Split `SR R = Snear R + Sfar NL R`
  let Snear : ℕ → X → ℂ := fun R x => ∑ s ∈ Finset.Icc 1 (min R (NL - 1)), Y s x
  let Sfar : ℕ → ℕ → X → ℂ := fun s0 R x => ∑ s ∈ Finset.Icc s0 R, Y s x
  have hSR_split : ∀ R : ℕ, ∀ x : X, SR R x = Snear R x + Sfar NL R x := by
    intro R x
    dsimp [SR, Snear, Sfar]
    have hunion : Finset.Icc 1 R = Finset.Icc 1 (min R (NL - 1)) ∪ Finset.Icc NL R := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (min R (NL - 1))) (Finset.Icc NL R) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2; simp only [Finset.mem_Icc] at hs1 hs2; omega
    rw [hunion, Finset.sum_union hdisj]
  -- General far-range bound for any `s0 ≥ NL`
  have hSfar_bounds : ∀ s0 : ℕ, NL ≤ s0 →
      (∀ R_max : ℕ,
        (∫⁻ x, (⨆ R : Fin (R_max + 1), ‖Sfar s0 R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (4 * (DL : ℝ) * BL *
            Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ))))) ∧
      (∀ r : ℝ, 2 < r → ∀ R_max : ℕ,
        ∫⁻ x, rVariationFin r R_max (fun R => Sfar s0 R x) ∂μ ≤
          ENNReal.ofReal ((1 + lepingleConst r) * (DL : ℝ) * BL *
            Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ))))) := by
    intro s0 hs0
    have hs0_1 : 1 ≤ s0 := le_trans hNL1 hs0
    let Pres : ℕ → ℕ → X → ℂ := fun b R x =>
      ∑ s ∈ (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b), Y s x
    have hSfar_eq_sum : ∀ R : ℕ, ∀ x : X, Sfar s0 R x = ∑ b ∈ Finset.range DL, Pres b R x := by
      intro R x
      dsimp [Sfar, Pres]
      have hbi : Finset.Icc s0 R =
          (Finset.range DL).biUnion (fun b => (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b)) := by
        ext s
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hs => ⟨(s - s0) % DL, Nat.mod_lt _ hDL_pos, hs, rfl⟩,
          fun ⟨_, _, hs, _⟩ => hs⟩
      have hdisj : ((Finset.range DL : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun b => (Finset.Icc s0 R).filter (fun s => (s - s0) % DL = b)) := by
        intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_filter] at hs1 hs2
        omega
      conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
    have hPres_asm : ∀ b R : ℕ, AEStronglyMeasurable (Pres b R) μ := by
      intro b R
      dsimp [Pres]
      have hall : ∀ T : Finset ℕ, AEStronglyMeasurable (fun x => ∑ s ∈ T, Y s x) μ := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact stronglyMeasurable_zero.aestronglyMeasurable
        | insert s T hs ih =>
            have hadd := (hY_mem_top s).aestronglyMeasurable.add ih
            have hfn : (Y s + fun x => ∑ m ∈ T, Y m x) = (fun x => ∑ m ∈ insert s T, Y m x) := by
              ext x; simp [Finset.sum_insert hs]
            rwa [← hfn]
      exact hall _
    have hres_each : ∀ b < DL, ∀ R_max : ℕ,
        ((∫⁻ x, (⨆ R : Fin (R_max + 1), ‖Pres b R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ))))) ∧
        (∀ r : ℝ, 2 < r →
          ∫⁻ x, rVariationFin r R_max (fun R => Pres b R x) ∂μ ≤
            ENNReal.ofReal ((1 + lepingleConst r) * BL *
              Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ))))) := by
      intro b hb R_max
      have hma := residue_martingale_and_azuma F q L hs0 hb (hc_nz jstar) Y
        (fun s hs => (hY_peel s (hs0.trans hs)).1)
        (fun s hs => (hY_peel s (hs0.trans hs)).2.1)
        (fun s hs => (hY_peel s (hs0.trans hs)).2.2) R_max
      have hsum_sq : (∑ s ∈ (Finset.Icc s0 R_max).filter (fun s => (s - s0) % DL = b),
          ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
        have h1 : ∑ s ∈ (Finset.Icc s0 R_max).filter (fun s => (s - s0) % DL = b),
            ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ ≤
            ENNReal.ofReal (BL ^ 2 * (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
          refine (Finset.sum_le_sum fun s hs =>
            (hY_L2 s (hs0_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1)).2).trans ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : ∀ s : ℕ, (BL / (s : ℝ)) ^ 2 = BL ^ 2 * (1 / (s : ℝ)) ^ 2 :=
            fun s => by ring
          simp_rw [hrew, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (residue_inv_sq_sum_le hs0_1 hDL_pos) (sq_nonneg BL)
        refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
        have harg_nn : 0 ≤ BL ^ 2 * (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ))) := by
          positivity
        rw [ENNReal.ofReal_rpow_of_nonneg harg_nn (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (sq_nonneg BL), Real.sqrt_sq hBL_nn]
      refine ⟨hma.1.trans ?_, fun r hr => (hma.2.1 r hr).trans ?_⟩
      · calc (4 : ℝ≥0∞) * (∑ s ∈ (Finset.Icc s0 R_max).filter (fun s => (s - s0) % DL = b),
                ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ ENNReal.ofReal 4 *
                ENNReal.ofReal (BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
              rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
              exact mul_le_mul_right hsum_sq _
          _ = ENNReal.ofReal (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
      · have hlep_nn : 0 ≤ 1 + lepingleConst r := by
          unfold lepingleConst
          have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
          have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
            div_nonneg (by positivity) (by linarith)
          linarith
        calc ENNReal.ofReal (1 + lepingleConst r) *
              (∑ s ∈ (Finset.Icc s0 R_max).filter (fun s => (s - s0) % DL = b),
                ∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
            ≤ ENNReal.ofReal (1 + lepingleConst r) *
                ENNReal.ofReal (BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) :=
              mul_le_mul_right hsum_sq _
          _ = ENNReal.ofReal ((1 + lepingleConst r) * BL *
                Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
              rw [← ENNReal.ofReal_mul hlep_nn]
              congr 1; ring
    refine ⟨fun R_max => ?_, fun r hr R_max => ?_⟩
    · let maxB : ℕ → X → ℝ≥0∞ := fun b x => ⨆ R : Fin (R_max + 1), ‖Pres b R.1 x‖ₑ
      have hmaxB_aem : ∀ b : ℕ, AEMeasurable (maxB b) μ :=
        fun b => AEMeasurable.iSup fun R => (hPres_asm b R.1).aemeasurable.eNorm
      have hind : ∀ m ≤ DL,
          (∫⁻ x, (∑ b ∈ Finset.range m, maxB b x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
            (m : ℝ≥0∞) * ENNReal.ofReal
              (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
        intro m
        induction m with
        | zero =>
            intro _; simp
        | succ m ih =>
            intro hm
            have hsum_aem : AEMeasurable (fun x => ∑ b ∈ Finset.range m, maxB b x) μ :=
              Finset.aemeasurable_fun_sum (Finset.range m) (fun b _ => hmaxB_aem b)
            have hsplit : ∀ x : X, ∑ b ∈ Finset.range (m + 1), maxB b x =
                (∑ b ∈ Finset.range m, maxB b x) + maxB m x :=
              fun x => Finset.sum_range_succ _ m
            simp_rw [hsplit]
            refine (ENNReal.lintegral_Lp_add_le hsum_aem (hmaxB_aem m) one_le_two).trans ?_
            have h1 := ih (Nat.le_of_succ_le hm)
            have h2 := (hres_each m hm R_max).1
            calc (∫⁻ x, (∑ b ∈ Finset.range m, maxB b x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) +
                  (∫⁻ x, maxB m x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
                ≤ (m : ℝ≥0∞) * ENNReal.ofReal
                    (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) +
                  1 * ENNReal.ofReal
                    (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
                  rw [one_mul]; exact add_le_add h1 h2
              _ = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal
                    (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
                  push_cast; rw [← add_mul]
      have hpt : ∀ x : X, (⨆ R : Fin (R_max + 1), ‖Sfar s0 R.1 x‖ₑ) ≤
          ∑ b ∈ Finset.range DL, maxB b x := by
        intro x
        refine iSup_le fun R => ?_
        rw [hSfar_eq_sum R.1 x]
        exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => le_iSup_of_le R le_rfl)
      calc (∫⁻ x, (⨆ R : Fin (R_max + 1), ‖Sfar s0 R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2)
          ≤ (∫⁻ x, (∑ b ∈ Finset.range DL, maxB b x) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) zero_le_two)
              (by norm_num)
        _ ≤ (DL : ℝ≥0∞) * ENNReal.ofReal
              (4 * BL * Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) :=
            hind DL le_rfl
        _ = ENNReal.ofReal (4 * (DL : ℝ) * BL *
              Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
            rw [show (DL : ℝ≥0∞) = ENNReal.ofReal (DL : ℝ) by exact (ENNReal.ofReal_natCast DL).symm,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg DL)]
            congr 1; ring
    · have hr1 : 1 ≤ r := by linarith
      have hpt : ∀ x : X, rVariationFin r R_max (fun R => Sfar s0 R x) ≤
          ∑ b ∈ Finset.range DL, rVariationFin r R_max (fun R => Pres b R x) := by
        intro x
        simp_rw [hSfar_eq_sum _ x]
        exact rVariationFin_finset_sum_le (Finset.range DL) hr1 R_max (fun b R => Pres b R x)
      have haem_b : ∀ b ∈ Finset.range DL,
          AEMeasurable (fun x => rVariationFin r R_max (fun R => Pres b R x)) μ :=
        fun b _ => aemeasurable_rVariationFin r R_max (fun m _ => (hPres_asm b m).aemeasurable)
      calc ∫⁻ x, rVariationFin r R_max (fun R => Sfar s0 R x) ∂μ
          ≤ ∫⁻ x, (∑ b ∈ Finset.range DL, rVariationFin r R_max (fun R => Pres b R x)) ∂μ :=
            lintegral_mono hpt
        _ = ∑ b ∈ Finset.range DL, ∫⁻ x, rVariationFin r R_max (fun R => Pres b R x) ∂μ :=
            lintegral_finsetSum' (Finset.range DL) haem_b
        _ ≤ ∑ _b ∈ Finset.range DL, ENNReal.ofReal ((1 + lepingleConst r) * BL *
              Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) :=
            Finset.sum_le_sum fun b hb => (hres_each b (Finset.mem_range.mp hb) R_max).2 r hr
        _ = ENNReal.ofReal ((1 + lepingleConst r) * (DL : ℝ) * BL *
              Real.sqrt (1 / ((s0 : ℝ) ^ 2) + 1 / ((s0 : ℝ) * (DL : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              show (DL : ℝ≥0∞) = ENNReal.ofReal (DL : ℝ) by exact (ENNReal.ofReal_natCast DL).symm,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg DL)]
            congr 1; ring
  -- Specialize at `s0 = NL`: note `Real.sqrt (1/NL^2 + 1/(NL*DL)) ≤ 2 / DL`
  have hsqrt_NL : (DL : ℝ) * Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ))) ≤ 2 := by
    have hDL_r : (0 : ℝ) < (DL : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNL_r : (DL : ℝ) ≤ (NL : ℝ) := by exact_mod_cast hDL_le_NL
    have h1 : 1 / ((NL : ℝ) ^ 2) ≤ 1 / ((DL : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (sq_pos_of_pos hDL_r) (pow_le_pow_left₀ hDL_r.le hNL_r 2)
    have h2 : 1 / ((NL : ℝ) * (DL : ℝ)) ≤ 1 / ((DL : ℝ) ^ 2) := by
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hDL_r hDL_r)
        (mul_le_mul_of_nonneg_right hNL_r hDL_r.le)
    have hsum_le : 1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)) ≤ (2 / (DL : ℝ)) ^ 2 := by
      have h4 : (2 / (DL : ℝ)) ^ 2 = 4 * (1 / ((DL : ℝ) ^ 2)) := by ring
      rw [h4]
      have hpos : (0 : ℝ) ≤ 1 / ((DL : ℝ) ^ 2) := by positivity
      linarith
    calc (DL : ℝ) * Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)))
        ≤ (DL : ℝ) * Real.sqrt ((2 / (DL : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) hDL_r.le
      _ = (DL : ℝ) * (2 / (DL : ℝ)) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = 2 := mul_div_cancel₀ 2 hDL_r.ne'
  -- Near-range L2 and L1 bounds
  let Inear : Finset ℕ := Finset.Icc (1 : ℕ) (NL - 1)
  have hharm_NL : ∑ s ∈ Inear, (1 / (s : ℝ)) ≤ 2 * ((L : ℝ) + 1) := by
    dsimp [Inear]
    have hNL_eq : NL = 2 ^ (L + 2) := by dsimp [NL]; rw [pow_add]; ring
    rw [hNL_eq]
    calc ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (L + 2) - 1), (1 / (s : ℝ))
        ≤ ((L + 2 : ℕ) : ℝ) := harmonic_dyadic_le (L + 2)
      _ ≤ 2 * ((L : ℝ) + 1) := by push_cast; linarith
  have hSnear_asm : ∀ R : ℕ, AEStronglyMeasurable (Snear R) μ := by
    intro R
    dsimp [Snear]
    have hall : ∀ T : Finset ℕ, AEStronglyMeasurable (fun x => ∑ s ∈ T, Y s x) μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact stronglyMeasurable_zero.aestronglyMeasurable
      | insert s T hs ih =>
          have hadd := (hY_mem_top s).aestronglyMeasurable.add ih
          have hfn : (Y s + fun x => ∑ m ∈ T, Y m x) = (fun x => ∑ m ∈ insert s T, Y m x) := by
            ext x; simp [Finset.sum_insert hs]
          rwa [← hfn]
    exact hall _
  have hSfar_asm : ∀ s0 R : ℕ, AEStronglyMeasurable (Sfar s0 R) μ := by
    intro s0 R
    dsimp [Sfar]
    have hall : ∀ T : Finset ℕ, AEStronglyMeasurable (fun x => ∑ s ∈ T, Y s x) μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact stronglyMeasurable_zero.aestronglyMeasurable
      | insert s T hs ih =>
          have hadd := (hY_mem_top s).aestronglyMeasurable.add ih
          have hfn : (Y s + fun x => ∑ m ∈ T, Y m x) = (fun x => ∑ m ∈ insert s T, Y m x) := by
            ext x; simp [Finset.sum_insert hs]
          rwa [← hfn]
    exact hall _
  have hl2_Snear : l2Sup μ Snear ≤ ENNReal.ofReal (2 * ((L : ℝ) + 1) * BL) := by
    let Unear : X → ℝ≥0∞ := fun x => ∑ s ∈ Inear, ‖Y s x‖ₑ
    have hpt : ∀ x : X, supNorm Snear x ≤ Unear x := by
      intro x
      unfold supNorm
      refine iSup_le fun R => ?_
      dsimp [Snear, Unear, Inear]
      exact (eNorm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (min_le_right _ _)))
    have hUnear_l2 : (∫⁻ x, Unear x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ∑ s ∈ Inear, (∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
      have hall : ∀ T : Finset ℕ,
          (∫⁻ x, (∑ s ∈ T, ‖Y s x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
            ∑ s ∈ T, (∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert s T hs ih =>
            have h1 : AEMeasurable (fun x => ‖Y s x‖ₑ) μ := (hY_mem_top s).aemeasurable.eNorm
            have h2 : AEMeasurable (fun x => ∑ m ∈ T, ‖Y m x‖ₑ) μ :=
              Finset.aemeasurable_fun_sum T (fun m _ => (hY_mem_top m).aemeasurable.eNorm)
            have hrew : ∀ x : X, ∑ m ∈ insert s T, ‖Y m x‖ₑ =
                ‖Y s x‖ₑ + ∑ m ∈ T, ‖Y m x‖ₑ := fun x => Finset.sum_insert hs
            simp_rw [hrew, Finset.sum_insert hs]
            exact (ENNReal.lintegral_Lp_add_le h1 h2 one_le_two).trans (add_le_add le_rfl ih)
      exact hall Inear
    calc l2Sup μ Snear
        ≤ (∫⁻ x, Unear x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) zero_le_two)
            (by norm_num)
      _ ≤ ∑ s ∈ Inear, (∫⁻ x, ‖Y s x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := hUnear_l2
      _ ≤ ∑ s ∈ Inear, ENNReal.ofReal (BL / (s : ℝ)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hl_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) two_ne_zero
            ENNReal.ofNat_ne_top (hY_mem_top s).aestronglyMeasurable
          simp only [ENNReal.toReal_ofNat, one_div] at hl_eq
          have h1 := (hY_L2 s (Finset.mem_Icc.mp hs).1).1
          rwa [hl_eq, ← one_div] at h1
      _ = ENNReal.ofReal (BL * ∑ s ∈ Inear, (1 / (s : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => div_nonneg hBL_nn (Nat.cast_nonneg s))]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ENNReal.ofReal (2 * ((L : ℝ) + 1) * BL) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc BL * ∑ s ∈ Inear, (1 / (s : ℝ))
              ≤ BL * (2 * ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left hharm_NL hBL_nn
            _ = 2 * ((L : ℝ) + 1) * BL := by ring
  have hl2_Sfar : l2Sup μ (Sfar NL) ≤ ENNReal.ofReal (8 * BL) := by
    let maxFar : ℕ → X → ℝ≥0∞ := fun N x => ⨆ R : Fin (N + 1), ‖Sfar NL R.1 x‖ₑ
    let g_fin : ℕ → X → ℝ≥0∞ := fun N x => maxFar N x ^ (2 : ℝ)
    have hg_mono : Monotone g_fin := by
      intro N1 N2 hN x
      refine ENNReal.rpow_le_rpow (iSup_le fun R => ?_) zero_le_two
      exact le_iSup_of_le ⟨R.1, lt_of_lt_of_le R.2 (Nat.add_le_add_right hN 1)⟩ le_rfl
    have hmaxFar_aem : ∀ N : ℕ, AEMeasurable (maxFar N) μ :=
      fun N => AEMeasurable.iSup (fun R : Fin (N + 1) => (hSfar_asm NL R.1).aemeasurable.eNorm)
    have hg_aem : ∀ N : ℕ, AEMeasurable (g_fin N) μ :=
      fun N => (hmaxFar_aem N).pow_const 2
    have hsup_eq : ∀ x : X, supNorm (Sfar NL) x ^ (2 : ℝ) ≤ ⨆ N : ℕ, g_fin N x := by
      intro x
      have h1 : supNorm (Sfar NL) x ≤ ⨆ N : ℕ, ⨆ R : Fin (N + 1), ‖Sfar NL R.1 x‖ₑ := by
        unfold supNorm
        refine iSup_le fun R => le_iSup_of_le R.1 (le_iSup_of_le ⟨R.1, Nat.lt_succ_self R.1⟩ le_rfl)
      refine (ENNReal.rpow_le_rpow h1 zero_le_two).trans ?_
      have hcont : Continuous (fun u : ℝ≥0∞ => u ^ (2 : ℝ)) :=
        ENNReal.continuous_rpow_const (y := (2 : ℝ))
      -- `u ↦ u ^ 2` is monotone, and for nonempty directed sup, `(⨆ N, a N)^2 ≤ ⨆ N, (a N)^2`
      let a : ℕ → ℝ≥0∞ := fun N => ⨆ R : Fin (N + 1), ‖Sfar NL R.1 x‖ₑ
      have ha_mono : Monotone a := by
        intro N1 N2 hN
        exact iSup_le fun R => le_iSup_of_le ⟨R.1, lt_of_lt_of_le R.2 (Nat.add_le_add_right hN 1)⟩ le_rfl
      have ht : Tendsto a atTop (𝓝 (⨆ N : ℕ, a N)) := tendsto_atTop_iSup ha_mono
      have ht2 : Tendsto (fun N => (a N) ^ (2 : ℝ)) atTop (𝓝 ((⨆ N : ℕ, a N) ^ (2 : ℝ))) :=
        (hcont.tendsto _).comp ht
      exact le_of_tendsto' ht2 fun N => le_iSup_of_le N le_rfl
    have hN_bd : ∀ N : ℕ, ∫⁻ x, g_fin N x ∂μ ≤ ENNReal.ofReal (8 * BL) ^ (2 : ℝ) := by
      intro N
      have h1 := (hSfar_bounds NL le_rfl).1 N
      have h2 : ENNReal.ofReal (4 * (DL : ℝ) * BL *
          Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)))) ≤
          ENNReal.ofReal (8 * BL) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 4 * (DL : ℝ) * BL * Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)))
            = 4 * BL * ((DL : ℝ) * Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)))) := by
              ring
          _ ≤ 4 * BL * 2 := mul_le_mul_of_nonneg_left hsqrt_NL (mul_nonneg (by norm_num) hBL_nn)
          _ = 8 * BL := by ring
      have h3 := ENNReal.rpow_le_rpow (h1.trans h2) zero_le_two
      rwa [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one] at h3
    unfold l2Sup
    have hint : ∫⁻ x, supNorm (Sfar NL) x ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (8 * BL) ^ (2 : ℝ) := by
      refine (lintegral_mono hsup_eq).trans ?_
      rw [lintegral_iSup' hg_aem (Filter.Eventually.of_forall fun x _ _ h => hg_mono h x)]
      exact iSup_le hN_bd
    have hrpow := ENNReal.rpow_le_rpow hint (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one]
      at hrpow
  have hl2_SR : l2Sup μ SR ≤ ENNReal.ofReal (10 * ((L : ℝ) + 1) * BL) := by
    have hsplit_fn : SR = fun R x => Snear R x + Sfar NL R x := by
      ext R x; exact hSR_split R x
    rw [hsplit_fn]
    refine (l2Sup_add_le (fun R _ => hSnear_asm R) (fun R _ => hSfar_asm NL R)).trans ?_
    refine (add_le_add hl2_Snear hl2_Sfar).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hBL_nn) (mul_nonneg (by norm_num) hBL_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  -- Variation bound on `SR`
  have hvar_SR : ∀ r : ℝ, 2 < r →
      ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => SR R x)) ∂μ ≤
        ENNReal.ofReal ((2 * ((L : ℝ) + 1) + 2 * (1 + lepingleConst r)) * BL) := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith
    have hmono_N : Monotone (fun N x => rVariationFin r N (fun R => SR R x)) :=
      fun N1 N2 hN x => rVariationFin_mono_N r hN (fun R => SR R x)
    have haem_N : ∀ N : ℕ, AEMeasurable (fun x => rVariationFin r N (fun R => SR R x)) μ :=
      fun N => aemeasurable_rVariationFin r N (fun m _ => (hSR_mem_top m).aemeasurable)
    rw [lintegral_iSup' haem_N (Filter.Eventually.of_forall fun x _ _ h => hmono_N h x)]
    refine iSup_le fun N => ?_
    have hpt : ∀ x : X, rVariationFin r N (fun R => SR R x) ≤
        (∑ s ∈ Inear, ‖Y s x‖ₑ) +
          rVariationFin r N (fun R => Sfar NL R x) := by
      intro x
      simp_rw [hSR_split _ x]
      refine (rVariationFin_add_le hr1 N (fun R => Snear R x) (fun R => Sfar NL R x)).trans ?_
      exact add_le_add (rVariationFin_near_le_sum_norm hr1 N (NL - 1) (fun s => Y s x)) le_rfl
    have hnear_aem : AEMeasurable (fun x => ∑ s ∈ Inear, ‖Y s x‖ₑ) μ :=
      Finset.aemeasurable_fun_sum Inear (fun s _ => (hY_mem_top s).aemeasurable.eNorm)
    have hnear_int : ∫⁻ x, (∑ s ∈ Inear, ‖Y s x‖ₑ) ∂μ ≤
        ENNReal.ofReal (2 * ((L : ℝ) + 1) * BL) := by
      rw [lintegral_finsetSum' Inear (fun s _ => (hY_mem_top s).aemeasurable.eNorm)]
      calc ∑ s ∈ Inear, ∫⁻ x, ‖Y s x‖ₑ ∂μ
          ≤ ∑ s ∈ Inear, ENNReal.ofReal (BL / (s : ℝ)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [← eLpNorm_one_eq_lintegral_eNorm (hY_mem_top s).aestronglyMeasurable]
            exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans
              (hY_L2 s (Finset.mem_Icc.mp hs).1).1
        _ = ENNReal.ofReal (BL * ∑ s ∈ Inear, (1 / (s : ℝ))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => div_nonneg hBL_nn (Nat.cast_nonneg s))]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ENNReal.ofReal (2 * ((L : ℝ) + 1) * BL) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc BL * ∑ s ∈ Inear, (1 / (s : ℝ))
                ≤ BL * (2 * ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left hharm_NL hBL_nn
              _ = 2 * ((L : ℝ) + 1) * BL := by ring
    have hfar_int : ∫⁻ x, rVariationFin r N (fun R => Sfar NL R x) ∂μ ≤
        ENNReal.ofReal (2 * (1 + lepingleConst r) * BL) := by
      refine ((hSfar_bounds NL le_rfl).2 r hr N).trans ?_
      have hlep_nn : 0 ≤ 1 + lepingleConst r := by
        unfold lepingleConst
        have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
        have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
          div_nonneg (by positivity) (by linarith)
        linarith
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 + lepingleConst r) * (DL : ℝ) * BL *
            Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)))
          = (1 + lepingleConst r) * BL *
              ((DL : ℝ) * Real.sqrt (1 / ((NL : ℝ) ^ 2) + 1 / ((NL : ℝ) * (DL : ℝ)))) := by ring
        _ ≤ (1 + lepingleConst r) * BL * 2 :=
            mul_le_mul_of_nonneg_left hsqrt_NL (mul_nonneg hlep_nn hBL_nn)
        _ = 2 * (1 + lepingleConst r) * BL := by ring
    calc ∫⁻ x, rVariationFin r N (fun R => SR R x) ∂μ
        ≤ ∫⁻ x, ((∑ s ∈ Inear, ‖Y s x‖ₑ) +
            rVariationFin r N (fun R => Sfar NL R x)) ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, (∑ s ∈ Inear, ‖Y s x‖ₑ) ∂μ) +
            ∫⁻ x, rVariationFin r N (fun R => Sfar NL R x) ∂μ :=
          lintegral_add_left' hnear_aem _
      _ ≤ ENNReal.ofReal (2 * ((L : ℝ) + 1) * BL) +
            ENNReal.ofReal (2 * (1 + lepingleConst r) * BL) := add_le_add hnear_int hfar_int
      _ = ENNReal.ofReal ((2 * ((L : ℝ) + 1) + 2 * (1 + lepingleConst r)) * BL) := by
          have hlep_nn : 0 ≤ 1 + lepingleConst r := by
            unfold lepingleConst
            have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
            have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
              div_nonneg (by positivity) (by linarith)
            linarith
          rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hBL_nn)
            (mul_nonneg (mul_nonneg zero_le_two hlep_nn) hBL_nn)]
          congr 1; ring
  -- Pointwise μ-a.e. convergence of `SR R x` via tail maximal bound at `sm0 m := max NL (4^m)`
  have hae_SR_lim : ∃ g_lim : X → ℂ, ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => SR R x) atTop (𝓝 (g_lim x)) := by
    let sm0 : ℕ → ℕ := fun m => max NL (4 ^ m)
    let Tm : ℕ → X → ℝ≥0∞ := fun m x => ⨆ R : ℕ, ‖Sfar (sm0 m) R x‖ₑ
    have hTm_aem : ∀ m : ℕ, AEMeasurable (Tm m) μ :=
      fun m => AEMeasurable.iSup fun R => (hSfar_asm (sm0 m) R).aemeasurable.eNorm
    have hTm_sq_int : ∀ m : ℕ,
        ∫⁻ x, Tm m x ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal ((8 * (DL : ℝ) * BL) ^ 2 * ((1 / 4 : ℝ) ^ m)) := by
      intro m
      let maxFar : ℕ → X → ℝ≥0∞ := fun N x => ⨆ R : Fin (N + 1), ‖Sfar (sm0 m) R.1 x‖ₑ
      let g_fin : ℕ → X → ℝ≥0∞ := fun N x => maxFar N x ^ (2 : ℝ)
      have hg_mono : Monotone g_fin := by
        intro N1 N2 hN x
        refine ENNReal.rpow_le_rpow (iSup_le fun R => ?_) zero_le_two
        exact le_iSup_of_le ⟨R.1, lt_of_lt_of_le R.2 (Nat.add_le_add_right hN 1)⟩ le_rfl
      have hmaxFar_aem : ∀ N : ℕ, AEMeasurable (maxFar N) μ :=
        fun N => AEMeasurable.iSup (fun R : Fin (N + 1) => (hSfar_asm (sm0 m) R.1).aemeasurable.eNorm)
      have hg_aem : ∀ N : ℕ, AEMeasurable (g_fin N) μ :=
        fun N => (hmaxFar_aem N).pow_const 2
      have hsup_le : ∀ x : X, Tm m x ^ (2 : ℝ) ≤ ⨆ N : ℕ, g_fin N x := by
        intro x
        let a : ℕ → ℝ≥0∞ := fun N => ⨆ R : Fin (N + 1), ‖Sfar (sm0 m) R.1 x‖ₑ
        have h1 : Tm m x ≤ ⨆ N : ℕ, a N :=
          iSup_le fun R => le_iSup_of_le R (le_iSup_of_le ⟨R, Nat.lt_succ_self R⟩ le_rfl)
        refine (ENNReal.rpow_le_rpow h1 zero_le_two).trans ?_
        have ha_mono : Monotone a := fun N1 N2 hN =>
          iSup_le fun R => le_iSup_of_le ⟨R.1, lt_of_lt_of_le R.2 (Nat.add_le_add_right hN 1)⟩ le_rfl
        have ht2 : Tendsto (fun N => (a N) ^ (2 : ℝ)) atTop (𝓝 ((⨆ N : ℕ, a N) ^ (2 : ℝ))) :=
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp (tendsto_atTop_iSup ha_mono)
        exact le_of_tendsto' ht2 fun N => le_iSup_of_le N le_rfl
      refine (lintegral_mono hsup_le).trans ?_
      rw [lintegral_iSup' hg_aem (Filter.Eventually.of_forall fun x _ _ h => hg_mono h x)]
      refine iSup_le fun N => ?_
      have h1 := (hSfar_bounds (sm0 m) (le_max_left _ _)).1 N
      have hsm_ge : ((4 ^ m : ℕ) : ℝ) ≤ (sm0 m : ℝ) := by
        exact_mod_cast le_max_right NL (4 ^ m)
      have hsm_pos : (0 : ℝ) < (sm0 m : ℝ) := lt_of_lt_of_le (by positivity) hsm_ge
      have hDL_r : (1 : ℝ) ≤ (DL : ℝ) := by exact_mod_cast hDL_pos
      have hsm_1 : (1 : ℝ) ≤ (sm0 m : ℝ) := by
        have : 1 ≤ sm0 m := le_trans hNL1 (le_max_left _ _)
        exact_mod_cast this
      have hinv_le : 1 / ((sm0 m : ℝ) ^ 2) + 1 / ((sm0 m : ℝ) * (DL : ℝ)) ≤
          4 * ((1 / 4 : ℝ) ^ m) := by
        have ha : 1 / ((sm0 m : ℝ) ^ 2) ≤ 1 / (sm0 m : ℝ) :=
          one_div_le_one_div_of_le hsm_pos (by nlinarith)
        have hb : 1 / ((sm0 m : ℝ) * (DL : ℝ)) ≤ 1 / (sm0 m : ℝ) :=
          one_div_le_one_div_of_le hsm_pos (by nlinarith)
        have hc : 1 / (sm0 m : ℝ) ≤ (1 / 4 : ℝ) ^ m := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (by simpa using hsm_ge)
        have hpow_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
        linarith
      have hsqrt_le : Real.sqrt (1 / ((sm0 m : ℝ) ^ 2) + 1 / ((sm0 m : ℝ) * (DL : ℝ))) ≤
          2 * Real.sqrt ((1 / 4 : ℝ) ^ m) := by
        calc Real.sqrt (1 / ((sm0 m : ℝ) ^ 2) + 1 / ((sm0 m : ℝ) * (DL : ℝ)))
            ≤ Real.sqrt (4 * ((1 / 4 : ℝ) ^ m)) := Real.sqrt_le_sqrt hinv_le
          _ = 2 * Real.sqrt ((1 / 4 : ℝ) ^ m) := by
              rw [Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      have h2 : ENNReal.ofReal (4 * (DL : ℝ) * BL *
          Real.sqrt (1 / ((sm0 m : ℝ) ^ 2) + 1 / ((sm0 m : ℝ) * (DL : ℝ)))) ≤
          ENNReal.ofReal (8 * (DL : ℝ) * BL * Real.sqrt ((1 / 4 : ℝ) ^ m)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 4 * (DL : ℝ) * BL * Real.sqrt (1 / ((sm0 m : ℝ) ^ 2) + 1 / ((sm0 m : ℝ) * (DL : ℝ)))
            ≤ 4 * (DL : ℝ) * BL * (2 * Real.sqrt ((1 / 4 : ℝ) ^ m)) :=
              mul_le_mul_of_nonneg_left hsqrt_le
                (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg DL)) hBL_nn)
          _ = 8 * (DL : ℝ) * BL * Real.sqrt ((1 / 4 : ℝ) ^ m) := by ring
      have h3 := ENNReal.rpow_le_rpow (h1.trans h2) zero_le_two
      have h8_nn : 0 ≤ 8 * (DL : ℝ) * BL * Real.sqrt ((1 / 4 : ℝ) ^ m) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg DL)) hBL_nn)
          (Real.sqrt_nonneg _)
      rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg h8_nn zero_le_two] at h3
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show (8 * (DL : ℝ) * BL * Real.sqrt ((1 / 4 : ℝ) ^ m)) ^ (2 : ℝ) =
        (8 * (DL : ℝ) * BL * Real.sqrt ((1 / 4 : ℝ) ^ m)) ^ 2 by norm_cast,
        mul_pow, Real.sq_sqrt (by positivity)]
    have htsum_lt : ∫⁻ x, (∑' m : ℕ, Tm m x ^ (2 : ℝ)) ∂μ < ⊤ := by
      rw [lintegral_tsum (fun m => (hTm_aem m).pow_const 2)]
      have hgeom : Summable (fun m : ℕ => (8 * (DL : ℝ) * BL) ^ 2 * ((1 / 4 : ℝ) ^ m)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc ∑' m : ℕ, ∫⁻ x, Tm m x ^ (2 : ℝ) ∂μ
          ≤ ∑' m : ℕ, ENNReal.ofReal ((8 * (DL : ℝ) * BL) ^ 2 * ((1 / 4 : ℝ) ^ m)) :=
            tsum_le_tsum hTm_sq_int
        _ = ENNReal.ofReal (∑' m : ℕ, (8 * (DL : ℝ) * BL) ^ 2 * ((1 / 4 : ℝ) ^ m)) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun _ => mul_nonneg (sq_nonneg _) (by positivity)) hgeom).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂μ, ∑' m : ℕ, Tm m x ^ (2 : ℝ) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum (fun m => (hTm_aem m).pow_const 2)) htsum_lt.ne
    refine ⟨fun x => limUnder atTop (fun R : ℕ => SR R x), ?_⟩
    filter_upwards [hae_fin] with x hx
    have hcauchy : CauchySeq (fun R : ℕ => SR R x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hne_top : ∀ m : ℕ, Tm m x ^ (2 : ℝ) ≠ ⊤ :=
        fun m => ne_of_lt (lt_of_le_of_lt (le_tsum (fun n => Tm n x ^ (2 : ℝ)) m) hx)
      have hTm_ne : ∀ m : ℕ, Tm m x ≠ ⊤ := by
        intro m htop
        apply hne_top m
        simp [htop]
      have hsum_real : Summable (fun m : ℕ => (Tm m x ^ (2 : ℝ)).toReal) :=
        ENNReal.summable_toReal hx.ne
      have hzero : Tendsto (fun m : ℕ => (Tm m x ^ (2 : ℝ)).toReal) atTop (𝓝 0) :=
        hsum_real.tendsto_atTop_zero
      obtain ⟨m0, hm0⟩ := (Metric.tendsto_atTop.mp hzero) ((ε / 3) ^ 2) (by positivity)
      have hTm0_lt : (Tm m0 x).toReal < ε / 3 := by
        have h1 := hm0 m0 le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
          ← ENNReal.toReal_rpow, show ((Tm m0 x).toReal : ℝ) ^ (2 : ℝ) = ((Tm m0 x).toReal) ^ 2 by norm_cast] at h1
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
      refine ⟨sm0 m0, fun R1 hR1 R2 hR2 => ?_⟩
      have hdiff_eq : ∀ R ≥ sm0 m0, SR R x = SR (sm0 m0 - 1) x + Sfar (sm0 m0) R x := by
        intro R hR
        dsimp [SR, Sfar]
        have hsm1 : 1 ≤ sm0 m0 := le_trans hNL1 (le_max_left _ _)
        have hunion : Finset.Icc 1 R = Finset.Icc 1 (sm0 m0 - 1) ∪ Finset.Icc (sm0 m0) R := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (sm0 m0 - 1)) (Finset.Icc (sm0 m0) R) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2; simp only [Finset.mem_Icc] at hs1 hs2; omega
        rw [hunion, Finset.sum_union hdisj]
      rw [dist_eq_norm, hdiff_eq R1 hR1, hdiff_eq R2 hR2, add_sub_add_left_eq_sub]
      have hb1 : ‖Sfar (sm0 m0) R1 x‖ ≤ (Tm m0 x).toReal := by
        have : ‖Sfar (sm0 m0) R1 x‖ₑ ≤ Tm m0 x := le_iSup_of_le R1 le_rfl
        simpa using ENNReal.toReal_mono (hTm_ne m0) this
      have hb2 : ‖Sfar (sm0 m0) R2 x‖ ≤ (Tm m0 x).toReal := by
        have : ‖Sfar (sm0 m0) R2 x‖ₑ ≤ Tm m0 x := le_iSup_of_le R2 le_rfl
        simpa using ENNReal.toReal_mono (hTm_ne m0) this
      have htri := norm_sub_le (Sfar (sm0 m0) R1 x) (Sfar (sm0 m0) R2 x)
      linarith
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
    rwa [hl.limUnder_eq]
  exact ⟨hBL_nn, hSR_mem_top, hl2_SR, hvar_SR, hae_SR_lim⟩

private lemma aemeasurable_rVariation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : ℝ) {a : ℕ → X → ℂ} (ha : ∀ R : ℕ, 1 ≤ R → AEMeasurable (a R) μ) :
    AEMeasurable (fun x => rVariation r (fun R => a R x)) μ := by
  let Idx := Σ (J : ℕ), (Fin (J + 1) → ℕ)
  have heq : (fun x => rVariation r (fun R => a R x)) =
      fun x => ⨆ c : Idx,
        if 1 ≤ c.1 ∧ 1 ≤ c.2 0 ∧ StrictMono c.2 then
          (∑ j : Fin c.1, ‖a (c.2 j.succ) x - a (c.2 j.castSucc) x‖ₑ ^ r) ^ (1 / r)
        else 0 := by
    ext x
    apply le_antisymm
    · unfold rVariation
      refine iSup_le fun J => iSup_le fun hJ => iSup_le fun R => iSup_le fun hR0 =>
        iSup_le fun hR => ?_
      let c : Idx := ⟨J, R⟩
      refine le_iSup_of_le c ?_
      have hcond : 1 ≤ c.1 ∧ 1 ≤ c.2 0 ∧ StrictMono c.2 := ⟨hJ, hR0, hR⟩
      rw [if_pos hcond]
    · refine iSup_le fun c => ?_
      split_ifs with hc
      · unfold rVariation
        exact le_iSup_of_le c.1 (le_iSup_of_le hc.1 (le_iSup_of_le c.2
          (le_iSup_of_le hc.2.1 (le_iSup_of_le hc.2.2 le_rfl))))
      · exact zero_le
  rw [heq]
  refine AEMeasurable.iSup fun c => ?_
  by_cases hc : 1 ≤ c.1 ∧ 1 ≤ c.2 0 ∧ StrictMono c.2
  · have hfn : (fun x =>
        if 1 ≤ c.1 ∧ 1 ≤ c.2 0 ∧ StrictMono c.2 then
          (∑ j : Fin c.1, ‖a (c.2 j.succ) x - a (c.2 j.castSucc) x‖ₑ ^ r) ^ (1 / r)
        else 0) =
        fun x => (∑ j : Fin c.1, ‖a (c.2 j.succ) x - a (c.2 j.castSucc) x‖ₑ ^ r) ^ (1 / r) := by
      ext x; simp [hc]
    rw [hfn]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun j _ => ?_).pow_const (1 / r)
    have h1 : 1 ≤ c.2 j.succ := hc.2.1.trans (hc.2.2.monotone (Fin.zero_le _))
    have h2 : 1 ≤ c.2 j.castSucc := hc.2.1.trans (hc.2.2.monotone (Fin.zero_le _))
    exact (((ha _ h1).sub (ha _ h2)).eNorm).pow_const r
  · have hfn : (fun x =>
        if 1 ≤ c.1 ∧ 1 ≤ c.2 0 ∧ StrictMono c.2 then
          (∑ j : Fin c.1, ‖a (c.2 j.succ) x - a (c.2 j.castSucc) x‖ₑ ^ r) ^ (1 / r)
        else 0) = fun _ => 0 := by
      ext x; simp [hc]
    rw [hfn]
    exact aemeasurable_const

private lemma ennreal_tsum_finsetSum {ι : Type*} (s : Finset ι) (a : ℕ → ι → ℝ≥0∞) :
    ∑' L : ℕ, ∑ p ∈ s, a L p = ∑ p ∈ s, ∑' L : ℕ, a L p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p0 s hp0 ih =>
      simp_rw [Finset.sum_insert hp0]
      rw [tsum_add, ih]

private lemma posCone_1_4_a {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d)
    {c : Fin k → ℤ} (hc_nz : ∀ j, c j ≠ 0) (hc_inj : Function.Injective c)
    {K : (Fin d → ℤ) → ℂ} {CK : ℝ} (hK : IsSizeDKernel d K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDiniZd F hd 2 (f j)) :
    let C_cone : ℝ := 60 * (k : ℝ) * (4 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (d - 1)
    (∀ R : ℕ, MemLp (HPosCone F hd q c K f 0 R) 2 μ) ∧
    (∃ L_lim : X → ℂ, MemLp L_lim 2 μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun R => HPosCone F hd q c K f 0 R x) atTop (𝓝 (L_lim x))) ∧
      Tendsto (fun R => (eLpNorm (HPosCone F hd q c K f 0 R - L_lim) 2 μ).toReal) atTop (𝓝 0)) ∧
    l2Sup μ (HPosCone F hd q c K f 0) ≤
      ENNReal.ofReal (C_cone * CK * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)) ∧
    (∀ r : ℝ, 2 < r → ∫⁻ x, rVariation r (fun R => HPosCone F hd q c K f 0 R x) ∂μ < ⊤) := by
  intro C_cone
  let Fq := coordFiltration F q
  let SR_elem : ℕ → (Σ _i : Fin k, Finset (Fin k)) → ℕ → X → ℂ := fun L p R x =>
    ∑ s ∈ Finset.Icc 1 R, ∑ n ∈ slab d q s,
      K n * ∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)
  let G : ℕ → ℕ → X → ℂ := fun L R x => ∑ p ∈ elemPairs k, SR_elem L p R x
  let Hop : ℕ → X → ℂ := HPosCone F hd q c K f 0
  have hhiS : ∀ p ∈ elemPairs k, p.1 ∈ p.2 := by
    intro p hp
    simp only [elemPairs, Finset.mem_sigma, Finset.mem_filter] at hp
    exact hp.2.2
  have hSR_mem_top : ∀ L : ℕ, ∀ p ∈ elemPairs k, ∀ R : ℕ, MemLp (SR_elem L p R) ⊤ μ :=
    fun L p hp R => (elem_slab_L2_and_process hd hk F q hc_nz hc_inj hK hf L p.1 p.2 (hhiS p hp)).2.1 R
  have hG_meas : ∀ L R : ℕ, AEStronglyMeasurable (G L R) μ := by
    intro L R
    dsimp [G]
    have hall : ∀ T : Finset (Σ _i : Fin k, Finset (Fin k)), T ⊆ elemPairs k →
        AEStronglyMeasurable (fun x => ∑ p ∈ T, SR_elem L p R x) μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact stronglyMeasurable_zero.aestronglyMeasurable
      | insert p T hp ih =>
          intro hsub
          have hp_mem := hsub (Finset.mem_insert_self p T)
          have h1 := (hSR_mem_top L p hp_mem R).aestronglyMeasurable
          have h2 := ih (fun p' hp' => hsub (Finset.mem_insert_of_mem hp'))
          have hadd := h1.add h2
          have hfn : (SR_elem L p R + fun x => ∑ p' ∈ T, SR_elem L p' R x) =
              (fun x => ∑ p' ∈ insert p T, SR_elem L p' R x) := by
            ext x; simp [Finset.sum_insert hp]
          rwa [← hfn]
    exact hall (elemPairs k) Finset.Subset.rfl
  have hH_mem_top : ∀ R : ℕ, MemLp (Hop R) ⊤ μ := by
    intro R
    dsimp [Hop, HPosCone]
    have hall : ∀ T : Finset (Fin d → ℤ),
        MemLp (fun x => ∑ n ∈ T,
          K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) 0) *
            ((∏ j : Fin k, f j (A.act (fun r => c j * n r) x)) -
             (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x)))) ⊤ μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact MemLp.zero
      | insert n T hn ih =>
          have hp1 := memLp_top_prod Finset.univ (fun j _ =>
            ((hf j).1).comp_measurePreserving (mp_act A (fun r => c j * n r)))
          have hp2 := memLp_top_prod Finset.univ (fun j _ =>
            (MemLp.condExp (m := F.tailSigma hd) le_top (hf j).1).comp_measurePreserving
              (mp_act A (fun r => c j * n r)))
          have hterm := memLp_top_mul
            (memLp_const (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) 0))) (hp1.sub hp2)
          have hadd := hterm.add ih
          have hfn : ((fun x => K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) 0) *
                ((∏ j : Fin k, f j (A.act (fun r => c j * n r) x)) -
                 (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x)))) +
              (fun x => ∑ m ∈ T, K m * ePhase (MvPolynomial.eval (fun r => (m r : ℝ)) 0) *
                ((∏ j : Fin k, f j (A.act (fun r => c j * m r) x)) -
                 (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * m r) x))))) =
              (fun x => ∑ m ∈ insert n T, K m * ePhase (MvPolynomial.eval (fun r => (m r : ℝ)) 0) *
                ((∏ j : Fin k, f j (A.act (fun r => c j * m r) x)) -
                 (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * m r) x)))) := by
            ext x; simp [Finset.sum_insert hn]
          rwa [← hfn]
    exact hall _
  have hH_mem2 : ∀ R : ℕ, MemLp (Hop R) 2 μ :=
    fun R => (hH_mem_top R).mono_exponent le_top
  have hH_meas : ∀ R : ℕ, AEStronglyMeasurable (Hop R) μ :=
    fun R => (hH_mem_top R).aestronglyMeasurable
  have hH_zero : Hop 0 = 0 := by
    ext x
    dsimp [Hop, HPosCone]
    have : conePos d q 0 = ∅ := by
      ext n; simp [conePos, mem_cubeAnnulus_iff]; omega
    simp [this]
  have hH_tendsto : ∀ᵐ x ∂μ, ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℕ => ∑ L ∈ Finset.range N, G L R x) atTop (𝓝 (Hop R x)) := by
    have hae_tail : ∀ᵐ x ∂μ, ∀ (n : Fin d → ℤ) (j : Fin k),
        (μ[f j | (coordFiltration F q).tailSigma]) (A.act (fun r => c j * n r) x) =
          (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x) := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro j
      exact (mp_act A (fun r => c j * n r)).quasiMeasurePreserving.ae
        (coord_tail_condExp_ae_eq F hd q (f j))
    have hae_app : ∀ᵐ x ∂μ, ∀ (n : Fin d → ℤ) (j : Fin k),
        Tendsto (fun L : ℕ => shellApprox Fq (f j) L (A.act (fun r => c j * n r) x))
          atTop (𝓝 (f j (A.act (fun r => c j * n r) x))) := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro j
      have ht := (lemma_3_1_comm_tendsto Fq (coord_inLogDini F hd q (hf j))).2
      exact (mp_act A (fun r => c j * n r)).quasiMeasurePreserving.ae ht
    filter_upwards [hae_tail, hae_app] with x htail happ R _
    have hGL_eq : ∀ L : ℕ, G L R x = ∑ n ∈ conePos d q R, K n *
        ((∏ j : Fin k, approxExt Fq (f j) (L + 1) (A.act (fun r => c j * n r) x)) -
         (∏ j : Fin k, approxExt Fq (f j) L (A.act (fun r => c j * n r) x))) := by
      intro L
      dsimp [G, SR_elem]
      rw [Finset.sum_comm]
      have hslab := sum_conePos_eq_sum_slabs d q R (fun n => K n *
        ((∏ j : Fin k, approxExt Fq (f j) (L + 1) (A.act (fun r => c j * n r) x)) -
         (∏ j : Fin k, approxExt Fq (f j) L (A.act (fun r => c j * n r) x))))
      rw [hslab]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum,
        ← prod_approxExt_sub_eq_sum_elemPairs Fq f L (fun j => A.act (fun r => c j * n r) x)]
    have htele : ∀ M : ℕ, ∑ L ∈ Finset.range (M + 1), G L R x =
        ∑ n ∈ conePos d q R, K n *
          ((∏ j : Fin k, shellApprox Fq (f j) M (A.act (fun r => c j * n r) x)) -
           (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x))) := by
      intro M
      simp_rw [hGL_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum,
        Finset.sum_range_sub
          (fun L => ∏ j : Fin k, approxExt Fq (f j) L (A.act (fun r => c j * n r) x)) (M + 1)]
      congr 1
      have h0 : (∏ j : Fin k, approxExt Fq (f j) 0 (A.act (fun r => c j * n r) x)) =
          ∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x) :=
        Finset.prod_congr rfl fun j _ => htail n j
      rw [h0]
      rfl
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp_rw [htele]
    have hHop_eq : Hop R x = ∑ n ∈ conePos d q R, K n *
        ((∏ j : Fin k, f j (A.act (fun r => c j * n r) x)) -
         (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x))) := by
      dsimp [Hop, HPosCone]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [ePhase_zero]
    rw [hHop_eq]
    refine tendsto_finsetSum (conePos d q R) fun n _ => ?_
    refine Tendsto.const_mul (K n) ?_
    refine Tendsto.sub ?_ tendsto_const_nhds
    exact tendsto_finsetProd Finset.univ fun j _ => happ n j
  have hG_lim : ∀ L : ℕ, ∃ g_lim : X → ℂ,
      ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => G L R x) atTop (𝓝 (g_lim x)) := by
    intro L
    choose gp hgp using fun p : {p // p ∈ elemPairs k} =>
      (elem_slab_L2_and_process hd hk F q hc_nz hc_inj hK hf L p.1.1 p.1.2 (hhiS p.1 p.2)).2.2.2.2
    refine ⟨fun x => ∑ p ∈ (elemPairs k).attach, gp p x, ?_⟩
    filter_upwards [ae_all_iff.mpr hgp] with x hx
    have hrew : (fun R : ℕ => G L R x) =
        fun R : ℕ => ∑ p ∈ (elemPairs k).attach, SR_elem L p.1 R x := by
      ext R; dsimp [G]; exact (Finset.sum_attach (elemPairs k) (fun p => SR_elem L p R x)).symm
    rw [hrew]
    exact tendsto_finsetSum (elemPairs k).attach fun p _ => hx p
  let N_norm : Fin k → ℝ := fun j => logDiniNormZd F hd 2 (f j)
  have hN_nn : ∀ j : Fin k, 0 ≤ N_norm j :=
    fun j => (logDiniNormZd_bounds F hd 2 (hf j)).1
  let γ_fn : Fin k → ℕ → ℝ := fun i L =>
    match L with
    | 0 => 2 * ∏ j : Fin k, N_norm j
    | M + 1 => 2 * symModulusZd F hd 2 (f i) (2 ^ M) * ∏ j ∈ Finset.univ.erase i, N_norm j
  let BL_fn : Fin k → ℕ → ℝ := fun i L =>
    (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1) * γ_fn i L
  have hγ_nn : ∀ (i : Fin k) (L : ℕ), 0 ≤ γ_fn i L := by
    intro i L
    cases L with
    | zero => exact mul_nonneg zero_le_two (Finset.prod_nonneg fun j _ => hN_nn j)
    | succ M =>
        exact mul_nonneg (mul_nonneg zero_le_two (symModulusZd_nonneg F hd 2 (f i) (2 ^ M)))
          (Finset.prod_nonneg fun j _ => hN_nn j)
  have hBL_nn : ∀ (i : Fin k) (L : ℕ), 0 ≤ BL_fn i L :=
    fun i L => mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK.1) (by positivity)) (hγ_nn i L)
  have hγ_sum : ∀ i : Fin k,
      Summable (fun L : ℕ => ((L : ℝ) + 1) * γ_fn i L) ∧
      ∑' L : ℕ, ((L : ℝ) + 1) * γ_fn i L ≤ 6 * ∏ j : Fin k, N_norm j := by
    intro i
    let P_er : ℝ := ∏ j ∈ Finset.univ.erase i, N_norm j
    have hPer_nn : 0 ≤ P_er := Finset.prod_nonneg fun j _ => hN_nn j
    have hdom : Summable (fun M : ℕ =>
        (4 * P_er) * (((M : ℝ) + 1) * symModulusZd F hd 2 (f i) (2 ^ M))) :=
      (hf i).2.mul_left (4 * P_er)
    have htail_le : ∀ M : ℕ,
        (((M + 1 : ℕ) : ℝ) + 1) * γ_fn i (M + 1) ≤
          (4 * P_er) * (((M : ℝ) + 1) * symModulusZd F hd 2 (f i) (2 ^ M)) := by
      intro M
      dsimp [γ_fn, P_er]
      have hω_nn : 0 ≤ symModulusZd F hd 2 (f i) (2 ^ M) :=
        symModulusZd_nonneg F hd 2 (f i) (2 ^ M)
      have hM_le : ((M + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((M : ℝ) + 1) := by push_cast; linarith
      calc (((M + 1 : ℕ) : ℝ) + 1) *
            (2 * symModulusZd F hd 2 (f i) (2 ^ M) * ∏ j ∈ Finset.univ.erase i, N_norm j)
          ≤ (2 * ((M : ℝ) + 1)) *
            (2 * symModulusZd F hd 2 (f i) (2 ^ M) * ∏ j ∈ Finset.univ.erase i, N_norm j) :=
            mul_le_mul_of_nonneg_right hM_le (mul_nonneg (mul_nonneg zero_le_two hω_nn) hPer_nn)
        _ = (4 * ∏ j ∈ Finset.univ.erase i, N_norm j) *
              (((M : ℝ) + 1) * symModulusZd F hd 2 (f i) (2 ^ M)) := by ring
    have htail_sum : Summable (fun M : ℕ => (((M + 1 : ℕ) : ℝ) + 1) * γ_fn i (M + 1)) :=
      Summable.of_nonneg_of_le (fun M => mul_nonneg (by positivity) (hγ_nn i (M + 1)))
        htail_le hdom
    have hfull_sum : Summable (fun L : ℕ => ((L : ℝ) + 1) * γ_fn i L) :=
      (summable_nat_add_iff 1).mp htail_sum
    refine ⟨hfull_sum, ?_⟩
    rw [hfull_sum.tsum_eq_zero_add]
    have htsum_tail : ∑' M : ℕ, (((M + 1 : ℕ) : ℝ) + 1) * γ_fn i (M + 1) ≤
        4 * ∏ j : Fin k, N_norm j := by
      calc ∑' M : ℕ, (((M + 1 : ℕ) : ℝ) + 1) * γ_fn i (M + 1)
          ≤ ∑' M : ℕ, (4 * P_er) * (((M : ℝ) + 1) * symModulusZd F hd 2 (f i) (2 ^ M)) :=
            Summable.tsum_le_tsum htail_le htail_sum hdom
        _ = (4 * P_er) * ∑' M : ℕ, ((M : ℝ) + 1) * symModulusZd F hd 2 (f i) (2 ^ M) :=
            tsum_mul_left
        _ ≤ (4 * P_er) * N_norm i :=
            mul_le_mul_of_nonneg_left (logDiniNormZd_bounds F hd 2 (hf i)).2.2
              (mul_nonneg (by norm_num) hPer_nn)
        _ = 4 * ∏ j : Fin k, N_norm j := by
            dsimp [P_er]
            rw [mul_assoc, Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    have h0_eq : (((0 : ℕ) : ℝ) + 1) * γ_fn i 0 = 2 * ∏ j : Fin k, N_norm j := by
      simp [γ_fn]
    linarith
  have hB_nn : 0 ≤ C_cone * CK * ∏ j : Fin k, N_norm j :=
    mul_nonneg (mul_nonneg (by dsimp [C_cone]; positivity) hK.1)
      (Finset.prod_nonneg fun j _ => hN_nn j)
  have hM_sum : ∑' L : ℕ, l2Sup μ (G L) ≤
      ENNReal.ofReal (C_cone * CK * ∏ j : Fin k, N_norm j) := by
    have hL : ∀ L : ℕ, l2Sup μ (G L) ≤
        ∑ p ∈ elemPairs k, ENNReal.ofReal (10 * ((L : ℝ) + 1) * BL_fn p.1 L) := by
      intro L
      refine (l2Sup_finset_sum_le (elemPairs k)
        (fun p hp R _ => (hSR_mem_top L p hp R).aestronglyMeasurable)).trans ?_
      exact Finset.sum_le_sum fun p hp =>
        (elem_slab_L2_and_process hd hk F q hc_nz hc_inj hK hf L p.1 p.2 (hhiS p hp)).2.2.1
    refine (tsum_le_tsum hL).trans ?_
    rw [ennreal_tsum_finsetSum (elemPairs k)]
    let U_each : ℝ := 60 * (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (d - 1) * CK * ∏ j : Fin k, N_norm j
    have h_each : ∀ p ∈ elemPairs k,
        ∑' L : ℕ, ENNReal.ofReal (10 * ((L : ℝ) + 1) * BL_fn p.1 L) ≤
          ENNReal.ofReal U_each := by
      intro p _
      have hfactor : ∀ L : ℕ, 10 * ((L : ℝ) + 1) * BL_fn p.1 L =
          (10 * (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1)) * (((L : ℝ) + 1) * γ_fn p.1 L) :=
        fun L => by dsimp [BL_fn]; ring
      have hsum_p : Summable (fun L : ℕ => 10 * ((L : ℝ) + 1) * BL_fn p.1 L) := by
        simp_rw [hfactor]
        exact (hγ_sum p.1).1.mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun L => mul_nonneg (by positivity) (hBL_nn p.1 L)) hsum_p]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [hfactor]
      rw [tsum_mul_left]
      calc (10 * (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1)) *
            (∑' L : ℕ, ((L : ℝ) + 1) * γ_fn p.1 L)
          ≤ (10 * (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1)) *
            (6 * ∏ j : Fin k, N_norm j) :=
            mul_le_mul_of_nonneg_left (hγ_sum p.1).2
              (mul_nonneg (mul_nonneg (by positivity) hK.1) (by positivity))
        _ = U_each := by dsimp [U_each]; ring
    calc ∑ p ∈ elemPairs k, ∑' L : ℕ, ENNReal.ofReal (10 * ((L : ℝ) + 1) * BL_fn p.1 L)
        ≤ ∑ _p ∈ elemPairs k, ENNReal.ofReal U_each := Finset.sum_le_sum h_each
      _ = ENNReal.ofReal (C_cone * CK * ∏ j : Fin k, N_norm j) := by
          rw [Finset.sum_const, card_elemPairs hk, nsmul_eq_mul,
            show ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k * 2 ^ (k - 1) : ℕ) : ℝ) by
              exact (ENNReal.ofReal_natCast _).symm,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          dsimp [U_each, C_cone]
          have hpow4 : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) = (4 : ℝ) ^ (k - 1) := by
            rw [← mul_pow]; norm_num
          calc (k : ℝ) * (2 : ℝ) ^ (k - 1) *
                (60 * (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (d - 1) * CK * ∏ j : Fin k, N_norm j)
              = 60 * (k : ℝ) * ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1)) *
                  (3 : ℝ) ^ (d - 1) * CK * ∏ j : Fin k, N_norm j := by ring
            _ = 60 * (k : ℝ) * (4 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (d - 1) *
                  CK * ∏ j : Fin k, N_norm j := by rw [hpow4]
  have hV_sum : ∀ r : ℝ, 2 < r →
      ∑' L : ℕ, ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ∂μ < ⊤ := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith
    have hlep_nn : 0 ≤ 1 + lepingleConst r := by
      unfold lepingleConst
      have : (1 : ℝ) < (2 : ℝ) ^ (r - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
      have hdiv : 0 ≤ (4 * (2 : ℝ) ^ (2 * r)) / ((2 : ℝ) ^ (r - 2) - 1) :=
        div_nonneg (by positivity) (by linarith)
      linarith
    let cr : ℝ := 2 + 2 * (1 + lepingleConst r)
    have hcr_nn : 0 ≤ cr := by dsimp [cr]; linarith
    have hL : ∀ L : ℕ,
        ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ∂μ ≤
          ∑ p ∈ elemPairs k, ENNReal.ofReal (cr * ((L : ℝ) + 1) * BL_fn p.1 L) := by
      intro L
      have hpt : ∀ x : X, (⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ≤
          ∑ p ∈ elemPairs k, ⨆ N : ℕ, rVariationFin r N (fun R => SR_elem L p R x) := by
        intro x
        refine iSup_le fun N => ?_
        refine (rVariationFin_finset_sum_le (elemPairs k) hr1 N
          (fun p R => SR_elem L p R x)).trans ?_
        exact Finset.sum_le_sum fun p _ => le_iSup_of_le N le_rfl
      have haem_p : ∀ p ∈ elemPairs k,
          AEMeasurable (fun x => ⨆ N : ℕ, rVariationFin r N (fun R => SR_elem L p R x)) μ :=
        fun p hp => AEMeasurable.iSup fun N =>
          aemeasurable_rVariationFin r N (fun m _ => (hSR_mem_top L p hp m).aemeasurable)
      calc ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => G L R x)) ∂μ
          ≤ ∫⁻ x, (∑ p ∈ elemPairs k,
              ⨆ N : ℕ, rVariationFin r N (fun R => SR_elem L p R x)) ∂μ := lintegral_mono hpt
        _ = ∑ p ∈ elemPairs k,
              ∫⁻ x, (⨆ N : ℕ, rVariationFin r N (fun R => SR_elem L p R x)) ∂μ :=
            lintegral_finsetSum' (elemPairs k) haem_p
        _ ≤ ∑ p ∈ elemPairs k, ENNReal.ofReal (cr * ((L : ℝ) + 1) * BL_fn p.1 L) := by
            refine Finset.sum_le_sum fun p hp => ?_
            refine ((elem_slab_L2_and_process hd hk F q hc_nz hc_inj hK hf L p.1 p.2
              (hhiS p hp)).2.2.2.1 r hr).trans ?_
            refine ENNReal.ofReal_le_ofReal ?_
            refine mul_le_mul_of_nonneg_right ?_ (hBL_nn p.1 L)
            have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by
              have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
              linarith
            dsimp [cr]
            nlinarith
    refine lt_of_le_of_lt (tsum_le_tsum hL) ?_
    rw [ennreal_tsum_finsetSum (elemPairs k)]
    refine ENNReal.sum_lt_top.mpr fun p _ => ?_
    have hfactor : ∀ L : ℕ, cr * ((L : ℝ) + 1) * BL_fn p.1 L =
        (cr * (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1)) * (((L : ℝ) + 1) * γ_fn p.1 L) :=
      fun L => by dsimp [BL_fn]; ring
    have hsum_p : Summable (fun L : ℕ => cr * ((L : ℝ) + 1) * BL_fn p.1 L) := by
      simp_rw [hfactor]
      exact (hγ_sum p.1).1.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun L => mul_nonneg (mul_nonneg hcr_nn (by positivity)) (hBL_nn p.1 L)) hsum_p]
    exact ENNReal.ofReal_lt_top
  exact ⟨hH_mem2, tsum_sup_convergence G Hop hG_meas hH_meas hH_zero hH_tendsto hG_lim
    hB_nn hM_sum hV_sum⟩

/-- **Theorem 1.4(a):** Pointwise `μ`-a.e. and `L²` convergence, `L²` maximal bound,
`L¹` `r`-variation (`r > 2`), and raw principal-value convergence under shell cancellation
for higher-dimensional `ℤᵈ` multilinear Calderón–Zygmund singular integrals. -/
theorem theorem_1_4_a {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {c : Fin k → ℤ} (hc_nz : ∀ j, c j ≠ 0) (hc_inj : Function.Injective c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        {A : ZdAction d μ} (F : CoordFiltrations A)
        {K : (Fin d → ℤ) → ℂ} {CK : ℝ} (_ : IsSizeDKernel d K CK)
        {f : Fin k → X → ℂ} (_ : ∀ j, InLogDiniZd F hd 2 (f j)),
        (∃ L : X → ℂ, MemLp L 2 μ ∧
          (∀ᵐ x ∂μ, Tendsto (fun R => HZd F hd c K f 0 R x) atTop (𝓝 (L x))) ∧
          Tendsto (fun R => (eLpNorm (HZd F hd c K f 0 R - L) 2 μ).toReal) atTop (𝓝 0)) ∧
        (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HZd F hd c K f 0 R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)) ∧
        (∀ r : ℝ, 2 < r → (∫⁻ x, rVariation r (fun R => HZd F hd c K f 0 R x) ∂μ) < ⊤) ∧
        ((∀ s : Set X, MeasurableSet[F.tailSigma hd] s → μ s = 0 ∨ μ s = 1) →
         (∀ m : ℕ, 1 ≤ m →
           ∑ n ∈ (cubeAnnulus d m).filter (fun n => linfNormZd n = m), K n = 0) →
         (∀ R : ℕ, 1 ≤ R → HRawZd A c K f R =ᵐ[μ] HZd F hd c K f 0 R) ∧
         (∃ L : X → ℂ, ∀ᵐ x ∂μ, Tendsto (fun R => HRawZd A c K f R x) atTop (𝓝 (L x))) ∧
         (∀ r : ℝ, 2 < r → ∀ᵐ x ∂μ, rVariation r (fun R => HRawZd A c K f R x) < ⊤)) := by
  let C_cone : ℝ := 60 * (k : ℝ) * (4 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (d - 1)
  let C : ℝ := 2 * (d : ℝ) * C_cone
  refine ⟨C, by dsimp [C, C_cone]; positivity, ?_⟩
  intro X m0 μ _ A F K CK hK f hf
  have hpos := fun q : Fin d => posCone_1_4_a hd hk F q hc_nz hc_inj hK hf
  have hneg := fun q : Fin d =>
    posCone_1_4_a hd hk F q (negC_nz hc_nz) (negC_inj hc_inj) (negK_isSizeDKernel hK) hf
  have hHZd_eq : ∀ R : ℕ, ∀ x : X, HZd F hd c K f 0 R x =
      ∑ q : Fin d, (HPosCone F hd q c K f 0 R x +
        HPosCone F hd q (negC c) (negK K) f 0 R x) := by
    intro R x
    simpa [negQ_zero] using HZd_eq_sum_HPosCone F hd c K f 0 R x
  choose Lpos hLpos_mem hLpos_ae hLpos_l2 using fun q : Fin d => (hpos q).2.1
  choose Lneg hLneg_mem hLneg_ae hLneg_l2 using fun q : Fin d => (hneg q).2.1
  let L_tot : X → ℂ := fun x => ∑ q : Fin d, (Lpos q x + Lneg q x)
  have hL_tot_mem : MemLp L_tot 2 μ := by
    dsimp [L_tot]
    have hall : ∀ T : Finset (Fin d),
        MemLp (fun x => ∑ q ∈ T, (Lpos q x + Lneg q x)) 2 μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact MemLp.zero
      | insert q T hq ih =>
          have hadd := ((hLpos_mem q).add (hLneg_mem q)).add ih
          have hfn : ((Lpos q + Lneg q) + fun x => ∑ r ∈ T, (Lpos r x + Lneg r x)) =
              (fun x => ∑ r ∈ insert q T, (Lpos r x + Lneg r x)) := by
            ext x; simp [Finset.sum_insert hq]
          rwa [← hfn]
    exact hall Finset.univ
  have hHZd_ae : ∀ᵐ x ∂μ, Tendsto (fun R => HZd F hd c K f 0 R x) atTop (𝓝 (L_tot x)) := by
    filter_upwards [ae_all_iff.mpr hLpos_ae, ae_all_iff.mpr hLneg_ae] with x h1 h2
    simp_rw [hHZd_eq _ x]
    exact tendsto_finsetSum Finset.univ fun q _ => (h1 q).add (h2 q)
  have hHZd_l2 : Tendsto (fun R => (eLpNorm (HZd F hd c K f 0 R - L_tot) 2 μ).toReal)
      atTop (𝓝 0) := by
    let Epos : Fin d → ℕ → X → ℂ := fun q R => HPosCone F hd q c K f 0 R - Lpos q
    let Eneg : Fin d → ℕ → X → ℂ := fun q R =>
      HPosCone F hd q (negC c) (negK K) f 0 R - Lneg q
    have hEpos_ne : ∀ (q : Fin d) (R : ℕ), eLpNorm (Epos q R) 2 μ ≠ ⊤ :=
      fun q R => (((hpos q).1 R).sub (hLpos_mem q)).eLpNorm_lt_top.ne
    have hEneg_ne : ∀ (q : Fin d) (R : ℕ), eLpNorm (Eneg q R) 2 μ ≠ ⊤ :=
      fun q R => (((hneg q).1 R).sub (hLneg_mem q)).eLpNorm_lt_top.ne
    have hbd : ∀ R : ℕ, (eLpNorm (HZd F hd c K f 0 R - L_tot) 2 μ).toReal ≤
        ∑ q : Fin d, ((eLpNorm (Epos q R) 2 μ).toReal + (eLpNorm (Eneg q R) 2 μ).toReal) := by
      intro R
      have hdiff_eq : HZd F hd c K f 0 R - L_tot =
          ∑ q : Fin d, (Epos q R + Eneg q R) := by
        ext x
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, hHZd_eq R x, L_tot, Epos, Eneg]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      have heLp_le : eLpNorm (HZd F hd c K f 0 R - L_tot) 2 μ ≤
          ∑ q : Fin d, (eLpNorm (Epos q R) 2 μ + eLpNorm (Eneg q R) 2 μ) := by
        rw [hdiff_eq]
        exact (eLpNorm_sum_le one_le_two).trans
          (Finset.sum_le_sum fun q _ => eLpNorm_add_le one_le_two)
      have hrhs_ne : (∑ q : Fin d, (eLpNorm (Epos q R) 2 μ + eLpNorm (Eneg q R) 2 μ)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun q _ => ENNReal.add_ne_top.mpr ⟨hEpos_ne q R, hEneg_ne q R⟩
      refine (ENNReal.toReal_mono hrhs_ne heLp_le).trans (le_of_eq ?_)
      rw [ENNReal.toReal_sum (fun q _ => ENNReal.add_ne_top.mpr ⟨hEpos_ne q R, hEneg_ne q R⟩)]
      exact Finset.sum_congr rfl fun q _ => ENNReal.toReal_add (hEpos_ne q R) (hEneg_ne q R)
    have hrhs_tend : Tendsto
        (fun R => ∑ q : Fin d, ((eLpNorm (Epos q R) 2 μ).toReal + (eLpNorm (Eneg q R) 2 μ).toReal))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _q : Fin d, ((0 : ℝ) + 0) := by simp
      rw [h0]
      exact tendsto_finsetSum Finset.univ fun q _ => (hLpos_l2 q).add (hLneg_l2 q)
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbd hrhs_tend
  have hl2_max :
      (∫⁻ x, (⨆ R : {R : ℕ // 1 ≤ R}, ‖HZd F hd c K f 0 R.1 x‖ₑ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)) := by
    change l2Sup μ (HZd F hd c K f 0) ≤ _
    have hfn : HZd F hd c K f 0 = fun R x =>
        ∑ q : Fin d, (HPosCone F hd q c K f 0 R x +
          HPosCone F hd q (negC c) (negK K) f 0 R x) := by
      ext R x; exact hHZd_eq R x
    rw [hfn]
    have hasm_sum : ∀ q ∈ (Finset.univ : Finset (Fin d)), ∀ R : ℕ, 1 ≤ R →
        AEStronglyMeasurable
          (fun x => HPosCone F hd q c K f 0 R x +
            HPosCone F hd q (negC c) (negK K) f 0 R x) μ :=
      fun q _ R _ => (((hpos q).1 R).aestronglyMeasurable).add (((hneg q).1 R).aestronglyMeasurable)
    refine (l2Sup_finset_sum_le Finset.univ hasm_sum).trans ?_
    let B_cone : ℝ := C_cone * CK * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)
    have hB_nn : 0 ≤ B_cone :=
      mul_nonneg (mul_nonneg (by dsimp [C_cone]; positivity) hK.1)
        (Finset.prod_nonneg fun j _ => (logDiniNormZd_bounds F hd 2 (hf j)).1)
    have heach : ∀ q ∈ (Finset.univ : Finset (Fin d)),
        l2Sup μ (fun R x => HPosCone F hd q c K f 0 R x +
          HPosCone F hd q (negC c) (negK K) f 0 R x) ≤
          ENNReal.ofReal (2 * B_cone) := by
      intro q _
      refine (l2Sup_add_le (fun R _ => ((hpos q).1 R).aestronglyMeasurable)
        (fun R _ => ((hneg q).1 R).aestronglyMeasurable)).trans ?_
      refine (add_le_add (hpos q).2.2.1 (hneg q).2.2.1).trans ?_
      rw [← ENNReal.ofReal_add hB_nn hB_nn, two_mul]
    calc ∑ q : Fin d, l2Sup μ (fun R x => HPosCone F hd q c K f 0 R x +
            HPosCone F hd q (negC c) (negK K) f 0 R x)
        ≤ ∑ _q : Fin d, ENNReal.ofReal (2 * B_cone) := Finset.sum_le_sum heach
      _ = ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNormZd F hd 2 (f j)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) by exact (ENNReal.ofReal_natCast d).symm,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
          congr 1; dsimp [B_cone, C]; ring
  have hvar_lt : ∀ r : ℝ, 2 < r →
      (∫⁻ x, rVariation r (fun R => HZd F hd c K f 0 R x) ∂μ) < ⊤ := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith
    have hpt : ∀ x : X, rVariation r (fun R => HZd F hd c K f 0 R x) ≤
        ∑ q : Fin d, (rVariation r (fun R => HPosCone F hd q c K f 0 R x) +
          rVariation r (fun R => HPosCone F hd q (negC c) (negK K) f 0 R x)) := by
      intro x
      simp_rw [hHZd_eq _ x]
      refine (rVariation_finset_sum_le Finset.univ hr1 _).trans ?_
      exact Finset.sum_le_sum fun q _ => rVariation_add_le hr1 _ _
    have haem_pos : ∀ q : Fin d,
        AEMeasurable (fun x => rVariation r (fun R => HPosCone F hd q c K f 0 R x)) μ :=
      fun q => aemeasurable_rVariation r (fun R _ => ((hpos q).1 R).aemeasurable)
    have haem_neg : ∀ q : Fin d,
        AEMeasurable (fun x =>
          rVariation r (fun R => HPosCone F hd q (negC c) (negK K) f 0 R x)) μ :=
      fun q => aemeasurable_rVariation r (fun R _ => ((hneg q).1 R).aemeasurable)
    calc ∫⁻ x, rVariation r (fun R => HZd F hd c K f 0 R x) ∂μ
        ≤ ∫⁻ x, (∑ q : Fin d, (rVariation r (fun R => HPosCone F hd q c K f 0 R x) +
            rVariation r (fun R => HPosCone F hd q (negC c) (negK K) f 0 R x))) ∂μ :=
          lintegral_mono hpt
      _ = ∑ q : Fin d, ((∫⁻ x, rVariation r (fun R => HPosCone F hd q c K f 0 R x) ∂μ) +
            ∫⁻ x, rVariation r (fun R => HPosCone F hd q (negC c) (negK K) f 0 R x) ∂μ) := by
          rw [lintegral_finsetSum' Finset.univ
            (f := fun q x => rVariation r (fun R => HPosCone F hd q c K f 0 R x) +
              rVariation r (fun R => HPosCone F hd q (negC c) (negK K) f 0 R x))
            (fun q _ => (haem_pos q).add (haem_neg q))]
          exact Finset.sum_congr rfl fun q _ => lintegral_add_left' (haem_pos q) _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun q _ =>
          ENNReal.add_lt_top.mpr ⟨(hpos q).2.2.2 r hr, (hneg q).2.2.2 r hr⟩
  refine ⟨⟨L_tot, hL_tot_mem, hHZd_ae, hHZd_l2⟩, hl2_max, hvar_lt, ?_⟩
  intro htriv hcancel
  have htail_le : F.tailSigma hd ≤ m0 :=
    (iInf_le (F.sigma ⟨0, hd⟩) 0).trans (F.le_ambient ⟨0, hd⟩ 0)
  have hbot_le : (⊥ : MeasurableSpace X) ≤ F.tailSigma hd := bot_le
  have hae_bot : AeEqSigma μ (F.tailSigma hd) (⊥ : MeasurableSpace X) := by
    refine ⟨fun s hs => ?_,
      fun t ht => ⟨t, hbot_le t ht, Filter.Eventually.of_forall fun _ => Iff.rfl⟩⟩
    rcases htriv s hs with hs0 | hs1
    · refine ⟨∅, @MeasurableSet.empty X ⊥, ?_⟩
      change ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ (∅ : Set X)
      rw [ae_iff]
      convert hs0 using 2
      ext x; simp
    · refine ⟨Set.univ, @MeasurableSet.univ X ⊥, ?_⟩
      change ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ (Set.univ : Set X)
      rw [ae_iff]
      have hs_m0 : MeasurableSet[m0] s := htail_le s hs
      have hcompl : μ sᶜ = 0 := by
        rw [measure_compl hs_m0 (measure_ne_top μ s), measure_univ, hs1, tsub_self]
      convert hcompl using 2
      ext x; simp
  have htail_const : ∀ j : Fin k,
      μ[f j | F.tailSigma hd] =ᵐ[μ] fun _ => ∫ y, f j y ∂μ := by
    intro j
    refine (aeEqSigma_condExp_ae_eq htail_le bot_le hae_bot (f j)).trans ?_
    simp
  have hae_shift_const : ∀ᵐ x ∂μ, ∀ (n : Fin d → ℤ) (j : Fin k),
      (μ[f j | F.tailSigma hd]) (A.act (fun q => c j * n q) x) = ∫ y, f j y ∂μ := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro j
    exact (mp_act A (fun q => c j * n q)).quasiMeasurePreserving.ae (htail_const j)
  have hsum_K_zero : ∀ R : ℕ, ∑ n ∈ cubeAnnulus d R, K n = 0 := by
    intro R
    let shell : ℕ → Finset (Fin d → ℤ) :=
      fun m => (cubeAnnulus d m).filter (fun n => linfNormZd n = m)
    have hmem_shell : ∀ {m : ℕ} {n : Fin d → ℤ},
        n ∈ shell m ↔ 1 ≤ m ∧ linfNormZd n = m := by
      intro m n
      simp only [shell, Finset.mem_filter, mem_cubeAnnulus_iff]
      omega
    have hbi : cubeAnnulus d R = (Finset.Icc 1 R).biUnion shell := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_Icc, hmem_shell, mem_cubeAnnulus_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨linfNormZd n, ⟨h1, h2⟩, h1, rfl⟩,
        fun ⟨m, ⟨hm1, hmR⟩, _, hnorm⟩ => ⟨by omega, by omega⟩⟩
    have hdisj : ((Finset.Icc 1 R : Finset ℕ) : Set ℕ).PairwiseDisjoint shell := by
      intro m1 _ m2 _ hne
      change Disjoint (shell m1) (shell m2)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [hmem_shell] at hn1 hn2
      omega
    rw [hbi, Finset.sum_biUnion hdisj]
    exact Finset.sum_eq_zero fun m hm => hcancel m (Finset.mem_Icc.mp hm).1
  have hae_raw_eq : ∀ᵐ x ∂μ, ∀ R : ℕ, HRawZd A c K f R x = HZd F hd c K f 0 R x := by
    filter_upwards [hae_shift_const] with x hx R
    unfold HZd HRawZd
    have hterm : ∀ n ∈ cubeAnnulus d R,
        K n * ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) 0) *
          ((∏ j : Fin k, f j (A.act (fun q => c j * n q) x)) -
           (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun q => c j * n q) x))) =
        (K n * ∏ j : Fin k, f j (A.act (fun q => c j * n q) x)) -
          K n * (∏ j : Fin k, ∫ y, f j y ∂μ) := by
      intro n _
      have hprod_eq : (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun q => c j * n q) x)) =
          ∏ j : Fin k, ∫ y, f j y ∂μ :=
        Finset.prod_congr rfl fun j _ => hx n j
      rw [hprod_eq]
      simp only [map_zero, ePhase_zero, mul_one, mul_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum_K_zero R, zero_mul, sub_zero]
  refine ⟨fun R _ => hae_raw_eq.mono fun x hx => hx R, ⟨L_tot, ?_⟩, fun r hr => ?_⟩
  · filter_upwards [hae_raw_eq, hHZd_ae] with x hraw hlim
    simpa only [hraw] using hlim
  · have hae_HZd_meas : ∀ R : ℕ, 1 ≤ R → AEMeasurable (HZd F hd c K f 0 R) μ := by
      intro R _
      have hfn : HZd F hd c K f 0 R = fun x =>
          ∑ q : Fin d, (HPosCone F hd q c K f 0 R x +
            HPosCone F hd q (negC c) (negK K) f 0 R x) := by
        ext x; exact hHZd_eq R x
      rw [hfn]
      exact Finset.aemeasurable_fun_sum Finset.univ fun q _ =>
        (((hpos q).1 R).aemeasurable).add (((hneg q).1 R).aemeasurable)
    have hae_fin : ∀ᵐ x ∂μ, rVariation r (fun R => HZd F hd c K f 0 R x) < ⊤ :=
      ae_lt_top' (aemeasurable_rVariation r hae_HZd_meas) (hvar_lt r hr).ne
    filter_upwards [hae_raw_eq, hae_fin] with x hraw hfin
    simpa only [hraw] using hfin

/-! ### Stage 4: Multivariate Polynomial Carleson Operator (Proof of Theorem 1.4(b)) -/

private lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma exp_pow_eq_exp_mul (x : ℝ) : ∀ r : ℕ, (Real.exp x) ^ r = Real.exp ((r : ℝ) * x)
  | 0 => by simp
  | r + 1 => by
      rw [pow_succ, exp_pow_eq_exp_mul x r, ← Real.exp_add]
      push_cast; ring_nf

private lemma superexp_summable {C B : ℝ} (_hC : 0 ≤ C) (hB : 0 ≤ B) :
    Summable (fun r : ℕ => C * (B ^ r) * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) := by
  have hrew : (fun r : ℕ => C * (B ^ r) * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) =
      fun r : ℕ => C * ((B ^ r) * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) := by
    ext r; ring
  rw [hrew]
  refine Summable.mul_left C ?_
  let M0 : ℕ := Nat.ceil (2560 * (B + 1)) + 4
  let R0 : ℕ := 4 * M0
  rw [← summable_nat_add_iff R0]
  have hgeom : Summable (fun n : ℕ => (Real.exp (-1)) ^ (n + R0)) :=
    (summable_nat_add_iff R0).mpr
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hB _) (Real.exp_pos _).le) (fun n => ?_) hgeom
  let r : ℕ := n + R0
  have hr_ge : R0 ≤ r := Nat.le_add_left R0 n
  let m : ℕ := r / 4
  have hm_ge_M0 : M0 ≤ m := by dsimp [m, R0] at *; omega
  have hm4 : 4 ≤ m := by dsimp [M0] at hm_ge_M0; omega
  have hm_ceil : 2560 * (B + 1) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (2560 * (B + 1)) ≤ m := by dsimp [M0] at hm_ge_M0; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hr_le_5m : (r : ℝ) ≤ 5 * (m : ℝ) := by
    have : r ≤ 5 * m := by dsimp [m] at *; omega
    exact_mod_cast this
  have hm_le_r4 : (m : ℝ) ≤ (r : ℝ) / 4 := by
    have : 4 * m ≤ r := Nat.mul_div_le r 4
    have hr4 : 4 * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
    linarith
  have hpow_ge : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := by
    have h1 : ((m ^ 2 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast sq_le_two_pow m hm4
    push_cast at h1
    calc (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := h1
      _ = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      _ ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le one_le_two hm_le_r4
  have hlin_le_pow : 512 * (B + 1) * (r : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc 512 * (B + 1) * (r : ℝ)
        ≤ 512 * (B + 1) * (5 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hr_le_5m (by positivity)
      _ = (2560 * (B + 1)) * (m : ℝ) := by ring
      _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hm_ceil hm_nn
      _ = (m : ℝ) ^ 2 := (sq (m : ℝ)).symm
      _ ≤ (2 : ℝ) ^ ((r : ℝ) / 4) := hpow_ge
  have hB_exp : B ^ r ≤ Real.exp ((r : ℝ) * B) := by
    have h1 : B ≤ Real.exp B := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B)
    calc B ^ r ≤ (Real.exp B) ^ r := pow_le_pow_left₀ hB h1 r
      _ = Real.exp ((r : ℝ) * B) := exp_pow_eq_exp_mul B r
  calc (B ^ r) * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))
      ≤ Real.exp ((r : ℝ) * B) * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hB_exp (Real.exp_pos _).le
    _ = Real.exp ((r : ℝ) * B + (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp ((r : ℝ) * (-1)) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
    _ = (Real.exp (-1)) ^ r := (exp_pow_eq_exp_mul (-1) r).symm

private lemma measure_finset_biUnion_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (E : ι → Set X) :
    μ (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ (E i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measure_union_le _ _).trans (add_le_add le_rfl ih)

private lemma block_subinterval_norm_le (r : ℕ) (φ : ℕ → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hpref : ∀ R ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
      ‖∑ s ∈ Finset.Icc (2 ^ r) R, φ s‖ ≤ η)
    (a b : ℕ) :
    ‖∑ s ∈ (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)), φ s‖ ≤ 2 * η := by
  have hpow1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
  let u : ℕ := max a (2 ^ r)
  let v : ℕ := min b (2 ^ (r + 1) - 1)
  have hset : (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)) =
      Finset.Icc u v := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, u, v]
    omega
  rw [hset]
  by_cases huv : u ≤ v
  · have hu_ge : 2 ^ r ≤ u := le_max_right a (2 ^ r)
    have hv_lt : v < 2 ^ (r + 1) := by dsimp [v]; omega
    have hv_mem : v ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)) :=
      Finset.mem_Ico.mpr ⟨hu_ge.trans huv, hv_lt⟩
    by_cases hu_eq : u = 2 ^ r
    · rw [hu_eq]
      exact (hpref v hv_mem).trans (by linarith)
    · have hu_gt : 2 ^ r < u := lt_of_le_of_ne hu_ge (Ne.symm hu_eq)
      have hu1_mem : u - 1 ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hunion : Finset.Icc (2 ^ r) v = Finset.Icc (2 ^ r) (u - 1) ∪ Finset.Icc u v := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (2 ^ r) (u - 1)) (Finset.Icc u v) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2; simp only [Finset.mem_Icc] at hs1 hs2; omega
      have hdiff : ∑ s ∈ Finset.Icc u v, φ s =
          (∑ s ∈ Finset.Icc (2 ^ r) v, φ s) - (∑ s ∈ Finset.Icc (2 ^ r) (u - 1), φ s) := by
        rw [hunion, Finset.sum_union hdisj]; ring
      rw [hdiff]
      have h1 := hpref v hv_mem
      have h2 := hpref (u - 1) hu1_mem
      have htri := norm_sub_le (∑ s ∈ Finset.Icc (2 ^ r) v, φ s)
        (∑ s ∈ Finset.Icc (2 ^ r) (u - 1), φ s)
      linarith
  · have hempty : Finset.Icc u v = ∅ := Finset.Icc_eq_empty huv
    rw [hempty, Finset.sum_empty, norm_zero]
    linarith

private lemma posCone_1_4_b {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ZdAction d μ} (F : CoordFiltrations A) (q : Fin d)
    {c : Fin k → ℤ} (hc_nz : ∀ j, c j ≠ 0) (hc_inj : Function.Injective c)
    {K : (Fin d → ℤ) → ℂ} {CK : ℝ} (hK : IsSizeDKernel d K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDiniZd F hd ⊤ (f j)) :
    ∃ X0_cone : Set X, μ X0_coneᶜ = 0 ∧
      ∀ x ∈ X0_cone, ∀ p0 : ℕ,
        (∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 →
            ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ p0 →
              ‖HPosCone F hd q c K f Q R2 x - HPosCone F hd q c K f Q R1 x‖ < ε) ∧
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R →
          ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ p0 →
            ‖HPosCone F hd q c K f Q R x‖ ≤ B) := by
  let Fq := coordFiltration F q
  let N_top : Fin k → ℝ := fun j => logDiniNormZd F hd ⊤ (f j)
  have hN_nn : ∀ j : Fin k, 0 ≤ N_top j :=
    fun j => (logDiniNormZd_bounds F hd ⊤ (hf j)).1
  have hN_top : ∀ j : Fin k, (eLpNorm (f j) ⊤ μ).toReal ≤ N_top j :=
    fun j => (logDiniNormZd_bounds F hd ⊤ (hf j)).2.1
  let γ_top : Fin k → ℕ → ℝ := fun i L =>
    match L with
    | 0 => 2 * ∏ j : Fin k, N_top j
    | M + 1 => 2 * symModulusZd F hd ⊤ (f i) (2 ^ M) * ∏ j ∈ Finset.univ.erase i, N_top j
  let G_top : ℕ → Fin k → ℝ := fun L i =>
    (3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1) * γ_top i L
  have hγ_nn : ∀ (i : Fin k) (L : ℕ), 0 ≤ γ_top i L := by
    intro i L
    cases L with
    | zero => exact mul_nonneg zero_le_two (Finset.prod_nonneg fun j _ => hN_nn j)
    | succ M =>
        exact mul_nonneg (mul_nonneg zero_le_two (symModulusZd_nonneg F hd ⊤ (f i) (2 ^ M)))
          (Finset.prod_nonneg fun j _ => hN_nn j)
  have hG_nn : ∀ (L : ℕ) (i : Fin k), 0 ≤ G_top L i :=
    fun L i => mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK.1) (by positivity)) (hγ_nn i L)
  have hγ_sum : ∀ i : Fin k, Summable (fun L : ℕ => ((L : ℝ) + 1) * γ_top i L) := by
    intro i
    let P_er : ℝ := ∏ j ∈ Finset.univ.erase i, N_top j
    have hPer_nn : 0 ≤ P_er := Finset.prod_nonneg fun j _ => hN_nn j
    have hdom : Summable (fun M : ℕ =>
        (4 * P_er) * (((M : ℝ) + 1) * symModulusZd F hd ⊤ (f i) (2 ^ M))) :=
      (hf i).2.mul_left (4 * P_er)
    have htail_le : ∀ M : ℕ,
        (((M + 1 : ℕ) : ℝ) + 1) * γ_top i (M + 1) ≤
          (4 * P_er) * (((M : ℝ) + 1) * symModulusZd F hd ⊤ (f i) (2 ^ M)) := by
      intro M
      dsimp [γ_top, P_er]
      have hω_nn : 0 ≤ symModulusZd F hd ⊤ (f i) (2 ^ M) :=
        symModulusZd_nonneg F hd ⊤ (f i) (2 ^ M)
      have hM_le : ((M + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((M : ℝ) + 1) := by push_cast; linarith
      calc (((M + 1 : ℕ) : ℝ) + 1) *
            (2 * symModulusZd F hd ⊤ (f i) (2 ^ M) * ∏ j ∈ Finset.univ.erase i, N_top j)
          ≤ (2 * ((M : ℝ) + 1)) *
            (2 * symModulusZd F hd ⊤ (f i) (2 ^ M) * ∏ j ∈ Finset.univ.erase i, N_top j) :=
            mul_le_mul_of_nonneg_right hM_le (mul_nonneg (mul_nonneg zero_le_two hω_nn) hPer_nn)
        _ = (4 * ∏ j ∈ Finset.univ.erase i, N_top j) *
              (((M : ℝ) + 1) * symModulusZd F hd ⊤ (f i) (2 ^ M)) := by ring
    exact (summable_nat_add_iff 1).mp
      (Summable.of_nonneg_of_le (fun M => mul_nonneg (by positivity) (hγ_nn i (M + 1)))
        htail_le hdom)
  have hG_log_sum : ∀ i : Fin k, Summable (fun L : ℕ => ((L : ℝ) + 1) * G_top L i) := by
    intro i
    have hrew : (fun L : ℕ => ((L : ℝ) + 1) * G_top L i) =
        fun L : ℕ => ((3 : ℝ) ^ (d - 1) * CK * (2 : ℝ) ^ (k - 1)) * (((L : ℝ) + 1) * γ_top i L) := by
      ext L; dsimp [G_top]; ring
    rw [hrew]
    exact (hγ_sum i).mul_left _
  have hG_sum : ∀ i : Fin k, Summable (fun L : ℕ => G_top L i) := by
    intro i
    refine Summable.of_nonneg_of_le (fun L => hG_nn L i) (fun L => ?_) (hG_log_sum i)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    calc G_top L i = 1 * G_top L i := (one_mul _).symm
      _ ≤ ((L : ℝ) + 1) * G_top L i := mul_le_mul_of_nonneg_right hL1 (hG_nn L i)
  have hhiS : ∀ p ∈ elemPairs k, p.1 ∈ p.2 := by
    intro p hp
    simp only [elemPairs, Finset.mem_sigma, Finset.mem_filter] at hp
    exact hp.2.2
  -- Build full-measure base set `Ω_base`
  let Ω_Prop : X → Prop := fun x =>
    (∀ (n : Fin d → ℤ) (j : Fin k),
      (μ[f j | Fq.tailSigma]) (A.act (fun r => c j * n r) x) =
        (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x)) ∧
    (∀ (n : Fin d → ℤ) (j : Fin k),
      Tendsto (fun M : ℕ => shellApprox Fq (f j) M (A.act (fun r => c j * n r) x))
        atTop (𝓝 (f j (A.act (fun r => c j * n r) x)))) ∧
    (∀ (L : ℕ), ∀ p ∈ elemPairs k, ∀ (n : Fin d → ℤ),
      ‖∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)‖ ≤
        (2 : ℝ) ^ (k - 1) * γ_top p.1 L)
  have hae_Ω : ∀ᵐ x ∂μ, Ω_Prop x := by
    have h1 : ∀ᵐ x ∂μ, ∀ (n : Fin d → ℤ) (j : Fin k),
        (μ[f j | Fq.tailSigma]) (A.act (fun r => c j * n r) x) =
          (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x) := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro j
      exact (mp_act A (fun r => c j * n r)).quasiMeasurePreserving.ae
        (coord_tail_condExp_ae_eq F hd q (f j))
    have h2 : ∀ᵐ x ∂μ, ∀ (n : Fin d → ℤ) (j : Fin k),
        Tendsto (fun M : ℕ => shellApprox Fq (f j) M (A.act (fun r => c j * n r) x))
          atTop (𝓝 (f j (A.act (fun r => c j * n r) x))) := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro j
      have hae_M : ∀ M : ℕ, ∀ᵐ y ∂μ,
          ‖f j y - shellApprox Fq (f j) M y‖ ≤ symModulusZd F hd ⊤ (f j) (2 ^ M) := by
        intro M
        have h31 := lemma_3_1_comm Fq (hf j).1 M (p := ⊤) (Or.inr rfl)
        have hmem_app : MemLp (shellApprox Fq (f j) M) ⊤ μ :=
          ((MemLp.condExp le_top (hf j).1).sub (MemLp.condExp le_top (hf j).1)).add
            (MemLp.condExp le_top (hf j).1)
        have hmem_diff : MemLp (f j - shellApprox Fq (f j) M) ⊤ μ := (hf j).1.sub hmem_app
        filter_upwards [ae_norm_le_eLpNorm_top hmem_diff] with y hy
        exact hy.trans (h31.2.2.2.2.trans (coord_symModulus_le F hd q ⊤ (f j) (2 ^ M)))
      have hω_zero : Tendsto (fun M : ℕ => symModulusZd F hd ⊤ (f j) (2 ^ M)) atTop (𝓝 0) := by
        refine squeeze_zero (fun M => symModulusZd_nonneg F hd ⊤ (f j) (2 ^ M)) (fun M => ?_)
          (hf j).2.tendsto_atTop_zero
        have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          linarith
        calc symModulusZd F hd ⊤ (f j) (2 ^ M)
            = 1 * symModulusZd F hd ⊤ (f j) (2 ^ M) := (one_mul _).symm
          _ ≤ ((M : ℝ) + 1) * symModulusZd F hd ⊤ (f j) (2 ^ M) :=
              mul_le_mul_of_nonneg_right hM1 (symModulusZd_nonneg F hd ⊤ (f j) (2 ^ M))
      have ht_y : ∀ᵐ y ∂μ, Tendsto (fun M : ℕ => shellApprox Fq (f j) M y) atTop (𝓝 (f j y)) := by
        filter_upwards [ae_all_iff.mpr hae_M] with y hy
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hω_zero
        rw [norm_sub_rev]
        exact hy M
      exact (mp_act A (fun r => c j * n r)).quasiMeasurePreserving.ae ht_y
    have h3 : ∀ᵐ x ∂μ, ∀ (L : ℕ), ∀ p ∈ elemPairs k, ∀ (n : Fin d → ℤ),
        ‖∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)‖ ≤
          (2 : ℝ) ^ (k - 1) * γ_top p.1 L := by
      rw [ae_all_iff]; intro L
      rw [ae_all_iff]; intro p
      by_cases hp : p ∈ elemPairs k
      swap
      · exact Filter.Eventually.of_forall fun _ h => absurd h hp
      suffices h_p : ∀ᵐ x ∂μ, ∀ (n : Fin d → ℤ),
          ‖∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)‖ ≤
            (2 : ℝ) ^ (k - 1) * γ_top p.1 L by
        exact h_p.mono fun _ hx _ => hx
      rw [ae_all_iff]; intro n
      have hef := elemFactor_props Fq (fun j => (hf j).1) L p.1 p.2 (hhiS p hp)
      let h_act : Fin k → X → ℂ := fun j x =>
        elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)
      let b_j : Fin k → ℝ := fun j =>
        if j = p.1 then
          (match L with
            | 0 => 2 * N_top p.1
            | M + 1 => 2 * symModulusZd F hd ⊤ (f p.1) (2 ^ M))
        else 2 * N_top j
      have hb_nn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ b_j j := by
        intro j _
        dsimp [b_j]
        split_ifs with hji
        · cases L with
          | zero => exact mul_nonneg zero_le_two (hN_nn p.1)
          | succ M => exact mul_nonneg zero_le_two (symModulusZd_nonneg F hd ⊤ (f p.1) (2 ^ M))
        · exact mul_nonneg zero_le_two (hN_nn j)
      have heach : ∀ j ∈ (Finset.univ : Finset (Fin k)), ∀ᵐ x ∂μ, ‖h_act j x‖ ≤ b_j j := by
        intro j _
        have hmem_j : MemLp (h_act j) ⊤ μ :=
          (hef.1 j).comp_measurePreserving (mp_act A (fun r => c j * n r))
        have heq_norm : eLpNorm (h_act j) ⊤ μ = eLpNorm (elemFactor Fq f L p.1 p.2 j) ⊤ μ :=
          eLpNorm_comp_measurePreserving (hef.1 j).aestronglyMeasurable
            (mp_act A (fun r => c j * n r))
        filter_upwards [ae_norm_le_eLpNorm_top hmem_j] with x hx
        rw [heq_norm] at hx
        dsimp [b_j]
        split_ifs with hji
        · rw [hji] at hx ⊢
          have helem : elemFactor Fq f L p.1 p.2 p.1 = shellDelta Fq (f p.1) L := by
            simp [elemFactor]
          rw [helem] at hx
          have h31 := lemma_3_1_comm Fq (hf p.1).1 L (p := ⊤) (Or.inr rfl)
          cases L with
          | zero =>
              exact hx.trans
                ((h31.2.2.1 rfl).trans (mul_le_mul_of_nonneg_left (hN_top p.1) zero_le_two))
          | succ M =>
              exact hx.trans ((h31.2.2.2.1 M rfl).trans
                (mul_le_mul_of_nonneg_left (coord_symModulus_le F hd q ⊤ (f p.1) (2 ^ M))
                  zero_le_two))
        · exact hx.trans ((hef.2.2.2 j hji).trans (mul_le_mul_of_nonneg_left (hN_top j) zero_le_two))
      filter_upwards [ae_prod_norm_le Finset.univ h_act b_j hb_nn heach] with x hx
      refine hx.trans (le_of_eq ?_)
      rw [← Finset.prod_erase_mul Finset.univ b_j (Finset.mem_univ p.1)]
      have herase : ∏ j ∈ Finset.univ.erase p.1, b_j j =
          (2 : ℝ) ^ (k - 1) * ∏ j ∈ Finset.univ.erase p.1, N_top j := by
        have hcongr : ∀ j ∈ Finset.univ.erase p.1, b_j j = 2 * N_top j := by
          intro j hj
          dsimp [b_j]
          rw [if_neg (Finset.mem_erase.mp hj).1]
        have hcard : (Finset.univ.erase p.1).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_fin]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [herase]
      have hhead : b_j p.1 = match L with
          | 0 => 2 * N_top p.1
          | M + 1 => 2 * symModulusZd F hd ⊤ (f p.1) (2 ^ M) := by simp [b_j]
      rw [hhead]
      cases L with
      | zero =>
          dsimp [γ_top]
          have hprod_all : (∏ j ∈ Finset.univ.erase p.1, N_top j) * N_top p.1 =
              ∏ j : Fin k, N_top j :=
            Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ p.1)
          calc ((2 : ℝ) ^ (k - 1) * ∏ j ∈ Finset.univ.erase p.1, N_top j) * (2 * N_top p.1)
              = (2 : ℝ) ^ (k - 1) * (2 * ((∏ j ∈ Finset.univ.erase p.1, N_top j) * N_top p.1)) := by ring
            _ = (2 : ℝ) ^ (k - 1) * (2 * ∏ j : Fin k, N_top j) := by rw [hprod_all]
      | succ M =>
          dsimp [γ_top]; ring
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  -- Modulated slab sums `Y_mod L p Q s x`
  let Y_mod : ℕ → (Σ _i : Fin k, Finset (Fin k)) → MvPolynomial (Fin d) ℝ → ℕ → X → ℂ :=
    fun L p Q s x =>
      ∑ n ∈ slab d q s,
        (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q)) *
          ∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)
  have hY_norm_le : ∀ {x : X}, Ω_Prop x → ∀ (L : ℕ), ∀ p ∈ elemPairs k,
      ∀ (Q : MvPolynomial (Fin d) ℝ) {s : ℕ}, 1 ≤ s →
        ‖Y_mod L p Q s x‖ ≤ G_top L p.1 / (s : ℝ) := by
    intro x hx L p hp Q s hs
    dsimp [Y_mod]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ slab d q s,
        ‖(K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q)) *
          ∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)‖ ≤
          ‖K n‖ * ((2 : ℝ) ^ (k - 1) * γ_top p.1 L) := by
      intro n _
      rw [norm_mul, norm_mul, norm_ePhase, mul_one]
      exact mul_le_mul_of_nonneg_left (hx.2.2 L p hp n) (norm_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    calc (∑ n ∈ slab d q s, ‖K n‖) * ((2 : ℝ) ^ (k - 1) * γ_top p.1 L)
        ≤ ((3 : ℝ) ^ (d - 1) * CK / (s : ℝ)) * ((2 : ℝ) ^ (k - 1) * γ_top p.1 L) :=
          mul_le_mul_of_nonneg_right (sum_slab_norm_kernel_le hd q hs hK)
            (mul_nonneg (by positivity) (hγ_nn p.1 L))
      _ = G_top L p.1 / (s : ℝ) := by dsimp [G_top]; ring
  have hY_diff_le : ∀ {x : X}, Ω_Prop x → ∀ (L : ℕ), ∀ p ∈ elemPairs k,
      ∀ (Q Q' : MvPolynomial (Fin d) ℝ) {R_net : ℕ} {δ : ℝ}, 0 ≤ δ →
        (∀ n : Fin d → ℤ, linfNormZd n ≤ R_net →
          ‖ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q) -
            ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q')‖ ≤ δ) →
        ∀ {s : ℕ}, 1 ≤ s → s ≤ R_net →
          ‖Y_mod L p Q s x - Y_mod L p Q' s x‖ ≤ δ * (G_top L p.1 / (s : ℝ)) := by
    intro x hx L p hp Q Q' R_net δ hδ hnet_bd s hs hsR
    dsimp [Y_mod]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ slab d q s,
        ‖(K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q)) *
            (∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)) -
          (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q')) *
            (∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x))‖ ≤
          ‖K n‖ * (δ * ((2 : ℝ) ^ (k - 1) * γ_top p.1 L)) := by
      intro n hn
      have hlinf : linfNormZd n ≤ R_net := (mem_slab_iff.mp hn).2.1 ▸ hsR
      have hrew : (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q)) *
            (∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)) -
          (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q')) *
            (∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x)) =
          K n * ((ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q) -
            ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q')) *
            (∏ j : Fin k, elemFactor Fq f L p.1 p.2 j (A.act (fun r => c j * n r) x))) := by
        ring
      rw [hrew, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hnet_bd n hlinf) (hx.2.2 L p hp n) (norm_nonneg _) hδ) (norm_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    calc (∑ n ∈ slab d q s, ‖K n‖) * (δ * ((2 : ℝ) ^ (k - 1) * γ_top p.1 L))
        ≤ ((3 : ℝ) ^ (d - 1) * CK / (s : ℝ)) * (δ * ((2 : ℝ) ^ (k - 1) * γ_top p.1 L)) :=
          mul_le_mul_of_nonneg_right (sum_slab_norm_kernel_le hd q hs hK)
            (mul_nonneg hδ (mul_nonneg (by positivity) (hγ_nn p.1 L)))
      _ = δ * (G_top L p.1 / (s : ℝ)) := by dsimp [G_top]; ring
  -- Pointwise HasSum expansion of `HPosCone` on `Ω_Prop x`
  have hH_hasSum : ∀ {x : X}, Ω_Prop x → ∀ (Q : MvPolynomial (Fin d) ℝ) (R : ℕ),
      HasSum (fun L : ℕ => ∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R, Y_mod L p Q s x)
        (HPosCone F hd q c K f Q R x) := by
    intro x hx Q R
    let gShell : ℕ → ℂ := fun L => ∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R, Y_mod L p Q s x
    have hgShell_eq : ∀ L : ℕ, gShell L = ∑ n ∈ conePos d q R,
        (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q)) *
          ((∏ j : Fin k, approxExt Fq (f j) (L + 1) (A.act (fun r => c j * n r) x)) -
           (∏ j : Fin k, approxExt Fq (f j) L (A.act (fun r => c j * n r) x))) := by
      intro L
      dsimp [gShell, Y_mod]
      rw [Finset.sum_comm]
      rw [sum_conePos_eq_sum_slabs d q R]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum,
        ← prod_approxExt_sub_eq_sum_elemPairs Fq f L (fun j => A.act (fun r => c j * n r) x)]
    have htele : ∀ M : ℕ, ∑ L ∈ Finset.range (M + 1), gShell L =
        ∑ n ∈ conePos d q R,
          (K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q)) *
            ((∏ j : Fin k, shellApprox Fq (f j) M (A.act (fun r => c j * n r) x)) -
             (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x))) := by
      intro M
      simp_rw [hgShell_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum,
        Finset.sum_range_sub
          (fun L => ∏ j : Fin k, approxExt Fq (f j) L (A.act (fun r => c j * n r) x)) (M + 1)]
      congr 1
      have h0 : (∏ j : Fin k, approxExt Fq (f j) 0 (A.act (fun r => c j * n r) x)) =
          ∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun r => c j * n r) x) :=
        Finset.prod_congr rfl fun j _ => hx.1 n j
      rw [h0]; rfl
    have htend : Tendsto (fun N : ℕ => ∑ L ∈ Finset.range N, gShell L) atTop
        (𝓝 (HPosCone F hd q c K f Q R x)) := by
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      simp_rw [htele]
      unfold HPosCone
      refine tendsto_finsetSum (conePos d q R) fun n _ => ?_
      refine Tendsto.const_mul _ ?_
      refine Tendsto.sub ?_ tendsto_const_nhds
      exact tendsto_finsetProd Finset.univ fun j _ => hx.2.1 n j
    have hsum_gShell : Summable gShell := by
      have hdom : Summable (fun L : ℕ => ∑ p ∈ elemPairs k, (R : ℝ) * G_top L p.1) :=
        summable_sum fun p _ => (hG_sum p.1).mul_left (R : ℝ)
      refine Summable.of_norm_bounded hdom fun L => ?_
      dsimp [gShell]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ Finset.Icc (1 : ℕ) R, ‖Y_mod L p Q s x‖
          ≤ ∑ _s ∈ Finset.Icc (1 : ℕ) R, G_top L p.1 := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
            have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            exact (hY_norm_le hx L p hp Q hs1).trans
              (div_le_self (hG_nn L p.1) hs_r)
        _ ≤ (R : ℝ) * G_top L p.1 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hle : R + 1 - 1 ≤ R := by omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (hG_nn L p.1)
    have huniq : ∑' L : ℕ, gShell L = HPosCone F hd q c K f Q R x :=
      tendsto_nhds_unique hsum_gShell.hasSum.tendsto_sum_nat htend
    rw [← huniq]
    exact hsum_gShell.hasSum
  -- Finite-union BadEvent and Borel–Cantelli
  let DL : ℕ → ℕ := fun L => 2 ^ (L + 1) + 1
  let δ_r : ℕ → ℕ → ℝ := fun r L => (1 / 8 : ℝ) * (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 4))
  let η_fn : ℕ → ℕ → Fin k → ℝ := fun r L i =>
    G_top L i * (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 4))
  have hδ0 : ∀ r L : ℕ, 0 < δ_r r L :=
    fun r L => mul_pos (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _)
  have hδ1 : ∀ r L : ℕ, δ_r r L < 1 := by
    intro r L
    dsimp [δ_r]
    have hexp : -(((r - L : ℕ) : ℝ) / 4) ≤ 0 := by
      have : (0 : ℝ) ≤ ((r - L : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 4)) ≤ 1 := by
      calc (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 4)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = 1 := Real.rpow_zero 2
    linarith
  let netFinset : ℕ → ℕ → ℕ → Finset (MvPolynomial (Fin d) ℝ) := fun p0 r L =>
    (lemma_2_2_b hd (p := p0) (R := 2 ^ (r + 1)) Nat.one_le_two_pow (hδ0 r L) (hδ1 r L)).choose
  have hnet_spec : ∀ p0 r L : ℕ,
      (((netFinset p0 r L).card : ℝ) ≤
        (1 + 4 * Real.pi * ((Nat.choose (p0 + d) d : ℕ) : ℝ) *
          (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) / δ_r r L) ^ (Nat.choose (p0 + d) d)) ∧
      (∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ p0 →
        ∃ Q' ∈ netFinset p0 r L, ∀ n : Fin d → ℤ, linfNormZd n ≤ 2 ^ (r + 1) →
          ‖ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) Q) -
            ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) Q')‖ ≤ δ_r r L) := by
    intro p0 r L
    have hs := (lemma_2_2_b hd (p := p0) (R := 2 ^ (r + 1))
      Nat.one_le_two_pow (hδ0 r L) (hδ1 r L)).choose_spec
    exact ⟨hs.2.1, hs.2.2⟩
  let leafEvent : ℕ → ℕ → (Σ _i : Fin k, Finset (Fin k)) →
      MvPolynomial (Fin d) ℝ → ℕ → ℕ → Set X :=
    fun r L p Q' R b =>
      if 0 < G_top L p.1 then
        {x : X | η_fn r L p.1 / (4 * (DL L : ℝ)) <
          ‖∑ s ∈ (Finset.Icc (2 ^ r) R).filter (fun s => (s - 2 ^ r) % DL L = b),
            Y_mod L p Q' s x‖}
      else ∅
  let L_set : ℕ → Finset ℕ := fun r => (Finset.range (r + 1)).filter (fun L => 2 * L + 2 ≤ r)
  let BadEvent : ℕ → ℕ → Set X := fun p0 r =>
    ⋃ L ∈ L_set r, ⋃ p ∈ elemPairs k, ⋃ Q' ∈ netFinset p0 r L,
      ⋃ R ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ⋃ b ∈ Finset.range (DL L),
        leafEvent r L p Q' R b
  -- Leaf probability bound via Azuma–Hoeffding
  have hleaf_prob : ∀ (p0 r : ℕ), ∀ L ∈ L_set r, ∀ p ∈ elemPairs k,
      ∀ Q' ∈ netFinset p0 r L, ∀ R ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
      ∀ b ∈ Finset.range (DL L),
        μ (leafEvent r L p Q' R b) ≤
          ENNReal.ofReal (4 * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) := by
    intro p0 r L hL p hp Q' _ R _ b hb
    dsimp [leafEvent]
    split_ifs with hG_pos
    · have h2L2 : 2 * L + 2 ≤ r := (Finset.mem_filter.mp hL).2
      have hs0 : 4 * 2 ^ L ≤ 2 ^ r := by
        have h4 : 4 * 2 ^ L = 2 ^ (L + 2) := by rw [pow_add]; ring
        rw [h4]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hb_lt : b < 2 ^ (L + 1) + 1 := Finset.mem_range.mp hb
      let I_max : Finset ℕ := (Finset.Icc (2 ^ r) R).filter (fun s => (s - 2 ^ r) % DL L = b)
      let η_res : ℝ := η_fn r L p.1 / (4 * (DL L : ℝ))
      have hDL_pos : 1 ≤ DL L := Nat.succ_pos _
      have hη_pos : 0 < η_res := by
        dsimp [η_res, η_fn]
        exact div_pos (mul_pos hG_pos (Real.rpow_pos_of_pos zero_lt_two _))
          (mul_pos (by norm_num) (Nat.cast_pos.mpr hDL_pos))
      by_cases hI_ne : I_max.Nonempty
      · have hef := elemFactor_props Fq (fun j => (hf j).1) L p.1 p.2 (hhiS p hp)
        obtain ⟨jstar, hjstar, hjmax⟩ := Finset.exists_max_image p.2 c ⟨p.1, hhiS p hp⟩
        have hpeel : ∀ s : ℕ, 2 ^ r ≤ s →
            MemLp (Y_mod L p Q' s) ⊤ μ ∧
            AEStronglyMeasurable[F.sigma q (c jstar * (s : ℤ) + (2 ^ L : ℤ))]
              (Y_mod L p Q' s) μ ∧
            μ[Y_mod L p Q' s | F.sigma q (c jstar * (s : ℤ) - (2 ^ L : ℤ))] =ᵐ[μ] 0 :=
          fun s hs => slab_peel F q hc_inj L p.2 jstar hjstar hjmax (elemFactor Fq f L p.1 p.2)
            hef.1 hef.2.1 hef.2.2.1
            (fun n => K n * ePhase (MvPolynomial.eval (fun r => (n r : ℝ)) Q')) (hs0.trans hs)
        let c_bd : ℕ → ℝ := fun s => G_top L p.1 / (s : ℝ)
        have hc_pos : ∀ s ∈ I_max, 0 < c_bd s := by
          intro s hs
          have hs1 : 1 ≤ s :=
            Nat.one_le_two_pow.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
          exact div_pos hG_pos (Nat.cast_pos.mpr (by omega))
        have hc_ae : ∀ s ∈ I_max, ∀ᵐ x ∂μ, ‖Y_mod L p Q' s x‖ ≤ c_bd s := by
          intro s hs
          have hs1 : 1 ≤ s :=
            Nat.one_le_two_pow.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
          filter_upwards [hae_Ω] with x hx
          exact hY_norm_le hx L p hp Q' hs1
        have haz := (residue_martingale_and_azuma F q L hs0 hb_lt (hc_nz jstar) (Y_mod L p Q')
          (fun s hs => (hpeel s hs).1) (fun s hs => (hpeel s hs).2.1)
          (fun s hs => (hpeel s hs).2.2) R).2.2 c_bd η_res hη_pos hc_pos hc_ae
        refine haz.trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hexp_ge : (1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4) ≤
            (η_res ^ 2) / (4 * ∑ s ∈ I_max, (c_bd s) ^ 2) := by
          have hσ_pos : 0 < ∑ s ∈ I_max, (c_bd s) ^ 2 :=
            Finset.sum_pos (fun s hs => sq_pos_of_pos (hc_pos s hs)) hI_ne
          have hDL_le_2r : DL L ≤ 2 ^ r := by
            have h1 : DL L ≤ 2 ^ (L + 2) := by
              dsimp [DL]; have := Nat.one_le_two_pow (n := L)
              rw [show L + 2 = (L + 1) + 1 from rfl, pow_succ' 2 (L + 1), pow_succ' 2 L]
              omega
            exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hDL_r_pos : (0 : ℝ) < (DL L : ℝ) := Nat.cast_pos.mpr hDL_pos
          have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
          have hσ_le : 4 * ∑ s ∈ I_max, (c_bd s) ^ 2 ≤
              8 * (G_top L p.1) ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)) := by
            have h1 : ∑ s ∈ I_max, (c_bd s) ^ 2 ≤
                (G_top L p.1) ^ 2 *
                  (1 / (((2 ^ r : ℕ) : ℝ) ^ 2) + 1 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ))) := by
              have hrew : ∀ s : ℕ, (c_bd s) ^ 2 = (G_top L p.1) ^ 2 * (1 / (s : ℝ)) ^ 2 :=
                fun s => by dsimp [c_bd]; ring
              simp_rw [hrew, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (residue_inv_sq_sum_le Nat.one_le_two_pow hDL_pos) (sq_nonneg _)
            have h2 : 1 / (((2 ^ r : ℕ) : ℝ) ^ 2) ≤ 1 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)) := by
              rw [sq]
              exact one_div_le_one_div_of_le (mul_pos h2r_pos hDL_r_pos)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hDL_le_2r) h2r_pos.le)
            calc 4 * ∑ s ∈ I_max, (c_bd s) ^ 2
                ≤ 4 * ((G_top L p.1) ^ 2 *
                    (1 / (((2 ^ r : ℕ) : ℝ) ^ 2) + 1 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)))) :=
                  mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ ≤ 4 * ((G_top L p.1) ^ 2 *
                    (1 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)) +
                     1 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)))) := by gcongr
              _ = 8 * (G_top L p.1) ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)) := by ring
          have hstep1 : (η_res ^ 2) / (8 * (G_top L p.1) ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ))) ≤
              (η_res ^ 2) / (4 * ∑ s ∈ I_max, (c_bd s) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) hσ_pos) hσ_le
          refine le_trans ?_ hstep1
          have hcancel : (η_res ^ 2) /
              (8 * (G_top L p.1) ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL L : ℝ))) =
              (((2 ^ r : ℕ) : ℝ) / (128 * (DL L : ℝ))) *
                (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 2)) := by
            dsimp [η_res, η_fn]
            have hsq_pow : ((2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 4))) ^ 2 =
                (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
              congr 1; push_cast; ring
            have hG_ne : G_top L p.1 ≠ 0 := hG_pos.ne'
            have hDL_ne : (DL L : ℝ) ≠ 0 := hDL_r_pos.ne'
            have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := h2r_pos.ne'
            field_simp [hG_ne, hDL_ne, h2r_ne]
            rw [hsq_pow]
            ring
          rw [hcancel]
          have hDL_le_4 : (DL L : ℝ) ≤ 4 * (2 : ℝ) ^ (L : ℝ) := by
            have hnat : DL L ≤ 4 * 2 ^ L := by
              dsimp [DL]; have := Nat.one_le_two_pow (n := L)
              rw [pow_succ']; omega
            have hcast : (DL L : ℝ) ≤ ((4 * 2 ^ L : ℕ) : ℝ) := by exact_mod_cast hnat
            simpa [Nat.cast_mul, Nat.cast_pow, Real.rpow_natCast] using hcast
          have hdiv_ge : (1 / 512 : ℝ) * (2 : ℝ) ^ ((r - L : ℕ) : ℝ) ≤
              ((2 ^ r : ℕ) : ℝ) / (128 * (DL L : ℝ)) := by
            have h2r_eq : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (r : ℝ) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
            have hsub_eq : ((r - L : ℕ) : ℝ) = (r : ℝ) - (L : ℝ) := Nat.cast_sub (by omega)
            rw [h2r_eq, hsub_eq, Real.rpow_sub zero_lt_two]
            have hpowL_pos : (0 : ℝ) < (2 : ℝ) ^ (L : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
            calc (1 / 512 : ℝ) * ((2 : ℝ) ^ (r : ℝ) / (2 : ℝ) ^ (L : ℝ))
                = (2 : ℝ) ^ (r : ℝ) / (512 * (2 : ℝ) ^ (L : ℝ)) := by ring
              _ ≤ (2 : ℝ) ^ (r : ℝ) / (128 * (DL L : ℝ)) :=
                  div_le_div_of_nonneg_left (Real.rpow_pos_of_pos zero_lt_two _).le
                    (by positivity) (by linarith)
          calc (1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4)
              ≤ (1 / 512 : ℝ) * (2 : ℝ) ^ (((r - L : ℕ) : ℝ) / 2) := by
                refine mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by norm_num)
                rw [Nat.cast_sub (by omega)]
                have : 2 * (L : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast h2L2
                linarith
            _ = ((1 / 512 : ℝ) * (2 : ℝ) ^ ((r - L : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 2)) := by
                rw [mul_assoc, ← Real.rpow_add zero_lt_two]
                congr 2; ring
            _ ≤ (((2 ^ r : ℕ) : ℝ) / (128 * (DL L : ℝ))) *
                  (2 : ℝ) ^ (-(((r - L : ℕ) : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right hdiv_ge (Real.rpow_pos_of_pos zero_lt_two _).le
        dsimp [I_max, DL] at hexp_ge
        rw [neg_div, neg_mul]
        exact neg_le_neg hexp_ge
      · have hI_empty : I_max = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI_ne
        have hset_empty : {x : X | η_res < ‖∑ s ∈ I_max, Y_mod L p Q' s x‖} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            hI_empty, Finset.sum_empty, norm_zero]
          exact hη_pos.le
        change μ {x : X | η_res < ‖∑ s ∈ I_max, Y_mod L p Q' s x‖} ≤ _
        rw [hset_empty, measure_empty]
        exact zero_le
    · simp
  -- Summability of `μ (BadEvent p0 r)` over `r : ℕ`
  have hBad_tsum_ne_top : ∀ p0 : ℕ, (∑' r : ℕ, μ (BadEvent p0 r)) ≠ ⊤ := by
    intro p0
    let M_dp : ℕ := Nat.choose (p0 + d) d
    let A_net : ℝ := 1 + 32 * Real.pi * (M_dp : ℝ) * (2 : ℝ) ^ p0
    let C_cnt : ℝ := 4 * ((k * 2 ^ (k - 1) : ℕ) : ℝ) * (A_net ^ M_dp)
    let B_base : ℝ := (2 : ℝ) ^ (3 + (p0 + 1) * M_dp)
    have hA_nn : 0 ≤ A_net := by dsimp [A_net]; positivity
    have hC_nn : 0 ≤ C_cnt := by dsimp [C_cnt]; positivity
    have hB_nn : 0 ≤ B_base := by dsimp [B_base]; positivity
    have hBad_le : ∀ r : ℕ, μ (BadEvent p0 r) ≤
        ENNReal.ofReal (C_cnt * (B_base ^ r) *
          Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) := by
      intro r
      let p_leaf : ℝ≥0∞ :=
        ENNReal.ofReal (4 * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4)))
      have hu1 : μ (BadEvent p0 r) ≤
          ∑ L ∈ L_set r, ∑ p ∈ elemPairs k, ∑ Q' ∈ netFinset p0 r L,
            ∑ R ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ∑ b ∈ Finset.range (DL L), p_leaf := by
        dsimp [BadEvent]
        refine (measure_finset_biUnion_le μ (L_set r) _).trans (Finset.sum_le_sum fun L hL => ?_)
        refine (measure_finset_biUnion_le μ (elemPairs k) _).trans (Finset.sum_le_sum fun p hp => ?_)
        refine (measure_finset_biUnion_le μ (netFinset p0 r L) _).trans
          (Finset.sum_le_sum fun Q' hQ' => ?_)
        refine (measure_finset_biUnion_le μ (Finset.Ico (2 ^ r) (2 ^ (r + 1))) _).trans
          (Finset.sum_le_sum fun R hR => ?_)
        refine (measure_finset_biUnion_le μ (Finset.range (DL L)) _).trans
          (Finset.sum_le_sum fun b hb => hleaf_prob p0 r L hL p hp Q' hQ' R hR b hb)
      refine hu1.trans ?_
      have hcard_net : ∀ L ∈ L_set r,
          ((netFinset p0 r L).card : ℝ) ≤
            (A_net ^ M_dp) * (((2 : ℝ) ^ ((p0 + 1) * M_dp)) ^ r) := by
        intro L _
        refine ((hnet_spec p0 r L).1).trans ?_
        have hbase : 1 + 4 * Real.pi * (M_dp : ℝ) * (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) / δ_r r L ≤
            A_net * ((2 : ℝ) ^ (p0 + 1)) ^ r := by
          have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (p0 + 1)) ^ r :=
            one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          have h2 : (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) = (2 : ℝ) ^ p0 * ((2 : ℝ) ^ p0) ^ r := by
            push_cast
            rw [pow_succ', mul_pow, pow_right_comm]
          have h3 : 1 / δ_r r L ≤ 8 * (2 : ℝ) ^ r := by
            have h3_eq : 1 / δ_r r L = 8 * (2 : ℝ) ^ (((r - L : ℕ) : ℝ) / 4) := by
              dsimp [δ_r]
              have hp_ne : (2 : ℝ) ^ (((r - L : ℕ) : ℝ) / 4) ≠ 0 :=
                (Real.rpow_pos_of_pos zero_lt_two _).ne'
              rw [Real.rpow_neg zero_le_two]
              field_simp [hp_ne]
            rw [h3_eq]
            have hexp : ((r - L : ℕ) : ℝ) / 4 ≤ (r : ℝ) := by
              have : ((r - L : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r L
              linarith
            calc (8 : ℝ) * (2 : ℝ) ^ (((r - L : ℕ) : ℝ) / 4)
                ≤ 8 * (2 : ℝ) ^ (r : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
                    (by norm_num)
              _ = 8 * (2 : ℝ) ^ r := by rw [Real.rpow_natCast]
          have h4 : 4 * Real.pi * (M_dp : ℝ) * (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) / δ_r r L ≤
              (32 * Real.pi * (M_dp : ℝ) * (2 : ℝ) ^ p0) * ((2 : ℝ) ^ (p0 + 1)) ^ r := by
            rw [div_eq_mul_one_div, h2]
            calc 4 * Real.pi * (M_dp : ℝ) * ((2 : ℝ) ^ p0 * ((2 : ℝ) ^ p0) ^ r) * (1 / δ_r r L)
                ≤ 4 * Real.pi * (M_dp : ℝ) * ((2 : ℝ) ^ p0 * ((2 : ℝ) ^ p0) ^ r) *
                    (8 * (2 : ℝ) ^ r) :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = (32 * Real.pi * (M_dp : ℝ) * (2 : ℝ) ^ p0) *
                    (((2 : ℝ) ^ p0) ^ r * (2 : ℝ) ^ r) := by ring
              _ = (32 * Real.pi * (M_dp : ℝ) * (2 : ℝ) ^ p0) * ((2 : ℝ) ^ (p0 + 1)) ^ r := by
                  rw [← mul_pow, pow_succ]
          dsimp [A_net]
          calc 1 + 4 * Real.pi * (M_dp : ℝ) * (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) / δ_r r L
              ≤ ((2 : ℝ) ^ (p0 + 1)) ^ r +
                  (32 * Real.pi * (M_dp : ℝ) * (2 : ℝ) ^ p0) * ((2 : ℝ) ^ (p0 + 1)) ^ r :=
                add_le_add h1 h4
            _ = (1 + 32 * Real.pi * (M_dp : ℝ) * (2 : ℝ) ^ p0) * ((2 : ℝ) ^ (p0 + 1)) ^ r := by
                ring
        have hbase_nn : 0 ≤ 1 + 4 * Real.pi * (M_dp : ℝ) *
            (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) / δ_r r L := by
          have := hδ0 r L
          positivity
        calc (1 + 4 * Real.pi * (M_dp : ℝ) * (((2 ^ (r + 1) : ℕ) : ℝ) ^ p0) / δ_r r L) ^ M_dp
            ≤ (A_net * ((2 : ℝ) ^ (p0 + 1)) ^ r) ^ M_dp :=
              pow_le_pow_left₀ hbase_nn hbase M_dp
          _ = (A_net ^ M_dp) * (((2 : ℝ) ^ ((p0 + 1) * M_dp)) ^ r) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              congr 1; ring_nf
      have hcard_Ico : (Finset.Ico (2 ^ r) (2 ^ (r + 1))).card = 2 ^ r := by
        rw [Nat.card_Ico, pow_succ]; omega
      have hDL_le_2r : ∀ L ∈ L_set r, DL L ≤ 2 ^ r := by
        intro L hL
        have h2L2 : 2 * L + 2 ≤ r := (Finset.mem_filter.mp hL).2
        have h1 : DL L ≤ 2 ^ (L + 2) := by
          dsimp [DL]; have := Nat.one_le_two_pow (n := L)
          rw [show L + 2 = (L + 1) + 1 from rfl, pow_succ' 2 (L + 1), pow_succ' 2 L]
          omega
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hcard_Lset : ((L_set r).card : ℝ) ≤ (2 : ℝ) ^ r := by
        have hsub : (L_set r).card ≤ r + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        have h2r_all : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
          intro n
          induction n with
          | zero => decide
          | succ m ih =>
              have := Nat.one_le_two_pow (n := m)
              rw [pow_succ']; omega
        exact_mod_cast hsub.trans (h2r_all r)
      -- Collapse the nested constant sum in `ℝ≥0∞`
      have hcollapse : ∑ L ∈ L_set r, ∑ _p ∈ elemPairs k, ∑ _Q' ∈ netFinset p0 r L,
          ∑ _R ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ∑ _b ∈ Finset.range (DL L), p_leaf =
          ENNReal.ofReal ((∑ L ∈ L_set r, ((k * 2 ^ (k - 1) : ℕ) : ℝ) *
            ((netFinset p0 r L).card : ℝ) * ((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)) *
            (4 * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4)))) := by
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ => ?_
        dsimp [p_leaf]
        simp only [Finset.sum_const, card_elemPairs hk, hcard_Ico, Finset.card_range, nsmul_eq_mul]
        have hnat_cast : ∀ m : ℕ, (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) :=
          fun m => (ENNReal.ofReal_natCast m).symm
        rw [hnat_cast (k * 2 ^ (k - 1)), hnat_cast (netFinset p0 r L).card,
          hnat_cast (2 ^ r), hnat_cast (DL L)]
        repeat rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [hcollapse]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcnt_le : ∑ L ∈ L_set r, ((k * 2 ^ (k - 1) : ℕ) : ℝ) *
            ((netFinset p0 r L).card : ℝ) * ((2 ^ r : ℕ) : ℝ) * (DL L : ℝ) ≤
            (((k * 2 ^ (k - 1) : ℕ) : ℝ) * (A_net ^ M_dp)) * (B_base ^ r) := by
        have hterm : ∀ L ∈ L_set r,
            ((k * 2 ^ (k - 1) : ℕ) : ℝ) * ((netFinset p0 r L).card : ℝ) *
              ((2 ^ r : ℕ) : ℝ) * (DL L : ℝ) ≤
            ((k * 2 ^ (k - 1) : ℕ) : ℝ) * ((A_net ^ M_dp) * (((2 : ℝ) ^ ((p0 + 1) * M_dp)) ^ r)) *
              ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r) := by
          intro L hL
          have h1 := hcard_net L hL
          have h2 : (DL L : ℝ) ≤ (2 : ℝ) ^ r := by
            have : (DL L : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hDL_le_2r L hL
            simpa using this
          have h2r_cast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
          rw [h2r_cast]
          gcongr
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((L_set r).card : ℝ) *
              (((k * 2 ^ (k - 1) : ℕ) : ℝ) *
                ((A_net ^ M_dp) * (((2 : ℝ) ^ ((p0 + 1) * M_dp)) ^ r)) *
                ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r))
            ≤ ((2 : ℝ) ^ r) *
              (((k * 2 ^ (k - 1) : ℕ) : ℝ) *
                ((A_net ^ M_dp) * (((2 : ℝ) ^ ((p0 + 1) * M_dp)) ^ r)) *
                ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r)) :=
              mul_le_mul_of_nonneg_right hcard_Lset (by positivity)
          _ = (((k * 2 ^ (k - 1) : ℕ) : ℝ) * (A_net ^ M_dp)) *
              (((2 : ℝ) ^ r) * ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r) *
                (((2 : ℝ) ^ ((p0 + 1) * M_dp)) ^ r)) := by ring
          _ = (((k * 2 ^ (k - 1) : ℕ) : ℝ) * (A_net ^ M_dp)) * (B_base ^ r) := by
              congr 1
              dsimp [B_base]
              rw [pow_add, mul_pow, show ((2 : ℝ) ^ 3) ^ r =
                ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r) by
                rw [show (2 : ℝ) ^ 3 = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]]
      calc (∑ L ∈ L_set r, ((k * 2 ^ (k - 1) : ℕ) : ℝ) *
              ((netFinset p0 r L).card : ℝ) * ((2 ^ r : ℕ) : ℝ) * (DL L : ℝ)) *
            (4 * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4)))
          ≤ ((((k * 2 ^ (k - 1) : ℕ) : ℝ) * (A_net ^ M_dp)) * (B_base ^ r)) *
            (4 * Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_right hcnt_le (by positivity)
        _ = C_cnt * (B_base ^ r) *
            Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4)) := by
            dsimp [C_cnt]; ring
    have hsum_real := superexp_summable hC_nn hB_nn
    have hlt : (∑' r : ℕ, μ (BadEvent p0 r)) < ⊤ := by
      calc ∑' r : ℕ, μ (BadEvent p0 r)
          ≤ ∑' r : ℕ, ENNReal.ofReal (C_cnt * (B_base ^ r) *
              Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) := tsum_le_tsum hBad_le
        _ = ENNReal.ofReal (∑' r : ℕ, C_cnt * (B_base ^ r) *
              Real.exp (-(1 / 512 : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 4))) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun _ => mul_nonneg (mul_nonneg hC_nn (pow_nonneg hB_nn _)) (Real.exp_pos _).le)
              hsum_real).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlt.ne
  -- Full-measure event `X0_cone` via `ae_eventually_notMem`
  have hae_notBad : ∀ᵐ x ∂μ, ∀ p0 : ℕ, ∃ r_bad : ℕ, ∀ r ≥ r_bad, x ∉ BadEvent p0 r := by
    rw [ae_all_iff]
    intro p0
    filter_upwards [ae_eventually_notMem (hBad_tsum_ne_top p0)] with x hx
    exact Filter.eventually_atTop.mp hx
  let X0_cone : Set X :=
    {x : X | Ω_Prop x ∧ ∀ p0 : ℕ, ∃ r_bad : ℕ, ∀ r ≥ r_bad, x ∉ BadEvent p0 r}
  have hX0_null : μ X0_coneᶜ = 0 := by
    have hae_X0 : ∀ᵐ x ∂μ, x ∈ X0_cone := by
      filter_upwards [hae_Ω, hae_notBad] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    exact ae_iff.mp hae_X0
  refine ⟨X0_cone, hX0_null, fun x hx p0 => ?_⟩
  rcases hx with ⟨hxΩ, hx_bad_all⟩
  obtain ⟨r_bad, hr_bad⟩ := hx_bad_all p0
  -- Good-block prefix bound: for `r ≥ max (2*L+2) r_bad`, `‖∑_{2^r ≤ s ≤ R} Y_mod L p Q s x‖ ≤ η_fn r L p.1`
  have hgood_pref : ∀ (L r : ℕ), max (2 * L + 2) r_bad ≤ r →
      ∀ p ∈ elemPairs k, ∀ R ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
      ∀ (Q : MvPolynomial (Fin d) ℝ), Q.totalDegree ≤ p0 →
        ‖∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q s x‖ ≤ η_fn r L p.1 := by
    intro L r hr_ge p hp R hR Q hQ
    have h2L2 : 2 * L + 2 ≤ r := (le_max_left _ _).trans hr_ge
    have hr_ge_bad : r_bad ≤ r := (le_max_right _ _).trans hr_ge
    have hnot_bad : x ∉ BadEvent p0 r := hr_bad r hr_ge_bad
    by_cases hG_pos : 0 < G_top L p.1
    · obtain ⟨Q', hQ'_mem, hQ'_net⟩ := (hnet_spec p0 r L).2 Q hQ
      have hL_mem : L ∈ L_set r :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2L2⟩
      have hres_le : ∀ b ∈ Finset.range (DL L),
          ‖∑ s ∈ (Finset.Icc (2 ^ r) R).filter (fun s => (s - 2 ^ r) % DL L = b),
            Y_mod L p Q' s x‖ ≤ η_fn r L p.1 / (4 * (DL L : ℝ)) := by
        intro b hb
        by_contra hlt
        rw [not_le] at hlt
        apply hnot_bad
        dsimp [BadEvent]
        refine Set.mem_biUnion hL_mem (Set.mem_biUnion hp (Set.mem_biUnion hQ'_mem
          (Set.mem_biUnion hR (Set.mem_biUnion hb ?_))))
        dsimp [leafEvent]
        rw [if_pos hG_pos]
        exact hlt
      have hDL_pos : 1 ≤ DL L := Nat.succ_pos _
      have hQ'_sum_le : ‖∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q' s x‖ ≤ η_fn r L p.1 / 4 := by
        have hbi : Finset.Icc (2 ^ r) R =
            (Finset.range (DL L)).biUnion
              (fun b => (Finset.Icc (2 ^ r) R).filter (fun s => (s - 2 ^ r) % DL L = b)) := by
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun hs => ⟨(s - 2 ^ r) % DL L, Nat.mod_lt _ hDL_pos, hs, rfl⟩,
            fun ⟨_, _, hs, _⟩ => hs⟩
        have hdisj : ((Finset.range (DL L) : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun b => (Finset.Icc (2 ^ r) R).filter (fun s => (s - 2 ^ r) % DL L = b)) := by
          intro b1 _ b2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro s hs1 hs2; simp only [Finset.mem_filter] at hs1 hs2; omega
        rw [hbi, Finset.sum_biUnion hdisj]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hres_le).trans ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hDL_ne : (DL L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        refine le_of_eq ?_
        field_simp [hDL_ne]
      have hdiff_sum_le : ‖(∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q s x) -
          (∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q' s x)‖ ≤ η_fn r L p.1 / 8 := by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hR_ico := Finset.mem_Ico.mp hR
        have hterm : ∀ s ∈ Finset.Icc (2 ^ r) R,
            ‖Y_mod L p Q s x - Y_mod L p Q' s x‖ ≤
              δ_r r L * (G_top L p.1 / ((2 ^ r : ℕ) : ℝ)) := by
          intro s hs
          have hs_icc := Finset.mem_Icc.mp hs
          have hs1 : 1 ≤ s := Nat.one_le_two_pow.trans hs_icc.1
          have hs_le : s ≤ 2 ^ (r + 1) := hs_icc.2.trans (Nat.le_of_lt hR_ico.2)
          refine (hY_diff_le hxΩ L p hp Q Q' (hδ0 r L).le hQ'_net hs1 hs_le).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (hδ0 r L).le
          exact div_le_div_of_nonneg_left (hG_nn L p.1) (by positivity)
            (by exact_mod_cast hs_icc.1)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard_le : ((R + 1 - 2 ^ r : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
          have : R + 1 - 2 ^ r ≤ 2 ^ r := by
            have := hR_ico.2
            rw [pow_succ] at this; omega
          exact_mod_cast this
        calc ((R + 1 - 2 ^ r : ℕ) : ℝ) * (δ_r r L * (G_top L p.1 / ((2 ^ r : ℕ) : ℝ)))
            ≤ ((2 ^ r : ℕ) : ℝ) * (δ_r r L * (G_top L p.1 / ((2 ^ r : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_le
                (mul_nonneg (hδ0 r L).le (div_nonneg (hG_nn L p.1) (Nat.cast_nonneg _)))
          _ = δ_r r L * G_top L p.1 := by
              have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h2r_ne]
          _ = η_fn r L p.1 / 8 := by dsimp [δ_r, η_fn]; ring
      have hη_nn : 0 ≤ η_fn r L p.1 :=
        mul_nonneg (hG_nn L p.1) (Real.rpow_pos_of_pos zero_lt_two _).le
      have hsplit : (∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q s x) =
          ((∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q s x) -
            (∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q' s x)) +
          (∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q' s x) := by ring
      rw [hsplit]
      have htri := norm_add_le
        ((∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q s x) -
          (∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q' s x))
        (∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q' s x)
      linarith
    · have hG0 : G_top L p.1 = 0 := le_antisymm (not_lt.mp hG_pos) (hG_nn L p.1)
      have h0 : ∑ s ∈ Finset.Icc (2 ^ r) R, Y_mod L p Q s x = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs1 : 1 ≤ s := Nat.one_le_two_pow.trans (Finset.mem_Icc.mp hs).1
        have hbd := hY_norm_le hxΩ L p hp Q hs1
        rw [hG0, zero_div] at hbd
        exact norm_le_zero_iff.mp hbd
      rw [h0, norm_zero]
      dsimp [η_fn]
      rw [hG0, zero_mul]
  -- Good-block subinterval bound (`≤ 2 * η_fn r L p.1`) and trivial block bound (`≤ G_top L p.1`)
  have hgood_blk : ∀ (L r : ℕ), max (2 * L + 2) r_bad ≤ r →
      ∀ p ∈ elemPairs k, ∀ (Q : MvPolynomial (Fin d) ℝ), Q.totalDegree ≤ p0 →
      ∀ (a b : ℕ),
        ‖∑ s ∈ (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
          Y_mod L p Q s x‖ ≤ 2 * η_fn r L p.1 := by
    intro L r hr_ge p hp Q hQ a b
    have hη_nn : 0 ≤ η_fn r L p.1 :=
      mul_nonneg (hG_nn L p.1) (Real.rpow_pos_of_pos zero_lt_two _).le
    exact block_subinterval_norm_le r (fun s => Y_mod L p Q s x) hη_nn
      (fun R hR => hgood_pref L r hr_ge p hp R hR Q hQ) a b
  have htriv_blk : ∀ (L r : ℕ), ∀ p ∈ elemPairs k, ∀ (Q : MvPolynomial (Fin d) ℝ),
      ∀ (a b : ℕ),
        ‖∑ s ∈ (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
          Y_mod L p Q s x‖ ≤ G_top L p.1 := by
    intro L r p hp Q a b
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)) ⊆
        Finset.Ico (2 ^ r) (2 ^ (r + 1)) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      exact hs.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
    have hterm : ∀ s ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
        ‖Y_mod L p Q s x‖ ≤ G_top L p.1 / ((2 ^ r : ℕ) : ℝ) := by
      intro s hs
      have hs_ico := Finset.mem_Ico.mp hs
      have hs1 : 1 ≤ s := Nat.one_le_two_pow.trans hs_ico.1
      exact (hY_norm_le hxΩ L p hp Q hs1).trans
        (div_le_div_of_nonneg_left (hG_nn L p.1) (by positivity) (by exact_mod_cast hs_ico.1))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : 2 ^ (r + 1) - 2 ^ r = 2 ^ r := by rw [pow_succ]; omega
    rw [hcard]
    have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
    exact le_of_eq (mul_div_cancel₀ _ h2r_ne)
  -- Dyadic partition of `Finset.Icc a b` for `1 ≤ a`
  have hdyadic_split : ∀ (a b : ℕ), 1 ≤ a → ∀ (φ : ℕ → ℂ),
      ∑ s ∈ Finset.Icc a b, φ s =
        ∑ r ∈ Finset.range (Nat.log 2 b + 1),
          ∑ s ∈ (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)), φ s := by
    intro a b ha φ
    let blk : ℕ → Finset ℕ := fun r =>
      (Finset.Icc a b).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1))
    have hbi : Finset.Icc a b = (Finset.range (Nat.log 2 b + 1)).biUnion blk := by
      ext s
      simp only [blk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨has, hsb⟩ => ?_, fun ⟨_, _, ⟨has, hsb⟩, _⟩ => ⟨has, hsb⟩⟩
      have hs1 : 1 ≤ s := ha.trans has
      have hs_lt : s < 2 ^ (Nat.log 2 b + 1) :=
        lt_of_le_of_lt hsb (Nat.lt_pow_succ_log_self (by decide) b)
      refine ⟨Nat.log 2 s, (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hs_lt,
        ⟨has, hsb⟩, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) s⟩
    have hdisj : ((Finset.range (Nat.log 2 b + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint blk := by
      intro r1 _ r2 _ hne
      change Disjoint (blk r1) (blk r2)
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [blk, Finset.mem_filter] at hs1 hs2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (r1 + 1) ≤ 2 ^ r2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : 2 ^ (r2 + 1) ≤ 2 ^ r1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
  -- Geometric decay parameter `ρ = 2^(-1/4) ∈ (0, 1)`
  let ρ : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]
    calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      _ = 1 := Real.rpow_zero 2
  have hρ_pow : ∀ m : ℕ, (2 : ℝ) ^ (-((m : ℝ) / 4)) = ρ ^ m := by
    intro m
    dsimp [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hgeom_ρ : Summable (fun m : ℕ => ρ ^ m) :=
    summable_geometric_of_lt_one hρ_pos.le hρ_lt1
  have htsum_ρ : ∑' m : ℕ, ρ ^ m = (1 - ρ)⁻¹ :=
    tsum_geometric_of_lt_one hρ_pos.le hρ_lt1
  -- Uniform prefix bound across all `R ≥ 1` and `Q.totalDegree ≤ p0` for each `(L, p)`
  let wL : ℕ → Fin k → ℝ := fun L i =>
    (2 * ((L : ℝ) + 1) + (r_bad : ℝ) + 2 * (1 - ρ)⁻¹) * G_top L i
  have hwL_nn : ∀ (L : ℕ) (i : Fin k), 0 ≤ wL L i := by
    intro L i
    dsimp [wL]
    have : 0 < 1 - ρ := by linarith
    exact mul_nonneg (by positivity) (hG_nn L i)
  have hwL_sum : ∀ i : Fin k, Summable (fun L : ℕ => wL L i) := by
    intro i
    have hrew : (fun L : ℕ => wL L i) =
        fun L : ℕ => 2 * (((L : ℝ) + 1) * G_top L i) +
          ((r_bad : ℝ) + 2 * (1 - ρ)⁻¹) * G_top L i := by
      ext L; dsimp [wL]; ring
    rw [hrew]
    exact ((hG_log_sum i).mul_left 2).add ((hG_sum i).mul_left _)
  have hpref_unif : ∀ (L : ℕ), ∀ p ∈ elemPairs k, ∀ {R : ℕ}, 1 ≤ R →
      ∀ (Q : MvPolynomial (Fin d) ℝ), Q.totalDegree ≤ p0 →
        ‖∑ s ∈ Finset.Icc (1 : ℕ) R, Y_mod L p Q s x‖ ≤ wL L p.1 := by
    intro L p hp R hR Q hQ
    rw [hdyadic_split 1 R le_rfl]
    refine (norm_sum_le _ _).trans ?_
    let r0 : ℕ := max (2 * L + 2) r_bad
    let M_R : ℕ := Nat.log 2 R + 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M_R) (fun r => r < r0)]
    have hnear_le : ∑ r ∈ (Finset.range M_R).filter (fun r => r < r0),
        ‖∑ s ∈ (Finset.Icc (1 : ℕ) R).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
          Y_mod L p Q s x‖ ≤
        (2 * ((L : ℝ) + 1) + (r_bad : ℝ)) * G_top L p.1 := by
      refine (Finset.sum_le_sum fun r _ => htriv_blk L r p hp Q 1 R).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hG_nn L p.1)
      have hsub : (Finset.range M_R).filter (fun r => r < r0) ⊆ Finset.range r0 := by
        intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      have hcard : (((Finset.range M_R).filter (fun r => r < r0)).card : ℝ) ≤ (r0 : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        exact_mod_cast this
      have hr0_le : (r0 : ℝ) ≤ 2 * ((L : ℝ) + 1) + (r_bad : ℝ) := by
        have : r0 ≤ (2 * L + 2) + r_bad := max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
        have hcast : (r0 : ℝ) ≤ (((2 * L + 2) + r_bad : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      exact hcard.trans hr0_le
    have hfar_le : ∑ r ∈ (Finset.range M_R).filter (fun r => ¬ r < r0),
        ‖∑ s ∈ (Finset.Icc (1 : ℕ) R).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
          Y_mod L p Q s x‖ ≤
        2 * (1 - ρ)⁻¹ * G_top L p.1 := by
      let S_far := (Finset.range M_R).filter (fun r => ¬ r < r0)
      have hterm : ∀ r ∈ S_far,
          ‖∑ s ∈ (Finset.Icc (1 : ℕ) R).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
            Y_mod L p Q s x‖ ≤
          2 * G_top L p.1 * (ρ ^ (r - r0)) := by
        intro r hr
        have hr0_le_r : r0 ≤ r := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
        refine (hgood_blk L r hr0_le_r p hp Q hQ 1 R).trans ?_
        dsimp [η_fn]
        rw [hρ_pow (r - L), ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (hG_nn L p.1))
        have hexp : r - r0 ≤ r - L := by
          have : L ≤ r0 := le_trans (by omega) (le_max_left (2 * L + 2) r_bad)
          omega
        exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hexp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hinj : Set.InjOn (fun r => r - r0) S_far := by
        intro r1 hr1 r2 hr2 heq
        have h1 : r0 ≤ r1 := Nat.le_of_not_lt (Finset.mem_filter.mp hr1).2
        have h2 : r0 ≤ r2 := Nat.le_of_not_lt (Finset.mem_filter.mp hr2).2
        dsimp only at heq
        omega
      rw [← Finset.sum_image hinj]
      have hsum_img : ∑ m ∈ S_far.image (fun r => r - r0), ρ ^ m ≤ (1 - ρ)⁻¹ := by
        rw [← htsum_ρ]
        exact hgeom_ρ.sum_le_tsum _ (fun _ _ => pow_nonneg hρ_pos.le _)
      calc (2 * G_top L p.1) * (∑ m ∈ S_far.image (fun r => r - r0), ρ ^ m)
          ≤ (2 * G_top L p.1) * (1 - ρ)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_img (mul_nonneg zero_le_two (hG_nn L p.1))
        _ = 2 * (1 - ρ)⁻¹ * G_top L p.1 := by ring
    dsimp [wL]
    linarith
  -- Total uniform bound `B` and Uniform Cauchy across `Q.totalDegree ≤ p0`
  let W_tot : ℕ → ℝ := fun L => ∑ p ∈ elemPairs k, wL L p.1
  have hW_nn : ∀ L : ℕ, 0 ≤ W_tot L :=
    fun L => Finset.sum_nonneg fun p _ => hwL_nn L p.1
  have hW_sum : Summable W_tot :=
    summable_sum fun p _ => hwL_sum p.1
  refine ⟨?_, ⟨∑' L : ℕ, W_tot L, fun R hR Q hQ => ?_⟩⟩
  · -- Part 1: Uniform Cauchy convergence
    intro ε hε
    have htail_zero : Tendsto (fun N : ℕ => ∑' m : ℕ, 2 * W_tot (m + N)) atTop (𝓝 0) := by
      have h2W : Summable (fun L : ℕ => 2 * W_tot L) := hW_sum.mul_left 2
      have ht := h2W.tendsto_sum_tsum_nat
      have heq : ∀ N : ℕ, ∑' m : ℕ, 2 * W_tot (m + N) =
          (∑' L : ℕ, 2 * W_tot L) - ∑ L ∈ Finset.range N, 2 * W_tot L := by
        intro N
        rw [← Summable.sum_add_tsum_nat_add N h2W]; ring
      simp_rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' L : ℕ, 2 * W_tot L)).sub ht
    obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.mp htail_zero) (ε / 2) (by linarith)
    have htail_lt : ∑' m : ℕ, 2 * W_tot (m + L0) < ε / 2 := by
      have h0 := hL0 L0 le_rfl
      have hnn : 0 ≤ ∑' m : ℕ, 2 * W_tot (m + L0) :=
        tsum_nonneg fun m => mul_nonneg zero_le_two (hW_nn _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
      exact h0
    let C_head : ℝ := ∑ L ∈ Finset.range L0, ∑ p ∈ elemPairs k, 2 * (1 - ρ)⁻¹ * G_top L p.1
    have hhead_zero : Tendsto (fun m : ℕ => C_head * (ρ ^ m)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).const_mul C_head
    obtain ⟨m1, hm1⟩ := (Metric.tendsto_atTop.mp hhead_zero) (ε / 2) (by linarith)
    let r1 : ℕ := max (max (2 * L0 + 2) r_bad) (L0 + m1)
    have hr1_m1 : m1 ≤ r1 - L0 := by dsimp [r1]; omega
    have hhead_lt : C_head * (ρ ^ (r1 - L0)) < ε / 2 := by
      have h0 := hm1 (r1 - L0) hr1_m1
      have hC_nn : 0 ≤ C_head := by
        dsimp [C_head]
        have : 0 < 1 - ρ := by linarith
        exact Finset.sum_nonneg fun L _ => Finset.sum_nonneg fun p _ =>
          mul_nonneg (by positivity) (hG_nn L p.1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (pow_nonneg hρ_pos.le _))] at h0
      exact h0
    refine ⟨2 ^ r1, Nat.one_le_two_pow, fun R1 R2 hR1 hR2 Q hQ => ?_⟩
    have hR1_ge1 : 1 ≤ R1 := Nat.one_le_two_pow.trans hR1
    have hR2_ge1 : 1 ≤ R2 := hR1_ge1.trans hR2
    let dGL : ℕ → ℂ := fun L =>
      (∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R2, Y_mod L p Q s x) -
      (∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R1, Y_mod L p Q s x)
    have hdGL_has : HasSum dGL
        (HPosCone F hd q c K f Q R2 x - HPosCone F hd q c K f Q R1 x) :=
      (hH_hasSum hxΩ Q R2).sub (hH_hasSum hxΩ Q R1)
    have hdGL_eq : ∀ L : ℕ, dGL L =
        ∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (R1 + 1) R2, Y_mod L p Q s x := by
      intro L
      dsimp [dGL]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hunion : Finset.Icc (1 : ℕ) R2 = Finset.Icc (1 : ℕ) R1 ∪ Finset.Icc (R1 + 1) R2 := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) R1) (Finset.Icc (R1 + 1) R2) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2; simp only [Finset.mem_Icc] at hs1 hs2; omega
      rw [hunion, Finset.sum_union hdisj]; ring
    have hdGL_bd : ∀ L : ℕ, ‖dGL L‖ ≤ 2 * W_tot L := by
      intro L
      dsimp [dGL, W_tot]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R2, Y_mod L p Q s x‖ ≤
          ∑ p ∈ elemPairs k, wL L p.1 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => hpref_unif L p hp hR2_ge1 Q hQ)
      have h2 : ‖∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R1, Y_mod L p Q s x‖ ≤
          ∑ p ∈ elemPairs k, wL L p.1 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => hpref_unif L p hp hR1_ge1 Q hQ)
      linarith
    have hdGL_head_bd : ∀ L ∈ Finset.range L0,
        ‖dGL L‖ ≤ (∑ p ∈ elemPairs k, 2 * (1 - ρ)⁻¹ * G_top L p.1) * (ρ ^ (r1 - L0)) := by
      intro L hL
      have hL_lt : L < L0 := Finset.mem_range.mp hL
      rw [hdGL_eq L, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [hdyadic_split (R1 + 1) R2 (by omega)]
      refine (norm_sum_le _ _).trans ?_
      let M2 : ℕ := Nat.log 2 R2 + 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M2) (fun r => r < r1)]
      have hlow_zero : ∑ r ∈ (Finset.range M2).filter (fun r => r < r1),
          ‖∑ s ∈ (Finset.Icc (R1 + 1) R2).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
            Y_mod L p Q s x‖ = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt : r < r1 := (Finset.mem_filter.mp hr).2
        have hpow_le : 2 ^ (r + 1) ≤ 2 ^ r1 := Nat.pow_le_pow_right (by decide) (by omega)
        have hempty : (Finset.Icc (R1 + 1) R2).filter
            (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun s hs => by
            rw [Finset.mem_Icc] at hs
            omega
        rw [hempty, Finset.sum_empty, norm_zero]
      rw [hlow_zero, zero_add]
      let S_hi := (Finset.range M2).filter (fun r => ¬ r < r1)
      have hterm : ∀ r ∈ S_hi,
          ‖∑ s ∈ (Finset.Icc (R1 + 1) R2).filter (fun s => 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)),
            Y_mod L p Q s x‖ ≤
          (2 * G_top L p.1 * (ρ ^ (r1 - L0))) * (ρ ^ (r - r1)) := by
        intro r hr
        have hr1_le : r1 ≤ r := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
        have hr_good : max (2 * L + 2) r_bad ≤ r := by
          have : max (2 * L + 2) r_bad ≤ r1 := by
            have h1 : max (2 * L0 + 2) r_bad ≤ r1 := le_max_left _ _
            have h2 : max (2 * L + 2) r_bad ≤ max (2 * L0 + 2) r_bad :=
              max_le_max (by omega) le_rfl
            exact h2.trans h1
          exact this.trans hr1_le
        refine (hgood_blk L r hr_good p hp Q hQ (R1 + 1) R2).trans ?_
        dsimp [η_fn]
        rw [hρ_pow (r - L), ← mul_assoc, mul_assoc (2 * G_top L p.1), ← pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (hG_nn L p.1))
        have hexp : (r1 - L0) + (r - r1) ≤ r - L := by
          have : L0 ≤ r1 := le_trans (Nat.le_add_right L0 m1) (le_max_right _ _)
          omega
        exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hexp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hinj : Set.InjOn (fun r => r - r1) S_hi := by
        intro ra hra rb hrb heq
        have ha : r1 ≤ ra := Nat.le_of_not_lt (Finset.mem_filter.mp hra).2
        have hb : r1 ≤ rb := Nat.le_of_not_lt (Finset.mem_filter.mp hrb).2
        dsimp only at heq
        omega
      rw [← Finset.sum_image hinj]
      have hsum_img : ∑ m ∈ S_hi.image (fun r => r - r1), ρ ^ m ≤ (1 - ρ)⁻¹ := by
        rw [← htsum_ρ]
        exact hgeom_ρ.sum_le_tsum _ (fun _ _ => pow_nonneg hρ_pos.le _)
      calc (2 * G_top L p.1 * (ρ ^ (r1 - L0))) * (∑ m ∈ S_hi.image (fun r => r - r1), ρ ^ m)
          ≤ (2 * G_top L p.1 * (ρ ^ (r1 - L0))) * (1 - ρ)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_img
              (mul_nonneg (mul_nonneg zero_le_two (hG_nn L p.1)) (pow_nonneg hρ_pos.le _))
        _ = (2 * (1 - ρ)⁻¹ * G_top L p.1) * (ρ ^ (r1 - L0)) := by ring
    have hsum_dGL : Summable dGL := hdGL_has.summable
    rw [← hdGL_has.tsum_eq, ← Summable.sum_add_tsum_nat_add L0 hsum_dGL]
    have hhead_sum : ‖∑ L ∈ Finset.range L0, dGL L‖ ≤ C_head * (ρ ^ (r1 - L0)) := by
      dsimp [C_head]
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hdGL_head_bd)
    have htail_sum : ‖∑' m : ℕ, dGL (m + L0)‖ ≤ ∑' m : ℕ, 2 * W_tot (m + L0) := by
      have hdom_shift : Summable (fun m : ℕ => 2 * W_tot (m + L0)) :=
        (summable_nat_add_iff L0).mpr (hW_sum.mul_left 2)
      have hnb : Summable (fun m : ℕ => ‖dGL (m + L0)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => hdGL_bd (m + L0)) hdom_shift
      exact (norm_tsum_le_tsum_norm hnb).trans
        (Summable.tsum_le_tsum (fun m => hdGL_bd (m + L0)) hnb hdom_shift)
    have htri := norm_add_le (∑ L ∈ Finset.range L0, dGL L) (∑' m : ℕ, dGL (m + L0))
    linarith
  · -- Part 2: Uniform Boundedness
    have hhas := hH_hasSum hxΩ Q R
    rw [← hhas.tsum_eq]
    have hbd_each : ∀ L : ℕ,
        ‖∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R, Y_mod L p Q s x‖ ≤ W_tot L :=
      fun L => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun p hp => hpref_unif L p hp hR Q hQ)
    have hnb : Summable
        (fun L : ℕ => ‖∑ p ∈ elemPairs k, ∑ s ∈ Finset.Icc (1 : ℕ) R, Y_mod L p Q s x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_each hW_sum
    exact (norm_tsum_le_tsum_norm hnb).trans (Summable.tsum_le_tsum hbd_each hnb hW_sum)

/-- **Theorem 1.4(b):** Simultaneous multivariate polynomial Carleson uniform Cauchy
convergence and a.e. maximal finiteness across all total degrees `p₀ ≥ 0`. -/
theorem theorem_1_4_b {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ZdAction d μ} (F : CoordFiltrations A)
    {c : Fin k → ℤ} (hc_nz : ∀ j, c j ≠ 0) (hc_inj : Function.Injective c)
    {K : (Fin d → ℤ) → ℂ} {CK : ℝ} (hK : IsSizeDKernel d K CK)
    {f : Fin k → X → ℂ} (hf : ∀ j, InLogDiniZd F hd ⊤ (f j)) :
    ∃ X0 : Set X, μ X0ᶜ = 0 ∧
      ∀ x ∈ X0, ∀ p0 : ℕ,
        (∀ ε : ℝ, 0 < ε → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 →
            ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ p0 →
              ‖HZd F hd c K f Q R2 x - HZd F hd c K f Q R1 x‖ < ε) ∧
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R →
          ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ p0 →
            ‖HZd F hd c K f Q R x‖ ≤ B) := by
  choose Xpos hXpos_null hXpos_prop using
    fun q : Fin d => posCone_1_4_b hd hk F q hc_nz hc_inj hK hf
  choose Xneg hXneg_null hXneg_prop using
    fun q : Fin d => posCone_1_4_b hd hk F q (negC_nz hc_nz) (negC_inj hc_inj)
      (negK_isSizeDKernel hK) hf
  let X0 : Set X := {x : X | (∀ q : Fin d, x ∈ Xpos q) ∧ (∀ q : Fin d, x ∈ Xneg q)}
  have hX0_null : μ X0ᶜ = 0 := by
    have hae_pos : ∀ᵐ x ∂μ, ∀ q : Fin d, x ∈ Xpos q :=
      ae_all_iff.mpr fun q => ae_iff.mpr (hXpos_null q)
    have hae_neg : ∀ᵐ x ∂μ, ∀ q : Fin d, x ∈ Xneg q :=
      ae_all_iff.mpr fun q => ae_iff.mpr (hXneg_null q)
    have hae_X0 : ∀ᵐ x ∂μ, x ∈ X0 := by
      filter_upwards [hae_pos, hae_neg] with x h1 h2
      exact ⟨h1, h2⟩
    exact ae_iff.mp hae_X0
  refine ⟨X0, hX0_null, fun x hx p0 => ⟨?_, ?_⟩⟩
  · intro ε hε
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε_sub : 0 < ε / (2 * (d : ℝ)) := div_pos hε (by positivity)
    choose R0p hR0p1 hR0p using
      fun q : Fin d => (hXpos_prop q x (hx.1 q) p0).1 (ε / (2 * (d : ℝ))) hε_sub
    choose R0n hR0n1 hR0n using
      fun q : Fin d => (hXneg_prop q x (hx.2 q) p0).1 (ε / (2 * (d : ℝ))) hε_sub
    let R0 : ℕ := max 1 (Finset.univ.sup (fun q : Fin d => max (R0p q) (R0n q)))
    refine ⟨R0, le_max_left _ _, fun R1 R2 hR1 hR2 Q hQ => ?_⟩
    rw [HZd_eq_sum_HPosCone F hd c K f Q R2 x, HZd_eq_sum_HPosCone F hd c K f Q R1 x,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ q ∈ (Finset.univ : Finset (Fin d)),
        ‖(HPosCone F hd q c K f Q R2 x +
            HPosCone F hd q (negC c) (negK K) f (negQ Q) R2 x) -
         (HPosCone F hd q c K f Q R1 x +
            HPosCone F hd q (negC c) (negK K) f (negQ Q) R1 x)‖ <
          ε / (d : ℝ) := by
      intro q _
      have hqp : R0p q ≤ R1 :=
        ((le_max_left (R0p q) (R0n q)).trans
          ((Finset.le_sup (f := fun r : Fin d => max (R0p r) (R0n r)) (Finset.mem_univ q)).trans
            (le_max_right _ _))).trans hR1
      have hqn : R0n q ≤ R1 :=
        ((le_max_right (R0p q) (R0n q)).trans
          ((Finset.le_sup (f := fun r : Fin d => max (R0p r) (R0n r)) (Finset.mem_univ q)).trans
            (le_max_right _ _))).trans hR1
      have h1 := hR0p q R1 R2 hqp hR2 Q hQ
      have h2 := hR0n q R1 R2 hqn hR2 (negQ Q) ((totalDegree_negQ_le Q).trans hQ)
      have hrew : (HPosCone F hd q c K f Q R2 x +
            HPosCone F hd q (negC c) (negK K) f (negQ Q) R2 x) -
          (HPosCone F hd q c K f Q R1 x +
            HPosCone F hd q (negC c) (negK K) f (negQ Q) R1 x) =
          (HPosCone F hd q c K f Q R2 x - HPosCone F hd q c K f Q R1 x) +
          (HPosCone F hd q (negC c) (negK K) f (negQ Q) R2 x -
            HPosCone F hd q (negC c) (negK K) f (negQ Q) R1 x) := by ring
      rw [hrew]
      have htri := norm_add_le
        (HPosCone F hd q c K f Q R2 x - HPosCone F hd q c K f Q R1 x)
        (HPosCone F hd q (negC c) (negK K) f (negQ Q) R2 x -
          HPosCone F hd q (negC c) (negK K) f (negQ Q) R1 x)
      have hsum_eps : ε / (2 * (d : ℝ)) + ε / (2 * (d : ℝ)) = ε / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      linarith
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    calc ‖∑ q : Fin d, ((HPosCone F hd q c K f Q R2 x +
              HPosCone F hd q (negC c) (negK K) f (negQ Q) R2 x) -
            (HPosCone F hd q c K f Q R1 x +
              HPosCone F hd q (negC c) (negK K) f (negQ Q) R1 x))‖
        ≤ ∑ q : Fin d, ‖(HPosCone F hd q c K f Q R2 x +
              HPosCone F hd q (negC c) (negK K) f (negQ Q) R2 x) -
            (HPosCone F hd q c K f Q R1 x +
              HPosCone F hd q (negC c) (negK K) f (negQ Q) R1 x)‖ := norm_sum_le _ _
      _ < ∑ _q : Fin d, (ε / (d : ℝ)) := Finset.sum_lt_sum_of_nonempty hne hterm
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hd_pos.ne']
  · choose Bp hBp using fun q : Fin d => (hXpos_prop q x (hx.1 q) p0).2
    choose Bn hBn using fun q : Fin d => (hXneg_prop q x (hx.2 q) p0).2
    refine ⟨∑ q : Fin d, (Bp q + Bn q), fun R hR Q hQ => ?_⟩
    rw [HZd_eq_sum_HPosCone F hd c K f Q R x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    exact (norm_add_le _ _).trans
      (add_le_add (hBp q R hR Q hQ) (hBn q R hR (negQ Q) ((totalDegree_negQ_le Q).trans hQ)))

end MultilinearErgodic
end
