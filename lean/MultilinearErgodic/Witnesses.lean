-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import Mathlib.Probability.ProductMeasure

/-!
# Non-Vacuity Witnesses

Constructs concrete, non-trivial witnesses showing that all hypotheses of
Theorems 1.2–1.6 hold simultaneously on genuine mathematical objects:
- An admissible bilinear polynomial tuple `P₁(n) = n`, `P₂(n) = 2n`;
- The classical odd Calderón–Zygmund size-1 Hilbert kernel `K(n) = 1/n`;
- A concrete two-sided Bernoulli shift `(Bool^ℤ, Unif^{⊗ℤ}, T)` with covariant
  filtration `ℱ_m = σ(x_j : j ≤ m)`, proved `IsKSystem` (Kolmogorov 0–1 law),
  and a non-constant cylinder observable `bernObs(x) = ±1` in `𝒟_log^∞` and `𝒟_log^2`;
- A concrete 2-dimensional Bernoulli `ℤ²`-action `(Bool^(ℤ²), Unif^{⊗ℤ²}, T₁, T₂)`
  with coordinate filtrations `CoordFiltrations`, common trivial tail, odd size-2
  Calderón–Zygmund kernel with vanishing shell sums, and non-constant observable
  `bernObs2` in `𝒟_log^{∞,(2)}`;
- For the concrete noncommutative infinite-dimensional `FilteredFiniteVNA` witness
  `⨂_ℤ (M₂(ℂ), tr₂)`, see `MultilinearErgodic.Hyperfinite`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic.Witnesses

/-- The classical bilinear polynomial tuple `P₁(n) = n, P₂(n) = 2n`. -/
def bilinearPoly : Fin 2 → Polynomial ℚ :=
  ![Polynomial.X, 2 * Polynomial.X]

/-- `P₁(n) = n, P₂(n) = 2n` is admissible. -/
lemma bilinearPoly_admissible : IsAdmissiblePoly bilinearPoly := by
  refine ⟨?_, ?_, ?_⟩
  · intro j n
    fin_cases j
    · exact ⟨n, by simp [bilinearPoly]⟩
    · exact ⟨2 * n, by simp [bilinearPoly]⟩
  · intro j
    fin_cases j
    · simp [bilinearPoly]
    · simp [bilinearPoly]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 1 ≤ (bilinearPoly 0 - bilinearPoly 1).natDegree
      have h : bilinearPoly 0 - bilinearPoly 1 = -Polynomial.X := by
        simp [bilinearPoly]; ring
      rw [h, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    · change 1 ≤ (bilinearPoly 1 - bilinearPoly 0).natDegree
      have h : bilinearPoly 1 - bilinearPoly 0 = Polynomial.X := by
        simp [bilinearPoly]; ring
      rw [h, Polynomial.natDegree_X]
    · exact absurd rfl hij

/-- The classical Hilbert kernel `K(n) = 1/n` (`n ≠ 0`). -/
def hilbertKernel (n : ℤ) : ℂ :=
  if n = 0 then 0 else (1 : ℂ) / (n : ℂ)

/-- `hilbertKernel` is an odd size-1 kernel with `C_K = 1`. -/
lemma hilbertKernel_spec : IsSizeOneKernel hilbertKernel 1 ∧ IsOddKernel hilbertKernel := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro n hn
    simp [hilbertKernel, hn]
  · intro n hn
    have h1 : -(n : ℤ) ≠ 0 := by omega
    simp [hilbertKernel, h1, div_neg]

/-! ### Concrete Two-Sided Bernoulli Shift Witness -/

/-- State space `Bool^ℤ` of the two-sided Bernoulli shift. -/
abbrev BernSpace : Type := ℤ → Bool

/-- Uniform probability measure on `Bool`. -/
def boolUnif : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

instance instIsProbabilityMeasureBoolUnif : IsProbabilityMeasure boolUnif := by
  constructor
  rw [boolUnif, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ]
  have hcard : ENat.card Bool = 2 := by simp
  rw [hcard]
  simp only [one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product probability measure `Unif^{⊗ℤ}` on `Bool^ℤ`. -/
def bernMeasure : Measure BernSpace :=
  Measure.infinitePi (fun _ : ℤ => boolUnif)

instance instIsProbabilityMeasureBernMeasure : IsProbabilityMeasure bernMeasure := by
  dsimp [bernMeasure]
  infer_instance

/-- Left shift `(Tx)_i = x_{i + 1}` as a measurable equivalence on `Bool^ℤ`. -/
def bernShift : BernSpace ≃ᵐ BernSpace where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (i - 1)

/-- The left shift `bernShift` preserves `bernMeasure`. -/
lemma bernShift_measurePreserving : MeasurePreserving bernShift bernMeasure bernMeasure := by
  refine ⟨bernShift.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply bernShift.measurable (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : bernShift ⁻¹' Set.pi (s : Set ℤ) t =
      Set.pi ((s.image (· + 1) : Finset ℤ) : Set ℤ) (fun j => t (j - 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, bernShift,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro hx j ⟨i, hi, rfl⟩
      rw [add_sub_cancel_right]
      exact hx i hi
    · intro hx i hi
      have h := hx (i + 1) ⟨i, hi, rfl⟩
      rwa [add_sub_cancel_right] at h
  rw [hpre, bernMeasure]
  rw [Measure.infinitePi_pi (μ := fun _ : ℤ => boolUnif) (fun j _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_image (fun a _ b _ h => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_sub_cancel_right]

/-- Coordinate filtration `ℱ_m = σ(x_j : j ≤ m)` on `Bool^ℤ`. -/
@[instance_reducible]
def bernSigma (m : ℤ) : MeasurableSpace BernSpace :=
  ⨆ (j : ℤ) (_ : j ≤ m), MeasurableSpace.comap (fun x : BernSpace => x j) inferInstance

/-- Concrete `CovariantFiltration` on the two-sided Bernoulli shift. -/
def bernFiltration : CovariantFiltration bernMeasure bernShift where
  sigma := bernSigma
  le_ambient m := iSup₂_le fun j _ => (measurable_pi_apply j).comap_le
  mono a b hab := iSup₂_mono' fun j hj => ⟨j, hj.trans hab, le_rfl⟩
  covariant m := by
    have hEq : (bernSigma m).comap bernShift = bernSigma (m + 1) := by
      simp only [bernSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      apply le_antisymm
      · refine iSup₂_le fun j hj => ?_
        refine le_iSup₂_of_le (j + 1) (by omega) ?_
        rfl
      · refine iSup₂_le fun k hk => ?_
        refine le_iSup₂_of_le (k - 1) (by omega) ?_
        have hfun : ((fun x : BernSpace => x (k - 1)) ∘ (bernShift : BernSpace → BernSpace)) =
            fun x : BernSpace => x k := by
          ext x
          simp [bernShift]
        rw [hfun]
    rw [hEq]
    exact ⟨fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩,
      fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩⟩
  generates := by
    have hEq : (⨆ m : ℤ, bernSigma m) = (inferInstance : MeasurableSpace BernSpace) := by
      apply le_antisymm
      · exact iSup_le fun m => iSup₂_le fun j _ => (measurable_pi_apply j).comap_le
      · change (⨆ j : ℤ, MeasurableSpace.comap (fun x : BernSpace => x j)
            (inferInstance : MeasurableSpace Bool)) ≤ _
        refine iSup_le fun j => ?_
        exact le_iSup_of_le j (le_iSup₂_of_le j le_rfl le_rfl)
    rw [hEq]
    exact ⟨fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩,
      fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩⟩

/-- Coordinate-0 sign flip involution on `Bool^ℤ`. -/
private def flip0 : BernSpace ≃ᵐ BernSpace where
  toFun x j := if j = 0 then !x 0 else x j
  invFun x j := if j = 0 then !x 0 else x j
  left_inv x := by ext j; by_cases hj : j = 0 <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = 0 <;> simp [hj]
  measurable_toFun := measurable_pi_iff.mpr fun j => by
    by_cases hj : j = 0
    · subst hj
      exact (measurable_of_finite (!·)).comp (measurable_pi_apply 0)
    · simpa [hj] using measurable_pi_apply j
  measurable_invFun := measurable_pi_iff.mpr fun j => by
    by_cases hj : j = 0
    · subst hj
      exact (measurable_of_finite (!·)).comp (measurable_pi_apply 0)
    · simpa [hj] using measurable_pi_apply j

private lemma boolUnif_preimage_not (t : Set Bool) : boolUnif ((!·) ⁻¹' t) = boolUnif t := by
  simp only [boolUnif, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  have hcard : (Set.toFinite ((!·) ⁻¹' t)).toFinset.card = (Set.toFinite t).toFinset.card := by
    refine Finset.card_bij (fun b _ => !b) ?_ ?_ ?_
    · intro b hb; simpa using hb
    · intro a _ b _ h; simpa using congrArg (!·) h
    · intro b hb; exact ⟨!b, by simpa using hb, Bool.not_not b⟩
  exact_mod_cast hcard

private lemma flip0_measurePreserving : MeasurePreserving flip0 bernMeasure bernMeasure := by
  refine ⟨flip0.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply flip0.measurable (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : flip0 ⁻¹' Set.pi (s : Set ℤ) t =
      Set.pi (s : Set ℤ) (fun j => if j = 0 then (!·) ⁻¹' t 0 else t j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, flip0, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    refine forall₂_congr fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  rw [hpre, bernMeasure]
  rw [Measure.infinitePi_pi (μ := fun _ : ℤ => boolUnif) (fun j _ => MeasurableSet.of_discrete)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · subst hj; simp [boolUnif_preimage_not]
  · simp [hj]

private lemma flip0_preimage_eq_of_bernSigma_neg {m : ℤ} (hm : m < 0)
    {s : Set BernSpace} (hs : MeasurableSet[bernSigma m] s) :
    flip0 ⁻¹' s = s := by
  let invMS : MeasurableSpace BernSpace :=
    { MeasurableSet' := fun A => flip0 ⁻¹' A = A
      measurableSet_empty := rfl
      measurableSet_compl := fun A hA => by rw [Set.preimage_compl, hA]
      measurableSet_iUnion := fun f hf => by rw [Set.preimage_iUnion]; simp_rw [hf] }
  have hle : bernSigma m ≤ invMS := by
    refine iSup₂_le fun j hj => ?_
    intro A hA
    rcases hA with ⟨B, _, rfl⟩
    change flip0 ⁻¹' ((fun x : BernSpace => x j) ⁻¹' B) = (fun x : BernSpace => x j) ⁻¹' B
    ext x
    have hj0 : j ≠ 0 := by omega
    simp [flip0, hj0]
  exact hle s hs

/-- Non-constant centered cylinder observable `bernObs(x) = ±1` depending on `x_0`. -/
def bernObs (x : BernSpace) : ℂ :=
  if x 0 then (1 : ℂ) else (-1 : ℂ)

lemma bernObs_nonconstant : bernObs (fun _ => true) ≠ bernObs (fun _ => false) := by
  simp [bernObs]
  norm_num

lemma bernObs_memLp_top : MemLp bernObs ⊤ bernMeasure := by
  refine memLp_top_of_bound ?_ 1 (ae_of_all _ fun x => ?_)
  · have hm : Measurable bernObs :=
      (measurable_of_finite (fun b : Bool => if b then (1 : ℂ) else -1)).comp (measurable_pi_apply 0)
    exact hm.aestronglyMeasurable
  · by_cases h : x 0 <;> simp [bernObs, h]

lemma bernObs_condExp_nonneg {m : ℤ} (hm : 0 ≤ m) :
    bernMeasure[bernObs | bernSigma m] =ᵐ[bernMeasure] bernObs := by
  have hsm : StronglyMeasurable[bernSigma m] bernObs := by
    have hm0 : Measurable[bernSigma m] (fun x : BernSpace => x 0) := by
      have hle : MeasurableSpace.comap (fun x : BernSpace => x 0) inferInstance ≤ bernSigma m :=
        le_iSup₂_of_le (0 : ℤ) hm le_rfl
      exact (Measurable.of_comap_le le_rfl).mono hle le_rfl
    exact ((measurable_of_finite (fun b : Bool => if b then (1 : ℂ) else -1)).comp hm0).stronglyMeasurable
  exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (bernFiltration.le_ambient m) hsm
    (bernObs_memLp_top.integrable (by simp)))

lemma bernObs_condExp_neg {m : ℤ} (hm : m < 0) :
    bernMeasure[bernObs | bernSigma m] =ᵐ[bernMeasure] 0 := by
  have : SigmaFinite (bernMeasure.trim (bernFiltration.le_ambient m)) :=
    (isFiniteMeasure_trim (bernFiltration.le_ambient m)).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq (bernFiltration.le_ambient m)
    (bernObs_memLp_top.integrable (by simp))
    (fun s _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
  intro s hs _
  rw [integral_zero]
  have hinv : flip0 ⁻¹' s = s := flip0_preimage_eq_of_bernSigma_neg hm hs
  have hneg : ∀ x, bernObs (flip0 x) = -bernObs x := fun x => by
    by_cases h : x 0 <;> simp [bernObs, flip0, h]
  have hchg : ∫ x in s, bernObs x ∂bernMeasure =
      ∫ x in flip0 ⁻¹' s, bernObs (flip0 x) ∂bernMeasure :=
    (flip0_measurePreserving.setIntegral_preimage_emb flip0.measurableEmbedding bernObs s).symm
  have hsym : ∫ x in s, bernObs x ∂bernMeasure = -(∫ x in s, bernObs x ∂bernMeasure) := by
    calc ∫ x in s, bernObs x ∂bernMeasure
        = ∫ x in flip0 ⁻¹' s, bernObs (flip0 x) ∂bernMeasure := hchg
      _ = ∫ x in s, (-bernObs x) ∂bernMeasure := by rw [hinv]; simp_rw [hneg]
      _ = -(∫ x in s, bernObs x ∂bernMeasure) := integral_neg _
  have h2 : (2 : ℂ) * (∫ x in s, bernObs x ∂bernMeasure) = 0 := by
    linear_combination hsym
  exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm

lemma bernObs_condExp_tail :
    bernMeasure[bernObs | bernFiltration.tailSigma] =ᵐ[bernMeasure] 0 := by
  have : SigmaFinite (bernMeasure.trim bernFiltration.tailSigma_le_ambient) :=
    (isFiniteMeasure_trim bernFiltration.tailSigma_le_ambient).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq bernFiltration.tailSigma_le_ambient
    (bernObs_memLp_top.integrable (by simp))
    (fun s _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
  intro s hs _
  rw [integral_zero]
  have hs' : MeasurableSet[bernSigma (-1)] s := bernFiltration.tailSigma_le (-1) s hs
  have hinv : flip0 ⁻¹' s = s := flip0_preimage_eq_of_bernSigma_neg (by omega) hs'
  have hneg : ∀ x, bernObs (flip0 x) = -bernObs x := fun x => by
    by_cases h : x 0 <;> simp [bernObs, flip0, h]
  have hchg : ∫ x in s, bernObs x ∂bernMeasure =
      ∫ x in flip0 ⁻¹' s, bernObs (flip0 x) ∂bernMeasure :=
    (flip0_measurePreserving.setIntegral_preimage_emb flip0.measurableEmbedding bernObs s).symm
  have hsym : ∫ x in s, bernObs x ∂bernMeasure = -(∫ x in s, bernObs x ∂bernMeasure) := by
    calc ∫ x in s, bernObs x ∂bernMeasure
        = ∫ x in flip0 ⁻¹' s, bernObs (flip0 x) ∂bernMeasure := hchg
      _ = ∫ x in s, (-bernObs x) ∂bernMeasure := by rw [hinv]; simp_rw [hneg]
      _ = -(∫ x in s, bernObs x ∂bernMeasure) := integral_neg _
  have h2 : (2 : ℂ) * (∫ x in s, bernObs x ∂bernMeasure) = 0 := by
    linear_combination hsym
  exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm

/-- `bernObs` lies in `𝒟_log^p` for EVERY `p` (`p = ⊤` and `p = 2` in particular!),
with `symModulus = 0` at every scale `m ≥ 1`. -/
lemma bernObs_inLogDini (p : ℝ≥0∞) : InLogDini bernFiltration p bernObs := by
  refine ⟨bernObs_memLp_top, ?_⟩
  have hzero : ∀ L : ℕ, ((L : ℝ) + 1) * symModulus bernFiltration p bernObs (2 ^ L) = 0 := by
    intro L
    have hpos : (1 : ℕ) ≤ 2 ^ L := Nat.one_le_two_pow
    have h1 : bernObs - bernMeasure[bernObs | bernFiltration.sigma ((2 ^ L : ℕ) : ℤ)] =ᵐ[bernMeasure] 0 := by
      filter_upwards [bernObs_condExp_nonneg (m := ((2 ^ L : ℕ) : ℤ)) (by omega)] with x hx
      change bernObs x - bernMeasure[bernObs | bernSigma ((2 ^ L : ℕ) : ℤ)] x = 0
      rw [hx, sub_self]
    have h2 : bernMeasure[bernObs | bernFiltration.sigma (-((2 ^ L : ℕ) : ℤ))] -
        bernMeasure[bernObs | bernFiltration.tailSigma] =ᵐ[bernMeasure] 0 := by
      filter_upwards [bernObs_condExp_neg (m := -((2 ^ L : ℕ) : ℤ)) (by omega),
        bernObs_condExp_tail] with x hx1 hx2
      change bernMeasure[bernObs | bernSigma (-((2 ^ L : ℕ) : ℤ))] x -
        bernMeasure[bernObs | bernFiltration.tailSigma] x = 0
      simp only [Pi.zero_apply] at hx1 hx2
      rw [hx1, hx2, sub_self]
    have hs : symModulus bernFiltration p bernObs (2 ^ L) = 0 := by
      simp only [symModulus, eLpNorm_congr_ae h1, eLpNorm_congr_ae h2, eLpNorm_zero,
        ENNReal.toReal_zero, add_zero]
    rw [hs, mul_zero]
  simp_rw [hzero]
  exact summable_zero

/-! ### Kolmogorov 0–1 Law for Product Bernoulli Shifts -/

/-- Family of finite cylinders on `ι → Bool` whose coordinates stay inside a predicate `P`. -/
private def cylFamily {ι : Type*} (P : ι → Prop) : Set (Set (ι → Bool)) :=
  {S | ∃ (I : Finset ι) (t : ι → Set Bool), (∀ i ∈ I, P i) ∧ S = Set.pi (I : Set ι) t}

private lemma isPiSystem_cylFamily {ι : Type*} (P : ι → Prop) :
    IsPiSystem (cylFamily P) := by
  rintro _ ⟨I, t, hI, rfl⟩ _ ⟨J, u, hJ, rfl⟩ _
  refine ⟨I ∪ J, fun i => (if i ∈ I then t i else Set.univ) ∩ (if i ∈ J then u i else Set.univ),
    ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hI i hi
    · exact hJ i hi
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨hxI, hxJ⟩ i (hi | hi)
      · refine ⟨by simpa [hi] using hxI i hi, ?_⟩
        by_cases hj : i ∈ J
        · simpa [hj] using hxJ i hj
        · simp [hj]
      · refine ⟨?_, by simpa [hi] using hxJ i hi⟩
        by_cases h1 : i ∈ I
        · simpa [h1] using hxI i h1
        · simp [h1]
    · intro hx
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h := (hx i (Or.inl hi)).1
        simpa [hi] using h
      · have h := (hx i (Or.inr hi)).2
        simpa [hi] using h

private lemma le_generateFrom_cylFamily {ι : Type*} (P : ι → Prop) :
    (⨆ (i : ι) (_ : P i), MeasurableSpace.comap (fun x : ι → Bool => x i)
      (inferInstance : MeasurableSpace Bool)) ≤
    MeasurableSpace.generateFrom (cylFamily P) := by
  refine iSup₂_le fun i hi => ?_
  rintro _ ⟨B, _, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ?_
  refine ⟨{i}, fun _ => B, by simp [hi], ?_⟩
  ext x
  simp

private lemma generateFrom_cylFamily_univ {ι : Type*} :
    (inferInstance : MeasurableSpace (ι → Bool)) =
      MeasurableSpace.generateFrom (cylFamily (fun _ : ι => True)) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rintro _ ⟨B, _, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    exact ⟨{i}, fun _ => B, fun _ _ => trivial, by ext x; simp⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨I, t, _, rfl⟩
    exact MeasurableSet.pi I.countable_toSet fun _ _ => MeasurableSet.of_discrete

private lemma infinitePi_inter_cyl {ι : Type*}
    {I : Finset ι} {t : ι → Set Bool} {A : Set (ι → Bool)}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (cylFamily (fun i : ι => i ∉ I))] A) :
    let μ := Measure.infinitePi (fun _ : ι => boolUnif)
    μ (A ∩ Set.pi (I : Set ι) t) = μ A * μ (Set.pi (I : Set ι) t) := by
  intro μ
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let C : Set (ι → Bool) := Set.pi (I : Set ι) t
  have hC_meas : MeasurableSet C :=
    MeasurableSet.pi I.countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hgen_le : MeasurableSpace.generateFrom (cylFamily (fun i : ι => i ∉ I)) ≤
      (inferInstance : MeasurableSpace (ι → Bool)) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨J, u, _, rfl⟩
    exact MeasurableSet.pi J.countable_toSet fun _ _ => MeasurableSet.of_discrete
  refine MeasurableSpace.induction_on_inter
    (s := cylFamily (fun i : ι => i ∉ I))
    (C := fun S _ => μ (S ∩ C) = μ S * μ C)
    rfl (isPiSystem_cylFamily _) ?_ ?_ ?_ ?_ A hA
  · simp
  · rintro _ ⟨J, u, hJ, rfl⟩
    have hdisj : Disjoint J I := Finset.disjoint_left.mpr hJ
    have hinter : Set.pi (J : Set ι) u ∩ C =
        Set.pi ((J ∪ I : Finset ι) : Set ι) (fun i => if i ∈ J then u i else t i) := by
      ext x
      simp only [C, Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨hxJ, hxI⟩ i (hi | hi)
        · simpa [hi] using hxJ i hi
        · have hni : i ∉ J := Finset.disjoint_right.mp hdisj hi
          simpa [hni] using hxI i hi
      · intro hx
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := hx i (Or.inl hi); simpa [hi] using h
        · have hni : i ∉ J := Finset.disjoint_right.mp hdisj hi
          have h := hx i (Or.inr hi); simpa [hni] using h
    rw [hinter]
    dsimp [μ, C]
    rw [Measure.infinitePi_pi (μ := fun _ : ι => boolUnif) (fun _ _ => MeasurableSet.of_discrete),
      Measure.infinitePi_pi (μ := fun _ : ι => boolUnif) (fun _ _ => MeasurableSet.of_discrete),
      Measure.infinitePi_pi (μ := fun _ : ι => boolUnif) (fun _ _ => MeasurableSet.of_discrete),
      Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [hi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ J := Finset.disjoint_right.mp hdisj hi
      simp [hni]
  · intro S hS hEq
    have hSm : MeasurableSet S := hgen_le S hS
    have h1 : μ (S ∩ C) + μ (Sᶜ ∩ C) = μ C := by
      rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        disjoint_compl_right) (hSm.compl.inter hC_meas), ← Set.union_inter_distrib_right,
        Set.union_compl_self, Set.univ_inter]
    have h2 : μ S + μ Sᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hSm.compl, Set.union_compl_self, measure_univ]
    have hmul : μ (S ∩ C) + μ Sᶜ * μ C = μ C := by
      rw [hEq, ← add_mul, h2, one_mul]
    have hfin : μ (S ∩ C) ≠ ⊤ := measure_ne_top μ _
    exact (ENNReal.add_right_inj hfin).mp (h1.trans hmul.symm)
  · intro f hdisj hf hEq
    have hfm : ∀ n, MeasurableSet (f n) := fun n => hgen_le (f n) (hf n)
    have hdisj' : Pairwise (Function.onFun Disjoint fun n => f n ∩ C) := fun i j hij =>
      (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.iUnion_inter, measure_iUnion hdisj' (fun n => (hfm n).inter hC_meas),
      measure_iUnion hdisj hfm, ← ENNReal.tsum_mul_right]
    exact tsum_congr hEq

private lemma infinitePi_tail_zero_or_one {ι : Type*} (coord : ι → ℤ)
    {A : Set (ι → Bool)}
    (hA : MeasurableSet[⨅ m : ℤ, ⨆ (i : ι) (_ : coord i ≤ m),
      MeasurableSpace.comap (fun x : ι → Bool => x i)
        (inferInstance : MeasurableSpace Bool)] A) :
    let μ := Measure.infinitePi (fun _ : ι => boolUnif)
    μ A = 0 ∨ μ A = 1 := by
  intro μ
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hAm : MeasurableSet A := by
    have hle : (⨅ m : ℤ, ⨆ (i : ι) (_ : coord i ≤ m),
        MeasurableSpace.comap (fun x : ι → Bool => x i)
          (inferInstance : MeasurableSpace Bool)) ≤
        (inferInstance : MeasurableSpace (ι → Bool)) :=
      (iInf_le _ (0 : ℤ)).trans (iSup₂_le fun i _ => (measurable_pi_apply i).comap_le)
    exact hle A hA
  have hind : ∀ B : Set (ι → Bool), MeasurableSet B → μ (A ∩ B) = μ A * μ B := by
    intro B hB
    refine MeasurableSpace.induction_on_inter
      (s := cylFamily (fun _ : ι => True))
      (C := fun S _ => μ (A ∩ S) = μ A * μ S)
      generateFrom_cylFamily_univ (isPiSystem_cylFamily _) ?_ ?_ ?_ ?_ B hB
    · simp
    · rintro _ ⟨I, t, _, rfl⟩
      have hAout : MeasurableSet[MeasurableSpace.generateFrom (cylFamily (fun i : ι => i ∉ I))] A := by
        by_cases hI : I.Nonempty
        · let m0 : ℤ := (I.image coord).min' (hI.image coord) - 1
          have hle_m0 : (⨅ m : ℤ, ⨆ (i : ι) (_ : coord i ≤ m),
              MeasurableSpace.comap (fun x : ι → Bool => x i)
                (inferInstance : MeasurableSpace Bool)) ≤
              (⨆ (i : ι) (_ : coord i ≤ m0),
                MeasurableSpace.comap (fun x : ι → Bool => x i)
                  (inferInstance : MeasurableSpace Bool)) := iInf_le _ m0
          have hAm0 := hle_m0 A hA
          have hmono : (⨆ (i : ι) (_ : coord i ≤ m0),
              MeasurableSpace.comap (fun x : ι → Bool => x i)
                (inferInstance : MeasurableSpace Bool)) ≤
              MeasurableSpace.generateFrom (cylFamily (fun i : ι => i ∉ I)) := by
            refine (iSup₂_mono' fun i hi => ?_).trans (le_generateFrom_cylFamily _)
            refine ⟨i, ?_, le_rfl⟩
            intro hiI
            have hle_min : (I.image coord).min' (hI.image coord) ≤ coord i :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem coord hiI)
            omega
          exact hmono A hAm0
        · rw [Finset.not_nonempty_iff_eq_empty] at hI
          subst hI
          have hle_0 : (⨅ m : ℤ, ⨆ (i : ι) (_ : coord i ≤ m),
              MeasurableSpace.comap (fun x : ι → Bool => x i)
                (inferInstance : MeasurableSpace Bool)) ≤
              (⨆ (i : ι) (_ : coord i ≤ 0),
                MeasurableSpace.comap (fun x : ι → Bool => x i)
                  (inferInstance : MeasurableSpace Bool)) := iInf_le _ (0 : ℤ)
          have hAm0 := hle_0 A hA
          have hmono : (⨆ (i : ι) (_ : coord i ≤ 0),
              MeasurableSpace.comap (fun x : ι → Bool => x i)
                (inferInstance : MeasurableSpace Bool)) ≤
              MeasurableSpace.generateFrom (cylFamily (fun i : ι => i ∉ (∅ : Finset ι))) :=
            (iSup₂_mono' fun i _ => ⟨i, by simp, le_rfl⟩).trans (le_generateFrom_cylFamily _)
          exact hmono A hAm0
      exact infinitePi_inter_cyl hAout
    · intro S hS hEq
      have h1 : μ (A ∩ S) + μ (A ∩ Sᶜ) = μ A := by
        rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
          disjoint_compl_right) (hAm.inter hS.compl), ← Set.inter_union_distrib_left,
          Set.union_compl_self, Set.inter_univ]
      have h2 : μ S + μ Sᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hS.compl, Set.union_compl_self, measure_univ]
      have hmul : μ (A ∩ S) + μ A * μ Sᶜ = μ A := by
        rw [hEq, ← mul_add, h2, mul_one]
      have hfin : μ (A ∩ S) ≠ ⊤ := measure_ne_top μ _
      exact (ENNReal.add_right_inj hfin).mp (h1.trans hmul.symm)
    · intro f hdisj hf hEq
      have hdisj' : Pairwise (Function.onFun Disjoint fun n => A ∩ f n) := fun i j hij =>
        (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
      rw [Set.inter_iUnion, measure_iUnion hdisj' (fun n => hAm.inter (hf n)),
        measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
      exact tsum_congr hEq
  have hsq : μ A = μ A * μ A := by
    simpa [Set.inter_self] using hind A hAm
  by_cases h0 : μ A = 0
  · exact Or.inl h0
  · right
    have hfin : μ A ≠ ⊤ := measure_ne_top μ _
    have h1 : μ A * 1 = μ A * μ A := by simpa using hsq
    exact ((ENNReal.mul_right_inj h0 hfin).mp h1).symm

/-- The two-sided Bernoulli shift `bernFiltration` is a `K`-system (trivial tail). -/
lemma bernFiltration_isKSystem : bernFiltration.IsKSystem := by
  intro s hs
  exact infinitePi_tail_zero_or_one (coord := id) hs

/-! ### Concrete 2-Dimensional Bernoulli `ℤ²`-Action Witness (Theorem 1.4) -/

/-- State space `Bool^(ℤ²)` of the 2-dimensional Bernoulli shift. -/
abbrev BernSpace2 : Type := (Fin 2 → ℤ) → Bool

/-- Product probability measure `Unif^{⊗ℤ²}` on `Bool^(ℤ²)`. -/
def bernMeasure2 : Measure BernSpace2 :=
  Measure.infinitePi (fun _ : Fin 2 → ℤ => boolUnif)

instance instIsProbabilityMeasureBernMeasure2 : IsProbabilityMeasure bernMeasure2 := by
  dsimp [bernMeasure2]
  infer_instance

/-- Unit coordinate shift `e_q` on `ℤ²`. -/
def addUnit2 (q : Fin 2) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  Function.update v q (v q + 1)

/-- Inverse unit coordinate shift `-e_q` on `ℤ²`. -/
def subUnit2 (q : Fin 2) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  Function.update v q (v q - 1)

private lemma addUnit2_subUnit2 (q : Fin 2) (v : Fin 2 → ℤ) :
    addUnit2 q (subUnit2 q v) = v := by
  ext r; by_cases h : r = q <;> simp [addUnit2, subUnit2, h]

private lemma subUnit2_addUnit2 (q : Fin 2) (v : Fin 2 → ℤ) :
    subUnit2 q (addUnit2 q v) = v := by
  ext r; by_cases h : r = q <;> simp [addUnit2, subUnit2, h]

private lemma addUnit2_injective (q : Fin 2) : Function.Injective (addUnit2 q) :=
  Function.LeftInverse.injective (subUnit2_addUnit2 q)

/-- Coordinate shift `T_q` on `Bool^(ℤ²)`. -/
def bernShift2 (q : Fin 2) : BernSpace2 ≃ᵐ BernSpace2 where
  toFun x v := x (addUnit2 q v)
  invFun x v := x (subUnit2 q v)
  left_inv x := by ext v; simp [addUnit2_subUnit2]
  right_inv x := by ext v; simp [subUnit2_addUnit2]
  measurable_toFun := measurable_pi_iff.mpr fun v => measurable_pi_apply (addUnit2 q v)
  measurable_invFun := measurable_pi_iff.mpr fun v => measurable_pi_apply (subUnit2 q v)

lemma bernShift2_measurePreserving (q : Fin 2) :
    MeasurePreserving (bernShift2 q) bernMeasure2 bernMeasure2 := by
  refine ⟨(bernShift2 q).measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (bernShift2 q).measurable
    (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : bernShift2 q ⁻¹' Set.pi (s : Set (Fin 2 → ℤ)) t =
      Set.pi ((s.image (addUnit2 q) : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))
        (fun w => t (subUnit2 q w)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, bernShift2,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro hx w ⟨v, hv, rfl⟩
      rw [subUnit2_addUnit2]
      exact hx v hv
    · intro hx v hv
      have h := hx (addUnit2 q v) ⟨v, hv, rfl⟩
      rwa [subUnit2_addUnit2] at h
  rw [hpre, bernMeasure2]
  rw [Measure.infinitePi_pi (μ := fun _ : Fin 2 → ℤ => boolUnif)
    (fun j _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_image (fun a _ b _ h => addUnit2_injective q h)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [subUnit2_addUnit2]

/-- Concrete commuting `ℤ²`-action on `Bool^(ℤ²)`. -/
def bernAction2 : ZdAction 2 bernMeasure2 where
  gen := bernShift2
  mp := bernShift2_measurePreserving
  comm q r x := by
    by_cases hqr : q = r
    · subst hqr; rfl
    · ext v
      simp only [bernShift2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      congr 1
      ext s
      by_cases hsq : s = q <;> by_cases hsr : s = r <;>
        simp [addUnit2, hsq, hsr, hqr, Ne.symm hqr]

/-- Half-space filtration `ℱ_m^{(q)} = σ(x_v : v_q ≤ m)` on `Bool^(ℤ²)`. -/
@[instance_reducible]
def bernSigma2 (q : Fin 2) (m : ℤ) : MeasurableSpace BernSpace2 :=
  ⨆ (v : Fin 2 → ℤ) (_ : v q ≤ m),
    MeasurableSpace.comap (fun x : BernSpace2 => x v) inferInstance

/-- Concrete `CoordFiltrations` on `Bool^(ℤ²)` with common trivial tail. -/
def bernCoordFilt2 : CoordFiltrations bernAction2 where
  sigma := bernSigma2
  le_ambient q m := iSup₂_le fun v _ => (measurable_pi_apply v).comap_le
  mono q a b hab := iSup₂_mono' fun v hv => ⟨v, hv.trans hab, le_rfl⟩
  covariant_self q m := by
    have hEq : (bernSigma2 q m).comap (bernAction2.gen q) = bernSigma2 q (m + 1) := by
      simp only [bernSigma2, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      apply le_antisymm
      · refine iSup₂_le fun v hv => ?_
        refine le_iSup₂_of_le (addUnit2 q v) (by simp [addUnit2]; omega) ?_
        rfl
      · refine iSup₂_le fun w hw => ?_
        refine le_iSup₂_of_le (subUnit2 q w) (by simp [subUnit2]; omega) ?_
        have hfun : ((fun x : BernSpace2 => x (subUnit2 q w)) ∘
            (bernAction2.gen q : BernSpace2 → BernSpace2)) = fun x : BernSpace2 => x w := by
          ext x
          simp [bernAction2, bernShift2, addUnit2_subUnit2]
        rw [hfun]
    rw [hEq]
    exact ⟨fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩,
      fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩⟩
  invariant_other q r m hrq := by
    have hEq : (bernSigma2 q m).comap (bernAction2.gen r) = bernSigma2 q m := by
      simp only [bernSigma2, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      apply le_antisymm
      · refine iSup₂_le fun v hv => ?_
        refine le_iSup₂_of_le (addUnit2 r v) (by simp [addUnit2, hrq.symm, hv]) ?_
        rfl
      · refine iSup₂_le fun w hw => ?_
        refine le_iSup₂_of_le (subUnit2 r w) (by simp [subUnit2, hrq.symm, hw]) ?_
        have hfun : ((fun x : BernSpace2 => x (subUnit2 r w)) ∘
            (bernAction2.gen r : BernSpace2 → BernSpace2)) = fun x : BernSpace2 => x w := by
          ext x
          simp [bernAction2, bernShift2, addUnit2_subUnit2]
        rw [hfun]
    rw [hEq]
    exact ⟨fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩,
      fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩⟩
  generates q := by
    have hEq : (⨆ m : ℤ, bernSigma2 q m) = (inferInstance : MeasurableSpace BernSpace2) := by
      apply le_antisymm
      · exact iSup_le fun m => iSup₂_le fun v _ => (measurable_pi_apply v).comap_le
      · change (⨆ v : Fin 2 → ℤ, MeasurableSpace.comap (fun x : BernSpace2 => x v)
            (inferInstance : MeasurableSpace Bool)) ≤ _
        refine iSup_le fun v => ?_
        exact le_iSup_of_le (v q) (le_iSup₂_of_le v le_rfl le_rfl)
    rw [hEq]
    exact ⟨fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩,
      fun s hs => ⟨s, hs, ae_eq_set.mpr ⟨by simp, by simp⟩⟩⟩
  common_tail q r := by
    have htriv : ∀ p s, MeasurableSet[⨅ m : ℤ, bernSigma2 p m] s →
        bernMeasure2 s = 0 ∨ bernMeasure2 s = 1 :=
      fun p s hs => infinitePi_tail_zero_or_one (coord := fun v : Fin 2 → ℤ => v p) hs
    have hle_m : ∀ p, (⨅ m : ℤ, bernSigma2 p m) ≤ (inferInstance : MeasurableSpace BernSpace2) :=
      fun p => (iInf_le _ (0 : ℤ)).trans (iSup₂_le fun v _ => (measurable_pi_apply v).comap_le)
    have h_ae : ∀ p1 p2 s, MeasurableSet[⨅ m : ℤ, bernSigma2 p1 m] s →
        ∃ t, MeasurableSet[⨅ m : ℤ, bernSigma2 p2 m] t ∧ s =ᵐ[bernMeasure2] t := by
      intro p1 p2 s hs
      rcases htriv p1 s hs with h0 | h1
      · exact ⟨∅, @MeasurableSet.empty _ (⨅ m : ℤ, bernSigma2 p2 m),
          ae_eq_set.mpr ⟨by simpa using h0, by simp⟩⟩
      · refine ⟨Set.univ, @MeasurableSet.univ _ (⨅ m : ℤ, bernSigma2 p2 m),
          ae_eq_set.mpr ⟨by simp, ?_⟩⟩
        have hsm : MeasurableSet s := hle_m p1 s hs
        have hcomp : bernMeasure2 sᶜ = 0 := by
          have hsum : bernMeasure2 s + bernMeasure2 sᶜ = 1 := by
            rw [← measure_union disjoint_compl_right hsm.compl, Set.union_compl_self, measure_univ]
          rw [h1] at hsum
          exact (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using hsum)
        simpa [Set.sdiff_eq, Set.univ_inter] using hcomp
    exact ⟨fun s hs => h_ae q r s hs, fun s hs => by
      rcases h_ae r q s hs with ⟨t, ht, hst⟩
      exact ⟨t, ht, hst.symm⟩⟩

/-- Non-constant site-0 observable on `Bool^(ℤ²)`. -/
def bernObs2 (x : BernSpace2) : ℂ :=
  if x (fun _ => 0) then (1 : ℂ) else (-1 : ℂ)

lemma bernObs2_nonconstant : bernObs2 (fun _ => true) ≠ bernObs2 (fun _ => false) := by
  simp [bernObs2]
  norm_num

private def flip0_2 : BernSpace2 ≃ᵐ BernSpace2 where
  toFun x v := if v = (fun _ => 0) then !x (fun _ => 0) else x v
  invFun x v := if v = (fun _ => 0) then !x (fun _ => 0) else x v
  left_inv x := by ext v; by_cases hv : v = (fun _ => 0) <;> simp [hv]
  right_inv x := by ext v; by_cases hv : v = (fun _ => 0) <;> simp [hv]
  measurable_toFun := measurable_pi_iff.mpr fun v => by
    by_cases hv : v = (fun _ => 0)
    · subst hv
      exact (measurable_of_finite (!·)).comp (measurable_pi_apply (fun _ => 0))
    · simpa [hv] using measurable_pi_apply v
  measurable_invFun := measurable_pi_iff.mpr fun v => by
    by_cases hv : v = (fun _ => 0)
    · subst hv
      exact (measurable_of_finite (!·)).comp (measurable_pi_apply (fun _ => 0))
    · simpa [hv] using measurable_pi_apply v

private lemma flip0_2_measurePreserving : MeasurePreserving flip0_2 bernMeasure2 bernMeasure2 := by
  refine ⟨flip0_2.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply flip0_2.measurable
    (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : flip0_2 ⁻¹' Set.pi (s : Set (Fin 2 → ℤ)) t =
      Set.pi (s : Set (Fin 2 → ℤ)) (fun v => if v = (fun _ => 0) then (!·) ⁻¹' t (fun _ => 0) else t v) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, flip0_2, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    refine forall₂_congr fun v _ => ?_
    by_cases hv : v = (fun _ => 0)
    · subst hv; simp
    · simp [hv]
  rw [hpre, bernMeasure2]
  rw [Measure.infinitePi_pi (μ := fun _ : Fin 2 → ℤ => boolUnif)
    (fun j _ => MeasurableSet.of_discrete)]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v = (fun _ => 0)
  · subst hv; simp [boolUnif_preimage_not]
  · simp [hv]

lemma bernObs2_inLogDiniZd (p : ℝ≥0∞) :
    InLogDiniZd bernCoordFilt2 (by omega) p bernObs2 := by
  have htop : MemLp bernObs2 ⊤ bernMeasure2 := by
    refine memLp_top_of_bound ?_ 1 (ae_of_all _ fun x => ?_)
    · exact ((measurable_of_finite (fun b : Bool => if b then (1 : ℂ) else -1)).comp
        (measurable_pi_apply (fun _ => 0))).aestronglyMeasurable
    · by_cases h : x (fun _ => 0) <;> simp [bernObs2, h]
  refine ⟨htop, ?_⟩
  have hneg_pre : ∀ (q : Fin 2) {m : ℤ}, m < 0 → ∀ {s : Set BernSpace2},
      MeasurableSet[bernSigma2 q m] s → flip0_2 ⁻¹' s = s := by
    intro q m hm s hs
    let invMS : MeasurableSpace BernSpace2 :=
      { MeasurableSet' := fun A => flip0_2 ⁻¹' A = A
        measurableSet_empty := rfl
        measurableSet_compl := fun A hA => by rw [Set.preimage_compl, hA]
        measurableSet_iUnion := fun f hf => by rw [Set.preimage_iUnion]; simp_rw [hf] }
    have hle : bernSigma2 q m ≤ invMS := by
      refine iSup₂_le fun v hv => ?_
      rintro _ ⟨B, _, rfl⟩
      change flip0_2 ⁻¹' ((fun x : BernSpace2 => x v) ⁻¹' B) =
        (fun x : BernSpace2 => x v) ⁻¹' B
      ext x
      have hv0 : v ≠ (fun _ => 0) := by
        intro h; subst h; simp at hv; omega
      simp [flip0_2, hv0]
    exact hle s hs
  have hce_zero : ∀ {m1 : MeasurableSpace BernSpace2}
      (hm1 : m1 ≤ (MeasurableSpace.pi : MeasurableSpace BernSpace2)),
      (∀ s, MeasurableSet[m1] s → flip0_2 ⁻¹' s = s) →
      bernMeasure2[bernObs2 | m1] =ᵐ[bernMeasure2] 0 := by
    intro m1 hm1 hinv_all
    have : IsFiniteMeasure (bernMeasure2.trim hm1) := isFiniteMeasure_trim hm1
    have : SigmaFinite (bernMeasure2.trim hm1) := inferInstance
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm1 (htop.integrable (by simp))
      (fun _ _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
    intro s hs _
    rw [integral_zero]
    have hinv : flip0_2 ⁻¹' s = s := hinv_all s hs
    have hneg : ∀ x, bernObs2 (flip0_2 x) = -bernObs2 x := fun x => by
      by_cases h : x (fun _ => 0) <;> simp [bernObs2, flip0_2, h]
    have hchg : ∫ x in s, bernObs2 x ∂bernMeasure2 =
        ∫ x in flip0_2 ⁻¹' s, bernObs2 (flip0_2 x) ∂bernMeasure2 :=
      (flip0_2_measurePreserving.setIntegral_preimage_emb
        (@MeasurableEquiv.measurableEmbedding _ _ MeasurableSpace.pi MeasurableSpace.pi flip0_2)
        bernObs2 s).symm
    have hsym : ∫ x in s, bernObs2 x ∂bernMeasure2 = -(∫ x in s, bernObs2 x ∂bernMeasure2) := by
      calc ∫ x in s, bernObs2 x ∂bernMeasure2
          = ∫ x in flip0_2 ⁻¹' s, bernObs2 (flip0_2 x) ∂bernMeasure2 := hchg
        _ = ∫ x in s, (-bernObs2 x) ∂bernMeasure2 := by rw [hinv]; simp_rw [hneg]
        _ = -(∫ x in s, bernObs2 x ∂bernMeasure2) := integral_neg _
    have h2 : (2 : ℂ) * (∫ x in s, bernObs2 x ∂bernMeasure2) = 0 := by linear_combination hsym
    exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm
  have htail : bernMeasure2[bernObs2 | bernCoordFilt2.tailSigma (by omega)] =ᵐ[bernMeasure2] 0 :=
    hce_zero ((iInf_le _ (-1 : ℤ)).trans (bernCoordFilt2.le_ambient ⟨0, by omega⟩ (-1)))
      fun s hs => by
        have hle : bernCoordFilt2.tailSigma (by omega) ≤ bernSigma2 ⟨0, by omega⟩ (-1) :=
          iInf_le _ (-1 : ℤ)
        exact hneg_pre ⟨0, by omega⟩ (by omega) (hle s hs)
  have hzero : ∀ L : ℕ, ((L : ℝ) + 1) * symModulusZd bernCoordFilt2 (by omega) p bernObs2 (2 ^ L) = 0 := by
    intro L
    have hq : ∀ q : Fin 2,
        (eLpNorm (bernObs2 - bernMeasure2[bernObs2 | bernCoordFilt2.sigma q ((2 ^ L : ℕ) : ℤ)]) p bernMeasure2).toReal +
        (eLpNorm (bernMeasure2[bernObs2 | bernCoordFilt2.sigma q (-((2 ^ L : ℕ) : ℤ))] -
          bernMeasure2[bernObs2 | bernCoordFilt2.tailSigma (by omega)]) p bernMeasure2).toReal = 0 := by
      intro q
      have hpos : (0 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by positivity
      have hsm : StronglyMeasurable[bernSigma2 q ((2 ^ L : ℕ) : ℤ)] bernObs2 := by
        have hm0 : Measurable[bernSigma2 q ((2 ^ L : ℕ) : ℤ)] (fun x : BernSpace2 => x (fun _ => 0)) := by
          have hle : MeasurableSpace.comap (fun x : BernSpace2 => x (fun _ => 0)) inferInstance ≤
              bernSigma2 q ((2 ^ L : ℕ) : ℤ) :=
            le_iSup₂_of_le (fun _ : Fin 2 => (0 : ℤ)) (by simp) le_rfl
          exact (Measurable.of_comap_le le_rfl).mono hle le_rfl
        exact ((measurable_of_finite (fun b : Bool => if b then (1 : ℂ) else -1)).comp hm0).stronglyMeasurable
      have h1 : bernObs2 - bernMeasure2[bernObs2 | bernCoordFilt2.sigma q ((2 ^ L : ℕ) : ℤ)] =ᵐ[bernMeasure2] 0 := by
        have hce := condExp_of_stronglyMeasurable (bernCoordFilt2.le_ambient q _) hsm
          (htop.integrable (by simp))
        exact EventuallyEq.of_eq (by rw [hce, sub_self])
      have hneg : -((2 ^ L : ℕ) : ℤ) < 0 := by
        have : (1 : ℕ) ≤ 2 ^ L := Nat.one_le_two_pow
        omega
      have h2_ce : bernMeasure2[bernObs2 | bernCoordFilt2.sigma q (-((2 ^ L : ℕ) : ℤ))] =ᵐ[bernMeasure2] 0 :=
        hce_zero (bernCoordFilt2.le_ambient q _) (fun s hs => hneg_pre q hneg hs)
      have h2 : bernMeasure2[bernObs2 | bernCoordFilt2.sigma q (-((2 ^ L : ℕ) : ℤ))] -
          bernMeasure2[bernObs2 | bernCoordFilt2.tailSigma (by omega)] =ᵐ[bernMeasure2] 0 := by
        filter_upwards [h2_ce, htail] with x hx1 hx2
        change bernMeasure2[bernObs2 | bernCoordFilt2.sigma q _] x -
          bernMeasure2[bernObs2 | bernCoordFilt2.tailSigma (by omega)] x = 0
        simp only [Pi.zero_apply] at hx1 hx2
        rw [hx1, hx2, sub_self]
      rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]
      simp
    have hsup : symModulusZd bernCoordFilt2 (by omega) p bernObs2 (2 ^ L) = 0 := by
      unfold symModulusZd
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun q _ => (hq q).le
      · exact (hq 0).ge.trans (Finset.le_sup' (f := fun q : Fin 2 =>
          (eLpNorm (bernObs2 - bernMeasure2[bernObs2 | bernCoordFilt2.sigma q ((2 ^ L : ℕ) : ℤ)]) p bernMeasure2).toReal +
          (eLpNorm (bernMeasure2[bernObs2 | bernCoordFilt2.sigma q (-((2 ^ L : ℕ) : ℤ))] -
            bernMeasure2[bernObs2 | bernCoordFilt2.tailSigma (by omega)]) p bernMeasure2).toReal)
          (Finset.mem_univ (0 : Fin 2)))
    rw [hsup, mul_zero]
  simp_rw [hzero]
  exact summable_zero

/-- Concrete odd Calderón–Zygmund size-2 kernel `K(n₁, n₂) = n₁ / ‖n‖_∞³` on `ℤ² \ {0}`. -/
def bernKernel2 (n : Fin 2 → ℤ) : ℂ :=
  if linfNormZd n = 0 then 0 else (n 0 : ℂ) / ((linfNormZd n : ℂ) ^ 3)

lemma bernKernel2_spec :
    IsSizeDKernel 2 bernKernel2 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ (cubeAnnulus 2 m).filter (fun n => linfNormZd n = m), bernKernel2 n = 0 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro n hn
    have hpos : (0 : ℝ) < (linfNormZd n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle0 : |(n 0 : ℝ)| ≤ (linfNormZd n : ℝ) := by
      have h1 : (n 0).natAbs ≤ linfNormZd n :=
        Finset.le_sup (f := fun q : Fin 2 => (n q).natAbs) (Finset.mem_univ 0)
      have h2 : |(n 0 : ℝ)| = ((n 0).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h2]; exact_mod_cast h1
    simp only [bernKernel2, hn, ↓reduceIte, norm_div, norm_pow, Complex.norm_intCast,
      Complex.norm_natCast]
    rw [div_le_div_iff₀ (pow_pos hpos 3) (pow_pos hpos 2)]
    calc |(n 0 : ℝ)| * (linfNormZd n : ℝ) ^ 2
        ≤ (linfNormZd n : ℝ) * (linfNormZd n : ℝ) ^ 2 := by gcongr
      _ = 1 * (linfNormZd n : ℝ) ^ 3 := by ring
  · intro m hm
    let S := (cubeAnnulus 2 m).filter (fun n => linfNormZd n = m)
    have hneg_mem : ∀ n ∈ S, (-n) ∈ S := by
      intro n hn
      simp only [S, Finset.mem_filter, cubeAnnulus, Fintype.mem_piFinset, Finset.mem_Icc] at hn ⊢
      have hnorm : linfNormZd (-n) = linfNormZd n := by
        unfold linfNormZd
        refine Finset.sup_congr rfl fun q _ => ?_
        simp
      refine ⟨⟨fun q => ?_, ?_⟩, ?_⟩
      · have hq := hn.1.1 q
        simp only [Pi.neg_apply]
        omega
      · rw [hnorm]; exact hn.1.2
      · rw [hnorm]; exact hn.2
    have hneg_val : ∀ n, bernKernel2 (-n) = -bernKernel2 n := by
      intro n
      have hnorm : linfNormZd (-n) = linfNormZd n := by
        unfold linfNormZd; refine Finset.sup_congr rfl fun q _ => by simp
      simp only [bernKernel2, hnorm, Pi.neg_apply, Int.cast_neg]
      split_ifs <;> ring
    have hsum_neg : ∑ n ∈ S, bernKernel2 n = ∑ n ∈ S, bernKernel2 (-n) := by
      refine Finset.sum_bij (fun n _ => -n) hneg_mem (fun a _ b _ h => neg_injective h)
        (fun b hb => ⟨-b, hneg_mem b hb, neg_neg b⟩) (fun _ _ => by rw [neg_neg])
    have h2 : (2 : ℂ) * (∑ n ∈ S, bernKernel2 n) = 0 := by
      have h3 : ∑ n ∈ S, bernKernel2 n = -(∑ n ∈ S, bernKernel2 n) := by
        calc ∑ n ∈ S, bernKernel2 n = ∑ n ∈ S, bernKernel2 (-n) := hsum_neg
          _ = ∑ n ∈ S, (-bernKernel2 n) := Finset.sum_congr rfl fun n _ => hneg_val n
          _ = -(∑ n ∈ S, bernKernel2 n) := by rw [Finset.sum_neg_distrib]
      linear_combination h3
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end MultilinearErgodic.Witnesses
end
