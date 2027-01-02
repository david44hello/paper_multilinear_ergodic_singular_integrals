-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs

/-!
# Lemma 3.1: Symmetric Multiscale Shell Decomposition

Defines the commutative and noncommutative symmetric dyadic truncations `f^{(L)}`,
centered shells `f̊^{(L)}`, and shell differences `Δ_L f`, and proves all parts (a)–(d)
of Lemma 3.1 in both commutative `L^p` (`p ∈ {2, ∞}`) and noncommutative `L^∞`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-! ### Commutative Symmetric Shells -/

/-- Centered symmetric truncation `f̊^{(L)} := E[f | ℱ_{2^L}] - E[f | ℱ_{-2^L}]`. -/
def shellRing {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (f : X → ℂ) (L : ℕ) : X → ℂ :=
  μ[f | F.sigma (2 ^ L : ℤ)] - μ[f | F.sigma (-(2 ^ L : ℤ))]

/-- Symmetric approximation `f^{(L)} := E[f | ℱ_{2^L}] - E[f | ℱ_{-2^L}] + E[f | 𝒯]`. -/
def shellApprox {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (f : X → ℂ) (L : ℕ) : X → ℂ :=
  shellRing F f L + μ[f | F.tailSigma]

/-- Shell difference `Δ_L f := f^{(L)} - f^{(L-1)}` (with `f^{(-1)} := E[f | 𝒯]`). -/
def shellDelta {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (f : X → ℂ) : ℕ → (X → ℂ)
  | 0 => shellRing F f 0
  | L + 1 => shellApprox F f (L + 1) - shellApprox F f L

private lemma toReal_le_of_le {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ b) :
    a.toReal ≤ b.toReal :=
  ENNReal.toReal_mono hb h

private lemma toReal_le_add_of_le {a b c : ℝ≥0∞} (hb : b ≠ ⊤) (hc : c ≠ ⊤) (h : a ≤ b + c) :
    a.toReal ≤ b.toReal + c.toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, hc⟩) h).trans_eq (ENNReal.toReal_add hb hc)

private lemma condExp_tower_le {X : Type*} [m0 : MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {m₁ m₂ : MeasurableSpace X} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0)
    (g : X → ℂ) : μ[μ[g | m₂] | m₁] =ᵐ[μ] μ[g | m₁] := by
  have : IsFiniteMeasure (μ.trim hm₂) := isFiniteMeasure_trim hm₂
  exact condExp_condExp_of_le hm₁₂ hm₂

private lemma condExp_fix_le {X : Type*} [m0 : MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {m₁ m₂ : MeasurableSpace X} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0)
    (g : X → ℂ) : μ[μ[g | m₁] | m₂] = μ[g | m₁] := by
  have : IsFiniteMeasure (μ.trim hm₂) := isFiniteMeasure_trim hm₂
  exact condExp_of_stronglyMeasurable hm₂ (stronglyMeasurable_condExp.mono hm₁₂) integrable_condExp

private lemma condExp_shellRing_ae_zero {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X ≃ᵐ X} (F : CovariantFiltration μ T) (f : X → ℂ) (k : ℕ)
    {m : ℤ} (hm : m ≤ -(2 ^ k : ℤ)) :
    μ[shellRing F f k | F.sigma m] =ᵐ[μ] 0 := by
  have hk_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have hm_pos : m ≤ (2 ^ k : ℤ) := by linarith
  have hsub : μ[shellRing F f k | F.sigma m] =ᵐ[μ]
      μ[μ[f | F.sigma (2 ^ k : ℤ)] | F.sigma m] -
        μ[μ[f | F.sigma (-(2 ^ k : ℤ))] | F.sigma m] :=
    condExp_sub integrable_condExp integrable_condExp (F.sigma m)
  have h1 : μ[μ[f | F.sigma (2 ^ k : ℤ)] | F.sigma m] =ᵐ[μ] μ[f | F.sigma m] :=
    condExp_tower_le μ (F.mono hm_pos) (F.le_ambient _) f
  have h2 : μ[μ[f | F.sigma (-(2 ^ k : ℤ))] | F.sigma m] =ᵐ[μ] μ[f | F.sigma m] :=
    condExp_tower_le μ (F.mono hm) (F.le_ambient _) f
  filter_upwards [hsub, h1, h2] with x hx hx1 hx2
  simp [hx, hx1, hx2]

private lemma stronglyMeasurable_shellRing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (F : CovariantFiltration μ T) (f : X → ℂ) (k : ℕ) :
    StronglyMeasurable[F.sigma (2 ^ k : ℤ)] (shellRing F f k) := by
  have hk_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have hle : -(2 ^ k : ℤ) ≤ (2 ^ k : ℤ) := by linarith
  exact stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (F.mono hle))

/-- **Lemma 3.1 (commutative):** Symmetric multiscale shell decomposition bounds,
measurability, conditional vanishing, and `L²`/a.e. convergence. -/
theorem lemma_3_1_comm {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) (L : ℕ) {p : ℝ≥0∞} (hp : p = 2 ∨ p = ⊤) :
    ((eLpNorm (shellApprox F f L) ⊤ μ).toReal ≤ 3 * (eLpNorm f ⊤ μ).toReal ∧
      (eLpNorm (shellRing F f L) ⊤ μ).toReal ≤ 2 * (eLpNorm f ⊤ μ).toReal ∧
      shellApprox F f L = shellRing F f L + μ[f | F.tailSigma]) ∧
    (StronglyMeasurable[F.sigma (2 ^ L : ℤ)] (shellRing F f L) ∧
      StronglyMeasurable[F.sigma (2 ^ L : ℤ)] (shellDelta F f L) ∧
      μ[shellRing F f L | F.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0 ∧
      μ[shellDelta F f L | F.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0) ∧
    (L = 0 → (eLpNorm (shellDelta F f 0) p μ).toReal ≤ 2 * (eLpNorm f ⊤ μ).toReal) ∧
    (∀ M : ℕ, L = M + 1 →
      (eLpNorm (shellDelta F f (M + 1)) p μ).toReal ≤ 2 * symModulus F p f (2 ^ M)) ∧
    ((eLpNorm (f - shellApprox F f L) p μ).toReal ≤ symModulus F p f (2 ^ L)) := by
  have hp1 : 1 ≤ p := by
    rcases hp with rfl | rfl
    · exact one_le_two
    · exact le_top
  have hftop_lt : eLpNorm f ⊤ μ < ⊤ := hf.eLpNorm_lt_top
  have hftop_ne : eLpNorm f ⊤ μ ≠ ⊤ := hf.eLpNorm_ne_top
  have hfp_lt : eLpNorm f p μ < ⊤ :=
    (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans_lt hftop_lt
  have hf_int : Integrable f μ :=
    memLp_one_iff_integrable.mp (hf.mono_exponent le_top)
  have hcond_p_lt : ∀ m : MeasurableSpace X, eLpNorm (μ[f | m]) p μ < ⊤ := fun m =>
    (eLpNorm_condExp_le_eLpNorm f hp1).trans_lt hfp_lt
  have hring_top_le : ∀ k : ℕ,
      eLpNorm (shellRing F f k) ⊤ μ ≤ eLpNorm f ⊤ μ + eLpNorm f ⊤ μ := fun k =>
    (eLpNorm_sub_le le_top).trans
      (add_le_add (eLpNorm_condExp_le_eLpNorm f le_top) (eLpNorm_condExp_le_eLpNorm f le_top))
  have hring_toReal : ∀ k : ℕ,
      (eLpNorm (shellRing F f k) ⊤ μ).toReal ≤ 2 * (eLpNorm f ⊤ μ).toReal := by
    intro k
    have h := toReal_le_add_of_le hftop_ne hftop_ne (hring_top_le k)
    linarith
  have hring_top_ne : ∀ k : ℕ, eLpNorm (shellRing F f k) ⊤ μ ≠ ⊤ := fun k =>
    ((hring_top_le k).trans_lt (ENNReal.add_lt_top.mpr ⟨hftop_lt, hftop_lt⟩)).ne
  have happrox_toReal :
      (eLpNorm (shellApprox F f L) ⊤ μ).toReal ≤ 3 * (eLpNorm f ⊤ μ).toReal := by
    have h1 : eLpNorm (shellApprox F f L) ⊤ μ ≤
        eLpNorm (shellRing F f L) ⊤ μ + eLpNorm f ⊤ μ :=
      (eLpNorm_add_le le_top).trans
        (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm f le_top))
    have h2 := toReal_le_add_of_le (hring_top_ne L) hftop_ne h1
    have h3 := hring_toReal L
    linarith
  have hmeas_delta : StronglyMeasurable[F.sigma (2 ^ L : ℤ)] (shellDelta F f L) := by
    cases L with
    | zero => exact stronglyMeasurable_shellRing F f 0
    | succ M =>
      have heq : shellDelta F f (M + 1) = shellRing F f (M + 1) - shellRing F f M := by
        dsimp [shellDelta, shellApprox]
        abel
      rw [heq]
      have hpow : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by
        have : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
        have h2 : (2 ^ (M + 1) : ℤ) = 2 * (2 ^ M : ℤ) := by ring
        linarith
      exact (stronglyMeasurable_shellRing F f (M + 1)).sub
        ((stronglyMeasurable_shellRing F f M).mono (F.mono hpow))
  have hvanish_delta : μ[shellDelta F f L | F.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0 := by
    cases L with
    | zero => exact condExp_shellRing_ae_zero F f 0 le_rfl
    | succ M =>
      have heq : shellDelta F f (M + 1) = shellRing F f (M + 1) - shellRing F f M := by
        dsimp [shellDelta, shellApprox]
        abel
      rw [heq]
      have hpow : -(2 ^ (M + 1) : ℤ) ≤ -(2 ^ M : ℤ) := by
        have : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
        have h2 : (2 ^ (M + 1) : ℤ) = 2 * (2 ^ M : ℤ) := by ring
        linarith
      have hsub : μ[shellRing F f (M + 1) - shellRing F f M | F.sigma (-(2 ^ (M + 1) : ℤ))] =ᵐ[μ]
          μ[shellRing F f (M + 1) | F.sigma (-(2 ^ (M + 1) : ℤ))] -
            μ[shellRing F f M | F.sigma (-(2 ^ (M + 1) : ℤ))] :=
        condExp_sub
          (integrable_condExp.sub integrable_condExp)
          (integrable_condExp.sub integrable_condExp)
          (F.sigma (-(2 ^ (M + 1) : ℤ)))
      have h1 := condExp_shellRing_ae_zero F f (M + 1) le_rfl
      have h2 := condExp_shellRing_ae_zero F f M hpow
      filter_upwards [hsub, h1, h2] with x hx hx1 hx2
      simp [hx, hx1, hx2]
  have hdelta0 : L = 0 →
      (eLpNorm (shellDelta F f 0) p μ).toReal ≤ 2 * (eLpNorm f ⊤ μ).toReal := by
    intro _
    have hle : eLpNorm (shellRing F f 0) p μ ≤ eLpNorm (shellRing F f 0) ⊤ μ :=
      eLpNorm_le_eLpNorm_of_exponent_le le_top
    exact (toReal_le_of_le (hring_top_ne 0) hle).trans (hring_toReal 0)
  have hdelta_succ : ∀ M : ℕ, L = M + 1 →
      (eLpNorm (shellDelta F f (M + 1)) p μ).toReal ≤ 2 * symModulus F p f (2 ^ M) := by
    intro M _
    have hM_pos : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
    have hM_two : (2 ^ (M + 1) : ℤ) = 2 * (2 ^ M : ℤ) := by ring
    have hle_pos : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by linarith
    have hle_neg : -(2 ^ (M + 1) : ℤ) ≤ -(2 ^ M : ℤ) := by linarith
    set g₁ : X → ℂ := f - μ[f | F.sigma (2 ^ M : ℤ)]
    set g₂ : X → ℂ := μ[f | F.sigma (-(2 ^ M : ℤ))] - μ[f | F.tailSigma]
    set u : X → ℂ := μ[f | F.sigma (2 ^ (M + 1) : ℤ)] - μ[f | F.sigma (2 ^ M : ℤ)]
    set v : X → ℂ := μ[f | F.sigma (-(2 ^ M : ℤ))] - μ[f | F.sigma (-(2 ^ (M + 1) : ℤ))]
    have hdecomp : shellDelta F f (M + 1) = u + v := by
      dsimp [shellDelta, shellApprox, shellRing, u, v]
      abel
    have hu_ae : u =ᵐ[μ] μ[g₁ | F.sigma (2 ^ (M + 1) : ℤ)] := by
      have hsub : μ[g₁ | F.sigma (2 ^ (M + 1) : ℤ)] =ᵐ[μ]
          μ[f | F.sigma (2 ^ (M + 1) : ℤ)] -
            μ[μ[f | F.sigma (2 ^ M : ℤ)] | F.sigma (2 ^ (M + 1) : ℤ)] :=
        condExp_sub hf_int integrable_condExp (F.sigma (2 ^ (M + 1) : ℤ))
      have hfix := condExp_fix_le μ (F.mono hle_pos) (F.le_ambient _) f
      filter_upwards [hsub] with x hx
      dsimp [u]
      rw [hx, hfix, Pi.sub_apply]
    have hv_ae : v =ᵐ[μ] g₂ - μ[g₂ | F.sigma (-(2 ^ (M + 1) : ℤ))] := by
      have hsub : μ[g₂ | F.sigma (-(2 ^ (M + 1) : ℤ))] =ᵐ[μ]
          μ[μ[f | F.sigma (-(2 ^ M : ℤ))] | F.sigma (-(2 ^ (M + 1) : ℤ))] -
            μ[μ[f | F.tailSigma] | F.sigma (-(2 ^ (M + 1) : ℤ))] :=
        condExp_sub integrable_condExp integrable_condExp
          (F.sigma (-(2 ^ (M + 1) : ℤ)))
      have htow := condExp_tower_le μ (F.mono hle_neg) (F.le_ambient _) f
      have hfix := condExp_fix_le μ (F.tailSigma_le (-(2 ^ (M + 1) : ℤ))) (F.le_ambient _) f
      filter_upwards [hsub, htow] with x hx htx
      dsimp [v, g₂]
      rw [hx, Pi.sub_apply, htx, hfix]
      ring
    have hg₁_lt : eLpNorm g₁ p μ < ⊤ :=
      (eLpNorm_sub_le hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨hfp_lt, hcond_p_lt _⟩)
    have hg₂_lt : eLpNorm g₂ p μ < ⊤ :=
      (eLpNorm_sub_le hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨hcond_p_lt _, hcond_p_lt _⟩)
    have hu_le : eLpNorm u p μ ≤ eLpNorm g₁ p μ := by
      rw [eLpNorm_congr_ae hu_ae]
      exact eLpNorm_condExp_le_eLpNorm g₁ hp1
    have hv_le : eLpNorm v p μ ≤ eLpNorm g₂ p μ + eLpNorm g₂ p μ := by
      rw [eLpNorm_congr_ae hv_ae]
      exact (eLpNorm_sub_le hp1).trans
        (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm g₂ hp1))
    have hu_lt : eLpNorm u p μ < ⊤ := hu_le.trans_lt hg₁_lt
    have hv_lt : eLpNorm v p μ < ⊤ :=
      hv_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hg₂_lt, hg₂_lt⟩)
    have htot := toReal_le_add_of_le hu_lt.ne hv_lt.ne
      (hdecomp ▸ eLpNorm_add_le (f := u) (g := v) hp1)
    have hu_real := toReal_le_of_le hg₁_lt.ne hu_le
    have hv_real := toReal_le_add_of_le hg₂_lt.ne hg₂_lt.ne hv_le
    have hg₁_nonneg : 0 ≤ (eLpNorm g₁ p μ).toReal := ENNReal.toReal_nonneg
    have hmod_eq : symModulus F p f (2 ^ M) =
        (eLpNorm g₁ p μ).toReal + (eLpNorm g₂ p μ).toReal := by
      dsimp [symModulus, g₁, g₂]
    linarith
  have herr : (eLpNorm (f - shellApprox F f L) p μ).toReal ≤ symModulus F p f (2 ^ L) := by
    set g₁ : X → ℂ := f - μ[f | F.sigma (2 ^ L : ℤ)]
    set g₂ : X → ℂ := μ[f | F.sigma (-(2 ^ L : ℤ))] - μ[f | F.tailSigma]
    have hdecomp : f - shellApprox F f L = g₁ + g₂ := by
      dsimp [shellApprox, shellRing, g₁, g₂]
      abel
    have hg₁_lt : eLpNorm g₁ p μ < ⊤ :=
      (eLpNorm_sub_le hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨hfp_lt, hcond_p_lt _⟩)
    have hg₂_lt : eLpNorm g₂ p μ < ⊤ :=
      (eLpNorm_sub_le hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨hcond_p_lt _, hcond_p_lt _⟩)
    have hle := toReal_le_add_of_le hg₁_lt.ne hg₂_lt.ne
      (hdecomp ▸ eLpNorm_add_le (f := g₁) (g := g₂) hp1)
    have hmod_eq : symModulus F p f (2 ^ L) =
        (eLpNorm g₁ p μ).toReal + (eLpNorm g₂ p μ).toReal := by
      dsimp [symModulus, g₁, g₂]
    linarith
  exact ⟨⟨happrox_toReal, hring_toReal L, rfl⟩,
    ⟨stronglyMeasurable_shellRing F f L, hmeas_delta,
      condExp_shellRing_ae_zero F f L le_rfl, hvanish_delta⟩,
    hdelta0, hdelta_succ, herr⟩

/-- **Lemma 3.1(d) convergence:** If `f ∈ 𝒟_log^2`, then `f^{(L)} → f` both in `L²`
and `μ`-a.e. as `L → ∞`. -/
theorem lemma_3_1_comm_tendsto {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (F : CovariantFiltration μ T)
    {f : X → ℂ} (hf : InLogDini F 2 f) :
    Tendsto (fun L : ℕ => (eLpNorm (f - shellApprox F f L) 2 μ).toReal) atTop (𝓝 0) ∧
    (∀ᵐ x ∂μ, Tendsto (fun L : ℕ => shellApprox F f L x) atTop (𝓝 (f x))) := by
  rcases hf with ⟨hf_top, hsum_log⟩
  set g : ℕ → X → ℂ := fun L => f - shellApprox F f L
  set a : ℕ → ℝ := fun L => (eLpNorm (g L) 2 μ).toReal
  have ha_le : ∀ L : ℕ, a L ≤ ((L : ℝ) + 1) * symModulus F 2 f (2 ^ L) := by
    intro L
    have h1 : a L ≤ symModulus F 2 f (2 ^ L) :=
      (lemma_3_1_comm F hf_top L (Or.inl rfl)).2.2.2.2
    have hmod_nn : 0 ≤ symModulus F 2 f (2 ^ L) :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hL : (1 : ℝ) ≤ (L : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    have h2 : 1 * symModulus F 2 f (2 ^ L) ≤ ((L : ℝ) + 1) * symModulus F 2 f (2 ^ L) :=
      mul_le_mul_of_nonneg_right hL hmod_nn
    linarith
  have hsum_a : Summable a :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) ha_le hsum_log
  refine ⟨hsum_a.tendsto_atTop_zero, ?_⟩
  have hftop_lt : eLpNorm f ⊤ μ < ⊤ := hf_top.eLpNorm_lt_top
  have hg_ne_top : ∀ L : ℕ, eLpNorm (g L) 2 μ ≠ ⊤ := by
    intro L
    have h1 : eLpNorm (g L) 2 μ ≤ eLpNorm (g L) ⊤ μ :=
      eLpNorm_le_eLpNorm_of_exponent_le le_top
    have hring_lt : eLpNorm (shellRing F f L) ⊤ μ < ⊤ :=
      ((eLpNorm_sub_le le_top).trans
        (add_le_add (eLpNorm_condExp_le_eLpNorm f le_top)
          (eLpNorm_condExp_le_eLpNorm f le_top))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hftop_lt, hftop_lt⟩)
    have happrox_lt : eLpNorm (shellApprox F f L) ⊤ μ < ⊤ :=
      ((eLpNorm_add_le le_top).trans
        (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm f le_top))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hring_lt, hftop_lt⟩)
    have hg_top_lt : eLpNorm (g L) ⊤ μ < ⊤ :=
      (eLpNorm_sub_le le_top).trans_lt (ENNReal.add_lt_top.mpr ⟨hftop_lt, happrox_lt⟩)
    exact (h1.trans_lt hg_top_lt).ne
  have hg_meas : ∀ L : ℕ, AEMeasurable (fun x => ‖g L x‖ₑ) μ := fun L =>
    (hf_top.aestronglyMeasurable.sub
      ((integrable_condExp.aestronglyMeasurable.sub
        integrable_condExp.aestronglyMeasurable).add
        integrable_condExp.aestronglyMeasurable)).eNorm
  have htsum_meas : AEMeasurable (fun x => ∑' L : ℕ, ‖g L x‖ₑ) μ :=
    AEMeasurable.tsum hg_meas
  have hlint_lt : (∫⁻ x, ∑' L : ℕ, ‖g L x‖ₑ ∂μ) < ⊤ := by
    rw [lintegral_tsum hg_meas]
    calc ∑' L : ℕ, ∫⁻ x, ‖g L x‖ₑ ∂μ
        ≤ ∑' L : ℕ, ENNReal.ofReal (a L) := by
          refine tsum_le_tsum fun L => ?_
          calc ∫⁻ x, ‖g L x‖ₑ ∂μ
              ≤ eLpNorm (g L) 1 μ := lintegral_eNorm_le_eLpNorm_one
            _ ≤ eLpNorm (g L) 2 μ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
            _ = ENNReal.ofReal (a L) := (ENNReal.ofReal_toReal (hg_ne_top L)).symm
      _ = ENNReal.ofReal (∑' L : ℕ, a L) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum_a).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' htsum_meas hlint_lt.ne] with x hx
  have hsum_x : Summable (fun L : ℕ => ‖g L x‖) := by
    simpa [toReal_eNorm] using ENNReal.summable_toReal hx.ne
  have htend_norm : Tendsto (fun L : ℕ => ‖shellApprox F f L x - f x‖) atTop (𝓝 0) := by
    simpa [g, norm_sub_rev] using hsum_x.tendsto_atTop_zero
  exact tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm

/-! ### Noncommutative Symmetric Shells -/

section Noncommutative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Noncommutative centered symmetric truncation `x̊^{(L)} := E_{2^L}[x] - E_{-2^L}[x]`. -/
def ncShellRing (V : FilteredFiniteVNA H) (x : VNAElem V.M) (L : ℕ) : VNAElem V.M :=
  V.E_filt (2 ^ L : ℤ) x - V.E_filt (-(2 ^ L : ℤ)) x

/-- Noncommutative symmetric approximation `x^{(L)} := x̊^{(L)} + E_𝒯[x]`. -/
def ncShellApprox (V : FilteredFiniteVNA H) (x : VNAElem V.M) (L : ℕ) : VNAElem V.M :=
  ncShellRing V x L + V.E_tail x

/-- Noncommutative shell difference `Δ_L x := x^{(L)} - x^{(L-1)}`. -/
def ncShellDelta (V : FilteredFiniteVNA H) (x : VNAElem V.M) : ℕ → VNAElem V.M
  | 0 => ncShellRing V x 0
  | L + 1 => ncShellApprox V x (L + 1) - ncShellApprox V x L

private lemma IsTauCondExp.fix {V : FiniteVNA H} {N : VonNeumannAlgebra H} {hN : N ≤ V.M}
    {E : VNAElem V.M →L[ℂ] VNAElem V.M} (hE : IsTauCondExp V N hN E)
    {y : VNAElem V.M} (hy : (y : H →L[ℂ] H) ∈ N) : E y = y := by
  suffices h : E y - y = 0 from sub_eq_zero.mp h
  apply V.τ_faithful
  set z : VNAElem V.M := E y - y
  have hz : (z : H →L[ℂ] H) ∈ N := by
    simpa [z] using sub_mem (hE.mem_sub y) hy
  have hsz : ((star z : VNAElem V.M) : H →L[ℂ] H) ∈ N := by
    simpa using star_mem hz
  change V.τ (star z * (E y - y)) = 0
  rw [mul_sub, map_sub, hE.trace_eq _ hsz y, sub_self]

private lemma IsTauCondExp.tower {V : FiniteVNA H}
    {N₁ N₂ : VonNeumannAlgebra H} {hN₁ : N₁ ≤ V.M} {hN₂ : N₂ ≤ V.M}
    {E₁ E₂ : VNAElem V.M →L[ℂ] VNAElem V.M}
    (hE₁ : IsTauCondExp V N₁ hN₁ E₁) (hE₂ : IsTauCondExp V N₂ hN₂ E₂)
    (h₁₂ : N₁ ≤ N₂) (x : VNAElem V.M) : E₁ (E₂ x) = E₁ x := by
  suffices h : E₁ (E₂ x) - E₁ x = 0 from sub_eq_zero.mp h
  apply V.τ_faithful
  set z : VNAElem V.M := E₁ (E₂ x) - E₁ x
  have hz : (z : H →L[ℂ] H) ∈ N₁ := by
    simpa [z] using sub_mem (hE₁.mem_sub (E₂ x)) (hE₁.mem_sub x)
  have hsz₁ : ((star z : VNAElem V.M) : H →L[ℂ] H) ∈ N₁ := by
    simpa using star_mem hz
  have hsz₂ : ((star z : VNAElem V.M) : H →L[ℂ] H) ∈ N₂ := h₁₂ hsz₁
  change V.τ (star z * (E₁ (E₂ x) - E₁ x)) = 0
  rw [mul_sub, map_sub, hE₁.trace_eq _ hsz₁ (E₂ x), hE₂.trace_eq _ hsz₂ x,
    hE₁.trace_eq _ hsz₁ x, sub_self]

private lemma ncShellRing_mem (V : FilteredFiniteVNA H) (x : VNAElem V.M) (k : ℕ) :
    (ncShellRing V x k : H →L[ℂ] H) ∈ V.filt (2 ^ k : ℤ) := by
  have hk_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have hle : -(2 ^ k : ℤ) ≤ (2 ^ k : ℤ) := by linarith
  have h1 : (V.E_filt (2 ^ k : ℤ) x : H →L[ℂ] H) ∈ V.filt (2 ^ k : ℤ) :=
    (V.isCondExp_filt _).mem_sub x
  have h2 : (V.E_filt (-(2 ^ k : ℤ)) x : H →L[ℂ] H) ∈ V.filt (2 ^ k : ℤ) :=
    V.filt_mono hle ((V.isCondExp_filt _).mem_sub x)
  simpa [ncShellRing] using sub_mem h1 h2

private lemma E_filt_ncShellRing_zero (V : FilteredFiniteVNA H) (x : VNAElem V.M) (k : ℕ)
    {m : ℤ} (hm : m ≤ -(2 ^ k : ℤ)) :
    V.E_filt m (ncShellRing V x k) = 0 := by
  have hk_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have hm_pos : m ≤ (2 ^ k : ℤ) := by linarith
  dsimp [ncShellRing]
  rw [map_sub,
    (V.isCondExp_filt m).tower (V.isCondExp_filt (2 ^ k : ℤ)) (V.filt_mono hm_pos) x,
    (V.isCondExp_filt m).tower (V.isCondExp_filt (-(2 ^ k : ℤ))) (V.filt_mono hm) x,
    sub_self]

/-- **Lemma 3.1 (noncommutative):** Operator-norm bounds, filtration membership,
conditional vanishing, and norm convergence of `x^{(L)} → x`. -/
theorem lemma_3_1_nc (V : FilteredFiniteVNA H) (x : VNAElem V.M) (L : ℕ) :
    (‖ncShellApprox V x L‖ ≤ 3 * ‖x‖ ∧ ‖ncShellRing V x L‖ ≤ 2 * ‖x‖) ∧
    ((ncShellRing V x L : H →L[ℂ] H) ∈ V.filt (2 ^ L : ℤ) ∧
      (ncShellDelta V x L : H →L[ℂ] H) ∈ V.filt (2 ^ L : ℤ) ∧
      V.E_filt (-(2 ^ L : ℤ)) (ncShellRing V x L) = 0 ∧
      V.E_filt (-(2 ^ L : ℤ)) (ncShellDelta V x L) = 0) ∧
    (L = 0 → ‖ncShellDelta V x 0‖ ≤ 2 * ‖x‖) ∧
    (∀ M : ℕ, L = M + 1 → ‖ncShellDelta V x (M + 1)‖ ≤ 2 * ncSymModulus V x (2 ^ M)) ∧
    (‖x - ncShellApprox V x L‖ ≤ ncSymModulus V x (2 ^ L)) := by
  have hnorm_ring : ∀ k : ℕ, ‖ncShellRing V x k‖ ≤ 2 * ‖x‖ := by
    intro k
    rw [ncShellRing]
    have h1 := norm_sub_le (V.E_filt (2 ^ k : ℤ) x) (V.E_filt (-(2 ^ k : ℤ)) x)
    have h2 := (V.isCondExp_filt (2 ^ k : ℤ)).norm_le x
    have h3 := (V.isCondExp_filt (-(2 ^ k : ℤ))).norm_le x
    linarith
  have hnorm_approx : ‖ncShellApprox V x L‖ ≤ 3 * ‖x‖ := by
    rw [ncShellApprox]
    have h1 := norm_add_le (ncShellRing V x L) (V.E_tail x)
    have h2 := hnorm_ring L
    have h3 := V.isCondExp_tail.norm_le x
    linarith
  have hmem_delta : (ncShellDelta V x L : H →L[ℂ] H) ∈ V.filt (2 ^ L : ℤ) := by
    cases L with
    | zero => exact ncShellRing_mem V x 0
    | succ M =>
      have heq : ncShellDelta V x (M + 1) = ncShellRing V x (M + 1) - ncShellRing V x M := by
        dsimp [ncShellDelta, ncShellApprox]
        abel
      rw [heq]
      have hpow : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by
        have : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
        have h2 : (2 ^ (M + 1) : ℤ) = 2 * (2 ^ M : ℤ) := by ring
        linarith
      simpa using sub_mem (ncShellRing_mem V x (M + 1))
        (V.filt_mono hpow (ncShellRing_mem V x M))
  have hvanish_delta : V.E_filt (-(2 ^ L : ℤ)) (ncShellDelta V x L) = 0 := by
    cases L with
    | zero => exact E_filt_ncShellRing_zero V x 0 le_rfl
    | succ M =>
      have heq : ncShellDelta V x (M + 1) = ncShellRing V x (M + 1) - ncShellRing V x M := by
        dsimp [ncShellDelta, ncShellApprox]
        abel
      rw [heq, map_sub]
      have hpow : -(2 ^ (M + 1) : ℤ) ≤ -(2 ^ M : ℤ) := by
        have : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
        have h2 : (2 ^ (M + 1) : ℤ) = 2 * (2 ^ M : ℤ) := by ring
        linarith
      rw [E_filt_ncShellRing_zero V x (M + 1) le_rfl,
        E_filt_ncShellRing_zero V x M hpow, sub_self]
  have hdelta0 : L = 0 → ‖ncShellDelta V x 0‖ ≤ 2 * ‖x‖ := fun _ => hnorm_ring 0
  have hdelta_succ : ∀ M : ℕ, L = M + 1 →
      ‖ncShellDelta V x (M + 1)‖ ≤ 2 * ncSymModulus V x (2 ^ M) := by
    intro M _
    have hM_pos : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
    have hM_two : (2 ^ (M + 1) : ℤ) = 2 * (2 ^ M : ℤ) := by ring
    have hle_pos : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by linarith
    have hle_neg : -(2 ^ (M + 1) : ℤ) ≤ -(2 ^ M : ℤ) := by linarith
    set g₁ : VNAElem V.M := x - V.E_filt (2 ^ M : ℤ) x
    set g₂ : VNAElem V.M := V.E_filt (-(2 ^ M : ℤ)) x - V.E_tail x
    set u : VNAElem V.M := V.E_filt (2 ^ (M + 1) : ℤ) x - V.E_filt (2 ^ M : ℤ) x
    set v : VNAElem V.M := V.E_filt (-(2 ^ M : ℤ)) x - V.E_filt (-(2 ^ (M + 1) : ℤ)) x
    have hdecomp : ncShellDelta V x (M + 1) = u + v := by
      dsimp [ncShellDelta, ncShellApprox, ncShellRing, u, v]
      abel
    have hu_eq : u = V.E_filt (2 ^ (M + 1) : ℤ) g₁ := by
      have hfix : V.E_filt (2 ^ (M + 1) : ℤ) (V.E_filt (2 ^ M : ℤ) x) =
          V.E_filt (2 ^ M : ℤ) x :=
        (V.isCondExp_filt _).fix (V.filt_mono hle_pos ((V.isCondExp_filt _).mem_sub x))
      dsimp [u, g₁]
      rw [map_sub, hfix]
    have hv_eq : v = g₂ - V.E_filt (-(2 ^ (M + 1) : ℤ)) g₂ := by
      have htow : V.E_filt (-(2 ^ (M + 1) : ℤ)) (V.E_filt (-(2 ^ M : ℤ)) x) =
          V.E_filt (-(2 ^ (M + 1) : ℤ)) x :=
        (V.isCondExp_filt _).tower (V.isCondExp_filt _) (V.filt_mono hle_neg) x
      have htail_mem : (V.E_tail x : H →L[ℂ] H) ∈ V.filt (-(2 ^ (M + 1) : ℤ)) :=
        (V.tail_spec _).mp (V.isCondExp_tail.mem_sub x) _
      have hfix : V.E_filt (-(2 ^ (M + 1) : ℤ)) (V.E_tail x) = V.E_tail x :=
        (V.isCondExp_filt _).fix htail_mem
      dsimp [v, g₂]
      rw [map_sub, htow, hfix]
      abel
    have hu_le : ‖u‖ ≤ ‖g₁‖ := by
      rw [hu_eq]
      exact (V.isCondExp_filt (2 ^ (M + 1) : ℤ)).norm_le g₁
    have hv_le : ‖v‖ ≤ 2 * ‖g₂‖ := by
      rw [hv_eq]
      have h1 := norm_sub_le g₂ (V.E_filt (-(2 ^ (M + 1) : ℤ)) g₂)
      have h2 := (V.isCondExp_filt (-(2 ^ (M + 1) : ℤ))).norm_le g₂
      linarith
    have htot : ‖ncShellDelta V x (M + 1)‖ ≤ ‖u‖ + ‖v‖ := by
      rw [hdecomp]
      exact norm_add_le u v
    have hg₁_nn : 0 ≤ ‖g₁‖ := norm_nonneg g₁
    have hmod_eq : ncSymModulus V x (2 ^ M) = ‖g₁‖ + ‖g₂‖ := by
      dsimp [ncSymModulus, g₁, g₂]
    linarith
  have herr : ‖x - ncShellApprox V x L‖ ≤ ncSymModulus V x (2 ^ L) := by
    set g₁ : VNAElem V.M := x - V.E_filt (2 ^ L : ℤ) x
    set g₂ : VNAElem V.M := V.E_filt (-(2 ^ L : ℤ)) x - V.E_tail x
    have hdecomp : x - ncShellApprox V x L = g₁ + g₂ := by
      dsimp [ncShellApprox, ncShellRing, g₁, g₂]
      abel
    have h1 : ‖x - ncShellApprox V x L‖ ≤ ‖g₁‖ + ‖g₂‖ := by
      rw [hdecomp]
      exact norm_add_le g₁ g₂
    have hmod_eq : ncSymModulus V x (2 ^ L) = ‖g₁‖ + ‖g₂‖ := by
      dsimp [ncSymModulus, g₁, g₂]
    linarith
  exact ⟨⟨hnorm_approx, hnorm_ring L⟩,
    ⟨ncShellRing_mem V x L, hmem_delta, E_filt_ncShellRing_zero V x L le_rfl, hvanish_delta⟩,
    hdelta0, hdelta_succ, herr⟩

/-- **Lemma 3.1 (noncommutative convergence):** If `x ∈ 𝒟_log^∞(ℳ, ℳ_•)`, then
`ncShellApprox V x L → x` in operator norm as `L → ∞`. -/
theorem lemma_3_1_nc_tendsto (V : FilteredFiniteVNA H) (x : VNAElem V.M)
    (hx : InNCLogDini V x) :
    Tendsto (fun L : ℕ => ncShellApprox V x L) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun L : ℕ => ((L : ℝ) + 1) * ncSymModulus V x (2 ^ L)) atTop (𝓝 0) :=
    hx.tendsto_atTop_zero
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) h0
  rw [norm_sub_rev]
  have hle := (lemma_3_1_nc V x L).2.2.2.2
  have hnonneg : 0 ≤ ncSymModulus V x (2 ^ L) := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  exact hle.trans (le_mul_of_one_le_left hnonneg hL1)

end Noncommutative

end MultilinearErgodic
end
