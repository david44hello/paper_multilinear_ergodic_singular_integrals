-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# Standalone Challenge: Multilinear Ergodic Singular Integrals and Polynomial Carleson Operators

Standalone definitions and main theorem statements for version 1 of the paper:
- `CovariantFiltration`, tail σ-algebra `tailSigma`, and `IsKSystem` (Definition 1.1(a));
- symmetric filtration modulus `symModulus` and Log-Dini spaces `InLogDini`, `logDiniNorm`
  (Definition 1.1(b));
- discrete Calderón–Zygmund size-1 kernels `IsSizeOneKernel` (Definition 1.1(c));
- admissible integer-valued polynomials `IsAdmissiblePoly` (Definition 1.1(d));
- extended-real `r`-variation seminorm `rVariation` (Definition 1.1(e));
- truncated one-sided, two-sided, raw, and polynomial-modulated multilinear ergodic
  singular integrals (`HPlusMod`, `HMinusMod`, `HMod`, `HPlus`, `HMinus`, `H`, `HRaw`);
- higher-dimensional `ℤᵈ` actions, coordinate-directed filtrations, size-`d` kernels,
  and multivariate singular integrals (`ZdAction`, `CoordFiltrations`, `IsSizeDKernel`, `HZd`);
- concrete finite von Neumann algebras (`FiniteVNA`), projection lattice infima
  (`projInfInVNA`), τ-preserving conditional expectations (`IsTauCondExp`), and
  filtered finite von Neumann algebras (`FilteredFiniteVNA`, `InNCLogDini`, `HNCPlusMod`);
- main theorem statements: `theorem_1_2_a`, `theorem_1_2_b`, `theorem_1_2_c`,
  `theorem_1_3`, `theorem_1_4_a`, `theorem_1_4_b`, `theorem_1_5_ab`, `theorem_1_5_c`,
  `theorem_1_5_c_trivial_tail_criterion`, `theorem_1_6_a`, `theorem_1_6_b`,
  `theorem_1_6_c`, `theorem_1_6_d`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-! ### 1. Basic Helpers: Phase, Integer Iterates, and σ-Algebra Equality mod μ -/

/-- Complex phase `e(t) := exp(2π i t)`. -/
def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Natural-number iterate of a measurable equivalence `T : X ≃ᵐ X`. -/
def iterNatEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) : ℕ → (X ≃ᵐ X)
  | 0 => MeasurableEquiv.refl X
  | m + 1 => (iterNatEquiv T m).trans T

/-- The `n`-th iterate of a measurable equivalence `T : X ≃ᵐ X` for `n : ℤ`. -/
def iterEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) : ℤ → (X ≃ᵐ X)
  | Int.ofNat m => iterNatEquiv T m
  | Int.negSucc m => iterNatEquiv T.symm (m + 1)

/-- Two sub-σ-algebras agree mod `μ` when every measurable set of either agrees a.e.
with a measurable set of the other. -/
def AeEqSigma {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m₁ m₂ : MeasurableSpace X) : Prop :=
  (∀ s : Set X, MeasurableSet[m₁] s → ∃ t : Set X, MeasurableSet[m₂] t ∧ s =ᵐ[μ] t) ∧
  (∀ t : Set X, MeasurableSet[m₂] t → ∃ s : Set X, MeasurableSet[m₁] s ∧ s =ᵐ[μ] t)

/-! ### 2. Definition 1.1: Covariant Filtrations, Log-Dini Spaces, Kernels, Polynomials, Variation -/

/-- A `T`-covariant bi-infinite filtration `(ℱ_m)_{m ∈ ℤ}` on a probability space
`(X, ℬ, μ, T)` (Definition 1.1(a)). -/
structure CovariantFiltration {X : Type*} [m0 : MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) where
  /-- The `m`-th sub-σ-algebra `ℱ_m`. -/
  sigma : ℤ → MeasurableSpace X
  /-- Every `ℱ_m` is a sub-σ-algebra of the ambient σ-algebra `ℬ`. -/
  le_ambient : ∀ m : ℤ, sigma m ≤ m0
  /-- Increasing: `ℱ_m ⊆ ℱ_{m+1}`. -/
  mono : Monotone sigma
  /-- Covariance: `T⁻¹ ℱ_m = ℱ_{m+1}` (mod `μ`). -/
  covariant : ∀ m : ℤ, AeEqSigma μ ((sigma m).comap T) (sigma (m + 1))
  /-- Generation: `⋁_{m ∈ ℤ} ℱ_m = ℬ` (mod `μ`). -/
  generates : AeEqSigma μ (⨆ m : ℤ, sigma m) m0

/-- Tail σ-algebra `𝒯 := ⋂_{m ∈ ℤ} ℱ_m` (Definition 1.1(a)). -/
@[instance_reducible]
def CovariantFiltration.tailSigma {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T) : MeasurableSpace X :=
  ⨅ m : ℤ, F.sigma m

lemma CovariantFiltration.tailSigma_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T) (m : ℤ) :
    F.tailSigma ≤ F.sigma m :=
  iInf_le F.sigma m

lemma CovariantFiltration.tailSigma_le_ambient {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T) :
    F.tailSigma ≤ m0 :=
  (F.tailSigma_le 0).trans (F.le_ambient 0)

/-- On a probability space, a system is a `K`-system if `𝒯 = {∅, X}` mod `μ`
(`μ s = 0 ∨ μ s = 1` for all `𝒯`-measurable sets `s`; Definition 1.1(a)). -/
def CovariantFiltration.IsKSystem {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (F : CovariantFiltration μ T) : Prop :=
  ∀ s : Set X, MeasurableSet[F.tailSigma] s → μ s = 0 ∨ μ s = 1

/-- Symmetric filtration modulus `ω_p(f; m) := ‖f - E[f | ℱ_m]‖_{L^p} + ‖E[f | ℱ_{-m}] - E[f | 𝒯]‖_{L^p}`
(Definition 1.1(b)). -/
def symModulus {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (p : ℝ≥0∞) (f : X → ℂ) (m : ℕ) : ℝ :=
  (eLpNorm (f - μ[f | F.sigma (m : ℤ)]) p μ).toReal +
    (eLpNorm (μ[f | F.sigma (-(m : ℤ))] - μ[f | F.tailSigma]) p μ).toReal

/-- Membership in the Log-Dini filtration space `𝒟_log^p(X, μ, ℱ_•)` (Definition 1.1(b)). -/
def InLogDini {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (p : ℝ≥0∞) (f : X → ℂ) : Prop :=
  MemLp f ⊤ μ ∧ Summable (fun L : ℕ => ((L : ℝ) + 1) * symModulus F p f (2 ^ L))

/-- The Log-Dini norm `‖f‖_{𝒟_log^p} := ‖f‖_{L^∞} + ∑_{L=0}^∞ (L + 1) ω_p(f; 2^L)`
(Definition 1.1(b)). -/
def logDiniNorm {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) (p : ℝ≥0∞) (f : X → ℂ) : ℝ :=
  (eLpNorm f ⊤ μ).toReal + ∑' L : ℕ, ((L : ℝ) + 1) * symModulus F p f (2 ^ L)

/-- Discrete Calderón–Zygmund size-1 kernel: `|K(n)| ≤ C_K / |n|` for `n ≠ 0`
(Definition 1.1(c)). -/
def IsSizeOneKernel (K : ℤ → ℂ) (CK : ℝ) : Prop :=
  0 ≤ CK ∧ ∀ n : ℤ, n ≠ 0 → ‖K n‖ ≤ CK / |(n : ℝ)|

/-- Odd kernel: `K(-n) = -K(n)` for all `n ≥ 1`. -/
def IsOddKernel (K : ℤ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → K (-(n : ℤ)) = -K (n : ℤ)

/-- Integer-valued polynomial `P ∈ ℚ[X]`: `P(ℤ) ⊆ ℤ`. -/
def IsIntegerValued (p : Polynomial ℚ) : Prop :=
  ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ)

/-- Reduced numerator `(p.eval (n : ℚ)).num`, giving exact integer evaluation at `n : ℤ`
whenever `IsIntegerValued p`. -/
def evalInt (p : Polynomial ℚ) (n : ℤ) : ℤ :=
  (p.eval (n : ℚ)).num

/-- Admissible `k`-tuple of integer-valued polynomials: `deg P_j ≥ 1` and
`deg(P_i - P_j) ≥ 1` for `i ≠ j` (Definition 1.1(d)). -/
def IsAdmissiblePoly {k : ℕ} (P : Fin k → Polynomial ℚ) : Prop :=
  (∀ j : Fin k, IsIntegerValued (P j)) ∧
  (∀ j : Fin k, 1 ≤ (P j).natDegree) ∧
  (∀ i j : Fin k, i ≠ j → 1 ≤ (P i - P j).natDegree)

/-- Extended-real `r`-variation seminorm `‖(a_R)_{R ≥ 1}‖_{V^r}` (Definition 1.1(e)),
taking values in `ℝ≥0∞` so unbounded variation equals `⊤` rather than a default `0`. -/
def rVariation (r : ℝ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ (J : ℕ) (_ : 1 ≤ J) (R : Fin (J + 1) → ℕ) (_ : 1 ≤ R 0) (_ : StrictMono R),
    (∑ j : Fin J, ‖a (R j.succ) - a (R j.castSucc)‖ₑ ^ r) ^ (1 / r)

/-- Finite-horizon `r`-variation seminorm `‖(M_m)_{m=0}^N‖_{V^r}` for a finite sequence
indexed by `0 ≤ m ≤ N` (Lemma 2.1(c)). -/
def rVariationFin (r : ℝ) (N : ℕ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ (J : ℕ) (_ : 1 ≤ J) (m : Fin (J + 1) → ℕ) (_ : m (Fin.last J) ≤ N) (_ : StrictMono m),
    (∑ j : Fin J, ‖a (m j.succ) - a (m j.castSucc)‖ₑ ^ r) ^ (1 / r)

/-! ### 3. Truncated Multilinear Ergodic Singular Integrals (Theorems 1.2–1.3) -/

/-- Tail-subtracted multilinear product `Δ_n(x)` (Section 1.2). -/
def deltaTerm {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (f : Fin k → X → ℂ) (n : ℤ) (x : X) : ℂ :=
  (∏ j : Fin k, f j (iterEquiv T (evalInt (P j) n) x)) -
    (∏ j : Fin k, (μ[f j | F.tailSigma]) (iterEquiv T (evalInt (P j) n) x))

/-- Positive one-sided polynomial-modulated truncated singular integral `H_R^+(x; Q)`. -/
def HPlusMod {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (Q : Polynomial ℝ) (R : ℕ) (x : X) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) R, K (n : ℤ) * ePhase (Q.eval (n : ℝ)) * deltaTerm F P f (n : ℤ) x

/-- Negative one-sided polynomial-modulated truncated singular integral `H_R^-(x; Q)`. -/
def HMinusMod {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (Q : Polynomial ℝ) (R : ℕ) (x : X) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) R,
    K (-(n : ℤ)) * ePhase (Q.eval (-(n : ℝ))) * deltaTerm F P f (-(n : ℤ)) x

/-- Two-sided polynomial-modulated truncated singular integral `H_R(x; Q)`. -/
def HMod {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (Q : Polynomial ℝ) (R : ℕ) (x : X) : ℂ :=
  HPlusMod F P K f Q R x + HMinusMod F P K f Q R x

/-- Unmodulated positive one-sided truncated singular integral `H_R^+(x)`. -/
def HPlus {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) : ℂ :=
  HPlusMod F P K f 0 R x

/-- Unmodulated negative one-sided truncated singular integral `H_R^-(x)`. -/
def HMinus {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) : ℂ :=
  HMinusMod F P K f 0 R x

/-- Unmodulated two-sided truncated singular integral `H_R(x)`. -/
def H {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (F : CovariantFiltration μ T) {k : ℕ} (P : Fin k → Polynomial ℚ)
    (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) : ℂ :=
  HPlus F P K f R x + HMinus F P K f R x

/-- Raw (uncentered) two-sided principal-value singular integral `H̃_R(x)`. -/
def HRaw {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (f : Fin k → X → ℂ) (R : ℕ) (x : X) : ℂ :=
  (∑ n ∈ Finset.Icc (1 : ℕ) R,
    K (n : ℤ) * ∏ j : Fin k, f j (iterEquiv T (evalInt (P j) (n : ℤ)) x)) +
  (∑ n ∈ Finset.Icc (1 : ℕ) R,
    K (-(n : ℤ)) * ∏ j : Fin k, f j (iterEquiv T (evalInt (P j) (-(n : ℤ))) x))

/-! ### 4. Higher-Dimensional `ℤᵈ` Setup (Theorem 1.4) -/

/-- An invertible measure-preserving `ℤᵈ`-action generated by commuting invertible
transformations `T_1, ..., T_d`. -/
structure ZdAction (d : ℕ) {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- Commuting generators `T_q`. -/
  gen : Fin d → (X ≃ᵐ X)
  /-- Each generator preserves `μ`. -/
  mp : ∀ q : Fin d, MeasurePreserving (gen q) μ μ
  /-- Generators commute pairwise. -/
  comm : ∀ q r : Fin d, ∀ x : X, gen q (gen r x) = gen r (gen q x)

/-- Action of `n ∈ ℤᵈ` on `X` via `MeasurableEquiv.trans` fold over `q ∈ Fin d`
(agreeing pointwise with `T_1^{n_1} ∘ ... ∘ T_d^{n_d}` by pairwise commutativity `A.comm`). -/
def ZdAction.act {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : ZdAction d μ) (n : Fin d → ℤ) : X ≃ᵐ X :=
  (List.finRange d).foldl (fun acc q => acc.trans (iterEquiv (A.gen q) (n q)))
    (MeasurableEquiv.refl X)

/-- `d` coordinate-directed filtrations with a common tail `𝒯` (Section 1.2). -/
structure CoordFiltrations {d : ℕ} {X : Type*} [m0 : MeasurableSpace X]
    {μ : Measure X} (A : ZdAction d μ) where
  /-- The `q`-th coordinate filtration `(ℱ_m^{(q)})_{m ∈ ℤ}`. -/
  sigma : Fin d → ℤ → MeasurableSpace X
  /-- Each `ℱ_m^{(q)}` is a sub-σ-algebra of `ℬ`. -/
  le_ambient : ∀ q : Fin d, ∀ m : ℤ, sigma q m ≤ m0
  /-- Increasing in `m` for each coordinate `q`. -/
  mono : ∀ q : Fin d, Monotone (sigma q)
  /-- Covariant along `T_q`: `T_q⁻¹ ℱ_m^{(q)} = ℱ_{m+1}^{(q)}` (mod `μ`). -/
  covariant_self : ∀ q : Fin d, ∀ m : ℤ,
    AeEqSigma μ ((sigma q m).comap (A.gen q)) (sigma q (m + 1))
  /-- Invariant along `T_r` (`r ≠ q`): `T_r⁻¹ ℱ_m^{(q)} = ℱ_m^{(q)}` (mod `μ`). -/
  invariant_other : ∀ q r : Fin d, ∀ m : ℤ, r ≠ q →
    AeEqSigma μ ((sigma q m).comap (A.gen r)) (sigma q m)
  /-- Generation: `⋁_m ℱ_m^{(q)} = ℬ` (mod `μ`). -/
  generates : ∀ q : Fin d, AeEqSigma μ (⨆ m : ℤ, sigma q m) m0
  /-- Common tail `𝒯` across all coordinates `q, r` (mod `μ`). -/
  common_tail : ∀ q r : Fin d, AeEqSigma μ (⨅ m : ℤ, sigma q m) (⨅ m : ℤ, sigma r m)

/-- Common tail σ-algebra `𝒯` of a coordinate-directed filtration (`d ≥ 1`). -/
@[instance_reducible]
def CoordFiltrations.tailSigma {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d) :
    MeasurableSpace X :=
  ⨅ m : ℤ, F.sigma ⟨0, hd⟩ m

/-- `ℓ^∞` norm `‖n‖_∞ = max_q |n_q|` on `ℤᵈ`. -/
def linfNormZd {d : ℕ} (n : Fin d → ℤ) : ℕ :=
  (Finset.univ : Finset (Fin d)).sup (fun q => (n q).natAbs)

/-- Finite cube annulus `{n ∈ ℤᵈ : 1 ≤ ‖n‖_∞ ≤ R}`. -/
def cubeAnnulus (d R : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))).filter
    (fun n => 1 ≤ linfNormZd n)

/-- Higher-dimensional symmetric modulus `ω_p^{(d)}(f; m)`. -/
def symModulusZd {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (p : ℝ≥0∞) (f : X → ℂ) (m : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun q =>
    (eLpNorm (f - μ[f | F.sigma q (m : ℤ)]) p μ).toReal +
      (eLpNorm (μ[f | F.sigma q (-(m : ℤ))] - μ[f | F.tailSigma hd]) p μ).toReal)

/-- Higher-dimensional Log-Dini space `𝒟_log^{p,(d)}`. -/
def InLogDiniZd {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (p : ℝ≥0∞) (f : X → ℂ) : Prop :=
  MemLp f ⊤ μ ∧ Summable (fun L : ℕ => ((L : ℝ) + 1) * symModulusZd F hd p f (2 ^ L))

/-- Higher-dimensional Log-Dini norm `‖f‖_{𝒟_log^{p,(d)}}`. -/
def logDiniNormZd {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (p : ℝ≥0∞) (f : X → ℂ) : ℝ :=
  (eLpNorm f ⊤ μ).toReal + ∑' L : ℕ, ((L : ℝ) + 1) * symModulusZd F hd p f (2 ^ L)

/-- Calderón–Zygmund size-`d` kernel on `ℤᵈ \ {0}`: `|K(n)| ≤ C_K ‖n‖_∞^{-d}`. -/
def IsSizeDKernel (d : ℕ) (K : (Fin d → ℤ) → ℂ) (CK : ℝ) : Prop :=
  0 ≤ CK ∧ ∀ n : Fin d → ℤ, linfNormZd n ≠ 0 → ‖K n‖ ≤ CK / ((linfNormZd n : ℝ) ^ d)

/-- Higher-dimensional truncated multilinear Calderón–Zygmund singular integral `H_R^{(d)}(x; Q)`. -/
def HZd {d k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ZdAction d μ} (F : CoordFiltrations A) (hd : 1 ≤ d)
    (c : Fin k → ℤ) (K : (Fin d → ℤ) → ℂ) (f : Fin k → X → ℂ)
    (Q : MvPolynomial (Fin d) ℝ) (R : ℕ) (x : X) : ℂ :=
  ∑ n ∈ cubeAnnulus d R,
    K n * ePhase (MvPolynomial.eval (fun q => (n q : ℝ)) Q) *
      ((∏ j : Fin k, f j (A.act (fun q => c j * n q) x)) -
       (∏ j : Fin k, (μ[f j | F.tailSigma hd]) (A.act (fun q => c j * n q) x)))

/-- Higher-dimensional raw (uncentered) principal-value singular integral. -/
def HRawZd {d k : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : ZdAction d μ) (c : Fin k → ℤ) (K : (Fin d → ℤ) → ℂ)
    (f : Fin k → X → ℂ) (R : ℕ) (x : X) : ℂ :=
  ∑ n ∈ cubeAnnulus d R,
    K n * ∏ j : Fin k, f j (A.act (fun q => c j * n q) x)

/-! ### 5. Noncommutative Finite von Neumann Algebras (Lemma 2.3 & Theorem 1.5) -/

section Noncommutative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The underlying `StarSubalgebra` element type of a `VonNeumannAlgebra H`
(inherits `NormedAlgebra ℂ`, `StarRing`, `Module ℂ`, and `NormedRing`). -/
abbrev VNAElem (M : VonNeumannAlgebra H) : Type _ := M.toStarSubalgebra

/-- Every `VonNeumannAlgebra H` is closed in operator norm (as a centralizer in a Hausdorff ring). -/
lemma VonNeumannAlgebra.isClosed_carrier (M : VonNeumannAlgebra H) :
    IsClosed (M : Set (H →L[ℂ] H)) := by
  have h : (M : Set (H →L[ℂ] H)) =
      ⋂ z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), { x : H →L[ℂ] H | z * x = x * z } := by
    conv_lhs => rw [← M.centralizer_centralizer]
    ext x
    simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_biInter fun z _ => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

/-- The closed subspace `⋂ i, closure(ran(p i))` associated with a family of operators
`p : ι → VNAElem M`. -/
def projInfSubmodule {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) :
    Submodule ℂ H :=
  ⨅ i : ι, (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).topologicalClosure

lemma projInfSubmodule_isClosed {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) :
    IsClosed (projInfSubmodule M p : Set H) := by
  simpa [projInfSubmodule] using isClosed_iInter (fun i =>
    (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure)

/-- The orthogonal projection onto the closed intersection `⋂ i, closure(ran(p i))`
for a family of operators `p : ι → M.toStarSubalgebra` in a concrete `VonNeumannAlgebra H`. -/
def projInfOp {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) : H →L[ℂ] H :=
  haveI : CompleteSpace (projInfSubmodule M p) := (projInfSubmodule_isClosed M p).completeSpace_coe
  (projInfSubmodule M p).starProjection

/-- Every `z` in the commutant of `M` commutes with `projInfOp M p`, hence `projInfOp M p ∈ M`. -/
lemma projInfOp_mem {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) :
    projInfOp M p ∈ M.toStarSubalgebra := by
  change projInfOp M p ∈ (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer]
  intro z hz
  set K : Submodule ℂ H :=
    ⨅ i : ι, (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).topologicalClosure
  have hclosed : IsClosed (K : Set H) := by
    simpa [K] using isClosed_iInter (fun i =>
      (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure)
  have : CompleteSpace K := hclosed.completeSpace_coe
  have hmaps : ∀ w : H →L[ℂ] H, w ∈ Set.centralizer (M : Set (H →L[ℂ] H)) →
      ∀ v ∈ K, w v ∈ K := by
    intro w hw v hv
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    have hcomm : (p i : H →L[ℂ] H) * w = w * (p i : H →L[ℂ] H) := hw (p i) (p i).2
    have hcont : Continuous w := w.continuous
    have hv' : v ∈ closure (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap) : Set H) := hv i
    have hw_img : w '' (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap) : Set H) ⊆
        (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap) : Set H) := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨w u, ?_⟩
      change (p i : H →L[ℂ] H) (w u) = w ((p i : H →L[ℂ] H) u)
      exact congrArg (fun f : H →L[ℂ] H => f u) hcomm
    exact closure_mono hw_img (image_closure_subset_closure_image hcont ⟨v, hv', rfl⟩)
  have hz_star : star z ∈ Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro a ha
    have h1 := hz (star a) (star_mem ha)
    have h2 := congrArg star h1
    simpa [star_mul, star_star] using h2.symm
  have hz_K : ∀ v ∈ K, z v ∈ K := hmaps z hz
  have hz_Korth : ∀ v ∈ Kᗮ, z v ∈ Kᗮ := by
    intro v hv u hu
    have hstar_adj : inner ℂ u (z v) = inner ℂ ((star z) u) v := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using
        (ContinuousLinearMap.adjoint_inner_left z v u).symm
    rw [hstar_adj]
    exact hv (star z u) (hmaps (star z) hz_star u hu)
  have hproj_zero : ∀ w ∈ Kᗮ, K.starProjection w = 0 := by
    intro w hw
    have hmemK : K.starProjection w ∈ K := Submodule.starProjection_apply_mem K w
    have hmemO : K.starProjection w ∈ Kᗮ := by
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := K) w
      have heq : K.starProjection w = w - (w - K.starProjection w) :=
        (sub_sub_cancel w (K.starProjection w)).symm
      rw [heq]
      exact Kᗮ.sub_mem hw hsub
    have h0 : inner ℂ (K.starProjection w) (K.starProjection w) = 0 := hmemO _ hmemK
    exact inner_self_eq_zero.mp h0
  ext v
  change z (K.starProjection v) = K.starProjection (z v)
  have hv_decomp : v = K.starProjection v + (v - K.starProjection v) :=
    (add_sub_cancel (K.starProjection v) v).symm
  have h1 : z (K.starProjection v) ∈ K := hz_K _ (Submodule.starProjection_apply_mem K v)
  have h2 : z (v - K.starProjection v) ∈ Kᗮ :=
    hz_Korth _ (Submodule.sub_starProjection_mem_orthogonal v)
  have h3 : z v = z (K.starProjection v) + z (v - K.starProjection v) := by
    rw [← map_add, ← hv_decomp]
  rw [h3, map_add, Submodule.starProjection_eq_self_iff.mpr h1, hproj_zero _ h2, add_zero]

/-- Orthogonal projection in `M` onto `⋂ i, closure(ran(p i))` (the projection-lattice
infimum `⋀ i, p i` whenever each `p i` is a star projection). -/
def projInfInVNA {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) : VNAElem M :=
  ⟨projInfOp M p, projInfOp_mem M p⟩

/-- Orthogonal projection in `M` onto `closure(ran(p)) ∩ closure(ran(q))` (the binary
projection-lattice infimum `p ∧ q` whenever `p` and `q` are star projections). -/
def projMeetInVNA (M : VonNeumannAlgebra H) (p q : VNAElem M) : VNAElem M :=
  projInfInVNA M (fun b : Bool => if b then p else q)

/-- A concrete finite von Neumann algebra `(ℳ, τ)` on a Hilbert space `H` with a
faithful normal tracial state `τ`. -/
structure FiniteVNA (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying concrete von Neumann algebra `ℳ ⊆ B(H)`. -/
  M : VonNeumannAlgebra H
  /-- Faithful normal tracial state `τ : ℳ → ℂ`. -/
  τ : VNAElem M →L[ℂ] ℂ
  /-- Normalization `τ(1) = 1`. -/
  τ_one : τ 1 = 1
  /-- Positivity: `τ(x* x) ∈ [0, ∞)`. -/
  τ_pos : ∀ x : VNAElem M, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0
  /-- Faithfulness: `τ(x* x) = 0 → x = 0`. -/
  τ_faithful : ∀ x : VNAElem M, τ (star x * x) = 0 → x = 0
  /-- Traciality: `τ(xy) = τ(yx)`. -/
  τ_tracial : ∀ x y : VNAElem M, τ (x * y) = τ (y * x)
  /-- Normality on decreasing sequences of projections:
  `p_n ↓ p_∞` implies `τ(p_n) → τ(p_∞)`. -/
  τ_normal : ∀ (p : ℕ → VNAElem M), (∀ n, IsStarProjection (p n)) →
    Antitone (fun n => LinearMap.range ((p n : H →L[ℂ] H).toLinearMap)) →
    Tendsto (fun n => (τ (p n)).re) atTop (𝓝 (τ (projInfInVNA M p)).re)

/-- Characterization of the unique `τ`-preserving conditional expectation `E : ℳ → 𝒩`
onto a unital von Neumann subalgebra `𝒩 ≤ ℳ` (Umegaki 1954). -/
structure IsTauCondExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FiniteVNA H) (N : VonNeumannAlgebra H) (hN : N ≤ V.M)
    (E : VNAElem V.M →L[ℂ] VNAElem V.M) : Prop where
  /-- Range lies in `𝒩`. -/
  mem_sub : ∀ x : VNAElem V.M, (E x : H →L[ℂ] H) ∈ N
  /-- Trace preservation: `τ(y E(x)) = τ(y x)` for all `y ∈ 𝒩`. -/
  trace_eq : ∀ y : VNAElem V.M, (y : H →L[ℂ] H) ∈ N → ∀ x : VNAElem V.M,
    V.τ (y * E x) = V.τ (y * x)
  /-- Positivity: preserves positive elements `x* x`. -/
  pos_pres : ∀ x : VNAElem V.M, ∃ y : VNAElem V.M, E (star x * x) = star y * y
  /-- Operator-norm contractivity: `‖E(x)‖ ≤ ‖x‖`. -/
  norm_le : ∀ x : VNAElem V.M, ‖E x‖ ≤ ‖x‖

/-- Natural-number iterate of a `*`-automorphism `α`. -/
def iterNatStarAlgEquiv {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (α : A ≃⋆ₐ[ℂ] A) : ℕ → (A ≃⋆ₐ[ℂ] A)
  | 0 => StarAlgEquiv.refl ℂ A
  | m + 1 => (iterNatStarAlgEquiv α m).trans α

/-- Iterated `*`-automorphism `α^n` for `n : ℤ`. -/
def iterStarAlgEquiv {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (α : A ≃⋆ₐ[ℂ] A) : ℤ → (A ≃⋆ₐ[ℂ] A)
  | Int.ofNat m => iterNatStarAlgEquiv α m
  | Int.negSucc m => iterNatStarAlgEquiv α.symm (m + 1)

/-- A filtered finite von Neumann algebra `(ℳ, τ, α, (ℳ_m)_{m ∈ ℤ})` on `H` with
`τ`-preserving `*`-automorphism `α`, WOT-generating covariant filtration `(ℳ_m)_{m ∈ ℤ}`
satisfying `(⋃_m ℳ_m)'' = ℳ`, tail `𝒯 := ⋂_m ℳ_m`, and supplied `τ`-preserving conditional
expectations `E_m : ℳ → ℳ_m` and `E_𝒯 : ℳ → 𝒯` satisfying `IsTauCondExp`. -/
structure FilteredFiniteVNA (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends FiniteVNA H where
  /-- `τ`-preserving `*`-automorphism `α ∈ Aut(ℳ, τ)`. -/
  α : VNAElem M ≃⋆ₐ[ℂ] VNAElem M
  /-- `τ(α(x)) = τ(x)`. -/
  α_tau : ∀ x : VNAElem M, τ (α x) = τ x
  /-- Filtration von Neumann subalgebras `ℳ_m ≤ ℳ` (`m ∈ ℤ`). -/
  filt : ℤ → VonNeumannAlgebra H
  /-- Each `ℳ_m ≤ ℳ`. -/
  filt_le : ∀ m : ℤ, filt m ≤ M
  /-- Increasing: `ℳ_m ≤ ℳ_{m+1}`. -/
  filt_mono : Monotone filt
  /-- Covariance: `x ∈ ℳ_m ↔ α(x) ∈ ℳ_{m+1}`. -/
  filt_cov : ∀ (m : ℤ) (x : VNAElem M), (x : H →L[ℂ] H) ∈ filt m ↔ (α x : H →L[ℂ] H) ∈ filt (m + 1)
  /-- WOT-generation: `(⋃_{m ∈ ℤ} ℳ_m)'' = ℳ`. -/
  filt_generates :
    Set.centralizer (Set.centralizer (⋃ m : ℤ, (filt m : Set (H →L[ℂ] H)))) =
      (M : Set (H →L[ℂ] H))
  /-- Tail von Neumann subalgebra `𝒯 = ⋂_m ℳ_m`. -/
  tail : VonNeumannAlgebra H
  /-- `𝒯 ≤ ℳ_m` for all `m`, and `x ∈ 𝒯 ↔ ∀ m, x ∈ ℳ_m`. -/
  tail_spec : ∀ x : H →L[ℂ] H, x ∈ tail ↔ ∀ m : ℤ, x ∈ filt m
  /-- `τ`-preserving conditional expectation `E_m : ℳ → ℳ_m`. -/
  E_filt : ℤ → (VNAElem M →L[ℂ] VNAElem M)
  /-- `E_m` is the `τ`-preserving conditional expectation onto `ℳ_m`. -/
  isCondExp_filt : ∀ m : ℤ, IsTauCondExp toFiniteVNA (filt m) (filt_le m) (E_filt m)
  /-- `τ`-preserving conditional expectation `E_𝒯 : ℳ → 𝒯`. -/
  E_tail : VNAElem M →L[ℂ] VNAElem M
  /-- `E_𝒯` is the `τ`-preserving conditional expectation onto `𝒯`. -/
  isCondExp_tail : IsTauCondExp toFiniteVNA tail (fun _ hx => filt_le 0 ((tail_spec _).mp hx 0)) E_tail

/-- Noncommutative symmetric filtration modulus `ω_∞(x; m)`. -/
def ncSymModulus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) (x : VNAElem V.M) (m : ℕ) : ℝ :=
  ‖x - V.E_filt (m : ℤ) x‖ + ‖V.E_filt (-(m : ℤ)) x - V.E_tail x‖

/-- Noncommutative Log-Dini space `𝒟_log^∞(ℳ, ℳ_•)`. -/
def InNCLogDini {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) (x : VNAElem V.M) : Prop :=
  Summable (fun L : ℕ => ((L : ℝ) + 1) * ncSymModulus V x (2 ^ L))

/-- Noncommutative Log-Dini norm `‖x‖_{𝒟_log^∞}`. -/
def ncLogDiniNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) (x : VNAElem V.M) : ℝ :=
  ‖x‖ + ∑' L : ℕ, ((L : ℝ) + 1) * ncSymModulus V x (2 ^ L)

/-- Left-to-right ordered product `∏_{j=1}^k a_j` in a (possibly noncommutative) monoid. -/
def orderedProd {A : Type*} [Monoid A] {k : ℕ} (a : Fin k → A) : A :=
  (List.finRange k).foldl (fun acc j => acc * a j) 1

/-- Noncommutative tail-subtracted ordered product `Δ_n^{nc}`. -/
def ncDeltaTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (x : Fin k → VNAElem V.M) (n : ℤ) : VNAElem V.M :=
  orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (x j)) -
    orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (V.E_tail (x j)))

/-- Noncommutative positive one-sided modulated singular integral `H_R^{nc,+}(Q)`. -/
def HNCPlusMod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (x : Fin k → VNAElem V.M)
    (Q : Polynomial ℝ) (R : ℕ) : VNAElem V.M :=
  ∑ n ∈ Finset.Icc (1 : ℕ) R,
    (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncDeltaTerm V P x (n : ℤ)

/-- Noncommutative negative one-sided modulated singular integral `H_R^{nc,-}(Q)`. -/
def HNCMinusMod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (x : Fin k → VNAElem V.M)
    (Q : Polynomial ℝ) (R : ℕ) : VNAElem V.M :=
  ∑ n ∈ Finset.Icc (1 : ℕ) R,
    (K (-(n : ℤ)) * ePhase (Q.eval (-(n : ℝ)))) • ncDeltaTerm V P x (-(n : ℤ))

/-- Noncommutative two-sided modulated singular integral `H_R^{nc}(Q)`. -/
def HNCMod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (x : Fin k → VNAElem V.M)
    (Q : Polynomial ℝ) (R : ℕ) : VNAElem V.M :=
  HNCPlusMod V P K x Q R + HNCMinusMod V P K x Q R

/-- Noncommutative raw (uncentered) two-sided principal-value singular integral. -/
def HNCRaw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (K : ℤ → ℂ) (x : Fin k → VNAElem V.M) (R : ℕ) : VNAElem V.M :=
  (∑ n ∈ Finset.Icc (1 : ℕ) R,
    K (n : ℤ) • orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) (n : ℤ)) (x j))) +
  (∑ n ∈ Finset.Icc (1 : ℕ) R,
    K (-(n : ℤ)) • orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) (-(n : ℤ))) (x j)))

/-- Trivial tail `𝒯 = ℂ 1` in a filtered finite von Neumann algebra. -/
def FilteredFiniteVNA.HasTrivialTail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : FilteredFiniteVNA H) : Prop :=
  ∀ y : VNAElem V.M, (y : H →L[ℂ] H) ∈ V.tail → ∃ c : ℂ, y = c • (1 : VNAElem V.M)

end Noncommutative

/-- Explicit `2`-adic sign sequence `ω_m = +1` for `m ≥ 0` and
`ω_m = (-1)^{ν_2(|m|) + 1}` for `m ≤ -1` (Theorem 1.6(d), Section 6). -/
def twoAdicSign (m : ℤ) : ℝ :=
  if 0 ≤ m then 1 else (-1 : ℝ) ^ (padicValNat 2 m.natAbs + 1)


/-! ### 6. Main Theorem Statements (Version 1) -/

/-- **Theorem 1.2(a):** For `k ≥ 1`, admissible integer-valued polynomials `P`, any
invertible measure-preserving probability system `(X, μ, T)` with covariant filtration `F`,
size-1 kernel `K` (constant `CK`), and observables `f_j ∈ 𝒟_log^2`, establishes `μ`-a.e.
and `L²` convergence of `H_R^+`, `H_R^-`, and `H_R` and the `L²` maximal bound for
`H_R^+` and `H_R^-` with constant `C ≥ 0` depending only on `k` and `P`. -/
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
          ENNReal.ofReal (C * CK * ∏ j : Fin k, logDiniNorm F 2 (f j)) := by sorry

/-- **Theorem 1.2(b):** For `k ≥ 1`, admissible integer-valued polynomials `P`, `r > 2`,
any invertible measure-preserving probability system `(X, μ, T)` with covariant filtration `F`,
size-1 kernel `K` (constant `CK`), and observables `f_j ∈ 𝒟_log^2`, establishes the `L¹`
`r`-variation bound for `H_R^+` and `H_R^-` with constant `C ≥ 0` depending only on `r, k, P`,
and `μ`-a.e. finiteness of `‖(H_R)‖_{V^r}`. -/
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
        (∀ᵐ x ∂μ, rVariation r (fun R => H F P K f R x) < ⊤) := by sorry

/-- **Theorem 1.2(c):** On any invertible measure-preserving probability `K`-system
`(X, μ, T, F)`, for `k ≥ 1`, admissible integer-valued polynomials `P`, an odd size-1
kernel `K` (constant `CK`), and observables `f_j ∈ 𝒟_log^2`, the raw uncentered
principal-value operator `HRaw` agrees `μ`-a.e. with two-sided `H` for all `R ≥ 1`,
converges `μ`-a.e. and in `L²`, and has `μ`-a.e. finite `r`-variation for every `r > 2`. -/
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
    (∀ r : ℝ, 2 < r → ∀ᵐ x ∂μ, rVariation r (fun R => HRaw T P K f R x) < ⊤) := by sorry

/-- **Theorem 1.3:** On any invertible measure-preserving probability system `(X, μ, T)`
with covariant filtration `F`, for `k ≥ 1`, admissible integer-valued polynomials `P`,
size-1 kernel `K` (constant `CK`), and observables `f_j ∈ 𝒟_log^∞`, establishes on a single
full-measure set `X0` simultaneous all-degree (`d ≥ 0`) polynomial Carleson uniform Cauchy
convergence, pointwise convergence, and a.e. maximal finiteness. -/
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
          ‖HPlusMod F P K f Q R x‖ ≤ B ∧ ‖HMinusMod F P K f Q R x‖ ≤ B) := by sorry

/-- **Theorem 1.4(a):** For `d ≥ 1`, `k ≥ 1`, distinct nonzero integer dilations `c`,
any invertible measure-preserving probability `ℤᵈ`-action `A` with coordinate-directed
filtrations `F`, size-`d` kernel `K` (constant `CK`), and observables `f_j ∈ 𝒟_log^{2,(d)}`,
establishes `μ`-a.e. and `L²` convergence, the `L²` maximal bound with constant `C(d, k, c)`,
finite `L¹` `r`-variation (`r > 2`), and—when `F` has trivial common tail and `K` has
vanishing shell sums—a.e. equality of `HRawZd` with `HZd`, a.e. convergence, and a.e.
finite `r`-variation. -/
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
         (∀ r : ℝ, 2 < r → ∀ᵐ x ∂μ, rVariation r (fun R => HRawZd A c K f R x) < ⊤)) := by sorry

/-- **Theorem 1.4(b):** For `d ≥ 1`, `k ≥ 1`, any invertible measure-preserving
probability `ℤᵈ`-action `A` with coordinate-directed filtrations `F`, distinct nonzero
integer dilations `c`, size-`d` kernel `K` (constant `CK`), and observables
`f_j ∈ 𝒟_log^{∞,(d)}`, establishes on a single full-measure set `X0` simultaneous
multivariate polynomial Carleson uniform Cauchy convergence and a.e. maximal finiteness
across all total degrees `p₀ ≥ 0`. -/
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
            ‖HZd F hd c K f Q R x‖ ≤ B) := by sorry

section NoncommutativeStatements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 1.5(a)–(b):** For any filtered finite von Neumann algebra `V` on a complex
Hilbert space `H` (with supplied `τ`-preserving conditional expectations), `k ≥ 1`,
admissible integer-valued polynomials `P`, size-1 kernel `K` (constant `CK`), observables
`x_j ∈ 𝒟_log^∞(ℳ, ℳ_•)`, and `ε > 0`, constructs a single star projection `e ∈ ℳ` with
`Re(τ(1 - e)) < ε` giving simultaneous all-degree (`d ≥ 0`) two-sided almost uniform Cauchy
convergence, two-sided operator-norm convergence, and maximal Carleson finiteness on `e`. -/
theorem theorem_1_5_ab (V : FilteredFiniteVNA H)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK)
    {x : Fin k → VNAElem V.M} (hx : ∀ j, InNCLogDini V (x j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : VNAElem V.M, IsStarProjection e ∧ (V.τ (1 - e)).re < ε ∧
      ∀ d : ℕ,
        -- (a) Uniform two-sided a.u. Cauchy convergence over deg Q ≤ d
        (∀ δ : ℝ, 0 < δ → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖(HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1) * e‖ +
              ‖e * (HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1)‖ < δ ∧
            ‖(HNCMinusMod V P K x Q R2 - HNCMinusMod V P K x Q R1) * e‖ +
              ‖e * (HNCMinusMod V P K x Q R2 - HNCMinusMod V P K x Q R1)‖ < δ) ∧
        -- (a') Operator-norm convergence for every Q of degree ≤ d
        (∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          (∃ Lpr Lpl : VNAElem V.M,
            Tendsto (fun R => HNCPlusMod V P K x Q R * e) atTop (𝓝 Lpr) ∧
            Tendsto (fun R => e * HNCPlusMod V P K x Q R) atTop (𝓝 Lpl)) ∧
          (∃ Lmr Lml : VNAElem V.M,
            Tendsto (fun R => HNCMinusMod V P K x Q R * e) atTop (𝓝 Lmr) ∧
            Tendsto (fun R => e * HNCMinusMod V P K x Q R) atTop (𝓝 Lml))) ∧
        -- (b) Finiteness of the noncommutative polynomial Carleson supremum on e
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ‖HNCPlusMod V P K x Q R * e‖ + ‖e * HNCPlusMod V P K x Q R‖ ≤ B ∧
          ‖HNCMinusMod V P K x Q R * e‖ + ‖e * HNCMinusMod V P K x Q R‖ ≤ B) := by sorry

/-- **Theorem 1.5(c):** For any filtered finite von Neumann algebra `V` on a complex
Hilbert space `H` with trivial tail `𝒯 = ℂ 1`, `k ≥ 1`, admissible integer-valued
polynomials `P`, an odd size-1 kernel `K` (constant `CK`), observables `x_j ∈ 𝒟_log^∞(ℳ, ℳ_•)`,
and `ε > 0`, `HNCRaw` equals `HNCMod` at `Q = 0` for all `R ≥ 1` and converges two-sided
almost uniformly on a star projection `e ∈ ℳ` with `Re(τ(1 - e)) < ε`. -/
theorem theorem_1_5_c (V : FilteredFiniteVNA H) (htriv : V.HasTrivialTail)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK) (hKodd : IsOddKernel K)
    {x : Fin k → VNAElem V.M} (hx : ∀ j, InNCLogDini V (x j))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ R : ℕ, 1 ≤ R → HNCRaw V P K x R = HNCMod V P K x 0 R) ∧
    ∃ e : VNAElem V.M, IsStarProjection e ∧ (V.τ (1 - e)).re < ε ∧
      (∀ δ : ℝ, 0 < δ → ∃ R0 : ℕ, 1 ≤ R0 ∧
        ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 →
          ‖(HNCRaw V P K x R2 - HNCRaw V P K x R1) * e‖ +
            ‖e * (HNCRaw V P K x R2 - HNCRaw V P K x R1)‖ < δ) ∧
      (∃ Lr Ll : VNAElem V.M,
        Tendsto (fun R => HNCRaw V P K x R * e) atTop (𝓝 Lr) ∧
        Tendsto (fun R => e * HNCRaw V P K x R) atTop (𝓝 Ll)) := by sorry

/-- **Theorem 1.5(c) trivial-tail criterion:** In any filtered finite von Neumann algebra
`V` on a complex Hilbert space `H`, if a subset `D ⊆ ℳ` is `L²(ℳ, τ)`-dense and every
`y ∈ D` is trace-independent of `ℳ_{-K}` for some `K : ℕ`, then `V` has trivial tail
`𝒯 = ℂ 1`. -/
theorem theorem_1_5_c_trivial_tail_criterion (V : FilteredFiniteVNA H)
    (D : Set (VNAElem V.M))
    (hD_indep : ∀ y ∈ D, ∃ K : ℕ, ∀ z : VNAElem V.M, (z : H →L[ℂ] H) ∈ V.filt (-(K : ℤ)) →
      V.τ (z * y) = V.τ z * V.τ y)
    (hD_dense : ∀ x : VNAElem V.M, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D,
      (V.τ (star (x - y) * (x - y))).re < ε) :
    V.HasTrivialTail := by sorry

end NoncommutativeStatements

/-- **Theorem 1.6(a):** On any probability space `(X, μ)` with measurable equivalence
`T : X ≃ᵐ X`, covariant filtration `F`, `k ≥ 1`, and admissible integer-valued polynomials
`P`, the constant observables `f_j ≡ 1` lie in `𝒟_log^∞`, the one-sided raw harmonic sum
diverges everywhere to `+∞`, and the odd two-sided raw sum `HRaw` vanishes identically. -/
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
    (∀ (R : ℕ) (x : X), HRaw T P Kodd f R x = 0) := by sorry

/-- **Theorem 1.6(b):** Necessity of pairwise non-constant polynomial differences: for
every constant shift `b ∈ ℤ`, there exists an invertible measure-preserving probability
`K`-system `(X, μ, T, F)` on which `P_1(n) = n, P_2(n) = n + b` and `K(n) = 1/n` have
`𝒟_log^∞` observables with zero tail conditional expectation (and also with tail
conditional expectation `1`) whose `H_R^+` diverges to `+∞` `μ`-a.e. -/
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
        (∀ᵐ x ∂μ, Tendsto (fun R => (HPlus F P K g R x).re) atTop atTop)) := by sorry

/-- **Theorem 1.6(c):** Necessity of tail subtraction: there exists an invertible
measure-preserving non-`K` probability system `(X, μ, T, F)` and mean-zero tail-measurable
observables `f_1, f_2 ∈ 𝒟_log^∞` whose uncentered one-sided sum for `P_1(n) = n`,
`P_2(n) = 2n`, `K(n) = 1/n` diverges everywhere while `H_R^+` vanishes `μ`-a.e. -/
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
      (∀ R : ℕ, HPlus F P K f R =ᵐ[μ] 0) := by sorry

/-- **Theorem 1.6(d):** Logarithmic divergence of harmonic sums (naive `L^∞` barrier),
explicit `2`-adic sign identity and two-sided divergence, and existence of a noncommutative
filtered finite von Neumann algebra `V` with trivial tail and a self-adjoint unitary
observable `u ∈ ℳ_0 ∩ 𝒟_log^∞` (`E_{-1}(u) = 0`, `τ(u) = 0`) whose two-sided `H_R^{nc}(0)`
fails to be Cauchy in operator norm. -/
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
    -- (iii) Existence of a noncommutative FilteredFiniteVNA with trivial tail and
    -- observable u ∈ ℳ_0 ∩ 𝒟_log^∞ (E_{-1}(u) = 0, τ(u) = 0) whose H_R^{nc}(0)
    -- fails to be Cauchy in operator norm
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
          atTop atTop) := by sorry

end MultilinearErgodic
end
