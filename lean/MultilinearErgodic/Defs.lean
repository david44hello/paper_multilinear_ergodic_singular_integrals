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
# Core Definitions for Multiscale Martingale Peeling

This module defines all mathematical objects appearing in the statements of
Theorems 1.2–1.6 and Lemmas 2.1–3.2:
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
  filtered finite von Neumann algebras (`FilteredFiniteVNA`, `InNCLogDini`, `HNCPlusMod`).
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

/-- A system is a `K`-system if `𝒯 = {∅, X}` mod `μ` (Definition 1.1(a)). -/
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

/-- Exact integer evaluation of an integer-valued polynomial `p ∈ ℚ[X]` at `n : ℤ`. -/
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

/-- Action of `n ∈ ℤᵈ` on `X` via `T_1^{n_1} ∘ ... ∘ T_d^{n_d}`. -/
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

/-- Lattice infimum `⋀ i, p i` inside a concrete `VonNeumannAlgebra H`. -/
def projInfInVNA {ι : Type*} (M : VonNeumannAlgebra H) (p : ι → VNAElem M) : VNAElem M :=
  ⟨projInfOp M p, projInfOp_mem M p⟩

/-- Binary lattice infimum `p ∧ q` of projections in `M`. -/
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

/-- A filtered finite von Neumann algebra `(ℳ, τ, α, ℳ_0)` with `τ`-preserving
`*`-automorphism `α`, filtration `ℳ_m := α^m(ℳ_0)`, tail `𝒯 := ⋂_m ℳ_m`, and
`τ`-preserving conditional expectations `E_m : ℳ → ℳ_m` and `E_𝒯 : ℳ → 𝒯`. -/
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

end MultilinearErgodic
end
