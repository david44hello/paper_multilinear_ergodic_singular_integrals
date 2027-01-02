-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import MultilinearErgodic.Engines.AzumaNet
public import MultilinearErgodic.Engines.NCAzuma
public import MultilinearErgodic.Core.Shells
public import MultilinearErgodic.Core.PolySep

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Theorem 1.5: Noncommutative Multilinear Ergodic Hilbert Transforms and Polynomial Carleson Convergence

Proves parts (a), (b), and (c) of Theorem 1.5 in any `FilteredFiniteVNA H`:
- (a) Uniform two-sided almost uniform Cauchy convergence over all `deg Q ≤ d` simultaneously
  for all `d ≥ 0` on a single projection `e ∈ 𝒫(ℳ)` with `τ(1 - e) < ε`, plus operator-norm
  convergence of `H_R^{nc,±}(Q) e` and `e H_R^{nc,±}(Q)`;
- (b) Finiteness of the noncommutative polynomial Carleson supremum on `e`;
- (c) Raw noncommutative principal-value convergence when `𝒯 = ℂ 1` and `K` is odd, plus
  the trivial-tail verification criterion for trace-independent finite-site subalgebras.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open Filter Set

namespace MultilinearErgodic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Basic von Neumann Algebra, Trace, and Projection Helpers -/

private instance instCompleteSpaceVNAElem (M : VonNeumannAlgebra H) :
    CompleteSpace (VNAElem M) :=
  (VonNeumannAlgebra.isClosed_carrier M).completeSpace_coe

private instance instCStarAlgebraVNAElem (M : VonNeumannAlgebra H) :
    CStarAlgebra (VNAElem M) where
  toCompleteSpace := (VonNeumannAlgebra.isClosed_carrier M).completeSpace_coe
  norm_mul_self_le x := (CStarRing.norm_star_mul_self (x := (x : H →L[ℂ] H))).symm.le

private lemma norm_smul_vna {M : VonNeumannAlgebra H} (c : ℂ) (a : VNAElem M) :
    ‖c • a‖ = ‖c‖ * ‖a‖ :=
  norm_smul c (a : H →L[ℂ] H)

private lemma star_add_smul_self_mul {M : VonNeumannAlgebra H}
    (a b : VNAElem M) (d : ℂ) :
    star (a + d • b) * (a + d • b) =
      star a * a + d • (star a * b) + star d • (star b * a) + (star d * d) • (star b * b) := by
  rw [star_add, star_smul, add_mul, mul_add, mul_add,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  abel

/-- Polarization for positive tracial functionals: `τ(b* a) = conj(τ(a* b))`. -/
private lemma tau_star_mul_comm_conj (V : FiniteVNA H) (a b : VNAElem V.M) :
    V.τ (star b * a) = star (V.τ (star a * b)) := by
  have him_sum : (V.τ (star a * b) + V.τ (star b * a)).im = 0 := by
    have h1 := (V.τ_pos (a + b)).2
    have hexp : star (a + b) * (a + b) =
        star a * a + (star a * b + star b * a) + star b * b := by
      simpa using star_add_smul_self_mul a b 1 |> fun h => by
        simpa [add_assoc] using h
    rw [hexp, map_add, map_add, Complex.add_im, Complex.add_im,
      (V.τ_pos a).2, (V.τ_pos b).2, zero_add, add_zero] at h1
    simpa [map_add] using h1
  have him_i : (Complex.I * V.τ (star a * b) - Complex.I * V.τ (star b * a)).im = 0 := by
    have h2 := (V.τ_pos (a + Complex.I • b)).2
    have hexp : star (a + Complex.I • b) * (a + Complex.I • b) =
        star a * a + (Complex.I • (star a * b) - Complex.I • (star b * a)) + star b * b := by
      have h0 := star_add_smul_self_mul a b Complex.I
      have hI1 : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
      have hI2 : star (Complex.I : ℂ) * Complex.I = 1 := by
        rw [hI1, neg_mul, Complex.I_mul_I, neg_neg]
      rw [hI2, one_smul, hI1, neg_smul] at h0
      rw [h0]
      abel
    rw [hexp, map_add, map_add, Complex.add_im, Complex.add_im,
      (V.τ_pos a).2, (V.τ_pos b).2, zero_add, add_zero] at h2
    simpa [map_sub, map_smul] using h2
  apply Complex.ext
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add] at him_i
    simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.add_im] at him_sum
    simp only [Complex.star_def, Complex.conj_im]
    linarith

private lemma tau_star (V : FiniteVNA H) (a : VNAElem V.M) :
    V.τ (star a) = star (V.τ a) := by
  have h := tau_star_mul_comm_conj V 1 a
  simpa using h

/-- `L²(ℳ, τ)` Cauchy–Schwarz inequality. -/
private lemma tau_cauchy_schwarz (V : FiniteVNA H) (a b : VNAElem V.M) :
    ‖V.τ (star a * b)‖ ^ 2 ≤ (V.τ (star a * a)).re * (V.τ (star b * b)).re := by
  set w : ℂ := V.τ (star a * b)
  set A : ℝ := (V.τ (star a * a)).re
  set B : ℝ := (V.τ (star b * b)).re
  have hA : 0 ≤ A := (V.τ_pos a).1
  have hB : 0 ≤ B := (V.τ_pos b).1
  by_cases hw : ‖w‖ = 0
  · rw [hw, zero_pow two_ne_zero]
    exact mul_nonneg hA hB
  · have hw_pos : 0 < ‖w‖ ^ 2 := by positivity
    have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * ‖w‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 * B := by
      intro t
      let c : ℂ := (t : ℂ) * star w
      have hp := (V.τ_pos (a + c • b)).1
      have hexp : star (a + c • b) * (a + c • b) =
          star a * a + c • (star a * b) + star c • (star b * a) + (star c * c) • (star b * b) :=
        star_add_smul_self_mul a b c
      rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul] at hp
      have hba : V.τ (star b * a) = star w := tau_star_mul_comm_conj V a b
      rw [hba] at hp
      change 0 ≤ (V.τ (star a * a) + c * w + star c * star w + (star c * c) * V.τ (star b * b)).re at hp
      have hcw : (c * w).re = t * ‖w‖ ^ 2 := by
        have h1 : c * w = (t : ℂ) * (star w * w) := by simp [c, mul_assoc]
        have h2 : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hscw : (star c * star w).re = t * ‖w‖ ^ 2 := by
        have h1 : star c * star w = star (c * w) := by simp [mul_comm]
        rw [h1, Complex.star_def, Complex.conj_re, hcw]
      have hcc : ((star c * c) * V.τ (star b * b)).re = t ^ 2 * ‖w‖ ^ 2 * B := by
        have h1 : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : ‖c‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
          simp [c, mul_pow, sq_abs]
        rw [h1, h2, Complex.re_ofReal_mul]
      rw [Complex.add_re, Complex.add_re, Complex.add_re, hcw, hscw, hcc] at hp
      linarith
    by_cases hB0 : B = 0
    · exfalso
      have hq := hquad (-(A + 1) / (2 * ‖w‖ ^ 2))
      rw [hB0, mul_zero, add_zero] at hq
      have hcalc : A + 2 * (-(A + 1) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 = -1 := by
        field_simp [ne_of_gt hw_pos]
        ring
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hq := hquad (-1 / B)
      have hcalc : A + 2 * (-1 / B) * ‖w‖ ^ 2 + (-1 / B) ^ 2 * ‖w‖ ^ 2 * B =
          A - ‖w‖ ^ 2 / B := by
        field_simp [ne_of_gt hBpos]
        ring
      rw [hcalc] at hq
      have hle : ‖w‖ ^ 2 / B ≤ A := by linarith
      exact (div_le_iff₀ hBpos).mp hle

/-- Tower property for `τ`-preserving conditional expectations (`N₁ ≤ N₂ → E₁ ∘ E₂ = E₁`). -/
private lemma isTauCondExp_tower {V : FiniteVNA H}
    {N₁ N₂ : VonNeumannAlgebra H} {hN₁ : N₁ ≤ V.M} {hN₂ : N₂ ≤ V.M}
    {E₁ E₂ : VNAElem V.M →L[ℂ] VNAElem V.M}
    (hE₁ : IsTauCondExp V N₁ hN₁ E₁) (hE₂ : IsTauCondExp V N₂ hN₂ E₂)
    (h12 : N₁ ≤ N₂) (u : VNAElem V.M) :
    E₁ (E₂ u) = E₁ u := by
  suffices h : E₁ (E₂ u) - E₁ u = 0 from sub_eq_zero.mp h
  apply V.τ_faithful
  set w : VNAElem V.M := E₁ (E₂ u) - E₁ u
  have hw₁ : (w : H →L[ℂ] H) ∈ N₁ := N₁.sub_mem (hE₁.mem_sub (E₂ u)) (hE₁.mem_sub u)
  have hsw₁ : (star w : H →L[ℂ] H) ∈ N₁ := star_mem hw₁
  have hsw₂ : (star w : H →L[ℂ] H) ∈ N₂ := h12 hsw₁
  have h1 : V.τ (star w * E₁ (E₂ u)) = V.τ (star w * u) := by
    rw [hE₁.trace_eq (star w) hsw₁ (E₂ u), hE₂.trace_eq (star w) hsw₂ u]
  have h2 : V.τ (star w * E₁ u) = V.τ (star w * u) := hE₁.trace_eq (star w) hsw₁ u
  calc V.τ (star w * w)
      = V.τ (star w * E₁ (E₂ u)) - V.τ (star w * E₁ u) := by
          simp [w, mul_sub]
    _ = 0 := by rw [h1, h2, sub_self]

private lemma isStarProjection_one_vna (M : VonNeumannAlgebra H) :
    IsStarProjection (1 : VNAElem M) :=
  (isStarProjection_iff _).mpr ⟨mul_one 1, star_one _⟩

/-- `projInfInVNA M p` is always a star projection. -/
private lemma isStarProjection_projInfInVNA {ι : Type*} (M : VonNeumannAlgebra H)
    (p : ι → VNAElem M) : IsStarProjection (projInfInVNA M p) := by
  let K : Submodule ℂ H :=
    ⨅ i : ι, (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).topologicalClosure
  have hclosed : IsClosed (K : Set H) := by
    simpa [K] using isClosed_iInter (fun i =>
      (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure)
  have : CompleteSpace K := hclosed.completeSpace_coe
  have hsp : IsStarProjection (K.starProjection : H →L[ℂ] H) := isStarProjection_starProjection
  rw [isStarProjection_iff] at hsp ⊢
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    exact hsp.1
  · apply Subtype.ext
    exact hsp.2

private lemma isStarProjection_projMeetInVNA (M : VonNeumannAlgebra H)
    (p q : VNAElem M) : IsStarProjection (projMeetInVNA M p q) :=
  isStarProjection_projInfInVNA M _

/-- Each star projection `p i` absorbs `projInfInVNA M p` on the left and right. -/
private lemma projInfInVNA_mul_absorb {ι : Type*} (M : VonNeumannAlgebra H)
    (p : ι → VNAElem M) (i : ι) (hi : IsStarProjection (p i)) :
    p i * projInfInVNA M p = projInfInVNA M p ∧
      projInfInVNA M p * p i = projInfInVNA M p := by
  have hleft : p i * projInfInVNA M p = projInfInVNA M p := by
    apply Subtype.ext
    ext x
    let K : Submodule ℂ H :=
      ⨅ j : ι, (LinearMap.range ((p j : H →L[ℂ] H).toLinearMap)).topologicalClosure
    have hclosed : IsClosed (K : Set H) := by
      simpa [K] using isClosed_iInter (fun j =>
        (LinearMap.range ((p j : H →L[ℂ] H).toLinearMap)).isClosed_topologicalClosure)
    have : CompleteSpace K := hclosed.completeSpace_coe
    have hxK : (projInfOp M p) x ∈ K := Submodule.starProjection_apply_mem K x
    have hxi : (projInfOp M p) x ∈
        closure (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap) : Set H) :=
      (Submodule.mem_iInf _).mp hxK i
    have hfix_range : (LinearMap.range ((p i : H →L[ℂ] H).toLinearMap) : Set H) ⊆
        {w : H | (p i : H →L[ℂ] H) w = w} := by
      rintro _ ⟨u, rfl⟩
      have hidem : p i * p i = p i := (isStarProjection_iff _).mp hi |>.1
      have hidem_op : (p i : H →L[ℂ] H) * (p i : H →L[ℂ] H) = (p i : H →L[ℂ] H) :=
        congrArg Subtype.val hidem
      exact congrArg (fun f : H →L[ℂ] H => f u) hidem_op
    have hfix_closed : IsClosed {w : H | (p i : H →L[ℂ] H) w = w} :=
      isClosed_eq (p i : H →L[ℂ] H).continuous continuous_id
    exact closure_minimal hfix_range hfix_closed hxi
  refine ⟨hleft, ?_⟩
  have hq : IsStarProjection (projInfInVNA M p) := isStarProjection_projInfInVNA M p
  have hstar := congrArg star hleft
  rw [star_mul, ((isStarProjection_iff _).mp hi).2, ((isStarProjection_iff _).mp hq).2] at hstar
  exact hstar

private lemma projMeetInVNA_absorb_left (M : VonNeumannAlgebra H)
    {p q : VNAElem M} (hp : IsStarProjection p) :
    p * projMeetInVNA M p q = projMeetInVNA M p q ∧
      projMeetInVNA M p q * p = projMeetInVNA M p q := by
  simpa [projMeetInVNA] using
    projInfInVNA_mul_absorb M (fun b : Bool => if b then p else q) true (by simpa using hp)

private lemma projMeetInVNA_absorb_right (M : VonNeumannAlgebra H)
    {p q : VNAElem M} (hq : IsStarProjection q) :
    q * projMeetInVNA M p q = projMeetInVNA M p q ∧
      projMeetInVNA M p q * q = projMeetInVNA M p q := by
  simpa [projMeetInVNA] using
    projInfInVNA_mul_absorb M (fun b : Bool => if b then p else q) false (by simpa using hq)

/-- If `p * e = e`, `e * p = e`, and `IsStarProjection e`, then multiplying by `e` has smaller
operator norm than multiplying by `p` on both sides. -/
private lemma norm_mul_le_of_absorb {M : VonNeumannAlgebra H}
    {p e : VNAElem M} (he : IsStarProjection e)
    (hl : p * e = e) (hr : e * p = e) (A : VNAElem M) :
    ‖A * e‖ ≤ ‖A * p‖ ∧ ‖e * A‖ ≤ ‖p * A‖ := by
  have hne : ‖e‖ ≤ 1 := he.norm_le
  refine ⟨?_, ?_⟩
  · calc ‖A * e‖ = ‖(A * p) * e‖ := by rw [mul_assoc, hl]
      _ ≤ ‖A * p‖ * ‖e‖ := norm_mul_le _ _
      _ ≤ ‖A * p‖ * 1 := mul_le_mul_of_nonneg_left hne (norm_nonneg _)
      _ = ‖A * p‖ := mul_one _
  · calc ‖e * A‖ = ‖e * (p * A)‖ := by rw [← mul_assoc, hr]
      _ ≤ ‖e‖ * ‖p * A‖ := norm_mul_le _ _
      _ ≤ 1 * ‖p * A‖ := mul_le_mul_of_nonneg_right hne (norm_nonneg _)
      _ = ‖p * A‖ := one_mul _

private lemma tau_one_sub_nonneg (V : FiniteVNA H) {p : VNAElem V.M}
    (hp : IsStarProjection p) : 0 ≤ (V.τ (1 - p)).re := by
  have hp1 : IsStarProjection (1 - p) := isStarProjection_one_sub_iff.mpr hp
  have hsq : star (1 - p) * (1 - p) = 1 - p := by
    rw [((isStarProjection_iff _).mp hp1).2, ((isStarProjection_iff _).mp hp1).1]
  rw [← hsq]
  exact (V.τ_pos (1 - p)).1

/-- Projection infimum over a `Finset`, padded by `1` so `lemma_2_3_a.2` gives trace
subadditivity directly. -/
private def finsetProjInf {α : Type*} (M : VonNeumannAlgebra H)
    (s : Finset α) (p : α → VNAElem M) : VNAElem M :=
  let e := s.equivFin.symm
  projInfInVNA M (fun n : ℕ => if h : n < s.card then p (e ⟨n, h⟩).1 else 1)

private lemma finsetProjInf_spec {α : Type*} (V : FiniteVNA H)
    (s : Finset α) (p : α → VNAElem V.M)
    (hp : ∀ a ∈ s, IsStarProjection (p a)) :
    IsStarProjection (finsetProjInf V.M s p) ∧
      (V.τ (1 - finsetProjInf V.M s p)).re ≤ ∑ a ∈ s, (V.τ (1 - p a)).re ∧
      (∀ a ∈ s, p a * finsetProjInf V.M s p = finsetProjInf V.M s p ∧
        finsetProjInf V.M s p * p a = finsetProjInf V.M s p) := by
  let e := s.equivFin.symm
  let p_nat : ℕ → VNAElem V.M := fun n => if h : n < s.card then p (e ⟨n, h⟩).1 else 1
  have hp_nat : ∀ n : ℕ, IsStarProjection (p_nat n) := by
    intro n
    dsimp only [p_nat]
    split_ifs with h
    · exact hp _ (e ⟨n, h⟩).2
    · exact isStarProjection_one_vna V.M
  have hsupp : ∀ n ∉ Finset.range s.card, (V.τ (1 - p_nat n)).re = 0 := by
    intro n hn
    have hge : ¬ (n < s.card) := by simpa [Finset.mem_range] using hn
    simp [p_nat, hge]
  have hsum : Summable (fun n : ℕ => (V.τ (1 - p_nat n)).re) :=
    summable_of_ne_finset_zero hsupp
  have htsum : (∑' n : ℕ, (V.τ (1 - p_nat n)).re) = ∑ a ∈ s, (V.τ (1 - p a)).re := by
    rw [tsum_eq_sum hsupp]
    calc ∑ n ∈ Finset.range s.card, (V.τ (1 - p_nat n)).re
        = ∑ i : Fin s.card, (V.τ (1 - p_nat i.1)).re := by
            rw [← Fin.sum_univ_eq_sum_range (fun n => (V.τ (1 - p_nat n)).re) s.card]
      _ = ∑ i : Fin s.card, (V.τ (1 - p (e i).1)).re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [p_nat, i.2]
      _ = ∑ x : s, (V.τ (1 - p x.1)).re := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ a ∈ s, (V.τ (1 - p a)).re := Finset.sum_attach s (fun a => (V.τ (1 - p a)).re)
  refine ⟨isStarProjection_projInfInVNA V.M p_nat, ?_, ?_⟩
  · have hkap := lemma_2_3_a_summable V p_nat hp_nat hsum
    rw [htsum] at hkap
    exact hkap
  · intro a ha
    let i : Fin s.card := s.equivFin ⟨a, ha⟩
    have hei : (e i).1 = a := by
      have h1 : e i = ⟨a, ha⟩ := Equiv.symm_apply_apply s.equivFin ⟨a, ha⟩
      exact congrArg Subtype.val h1
    have hp_eq : p_nat i.1 = p a := by
      simp [p_nat, i.2, hei]
    have habs := projInfInVNA_mul_absorb V.M p_nat i.1 (hp_nat i.1)
    simpa [finsetProjInf, e, p_nat, hp_eq] using habs

/-! ### 2. `orderedProd` Algebra and Multiscale Shell Expansion -/

private lemma foldl_mul_eq_mul_prod {α A : Type*} [Monoid A] (l : List α) (a : α → A) (init : A) :
    l.foldl (fun acc j => acc * a j) init = init * (l.map a).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih (init * a x), mul_assoc]

private lemma orderedProd_eq_listProd {A : Type*} [Monoid A] {k : ℕ} (a : Fin k → A) :
    orderedProd a = ((List.finRange k).map a).prod := by
  rw [orderedProd, foldl_mul_eq_mul_prod, one_mul]

private lemma listMap_prod_norm_le {α : Type*} {M : VonNeumannAlgebra H}
    (l : List α) (a : α → VNAElem M) :
    ‖(l.map a).prod‖ ≤ (l.map (fun j => ‖a j‖)).prod := by
  induction l with
  | nil =>
      simpa using (isStarProjection_one_vna M).norm_le
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      calc ‖a x * (xs.map a).prod‖
          ≤ ‖a x‖ * ‖(xs.map a).prod‖ := norm_mul_le _ _
        _ ≤ ‖a x‖ * (xs.map (fun j => ‖a j‖)).prod :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)

private lemma orderedProd_norm_le {M : VonNeumannAlgebra H} {k : ℕ} (a : Fin k → VNAElem M) :
    ‖orderedProd a‖ ≤ ∏ j : Fin k, ‖a j‖ := by
  rw [orderedProd_eq_listProd, Fin.prod_univ_def]
  exact listMap_prod_norm_le (List.finRange k) a

private lemma orderedProd_eq_zero {M : VonNeumannAlgebra H} {k : ℕ}
    (a : Fin k → VNAElem M) (j₀ : Fin k) (hj₀ : a j₀ = 0) :
    orderedProd a = 0 := by
  have hle := orderedProd_norm_le a
  have hprod0 : (∏ j : Fin k, ‖a j‖) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  rw [hprod0] at hle
  exact norm_le_zero_iff.mp hle

private lemma listMap_prod_smul {α : Type*} {M : VonNeumannAlgebra H}
    (l : List α) (c : α → ℂ) (a : α → VNAElem M) :
    (l.map (fun j => c j • a j)).prod = (l.map c).prod • (l.map a).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma orderedProd_smul {M : VonNeumannAlgebra H} {k : ℕ}
    (c : Fin k → ℂ) (a : Fin k → VNAElem M) :
    orderedProd (fun j => c j • a j) = (∏ j : Fin k, c j) • orderedProd a := by
  rw [orderedProd_eq_listProd, orderedProd_eq_listProd, listMap_prod_smul, Fin.prod_univ_def]

private lemma continuous_listMap_prod {α : Type*} {M : VonNeumannAlgebra H} (l : List α) :
    Continuous (fun a : α → VNAElem M => (l.map a).prod) := by
  induction l with
  | nil =>
      simpa using (continuous_const : Continuous (fun _ : α → VNAElem M => (1 : VNAElem M)))
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_apply x).mul ih

private lemma continuous_orderedProd {M : VonNeumannAlgebra H} {k : ℕ} :
    Continuous (fun a : Fin k → VNAElem M => orderedProd a) := by
  have h := continuous_listMap_prod (M := M) (List.finRange k)
  simpa only [← orderedProd_eq_listProd] using h

private lemma listMap_prod_update_sub {α A : Type*} [Ring A]
    (l : List α) (hl : l.Nodup) {i : α} (hi : i ∈ l)
    (f g h : α → A)
    (hother : ∀ j ∈ l, j ≠ i → f j = g j ∧ h j = g j)
    (hslot : h i = f i - g i) :
    (l.map f).prod - (l.map g).prod = (l.map h).prod := by
  induction l with
  | nil => cases hi
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rcases hl with ⟨hx_not_mem, hxs_nodup⟩
      simp only [List.map_cons, List.prod_cons]
      by_cases hxi : x = i
      · subst hxi
        have hfg : xs.map f = xs.map g := by
          apply List.map_congr_left
          intro j hj
          exact (hother j (List.mem_cons_of_mem x hj) (fun hjeq => hx_not_mem (hjeq ▸ hj))).1
        have hhg : xs.map h = xs.map g := by
          apply List.map_congr_left
          intro j hj
          exact (hother j (List.mem_cons_of_mem x hj) (fun hjeq => hx_not_mem (hjeq ▸ hj))).2
        rw [hfg, hhg, ← sub_mul, hslot]
      · have hi_xs : i ∈ xs := by
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact absurd rfl hxi
          · exact hmem
        have hx_eq := hother x List.mem_cons_self hxi
        rw [hx_eq.1, ← mul_sub, ih hxs_nodup hi_xs (fun j hj hne =>
          hother j (List.mem_cons_of_mem x hj) hne), hx_eq.2]

private lemma orderedProd_sub {A : Type*} [Ring A] {k : ℕ} (a b : Fin k → A) :
    orderedProd b - orderedProd a =
      ∑ i : Fin k, orderedProd (fun j : Fin k =>
        if j < i then a j else if j = i then b i - a i else b j) := by
  let step : ℕ → A := fun t => orderedProd (fun j : Fin k => if j.1 < t then a j else b j)
  have h0 : step 0 = orderedProd b :=
    congrArg orderedProd (funext fun j => by simp)
  have hk_end : step k = orderedProd a :=
    congrArg orderedProd (funext fun j => by simp [j.2])
  have hdiff : ∀ i : Fin k, step i.1 - step (i.1 + 1) =
      orderedProd (fun j : Fin k =>
        if j < i then a j else if j = i then b i - a i else b j) := by
    intro i
    simp only [step, orderedProd_eq_listProd]
    refine listMap_prod_update_sub (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)
      _ _ _ ?_ ?_
    · intro j _ hji
      by_cases hlt : j.1 < i.1
      · have hlt' : j < i := hlt
        have hlt1 : j.1 < i.1 + 1 := by omega
        exact ⟨by simp [hlt, hlt1], by simp [hlt1, hlt']⟩
      · have hnotlt : ¬ (j < i) := hlt
        have hne_val : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
        have hnotlt1 : ¬ (j.1 < i.1 + 1) := by omega
        exact ⟨by simp [hlt, hnotlt1], by simp [hnotlt1, hnotlt, hji]⟩
    · simp
  calc orderedProd b - orderedProd a
      = step 0 - step k := by rw [h0, hk_end]
    _ = ∑ t ∈ Finset.range k, (step t - step (t + 1)) := (Finset.sum_range_sub' step k).symm
    _ = ∑ i : Fin k, (step i.1 - step (i.1 + 1)) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => step t - step (t + 1)) k]
    _ = ∑ i : Fin k, orderedProd (fun j : Fin k =>
          if j < i then a j else if j = i then b i - a i else b j) :=
          Finset.sum_congr rfl fun i _ => hdiff i

private lemma listMap_prod_add_eq_sum_powerset {α A : Type*} [Ring A]
    (l : List α) (hl : l.Nodup) (u v : α → A) :
    (l.map (fun j => u j + v j)).prod =
      ∑ S ∈ l.toFinset.powerset, (l.map (fun j => if j ∈ S then u j else v j)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rcases hl with ⟨hx_not_mem, hxs_nodup⟩
      have hx_not_fin : x ∉ xs.toFinset := by simpa using hx_not_mem
      have htoFin : (x :: xs).toFinset = insert x xs.toFinset := by simp
      rw [htoFin, Finset.powerset_insert]
      have hdisj : Disjoint xs.toFinset.powerset
          (xs.toFinset.powerset.image (insert x)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        have hx_in : x ∈ insert x T := Finset.mem_insert_self x T
        have hx_sub : insert x T ⊆ xs.toFinset := Finset.mem_powerset.mp hS1
        exact hx_not_fin (hx_sub hx_in)
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert x) (xs.toFinset.powerset : Set (Finset α)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : x ∉ S₁ := fun h => hx_not_fin ((Finset.mem_powerset.mp hS₁) h)
        have h2 : x ∉ S₂ := fun h => hx_not_fin ((Finset.mem_powerset.mp hS₂) h)
        have herase := congrArg (fun U => Finset.erase U x) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using herase
      rw [Finset.sum_image hinj]
      have hsum_no : ∑ S ∈ xs.toFinset.powerset,
            ((x :: xs).map (fun j => if j ∈ S then u j else v j)).prod =
          v x * ∑ S ∈ xs.toFinset.powerset,
            (xs.map (fun j => if j ∈ S then u j else v j)).prod := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun h => hx_not_fin ((Finset.mem_powerset.mp hS) h)
        simp [hxS]
      have hsum_yes : ∑ S ∈ xs.toFinset.powerset,
            ((x :: xs).map (fun j => if j ∈ insert x S then u j else v j)).prod =
          u x * ∑ S ∈ xs.toFinset.powerset,
            (xs.map (fun j => if j ∈ S then u j else v j)).prod := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [List.map_cons, List.prod_cons, Finset.mem_insert_self, ↓reduceIte]
        congr 1
        have hmap : xs.map (fun j => if j ∈ insert x S then u j else v j) =
            xs.map (fun j => if j ∈ S then u j else v j) := by
          apply List.map_congr_left
          intro j hj
          have hjx : j ≠ x := fun h => hx_not_mem (h ▸ hj)
          simp [hjx]
        rw [hmap]
      rw [hsum_no, hsum_yes]
      simp only [List.map_cons, List.prod_cons, ih hxs_nodup, add_mul]
      abel

private lemma orderedProd_add {A : Type*} [Ring A] {k : ℕ} (u v : Fin k → A) :
    orderedProd (fun j => u j + v j) =
      ∑ S : Finset (Fin k), orderedProd (fun j => if j ∈ S then u j else v j) := by
  simp only [orderedProd_eq_listProd]
  rw [listMap_prod_add_eq_sum_powerset (List.finRange k) (List.nodup_finRange k) u v]
  refine Finset.sum_congr (by ext S; simp only [Finset.mem_powerset, Finset.mem_univ, iff_true]; intro x _; simp)
    (fun S _ => ?_)
  congr 2
  ext j
  by_cases h : j ∈ S <;> simp [h]

/-- Index set of valid pairs `(i, S)` with `i ∈ S ⊆ Fin k`. -/
private def validPairs (k : ℕ) : Finset (Fin k × Finset (Fin k)) :=
  Finset.univ.filter (fun p => p.1 ∈ p.2)

private def ncApproxAt (V : FilteredFiniteVNA H) (y : VNAElem V.M) : ℕ → VNAElem V.M
  | 0 => V.E_tail y
  | L + 1 => ncShellApprox V y L

private lemma ncApproxAt_succ_sub (V : FilteredFiniteVNA H) (y : VNAElem V.M) (L : ℕ) :
    ncApproxAt V y (L + 1) - ncApproxAt V y L = ncShellDelta V y L := by
  cases L with
  | zero =>
      simp [ncApproxAt, ncShellApprox, ncShellDelta]
  | succ M =>
      rfl

private def ncAuxFactor (V : FilteredFiniteVNA H) {k : ℕ}
    (x : Fin k → VNAElem V.M) (L : ℕ) (i j : Fin k) : VNAElem V.M :=
  if j < i then
    match L with
    | 0 => 0
    | M + 1 => ncShellRing V (x j) M
  else
    ncShellRing V (x j) L

private def ncPieceFactor (V : FilteredFiniteVNA H) {k : ℕ}
    (x : Fin k → VNAElem V.M) (L : ℕ) (p : Fin k × Finset (Fin k)) (j : Fin k) : VNAElem V.M :=
  if j = p.1 then ncShellDelta V (x p.1) L
  else if j ∈ p.2 then ncAuxFactor V x L p.1 j
  else V.E_tail (x j)

private def ncW (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (x : Fin k → VNAElem V.M)
    (L : ℕ) (n : ℤ) (p : Fin k × Finset (Fin k)) : VNAElem V.M :=
  orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (ncPieceFactor V x L p j))

private def ncBeta (V : FilteredFiniteVNA H) {k : ℕ} (x : Fin k → VNAElem V.M) : ℕ → ℝ
  | 0 => 2
  | M + 1 => 2 * ∑ j : Fin k, ncSymModulus V (x j) (2 ^ M)

private lemma ncSymModulus_nonneg (V : FilteredFiniteVNA H) (y : VNAElem V.M) (m : ℕ) :
    0 ≤ ncSymModulus V y m := by
  unfold ncSymModulus
  positivity

private lemma ncBeta_nonneg (V : FilteredFiniteVNA H) {k : ℕ}
    (x : Fin k → VNAElem V.M) (L : ℕ) : 0 ≤ ncBeta V x L := by
  cases L with
  | zero => norm_num [ncBeta]
  | succ M =>
      simp only [ncBeta]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => ncSymModulus_nonneg V (x j) _)

private lemma ncBeta_summable_weighted (V : FilteredFiniteVNA H) {k : ℕ}
    {x : Fin k → VNAElem V.M} (hx : ∀ j, InNCLogDini V (x j)) :
    Summable (fun L : ℕ => ((L : ℝ) + 1) * ncBeta V x L) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun M : ℕ =>
      4 * ∑ j : Fin k, ((M : ℝ) + 1) * ncSymModulus V (x j) (2 ^ M)) :=
    (summable_sum (s := (Finset.univ : Finset (Fin k))) fun j _ => hx j).mul_left 4
  refine Summable.of_nonneg_of_le (fun M => ?_) (fun M => ?_) hdom
  · exact mul_nonneg (by positivity) (ncBeta_nonneg V x (M + 1))
  · simp only [ncBeta, Nat.cast_add, Nat.cast_one]
    have hM : ((M : ℝ) + 1 + 1) ≤ 2 * ((M : ℝ) + 1) := by linarith
    calc ((M : ℝ) + 1 + 1) * (2 * ∑ j : Fin k, ncSymModulus V (x j) (2 ^ M))
        ≤ (2 * ((M : ℝ) + 1)) * (2 * ∑ j : Fin k, ncSymModulus V (x j) (2 ^ M)) :=
          mul_le_mul_of_nonneg_right hM (mul_nonneg zero_le_two
            (Finset.sum_nonneg fun j _ => ncSymModulus_nonneg V (x j) _))
      _ = 4 * ∑ j : Fin k, ((M : ℝ) + 1) * ncSymModulus V (x j) (2 ^ M) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

/-- Every `StarAlgEquiv` on `VNAElem V.M` is isometric (via `CStarAlgebra (VNAElem V.M)`). -/
private lemma starAlgEquiv_vna_norm {M : VonNeumannAlgebra H}
    (φ : VNAElem M ≃⋆ₐ[ℂ] VNAElem M) (a : VNAElem M) :
    ‖φ a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map φ a

private lemma starAlgEquiv_vna_continuous {M : VonNeumannAlgebra H}
    (φ : VNAElem M ≃⋆ₐ[ℂ] VNAElem M) :
    Continuous φ :=
  (AddMonoidHomClass.isometry_of_norm φ (starAlgEquiv_vna_norm φ)).continuous

/-- Algebraic telescoping of `ProdAt n (L + 1) - ProdAt n L` into `∑_{p ∈ validPairs k} ncW`. -/
private lemma ncApproxProd_step_eq (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) (x : Fin k → VNAElem V.M) (L : ℕ) (n : ℤ) :
    orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (ncApproxAt V (x j) (L + 1))) -
      orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (ncApproxAt V (x j) L)) =
    ∑ p ∈ validPairs k, ncW V P x L n p := by
  rw [orderedProd_sub]
  have hfibre : ∑ p ∈ validPairs k, ncW V P x L n p =
      ∑ i : Fin k, ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
        ncW V P x L n (i, S) := by
    simp only [validPairs]
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hfibre]
  refine Finset.sum_congr rfl fun i _ => ?_
  let φ : Fin k → (VNAElem V.M ≃⋆ₐ[ℂ] VNAElem V.M) := fun j => iterStarAlgEquiv V.α (evalInt (P j) n)
  let u : Fin k → VNAElem V.M := fun j =>
    if j = i then φ i (ncShellDelta V (x i) L) else φ j (ncAuxFactor V x L i j)
  let v : Fin k → VNAElem V.M := fun j =>
    if j = i then 0 else φ j (V.E_tail (x j))
  have hslot_match : (fun j : Fin k =>
      if j < i then φ j (ncApproxAt V (x j) L)
      else if j = i then φ i (ncApproxAt V (x i) (L + 1)) - φ i (ncApproxAt V (x i) L)
      else φ j (ncApproxAt V (x j) (L + 1))) = (fun j : Fin k => u j + v j) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [u, v, ← map_sub, ncApproxAt_succ_sub]
    · by_cases hlt : j < i
      · simp only [hlt, ↓reduceIte, u, v, hji, ncAuxFactor]
        cases L with
        | zero => simp [ncApproxAt]
        | succ M => simp [ncApproxAt, ncShellApprox, map_add]
      · simp only [hlt, ↓reduceIte, hji, u, v, ncAuxFactor, ncApproxAt, ncShellApprox, map_add]
  change orderedProd (fun j : Fin k =>
      if j < i then φ j (ncApproxAt V (x j) L)
      else if j = i then φ i (ncApproxAt V (x i) (L + 1)) - φ i (ncApproxAt V (x i) L)
      else φ j (ncApproxAt V (x j) (L + 1))) = _
  rw [hslot_match, orderedProd_add]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset (Fin k) => i ∈ S)]
  have hzero : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S),
      orderedProd (fun j => if j ∈ S then u j else v j) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    refine orderedProd_eq_zero _ i ?_
    simp [hiS, v]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
  dsimp only [ncW]
  congr 1
  ext j
  by_cases hji : j = i
  · subst hji
    simp [hiS, u, ncPieceFactor, φ]
  · by_cases hjS : j ∈ S
    · simp [hji, hjS, u, ncPieceFactor, φ]
    · simp [hji, hjS, v, ncPieceFactor, φ]

/-- Convergence of the multiscale expansion to `ncDeltaTerm V P x n`. -/
private lemma tendsto_ncDeltaTerm_expansion (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) {x : Fin k → VNAElem V.M}
    (hx : ∀ j, InNCLogDini V (x j)) (n : ℤ) :
    Tendsto (fun M : ℕ => ∑ L ∈ Finset.range M, ∑ p ∈ validPairs k, ncW V P x L n p)
      atTop (𝓝 (ncDeltaTerm V P x n)) := by
  let ProdAt : ℕ → VNAElem V.M := fun m =>
    orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (ncApproxAt V (x j) m))
  have htele : ∀ M : ℕ,
      (∑ L ∈ Finset.range M, ∑ p ∈ validPairs k, ncW V P x L n p) = ProdAt M - ProdAt 0 := by
    intro M
    calc (∑ L ∈ Finset.range M, ∑ p ∈ validPairs k, ncW V P x L n p)
        = ∑ L ∈ Finset.range M, (ProdAt (L + 1) - ProdAt L) :=
            Finset.sum_congr rfl fun L _ => (ncApproxProd_step_eq V P x L n).symm
      _ = ProdAt M - ProdAt 0 := Finset.sum_range_sub ProdAt M
  simp_rw [htele]
  have hfactor_tendsto : ∀ j : Fin k,
      Tendsto (fun M : ℕ => iterStarAlgEquiv V.α (evalInt (P j) n) (ncApproxAt V (x j) M))
        atTop (𝓝 (iterStarAlgEquiv V.α (evalInt (P j) n) (x j))) := by
    intro j
    suffices h1 : Tendsto (fun M : ℕ => ncApproxAt V (x j) M) atTop (𝓝 (x j)) from
      ((starAlgEquiv_vna_continuous (iterStarAlgEquiv V.α (evalInt (P j) n))).tendsto _).comp h1
    rw [← tendsto_add_atTop_iff_nat 1]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hw_tendsto : Tendsto (fun L : ℕ => ncSymModulus V (x j) (2 ^ L)) atTop (𝓝 0) := by
      have hsum_mod : Summable (fun L : ℕ => ncSymModulus V (x j) (2 ^ L)) := by
        refine Summable.of_nonneg_of_le (fun L => ncSymModulus_nonneg V (x j) _) (fun L => ?_) (hx j)
        have h1L : (1 : ℝ) ≤ (L : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          linarith
        simpa using mul_le_mul_of_nonneg_right h1L (ncSymModulus_nonneg V (x j) _)
      exact hsum_mod.tendsto_atTop_zero
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hw_tendsto
    rw [norm_sub_rev]
    exact (lemma_3_1_nc V (x j) L).2.2.2.2
  have hprod_tendsto : Tendsto ProdAt atTop
      (𝓝 (orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (x j)))) :=
    (continuous_orderedProd.tendsto _).comp (tendsto_pi_nhds.mpr hfactor_tendsto)
  simpa [ncDeltaTerm, ProdAt, ncApproxAt] using hprod_tendsto.sub tendsto_const_nhds

/-- Filtration membership, conditional expectation vanishing, and operator-norm bounds for
`ncPieceFactor` and `ncW` under normalization `ncLogDiniNorm V (x j) ≤ 1`. -/
private lemma ncPieceFactor_props (V : FilteredFiniteVNA H) {k : ℕ}
    (x : Fin k → VNAElem V.M) (L : ℕ) {p : Fin k × Finset (Fin k)}
    (hp : p ∈ validPairs k) :
    p.2.Nonempty ∧
      (∀ j ∈ p.2, (ncPieceFactor V x L p j : H →L[ℂ] H) ∈ V.filt (2 ^ L : ℤ) ∧
        V.E_filt (-(2 ^ L : ℤ)) (ncPieceFactor V x L p j) = 0) ∧
      (∀ j ∉ p.2, (ncPieceFactor V x L p j : H →L[ℂ] H) ∈ V.tail) := by
  have hip : p.1 ∈ p.2 := (Finset.mem_filter.mp hp).2
  refine ⟨⟨p.1, hip⟩, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = p.1
    · subst hji
      simp only [ncPieceFactor, ↓reduceIte]
      have h31 := (lemma_3_1_nc V (x p.1) L).2.1
      exact ⟨h31.2.1, h31.2.2.2⟩
    · simp only [ncPieceFactor, hji, ↓reduceIte, hj, ncAuxFactor]
      split_ifs with hlt
      · cases L with
        | zero =>
            exact ⟨(V.filt 1).zero_mem, map_zero _⟩
        | succ M =>
            have h31M := (lemma_3_1_nc V (x j) M).2.1
            have hpow : (2 ^ M : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by
              exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_succ M)
            have hmem : (ncShellRing V (x j) M : H →L[ℂ] H) ∈ V.filt (2 ^ (M + 1) : ℤ) :=
              V.filt_mono hpow h31M.1
            have hneg : -(2 ^ (M + 1) : ℤ) ≤ -(2 ^ M : ℤ) := neg_le_neg hpow
            have htow := isTauCondExp_tower (V.isCondExp_filt (-(2 ^ (M + 1) : ℤ)))
              (V.isCondExp_filt (-(2 ^ M : ℤ))) (V.filt_mono hneg) (ncShellRing V (x j) M)
            rw [← htow, h31M.2.2.1, map_zero]
            exact ⟨hmem, rfl⟩
      · have h31 := (lemma_3_1_nc V (x j) L).2.1
        exact ⟨h31.1, h31.2.2.1⟩
  · intro j hj
    have hji : j ≠ p.1 := fun h => hj (h ▸ hip)
    simp only [ncPieceFactor, hji, ↓reduceIte, hj]
    exact V.isCondExp_tail.mem_sub (x j)

private lemma ncLogDiniNorm_ge_norm (V : FilteredFiniteVNA H)
    {y : VNAElem V.M} : ‖y‖ ≤ ncLogDiniNorm V y := by
  unfold ncLogDiniNorm
  have hnn : 0 ≤ ∑' L : ℕ, ((L : ℝ) + 1) * ncSymModulus V y (2 ^ L) :=
    tsum_nonneg fun L => mul_nonneg (by positivity) (ncSymModulus_nonneg V y _)
  linarith

private lemma ncW_norm_le (V : FilteredFiniteVNA H) {k : ℕ}
    (P : Fin k → Polynomial ℚ) {x : Fin k → VNAElem V.M}
    (hx_norm : ∀ j, ncLogDiniNorm V (x j) ≤ 1)
    (L : ℕ) (n : ℤ) {p : Fin k × Finset (Fin k)} (_hp : p ∈ validPairs k) :
    ‖ncW V P x L n p‖ ≤ (2 : ℝ) ^ (k - 1) * ncBeta V x L := by
  have hx1 : ∀ j : Fin k, ‖x j‖ ≤ 1 := fun j => (ncLogDiniNorm_ge_norm V).trans (hx_norm j)
  have hstep1 : ‖ncW V P x L n p‖ ≤
      ∏ j : Fin k, ‖iterStarAlgEquiv V.α (evalInt (P j) n) (ncPieceFactor V x L p j)‖ :=
    orderedProd_norm_le _
  have hiso : ∀ j : Fin k,
      ‖iterStarAlgEquiv V.α (evalInt (P j) n) (ncPieceFactor V x L p j)‖ =
        ‖ncPieceFactor V x L p j‖ := fun j =>
    starAlgEquiv_vna_norm _ _
  simp_rw [hiso] at hstep1
  have hslot_i : ‖ncPieceFactor V x L p p.1‖ ≤ ncBeta V x L := by
    simp only [ncPieceFactor, ↓reduceIte]
    cases L with
    | zero =>
        have h0 := (lemma_3_1_nc V (x p.1) 0).2.2.1 rfl
        have h1 := hx1 p.1
        simp only [ncBeta]
        linarith
    | succ M =>
        have hM := (lemma_3_1_nc V (x p.1) (M + 1)).2.2.2.1 M rfl
        have hle_sum : ncSymModulus V (x p.1) (2 ^ M) ≤
            ∑ j : Fin k, ncSymModulus V (x j) (2 ^ M) :=
          Finset.single_le_sum (fun j _ => ncSymModulus_nonneg V (x j) _) (Finset.mem_univ p.1)
        simp only [ncBeta]
        linarith
  have hslot_other : ∀ j : Fin k, j ≠ p.1 → ‖ncPieceFactor V x L p j‖ ≤ 2 := by
    intro j hji
    simp only [ncPieceFactor, hji, ↓reduceIte]
    split_ifs with hjS
    · simp only [ncAuxFactor]
      split_ifs with hlt
      · cases L with
        | zero => simp
        | succ M =>
            have h1 := (lemma_3_1_nc V (x j) M).1.2
            linarith [hx1 j]
      · have h1 := (lemma_3_1_nc V (x j) L).1.2
        linarith [hx1 j]
    · calc ‖V.E_tail (x j)‖ ≤ ‖x j‖ := V.isCondExp_tail.norm_le (x j)
        _ ≤ 1 := hx1 j
        _ ≤ 2 := by norm_num
  have hprod_split : (∏ j : Fin k, ‖ncPieceFactor V x L p j‖) =
      ‖ncPieceFactor V x L p p.1‖ *
        ∏ j ∈ (Finset.univ : Finset (Fin k)).erase p.1, ‖ncPieceFactor V x L p j‖ :=
    (Finset.mul_prod_erase Finset.univ (fun j => ‖ncPieceFactor V x L p j‖)
      (Finset.mem_univ p.1)).symm
  have herase_le : (∏ j ∈ (Finset.univ : Finset (Fin k)).erase p.1, ‖ncPieceFactor V x L p j‖) ≤
      (2 : ℝ) ^ (k - 1) := by
    calc (∏ j ∈ (Finset.univ : Finset (Fin k)).erase p.1, ‖ncPieceFactor V x L p j‖)
        ≤ ∏ _ ∈ (Finset.univ : Finset (Fin k)).erase p.1, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
            (fun j hj => hslot_other j (Finset.ne_of_mem_erase hj))
      _ = (2 : ℝ) ^ ((Finset.univ : Finset (Fin k)).erase p.1).card := by simp
      _ = (2 : ℝ) ^ (k - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_fin]
  calc ‖ncW V P x L n p‖
      ≤ ‖ncPieceFactor V x L p p.1‖ *
          ∏ j ∈ (Finset.univ : Finset (Fin k)).erase p.1, ‖ncPieceFactor V x L p j‖ := by
          rw [← hprod_split]
          exact hstep1
    _ ≤ ncBeta V x L * (2 : ℝ) ^ (k - 1) :=
          mul_le_mul hslot_i herase_le
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (ncBeta_nonneg V x L)
    _ = (2 : ℝ) ^ (k - 1) * ncBeta V x L := mul_comm _ _

/-! ### 3. Far-Range Dyadic Block Concentration (`q_{d,L,r}`) -/

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

/-- Embed a 1D polynomial `Q : Polynomial ℝ` of degree `≤ d` into `MvPolynomial (Fin 1) ℝ`
with `totalDegree ≤ d` and identical evaluation on `ℝ`. -/
private def polyToMv1 (d : ℕ) (Q : Polynomial ℝ) : MvPolynomial (Fin 1) ℝ :=
  ∑ m ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 m) (Q.coeff m)

private lemma polyToMv1_totalDegree_le (d : ℕ) (Q : Polynomial ℝ) :
    (polyToMv1 d Q).totalDegree ≤ d := by
  unfold polyToMv1
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp [hmd]

private lemma polyToMv1_eval (d : ℕ) {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ d) (t : ℝ) :
    MvPolynomial.eval (fun _ : Fin 1 => t) (polyToMv1 d Q) = Q.eval t := by
  unfold polyToMv1
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ) t]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [MvPolynomial.eval_monomial]

/-- Partition a sum over `Finset.Icc N0 R` (`N0 ≤ R`) into `D` residue classes mod `D > 0`. -/
private lemma sum_Icc_eq_sum_residue {A : Type*} [AddCommMonoid A]
    (N0 R D : ℕ) (hNR : N0 ≤ R) (hD : 0 < D) (f : ℕ → A) :
    ∑ n ∈ Finset.Icc N0 R, f n =
      ∑ b ∈ Finset.range D,
        if N0 + b ≤ R then
          ∑ m ∈ Finset.range ((R - (N0 + b)) / D + 1), f (N0 + b + m * D)
        else 0 := by
  have hIcc : Finset.Icc N0 R = Finset.Ico N0 (R + 1) := rfl
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hlen : R + 1 - N0 = R - N0 + 1 := by omega
  rw [hlen]
  set T : Finset ℕ := Finset.range (R - N0 + 1)
  have hmaps : ∀ t ∈ T, t % D ∈ Finset.range D := fun t _ =>
    Finset.mem_range.mpr (Nat.mod_lt t hD)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbD : b < D := Finset.mem_range.mp hb
  split_ifs with hNb
  · let M : ℕ := (R - (N0 + b)) / D
    symm
    refine Finset.sum_bij (fun m _ => b + m * D) ?_ ?_ ?_ ?_
    · intro m hm
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmul : m * D ≤ R - (N0 + b) :=
        (Nat.mul_le_mul_right D hmM).trans (Nat.div_mul_le_self _ D)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbD]
    · intro m₁ _ m₂ _ heq
      have h1 : m₁ * D = m₂ * D := by omega
      exact Nat.eq_of_mul_eq_mul_right hD h1
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, htmod⟩
      have ht_le : t ≤ R - N0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp htT)
      refine ⟨t / D, ?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        have hdecomp : b + (t / D) * D = t := by
          have h := Nat.mod_add_div t D
          rw [htmod, mul_comm D (t / D)] at h
          exact h
        have hmul : (t / D) * D ≤ R - (N0 + b) := by omega
        exact (Nat.le_div_iff_mul_le hD).mpr hmul
      · have h := Nat.mod_add_div t D
        rw [htmod, mul_comm D (t / D)] at h
        exact h
    · intro m _
      rw [← add_assoc]
  · refine Finset.sum_eq_zero fun t ht => ?_
    exfalso
    rcases Finset.mem_filter.mp ht with ⟨htT, htmod⟩
    have ht_le : t ≤ R - N0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp htT)
    have hmod_le : t % D ≤ t := Nat.mod_le t D
    omega

/-- Dyadic decay factor `γ_{L,r} := (1/2)^{(r - L)/4}` using integer division (avoids `Real.rpow`). -/
private def ncGamma (L r : ℕ) : ℝ :=
  ((1 / 2 : ℝ)) ^ ((r - L) / 4)

private lemma ncGamma_pos (L r : ℕ) : 0 < ncGamma L r := by
  unfold ncGamma
  positivity

private lemma ncGamma_le_one (L r : ℕ) : ncGamma L r ≤ 1 := by
  unfold ncGamma
  exact pow_le_one₀ (by positivity) (by norm_num)

/-- Single residue-class NC Azuma concentration bound via `lemma_3_2_peel_nc` and `lemma_2_3_c`. -/
private lemma peel_azuma_residue (V : FilteredFiniteVNA H) {k : ℕ}
    {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    {K : ℤ → ℂ} (hK1 : IsSizeOneKernel K 1)
    {x : Fin k → VNAElem V.M} (hx_norm : ∀ j, ncLogDiniNorm V (x j) ≤ 1)
    {L r : ℕ} (hrL_quad : 2 * L + 2 ≤ r) (hNL1 : n0 ≤ 2 ^ r)
    (hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ ((2 ^ r : ℕ) : ℝ))
    (hbeta_pos : 0 < ncBeta V x L)
    {p_pair : Fin k × Finset (Fin k)} (hp_pair : p_pair ∈ validPairs k)
    (Q' : MvPolynomial (Fin 1) ℝ)
    {R : ℕ} (_hR_lo : 2 ^ r ≤ R) (hR_hi : R < 2 ^ (r + 1))
    (b : ℕ) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let η : ℝ := ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L
    let S_res : VNAElem V.M :=
      if 2 ^ r + b ≤ R then
        ∑ m ∈ Finset.range ((R - (2 ^ r + b)) / DL + 1),
          (K ((2 ^ r + b + m * DL : ℕ) : ℤ) *
            ePhase (MvPolynomial.eval (fun _ : Fin 1 => ((2 ^ r + b + m * DL : ℕ) : ℝ)) Q')) •
            ncW V P x L ((2 ^ r + b + m * DL : ℕ) : ℤ) p_pair
      else 0
    ∃ p : VNAElem V.M, IsStarProjection p ∧
      (V.τ (1 - p)).re ≤ 4 * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256) ∧
      ‖S_res * p‖ ≤ η / (4 * (DL : ℝ)) ∧
      ‖p * S_res‖ ≤ η / (4 * (DL : ℝ)) := by
  intro DL η S_res
  have hDL_pos : 0 < (DL : ℝ) := by positivity
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact mul_pos (mul_pos (ncGamma_pos L r) (by positivity)) hbeta_pos
  have hlam_pos : 0 < η / (4 * (DL : ℝ)) := div_pos hη_pos (by positivity)
  by_cases hRb : 2 ^ r + b ≤ R
  · let M : ℕ := (R - (2 ^ r + b)) / DL
    let J : ℕ := M + 1
    let nm : ℕ → ℤ := fun m => ((2 ^ r + b + m * DL : ℕ) : ℤ)
    let Z : ℕ → VNAElem V.M := fun m =>
      (K (nm m) * ePhase (MvPolynomial.eval (fun _ : Fin 1 => (nm m : ℝ)) Q')) •
        ncW V P x L (nm m) p_pair
    have hS_eq : S_res = ∑ m ∈ Finset.range J, Z m := by
      simp [S_res, hRb, J, M, Z, nm]
    obtain ⟨hS_ne, hy_in, hy_out⟩ := ncPieceFactor_props V x L hp_pair
    let kmax : Fin k := (p_pair.2.image σ.symm).max' (hS_ne.image σ.symm)
    let jstar : Fin k := σ kmax
    have hjstar : jstar ∈ p_pair.2 := by
      have hk_mem : kmax ∈ p_pair.2.image σ.symm := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hk_mem with ⟨j, hjS, hjeq⟩
      have h1 : σ kmax = j := by rw [← hjeq, Equiv.apply_symm_apply]
      simpa [jstar, h1] using hjS
    have hjmax : ∀ j ∈ p_pair.2, σ.symm j ≤ σ.symm jstar := by
      intro j hjS
      have h1 : σ.symm jstar = kmax := Equiv.symm_apply_apply σ kmax
      rw [h1]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem σ.symm hjS)
    have hpeel := lemma_3_2_peel_nc V n0 c0 σ hc0 hmono hsep L (2 ^ r) hNL1 hNL2
      p_pair.2 hS_ne jstar hjstar hjmax (ncPieceFactor V x L p_pair) hy_in hy_out b
    rcases hpeel with ⟨hY_prop, hinc_filt, hdec_filt⟩
    have hZ_prop : ∀ m : ℕ,
        (Z m : H →L[ℂ] H) ∈ V.filt (evalInt (P jstar) (nm m) + (2 ^ L : ℤ)) ∧
        V.E_filt (evalInt (P jstar) (nm m) - (2 ^ L : ℤ)) (Z m) = 0 := by
      intro m
      obtain ⟨hYm_mem, hYm_zero⟩ := hY_prop m
      refine ⟨(V.filt _).smul_mem hYm_mem _, ?_⟩
      dsimp only [Z]
      rw [map_smul]
      exact (congrArg ((K (nm m) * ePhase (MvPolynomial.eval (fun _ : Fin 1 => (nm m : ℝ)) Q')) • ·)
        hYm_zero).trans (smul_zero _)
    let c_val : ℝ := ((2 : ℝ) ^ (k - 1) * ncBeta V x L) / ((2 ^ r : ℕ) : ℝ)
    have hc_pos : 0 < c_val := div_pos (mul_pos (by positivity) hbeta_pos) (by positivity)
    have hZ_norm : ∀ m : ℕ, ‖Z m‖ ≤ c_val := by
      intro m
      have hnm_pos : (2 ^ r : ℕ) ≤ 2 ^ r + b + m * DL := by omega
      have hnm_ne : nm m ≠ 0 := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        dsimp only [nm]
        omega
      have hK_bd : ‖K (nm m)‖ ≤ 1 / ((2 ^ r : ℕ) : ℝ) := by
        have h1 := hK1.2 (nm m) hnm_ne
        have h2 : ((2 ^ r : ℕ) : ℝ) ≤ |(nm m : ℝ)| := by
          have h3 : ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ r + b + m * DL : ℕ) : ℝ) := by
            exact_mod_cast hnm_pos
          have h4 : (nm m : ℝ) = ((2 ^ r + b + m * DL : ℕ) : ℝ) := by
            dsimp only [nm]
            norm_cast
          rw [h4, abs_of_nonneg (by positivity)]
          exact h3
        exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
      calc ‖Z m‖
          = (‖K (nm m)‖ * ‖ePhase (MvPolynomial.eval (fun _ : Fin 1 => (nm m : ℝ)) Q')‖) *
              ‖ncW V P x L (nm m) p_pair‖ := by
              dsimp only [Z]
              rw [norm_smul_vna, norm_mul]
        _ = ‖K (nm m)‖ * ‖ncW V P x L (nm m) p_pair‖ := by rw [norm_ePhase, mul_one]
        _ ≤ (1 / ((2 ^ r : ℕ) : ℝ)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
              mul_le_mul hK_bd (ncW_norm_le V P hx_norm L (nm m) hp_pair)
                (norm_nonneg _) (by positivity)
        _ = c_val := by ring
    have hazuma_raw : ∃ p : VNAElem V.M, IsStarProjection p ∧
        (V.τ (1 - p)).re ≤
          4 * Real.exp (-((η / (4 * (DL : ℝ))) ^ 2) / (2 * ((J : ℝ) * c_val ^ 2))) ∧
        ‖S_res * p‖ ≤ η / (4 * (DL : ℝ)) ∧
        ‖p * S_res‖ ≤ η / (4 * (DL : ℝ)) := by
      have hσ_eq : (∑ _ : Fin J, c_val ^ 2) = (J : ℝ) * c_val ^ 2 := by simp
      have hσ_pos : 0 < ∑ _ : Fin J, c_val ^ 2 := by
        rw [hσ_eq]
        have hJpos : (0 : ℝ) < (J : ℝ) := by
          dsimp only [J]
          positivity
        positivity
      rcases hmono jstar with hinc | hdec
      · let idx : Fin (J + 1) → ℤ := fun t =>
          if t.1 < J then evalInt (P jstar) (nm t.1) - (2 ^ L : ℤ)
          else evalInt (P jstar) (nm M) + (2 ^ L : ℤ)
        let N_sub : Fin (J + 1) → VonNeumannAlgebra H := fun t => V.filt (idx t)
        let E_sub : Fin (J + 1) → (VNAElem V.M →L[ℂ] VNAElem V.M) := fun t => V.E_filt (idx t)
        have hstep_le : ∀ j : Fin J,
            V.filt (evalInt (P jstar) (nm j.1) + (2 ^ L : ℤ)) ≤ N_sub j.succ := by
          intro j
          dsimp only [N_sub, idx, Fin.val_succ]
          split_ifs with hlt
          · exact hinc_filt hinc (j.1 + 1) (by omega)
          · have hjM : j.1 = M := by omega
            rw [hjM]
        have hN_mono : Monotone N_sub := by
          rw [Fin.monotone_iff_le_succ]
          intro j
          have h1 : N_sub j.castSucc = V.filt (evalInt (P jstar) (nm j.1) - (2 ^ L : ℤ)) := by
            simp [N_sub, idx, j.2]
          rw [h1]
          exact (V.filt_mono (by linarith [show (0 : ℤ) ≤ (2 ^ L : ℤ) by positivity])).trans
            (hstep_le j)
        let d_seq : Fin J → VNAElem V.M := fun j => Z j.1
        have hd_mem : ∀ j : Fin J, (d_seq j : H →L[ℂ] H) ∈ N_sub j.succ := fun j =>
          hstep_le j (hZ_prop j.1).1
        have hd_zero : ∀ j : Fin J, E_sub j.castSucc (d_seq j) = 0 := by
          intro j
          simp only [E_sub, idx, Fin.val_castSucc, j.2, ↓reduceIte, d_seq]
          exact (hZ_prop j.1).2
        obtain ⟨p, hp, htau, hnr, hnl⟩ := lemma_2_3_c V.toFiniteVNA N_sub
          (fun t => V.filt_le (idx t)) hN_mono E_sub (fun t => V.isCondExp_filt (idx t))
          d_seq (fun _ => c_val) hd_mem hd_zero (fun _ => le_of_lt hc_pos)
          (fun j => hZ_norm j.1) hσ_pos hlam_pos
        have hsum_d : (∑ j : Fin J, d_seq j) = S_res := by
          rw [hS_eq]
          exact Fin.sum_univ_eq_sum_range Z J
        rw [hσ_eq] at htau
        rw [hsum_d] at hnr hnl
        exact ⟨p, hp, htau, hnr, hnl⟩
      · let idx : Fin (J + 1) → ℤ := fun t =>
          if t.1 < J then evalInt (P jstar) (nm (M - t.1)) - (2 ^ L : ℤ)
          else evalInt (P jstar) (nm 0) + (2 ^ L : ℤ)
        let N_sub : Fin (J + 1) → VonNeumannAlgebra H := fun t => V.filt (idx t)
        let E_sub : Fin (J + 1) → (VNAElem V.M →L[ℂ] VNAElem V.M) := fun t => V.E_filt (idx t)
        have hstep_le : ∀ j : Fin J,
            V.filt (evalInt (P jstar) (nm (M - j.1)) + (2 ^ L : ℤ)) ≤ N_sub j.succ := by
          intro j
          dsimp only [N_sub, idx, Fin.val_succ]
          split_ifs with hlt
          · have hq1 : 1 ≤ j.1 + 1 := by omega
            have hqM : j.1 + 1 ≤ M := by omega
            have hsub_eq : M - (j.1 + 1 - 1) = M - j.1 := by omega
            have h2 := hdec_filt hdec M (j.1 + 1) hq1 hqM
            rw [hsub_eq] at h2
            exact h2
          · have hjM : M - j.1 = 0 := by omega
            rw [hjM]
        have hN_mono : Monotone N_sub := by
          rw [Fin.monotone_iff_le_succ]
          intro j
          have h1 : N_sub j.castSucc =
              V.filt (evalInt (P jstar) (nm (M - j.1)) - (2 ^ L : ℤ)) := by
            simp [N_sub, idx, j.2]
          rw [h1]
          exact (V.filt_mono (by linarith [show (0 : ℤ) ≤ (2 ^ L : ℤ) by positivity])).trans
            (hstep_le j)
        let d_seq : Fin J → VNAElem V.M := fun j => Z (M - j.1)
        have hd_mem : ∀ j : Fin J, (d_seq j : H →L[ℂ] H) ∈ N_sub j.succ := fun j =>
          hstep_le j (hZ_prop (M - j.1)).1
        have hd_zero : ∀ j : Fin J, E_sub j.castSucc (d_seq j) = 0 := by
          intro j
          simp only [E_sub, idx, Fin.val_castSucc, j.2, ↓reduceIte, d_seq]
          exact (hZ_prop (M - j.1)).2
        obtain ⟨p, hp, htau, hnr, hnl⟩ := lemma_2_3_c V.toFiniteVNA N_sub
          (fun t => V.filt_le (idx t)) hN_mono E_sub (fun t => V.isCondExp_filt (idx t))
          d_seq (fun _ => c_val) hd_mem hd_zero (fun _ => le_of_lt hc_pos)
          (fun j => hZ_norm (M - j.1)) hσ_pos hlam_pos
        have hsum_d : (∑ j : Fin J, d_seq j) = S_res := by
          rw [hS_eq]
          calc ∑ j : Fin J, Z (M - j.1)
              = ∑ j : Fin J, Z (Fin.revPerm j).1 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hrev : (Fin.revPerm j).1 = M - j.1 := by
                    change (j.rev).1 = M - j.1
                    rw [Fin.val_rev]
                    dsimp only [J]
                    omega
                  rw [hrev]
            _ = ∑ j : Fin J, Z j.1 := Equiv.sum_comp Fin.revPerm (fun j : Fin J => Z j.1)
            _ = ∑ m ∈ Finset.range J, Z m := Fin.sum_univ_eq_sum_range Z J
        rw [hσ_eq] at htau
        rw [hsum_d] at hnr hnl
        exact ⟨p, hp, htau, hnr, hnl⟩
    obtain ⟨p, hp, htau, hnr, hnl⟩ := hazuma_raw
    refine ⟨p, hp, htau.trans ?_, hnr, hnl⟩
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hJ_lt : (J : ℝ) ≤ 2 * ((2 ^ r : ℕ) : ℝ) / (DL : ℝ) := by
      have hMD : M * DL < 2 ^ r := by
        have h1 : M * DL ≤ R - (2 ^ r + b) := Nat.div_mul_le_self _ DL
        have h2 : R - (2 ^ r + b) < 2 ^ r := by omega
        omega
      have hM_lt : (M : ℝ) < ((2 ^ r : ℕ) : ℝ) / (DL : ℝ) := by
        rw [lt_div_iff₀ hDL_pos]
        exact_mod_cast hMD
      have hDL_lt : DL < 2 ^ r := by
        have h1 : DL < 2 ^ (L + 2) := by
          dsimp only [DL]
          have : 1 < 2 ^ (L + 1) := Nat.one_lt_two_pow (by omega)
          have h2 : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
          omega
        have h2 : 2 ^ (L + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h1_lt : (1 : ℝ) < ((2 ^ r : ℕ) : ℝ) / (DL : ℝ) := by
        rw [lt_div_iff₀ hDL_pos, one_mul]
        exact_mod_cast hDL_lt
      have hJM : (J : ℝ) = (M : ℝ) + 1 := by simp [J]
      rw [mul_div_assoc]
      linarith
    set B_norm : ℝ := (2 : ℝ) ^ (k - 1) * ncBeta V x L
    have hB_pos : 0 < B_norm := mul_pos (by positivity) hbeta_pos
    have hdenom_le : 2 * ((J : ℝ) * c_val ^ 2) ≤
        4 * B_norm ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL : ℝ)) := by
      calc 2 * ((J : ℝ) * c_val ^ 2)
          ≤ 2 * ((2 * ((2 ^ r : ℕ) : ℝ) / (DL : ℝ)) * (B_norm / ((2 ^ r : ℕ) : ℝ)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ zero_le_two
              exact mul_le_mul_of_nonneg_right hJ_lt (sq_nonneg _)
        _ = 4 * B_norm ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL : ℝ)) := by
              have hr_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hr_ne, ne_of_gt hDL_pos]
              ring
    have hdenom_pos : 0 < 2 * ((J : ℝ) * c_val ^ 2) := by
      have : (0 : ℝ) < (J : ℝ) := by dsimp only [J]; positivity
      positivity
    have hratio_ge : ((2 : ℝ) ^ (r / 4)) / 256 ≤
        ((η / (4 * (DL : ℝ))) ^ 2) / (2 * ((J : ℝ) * c_val ^ 2)) := by
      have hstep1 : ((η / (4 * (DL : ℝ))) ^ 2) / (4 * B_norm ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL : ℝ))) ≤
          ((η / (4 * (DL : ℝ))) ^ 2) / (2 * ((J : ℝ) * c_val ^ 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hdenom_le
      refine le_trans ?_ hstep1
      have hsimp : ((η / (4 * (DL : ℝ))) ^ 2) / (4 * B_norm ^ 2 / (((2 ^ r : ℕ) : ℝ) * (DL : ℝ))) =
          (ncGamma L r) ^ 2 * ((2 ^ r : ℕ) : ℝ) / (64 * (DL : ℝ)) := by
        dsimp only [η]
        have hr_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [ne_of_gt hB_pos, ne_of_gt hDL_pos, hr_ne]
        ring
      rw [hsimp]
      have hDL_ub : (DL : ℝ) ≤ 4 * (2 : ℝ) ^ L := by
        have hnat : DL ≤ 4 * 2 ^ L := by
          dsimp only [DL]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          ring_nf
          omega
        exact_mod_cast hnat
      let s : ℕ := (r - L) / 4
      let t : ℕ := r - L - 2 * s
      have h_st_sum : L + 2 * s + t = r := by omega
      have h_t_ge : r / 4 ≤ t := by omega
      have hgamma_pow : (ncGamma L r) ^ 2 * ((2 ^ r : ℕ) : ℝ) =
          (2 : ℝ) ^ L * (2 : ℝ) ^ t := by
        unfold ncGamma
        change (((1 / 2 : ℝ) ^ s) ^ 2) * ((2 ^ r : ℕ) : ℝ) = _
        have hs2 : ((1 / 2 : ℝ) ^ s) ^ 2 = (1 / 2 : ℝ) ^ (2 * s) := by
          rw [← pow_mul, mul_comm s 2]
        rw [hs2, Nat.cast_pow, Nat.cast_ofNat, ← h_st_sum, pow_add, pow_add]
        have hcancel : ((1 / 2 : ℝ) ^ (2 * s)) * ((2 : ℝ) ^ (2 * s)) = 1 := by
          rw [← mul_pow]
          norm_num
        calc ((1 / 2 : ℝ) ^ (2 * s)) * ((2 : ℝ) ^ L * (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ t)
            = ((2 : ℝ) ^ L * (2 : ℝ) ^ t) * (((1 / 2 : ℝ) ^ (2 * s)) * ((2 : ℝ) ^ (2 * s))) := by
                ring
          _ = (2 : ℝ) ^ L * (2 : ℝ) ^ t := by rw [hcancel, mul_one]
      rw [hgamma_pow]
      have hpow_mono : (2 : ℝ) ^ (r / 4) ≤ (2 : ℝ) ^ t :=
        pow_le_pow_right₀ (by norm_num) h_t_ge
      calc ((2 : ℝ) ^ (r / 4)) / 256
          ≤ ((2 : ℝ) ^ t) / 256 := by linarith
        _ = ((2 : ℝ) ^ L * (2 : ℝ) ^ t) / (64 * (4 * (2 : ℝ) ^ L)) := by
              have h2L_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
              field_simp [h2L_ne]
              ring
        _ ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ t) / (64 * (DL : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [neg_div, neg_div]
    linarith
  · refine ⟨1, isStarProjection_one_vna V.M, ?_, ?_, ?_⟩
    · simp only [sub_self, map_zero, Complex.zero_re]
      positivity
    · simp [S_res, hRb, le_of_lt hlam_pos]
    · simp [S_res, hRb, le_of_lt hlam_pos]

/-- Explicit `(k, d, r)`-dependent trace bound for a single dyadic block `q_{d,L,r}` (independent of `L`). -/
private def blockTraceBound (k d r : ℕ) : ℝ :=
  4 * (((k * 2 ^ k : ℕ) : ℝ) * ((129 * (d + 1)) ^ (d + 1) : ℝ) *
    (((2 : ℝ) ^ ((d + 1) ^ 2 + 2)) ^ (r + 1))) *
    Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)

private lemma blockTraceBound_nonneg (k d r : ℕ) : 0 ≤ blockTraceBound k d r := by
  unfold blockTraceBound
  positivity

/-- Full dyadic block projection `q_{d,L,r}` controlling ALL `p_pair ∈ validPairs k`,
ALL `deg Q ≤ d`, and ALL subintervals `[R1, R2] ⊆ [2^r, 2^{r+1} - 1]` simultaneously. -/
private lemma dyadic_block_proj (V : FilteredFiniteVNA H) {k : ℕ}
    {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    {K : ℤ → ℂ} (hK1 : IsSizeOneKernel K 1)
    {x : Fin k → VNAElem V.M} (hx_norm : ∀ j, ncLogDiniNorm V (x j) ≤ 1)
    (d L r : ℕ) (hrL_quad : 2 * L + 2 ≤ r) (hNL1 : n0 ≤ 2 ^ r)
    (hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ ((2 ^ r : ℕ) : ℝ)) :
    let η : ℝ := ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L
    ∃ q : VNAElem V.M, IsStarProjection q ∧
      (V.τ (1 - q)).re ≤ blockTraceBound k d r ∧
      ∀ p_pair ∈ validPairs k, ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 < 2 ^ (r + 1) →
          ‖(∑ n ∈ Finset.Icc R1 R2,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) * q‖ ≤ η ∧
          ‖q * (∑ n ∈ Finset.Icc R1 R2,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair)‖ ≤ η := by
  intro η
  by_cases hbeta0 : ncBeta V x L = 0
  · refine ⟨1, isStarProjection_one_vna V.M, ?_, ?_⟩
    · simp only [sub_self, map_zero, Complex.zero_re]
      exact blockTraceBound_nonneg k d r
    · intro p_pair hp_pair Q _ R1 R2 _ _ _
      have hη0 : η = 0 := by simp [η, hbeta0]
      have hW0 : ∀ n : ℤ, ncW V P x L n p_pair = 0 := by
        intro n
        have hle := ncW_norm_le V P hx_norm L n hp_pair
        rw [hbeta0, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
      simp [hW0, hη0]
  · have hbeta_pos : 0 < ncBeta V x L :=
      lt_of_le_of_ne (ncBeta_nonneg V x L) (Ne.symm hbeta0)
    let DL : ℕ := 2 ^ (L + 1) + 1
    have hDL_pos : 0 < DL := by positivity
    let δ_r : ℝ := (1 / 8 : ℝ) * ncGamma L r
    have hδ0 : 0 < δ_r := mul_pos (by norm_num) (ncGamma_pos L r)
    have hδ1 : δ_r < 1 := by
      have h1 := ncGamma_le_one L r
      dsimp only [δ_r]
      linarith
    obtain ⟨𝒩, _, h𝒩_card, h𝒩_net⟩ :=
      lemma_2_2_b (d := 1) (p := d) (R := 2 ^ (r + 1)) (by omega) (Nat.one_le_two_pow) hδ0 hδ1
    let R_set : Finset ℕ := Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1)
    let B_set : Finset ℕ := Finset.range DL
    let Idx : Finset ((Fin k × Finset (Fin k)) × MvPolynomial (Fin 1) ℝ × ℕ × ℕ) :=
      (validPairs k).product (𝒩.product (R_set.product B_set))
    have hex_p : ∀ idx : (Fin k × Finset (Fin k)) × MvPolynomial (Fin 1) ℝ × ℕ × ℕ,
        ∃ p : VNAElem V.M, IsStarProjection p ∧
          (V.τ (1 - p)).re ≤ 4 * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256) ∧
          (idx ∈ Idx →
            let p_pair := idx.1
            let Q' := idx.2.1
            let R := idx.2.2.1
            let b := idx.2.2.2
            let S_res : VNAElem V.M :=
              if 2 ^ r + b ≤ R then
                ∑ m ∈ Finset.range ((R - (2 ^ r + b)) / DL + 1),
                  (K ((2 ^ r + b + m * DL : ℕ) : ℤ) *
                    ePhase (MvPolynomial.eval (fun _ : Fin 1 => ((2 ^ r + b + m * DL : ℕ) : ℝ)) Q')) •
                    ncW V P x L ((2 ^ r + b + m * DL : ℕ) : ℤ) p_pair
              else 0
            ‖S_res * p‖ ≤ η / (4 * (DL : ℝ)) ∧ ‖p * S_res‖ ≤ η / (4 * (DL : ℝ))) := by
      intro idx
      by_cases hmem : idx ∈ Idx
      · rcases Finset.mem_product.mp hmem with ⟨hp_pair, hrest1⟩
        rcases Finset.mem_product.mp hrest1 with ⟨_, hrest2⟩
        rcases Finset.mem_product.mp hrest2 with ⟨hR_mem, _⟩
        rcases Finset.mem_Icc.mp hR_mem with ⟨hR_lo, hR_hi'⟩
        have hR_hi : idx.2.2.1 < 2 ^ (r + 1) :=
          Nat.lt_of_le_pred (Nat.two_pow_pos (r + 1)) hR_hi'
        obtain ⟨p, hp, htau, hnr, hnl⟩ := peel_azuma_residue V n0 c0 σ hc0 hmono hsep
          hK1 hx_norm hrL_quad hNL1 hNL2 hbeta_pos hp_pair idx.2.1 hR_lo hR_hi idx.2.2.2
        exact ⟨p, hp, htau, fun _ => ⟨hnr, hnl⟩⟩
      · refine ⟨1, isStarProjection_one_vna V.M, ?_, fun h => absurd h hmem⟩
        simp only [sub_self, map_zero, Complex.zero_re]
        positivity
    choose p_fam hp_proj hp_tau hp_bd using hex_p
    let q : VNAElem V.M := finsetProjInf V.M Idx p_fam
    obtain ⟨hq_proj, hq_tau_sum, hq_abs⟩ := finsetProjInf_spec V.toFiniteVNA Idx p_fam
      (fun idx _ => hp_proj idx)
    refine ⟨q, hq_proj, ?_, ?_⟩
    · have hsum_le : (∑ idx ∈ Idx, (V.τ (1 - p_fam idx)).re) ≤
          (Idx.card : ℝ) * (4 * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) := by
        calc ∑ idx ∈ Idx, (V.τ (1 - p_fam idx)).re
            ≤ ∑ _ ∈ Idx, (4 * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) :=
              Finset.sum_le_sum fun idx _ => hp_tau idx
          _ = (Idx.card : ℝ) * (4 * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) := by simp
      refine (hq_tau_sum.trans hsum_le).trans ?_
      have hcard_prod : (Idx.card : ℝ) =
          ((validPairs k).card : ℝ) * (𝒩.card : ℝ) * (R_set.card : ℝ) * (B_set.card : ℝ) := by
        simp [Idx, Finset.card_product, mul_assoc]
      have hvp_card : ((validPairs k).card : ℝ) ≤ ((k * 2 ^ k : ℕ) : ℝ) := by
        have hnat : (validPairs k).card ≤ k * 2 ^ k := by
          calc (validPairs k).card
              ≤ (Finset.univ : Finset (Fin k × Finset (Fin k))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = k * 2 ^ k := by simp
        exact_mod_cast hnat
      have hR_card : (R_set.card : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        have hnat : R_set.card ≤ 2 ^ (r + 1) := by
          dsimp only [R_set]
          rw [Nat.card_Icc]
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
          have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
          omega
        exact_mod_cast hnat
      have hB_card : (B_set.card : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        have hnat : B_set.card ≤ 2 ^ (r + 1) := by
          dsimp only [B_set, DL]
          rw [Finset.card_range]
          have h1 : 2 ^ (L + 1) + 1 ≤ 2 ^ (L + 2) := by
            have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
            have h2 : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
            omega
          have h2 : 2 ^ (L + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact_mod_cast hnat
      have hnet_card : (𝒩.card : ℝ) ≤
          ((129 * (d + 1)) ^ (d + 1) : ℝ) * (((2 : ℝ) ^ ((d + 1) ^ 2)) ^ (r + 1)) := by
        have hch : Nat.choose (d + 1) 1 = d + 1 := Nat.choose_one_right (d + 1)
        rw [hch] at h𝒩_card
        refine h𝒩_card.trans ?_
        have hinv_δ : 1 / δ_r ≤ 8 * (2 : ℝ) ^ (r + 1) := by
          dsimp only [δ_r, ncGamma]
          have hs_le : (r - L) / 4 ≤ r + 1 := by omega
          have hpow : (2 : ℝ) ^ ((r - L) / 4) ≤ (2 : ℝ) ^ (r + 1) :=
            pow_le_pow_right₀ (by norm_num) hs_le
          have heq : 1 / ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ ((r - L) / 4)) =
              8 * (2 : ℝ) ^ ((r - L) / 4) := by
            rw [one_div_pow]
            field_simp
          rw [heq]
          linarith
        have hbase : 1 + 4 * Real.pi * ((d + 1 : ℕ) : ℝ) *
            (((2 ^ (r + 1) : ℕ) : ℝ) ^ d) / δ_r ≤
            (129 * ((d + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (r + 1)) ^ (d + 1) := by
          rw [div_eq_mul_one_div, Nat.cast_pow, Nat.cast_ofNat]
          have hpi : Real.pi ≤ 4 := Real.pi_le_four
          have hd1_ge : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          have h2_ge : (1 : ℝ) ≤ ((2 : ℝ) ^ (r + 1)) ^ (d + 1) :=
            one_le_pow₀ (one_le_pow₀ (by norm_num))
          have hmul1 : 4 * Real.pi * ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ d) * (1 / δ_r) ≤
              4 * 4 * ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ d) * (8 * (2 : ℝ) ^ (r + 1)) := by
            have h4pi : 4 * Real.pi ≤ 4 * 4 := by linarith
            have hA : 4 * Real.pi * ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ d) ≤
                4 * 4 * ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ d) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right h4pi (by positivity)
            exact mul_le_mul hA hinv_δ (by positivity) (by positivity)
          have hmul2 : 4 * 4 * ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ d) *
              (8 * (2 : ℝ) ^ (r + 1)) =
              128 * ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ (d + 1)) := by
            rw [pow_succ ((2 : ℝ) ^ (r + 1)) d]
            ring
          have h1_le : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (r + 1)) ^ (d + 1)) :=
            one_le_mul_of_one_le_of_one_le hd1_ge h2_ge
          linarith
        calc (1 + 4 * Real.pi * ((d + 1 : ℕ) : ℝ) * (((2 ^ (r + 1) : ℕ) : ℝ) ^ d) / δ_r) ^ (d + 1)
            ≤ ((129 * ((d + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (r + 1)) ^ (d + 1)) ^ (d + 1) :=
              pow_le_pow_left₀ (by positivity) hbase (d + 1)
          _ = ((129 * (d + 1)) ^ (d + 1) : ℝ) * (((2 : ℝ) ^ ((d + 1) ^ 2)) ^ (r + 1)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              push_cast
              have hexp_eq : (r + 1) * ((d + 1) * (d + 1)) = (d + 1) ^ 2 * (r + 1) := by ring
              rw [hexp_eq]
      have hcard_all : (Idx.card : ℝ) ≤
          ((k * 2 ^ k : ℕ) : ℝ) * ((129 * (d + 1)) ^ (d + 1) : ℝ) *
            (((2 : ℝ) ^ ((d + 1) ^ 2 + 2)) ^ (r + 1)) := by
        rw [hcard_prod]
        have h12 : ((validPairs k).card : ℝ) * (𝒩.card : ℝ) ≤
            ((k * 2 ^ k : ℕ) : ℝ) *
              (((129 * (d + 1)) ^ (d + 1) : ℝ) * (((2 : ℝ) ^ ((d + 1) ^ 2)) ^ (r + 1))) :=
          mul_le_mul hvp_card hnet_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h34 : (R_set.card : ℝ) * (B_set.card : ℝ) ≤
            ((2 : ℝ) ^ (r + 1)) * ((2 : ℝ) ^ (r + 1)) :=
          mul_le_mul hR_card hB_card (Nat.cast_nonneg _) (by positivity)
        have hpow_combine : (((2 : ℝ) ^ ((d + 1) ^ 2)) ^ (r + 1)) *
            (((2 : ℝ) ^ (r + 1)) * ((2 : ℝ) ^ (r + 1))) =
            (((2 : ℝ) ^ ((d + 1) ^ 2 + 2)) ^ (r + 1)) := by
          rw [pow_add ((2 : ℝ)) ((d + 1) ^ 2) 2, mul_pow, pow_two ((2 : ℝ)), mul_pow]
        calc ((validPairs k).card : ℝ) * (𝒩.card : ℝ) * (R_set.card : ℝ) * (B_set.card : ℝ)
            = (((validPairs k).card : ℝ) * (𝒩.card : ℝ)) *
                ((R_set.card : ℝ) * (B_set.card : ℝ)) := by ring
          _ ≤ (((k * 2 ^ k : ℕ) : ℝ) *
                (((129 * (d + 1)) ^ (d + 1) : ℝ) * (((2 : ℝ) ^ ((d + 1) ^ 2)) ^ (r + 1)))) *
                (((2 : ℝ) ^ (r + 1)) * ((2 : ℝ) ^ (r + 1))) :=
              mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = ((k * 2 ^ k : ℕ) : ℝ) * ((129 * (d + 1)) ^ (d + 1) : ℝ) *
                ((((2 : ℝ) ^ ((d + 1) ^ 2)) ^ (r + 1)) *
                  (((2 : ℝ) ^ (r + 1)) * ((2 : ℝ) ^ (r + 1)))) := by ring
          _ = ((k * 2 ^ k : ℕ) : ℝ) * ((129 * (d + 1)) ^ (d + 1) : ℝ) *
                (((2 : ℝ) ^ ((d + 1) ^ 2 + 2)) ^ (r + 1)) := by rw [hpow_combine]
      unfold blockTraceBound
      have hexp_pos : 0 ≤ 4 * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256) := by positivity
      linarith [mul_le_mul_of_nonneg_right hcard_all hexp_pos]
    · intro p_pair hp_pair Q hQ R1 R2 hR1_lo hR12 hR2_hi
      obtain ⟨Q', hQ'_mem, hQ'_close⟩ :=
        h𝒩_net (polyToMv1 d Q) (polyToMv1_totalDegree_le d Q)
      have hprefix : ∀ R : ℕ, 2 ^ r ≤ R → R < 2 ^ (r + 1) →
          let S_pref := ∑ n ∈ Finset.Icc (2 ^ r) R,
            (K (n : ℤ) * ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q')) •
              ncW V P x L (n : ℤ) p_pair
          ‖S_pref * q‖ ≤ η / 4 ∧ ‖q * S_pref‖ ≤ η / 4 := by
        intro R hlo hhi S_pref
        have hR_in : R ∈ R_set := by
          dsimp only [R_set]
          rw [Finset.mem_Icc]
          omega
        have hpart : S_pref = ∑ b ∈ Finset.range DL,
            if 2 ^ r + b ≤ R then
              ∑ m ∈ Finset.range ((R - (2 ^ r + b)) / DL + 1),
                (K ((2 ^ r + b + m * DL : ℕ) : ℤ) *
                  ePhase (MvPolynomial.eval (fun _ : Fin 1 => ((2 ^ r + b + m * DL : ℕ) : ℝ)) Q')) •
                  ncW V P x L ((2 ^ r + b + m * DL : ℕ) : ℤ) p_pair
            else 0 :=
          sum_Icc_eq_sum_residue (2 ^ r) R DL hlo hDL_pos _
        have hres_q : ∀ b ∈ B_set,
            let S_b := if 2 ^ r + b ≤ R then
              ∑ m ∈ Finset.range ((R - (2 ^ r + b)) / DL + 1),
                (K ((2 ^ r + b + m * DL : ℕ) : ℤ) *
                  ePhase (MvPolynomial.eval (fun _ : Fin 1 => ((2 ^ r + b + m * DL : ℕ) : ℝ)) Q')) •
                  ncW V P x L ((2 ^ r + b + m * DL : ℕ) : ℤ) p_pair
            else 0
            ‖S_b * q‖ ≤ η / (4 * (DL : ℝ)) ∧ ‖q * S_b‖ ≤ η / (4 * (DL : ℝ)) := by
          intro b hb S_b
          have hidx : (p_pair, Q', R, b) ∈ Idx :=
            Finset.mem_product.mpr ⟨hp_pair, Finset.mem_product.mpr ⟨hQ'_mem,
              Finset.mem_product.mpr ⟨hR_in, hb⟩⟩⟩
          obtain ⟨hl, hr⟩ := hq_abs (p_pair, Q', R, b) hidx
          obtain ⟨h_pr, h_pl⟩ := hp_bd (p_pair, Q', R, b) hidx
          obtain ⟨hn_r, hn_l⟩ := norm_mul_le_of_absorb hq_proj hl hr S_b
          exact ⟨hn_r.trans h_pr, hn_l.trans h_pl⟩
        have hDL_ne : (DL : ℝ) ≠ 0 := by positivity
        refine ⟨?_, ?_⟩
        · rw [hpart, Finset.sum_mul]
          calc ‖∑ b ∈ B_set, _ * q‖
              ≤ ∑ b ∈ B_set, ‖_ * q‖ := norm_sum_le _ _
            _ ≤ ∑ _ ∈ B_set, (η / (4 * (DL : ℝ))) := Finset.sum_le_sum fun b hb => (hres_q b hb).1
            _ = η / 4 := by
                simp only [B_set, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                field_simp [hDL_ne]
        · rw [hpart, Finset.mul_sum]
          calc ‖∑ b ∈ B_set, q * _‖
              ≤ ∑ b ∈ B_set, ‖q * _‖ := norm_sum_le _ _
            _ ≤ ∑ _ ∈ B_set, (η / (4 * (DL : ℝ))) := Finset.sum_le_sum fun b hb => (hres_q b hb).2
            _ = η / 4 := by
                simp only [B_set, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                field_simp [hDL_ne]
      let termQ' : ℕ → VNAElem V.M := fun n =>
        (K (n : ℤ) * ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q')) •
          ncW V P x L (n : ℤ) p_pair
      let S_net_int : VNAElem V.M := ∑ n ∈ Finset.Icc R1 R2, termQ' n
      have hnet_int : ‖S_net_int * q‖ ≤ η / 2 ∧ ‖q * S_net_int‖ ≤ η / 2 := by
        have hη_pos : 0 < η := mul_pos (mul_pos (ncGamma_pos L r) (by positivity)) hbeta_pos
        by_cases hR1_eq : R1 = 2 ^ r
        · subst hR1_eq
          obtain ⟨hr, hl⟩ := hprefix R2 hR12 hR2_hi
          exact ⟨by linarith, by linarith⟩
        · have hR1_gt : 2 ^ r < R1 := lt_of_le_of_ne hR1_lo (Ne.symm hR1_eq)
          have hlo1 : 2 ^ r ≤ R1 - 1 := by omega
          have hhi1 : R1 - 1 < 2 ^ (r + 1) := by omega
          have hsplit : (∑ n ∈ Finset.Icc (2 ^ r) R2, termQ' n) =
              (∑ n ∈ Finset.Icc (2 ^ r) (R1 - 1), termQ' n) + S_net_int := by
            have hdisj : Disjoint (Finset.Icc (2 ^ r) (R1 - 1)) (Finset.Icc R1 R2) := by
              rw [Finset.disjoint_left]
              intro n hn1 hn2
              have := (Finset.mem_Icc.mp hn1).2
              have := (Finset.mem_Icc.mp hn2).1
              omega
            have hunion : Finset.Icc (2 ^ r) (R1 - 1) ∪ Finset.Icc R1 R2 =
                Finset.Icc (2 ^ r) R2 := by
              ext n
              simp only [Finset.mem_union, Finset.mem_Icc]
              omega
            rw [← Finset.sum_union hdisj, hunion]
          have hsub : S_net_int = (∑ n ∈ Finset.Icc (2 ^ r) R2, termQ' n) -
              (∑ n ∈ Finset.Icc (2 ^ r) (R1 - 1), termQ' n) := eq_sub_of_add_eq' hsplit.symm
          obtain ⟨hr2, hl2⟩ := hprefix R2 (hR1_lo.trans hR12) hR2_hi
          obtain ⟨hr1, hl1⟩ := hprefix (R1 - 1) hlo1 hhi1
          refine ⟨?_, ?_⟩
          · rw [hsub, sub_mul]
            exact (norm_sub_le _ _).trans (by linarith)
          · rw [hsub, mul_sub]
            exact (norm_sub_le _ _).trans (by linarith)
      let diff_int : VNAElem V.M := ∑ n ∈ Finset.Icc R1 R2,
        (K (n : ℤ) * (ePhase (Q.eval (n : ℝ)) -
          ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q'))) •
          ncW V P x L (n : ℤ) p_pair
      have hη_nn : 0 ≤ η :=
        mul_nonneg (mul_nonneg (le_of_lt (ncGamma_pos L r)) (by positivity)) (ncBeta_nonneg V x L)
      have hdiff_norm : ‖diff_int‖ ≤ η / 2 := by
        have hterm_le : ∀ n ∈ Finset.Icc R1 R2,
            ‖(K (n : ℤ) * (ePhase (Q.eval (n : ℝ)) -
              ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q'))) •
              ncW V P x L (n : ℤ) p_pair‖ ≤
              (1 / ((2 ^ r : ℕ) : ℝ)) * δ_r * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
          intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
          have hn_lo : 2 ^ r ≤ n := hR1_lo.trans hn1
          have hn_hi : n ≤ 2 ^ (r + 1) := le_of_lt (lt_of_le_of_lt hn2 hR2_hi)
          have hn_ne : (n : ℤ) ≠ 0 := by
            have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
            omega
          have hK_bd : ‖K (n : ℤ)‖ ≤ 1 / ((2 ^ r : ℕ) : ℝ) := by
            have h1 := hK1.2 (n : ℤ) hn_ne
            have h2 : ((2 ^ r : ℕ) : ℝ) ≤ |((n : ℤ) : ℝ)| := by
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
              exact_mod_cast hn_lo
            exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
          have hphase_bd : ‖ePhase (Q.eval (n : ℝ)) -
              ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q')‖ ≤ δ_r := by
            rw [← polyToMv1_eval d hQ (n : ℝ)]
            have hlinf : linfNormZd (fun _ : Fin 1 => (n : ℤ)) ≤ 2 ^ (r + 1) := by
              unfold linfNormZd
              simp [hn_hi]
            simpa using hQ'_close (fun _ : Fin 1 => (n : ℤ)) hlinf
          rw [norm_smul_vna, norm_mul]
          have hmul1 : ‖K (n : ℤ)‖ * ‖ePhase (Q.eval (n : ℝ)) -
              ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q')‖ ≤
              (1 / ((2 ^ r : ℕ) : ℝ)) * δ_r :=
            mul_le_mul hK_bd hphase_bd (norm_nonneg _) (by positivity)
          exact mul_le_mul hmul1 (ncW_norm_le V P hx_norm L (n : ℤ) hp_pair)
            (norm_nonneg _) (by positivity)
        have hcard_Icc : ((Finset.Icc R1 R2).card : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
          have hnat : (Finset.Icc R1 R2).card ≤ 2 ^ r := by
            rw [Nat.card_Icc]
            have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
            omega
          exact_mod_cast hnat
        calc ‖diff_int‖
            ≤ ∑ n ∈ Finset.Icc R1 R2, ‖(K (n : ℤ) * (ePhase (Q.eval (n : ℝ)) -
                ePhase (MvPolynomial.eval (fun _ : Fin 1 => (n : ℝ)) Q'))) •
                ncW V P x L (n : ℤ) p_pair‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.Icc R1 R2,
                ((1 / ((2 ^ r : ℕ) : ℝ)) * δ_r * ((2 : ℝ) ^ (k - 1) * ncBeta V x L)) :=
                Finset.sum_le_sum hterm_le
          _ = ((Finset.Icc R1 R2).card : ℝ) *
                ((1 / ((2 ^ r : ℕ) : ℝ)) * δ_r * ((2 : ℝ) ^ (k - 1) * ncBeta V x L)) := by simp
          _ ≤ ((2 ^ r : ℕ) : ℝ) *
                ((1 / ((2 ^ r : ℕ) : ℝ)) * δ_r * ((2 : ℝ) ^ (k - 1) * ncBeta V x L)) :=
                mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
          _ = η / 8 := by
                dsimp only [δ_r, η]
                have hr_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hr_ne]
          _ ≤ η / 2 := by linarith
      have hsum_split : (∑ n ∈ Finset.Icc R1 R2,
          (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) =
          diff_int + S_net_int := by
        dsimp only [diff_int, S_net_int, termQ']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← add_smul, mul_sub, sub_add_cancel]
      have hq_le1 : ‖q‖ ≤ 1 := hq_proj.norm_le
      have hη2_nn : 0 ≤ η / 2 := by linarith
      refine ⟨?_, ?_⟩
      · rw [hsum_split, add_mul]
        have h1 : ‖diff_int * q‖ ≤ η / 2 :=
          calc ‖diff_int * q‖ ≤ ‖diff_int‖ * ‖q‖ := norm_mul_le _ _
            _ ≤ (η / 2) * 1 := mul_le_mul hdiff_norm hq_le1 (norm_nonneg _) hη2_nn
            _ = η / 2 := mul_one _
        exact (norm_add_le _ _).trans (by linarith [hnet_int.1])
      · rw [hsum_split, mul_add]
        have h1 : ‖q * diff_int‖ ≤ η / 2 :=
          calc ‖q * diff_int‖ ≤ ‖q‖ * ‖diff_int‖ := norm_mul_le _ _
            _ ≤ 1 * (η / 2) := mul_le_mul hq_le1 hdiff_norm (norm_nonneg _) zero_le_one
            _ = η / 2 := one_mul _
        exact (norm_add_le _ _).trans (by linarith [hnet_int.2])

/-! ### 4. Summability, All-Degree Kaplansky Assembly, and Normalized `HNCPlusMod` -/

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have h1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h1 _
        _ = 2 * m ^ 2 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by ring

private lemma summable_r_mul_blockTraceBound (k d : ℕ) :
    Summable (fun r : ℕ => (r : ℝ) * blockTraceBound k d r) := by
  let B_d : ℝ := (2 : ℝ) ^ ((d + 1) ^ 2 + 2)
  have hB_ge2 : (2 : ℝ) ≤ B_d := by
    dsimp only [B_d]
    have : 1 ≤ (d + 1) ^ 2 + 2 := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((d + 1) ^ 2 + 2) := pow_le_pow_right₀ (by norm_num) this
  have hB2_pos : 0 < B_d ^ 2 := by positivity
  let C_kd : ℝ := 4 * ((k * 2 ^ k : ℕ) : ℝ) * ((129 * (d + 1)) ^ (d + 1) : ℝ) * B_d
  have hC_nn : 0 ≤ C_kd := by
    dsimp only [C_kd]
    have : 0 ≤ B_d := by linarith
    positivity
  have hcore_sum : Summable (fun r : ℕ => (B_d ^ 2) ^ r * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) := by
    let α : ℝ := Real.log (B_d ^ 2) + 1
    have hα_pos : 0 < α := by
      have h1 : (1 : ℝ) ≤ B_d ^ 2 := by nlinarith
      have hlog : 0 ≤ Real.log (B_d ^ 2) := Real.log_nonneg h1
      dsimp only [α]
      linarith
    let m0 : ℕ := max 4 (Nat.ceil (1280 * α) + 1)
    let R0 : ℕ := 4 * m0
    rw [← summable_nat_add_iff R0]
    have hgeom : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
      summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
        (Real.exp_lt_one_iff.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
    let r : ℕ := n + R0
    change (B_d ^ 2) ^ r * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256) ≤ (Real.exp (-1)) ^ n
    have hpow_exp : (B_d ^ 2) ^ r = Real.exp ((α - 1) * (r : ℝ)) := by
      have h1 : α - 1 = Real.log (B_d ^ 2) := by dsimp only [α]; ring
      rw [h1, mul_comm, Real.exp_natCast_mul, Real.exp_log hB2_pos]
    rw [hpow_exp, ← Real.exp_add]
    have hgeom_exp : (Real.exp (-1)) ^ n = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hgeom_exp]
    apply Real.exp_le_exp.mpr
    let m : ℕ := r / 4
    have hm_ge_m0 : m0 ≤ m := by
      dsimp only [m, r, R0]
      omega
    have hm4 : 4 ≤ m := (le_max_left 4 _).trans hm_ge_m0
    have hm_α : 1280 * α ≤ (m : ℝ) := by
      have h1 : Nat.ceil (1280 * α) ≤ m :=
        ((Nat.le_succ _).trans (le_max_right 4 _)).trans hm_ge_m0
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hr_le_5m : (r : ℝ) ≤ 5 * (m : ℝ) := by
      have hnat : r ≤ 5 * m := by
        dsimp only [m]
        omega
      exact_mod_cast hnat
    have h2m : ((m : ℝ) ^ 2) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast sq_le_two_pow hm4
    have hexp_dom : α * (r : ℝ) ≤ ((2 : ℝ) ^ m) / 256 := by
      calc α * (r : ℝ)
          ≤ ((m : ℝ) / 1280) * (5 * (m : ℝ)) :=
            mul_le_mul (by linarith) hr_le_5m (Nat.cast_nonneg r) (by positivity)
        _ = ((m : ℝ) ^ 2) / 256 := by ring
        _ ≤ ((2 : ℝ) ^ m) / 256 := by linarith
    have hnr : (n : ℝ) ≤ (r : ℝ) := by
      dsimp only [r]
      exact_mod_cast Nat.le_add_right n R0
    change (α - 1) * (r : ℝ) + (- ((2 : ℝ) ^ m) / 256) ≤ -(n : ℝ)
    rw [neg_div]
    linarith
  refine Summable.of_nonneg_of_le
    (fun r => mul_nonneg (Nat.cast_nonneg r) (blockTraceBound_nonneg k d r))
    (fun r => ?_) (hcore_sum.mul_left C_kd)
  have hr_le_B : (r : ℝ) ≤ B_d ^ r := by
    have h1 : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      have hnat : r ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    exact h1.trans (pow_le_pow_left₀ zero_le_two hB_ge2 r)
  have hbtb_eq : blockTraceBound k d r =
      C_kd * (B_d ^ r) * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256) := by
    unfold blockTraceBound
    dsimp only [C_kd, B_d]
    rw [pow_succ B_d r]
    ring
  rw [hbtb_eq]
  calc (r : ℝ) * (C_kd * B_d ^ r * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256))
      = C_kd * ((r : ℝ) * B_d ^ r * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) := by ring
    _ ≤ C_kd * ((B_d ^ r * B_d ^ r) * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) := by
        apply mul_le_mul_of_nonneg_left _ hC_nn
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        exact mul_le_mul_of_nonneg_right hr_le_B (pow_nonneg (by linarith) r)
    _ = C_kd * ((B_d ^ 2) ^ r * Real.exp (- ((2 : ℝ) ^ (r / 4)) / 256)) := by
        rw [← mul_pow, sq]

private lemma harmonic_dyadic_le (r : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ r - 1), (1 / (n : ℝ)) ≤ (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r - 1))
          (Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        have := (Finset.mem_Icc.mp hn1).2
        have := (Finset.mem_Icc.mp hn2).1
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      have hunion : Finset.Icc (1 : ℕ) (2 ^ r - 1) ∪ Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1) =
          Finset.Icc (1 : ℕ) (2 ^ (r + 1) - 1) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
        omega
      rw [← hunion, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one]
      have hblock : ∑ n ∈ Finset.Icc (2 ^ r : ℕ) (2 ^ (r + 1) - 1), (1 / (n : ℝ)) ≤ 1 := by
        calc ∑ n ∈ Finset.Icc (2 ^ r : ℕ) (2 ^ (r + 1) - 1), (1 / (n : ℝ))
            ≤ ∑ _ ∈ Finset.Icc (2 ^ r : ℕ) (2 ^ (r + 1) - 1), (1 / ((2 ^ r : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn_lo : 2 ^ r ≤ n := (Finset.mem_Icc.mp hn).1
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn_lo)
          _ = ((Finset.Icc (2 ^ r : ℕ) (2 ^ (r + 1) - 1)).card : ℝ) * (1 / ((2 ^ r : ℕ) : ℝ)) := by simp
          _ = 1 := by
              have hcard : (Finset.Icc (2 ^ r) (2 ^ (r + 1) - 1)).card = 2 ^ r := by
                rw [Nat.card_Icc]
                have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
                have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
                omega
              rw [hcard]
              have hr_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hr_ne]
      linarith

private lemma geom_half_sum_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hcalc : ((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * ((1 / 2 : ℝ) ^ N) := by ring
  rw [hcalc]
  linarith

private lemma sum_ncGamma_le (L B q0 : ℕ) {S : Finset ℕ}
    (hS_hi : ∀ r ∈ S, r ≤ B) (hS_lo : ∀ r ∈ S, L + 4 * q0 ≤ r) :
    ∑ r ∈ S, ncGamma L r ≤ 8 * ((1 / 2 : ℝ) ^ q0) := by
  have hmaps : ∀ r ∈ S, (r - L) / 4 ∈ Finset.Icc q0 B := by
    intro r hr
    have h1 := hS_lo r hr
    have h2 := hS_hi r hr
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfibre_le : ∀ q ∈ Finset.Icc q0 B,
      (∑ r ∈ S.filter (fun r => (r - L) / 4 = q), ncGamma L r) ≤ 4 * ((1 / 2 : ℝ) ^ q) := by
    intro q _
    have hsub : S.filter (fun r => (r - L) / 4 = q) ⊆ Finset.Icc (L + 4 * q) (L + 4 * q + 3) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hdiv⟩
      have hlo := hS_lo r hrS
      rw [Finset.mem_Icc]
      omega
    have hcard : ((S.filter (fun r => (r - L) / 4 = q)).card : ℝ) ≤ 4 := by
      have hnat : (S.filter (fun r => (r - L) / 4 = q)).card ≤ 4 := by
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]
        omega
      exact_mod_cast hnat
    calc ∑ r ∈ S.filter (fun r => (r - L) / 4 = q), ncGamma L r
        = ∑ r ∈ S.filter (fun r => (r - L) / 4 = q), ((1 / 2 : ℝ) ^ q) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hdiv : (r - L) / 4 = q := (Finset.mem_filter.mp hr).2
            simp [ncGamma, hdiv]
      _ = ((S.filter (fun r => (r - L) / 4 = q)).card : ℝ) * ((1 / 2 : ℝ) ^ q) := by simp
      _ ≤ 4 * ((1 / 2 : ℝ) ^ q) := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc ∑ q ∈ Finset.Icc q0 B, ∑ r ∈ S.filter (fun r => (r - L) / 4 = q), ncGamma L r
      ≤ ∑ q ∈ Finset.Icc q0 B, (4 * ((1 / 2 : ℝ) ^ q)) := Finset.sum_le_sum hfibre_le
    _ = 4 * ∑ q ∈ Finset.Icc q0 B, ((1 / 2 : ℝ) ^ q) := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (((1 / 2 : ℝ) ^ q0) * ∑ j ∈ Finset.range (B + 1), ((1 / 2 : ℝ) ^ j)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        by_cases hqB : q0 ≤ B
        · have hIcc : Finset.Icc q0 B = Finset.Ico q0 (B + 1) := rfl
          rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          have hsub_range : Finset.range (B + 1 - q0) ⊆ Finset.range (B + 1) :=
            Finset.range_mono (Nat.sub_le _ _)
          calc ∑ j ∈ Finset.range (B + 1 - q0), ((1 / 2 : ℝ) ^ (q0 + j))
              = ∑ j ∈ Finset.range (B + 1 - q0), (((1 / 2 : ℝ) ^ q0) * ((1 / 2 : ℝ) ^ j)) := by
                  refine Finset.sum_congr rfl fun j _ => pow_add _ _ _
            _ ≤ ∑ j ∈ Finset.range (B + 1), (((1 / 2 : ℝ) ^ q0) * ((1 / 2 : ℝ) ^ j)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
        · have hempty : Finset.Icc q0 B = ∅ := Finset.Icc_eq_empty hqB
          rw [hempty, Finset.sum_empty]
          positivity
    _ ≤ 4 * (((1 / 2 : ℝ) ^ q0) * 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (geom_half_sum_le_two (B + 1)) (by positivity)
    _ = 8 * ((1 / 2 : ℝ) ^ q0) := by ring

private lemma nat_log2_eq_of_bounds {n r : ℕ} (hlo : 2 ^ r ≤ n) (hhi : n < 2 ^ (r + 1)) :
    Nat.log 2 n = r := by
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hl_lo : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn0
  have hl_hi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hlt
    omega
  · have h1 : 2 ^ (r + 1) ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by omega) hgt
    omega

/-- Normalized positive one-sided Theorem 1.5(a)–(b): `CK = 1` and `∀ j, ncLogDiniNorm V (x j) ≤ 1`. -/
private lemma theorem_1_5_ab_plus_norm (V : FilteredFiniteVNA H)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} (hK1 : IsSizeOneKernel K 1)
    {x : Fin k → VNAElem V.M} (hx : ∀ j, InNCLogDini V (x j))
    (hx_norm : ∀ j, ncLogDiniNorm V (x j) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : VNAElem V.M, IsStarProjection e ∧ (V.τ (1 - e)).re < ε ∧
      ∀ d : ℕ,
        (∀ δ : ℝ, 0 < δ → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖(HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1) * e‖ +
              ‖e * (HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1)‖ < δ) ∧
        (∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ∃ Lpr Lpl : VNAElem V.M,
            Tendsto (fun R => HNCPlusMod V P K x Q R * e) atTop (𝓝 Lpr) ∧
            Tendsto (fun R => e * HNCPlusMod V P K x Q R) atTop (𝓝 Lpl)) ∧
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ‖HNCPlusMod V P K x Q R * e‖ + ‖e * HNCPlusMod V P K x Q R‖ ≤ B) := by
  obtain ⟨n0, c0, σ, _, hc0, _, hmono, hsep⟩ := lemma_3_2_sep hk hP
  let m0 : ℕ := max n0 (Nat.ceil (4 / c0))
  let r_L : ℕ → ℕ := fun L => max (2 * L + 2) (m0 + L)
  have hrL_quad : ∀ L : ℕ, 2 * L + 2 ≤ r_L L := fun L => le_max_left _ _
  have hrL_ub : ∀ L : ℕ, r_L L ≤ 2 * L + m0 + 2 := fun L => by
    dsimp only [r_L]
    omega
  have hrL_NL1 : ∀ L r : ℕ, r_L L ≤ r → n0 ≤ 2 ^ r := by
    intro L r hr
    have hm : m0 ≤ r := ((Nat.le_add_right m0 L).trans (le_max_right _ _)).trans hr
    exact (le_max_left n0 _).trans ((le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by omega) hm))
  have hrL_NL2 : ∀ L r : ℕ, r_L L ≤ r → (4 / c0) * (2 ^ L : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
    intro L r hr
    have hmL : m0 + L ≤ r := (le_max_right _ _).trans hr
    have h1 : 4 / c0 ≤ (m0 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right n0 (Nat.ceil (4 / c0)))
    have h2 : (m0 : ℝ) ≤ ((2 ^ m0 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt Nat.lt_two_pow_self
    calc (4 / c0) * (2 ^ L : ℝ)
        ≤ ((2 ^ m0 : ℕ) : ℝ) * (2 ^ L : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = ((2 ^ (m0 + L) : ℕ) : ℝ) := by push_cast; rw [pow_add]
      _ ≤ ((2 ^ r : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) hmL
  have hex_q : ∀ d L r : ℕ,
      ∃ q : VNAElem V.M, IsStarProjection q ∧
        (r_L L ≤ r →
          (V.τ (1 - q)).re ≤ blockTraceBound k d r ∧
          ∀ p_pair ∈ validPairs k, ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 < 2 ^ (r + 1) →
              ‖(∑ n ∈ Finset.Icc R1 R2,
                  (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) * q‖ ≤
                ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L ∧
              ‖q * (∑ n ∈ Finset.Icc R1 R2,
                  (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair)‖ ≤
                ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
    intro d L r
    by_cases hr : r_L L ≤ r
    · obtain ⟨q, hq_proj, hq_tau, hq_bd⟩ := dyadic_block_proj V n0 c0 σ hc0 hmono hsep
        hK1 hx_norm d L r ((hrL_quad L).trans hr) (hrL_NL1 L r hr) (hrL_NL2 L r hr)
      exact ⟨q, hq_proj, fun _ => ⟨hq_tau, hq_bd⟩⟩
    · exact ⟨1, isStarProjection_one_vna V.M, fun h => absurd h hr⟩
  choose q_blk hq_blk_proj hq_blk_spec using hex_q
  have hex_rstar : ∀ d : ℕ, ∃ r_star : ℕ, 2 ≤ r_star ∧
      (∑' m : ℕ, ((m + r_star : ℕ) : ℝ) * blockTraceBound k d (m + r_star)) ≤
        (ε / 4) * ((1 / 2 : ℝ) ^ d) := by
    intro d
    let g : ℕ → ℝ := fun r => (r : ℝ) * blockTraceBound k d r
    have hg_sum : Summable g := summable_r_mul_blockTraceBound k d
    have hlim : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, g r) atTop (𝓝 (∑' r : ℕ, g r)) :=
      hg_sum.hasSum.tendsto_sum_nat
    have htarget_pos : 0 < (ε / 4) * ((1 / 2 : ℝ) ^ d) := by positivity
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N0, hN0⟩ := hlim ((ε / 4) * ((1 / 2 : ℝ) ^ d)) htarget_pos
    let r_star : ℕ := max 2 N0
    refine ⟨r_star, le_max_left 2 N0, ?_⟩
    have hdist := hN0 r_star (le_max_right 2 N0)
    rw [Real.dist_eq] at hdist
    have htail_eq := hg_sum.sum_add_tsum_nat_add r_star
    have htail_lt : ∑' m : ℕ, g (m + r_star) < (ε / 4) * ((1 / 2 : ℝ) ^ d) := by
      have h1 : (∑' r : ℕ, g r) - (∑ r ∈ Finset.range r_star, g r) ≤
          |(∑ r ∈ Finset.range r_star, g r) - (∑' r : ℕ, g r)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    exact le_of_lt htail_lt
  choose r_star hr_star_ge2 hr_star_tail using hex_rstar
  let L_set : ℕ → ℕ → Finset ℕ := fun d r => (Finset.range r).filter (fun L => r_L L ≤ r)
  let Q_proj : ℕ → ℕ → VNAElem V.M := fun d m =>
    finsetProjInf V.M (L_set d (m + r_star d)) (fun L => q_blk d L (m + r_star d))
  have hQ_spec : ∀ d m : ℕ,
      IsStarProjection (Q_proj d m) ∧
      (V.τ (1 - Q_proj d m)).re ≤ ((m + r_star d : ℕ) : ℝ) * blockTraceBound k d (m + r_star d) ∧
      ∀ L : ℕ, r_L L ≤ m + r_star d →
        q_blk d L (m + r_star d) * Q_proj d m = Q_proj d m ∧
        Q_proj d m * q_blk d L (m + r_star d) = Q_proj d m := by
    intro d m
    let r : ℕ := m + r_star d
    obtain ⟨hQp, hQtau, hQabs⟩ := finsetProjInf_spec V.toFiniteVNA (L_set d r)
      (fun L => q_blk d L r) (fun L _ => hq_blk_proj d L r)
    refine ⟨hQp, ?_, ?_⟩
    · refine hQtau.trans ?_
      have hcard_le : ((L_set d r).card : ℝ) ≤ (r : ℝ) := by
        have hnat : (L_set d r).card ≤ r :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        exact_mod_cast hnat
      calc ∑ L ∈ L_set d r, (V.τ (1 - q_blk d L r)).re
          ≤ ∑ _ ∈ L_set d r, blockTraceBound k d r :=
            Finset.sum_le_sum fun L hL => (hq_blk_spec d L r (Finset.mem_filter.mp hL).2).1
        _ = ((L_set d r).card : ℝ) * blockTraceBound k d r := by simp
        _ ≤ (r : ℝ) * blockTraceBound k d r :=
            mul_le_mul_of_nonneg_right hcard_le (blockTraceBound_nonneg k d r)
    · intro L hLr
      have hL_lt : L < r := by
        have h1 := hrL_quad L
        omega
      have hL_mem : L ∈ L_set d r := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_lt, hLr⟩
      exact hQabs L hL_mem
  let e_d : ℕ → VNAElem V.M := fun d => projInfInVNA V.M (Q_proj d)
  have hed_spec : ∀ d : ℕ,
      IsStarProjection (e_d d) ∧
      (V.τ (1 - e_d d)).re ≤ (ε / 4) * ((1 / 2 : ℝ) ^ d) := by
    intro d
    have hed_proj : IsStarProjection (e_d d) := isStarProjection_projInfInVNA V.M (Q_proj d)
    have hdom_d : Summable (fun m : ℕ =>
        ((m + r_star d : ℕ) : ℝ) * blockTraceBound k d (m + r_star d)) :=
      (summable_nat_add_iff (r_star d)).mpr (summable_r_mul_blockTraceBound k d)
    have hQ_sum : Summable (fun m : ℕ => (V.τ (1 - Q_proj d m)).re) :=
      Summable.of_nonneg_of_le
        (fun m => tau_one_sub_nonneg V.toFiniteVNA (hQ_spec d m).1)
        (fun m => (hQ_spec d m).2.1) hdom_d
    have hkap_d := lemma_2_3_a_summable V.toFiniteVNA (Q_proj d) (fun m => (hQ_spec d m).1) hQ_sum
    have htsum_le : (∑' m : ℕ, (V.τ (1 - Q_proj d m)).re) ≤
        ∑' m : ℕ, ((m + r_star d : ℕ) : ℝ) * blockTraceBound k d (m + r_star d) :=
      hQ_sum.tsum_le_tsum (fun m => (hQ_spec d m).2.1) hdom_d
    exact ⟨hed_proj, (hkap_d.trans htsum_le).trans (hr_star_tail d)⟩
  let e : VNAElem V.M := projInfInVNA V.M e_d
  have he_proj : IsStarProjection e := isStarProjection_projInfInVNA V.M e_d
  have he_tau : (V.τ (1 - e)).re < ε := by
    have hgeom_d : Summable (fun d : ℕ => (ε / 4) * ((1 / 2 : ℝ) ^ d)) :=
      summable_geometric_two.mul_left (ε / 4)
    have hed_sum : Summable (fun d : ℕ => (V.τ (1 - e_d d)).re) :=
      Summable.of_nonneg_of_le
        (fun d => tau_one_sub_nonneg V.toFiniteVNA (hed_spec d).1)
        (fun d => (hed_spec d).2) hgeom_d
    have hkap := lemma_2_3_a_summable V.toFiniteVNA e_d (fun d => (hed_spec d).1) hed_sum
    have htsum_le : (∑' d : ℕ, (V.τ (1 - e_d d)).re) ≤
        ∑' d : ℕ, (ε / 4) * ((1 / 2 : ℝ) ^ d) :=
      hed_sum.tsum_le_tsum (fun d => (hed_spec d).2) hgeom_d
    have hval : (∑' d : ℕ, (ε / 4) * ((1 / 2 : ℝ) ^ d)) = ε / 2 := by
      rw [tsum_mul_left, tsum_geometric_two]
      ring
    linarith
  have he_block : ∀ d L r : ℕ, max (r_L L) (r_star d) ≤ r →
      ∀ p_pair ∈ validPairs k, ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ∀ R1 R2 : ℕ, 2 ^ r ≤ R1 → R1 ≤ R2 → R2 < 2 ^ (r + 1) →
          ‖(∑ n ∈ Finset.Icc R1 R2,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) * e‖ ≤
            ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L ∧
          ‖e * (∑ n ∈ Finset.Icc R1 R2,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair)‖ ≤
            ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by
    intro d L r hmax p_pair hp_pair Q hQ R1 R2 hR1_lo hR12 hR2_hi
    have hrL : r_L L ≤ r := (le_max_left _ _).trans hmax
    have hrs : r_star d ≤ r := (le_max_right _ _).trans hmax
    let m : ℕ := r - r_star d
    have hmr : m + r_star d = r := Nat.sub_add_cancel hrs
    let S_blk : VNAElem V.M := ∑ n ∈ Finset.Icc R1 R2,
      (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair
    obtain ⟨he_ed_l, he_ed_r⟩ := projInfInVNA_mul_absorb V.M e_d d (hed_spec d).1
    obtain ⟨hed_Q_l, hed_Q_r⟩ := projInfInVNA_mul_absorb V.M (Q_proj d) m (hQ_spec d m).1
    obtain ⟨hQ_q_l, hQ_q_r⟩ := (hQ_spec d m).2.2 L (hmr.symm ▸ hrL)
    obtain ⟨hb1_r, hb1_l⟩ := norm_mul_le_of_absorb he_proj he_ed_l he_ed_r S_blk
    obtain ⟨hb2_r, hb2_l⟩ := norm_mul_le_of_absorb (hed_spec d).1 hed_Q_l hed_Q_r S_blk
    obtain ⟨hb3_r, hb3_l⟩ := norm_mul_le_of_absorb (hQ_spec d m).1 hQ_q_l hQ_q_r S_blk
    have hq_bd := (hq_blk_spec d L r hrL).2 p_pair hp_pair Q hQ R1 R2 hR1_lo hR12 hR2_hi
    have hmr_q : q_blk d L (m + r_star d) = q_blk d L r := by rw [hmr]
    rw [hmr_q] at hb3_r hb3_l
    exact ⟨((hb1_r.trans hb2_r).trans hb3_r).trans hq_bd.1,
      ((hb1_l.trans hb2_l).trans hb3_l).trans hq_bd.2⟩
  have hshell_interval : ∀ (d L A B : ℕ), 1 ≤ A → A ≤ B →
      ∀ p_pair ∈ validPairs k, ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        let S_AB := ∑ n ∈ Finset.Icc A B,
          (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair
        (‖S_AB * e‖ + ‖e * S_AB‖ ≤
          2 * (((max (r_L L) (r_star d) : ℕ) : ℝ) + 8) * (2 : ℝ) ^ (k - 1) * ncBeta V x L) ∧
        (∀ q0 : ℕ, 2 ^ (max (r_L L) (r_star d)) ≤ A → 2 ^ (L + 4 * q0) ≤ A →
          ‖S_AB * e‖ + ‖e * S_AB‖ ≤
            2 * (8 * ((1 / 2 : ℝ) ^ q0)) * (2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
    intro d L A B hA1 hAB p_pair hp_pair Q hQ S_AB
    let r_cut : ℕ := max (r_L L) (r_star d)
    let N_cut : ℕ := 2 ^ r_cut
    let term : ℕ → VNAElem V.M := fun n =>
      (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair
    let I_low : Finset ℕ := (Finset.Icc A B).filter (fun n => n < N_cut)
    let I_high : Finset ℕ := (Finset.Icc A B).filter (fun n => N_cut ≤ n)
    have hAB_split : S_AB = (∑ n ∈ I_low, term n) + (∑ n ∈ I_high, term n) := by
      dsimp only [S_AB, I_low, I_high]
      have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc A B) (fun n => n < N_cut) term
      have hnot : (Finset.Icc A B).filter (fun n => ¬ (n < N_cut)) =
          (Finset.Icc A B).filter (fun n => N_cut ≤ n) := by
        ext n; simp only [Finset.mem_filter, not_lt]
      rw [hnot] at h
      exact h.symm
    have he_le1 : ‖e‖ ≤ 1 := he_proj.norm_le
    have hlow_norm : ‖∑ n ∈ I_low, term n‖ ≤
        (r_cut : ℝ) * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by
      have hsub : I_low ⊆ Finset.Icc (1 : ℕ) (2 ^ r_cut - 1) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnAB, hnlt⟩
        rcases Finset.mem_Icc.mp hnAB with ⟨hnA, _⟩
        rw [Finset.mem_Icc]
        dsimp only [N_cut] at hnlt
        omega
      have hterm_bd : ∀ n ∈ I_low, ‖term n‖ ≤
          (1 / (n : ℝ)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
        have hn_ne : (n : ℤ) ≠ 0 := by omega
        have hK_bd : ‖K (n : ℤ)‖ ≤ 1 / (n : ℝ) := by
          have h1 := hK1.2 (n : ℤ) hn_ne
          simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h1
        dsimp only [term]
        rw [norm_smul_vna, norm_mul, norm_ePhase, mul_one]
        exact mul_le_mul hK_bd (ncW_norm_le V P hx_norm L (n : ℤ) hp_pair)
          (norm_nonneg _) (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
      calc ‖∑ n ∈ I_low, term n‖
          ≤ ∑ n ∈ I_low, ‖term n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ I_low, (1 / (n : ℝ)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
            Finset.sum_le_sum hterm_bd
        _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ r_cut - 1),
              (1 / (n : ℝ)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun n _ _ => mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
                (mul_nonneg (by positivity) (ncBeta_nonneg V x L)))
        _ = (∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ r_cut - 1), (1 / (n : ℝ))) *
              ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := (Finset.sum_mul _ _ _).symm
        _ ≤ (r_cut : ℝ) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
            mul_le_mul_of_nonneg_right (harmonic_dyadic_le r_cut)
              (mul_nonneg (by positivity) (ncBeta_nonneg V x L))
        _ = (r_cut : ℝ) * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by ring
    let F_dyad : ℕ → Finset ℕ := fun r => I_high.filter (fun n => Nat.log 2 n = r)
    let R_active : Finset ℕ := (Finset.range (B + 1)).filter (fun r => (F_dyad r).Nonempty)
    have hmaps_high : ∀ n ∈ I_high, Nat.log 2 n ∈ Finset.range (B + 1) := by
      intro n hn
      have hnAB : n ∈ Finset.Icc A B := (Finset.mem_filter.mp hn).1
      rcases Finset.mem_Icc.mp hnAB with ⟨hnA, hnB⟩
      have hn0 : n ≠ 0 := by omega
      have h1 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn0
      have h2 : n < 2 ^ (B + 1) := lt_of_le_of_lt hnB (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ B)))
      have hlt : Nat.log 2 n < B + 1 := by
        by_contra hge
        have h3 : 2 ^ (B + 1) ≤ 2 ^ (Nat.log 2 n) :=
          Nat.pow_le_pow_right (by omega) (not_lt.mp hge)
        omega
      exact Finset.mem_range.mpr hlt
    have hhigh_eq : (∑ n ∈ I_high, term n) = ∑ r ∈ R_active, ∑ n ∈ F_dyad r, term n := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_high]
      dsimp only [R_active, F_dyad]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (B + 1))
        (fun r => (I_high.filter (fun n => Nat.log 2 n = r)).Nonempty)]
      have hzero : ∑ r ∈ (Finset.range (B + 1)).filter
          (fun r => ¬ (I_high.filter (fun n => Nat.log 2 n = r)).Nonempty),
          ∑ n ∈ I_high.filter (fun n => Nat.log 2 n = r), term n = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne := (Finset.mem_filter.mp hr).2
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
      rw [hzero, add_zero]
    have hactive_props : ∀ r ∈ R_active,
        r ≤ B ∧ r_cut ≤ r ∧
        ‖(∑ n ∈ F_dyad r, term n) * e‖ ≤ ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L ∧
        ‖e * (∑ n ∈ F_dyad r, term n)‖ ≤ ncGamma L r * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrB, ⟨n₀, hn₀⟩⟩
      have hr_le_B : r ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrB)
      rcases Finset.mem_filter.mp hn₀ with ⟨hn₀_high, hn₀_log⟩
      rcases Finset.mem_filter.mp hn₀_high with ⟨hn₀_AB, hn₀_Ncut⟩
      rcases Finset.mem_Icc.mp hn₀_AB with ⟨hn₀A, hn₀B⟩
      have hn₀_ne0 : n₀ ≠ 0 := by omega
      have hn₀_lo : 2 ^ r ≤ n₀ := hn₀_log ▸ Nat.pow_log_le_self 2 hn₀_ne0
      have hn₀_hi : n₀ < 2 ^ (r + 1) := hn₀_log ▸ Nat.lt_pow_succ_log_self (by norm_num) n₀
      have hrcut_le : r_cut ≤ r := by
        by_contra hlt
        have h1 : 2 ^ (r + 1) ≤ 2 ^ r_cut :=
          Nat.pow_le_pow_right (by omega) (Nat.lt_of_not_ge hlt)
        dsimp only [N_cut] at hn₀_Ncut
        omega
      let R1' : ℕ := max A (2 ^ r)
      let R2' : ℕ := min B (2 ^ (r + 1) - 1)
      have hF_eq : F_dyad r = Finset.Icc R1' R2' := by
        ext n
        simp only [F_dyad, I_high, Finset.mem_filter, Finset.mem_Icc, R1', R2', le_min_iff,
          max_le_iff]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, _⟩, hlog⟩
          have hne0 : n ≠ 0 := by omega
          have hlo : 2 ^ r ≤ n := hlog ▸ Nat.pow_log_le_self 2 hne0
          have hhi : n < 2 ^ (r + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by norm_num) n
          exact ⟨⟨h1, hlo⟩, ⟨h2, by omega⟩⟩
        · rintro ⟨⟨h1, hlo⟩, ⟨h2, hhi'⟩⟩
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
          have hhi : n < 2 ^ (r + 1) := by omega
          have hncut : N_cut ≤ n := (Nat.pow_le_pow_right (by omega) hrcut_le).trans hlo
          exact ⟨⟨⟨h1, h2⟩, hncut⟩, nat_log2_eq_of_bounds hlo hhi⟩
      have hR1'_lo : 2 ^ r ≤ R1' := le_max_right A (2 ^ r)
      have hR12' : R1' ≤ R2' := by
        have h1 : R1' ≤ n₀ := max_le hn₀A hn₀_lo
        have h2 : n₀ ≤ R2' := le_min hn₀B (by omega)
        exact h1.trans h2
      have hR2'_hi : R2' < 2 ^ (r + 1) := by
        have h1 : R2' ≤ 2 ^ (r + 1) - 1 := min_le_right B _
        exact Nat.lt_of_le_pred (Nat.two_pow_pos (r + 1)) h1
      rw [hF_eq]
      obtain ⟨hbr, hbl⟩ := he_block d L r hrcut_le p_pair hp_pair Q hQ R1' R2' hR1'_lo hR12' hR2'_hi
      exact ⟨hr_le_B, hrcut_le, hbr, hbl⟩
    have hhigh_bound : ∀ q0 : ℕ, (∀ r ∈ R_active, L + 4 * q0 ≤ r) →
        ‖(∑ n ∈ I_high, term n) * e‖ + ‖e * (∑ n ∈ I_high, term n)‖ ≤
          2 * (8 * ((1 / 2 : ℝ) ^ q0)) * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by
      intro q0 hq0_lo
      have hr_sum : ‖(∑ n ∈ I_high, term n) * e‖ ≤
          (8 * ((1 / 2 : ℝ) ^ q0)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
        rw [hhigh_eq, Finset.sum_mul]
        calc ‖∑ r ∈ R_active, (∑ n ∈ F_dyad r, term n) * e‖
            ≤ ∑ r ∈ R_active, ‖(∑ n ∈ F_dyad r, term n) * e‖ := norm_sum_le _ _
          _ ≤ ∑ r ∈ R_active, ncGamma L r * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
              refine Finset.sum_le_sum fun r hr => ?_
              simpa [mul_assoc] using (hactive_props r hr).2.2.1
          _ = (∑ r ∈ R_active, ncGamma L r) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (8 * ((1 / 2 : ℝ) ^ q0)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
              mul_le_mul_of_nonneg_right
                (sum_ncGamma_le L B q0 (fun r hr => (hactive_props r hr).1) hq0_lo)
                (mul_nonneg (by positivity) (ncBeta_nonneg V x L))
      have hl_sum : ‖e * (∑ n ∈ I_high, term n)‖ ≤
          (8 * ((1 / 2 : ℝ) ^ q0)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
        rw [hhigh_eq, Finset.mul_sum]
        calc ‖∑ r ∈ R_active, e * (∑ n ∈ F_dyad r, term n)‖
            ≤ ∑ r ∈ R_active, ‖e * (∑ n ∈ F_dyad r, term n)‖ := norm_sum_le _ _
          _ ≤ ∑ r ∈ R_active, ncGamma L r * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) := by
              refine Finset.sum_le_sum fun r hr => ?_
              simpa [mul_assoc] using (hactive_props r hr).2.2.2
          _ = (∑ r ∈ R_active, ncGamma L r) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (8 * ((1 / 2 : ℝ) ^ q0)) * ((2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
              mul_le_mul_of_nonneg_right
                (sum_ncGamma_le L B q0 (fun r hr => (hactive_props r hr).1) hq0_lo)
                (mul_nonneg (by positivity) (ncBeta_nonneg V x L))
      linarith
    refine ⟨?_, ?_⟩
    · have hhigh0 : ‖(∑ n ∈ I_high, term n) * e‖ + ‖e * (∑ n ∈ I_high, term n)‖ ≤
          2 * 8 * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by
        have h := hhigh_bound 0 (fun r hr => by
          have h1 := (hactive_props r hr).2.1
          have h2 : L ≤ r_cut := (by linarith [hrL_quad L] : L ≤ r_L L).trans (le_max_left _ _)
          omega)
        simpa using h
      have hlow_r : ‖(∑ n ∈ I_low, term n) * e‖ ≤
          (r_cut : ℝ) * (2 : ℝ) ^ (k - 1) * ncBeta V x L :=
        calc ‖(∑ n ∈ I_low, term n) * e‖
            ≤ ‖∑ n ∈ I_low, term n‖ * ‖e‖ := norm_mul_le _ _
          _ ≤ ‖∑ n ∈ I_low, term n‖ * 1 := mul_le_mul_of_nonneg_left he_le1 (norm_nonneg _)
          _ ≤ (r_cut : ℝ) * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by simpa using hlow_norm
      have hlow_l : ‖e * (∑ n ∈ I_low, term n)‖ ≤
          (r_cut : ℝ) * (2 : ℝ) ^ (k - 1) * ncBeta V x L :=
        calc ‖e * (∑ n ∈ I_low, term n)‖
            ≤ ‖e‖ * ‖∑ n ∈ I_low, term n‖ := norm_mul_le _ _
          _ ≤ 1 * ‖∑ n ∈ I_low, term n‖ := mul_le_mul_of_nonneg_right he_le1 (norm_nonneg _)
          _ ≤ (r_cut : ℝ) * (2 : ℝ) ^ (k - 1) * ncBeta V x L := by simpa using hlow_norm
      rw [hAB_split, add_mul, mul_add]
      have hnr := norm_add_le ((∑ n ∈ I_low, term n) * e) ((∑ n ∈ I_high, term n) * e)
      have hnl := norm_add_le (e * (∑ n ∈ I_low, term n)) (e * (∑ n ∈ I_high, term n))
      linarith
    · intro q0 hNcut_A hq0_A
      have hlow_empty : I_low = ∅ := by
        ext n
        simp only [I_low, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        rintro ⟨hnA, _⟩
        exact hNcut_A.trans hnA
      have hq0_active : ∀ r ∈ R_active, L + 4 * q0 ≤ r := by
        intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨n₀, hn₀⟩
        rcases Finset.mem_filter.mp hn₀ with ⟨hn₀_high, hn₀_log⟩
        have hn₀A : A ≤ n₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₀_high).1).1
        have hn₀_hi : n₀ < 2 ^ (r + 1) := hn₀_log ▸ Nat.lt_pow_succ_log_self (by norm_num) n₀
        have hlt : 2 ^ (L + 4 * q0) < 2 ^ (r + 1) := lt_of_le_of_lt (hq0_A.trans hn₀A) hn₀_hi
        by_contra hnot
        have hge : 2 ^ (r + 1) ≤ 2 ^ (L + 4 * q0) :=
          Nat.pow_le_pow_right (by omega) (not_le.mp hnot)
        omega
      rw [hAB_split, hlow_empty, Finset.sum_empty, zero_add]
      exact hhigh_bound q0 hq0_active
  have hfull_interval_le : ∀ (A B : ℕ) (Q : Polynomial ℝ) (b : ℕ → ℝ),
      (∀ L : ℕ, 0 ≤ b L) → Summable b →
      (∀ L : ℕ, ∑ p_pair ∈ validPairs k,
        (‖(∑ n ∈ Finset.Icc A B,
            (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) * e‖ +
         ‖e * (∑ n ∈ Finset.Icc A B,
            (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair)‖) ≤ b L) →
      ‖(∑ n ∈ Finset.Icc A B,
          (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncDeltaTerm V P x (n : ℤ)) * e‖ +
      ‖e * (∑ n ∈ Finset.Icc A B,
          (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncDeltaTerm V P x (n : ℤ))‖ ≤
        ∑' L : ℕ, b L := by
    intro A B Q b hb_nn hb_sum hb_le
    let S_full : VNAElem V.M := ∑ n ∈ Finset.Icc A B,
      (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncDeltaTerm V P x (n : ℤ)
    let S_LP : ℕ → (Fin k × Finset (Fin k)) → VNAElem V.M := fun L p_pair =>
      ∑ n ∈ Finset.Icc A B,
        (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair
    let T_seq : ℕ → VNAElem V.M := fun M =>
      ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, S_LP L p_pair
    have hT_tendsto : Tendsto T_seq atTop (𝓝 S_full) := by
      have hcomm : ∀ M : ℕ, T_seq M = ∑ n ∈ Finset.Icc A B,
          (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) •
            (∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ncW V P x L (n : ℤ) p_pair) := by
        intro M
        dsimp only [T_seq, S_LP]
        calc ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ∑ n ∈ Finset.Icc A B,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair
            = ∑ L ∈ Finset.range M, ∑ n ∈ Finset.Icc A B, ∑ p_pair ∈ validPairs k,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair :=
                Finset.sum_congr rfl fun L _ => Finset.sum_comm
          _ = ∑ n ∈ Finset.Icc A B, ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair :=
                Finset.sum_comm
          _ = ∑ n ∈ Finset.Icc A B, (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) •
              (∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ncW V P x L (n : ℤ) p_pair) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun L _ => (Finset.smul_sum).symm
      have hcomm_fun : T_seq = fun M => ∑ n ∈ Finset.Icc A B,
          (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) •
            (∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ncW V P x L (n : ℤ) p_pair) :=
        funext hcomm
      rw [hcomm_fun]
      have hfin_sum : ∀ I : Finset ℕ,
          Tendsto (fun M : ℕ => ∑ n ∈ I,
            (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) •
              (∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ncW V P x L (n : ℤ) p_pair))
            atTop (𝓝 (∑ n ∈ I,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncDeltaTerm V P x (n : ℤ))) := by
        intro I
        induction I using Finset.cons_induction with
        | empty => simp
        | cons n s _ ih =>
            simp only [Finset.sum_cons]
            exact ((tendsto_ncDeltaTerm_expansion V P hx (n : ℤ)).const_smul _).add ih
      exact hfin_sum (Finset.Icc A B)
    have hnorm_tendsto : Tendsto (fun M : ℕ => ‖T_seq M * e‖ + ‖e * T_seq M‖)
        atTop (𝓝 (‖S_full * e‖ + ‖e * S_full‖)) :=
      ((hT_tendsto.mul_const e).norm).add ((hT_tendsto.const_mul e).norm)
    refine le_of_tendsto' hnorm_tendsto fun M => ?_
    have hM_le : ‖T_seq M * e‖ + ‖e * T_seq M‖ ≤ ∑ L ∈ Finset.range M, b L := by
      dsimp only [T_seq]
      rw [Finset.sum_mul, Finset.mul_sum]
      have hnr : ‖∑ L ∈ Finset.range M, (∑ p_pair ∈ validPairs k, S_LP L p_pair) * e‖ ≤
          ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ‖S_LP L p_pair * e‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
        rw [Finset.sum_mul]
        exact norm_sum_le _ _
      have hnl : ‖∑ L ∈ Finset.range M, e * (∑ p_pair ∈ validPairs k, S_LP L p_pair)‖ ≤
          ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ‖e * S_LP L p_pair‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
        rw [Finset.mul_sum]
        exact norm_sum_le _ _
      have hsum_pair : (∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ‖S_LP L p_pair * e‖) +
          (∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k, ‖e * S_LP L p_pair‖) =
          ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k,
            (‖S_LP L p_pair * e‖ + ‖e * S_LP L p_pair‖) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L _ => (Finset.sum_add_distrib).symm
      calc ‖∑ L ∈ Finset.range M, (∑ p_pair ∈ validPairs k, S_LP L p_pair) * e‖ +
            ‖∑ L ∈ Finset.range M, e * (∑ p_pair ∈ validPairs k, S_LP L p_pair)‖
          ≤ ∑ L ∈ Finset.range M, ∑ p_pair ∈ validPairs k,
              (‖S_LP L p_pair * e‖ + ‖e * S_LP L p_pair‖) := by
              linarith
        _ ≤ ∑ L ∈ Finset.range M, b L := Finset.sum_le_sum fun L _ => hb_le L
    exact hM_le.trans (hb_sum.sum_le_tsum (Finset.range M) (fun L _ => hb_nn L))
  refine ⟨e, he_proj, he_tau, fun d => ?_⟩
  let b_dom : ℕ → ℝ := fun L =>
    ((validPairs k).card : ℝ) * 2 * ((m0 + 2 + r_star d + 8 : ℕ) : ℝ) *
      (2 : ℝ) ^ (k - 1) * (((L : ℝ) + 1) * ncBeta V x L)
  have hb_dom_nn : ∀ L : ℕ, 0 ≤ b_dom L := fun L => by
    dsimp only [b_dom]
    exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (ncBeta_nonneg V x L))
  have hb_dom_sum : Summable b_dom :=
    (ncBeta_summable_weighted V hx).mul_left _
  have hrcut_le_lin : ∀ L : ℕ,
      (((max (r_L L) (r_star d) : ℕ) : ℝ) + 8) ≤
        ((m0 + 2 + r_star d + 8 : ℕ) : ℝ) * ((L : ℝ) + 1) := by
    intro L
    have hnat : max (r_L L) (r_star d) + 8 ≤ (m0 + 2 + r_star d + 8) * (L + 1) := by
      have h1 := hrL_ub L
      have h2 : max (r_L L) (r_star d) ≤ 2 * L + m0 + 2 + r_star d := by omega
      nlinarith
    exact_mod_cast hnat
  have hdom_major : ∀ (L A B : ℕ), 1 ≤ A → A ≤ B →
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ∑ p_pair ∈ validPairs k,
          (‖(∑ n ∈ Finset.Icc A B,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) * e‖ +
           ‖e * (∑ n ∈ Finset.Icc A B,
              (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair)‖) ≤
          b_dom L := by
    intro L A B hA1 hAB Q hQ
    calc ∑ p_pair ∈ validPairs k, _
        ≤ ∑ _ ∈ validPairs k,
            (2 * (((max (r_L L) (r_star d) : ℕ) : ℝ) + 8) * (2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
          Finset.sum_le_sum fun p_pair hp_pair =>
            (hshell_interval d L A B hA1 hAB p_pair hp_pair Q hQ).1
      _ = ((validPairs k).card : ℝ) *
            (2 * (((max (r_L L) (r_star d) : ℕ) : ℝ) + 8) * (2 : ℝ) ^ (k - 1) * ncBeta V x L) := by simp
      _ ≤ b_dom L := by
          dsimp only [b_dom]
          have h1 := hrcut_le_lin L
          have hfac_nn : 0 ≤ ((validPairs k).card : ℝ) * 2 * (2 : ℝ) ^ (k - 1) * ncBeta V x L :=
            mul_nonneg (by positivity) (ncBeta_nonneg V x L)
          calc ((validPairs k).card : ℝ) *
                (2 * (((max (r_L L) (r_star d) : ℕ) : ℝ) + 8) * (2 : ℝ) ^ (k - 1) * ncBeta V x L)
              = (((validPairs k).card : ℝ) * 2 * (2 : ℝ) ^ (k - 1) * ncBeta V x L) *
                  (((max (r_L L) (r_star d) : ℕ) : ℝ) + 8) := by ring
            _ ≤ (((validPairs k).card : ℝ) * 2 * (2 : ℝ) ^ (k - 1) * ncBeta V x L) *
                  (((m0 + 2 + r_star d + 8 : ℕ) : ℝ) * ((L : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left h1 hfac_nn
            _ = _ := by ring
  have hcauchy_d : ∀ δ : ℝ, 0 < δ → ∃ R0 : ℕ, 1 ≤ R0 ∧
      ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
        ‖(HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1) * e‖ +
          ‖e * (HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1)‖ < δ := by
    intro δ hδ
    have hlim_b : Tendsto (fun N : ℕ => ∑ L ∈ Finset.range N, b_dom L)
        atTop (𝓝 (∑' L : ℕ, b_dom L)) :=
      hb_dom_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hlim_b
    obtain ⟨L0, hL0⟩ := hlim_b (δ / 2) (half_pos hδ)
    have htail_b : (∑' m : ℕ, b_dom (m + L0)) < δ / 2 := by
      have hdist := hL0 L0 (le_refl L0)
      rw [Real.dist_eq, abs_sub_comm] at hdist
      have h1 := le_abs_self ((∑' L : ℕ, b_dom L) - (∑ L ∈ Finset.range L0, b_dom L))
      have h2 := hb_dom_sum.sum_add_tsum_nat_add L0
      linarith
    let C_pref : ℝ := ∑ L ∈ Finset.range L0,
      ((validPairs k).card : ℝ) * (2 * 8 * (2 : ℝ) ^ (k - 1) * ncBeta V x L)
    have hq0_tendsto : Tendsto (fun q0 : ℕ => C_pref * ((1 / 2 : ℝ) ^ q0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C_pref
    rw [Metric.tendsto_atTop] at hq0_tendsto
    obtain ⟨q0, hq0_spec⟩ := hq0_tendsto (δ / 2) (half_pos hδ)
    have hpref_lt : C_pref * ((1 / 2 : ℝ) ^ q0) < δ / 2 := by
      have h1 := hq0_spec q0 (le_refl q0)
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    let r1 : ℕ := max (2 * L0 + m0 + 2 + r_star d) (L0 + 4 * q0)
    let R0 : ℕ := 2 ^ r1
    refine ⟨R0, Nat.one_le_two_pow, fun R1 R2 hR01 hR12 Q hQ => ?_⟩
    by_cases hR_eq : R1 = R2
    · subst hR_eq
      simpa using hδ
    · have hR_lt : R1 < R2 := lt_of_le_of_ne hR12 hR_eq
      have hdiff_eq : HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1 =
          ∑ n ∈ Finset.Icc (R1 + 1) R2,
            (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncDeltaTerm V P x (n : ℤ) := by
        unfold HNCPlusMod
        have hdisj : Disjoint (Finset.Icc 1 R1) (Finset.Icc (R1 + 1) R2) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          have := (Finset.mem_Icc.mp hn1).2
          have := (Finset.mem_Icc.mp hn2).1
          omega
        have hunion : Finset.Icc 1 R1 ∪ Finset.Icc (R1 + 1) R2 = Finset.Icc 1 R2 := by
          ext n
          simp only [Finset.mem_union, Finset.mem_Icc]
          have : 1 ≤ R0 := Nat.one_le_two_pow
          omega
        rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hdiff_eq]
      let b_cauchy : ℕ → ℝ := fun L =>
        if L < L0 then
          ((validPairs k).card : ℝ) * (2 * 8 * (2 : ℝ) ^ (k - 1) * ncBeta V x L) *
            ((1 / 2 : ℝ) ^ q0)
        else b_dom L
      have hbc_nn : ∀ L : ℕ, 0 ≤ b_cauchy L := by
        intro L
        dsimp only [b_cauchy]
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (ncBeta_nonneg V x L))) (by positivity)
        · exact hb_dom_nn L
      have hbc_sum : Summable b_cauchy := by
        rw [← summable_nat_add_iff L0]
        have heq : (fun m : ℕ => b_cauchy (m + L0)) = (fun m : ℕ => b_dom (m + L0)) := by
          ext m
          have hnot : ¬ (m + L0 < L0) := by omega
          simp [b_cauchy, hnot]
        rw [heq, summable_nat_add_iff L0]
        exact hb_dom_sum
      have hbc_major : ∀ L : ℕ,
          ∑ p_pair ∈ validPairs k,
            (‖(∑ n ∈ Finset.Icc (R1 + 1) R2,
                (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair) * e‖ +
             ‖e * (∑ n ∈ Finset.Icc (R1 + 1) R2,
                (K (n : ℤ) * ePhase (Q.eval (n : ℝ))) • ncW V P x L (n : ℤ) p_pair)‖) ≤
            b_cauchy L := by
        intro L
        dsimp only [b_cauchy]
        split_ifs with hL_lt
        · have hrcut_r1 : max (r_L L) (r_star d) ≤ r1 := by
            have h1 := hrL_ub L
            have h2 : max (r_L L) (r_star d) ≤ 2 * L0 + m0 + 2 + r_star d := by omega
            exact h2.trans (le_max_left _ _)
          have hNcut_A : 2 ^ (max (r_L L) (r_star d)) ≤ R1 + 1 :=
            ((Nat.pow_le_pow_right (by omega) hrcut_r1).trans hR01).trans (Nat.le_succ R1)
          have hq0_r1 : L + 4 * q0 ≤ r1 :=
            (by omega : L + 4 * q0 ≤ L0 + 4 * q0).trans (le_max_right _ _)
          have hq0_A : 2 ^ (L + 4 * q0) ≤ R1 + 1 :=
            ((Nat.pow_le_pow_right (by omega) hq0_r1).trans hR01).trans (Nat.le_succ R1)
          calc ∑ p_pair ∈ validPairs k, _
              ≤ ∑ _ ∈ validPairs k,
                  (2 * (8 * ((1 / 2 : ℝ) ^ q0)) * (2 : ℝ) ^ (k - 1) * ncBeta V x L) :=
                Finset.sum_le_sum fun p_pair hp_pair =>
                  (hshell_interval d L (R1 + 1) R2 (by omega) (by omega) p_pair hp_pair Q hQ).2
                    q0 hNcut_A hq0_A
            _ = ((validPairs k).card : ℝ) *
                  (2 * 8 * (2 : ℝ) ^ (k - 1) * ncBeta V x L) * ((1 / 2 : ℝ) ^ q0) := by
                simp
                ring
        · exact hdom_major L (R1 + 1) R2 (by omega) (by omega) Q hQ
      have hle_tsum := hfull_interval_le (R1 + 1) R2 Q b_cauchy hbc_nn hbc_sum hbc_major
      have htsum_split : (∑' L : ℕ, b_cauchy L) =
          C_pref * ((1 / 2 : ℝ) ^ q0) + ∑' m : ℕ, b_dom (m + L0) := by
        rw [← hbc_sum.sum_add_tsum_nat_add L0]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun L hL => ?_
          have hlt : L < L0 := Finset.mem_range.mp hL
          simp [b_cauchy, hlt]
        · congr 1
          ext m
          have hnot : ¬ (m + L0 < L0) := by omega
          simp [b_cauchy, hnot]
      linarith
  have htendsto_d : ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
      ∃ Lpr Lpl : VNAElem V.M,
        Tendsto (fun R => HNCPlusMod V P K x Q R * e) atTop (𝓝 Lpr) ∧
        Tendsto (fun R => e * HNCPlusMod V P K x Q R) atTop (𝓝 Lpl) := by
    intro Q hQ
    have hcau_r : CauchySeq (fun R : ℕ => HNCPlusMod V P K x Q R * e) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨R0, _, hR0⟩ := hcauchy_d δ hδ
      refine ⟨R0, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · have h := hR0 m n hm hmn Q hQ
        rw [norm_sub_rev, ← sub_mul]
        linarith [norm_nonneg (e * (HNCPlusMod V P K x Q n - HNCPlusMod V P K x Q m))]
      · have h := hR0 n m hn hnm Q hQ
        rw [← sub_mul]
        linarith [norm_nonneg (e * (HNCPlusMod V P K x Q m - HNCPlusMod V P K x Q n))]
    have hcau_l : CauchySeq (fun R : ℕ => e * HNCPlusMod V P K x Q R) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨R0, _, hR0⟩ := hcauchy_d δ hδ
      refine ⟨R0, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · have h := hR0 m n hm hmn Q hQ
        rw [norm_sub_rev, ← mul_sub]
        linarith [norm_nonneg ((HNCPlusMod V P K x Q n - HNCPlusMod V P K x Q m) * e)]
      · have h := hR0 n m hn hnm Q hQ
        rw [← mul_sub]
        linarith [norm_nonneg ((HNCPlusMod V P K x Q m - HNCPlusMod V P K x Q n) * e)]
    obtain ⟨Lpr, hpr⟩ := cauchySeq_tendsto_of_complete hcau_r
    obtain ⟨Lpl, hpl⟩ := cauchySeq_tendsto_of_complete hcau_l
    exact ⟨Lpr, Lpl, hpr, hpl⟩
  refine ⟨hcauchy_d, htendsto_d, ⟨∑' L : ℕ, b_dom L, fun R hR1 Q hQ => ?_⟩⟩
  unfold HNCPlusMod
  exact hfull_interval_le 1 R Q b_dom hb_dom_nn hb_dom_sum
    (fun L => hdom_major L 1 R (le_refl 1) hR1 Q hQ)

/-! ### 5. Unnormalized `HNCPlusMod`, Reflection to `HNCMinusMod`, and Theorems 1.5(a)–(c) -/

private lemma ncSymModulus_smul_real (V : FilteredFiniteVNA H)
    {c : ℝ} (hc : 0 ≤ c) (y : VNAElem V.M) (m : ℕ) :
    ncSymModulus V ((c : ℂ) • y) m = c * ncSymModulus V y m := by
  unfold ncSymModulus
  have h1 : (c : ℂ) • y - V.E_filt (m : ℤ) ((c : ℂ) • y) =
      (c : ℂ) • (y - V.E_filt (m : ℤ) y) := by
    rw [map_smul, smul_sub]
  have h2 : V.E_filt (-(m : ℤ)) ((c : ℂ) • y) - V.E_tail ((c : ℂ) • y) =
      (c : ℂ) • (V.E_filt (-(m : ℤ)) y - V.E_tail y) := by
    rw [map_smul, map_smul, smul_sub]
  rw [h1, h2, norm_smul_vna, norm_smul_vna, Complex.norm_real, Real.norm_of_nonneg hc]
  ring

/-- General positive one-sided Theorem 1.5(a)–(b) via scaling normalization. -/
private lemma theorem_1_5_ab_plus (V : FilteredFiniteVNA H)
    {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ} (hP : IsAdmissiblePoly P)
    {K : ℤ → ℂ} {CK : ℝ} (hK : IsSizeOneKernel K CK)
    {x : Fin k → VNAElem V.M} (hx : ∀ j, InNCLogDini V (x j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : VNAElem V.M, IsStarProjection e ∧ (V.τ (1 - e)).re < ε ∧
      ∀ d : ℕ,
        (∀ δ : ℝ, 0 < δ → ∃ R0 : ℕ, 1 ≤ R0 ∧
          ∀ R1 R2 : ℕ, R0 ≤ R1 → R1 ≤ R2 → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
            ‖(HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1) * e‖ +
              ‖e * (HNCPlusMod V P K x Q R2 - HNCPlusMod V P K x Q R1)‖ < δ) ∧
        (∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ∃ Lpr Lpl : VNAElem V.M,
            Tendsto (fun R => HNCPlusMod V P K x Q R * e) atTop (𝓝 Lpr) ∧
            Tendsto (fun R => e * HNCPlusMod V P K x Q R) atTop (𝓝 Lpl)) ∧
        (∃ B : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
          ‖HNCPlusMod V P K x Q R * e‖ + ‖e * HNCPlusMod V P K x Q R‖ ≤ B) := by
  by_cases hzero : CK = 0 ∨ ∃ j : Fin k, ncLogDiniNorm V (x j) = 0
  · have hH0 : ∀ (Q : Polynomial ℝ) (R : ℕ), HNCPlusMod V P K x Q R = 0 := by
      intro Q R
      unfold HNCPlusMod
      refine Finset.sum_eq_zero fun n hn => ?_
      rcases hzero with hCK0 | ⟨j₀, hj₀⟩
      · have hn_ne : (n : ℤ) ≠ 0 := by
          have := (Finset.mem_Icc.mp hn).1
          omega
        have hKn : ‖K (n : ℤ)‖ ≤ 0 := by
          have h1 := hK.2 (n : ℤ) hn_ne
          simpa [hCK0] using h1
        have hK0 : K (n : ℤ) = 0 := norm_le_zero_iff.mp hKn
        simp [hK0]
      · have hxj0 : x j₀ = 0 := by
          have h1 : ‖x j₀‖ ≤ ncLogDiniNorm V (x j₀) := ncLogDiniNorm_ge_norm V
          rw [hj₀] at h1
          exact norm_le_zero_iff.mp h1
        have hdel0 : ncDeltaTerm V P x (n : ℤ) = 0 := by
          unfold ncDeltaTerm
          have hp1 : orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) (n : ℤ)) (x j)) = 0 :=
            orderedProd_eq_zero _ j₀ (by simp [hxj0])
          have hp2 : orderedProd (fun j =>
              iterStarAlgEquiv V.α (evalInt (P j) (n : ℤ)) (V.E_tail (x j))) = 0 :=
            orderedProd_eq_zero _ j₀ (by simp [hxj0])
          rw [hp1, hp2, sub_self]
        simp [hdel0]
    refine ⟨1, isStarProjection_one_vna V.M, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    · simpa using hε
    · intro δ hδ
      refine ⟨1, le_refl 1, fun R1 R2 _ _ Q _ => ?_⟩
      simpa [hH0] using hδ
    · intro Q _
      refine ⟨0, 0, ?_, ?_⟩ <;> simp [hH0]
    · exact ⟨0, fun R _ Q _ => by simp [hH0]⟩
  · push Not at hzero
    rcases hzero with ⟨hCK_ne, hs_ne⟩
    have hCK_pos : 0 < CK := lt_of_le_of_ne hK.1 (Ne.symm hCK_ne)
    let s : Fin k → ℝ := fun j => ncLogDiniNorm V (x j)
    have hs_pos : ∀ j : Fin k, 0 < s j := fun j =>
      lt_of_le_of_ne ((norm_nonneg (x j)).trans (ncLogDiniNorm_ge_norm V)) (Ne.symm (hs_ne j))
    let K' : ℤ → ℂ := fun n => ((CK⁻¹ : ℝ) : ℂ) * K n
    let x' : Fin k → VNAElem V.M := fun j => (((s j)⁻¹ : ℝ) : ℂ) • x j
    let S_tot : ℝ := CK * ∏ j : Fin k, s j
    have hS_pos : 0 < S_tot := mul_pos hCK_pos (Finset.prod_pos fun j _ => hs_pos j)
    have hK'1 : IsSizeOneKernel K' 1 := by
      refine ⟨zero_le_one, fun n hn => ?_⟩
      dsimp only [K']
      have hCK_inv_nn : 0 ≤ CK⁻¹ := inv_nonneg.mpr (le_of_lt hCK_pos)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCK_inv_nn]
      calc CK⁻¹ * ‖K n‖
          ≤ CK⁻¹ * (CK / |(n : ℝ)|) :=
            mul_le_mul_of_nonneg_left (hK.2 n hn) hCK_inv_nn
        _ = 1 / |(n : ℝ)| := by field_simp [ne_of_gt hCK_pos]
    have hx' : ∀ j : Fin k, InNCLogDini V (x' j) := by
      intro j
      unfold InNCLogDini
      have hsj_inv_nn : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (le_of_lt (hs_pos j))
      have heq : (fun L : ℕ => ((L : ℝ) + 1) * ncSymModulus V (x' j) (2 ^ L)) =
          (fun L : ℕ => (s j)⁻¹ * (((L : ℝ) + 1) * ncSymModulus V (x j) (2 ^ L))) := by
        ext L
        dsimp only [x']
        rw [ncSymModulus_smul_real V hsj_inv_nn (x j) (2 ^ L)]
        ring
      rw [heq]
      exact (hx j).mul_left (s j)⁻¹
    have hx'_norm : ∀ j : Fin k, ncLogDiniNorm V (x' j) ≤ 1 := by
      intro j
      unfold ncLogDiniNorm
      dsimp only [x']
      have hsj_inv_nn : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (le_of_lt (hs_pos j))
      rw [norm_smul_vna, Complex.norm_real, Real.norm_of_nonneg hsj_inv_nn]
      have heq : (∑' L : ℕ, ((L : ℝ) + 1) * ncSymModulus V ((((s j)⁻¹ : ℝ) : ℂ) • x j) (2 ^ L)) =
          (s j)⁻¹ * ∑' L : ℕ, ((L : ℝ) + 1) * ncSymModulus V (x j) (2 ^ L) := by
        have hfun : (fun L : ℕ => ((L : ℝ) + 1) *
            ncSymModulus V ((((s j)⁻¹ : ℝ) : ℂ) • x j) (2 ^ L)) =
            (fun L : ℕ => (s j)⁻¹ * (((L : ℝ) + 1) * ncSymModulus V (x j) (2 ^ L))) := by
          ext L
          rw [ncSymModulus_smul_real V hsj_inv_nn (x j) (2 ^ L)]
          ring
        rw [hfun, tsum_mul_left]
      rw [heq]
      have hcalc : (s j)⁻¹ * ‖x j‖ + (s j)⁻¹ *
          (∑' L : ℕ, ((L : ℝ) + 1) * ncSymModulus V (x j) (2 ^ L)) = (s j)⁻¹ * s j := by
        dsimp only [s, ncLogDiniNorm]
        ring
      rw [hcalc, inv_mul_cancel₀ (ne_of_gt (hs_pos j))]
    have hH_scale : ∀ (Q : Polynomial ℝ) (R : ℕ),
        HNCPlusMod V P K x Q R = (S_tot : ℂ) • HNCPlusMod V P K' x' Q R := by
      intro Q R
      have hx_recover : ∀ j : Fin k, x j = (s j : ℂ) • x' j := by
        intro j
        dsimp only [x']
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (hs_pos j)),
          Complex.ofReal_one, one_smul]
      have hK_recover : ∀ n : ℤ, K n = (CK : ℂ) * K' n := by
        intro n
        dsimp only [K']
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hCK_pos),
          Complex.ofReal_one, one_mul]
      have hdel_scale : ∀ n : ℤ,
          ncDeltaTerm V P x n = (∏ j : Fin k, (s j : ℂ)) • ncDeltaTerm V P x' n := by
        intro n
        unfold ncDeltaTerm
        have hp1 : orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (x j)) =
            (∏ j : Fin k, (s j : ℂ)) •
              orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (x' j)) := by
          conv_lhs => arg 1; ext j; rw [hx_recover j, map_smul]
          exact orderedProd_smul _ _
        have hp2 : orderedProd (fun j =>
            iterStarAlgEquiv V.α (evalInt (P j) n) (V.E_tail (x j))) =
            (∏ j : Fin k, (s j : ℂ)) •
              orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) n) (V.E_tail (x' j))) := by
          conv_lhs => arg 1; ext j; rw [hx_recover j, map_smul, map_smul]
          exact orderedProd_smul _ _
        rw [hp1, hp2, smul_sub]
      unfold HNCPlusMod
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hK_recover (n : ℤ), hdel_scale (n : ℤ), smul_smul, smul_smul]
      congr 1
      dsimp only [S_tot]
      push_cast
      ring
    obtain ⟨e, he_proj, he_tau, hd_norm⟩ :=
      theorem_1_5_ab_plus_norm V hk hP hK'1 hx' hx'_norm hε
    refine ⟨e, he_proj, he_tau, fun d => ?_⟩
    obtain ⟨hcau_n, htend_n, ⟨B', hB'_n⟩⟩ := hd_norm d
    have hnorm_scale : ∀ A : VNAElem V.M,
        ‖((S_tot : ℂ) • A) * e‖ + ‖e * ((S_tot : ℂ) • A)‖ =
          S_tot * (‖A * e‖ + ‖e * A‖) := by
      intro A
      rw [smul_mul_assoc, mul_smul_comm, norm_smul_vna, norm_smul_vna, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hS_pos), mul_add]
    refine ⟨?_, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨R0, hR0, hR0_bd⟩ := hcau_n (δ / S_tot) (div_pos hδ hS_pos)
      refine ⟨R0, hR0, fun R1 R2 h1 h2 Q hQ => ?_⟩
      rw [hH_scale Q R2, hH_scale Q R1, ← smul_sub, hnorm_scale]
      have hlt := hR0_bd R1 R2 h1 h2 Q hQ
      calc S_tot * (‖(HNCPlusMod V P K' x' Q R2 - HNCPlusMod V P K' x' Q R1) * e‖ +
            ‖e * (HNCPlusMod V P K' x' Q R2 - HNCPlusMod V P K' x' Q R1)‖)
          < S_tot * (δ / S_tot) := mul_lt_mul_of_pos_left hlt hS_pos
        _ = δ := mul_div_cancel₀ δ (ne_of_gt hS_pos)
    · intro Q hQ
      obtain ⟨Lpr, Lpl, hpr, hpl⟩ := htend_n Q hQ
      refine ⟨(S_tot : ℂ) • Lpr, (S_tot : ℂ) • Lpl, ?_, ?_⟩
      · simpa only [hH_scale, smul_mul_assoc] using hpr.const_smul (S_tot : ℂ)
      · simpa only [hH_scale, mul_smul_comm] using hpl.const_smul (S_tot : ℂ)
    · refine ⟨S_tot * B', fun R hR1 Q hQ => ?_⟩
      rw [hH_scale Q R, hnorm_scale]
      exact mul_le_mul_of_nonneg_left (hB'_n R hR1 Q hQ) (le_of_lt hS_pos)

/-- **Theorem 1.5(a)–(b):** Simultaneous all-degree noncommutative multilinear polynomial
Carleson two-sided almost uniform Cauchy convergence and maximal finiteness on a single
projection `e ∈ 𝒫(ℳ)` with `τ(1 - e) < ε`. -/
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
          ‖HNCMinusMod V P K x Q R * e‖ + ‖e * HNCMinusMod V P K x Q R‖ ≤ B) := by
  let P_neg : Fin k → Polynomial ℚ := fun j => (P j).comp (-Polynomial.X)
  let K_neg : ℤ → ℂ := fun m => K (-m)
  let Q_neg : Polynomial ℝ → Polynomial ℝ := fun Q => Q.comp (-Polynomial.X)
  have heval_Pneg : ∀ (j : Fin k) (m : ℤ), evalInt (P_neg j) m = evalInt (P j) (-m) := by
    intro j m
    unfold evalInt
    dsimp only [P_neg]
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Int.cast_neg]
  have hP_neg : IsAdmissiblePoly P_neg := by
    refine ⟨?_, ?_, ?_⟩
    · intro j n
      obtain ⟨z, hz⟩ := hP.1 j (-n)
      refine ⟨z, ?_⟩
      dsimp only [P_neg]
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← Int.cast_neg]
      exact hz
    · intro j
      dsimp only [P_neg]
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      exact hP.2.1 j
    · intro i j hij
      have hsub : P_neg i - P_neg j = (P i - P j).comp (-Polynomial.X) :=
        Polynomial.sub_comp.symm
      rw [hsub, Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      exact hP.2.2 i j hij
  have hK_neg : IsSizeOneKernel K_neg CK := by
    refine ⟨hK.1, fun n hn => ?_⟩
    have h1 := hK.2 (-n) (neg_ne_zero.mpr hn)
    simpa [K_neg, abs_neg] using h1
  have hMinus_eq : ∀ (Q : Polynomial ℝ) (R : ℕ),
      HNCMinusMod V P K x Q R = HNCPlusMod V P_neg K_neg x (Q_neg Q) R := by
    intro Q R
    unfold HNCMinusMod HNCPlusMod ncDeltaTerm
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [K_neg, Q_neg, heval_Pneg]
  have hQ_neg_deg : ∀ {Q : Polynomial ℝ} {d : ℕ}, Q.natDegree ≤ d → (Q_neg Q).natDegree ≤ d := by
    intro Q d hQ
    dsimp only [Q_neg]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hQ
  obtain ⟨e_pos, hep_proj, hep_tau, hd_pos⟩ :=
    theorem_1_5_ab_plus V hk hP hK hx (half_pos hε)
  obtain ⟨e_neg, hen_proj, hen_tau, hd_neg⟩ :=
    theorem_1_5_ab_plus V hk hP_neg hK_neg hx (half_pos hε)
  let e : VNAElem V.M := projMeetInVNA V.M e_pos e_neg
  have he_proj : IsStarProjection e := isStarProjection_projMeetInVNA V.M e_pos e_neg
  have he_tau : (V.τ (1 - e)).re < ε := by
    have hkap := (lemma_2_3_a V.toFiniteVNA).1 e_pos e_neg hep_proj hen_proj
    linarith
  have habs_pos : e_pos * e = e ∧ e * e_pos = e :=
    projMeetInVNA_absorb_left V.M (q := e_neg) hep_proj
  have habs_neg : e_neg * e = e ∧ e * e_neg = e :=
    projMeetInVNA_absorb_right V.M (p := e_pos) hen_proj
  obtain ⟨habs_pos_l, habs_pos_r⟩ := habs_pos
  obtain ⟨habs_neg_l, habs_neg_r⟩ := habs_neg
  have hle_pos : ∀ A : VNAElem V.M, ‖A * e‖ + ‖e * A‖ ≤ ‖A * e_pos‖ + ‖e_pos * A‖ := by
    intro A
    obtain ⟨hr, hl⟩ := norm_mul_le_of_absorb he_proj habs_pos_l habs_pos_r A
    linarith
  have hle_neg : ∀ A : VNAElem V.M, ‖A * e‖ + ‖e * A‖ ≤ ‖A * e_neg‖ + ‖e_neg * A‖ := by
    intro A
    obtain ⟨hr, hl⟩ := norm_mul_le_of_absorb he_proj habs_neg_l habs_neg_r A
    linarith
  refine ⟨e, he_proj, he_tau, fun d => ?_⟩
  obtain ⟨hcau_p, htend_p, ⟨Bp, hBp⟩⟩ := hd_pos d
  obtain ⟨hcau_n, htend_n, ⟨Bn, hBn⟩⟩ := hd_neg d
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨R0_p, hR0_p1, hR0_p⟩ := hcau_p δ hδ
    obtain ⟨R0_n, _, hR0_n⟩ := hcau_n δ hδ
    refine ⟨max R0_p R0_n, hR0_p1.trans (le_max_left _ _), fun R1 R2 h1 h2 Q hQ => ?_⟩
    refine ⟨?_, ?_⟩
    · exact (hle_pos _).trans_lt (hR0_p R1 R2 ((le_max_left _ _).trans h1) h2 Q hQ)
    · rw [hMinus_eq Q R2, hMinus_eq Q R1]
      exact (hle_neg _).trans_lt
        (hR0_n R1 R2 ((le_max_right _ _).trans h1) h2 (Q_neg Q) (hQ_neg_deg hQ))
  · intro Q hQ
    obtain ⟨Lpr, Lpl, hpr, hpl⟩ := htend_p Q hQ
    obtain ⟨Lmr, Lml, hmr, hml⟩ := htend_n (Q_neg Q) (hQ_neg_deg hQ)
    refine ⟨⟨Lpr * e, e * Lpl, ?_, ?_⟩, ⟨Lmr * e, e * Lml, ?_, ?_⟩⟩
    · have h := hpr.mul_const e
      simpa only [mul_assoc, habs_pos_l] using h
    · have h := hpl.const_mul e
      simpa only [← mul_assoc, habs_pos_r] using h
    · have h := hmr.mul_const e
      simpa only [← hMinus_eq, mul_assoc, habs_neg_l] using h
    · have h := hml.const_mul e
      simpa only [← hMinus_eq, ← mul_assoc, habs_neg_r] using h
  · refine ⟨max Bp Bn, fun R hR1 Q hQ => ?_⟩
    refine ⟨?_, ?_⟩
    · exact ((hle_pos _).trans (hBp R hR1 Q hQ)).trans (le_max_left Bp Bn)
    · rw [hMinus_eq Q R]
      exact ((hle_neg _).trans (hBn R hR1 (Q_neg Q) (hQ_neg_deg hQ))).trans (le_max_right Bp Bn)

/-- **Theorem 1.5(c):** Raw noncommutative principal-value `k`-linear Hilbert transform
two-sided almost uniform convergence when `𝒯 = ℂ 1` and `K` is odd. -/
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
        Tendsto (fun R => e * HNCRaw V P K x R) atTop (𝓝 Ll)) := by
  have htail_const : ∀ j : Fin k, ∃ c : ℂ, V.E_tail (x j) = c • (1 : VNAElem V.M) := fun j =>
    htriv (V.E_tail (x j)) (V.isCondExp_tail.mem_sub (x j))
  choose c hc using htail_const
  let C_tail : VNAElem V.M := orderedProd (fun j : Fin k => c j • (1 : VNAElem V.M))
  have htail_prod : ∀ m : ℤ,
      orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) m) (V.E_tail (x j))) = C_tail := by
    intro m
    congr 1
    ext j
    rw [hc j, map_smul, map_one]
  have hePhase0 : ∀ t : ℝ, ePhase ((0 : Polynomial ℝ).eval t) = 1 := by
    intro t
    simp [ePhase]
  have hraw_eq_all : ∀ R : ℕ, HNCRaw V P K x R = HNCMod V P K x 0 R := by
    intro R
    simp only [HNCMod, HNCPlusMod, HNCMinusMod, HNCRaw, ncDeltaTerm, hePhase0, mul_one,
      htail_prod, smul_sub, Finset.sum_sub_distrib]
    have hcancel : (∑ n ∈ Finset.Icc 1 R, K (n : ℤ) • C_tail) +
        (∑ n ∈ Finset.Icc 1 R, K (-(n : ℤ)) • C_tail) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hKodd n hn1, neg_smul, add_neg_cancel]
    have hsub_add : ∀ A B S1 S2 : VNAElem V.M, (A - S1) + (B - S2) = (A + B) - (S1 + S2) := by
      intro A B S1 S2; abel
    rw [hsub_add, hcancel, sub_zero]
  refine ⟨fun R _ => hraw_eq_all R, ?_⟩
  obtain ⟨e, he_proj, he_tau, hd_all⟩ := theorem_1_5_ab V hk hP hK hx hε
  obtain ⟨hcauchy, htendsto, _⟩ := hd_all 0
  refine ⟨e, he_proj, he_tau, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨R0, hR0, hR12⟩ := hcauchy (δ / 2) (half_pos hδ)
    refine ⟨R0, hR0, fun R1 R2 h1 h2 => ?_⟩
    obtain ⟨hplus, hminus⟩ := hR12 R1 R2 h1 h2 0 (by simp)
    rw [hraw_eq_all R2, hraw_eq_all R1]
    have hsub : HNCMod V P K x 0 R2 - HNCMod V P K x 0 R1 =
        (HNCPlusMod V P K x 0 R2 - HNCPlusMod V P K x 0 R1) +
        (HNCMinusMod V P K x 0 R2 - HNCMinusMod V P K x 0 R1) := by
      simp only [HNCMod]
      abel
    rw [hsub, add_mul, mul_add]
    have hnr := norm_add_le ((HNCPlusMod V P K x 0 R2 - HNCPlusMod V P K x 0 R1) * e)
      ((HNCMinusMod V P K x 0 R2 - HNCMinusMod V P K x 0 R1) * e)
    have hnl := norm_add_le (e * (HNCPlusMod V P K x 0 R2 - HNCPlusMod V P K x 0 R1))
      (e * (HNCMinusMod V P K x 0 R2 - HNCMinusMod V P K x 0 R1))
    linarith
  · obtain ⟨⟨Lpr, Lpl, hpr, hpl⟩, ⟨Lmr, Lml, hmr, hml⟩⟩ := htendsto 0 (by simp)
    refine ⟨Lpr + Lmr, Lpl + Lml, ?_, ?_⟩
    · have h1 := hpr.add hmr
      simpa only [hraw_eq_all, HNCMod, add_mul] using h1
    · have h2 := hpl.add hml
      simpa only [hraw_eq_all, HNCMod, mul_add] using h2

/-- **Theorem 1.5(c) trivial-tail criterion:** If an `L²(ℳ, τ)`-dense set of finite-site
elements is trace-independent of `ℳ_{-K}` for large `K` (as holds for tensor spin chains
and the free Bernoulli shift on `L(𝔽_∞)`), then `𝒯 = ℂ 1`. -/
theorem theorem_1_5_c_trivial_tail_criterion (V : FilteredFiniteVNA H)
    (D : Set (VNAElem V.M))
    (hD_indep : ∀ y ∈ D, ∃ K : ℕ, ∀ z : VNAElem V.M, (z : H →L[ℂ] H) ∈ V.filt (-(K : ℤ)) →
      V.τ (z * y) = V.τ z * V.τ y)
    (hD_dense : ∀ x : VNAElem V.M, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D,
      (V.τ (star (x - y) * (x - y))).re < ε) :
    V.HasTrivialTail := by
  intro x hx
  refine ⟨V.τ x, ?_⟩
  let w : VNAElem V.M := x - V.τ x • (1 : VNAElem V.M)
  suffices hw0 : w = 0 from sub_eq_zero.mp hw0
  apply V.τ_faithful
  have hpos := V.τ_pos w
  set A : ℝ := (V.τ (star w * w)).re
  have hA0 : A = 0 := by
    by_contra hAne
    have hApos : 0 < A := lt_of_le_of_ne hpos.1 (Ne.symm hAne)
    obtain ⟨y, hyD, hy_close⟩ := hD_dense x (A / 2) (half_pos hApos)
    obtain ⟨K, hK⟩ := hD_indep y hyD
    have hxK : (x : H →L[ℂ] H) ∈ V.filt (-(K : ℤ)) := (V.tail_spec (x : H →L[ℂ] H)).mp hx (-(K : ℤ))
    have hwK : (w : H →L[ℂ] H) ∈ V.filt (-(K : ℤ)) := by
      change (x : H →L[ℂ] H) - V.τ x • (1 : H →L[ℂ] H) ∈ V.filt (-(K : ℤ))
      exact (V.filt (-(K : ℤ))).sub_mem hxK ((V.filt (-(K : ℤ))).smul_mem (V.filt (-(K : ℤ))).one_mem _)
    have hswK : (star w : H →L[ℂ] H) ∈ V.filt (-(K : ℤ)) := star_mem hwK
    have htau_w : V.τ w = 0 := by
      simp [w, V.τ_one]
    have htau_sw : V.τ (star w) = 0 := by
      rw [tau_star, htau_w, star_zero]
    have hzy : V.τ (star w * y) = 0 := by
      rw [hK (star w) hswK, htau_sw, zero_mul]
    have hww_eq : V.τ (star w * w) = V.τ (star w * (x - y)) := by
      have h1 : V.τ (star w * (V.τ x • (1 : VNAElem V.M))) = 0 := by
        rw [mul_smul_comm, mul_one, map_smul, htau_sw, smul_zero]
      calc V.τ (star w * w)
          = V.τ (star w * x) - V.τ (star w * (V.τ x • (1 : VNAElem V.M))) := by
              simp [w, mul_sub]
        _ = V.τ (star w * x) := by rw [h1, sub_zero]
        _ = V.τ (star w * (x - y)) + V.τ (star w * y) := by
              simp [mul_sub]
        _ = V.τ (star w * (x - y)) := by rw [hzy, add_zero]
    have hww_val : V.τ (star w * w) = (A : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using hpos.2
    have hnorm_sq : A ^ 2 = ‖V.τ (star w * (x - y))‖ ^ 2 := by
      rw [← hww_eq, hww_val, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hApos)]
    have hcs := tau_cauchy_schwarz V.toFiniteVNA w (x - y)
    rw [← hnorm_sq] at hcs
    nlinarith
  apply Complex.ext
  · exact hA0
  · simpa using hpos.2

end MultilinearErgodic
end
