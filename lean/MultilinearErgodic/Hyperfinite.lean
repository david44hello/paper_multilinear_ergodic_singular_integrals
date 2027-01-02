-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Concrete Hyperfinite II₁ Factor `⨂_ℤ (M₂(ℂ), tr₂)`

Constructs the concrete infinite tensor product of `(M₂(ℂ), tr₂)` over `ℤ` in its
GNS representation on `H = ℓ²(ℤ →₀ Fin 4)` (the orthonormal Pauli-word basis):
- `hyperM : VonNeumannAlgebra HyperHilb` (the hyperfinite II₁ factor `R`);
- `hyperfiniteVNA : FilteredFiniteVNA HyperHilb` with tensor shift `α`,
  half-line filtration `ℳ_m`, faithful normal tracial state `τ`, `τ`-preserving
  conditional expectations `E_m` and `E_𝒯`, trivial tail `𝒯 = ℂ 1`, WOT-generation
  `(⋃ m, ℳ_m)'' = ℳ`, and non-commuting site-0 Pauli observables `pauliX0`, `pauliZ0`.

This serves both as a genuine noncommutative infinite-dimensional witness for
Theorem 1.5(c) and as the exact algebra for the Theorem 1.6(d) counterexample.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical ComplexInnerProductSpace
open Filter Set

namespace MultilinearErgodic.Hyperfinite

/-! ### 1. Single-Site Pauli Algebra on `Fin 4` (`0 = I, 1 = σ_x, 2 = σ_y, 3 = σ_z`) -/

/-- Single-site Pauli index (`0 = I, 1 = σ_x, 2 = σ_y, 3 = σ_z`). -/
abbrev Pauli : Type := Fin 4

/-- Pauli index multiplication (Klein four-group / bitwise XOR on `Fin 4`). -/
def pauliMul (a b : Pauli) : Pauli :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 2, 2 => 0
  | 3, 3 => 0
  | 1, 2 => 3
  | 2, 1 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 1 => 2
  | 1, 3 => 2
  | _, _ => 0

/-- Pauli multiplication phase `σ_a σ_b = pauliPhase a b • σ_{pauliMul a b}`. -/
def pauliPhase (a b : Pauli) : ℂ :=
  match a.1, b.1 with
  | 0, _ => 1
  | _, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | 3, 3 => 1
  | 1, 2 => Complex.I
  | 2, 3 => Complex.I
  | 3, 1 => Complex.I
  | 2, 1 => -Complex.I
  | 3, 2 => -Complex.I
  | 1, 3 => -Complex.I
  | _, _ => 1

lemma pauliMul_zero_left (b : Pauli) : pauliMul 0 b = b := by fin_cases b <;> rfl
lemma pauliMul_zero_right (a : Pauli) : pauliMul a 0 = a := by fin_cases a <;> rfl
lemma pauliMul_self (a : Pauli) : pauliMul a a = 0 := by fin_cases a <;> rfl
lemma pauliMul_comm (a b : Pauli) : pauliMul a b = pauliMul b a := by
  fin_cases a <;> fin_cases b <;> rfl
lemma pauliMul_assoc (a b c : Pauli) :
    pauliMul (pauliMul a b) c = pauliMul a (pauliMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma pauliPhase_zero_left (b : Pauli) : pauliPhase 0 b = 1 := by fin_cases b <;> rfl
lemma pauliPhase_zero_right (a : Pauli) : pauliPhase a 0 = 1 := by fin_cases a <;> rfl
lemma pauliPhase_self (a : Pauli) : pauliPhase a a = 1 := by fin_cases a <;> rfl

lemma pauliPhase_assoc (a b c : Pauli) :
    pauliPhase a b * pauliPhase (pauliMul a b) c =
      pauliPhase b c * pauliPhase a (pauliMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [pauliMul, pauliPhase]

lemma star_pauliPhase (a b : Pauli) : star (pauliPhase a b) = pauliPhase b a := by
  fin_cases a <;> fin_cases b <;> simp [pauliPhase]

lemma pauliPhase_mul_flip (a b : Pauli) :
    pauliPhase a b * pauliPhase a (pauliMul a b) = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliMul, pauliPhase]

lemma pauliPhase_flip_eq_star (a b : Pauli) :
    pauliPhase a (pauliMul a b) = star (pauliPhase a b) := by
  fin_cases a <;> fin_cases b <;> simp [pauliMul, pauliPhase]

lemma pauliPhase_flip_right_eq_star (a b : Pauli) :
    pauliPhase (pauliMul a b) b = star (pauliPhase a b) := by
  fin_cases a <;> fin_cases b <;> simp [pauliMul, pauliPhase]

lemma norm_pauliPhase (a b : Pauli) : ‖pauliPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliPhase]

lemma pauli_anticommute (a : Pauli) (ha : a ≠ 0) :
    ∃ b : Pauli, pauliPhase b a = -pauliPhase a b := by
  fin_cases a
  · exact absurd rfl ha
  · exact ⟨3, by simp [pauliPhase]⟩
  · exact ⟨3, by simp [pauliPhase]⟩
  · exact ⟨1, by simp [pauliPhase]⟩

/-! ### 2. Finitely Supported Pauli Words on `ℤ` -/

/-- Finitely supported Pauli words `ℤ →₀ Fin 4`. -/
abbrev Word : Type := ℤ →₀ Pauli

/-- Componentwise multiplication of Pauli words. -/
def wordMul (u v : Word) : Word :=
  Finsupp.zipWith pauliMul rfl u v

@[simp] lemma wordMul_apply (u v : Word) (j : ℤ) :
    wordMul u v j = pauliMul (u j) (v j) :=
  Finsupp.zipWith_apply

lemma wordMul_zero_left (v : Word) : wordMul 0 v = v := by
  ext j; simp [pauliMul_zero_left]

lemma wordMul_zero_right (u : Word) : wordMul u 0 = u := by
  ext j; simp [pauliMul_zero_right]

lemma wordMul_self (u : Word) : wordMul u u = 0 := by
  ext j; simp [pauliMul_self]

lemma wordMul_comm (u v : Word) : wordMul u v = wordMul v u := by
  ext j; simp [pauliMul_comm]

lemma wordMul_assoc (u v w : Word) :
    wordMul (wordMul u v) w = wordMul u (wordMul v w) := by
  ext j; simp [pauliMul_assoc]

lemma wordMul_left_cancel (u v : Word) : wordMul u (wordMul u v) = v := by
  rw [← wordMul_assoc, wordMul_self, wordMul_zero_left]

lemma wordMul_right_cancel (u v : Word) : wordMul (wordMul u v) v = u := by
  rw [wordMul_assoc, wordMul_self, wordMul_zero_right]

/-- Multiplication phase `wordPhase u v = ∏_j pauliPhase (u j) (v j)`. -/
def wordPhase (u v : Word) : ℂ :=
  ∏ j ∈ u.support, pauliPhase (u j) (v j)

lemma wordPhase_eq_prod_of_subset {u v : Word} {s : Finset ℤ} (hs : u.support ⊆ s) :
    wordPhase u v = ∏ j ∈ s, pauliPhase (u j) (v j) := by
  rw [wordPhase]
  refine Finset.prod_subset hs fun j _ hj => ?_
  rw [Finsupp.notMem_support_iff.mp hj, pauliPhase_zero_left]

lemma wordPhase_zero_left (v : Word) : wordPhase 0 v = 1 := by simp [wordPhase]

lemma wordPhase_zero_right (u : Word) : wordPhase u 0 = 1 := by
  simp [wordPhase, pauliPhase_zero_right]

lemma wordPhase_self (u : Word) : wordPhase u u = 1 := by
  simp [wordPhase, pauliPhase_self]

lemma wordPhase_disjoint {u v : Word} (h : Disjoint u.support v.support) :
    wordPhase u v = 1 := by
  rw [wordPhase]
  refine Finset.prod_eq_one fun j hj => ?_
  have hjv : j ∉ v.support := Finset.disjoint_left.mp h hj
  rw [Finsupp.notMem_support_iff.mp hjv, pauliPhase_zero_right]

lemma wordPhase_assoc (u v w : Word) :
    wordPhase u v * wordPhase (wordMul u v) w =
      wordPhase v w * wordPhase u (wordMul v w) := by
  set s : Finset ℤ := u.support ∪ v.support ∪ (wordMul u v).support
  have hu : u.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hv : v.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have huv : (wordMul u v).support ⊆ s := Finset.subset_union_right
  rw [wordPhase_eq_prod_of_subset hu, wordPhase_eq_prod_of_subset huv,
    wordPhase_eq_prod_of_subset hv, wordPhase_eq_prod_of_subset hu,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [wordMul_apply]
  exact pauliPhase_assoc (u j) (v j) (w j)

lemma star_wordPhase (u v : Word) : star (wordPhase u v) = wordPhase v u := by
  set s : Finset ℤ := u.support ∪ v.support
  rw [wordPhase_eq_prod_of_subset (s := s) Finset.subset_union_left,
    wordPhase_eq_prod_of_subset (s := s) Finset.subset_union_right, star_prod]
  refine Finset.prod_congr rfl fun j _ => star_pauliPhase (u j) (v j)

lemma wordPhase_flip_eq_star (u v : Word) :
    wordPhase u (wordMul u v) = star (wordPhase u v) := by
  rw [wordPhase, wordPhase, star_prod]
  refine Finset.prod_congr rfl fun j _ => by
    simp only [wordMul_apply]
    exact pauliPhase_flip_eq_star (u j) (v j)

lemma wordPhase_flip_right_eq_star (u v : Word) :
    wordPhase (wordMul u v) v = star (wordPhase u v) := by
  set s : Finset ℤ := u.support ∪ v.support ∪ (wordMul u v).support
  rw [wordPhase_eq_prod_of_subset (s := s) Finset.subset_union_right,
    wordPhase_eq_prod_of_subset (s := s) (Finset.subset_union_left.trans Finset.subset_union_left),
    star_prod]
  refine Finset.prod_congr rfl fun j _ => by
    simp only [wordMul_apply]
    exact pauliPhase_flip_right_eq_star (u j) (v j)

lemma norm_wordPhase (u v : Word) : ‖wordPhase u v‖ = 1 := by
  rw [wordPhase, norm_prod]
  exact Finset.prod_eq_one fun j _ => norm_pauliPhase (u j) (v j)

/-- Right shift of a Pauli word by `+1`: `(wordShift u) j = u (j - 1)`. -/
def wordShiftEquiv : Word ≃ Word :=
  Finsupp.equivCongrLeft (Equiv.addRight (1 : ℤ))

@[simp] lemma wordShiftEquiv_apply (u : Word) (j : ℤ) :
    wordShiftEquiv u j = u (j - 1) := by
  simp [wordShiftEquiv, ← sub_eq_add_neg]

@[simp] lemma wordShiftEquiv_symm_apply (u : Word) (j : ℤ) :
    wordShiftEquiv.symm u j = u (j + 1) := by
  change Finsupp.equivMapDomain (Equiv.addRight (1 : ℤ)).symm u j = u (j + 1)
  simp

lemma wordShiftEquiv_wordMul (u v : Word) :
    wordShiftEquiv (wordMul u v) = wordMul (wordShiftEquiv u) (wordShiftEquiv v) := by
  ext j; simp

lemma wordShiftEquiv_wordPhase (u v : Word) :
    wordPhase (wordShiftEquiv u) (wordShiftEquiv v) = wordPhase u v := by
  have hsupp : (wordShiftEquiv u).support = u.support.image (· + 1) := by
    ext j
    simp only [Finsupp.mem_support_iff, wordShiftEquiv_apply, Finset.mem_image]
    constructor
    · intro h; exact ⟨j - 1, h, by omega⟩
    · rintro ⟨i, hi, rfl⟩; simpa [add_sub_cancel_right] using hi
  rw [wordPhase, hsupp, Finset.prod_image (fun a _ b _ h => by omega), wordPhase]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- Split a Pauli word into sites `≤ m` and sites `> m`. -/
def splitLe (m : ℤ) (w : Word) : Word := w.filter (· ≤ m)
def splitGt (m : ℤ) (w : Word) : Word := w.filter (fun j => m < j)

@[simp] lemma splitLe_apply (m : ℤ) (w : Word) (j : ℤ) :
    splitLe m w j = if j ≤ m then w j else 0 :=
  Finsupp.filter_apply (· ≤ m) w j

@[simp] lemma splitGt_apply (m : ℤ) (w : Word) (j : ℤ) :
    splitGt m w j = if m < j then w j else 0 :=
  Finsupp.filter_apply (fun j => m < j) w j

lemma wordMul_splitLe_splitGt (m : ℤ) (w : Word) :
    wordMul (splitLe m w) (splitGt m w) = w := by
  ext j
  by_cases h : j ≤ m
  · have h2 : ¬ m < j := by omega
    simp [h, h2, pauliMul_zero_right]
  · have h2 : m < j := by omega
    simp [h, h2, pauliMul_zero_left]

lemma splitLe_wordMul (m : ℤ) (u v : Word) :
    splitLe m (wordMul u v) = wordMul (splitLe m u) (splitLe m v) := by
  ext j; by_cases h : j ≤ m <;> simp [h, pauliMul_zero_left]

lemma splitGt_wordMul (m : ℤ) (u v : Word) :
    splitGt m (wordMul u v) = wordMul (splitGt m u) (splitGt m v) := by
  ext j; by_cases h : m < j <;> simp [h, pauliMul_zero_left]

lemma disjoint_splitLe_splitGt (m : ℤ) (u v : Word) :
    Disjoint (splitLe m u).support (splitGt m v).support := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [Finsupp.mem_support_iff, splitLe_apply] at hj1
  rw [Finsupp.mem_support_iff, splitGt_apply] at hj2
  by_cases h : j ≤ m
  · have h2 : ¬ m < j := by omega
    simp [h2] at hj2
  · simp [h] at hj1

lemma wordPhase_split (m : ℤ) (u v : Word) :
    wordPhase u v = wordPhase (splitLe m u) (splitLe m v) *
      wordPhase (splitGt m u) (splitGt m v) := by
  have hs : u.support = (splitLe m u).support ∪ (splitGt m u).support := by
    ext j
    simp only [Finsupp.mem_support_iff, Finset.mem_union, splitLe_apply, splitGt_apply]
    by_cases h : j ≤ m
    · have h2 : ¬ m < j := by omega
      simp [h, h2]
    · have h2 : m < j := by omega
      simp [h, h2]
  rw [wordPhase, hs, Finset.prod_union (disjoint_splitLe_splitGt m u u), wordPhase, wordPhase]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjle : j ≤ m := by
      rw [Finsupp.mem_support_iff, splitLe_apply] at hj
      by_contra h; simp [h] at hj
    simp [hjle]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjgt : m < j := by
      rw [Finsupp.mem_support_iff, splitGt_apply] at hj
      by_contra h; simp [h] at hj
    simp [hjgt]

/-! ### 3. GNS Hilbert Space `ℓ²(Word)` and Left/Right/Shift Pauli Unitaries -/

/-- The GNS Hilbert space `H = ℓ²(ℤ →₀ Fin 4)` of `⨂_ℤ (M₂(ℂ), tr₂)`. -/
abbrev HyperH : Type := lp (fun _ : Word => ℂ) 2

/-- Alias for `HyperH`. -/
abbrev HyperHilb : Type := HyperH

lemma clm_mul_apply (A B : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb) :
    (A * B) ψ = A (B ψ) := rfl

lemma clm_smul_apply (c : ℂ) (A : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb) :
    (c • A) ψ = c • A ψ := rfl

/-- Orthonormal basis vector `e_w ∈ ℓ²(Word)`. -/
def basisVec (w : Word) : HyperHilb := lp.single 2 w (1 : ℂ)

/-- Vacuum cyclic/separating tracial vector `Ω = e_0`. -/
def vacuum : HyperHilb := basisVec 0

lemma inner_basisVec_left (w : Word) (ψ : HyperHilb) :
    ⟪basisVec w, ψ⟫ = ψ w := by
  simp [basisVec, lp.inner_single_left]

lemma inner_basisVec_basisVec (u v : Word) :
    ⟪basisVec u, basisVec v⟫ = if u = v then 1 else 0 := by
  rw [inner_basisVec_left]
  by_cases h : v = u
  · subst h; simp [basisVec]
  · have h' : u ≠ v := Ne.symm h
    simp [basisVec, h']

lemma clm_ext_of_basisVec {S T : HyperHilb →L[ℂ] HyperHilb}
    (h : ∀ w : Word, S (basisVec w) = T (basisVec w)) : S = T := by
  have hstar : star S = star T := by
    ext ψ w
    rw [← inner_basisVec_left w ((star S) ψ), ← inner_basisVec_left w ((star T) ψ),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, h w]
  simpa using congrArg star hstar

lemma weightedPerm_memℓp (σ : Word ≃ Word) (φ : Word → ℂ) (hφ : ∀ w, ‖φ w‖ = 1)
    (ψ : HyperHilb) : Memℓp (fun w => φ w * ψ (σ.symm w)) 2 := by
  have hmem : Memℓp (fun w => ψ (σ.symm w)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hψ := (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact hψ.comp_injective σ.symm.injective
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem ⊢
  convert hmem using 1
  ext w
  simp [hφ w]

def weightedPermFun (σ : Word ≃ Word) (φ : Word → ℂ) (hφ : ∀ w, ‖φ w‖ = 1)
    (ψ : HyperHilb) : HyperHilb :=
  ⟨fun w => φ w * ψ (σ.symm w), weightedPerm_memℓp σ φ hφ ψ⟩

@[simp] lemma weightedPermFun_apply (σ : Word ≃ Word) (φ : Word → ℂ) (hφ : ∀ w, ‖φ w‖ = 1)
    (ψ : HyperHilb) (w : Word) :
    weightedPermFun σ φ hφ ψ w = φ w * ψ (σ.symm w) := rfl

/-- Build a unitary `HyperHilb →L[ℂ] HyperHilb` from a bijection `σ : Word ≃ Word`
and unit-modulus phases `φ : Word → ℂ`: `(U ψ) w = φ w * ψ (σ.symm w)`. -/
def weightedPermOp (σ : Word ≃ Word) (φ : Word → ℂ) (hφ : ∀ w, ‖φ w‖ = 1) :
    HyperHilb →L[ℂ] HyperHilb :=
  LinearMap.mkContinuous
    { toFun := weightedPermFun σ φ hφ
      map_add' := fun ψ₁ ψ₂ => by ext w; simp [mul_add]
      map_smul' := fun c ψ => by ext w; simp [mul_left_comm] }
    1
    (fun ψ => by
      change ‖weightedPermFun σ φ hφ ψ‖ ≤ 1 * ‖ψ‖
      rw [one_mul]
      have hsq : ‖weightedPermFun σ φ hφ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        have h1 : ‖weightedPermFun σ φ hφ ψ‖ ^ (2 : ℝ≥0∞).toReal =
            ∑' w : Word, ‖φ w * ψ (σ.symm w)‖ ^ (2 : ℝ≥0∞).toReal :=
          lp.norm_rpow_eq_tsum (by norm_num) (weightedPermFun σ φ hφ ψ)
        have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' w : Word, ‖ψ w‖ ^ (2 : ℝ≥0∞).toReal :=
          lp.norm_rpow_eq_tsum (by norm_num) ψ
        norm_cast at h1 h2
        rw [h1, h2]
        simp_rw [norm_mul, hφ, one_mul]
        exact Equiv.tsum_eq σ.symm (fun w => ‖ψ w‖ ^ 2)
      nlinarith [norm_nonneg ψ, norm_nonneg (weightedPermFun σ φ hφ ψ)])

@[simp] lemma weightedPermOp_apply (σ : Word ≃ Word) (φ : Word → ℂ) (hφ : ∀ w, ‖φ w‖ = 1)
    (ψ : HyperHilb) (w : Word) :
    weightedPermOp σ φ hφ ψ w = φ w * ψ (σ.symm w) := rfl

lemma weightedPermOp_basisVec (σ : Word ≃ Word) (φ : Word → ℂ) (hφ : ∀ w, ‖φ w‖ = 1)
    (v : Word) :
    weightedPermOp σ φ hφ (basisVec v) = φ (σ v) • basisVec (σ v) := by
  ext w
  simp only [weightedPermOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : w = σ v
  · subst h; simp [basisVec]
  · have h' : σ.symm w ≠ v := fun heq => h (by rw [← heq, σ.apply_symm_apply])
    simp [basisVec, lp.single_apply_ne 2 v 1 h', lp.single_apply_ne 2 (σ v) 1 h]

/-- Equivalence `w ↦ wordMul u w` (an involution on `Word`). -/
def wordMulEquiv (u : Word) : Word ≃ Word where
  toFun := wordMul u
  invFun := wordMul u
  left_inv := wordMul_left_cancel u
  right_inv := wordMul_left_cancel u

/-- Left Pauli multiplication unitary `L_u : e_v ↦ wordPhase u v • e_{u ⊕ v}`. -/
def leftOp (u : Word) : HyperHilb →L[ℂ] HyperHilb :=
  weightedPermOp (wordMulEquiv u) (fun w => wordPhase u (wordMul u w))
    (fun w => norm_wordPhase u (wordMul u w))

/-- Right Pauli multiplication unitary `R_u : e_v ↦ wordPhase v u • e_{v ⊕ u}`. -/
def rightOp (u : Word) : HyperHilb →L[ℂ] HyperHilb :=
  weightedPermOp (wordMulEquiv u) (fun w => wordPhase (wordMul w u) u)
    (fun w => norm_wordPhase (wordMul w u) u)

/-- Bilateral shift unitary `U : e_v ↦ e_{shift(v)}`. -/
def shiftOp : HyperHilb →L[ℂ] HyperHilb :=
  weightedPermOp wordShiftEquiv (fun _ => 1) (fun _ => norm_one)

lemma leftOp_basisVec (u v : Word) :
    leftOp u (basisVec v) = wordPhase u v • basisVec (wordMul u v) := by
  simpa [leftOp, wordMulEquiv, wordMul_left_cancel] using
    weightedPermOp_basisVec (wordMulEquiv u) (fun w => wordPhase u (wordMul u w))
      (fun w => norm_wordPhase u (wordMul u w)) v

lemma rightOp_basisVec (u v : Word) :
    rightOp u (basisVec v) = wordPhase v u • basisVec (wordMul v u) := by
  have h1 := weightedPermOp_basisVec (wordMulEquiv u) (fun w => wordPhase (wordMul w u) u)
    (fun w => norm_wordPhase (wordMul w u) u) v
  simpa [rightOp, wordMulEquiv, wordMul_comm u v, wordMul_right_cancel] using h1

lemma shiftOp_basisVec (v : Word) :
    shiftOp (basisVec v) = basisVec (wordShiftEquiv v) := by
  simpa [shiftOp] using weightedPermOp_basisVec wordShiftEquiv (fun _ => 1) (fun _ => norm_one) v

lemma leftOp_vacuum (u : Word) : leftOp u vacuum = basisVec u := by
  simp [vacuum, leftOp_basisVec, wordPhase_zero_right, wordMul_zero_right]

lemma rightOp_vacuum (u : Word) : rightOp u vacuum = basisVec u := by
  simp [vacuum, rightOp_basisVec, wordPhase_zero_left, wordMul_zero_left]

lemma shiftOp_vacuum : shiftOp vacuum = vacuum := by
  have h0 : wordShiftEquiv 0 = 0 := by ext j; simp
  simp [vacuum, shiftOp_basisVec, h0]

lemma leftOp_zero : leftOp 0 = 1 := by
  apply clm_ext_of_basisVec; intro v
  simp [leftOp_basisVec, wordPhase_zero_left, wordMul_zero_left]

lemma leftOp_mul (u v : Word) : leftOp u * leftOp v = wordPhase u v • leftOp (wordMul u v) := by
  apply clm_ext_of_basisVec; intro w
  simp only [clm_mul_apply, clm_smul_apply, leftOp_basisVec, map_smul, smul_smul]
  rw [wordMul_assoc, mul_comm (wordPhase v w), wordPhase_assoc, mul_comm (wordPhase v w)]

lemma leftOp_apply (u : Word) (ψ : HyperHilb) (w : Word) :
    leftOp u ψ w = wordPhase u (wordMul u w) * ψ (wordMul u w) := rfl

lemma rightOp_apply (u : Word) (ψ : HyperHilb) (w : Word) :
    rightOp u ψ w = wordPhase (wordMul w u) u * ψ (wordMul u w) := rfl

lemma leftOp_star (u : Word) : star (leftOp u) = leftOp u := by
  apply clm_ext_of_basisVec; intro v
  ext w
  rw [← inner_basisVec_left w, ← inner_basisVec_left w (leftOp u (basisVec v)),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    leftOp_basisVec, leftOp_basisVec, inner_smul_left, inner_smul_right,
    inner_basisVec_basisVec, inner_basisVec_basisVec]
  by_cases h : wordMul u w = v
  · subst h
    have hw : w = wordMul u (wordMul u w) := (wordMul_left_cancel u w).symm
    rw [ite_eq_left rfl, ite_eq_left hw, mul_one, mul_one,
      starRingEnd_apply, wordPhase_flip_eq_star]
  · have h' : w ≠ wordMul u v := fun heq => h (by rw [heq, wordMul_left_cancel])
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

lemma rightOp_star (u : Word) : star (rightOp u) = rightOp u := by
  apply clm_ext_of_basisVec; intro v
  ext w
  rw [← inner_basisVec_left w, ← inner_basisVec_left w (rightOp u (basisVec v)),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    rightOp_basisVec, rightOp_basisVec, inner_smul_left, inner_smul_right,
    inner_basisVec_basisVec, inner_basisVec_basisVec]
  by_cases h : wordMul w u = v
  · subst h
    have hw : w = wordMul (wordMul w u) u := (wordMul_right_cancel w u).symm
    rw [ite_eq_left rfl, ite_eq_left hw, mul_one, mul_one,
      starRingEnd_apply, wordPhase_flip_right_eq_star]
  · have h' : w ≠ wordMul v u := fun heq => h (by rw [heq, wordMul_right_cancel])
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

lemma leftOp_comm_rightOp (u v : Word) : leftOp u * rightOp v = rightOp v * leftOp u := by
  apply clm_ext_of_basisVec; intro w
  simp only [clm_mul_apply, leftOp_basisVec, rightOp_basisVec, map_smul, smul_smul]
  rw [wordMul_assoc, mul_comm (wordPhase w v), wordPhase_assoc, mul_comm (wordPhase w v)]

lemma shiftOp_star_basisVec (v : Word) :
    (star shiftOp) (basisVec v) = basisVec (wordShiftEquiv.symm v) := by
  ext w
  rw [← inner_basisVec_left w, ← inner_basisVec_left w (basisVec (wordShiftEquiv.symm v)),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    shiftOp_basisVec, inner_basisVec_basisVec, inner_basisVec_basisVec]
  by_cases h : wordShiftEquiv w = v
  · have hw : w = wordShiftEquiv.symm v := by rw [← h, wordShiftEquiv.symm_apply_apply]
    rw [ite_eq_left h, ite_eq_left hw]
  · have hw : w ≠ wordShiftEquiv.symm v := fun heq => h (by rw [heq, wordShiftEquiv.apply_symm_apply])
    rw [ite_eq_right h, ite_eq_right hw]

lemma shiftOp_mul_star : shiftOp * star shiftOp = 1 := by
  apply clm_ext_of_basisVec; intro v
  simp [shiftOp_star_basisVec, shiftOp_basisVec]

lemma shiftOp_star_mul : star shiftOp * shiftOp = 1 := by
  apply clm_ext_of_basisVec; intro v
  simp [shiftOp_star_basisVec, shiftOp_basisVec]

lemma shiftOp_star_mul_cancel (A : HyperHilb →L[ℂ] HyperHilb) :
    star shiftOp * (shiftOp * A) = A := by
  rw [← mul_assoc, shiftOp_star_mul, one_mul]

lemma shiftOp_conj_leftOp (u : Word) :
    shiftOp * leftOp u * star shiftOp = leftOp (wordShiftEquiv u) := by
  apply clm_ext_of_basisVec; intro v
  simp only [clm_mul_apply, shiftOp_star_basisVec, leftOp_basisVec, map_smul,
    shiftOp_basisVec, wordShiftEquiv_wordMul, wordShiftEquiv.apply_symm_apply]
  congr 1
  rw [← wordShiftEquiv_wordPhase u (wordShiftEquiv.symm v), wordShiftEquiv.apply_symm_apply]

lemma shiftOp_conj_rightOp (u : Word) :
    shiftOp * rightOp u * star shiftOp = rightOp (wordShiftEquiv u) := by
  apply clm_ext_of_basisVec; intro v
  simp only [clm_mul_apply, shiftOp_star_basisVec, rightOp_basisVec, map_smul,
    shiftOp_basisVec, wordShiftEquiv_wordMul, wordShiftEquiv.apply_symm_apply]
  congr 1
  rw [← wordShiftEquiv_wordPhase (wordShiftEquiv.symm v) u, wordShiftEquiv.apply_symm_apply]

/-- Modular anti-unitary conjugation `(conjJ ψ) w = star (ψ w)` on `HyperHilb`. -/
def conjJ (ψ : HyperHilb) : HyperHilb :=
  ⟨fun w => star (ψ w), by
    have hψ := (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [norm_star] using hψ⟩

@[simp] lemma conjJ_apply (ψ : HyperHilb) (w : Word) : conjJ ψ w = star (ψ w) := rfl

lemma conjJ_conjJ (ψ : HyperHilb) : conjJ (conjJ ψ) = ψ := by
  ext w; simp [conjJ_apply]

lemma conjJ_inner (a b : HyperHilb) : ⟪conjJ a, conjJ b⟫ = ⟪b, a⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun w => ?_
  rw [conjJ_apply, conjJ_apply, RCLike.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

lemma conjJ_leftOp (u : Word) (ψ : HyperHilb) :
    conjJ (leftOp u ψ) = rightOp u (conjJ ψ) := by
  ext w
  simp only [conjJ_apply, leftOp, rightOp, weightedPermOp_apply, wordMulEquiv, Equiv.coe_fn_symm_mk,
    star_mul', wordMul_comm u w]
  rw [star_wordPhase]

/-! ### 4. Concrete Von Neumann Algebra, Filtration, Trace, and Conditional Expectations -/

/-- Build a `VonNeumannAlgebra H` as the centralizer of any star-closed set `S`. -/
def vnaOfStarClosed (S : Set (HyperHilb →L[ℂ] HyperHilb))
    (hS : ∀ x ∈ S, star x ∈ S) : VonNeumannAlgebra HyperHilb where
  carrier := Set.centralizer S
  mul_mem' {a b} ha hb x hx := by rw [← mul_assoc, ha x hx, mul_assoc, hb x hx, ← mul_assoc]
  one_mem' x _ := by simp
  add_mem' {a b} ha hb x hx := by rw [mul_add, ha x hx, hb x hx, add_mul]
  zero_mem' x _ := by simp
  algebraMap_mem' c x _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha x hx := by
    have h1 := congrArg star (ha (star x) (hS x hx))
    simpa [star_mul, star_star] using h1.symm
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer S

/-- The hyperfinite II₁ factor `ℳ = (Set.range rightOp)'`. -/
def hyperM : VonNeumannAlgebra HyperHilb :=
  vnaOfStarClosed (Set.range rightOp) (by
    rintro _ ⟨u, rfl⟩; exact ⟨u, (rightOp_star u).symm⟩)

/-- Half-line filtration subalgebra `ℳ_m` (commuting with all `rightOp` and all `leftOp v`
supported strictly above `m`). -/
def hyperFilt (m : ℤ) : VonNeumannAlgebra HyperHilb :=
  vnaOfStarClosed (Set.range rightOp ∪ { T | ∃ v : Word, splitLe m v = 0 ∧ T = leftOp v }) (by
    rintro x (⟨u, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨u, (rightOp_star u).symm⟩
    · exact Or.inr ⟨v, hv, leftOp_star v⟩)

/-- Tail subalgebra `𝒯 = (Set.range rightOp ∪ Set.range leftOp)'`. -/
def hyperTail : VonNeumannAlgebra HyperHilb :=
  vnaOfStarClosed (Set.range rightOp ∪ Set.range leftOp) (by
    rintro x (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · exact Or.inl ⟨u, (rightOp_star u).symm⟩
    · exact Or.inr ⟨v, (leftOp_star v).symm⟩)

lemma leftOp_mem_hyperM (u : Word) : leftOp u ∈ hyperM := by
  rintro _ ⟨v, rfl⟩
  exact (leftOp_comm_rightOp u v).symm

lemma leftOp_mem_hyperFilt {m : ℤ} {u : Word} (hu : splitGt m u = 0) :
    leftOp u ∈ hyperFilt m := by
  rintro _ (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact (leftOp_comm_rightOp u v).symm
  · have hdisj : Disjoint u.support v.support := by
      have hu' : u = splitLe m u := by
        simpa [hu, wordMul_zero_right] using (wordMul_splitLe_splitGt m u).symm
      have hv' : v = splitGt m v := by
        simpa [hv, wordMul_zero_left] using (wordMul_splitLe_splitGt m v).symm
      rw [hu', hv']
      exact disjoint_splitLe_splitGt m u v
    rw [leftOp_mul, leftOp_mul, wordMul_comm v u, wordPhase_disjoint hdisj,
      wordPhase_disjoint hdisj.symm]

lemma hyperFilt_le_hyperM (m : ℤ) : hyperFilt m ≤ hyperM :=
  fun _ hT _ hx => hT _ (Or.inl hx)

lemma hyperFilt_mono : Monotone hyperFilt := by
  intro m₁ m₂ hm T hT x hx
  apply hT x
  rcases hx with hx | ⟨v, hv, rfl⟩
  · exact Or.inl hx
  · refine Or.inr ⟨v, ?_, rfl⟩
    apply Finsupp.ext; intro j
    simp only [splitLe_apply, zero_apply]
    split_ifs with hj
    · have hj2 : j ≤ m₂ := hj.trans hm
      have h0 := congrArg (fun f : Word => f j) hv
      simpa [hj2] using h0
    · rfl

lemma hyperTail_spec (T : HyperHilb →L[ℂ] HyperHilb) :
    T ∈ hyperTail ↔ ∀ m : ℤ, T ∈ hyperFilt m := by
  constructor
  · intro hT m x hx
    apply hT x
    rcases hx with hx | ⟨v, _, rfl⟩
    · exact Or.inl hx
    · exact Or.inr ⟨v, rfl⟩
  · intro hT x hx
    rcases hx with hx | ⟨v, rfl⟩
    · exact hT 0 x (Or.inl hx)
    · by_cases hs : v.support.Nonempty
      · set m : ℤ := v.support.min' hs - 1
        refine hT m (leftOp v) (Or.inr ⟨v, ?_, rfl⟩)
        apply Finsupp.ext; intro j
        simp only [splitLe_apply, zero_apply]
        split_ifs with hj
        · by_contra hne
          have hmem : j ∈ v.support := Finsupp.mem_support_iff.mpr hne
          have hmin : v.support.min' hs ≤ j := Finset.min'_le _ j hmem
          omega
        · rfl
      · have hv0 : v = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hs)
        subst hv0
        rw [leftOp_zero, one_mul, mul_one]

/-- Key Tomita identity: every `T ∈ hyperM` satisfies `T Ω = conjJ (T* Ω)`. -/
lemma apply_vacuum_eq_conjJ_star {T : HyperHilb →L[ℂ] HyperHilb} (hT : T ∈ hyperM) :
    T vacuum = conjJ ((star T) vacuum) := by
  ext v
  rw [← inner_basisVec_left v (T vacuum), conjJ_apply, ← inner_basisVec_left v ((star T) vacuum)]
  have h1 : ⟪basisVec v, T vacuum⟫ = ⟪vacuum, (rightOp v * T) vacuum⟫ := by
    rw [clm_mul_apply, ← rightOp_star v, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, rightOp_vacuum]
  have h2 : rightOp v * T = T * rightOp v := hT (rightOp v) ⟨v, rfl⟩
  rw [h1, h2, clm_mul_apply, rightOp_vacuum,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← starRingEnd_apply, inner_conj_symm]

/-- Same identity for the commutant `(Set.range leftOp)'`: `S Ω = conjJ (S* Ω)`. -/
lemma apply_vacuum_eq_conjJ_star_comm {S : HyperHilb →L[ℂ] HyperHilb}
    (hS : S ∈ Set.centralizer (Set.range leftOp)) :
    S vacuum = conjJ ((star S) vacuum) := by
  ext v
  rw [← inner_basisVec_left v (S vacuum), conjJ_apply, ← inner_basisVec_left v ((star S) vacuum)]
  have h1 : ⟪basisVec v, S vacuum⟫ = ⟪vacuum, (leftOp v * S) vacuum⟫ := by
    rw [clm_mul_apply, ← leftOp_star v, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, leftOp_vacuum]
  have h2 : leftOp v * S = S * leftOp v := hS (leftOp v) ⟨v, rfl⟩
  rw [h1, h2, clm_mul_apply, leftOp_vacuum,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← starRingEnd_apply, inner_conj_symm]

/-- Tomita commutant theorem for the hyperfinite II₁ factor: `(Set.range leftOp)'' = hyperM`. -/
lemma hyperM_eq_bicommutant_leftOp :
    Set.centralizer (Set.centralizer (Set.range leftOp)) = (hyperM : Set (HyperHilb →L[ℂ] HyperHilb)) := by
  apply Set.Subset.antisymm
  · rintro T hT _ ⟨v, rfl⟩
    have hv : rightOp v ∈ Set.centralizer (Set.range leftOp) := by
      rintro _ ⟨u, rfl⟩; exact leftOp_comm_rightOp u v
    exact hT (rightOp v) hv
  · intro T hT S hS
    have hSstar : star S ∈ Set.centralizer (Set.range leftOp) := by
      rintro _ ⟨u, rfl⟩
      have h1 := congrArg star (hS (leftOp u) ⟨u, rfl⟩)
      simpa [star_mul, leftOp_star] using h1.symm
    have hvac : ∀ A : HyperHilb →L[ℂ] HyperHilb, A ∈ hyperM → S (A vacuum) = A (S vacuum) := by
      intro A hA
      ext w
      rw [← inner_basisVec_left w (S (A vacuum)), ← inner_basisVec_left w (A (S vacuum))]
      have h1 : ⟪basisVec w, S (A vacuum)⟫ = ⟪leftOp w ((star S) vacuum), A vacuum⟫ := by
        rw [← leftOp_vacuum w, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, ← clm_mul_apply,
          ← hSstar (leftOp w) ⟨w, rfl⟩, clm_mul_apply]
      have h2 : leftOp w ((star S) vacuum) = conjJ (rightOp w (S vacuum)) := by
        have hs0 : (star S) vacuum = conjJ (S vacuum) := by
          simpa using apply_vacuum_eq_conjJ_star_comm hSstar
        rw [hs0, ← conjJ_conjJ (leftOp w (conjJ (S vacuum))), conjJ_leftOp, conjJ_conjJ]
      have h3 : A vacuum = conjJ ((star A) vacuum) := apply_vacuum_eq_conjJ_star hA
      rw [h1, h2, h3, conjJ_inner]
      calc ⟪(star A) vacuum, rightOp w (S vacuum)⟫
          = ⟪vacuum, A (rightOp w (S vacuum))⟫ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪vacuum, rightOp w (A (S vacuum))⟫ := by
              have hcomm := congrArg (fun f : HyperHilb →L[ℂ] HyperHilb => f (S vacuum))
                (hA (rightOp w) ⟨w, rfl⟩)
              exact congrArg (inner ℂ vacuum) hcomm.symm
        _ = ⟪(star (rightOp w)) vacuum, A (S vacuum)⟫ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        _ = ⟪basisVec w, A (S vacuum)⟫ := by
              rw [rightOp_star, rightOp_vacuum]
    apply clm_ext_of_basisVec; intro v
    rw [clm_mul_apply, clm_mul_apply, ← leftOp_vacuum v]
    have hTL : T * leftOp v ∈ hyperM := mul_mem hT (leftOp_mem_hyperM v)
    calc S (T (leftOp v vacuum))
        = S ((T * leftOp v) vacuum) := rfl
      _ = (T * leftOp v) (S vacuum) := hvac (T * leftOp v) hTL
      _ = T (leftOp v (S vacuum)) := rfl
      _ = T ((leftOp v * S) vacuum) := rfl
      _ = T ((S * leftOp v) vacuum) := by rw [hS (leftOp v) ⟨v, rfl⟩]
      _ = T (S (leftOp v vacuum)) := rfl

/-- WOT-generation of `hyperM` by `(hyperFilt m)_{m ∈ ℤ}` (bicommutant form). -/
lemma hyperFilt_generates_raw :
    Set.centralizer (Set.centralizer (⋃ m : ℤ, (hyperFilt m : Set (HyperHilb →L[ℂ] HyperHilb)))) =
      (hyperM : Set (HyperHilb →L[ℂ] HyperHilb)) := by
  apply Set.Subset.antisymm
  · have hsub : (⋃ m : ℤ, (hyperFilt m : Set (HyperHilb →L[ℂ] HyperHilb))) ⊆
        (hyperM : Set (HyperHilb →L[ℂ] HyperHilb)) :=
      Set.iUnion_subset fun m => hyperFilt_le_hyperM m
    calc Set.centralizer (Set.centralizer (⋃ m : ℤ, (hyperFilt m : Set (HyperHilb →L[ℂ] HyperHilb))))
        ⊆ Set.centralizer (Set.centralizer (hyperM : Set (HyperHilb →L[ℂ] HyperHilb))) :=
          Set.centralizer_subset (Set.centralizer_subset hsub)
      _ = (hyperM : Set (HyperHilb →L[ℂ] HyperHilb)) := hyperM.centralizer_centralizer
  · rw [← hyperM_eq_bicommutant_leftOp]
    refine Set.centralizer_subset (Set.centralizer_subset ?_)
    rintro _ ⟨u, rfl⟩
    refine Set.mem_iUnion.mpr ?_
    by_cases hs : u.support.Nonempty
    · refine ⟨u.support.max' hs, leftOp_mem_hyperFilt ?_⟩
      apply Finsupp.ext; intro j
      simp only [splitGt_apply, zero_apply]
      split_ifs with hj
      · by_contra hne
        have hle := Finset.le_max' u.support j (Finsupp.mem_support_iff.mpr hne)
        omega
      · rfl
    · have hu0 : u = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hs)
      subst hu0
      exact ⟨0, by rw [leftOp_zero]; exact one_mem _⟩

/-- Faithful normal tracial state `τ(T) = ⟨Ω, T Ω⟩` on `hyperM`. -/
def hyperTau : VNAElem hyperM →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟪vacuum, (T : HyperHilb →L[ℂ] HyperHilb) vacuum⟫
      map_add' := fun A B => by simp [inner_add_right]
      map_smul' := fun c A => by simp [inner_smul_right] }
    1
    (fun T => by
      rw [one_mul]
      have hvac : ‖vacuum‖ = 1 := by
        simp [vacuum, basisVec, lp.norm_single]
      calc ‖⟪vacuum, (T : HyperHilb →L[ℂ] HyperHilb) vacuum⟫‖
          ≤ ‖vacuum‖ * ‖(T : HyperHilb →L[ℂ] HyperHilb) vacuum‖ := norm_inner_le_norm _ _
        _ ≤ ‖vacuum‖ * (‖(T : HyperHilb →L[ℂ] HyperHilb)‖ * ‖vacuum‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖T‖ := by rw [hvac]; simp)

lemma hyperTau_apply (T : VNAElem hyperM) :
    hyperTau T = ⟪vacuum, (T : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ := rfl

/-- Decreasing orthogonal projections in a Hilbert space converge strongly on every vector. -/
lemma tendsto_antitone_starProjection_re
    (p : ℕ → VNAElem hyperM) (hp : ∀ n, IsStarProjection (p n))
    (hanti : Antitone (fun n => LinearMap.range ((p n : HyperHilb →L[ℂ] HyperHilb).toLinearMap))) :
    Tendsto (fun n => (hyperTau (p n)).re) atTop
      (𝓝 (hyperTau (projInfInVNA hyperM p)).re) := by
  have hcl_range : ∀ n,
      IsClosed (LinearMap.range ((p n : HyperHilb →L[ℂ] HyperHilb).toLinearMap) : Set HyperHilb) := by
    intro n
    have hp_idem : IsIdempotentElem (p n : HyperHilb →L[ℂ] HyperHilb) :=
      congrArg Subtype.val (hp n).isIdempotentElem
    exact ContinuousLinearMap.IsIdempotentElem.isClosed_range hp_idem
  set v : ℕ → HyperHilb := fun n => (p n : HyperHilb →L[ℂ] HyperHilb) vacuum
  have hdiff_sq : ∀ {m n : ℕ}, m ≤ n → ‖v m - v n‖ ^ 2 = ‖v m‖ ^ 2 - ‖v n‖ ^ 2 := by
    intro m n hmn
    have hvn_mem : v n ∈ LinearMap.range ((p m : HyperHilb →L[ℂ] HyperHilb).toLinearMap) :=
      hanti hmn ⟨vacuum, rfl⟩
    have hpm_vn : (p m : HyperHilb →L[ℂ] HyperHilb) (v n) = v n := by
      rcases hvn_mem with ⟨y, hy⟩
      change (p m : HyperHilb →L[ℂ] HyperHilb) y = v n at hy
      have hidem : (p m : HyperHilb →L[ℂ] HyperHilb) ((p m : HyperHilb →L[ℂ] HyperHilb) y) =
          (p m : HyperHilb →L[ℂ] HyperHilb) y :=
        congrArg (fun f : HyperHilb →L[ℂ] HyperHilb => f y) (congrArg Subtype.val (hp m).isIdempotentElem)
      rw [← hy, hidem]
    have hinner : ⟪v m, v n⟫ = ⟪v n, v n⟫ := by
      have hp_m_sa : star (p m : HyperHilb →L[ℂ] HyperHilb) = (p m : HyperHilb →L[ℂ] HyperHilb) :=
        congrArg Subtype.val (hp m).isSelfAdjoint
      have hp_n_sa : star (p n : HyperHilb →L[ℂ] HyperHilb) = (p n : HyperHilb →L[ℂ] HyperHilb) :=
        congrArg Subtype.val (hp n).isSelfAdjoint
      have hp_n_idem : (p n : HyperHilb →L[ℂ] HyperHilb) * (p n : HyperHilb →L[ℂ] HyperHilb) =
          (p n : HyperHilb →L[ℂ] HyperHilb) :=
        congrArg Subtype.val (hp n).isIdempotentElem
      have h1 : ⟪v m, v n⟫ = ⟪vacuum, v n⟫ := by
        dsimp only [v]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hp_m_sa, hpm_vn]
      have h2 : ⟪v n, v n⟫ = ⟪vacuum, v n⟫ := by
        dsimp only [v]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hp_n_sa, ← clm_mul_apply, hp_n_idem]
      exact h1.trans h2.symm
    have hre : (⟪v m, v n⟫).re = ‖v n‖ ^ 2 := by
      rw [hinner, inner_self_eq_norm_sq_to_K]; simp [sq]
    have h1 : ‖v m - v n‖ ^ 2 = ‖v m‖ ^ 2 - 2 * RCLike.re ⟪v m, v n⟫ + ‖v n‖ ^ 2 :=
      @norm_sub_sq ℂ _ _ _ _ (v m) (v n)
    change ‖v m - v n‖ ^ 2 = ‖v m‖ ^ 2 - 2 * (⟪v m, v n⟫).re + ‖v n‖ ^ 2 at h1
    linarith
  have hanti_norm : Antitone (fun n => ‖v n‖ ^ 2) := by
    intro m n hmn
    have h := hdiff_sq hmn
    nlinarith [sq_nonneg ‖v m - v n‖]
  have hbdd : BddBelow (Set.range fun n => ‖v n‖ ^ 2) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim_sq : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 (⨅ n, ‖v n‖ ^ 2)) :=
    tendsto_atTop_ciInf hanti_norm hbdd
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc2 := hlim_sq.cauchySeq
    rw [Metric.cauchySeq_iff] at hc2
    obtain ⟨N, hN⟩ := hc2 (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖v m - v n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hle | hle
      · rw [hdiff_sq hle]
        have hd := hN m hm n hn
        rw [Real.dist_eq] at hd
        exact (le_abs_self _).trans_lt hd
      · rw [norm_sub_rev, hdiff_sq hle]
        have hd := hN n hn m hm
        rw [Real.dist_eq] at hd
        exact (le_abs_self _).trans_lt hd
    nlinarith [norm_nonneg (v m - v n)]
  obtain ⟨v_inf, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  set K_inf : Submodule ℂ HyperHilb :=
    ⨅ n : ℕ, (LinearMap.range ((p n : HyperHilb →L[ℂ] HyperHilb).toLinearMap)).topologicalClosure
  have hK_cl : IsClosed (K_inf : Set HyperHilb) := by
    simpa [K_inf] using isClosed_iInter fun n =>
      (LinearMap.range ((p n : HyperHilb →L[ℂ] HyperHilb).toLinearMap)).isClosed_topologicalClosure
  have : CompleteSpace K_inf := hK_cl.completeSpace_coe
  have hv_mem : v_inf ∈ K_inf := by
    rw [Submodule.mem_iInf]
    intro n
    have hcl_n := hcl_range n
    rw [hcl_n.submodule_topologicalClosure_eq]
    refine hcl_n.mem_of_tendsto hv_lim ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact hanti hm ⟨vacuum, rfl⟩
  have hv_orth : vacuum - v_inf ∈ K_infᗮ := by
    intro u hu
    rw [Submodule.mem_iInf] at hu
    have h0 : ∀ n, ⟪u, vacuum - v n⟫ = 0 := by
      intro n
      have hcl_n := hcl_range n
      have hu_n : u ∈ LinearMap.range ((p n : HyperHilb →L[ℂ] HyperHilb).toLinearMap) := by
        simpa [hcl_n.submodule_topologicalClosure_eq] using hu n
      rcases hu_n with ⟨y, hy⟩
      change (p n : HyperHilb →L[ℂ] HyperHilb) y = u at hy
      subst hy
      have hp_sa : star (p n : HyperHilb →L[ℂ] HyperHilb) = (p n : HyperHilb →L[ℂ] HyperHilb) :=
        congrArg Subtype.val (hp n).isSelfAdjoint
      have hp_idem : (p n : HyperHilb →L[ℂ] HyperHilb) * (p n : HyperHilb →L[ℂ] HyperHilb) =
          (p n : HyperHilb →L[ℂ] HyperHilb) := congrArg Subtype.val (hp n).isIdempotentElem
      rw [inner_sub_right]
      have h1 : ⟪(p n : HyperHilb →L[ℂ] HyperHilb) y, v n⟫ =
          ⟪(p n : HyperHilb →L[ℂ] HyperHilb) y, vacuum⟫ := by
        dsimp only [v]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hp_sa, ← clm_mul_apply, hp_idem]
      rw [h1, sub_self]
    have hlim_in : Tendsto (fun n => ⟪u, vacuum - v n⟫) atTop (𝓝 ⟪u, vacuum - v_inf⟫) :=
      (continuous_const.inner (continuous_const.sub continuous_id)).tendsto _ |>.comp hv_lim
    exact tendsto_nhds_unique hlim_in (by simp_rw [h0]; exact tendsto_const_nhds)
  have hv_eq : (projInfInVNA hyperM p : HyperHilb →L[ℂ] HyperHilb) vacuum = v_inf := by
    change K_inf.starProjection vacuum = v_inf
    have hdecomp : vacuum = v_inf + (vacuum - v_inf) := by abel
    have hzero : K_inf.starProjection (vacuum - v_inf) = 0 := by
      have h1 := Submodule.starProjection_apply_mem K_inf (vacuum - v_inf)
      have h2 : K_inf.starProjection (vacuum - v_inf) ∈ K_infᗮ := by
        have hsub := Submodule.sub_starProjection_mem_orthogonal (K := K_inf) (vacuum - v_inf)
        have heq : K_inf.starProjection (vacuum - v_inf) =
            (vacuum - v_inf) - ((vacuum - v_inf) - K_inf.starProjection (vacuum - v_inf)) := by abel
        rw [heq]
        exact K_infᗮ.sub_mem hv_orth hsub
      exact inner_self_eq_zero.mp (h2 _ h1)
    conv_lhs => rw [hdecomp]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hv_mem, hzero, add_zero]
  have hlim_tau : Tendsto (fun n => (hyperTau (p n)).re) atTop
      (𝓝 (⟪vacuum, v_inf⟫).re) := by
    have hc : Continuous (fun w : HyperHilb => (⟪vacuum, w⟫).re) :=
      Complex.continuous_re.comp (continuous_const.inner continuous_id)
    exact (hc.tendsto v_inf).comp hv_lim
  simpa [hyperTau_apply, hv_eq] using hlim_tau

/-- The concrete `FiniteVNA HyperH` for the hyperfinite II₁ factor `⨂_ℤ (M₂(ℂ), tr₂)`. -/
@[reducible] def hyperFiniteVNA : FiniteVNA HyperH where
  M := hyperM
  τ := hyperTau
  τ_one := by
    rw [hyperTau_apply]
    change ⟪vacuum, vacuum⟫ = 1
    rw [vacuum, inner_basisVec_basisVec, ite_eq_left rfl]
  τ_pos x := by
    rw [hyperTau_apply]
    have h : ⟪vacuum, ((star x * x : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ =
        ⟪(x : HyperHilb →L[ℂ] HyperHilb) vacuum, (x : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ := by
      change ⟪vacuum, (star (x : HyperHilb →L[ℂ] HyperHilb)) ((x : HyperHilb →L[ℂ] HyperHilb) vacuum)⟫ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h, inner_self_eq_norm_sq_to_K]
    refine ⟨?_, ?_⟩
    · simp [sq, mul_self_nonneg]
    · simp [sq]
  τ_faithful x hx := by
    rw [hyperTau_apply] at hx
    have h : ⟪(x : HyperHilb →L[ℂ] HyperHilb) vacuum, (x : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      exact hx
    have hx0 : (x : HyperHilb →L[ℂ] HyperHilb) vacuum = 0 := inner_self_eq_zero.mp h
    apply Subtype.ext
    apply clm_ext_of_basisVec; intro w
    have hcomm : rightOp w * (x : HyperHilb →L[ℂ] HyperHilb) =
        (x : HyperHilb →L[ℂ] HyperHilb) * rightOp w := x.2 (rightOp w) ⟨w, rfl⟩
    calc (x : HyperHilb →L[ℂ] HyperHilb) (basisVec w)
        = ((x : HyperHilb →L[ℂ] HyperHilb) * rightOp w) vacuum := by
            rw [clm_mul_apply, rightOp_vacuum]
      _ = (rightOp w * (x : HyperHilb →L[ℂ] HyperHilb)) vacuum := by rw [← hcomm]
      _ = rightOp w ((x : HyperHilb →L[ℂ] HyperHilb) vacuum) := rfl
      _ = 0 := by rw [hx0, map_zero]
  τ_tracial x y := by
    rw [hyperTau_apply, hyperTau_apply]
    have hx_sa : star (x : HyperHilb →L[ℂ] HyperHilb) ∈ hyperM := star_mem x.2
    have h1 : ⟪vacuum, ((x * y : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ =
        ⟪(star (x : HyperHilb →L[ℂ] HyperHilb)) vacuum, (y : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ := by
      change ⟪vacuum, (x : HyperHilb →L[ℂ] HyperHilb) ((y : HyperHilb →L[ℂ] HyperHilb) vacuum)⟫ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    have h2 : ⟪vacuum, ((y * x : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ =
        ⟪(star (y : HyperHilb →L[ℂ] HyperHilb)) vacuum, (x : HyperHilb →L[ℂ] HyperHilb) vacuum⟫ := by
      change ⟪vacuum, (y : HyperHilb →L[ℂ] HyperHilb) ((x : HyperHilb →L[ℂ] HyperHilb) vacuum)⟫ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    rw [h1, h2]
    have hJx : (star (x : HyperHilb →L[ℂ] HyperHilb)) vacuum =
        conjJ ((x : HyperHilb →L[ℂ] HyperHilb) vacuum) := by
      simpa using apply_vacuum_eq_conjJ_star hx_sa
    have hJy : (y : HyperHilb →L[ℂ] HyperHilb) vacuum =
        conjJ ((star (y : HyperHilb →L[ℂ] HyperHilb)) vacuum) :=
      apply_vacuum_eq_conjJ_star y.2
    rw [hJx, hJy, conjJ_inner]
  τ_normal := tendsto_antitone_starProjection_re

/-! ### 5. Shift `*`-Automorphism `α` and `τ`-Preserving Conditional Expectations `E_m`, `E_𝒯` -/

/-- Bilateral tensor shift `*`-automorphism `α(T) = U T U*` on `hyperM`. -/
def hyperAlpha : VNAElem hyperM ≃⋆ₐ[ℂ] VNAElem hyperM where
  toFun T := ⟨shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * star shiftOp, by
    rintro _ ⟨v, rfl⟩
    have hR := T.2 (rightOp (wordShiftEquiv.symm v)) ⟨wordShiftEquiv.symm v, rfl⟩
    have hconj : rightOp v = shiftOp * rightOp (wordShiftEquiv.symm v) * star shiftOp := by
      simpa using (shiftOp_conj_rightOp (wordShiftEquiv.symm v)).symm
    rw [hconj]
    calc (shiftOp * rightOp (wordShiftEquiv.symm v) * star shiftOp) *
          (shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * star shiftOp)
        = shiftOp * (rightOp (wordShiftEquiv.symm v) * (star shiftOp * shiftOp) *
            (T : HyperHilb →L[ℂ] HyperHilb)) * star shiftOp := by simp only [mul_assoc]
      _ = shiftOp * (rightOp (wordShiftEquiv.symm v) * (T : HyperHilb →L[ℂ] HyperHilb)) *
            star shiftOp := by rw [shiftOp_star_mul, mul_one]
      _ = shiftOp * ((T : HyperHilb →L[ℂ] HyperHilb) * rightOp (wordShiftEquiv.symm v)) *
            star shiftOp := by rw [hR]
      _ = shiftOp * ((T : HyperHilb →L[ℂ] HyperHilb) * (star shiftOp * shiftOp) *
            rightOp (wordShiftEquiv.symm v)) * star shiftOp := by rw [shiftOp_star_mul, mul_one]
      _ = (shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) *
          (shiftOp * rightOp (wordShiftEquiv.symm v) * star shiftOp) := by simp only [mul_assoc]⟩
  invFun T := ⟨star shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * shiftOp, by
    rintro _ ⟨v, rfl⟩
    have hR := T.2 (rightOp (wordShiftEquiv v)) ⟨wordShiftEquiv v, rfl⟩
    have hconj : rightOp v = star shiftOp * rightOp (wordShiftEquiv v) * shiftOp := by
      calc rightOp v = (star shiftOp * shiftOp) * rightOp v * (star shiftOp * shiftOp) := by
            rw [shiftOp_star_mul, one_mul, mul_one]
        _ = star shiftOp * (shiftOp * rightOp v * star shiftOp) * shiftOp := by simp only [mul_assoc]
        _ = star shiftOp * rightOp (wordShiftEquiv v) * shiftOp := by rw [shiftOp_conj_rightOp]
    rw [hconj]
    calc (star shiftOp * rightOp (wordShiftEquiv v) * shiftOp) *
          (star shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * shiftOp)
        = star shiftOp * (rightOp (wordShiftEquiv v) * (shiftOp * star shiftOp) *
            (T : HyperHilb →L[ℂ] HyperHilb)) * shiftOp := by simp only [mul_assoc]
      _ = star shiftOp * (rightOp (wordShiftEquiv v) * (T : HyperHilb →L[ℂ] HyperHilb)) *
            shiftOp := by rw [shiftOp_mul_star, mul_one]
      _ = star shiftOp * ((T : HyperHilb →L[ℂ] HyperHilb) * rightOp (wordShiftEquiv v)) *
            shiftOp := by rw [hR]
      _ = star shiftOp * ((T : HyperHilb →L[ℂ] HyperHilb) * (shiftOp * star shiftOp) *
            rightOp (wordShiftEquiv v)) * shiftOp := by rw [shiftOp_mul_star, mul_one]
      _ = (star shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * shiftOp) *
          (star shiftOp * rightOp (wordShiftEquiv v) * shiftOp) := by simp only [mul_assoc]⟩
  left_inv T := by
    apply Subtype.ext
    change star shiftOp * (shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) * shiftOp = _
    calc star shiftOp * (shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) * shiftOp
        = (star shiftOp * shiftOp) * (T : HyperHilb →L[ℂ] HyperHilb) * (star shiftOp * shiftOp) := by
            simp only [mul_assoc]
      _ = (T : HyperHilb →L[ℂ] HyperHilb) := by rw [shiftOp_star_mul, one_mul, mul_one]
  right_inv T := by
    apply Subtype.ext
    change shiftOp * (star shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * shiftOp) * star shiftOp = _
    calc shiftOp * (star shiftOp * (T : HyperHilb →L[ℂ] HyperHilb) * shiftOp) * star shiftOp
        = (shiftOp * star shiftOp) * (T : HyperHilb →L[ℂ] HyperHilb) * (shiftOp * star shiftOp) := by
            simp only [mul_assoc]
      _ = (T : HyperHilb →L[ℂ] HyperHilb) := by rw [shiftOp_mul_star, one_mul, mul_one]
  map_mul' A B := by
    apply Subtype.ext
    change shiftOp * ((A : HyperHilb →L[ℂ] HyperHilb) * (B : HyperHilb →L[ℂ] HyperHilb)) * star shiftOp =
      (shiftOp * (A : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) *
      (shiftOp * (B : HyperHilb →L[ℂ] HyperHilb) * star shiftOp)
    calc shiftOp * ((A : HyperHilb →L[ℂ] HyperHilb) * (B : HyperHilb →L[ℂ] HyperHilb)) * star shiftOp
        = shiftOp * (A : HyperHilb →L[ℂ] HyperHilb) * (star shiftOp * shiftOp) *
            (B : HyperHilb →L[ℂ] HyperHilb) * star shiftOp := by
            rw [shiftOp_star_mul, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_add' A B := by
    apply Subtype.ext
    change shiftOp * ((A : HyperHilb →L[ℂ] HyperHilb) + (B : HyperHilb →L[ℂ] HyperHilb)) * star shiftOp = _
    simp [mul_add, add_mul]
  map_smul' c A := by
    apply Subtype.ext
    change shiftOp * (c • (A : HyperHilb →L[ℂ] HyperHilb)) * star shiftOp =
      c • (shiftOp * (A : HyperHilb →L[ℂ] HyperHilb) * star shiftOp)
    simp
  map_star' A := by
    apply Subtype.ext
    change shiftOp * star (A : HyperHilb →L[ℂ] HyperHilb) * star shiftOp =
      star (shiftOp * (A : HyperHilb →L[ℂ] HyperHilb) * star shiftOp)
    simp [star_mul, mul_assoc]

/-- Alias for the bilateral tensor shift `*`-automorphism `hyperAlpha`. -/
abbrev hyperShift : VNAElem hyperM ≃⋆ₐ[ℂ] VNAElem hyperM := hyperAlpha

lemma sliceProj_memℓp (m : ℤ) (ψ : HyperHilb) :
    Memℓp (fun w => if splitGt m w = 0 then ψ w else 0) 2 := by
  have hψ := (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun w => ?_) hψ
  split_ifs <;> simp

def sliceProjFun (m : ℤ) (ψ : HyperHilb) : HyperHilb :=
  ⟨fun w => if splitGt m w = 0 then ψ w else 0, sliceProj_memℓp m ψ⟩

@[simp] lemma sliceProjFun_apply (m : ℤ) (ψ : HyperHilb) (w : Word) :
    sliceProjFun m ψ w = if splitGt m w = 0 then ψ w else 0 := rfl

/-- Coordinate projection `P_m` onto words supported on `(-∞, m]`. -/
def sliceProj (m : ℤ) : HyperHilb →L[ℂ] HyperHilb :=
  LinearMap.mkContinuous
    { toFun := sliceProjFun m
      map_add' := fun ψ₁ ψ₂ => by
        ext w
        simp only [sliceProjFun_apply, FunLike.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext w
        simp only [sliceProjFun_apply, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun ψ => by
      change ‖sliceProjFun m ψ‖ ≤ 1 * ‖ψ‖
      rw [one_mul]
      have h1 : ‖sliceProjFun m ψ‖ ^ (2 : ℝ≥0∞).toReal =
          ∑' w : Word, ‖if splitGt m w = 0 then ψ w else 0‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by norm_num) (sliceProjFun m ψ)
      have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' w : Word, ‖ψ w‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by norm_num) ψ
      norm_cast at h1 h2
      have hle : ‖sliceProjFun m ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [h1, h2]
        have hs1 : Summable (fun w : Word => ‖if splitGt m w = 0 then ψ w else 0‖ ^ 2) := by
          simpa using (lp.memℓp (sliceProjFun m ψ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have hs2 : Summable (fun w : Word => ‖ψ w‖ ^ 2) := by
          simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact hs1.tsum_le_tsum (fun w => by split_ifs <;> simp) hs2
      nlinarith [norm_nonneg ψ, norm_nonneg (sliceProjFun m ψ)])

@[simp] lemma sliceProj_apply (m : ℤ) (ψ : HyperHilb) (w : Word) :
    sliceProj m ψ w = if splitGt m w = 0 then ψ w else 0 := rfl

lemma sliceProj_basisVec (m : ℤ) (w : Word) :
    sliceProj m (basisVec w) = if splitGt m w = 0 then basisVec w else 0 := by
  ext u
  rw [sliceProj_apply]
  by_cases hw : splitGt m w = 0 <;> by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hw, basisVec, lp.single_apply_ne 2 w 1 hu]
  · subst hu; simp [hw]
  · simp [hw, basisVec, lp.single_apply_ne 2 w 1 hu]

/-- Bijection `Word ≃ {ℓ // splitGt m ℓ = 0} × {r // splitLe m r = 0}`. -/
def wordSplitEquiv (m : ℤ) :
    Word ≃ { ℓ : Word // splitGt m ℓ = 0 } × { r : Word // splitLe m r = 0 } where
  toFun w :=
    (⟨splitLe m w, by
        apply Finsupp.ext; intro j
        by_cases h : m < j
        · have hle : ¬ j ≤ m := by omega
          simp [h, hle]
        · simp [h]⟩,
     ⟨splitGt m w, by
        apply Finsupp.ext; intro j
        by_cases h : j ≤ m
        · have hgt : ¬ m < j := by omega
          simp [h, hgt]
        · simp [h]⟩)
  invFun p := wordMul p.1.1 p.2.1
  left_inv w := wordMul_splitLe_splitGt m w
  right_inv := by
    rintro ⟨⟨ℓ, hℓ⟩, ⟨r, hr⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · rw [splitLe_wordMul, hr, wordMul_zero_right]
      simpa [hℓ, wordMul_zero_right] using wordMul_splitLe_splitGt m ℓ
    · rw [splitGt_wordMul, hℓ, wordMul_zero_left]
      simpa [hr, wordMul_zero_left] using wordMul_splitLe_splitGt m r

lemma norm_sq_sliceProj_leftOp (m : ℤ) (ψ : HyperHilb) (r : { r : Word // splitLe m r = 0 }) :
    ‖sliceProj m (leftOp r.1 ψ)‖ ^ 2 =
      ∑' ℓ : { ℓ : Word // splitGt m ℓ = 0 }, ‖ψ (wordMul ℓ.1 r.1)‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) (sliceProj m (leftOp r.1 ψ))
  norm_cast at h
  rw [h, ← tsum_subtype_eq_of_support_subset (s := { ℓ : Word | splitGt m ℓ = 0 })]
  · refine tsum_congr fun ℓ => ?_
    have hℓ : splitGt m ℓ.1 = 0 := ℓ.2
    rw [sliceProj_apply, ite_eq_left hℓ, leftOp_apply, norm_mul, norm_wordPhase, one_mul,
      wordMul_comm r.1 ℓ.1]
  · intro u hu
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hu ⊢
    by_contra hne
    simp [sliceProj_apply, hne] at hu

lemma tsum_norm_sq_sliceProj_leftOp (m : ℤ) (ψ : HyperHilb) :
    Summable (fun r : { r : Word // splitLe m r = 0 } => ‖sliceProj m (leftOp r.1 ψ)‖ ^ 2) ∧
    ∑' w : Word, ‖ψ w‖ ^ 2 =
      ∑' r : { r : Word // splitLe m r = 0 }, ‖sliceProj m (leftOp r.1 ψ)‖ ^ 2 := by
  have hψ := (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hψ2 : Summable (fun w : Word => ‖ψ w‖ ^ 2) := by simpa using hψ
  have hpair : Summable (fun q : { r : Word // splitLe m r = 0 } × { ℓ : Word // splitGt m ℓ = 0 } =>
      ‖ψ (wordMul q.2.1 q.1.1)‖ ^ 2) := by
    have hcomp := (hψ2.comp_injective (wordSplitEquiv m).symm.injective).comp_injective
      (Equiv.prodComm _ _).injective
    simpa only [Function.comp_def, wordSplitEquiv, Equiv.coe_fn_symm_mk,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using hcomp
  have hprod := (summable_prod_of_nonneg (fun q => by dsimp; positivity)).mp hpair
  have hr_sum : Summable (fun r : { r : Word // splitLe m r = 0 } =>
      ‖sliceProj m (leftOp r.1 ψ)‖ ^ 2) := by
    simpa only [norm_sq_sliceProj_leftOp] using hprod.2
  refine ⟨hr_sum, ?_⟩
  rw [← Equiv.tsum_eq (wordSplitEquiv m).symm, ← Equiv.tsum_eq (Equiv.prodComm _ _)]
  simp only [wordSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap]
  rw [hpair.tsum_prod' hprod.1]
  exact tsum_congr fun r => (norm_sq_sliceProj_leftOp m ψ r).symm

lemma condExp_slice_tsum_le (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb)
    (r : { r : Word // splitLe m r = 0 }) :
    ∑' ℓ : { ℓ : Word // splitGt m ℓ = 0 },
      ‖(T (sliceProj m (leftOp r.1 ψ))) ℓ.1‖ ^ 2 ≤
    ‖T‖ ^ 2 * ‖sliceProj m (leftOp r.1 ψ)‖ ^ 2 := by
  have hTψ : Summable (fun u : Word => ‖(T (sliceProj m (leftOp r.1 ψ))) u‖ ^ 2) := by
    simpa using (lp.memℓp (T (sliceProj m (leftOp r.1 ψ)))).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsub : ∑' ℓ : { ℓ : Word // splitGt m ℓ = 0 },
      ‖(T (sliceProj m (leftOp r.1 ψ))) ℓ.1‖ ^ 2 ≤
      ∑' u : Word, ‖(T (sliceProj m (leftOp r.1 ψ))) u‖ ^ 2 :=
    Summable.tsum_subtype_le (fun u => ‖(T (sliceProj m (leftOp r.1 ψ))) u‖ ^ 2)
      { ℓ : Word | splitGt m ℓ = 0 } (fun _ => by positivity) hTψ
  have hnorm_eq : ∑' u : Word, ‖(T (sliceProj m (leftOp r.1 ψ))) u‖ ^ 2 =
      ‖T (sliceProj m (leftOp r.1 ψ))‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num) (T (sliceProj m (leftOp r.1 ψ)))
    norm_cast at h; exact h.symm
  calc ∑' ℓ : { ℓ : Word // splitGt m ℓ = 0 },
        ‖(T (sliceProj m (leftOp r.1 ψ))) ℓ.1‖ ^ 2
      ≤ ‖T (sliceProj m (leftOp r.1 ψ))‖ ^ 2 := hsub.trans_eq hnorm_eq
    _ ≤ (‖T‖ * ‖sliceProj m (leftOp r.1 ψ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    _ = ‖T‖ ^ 2 * ‖sliceProj m (leftOp r.1 ψ)‖ ^ 2 := mul_pow _ _ 2

lemma condExp_memℓp (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb) :
    Memℓp (fun w => (T (sliceProj m (leftOp (splitGt m w) ψ))) (splitLe m w)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hsum_r := (tsum_norm_sq_sliceProj_leftOp m ψ).1
  have hswap : Summable (fun q : { r : Word // splitLe m r = 0 } × { ℓ : Word // splitGt m ℓ = 0 } =>
      ‖(T (sliceProj m (leftOp q.1.1 ψ))) q.2.1‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun q => by dsimp; positivity)]
    refine ⟨fun r => ?_, Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity)
      (condExp_slice_tsum_le m T ψ) (hsum_r.mul_left _)⟩
    have hTψ : Summable (fun u : Word => ‖(T (sliceProj m (leftOp r.1 ψ))) u‖ ^ 2) := by
      simpa using (lp.memℓp (T (sliceProj m (leftOp r.1 ψ)))).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact hTψ.subtype _
  have hpair : Summable (fun p : { ℓ : Word // splitGt m ℓ = 0 } × { r : Word // splitLe m r = 0 } =>
      ‖(T (sliceProj m (leftOp p.2.1 ψ))) p.1.1‖ ^ 2) := by
    have hcomp := hswap.comp_injective (Equiv.prodComm _ _).injective
    simpa only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using hcomp
  have hfin : Summable (fun w : Word =>
      ‖(T (sliceProj m (leftOp (splitGt m w) ψ))) (splitLe m w)‖ ^ 2) := by
    have hcomp := hpair.comp_injective (wordSplitEquiv m).injective
    simpa only [Function.comp_def, wordSplitEquiv, Equiv.coe_fn_mk] using hcomp
  simpa using hfin

def condExpFun (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb) : HyperHilb :=
  ⟨fun w => (T (sliceProj m (leftOp (splitGt m w) ψ))) (splitLe m w), condExp_memℓp m T ψ⟩

@[simp] lemma condExpFun_apply (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb) (w : Word) :
    condExpFun m T ψ w = (T (sliceProj m (leftOp (splitGt m w) ψ))) (splitLe m w) := rfl

/-- Slice-by-slice conditional expectation operator `E_m(T) = (P_m T P_m) ⊗ I_{>m}` on `HyperHilb`. -/
def condExpOp (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) : HyperHilb →L[ℂ] HyperHilb :=
  LinearMap.mkContinuous
    { toFun := condExpFun m T
      map_add' := fun ψ₁ ψ₂ => by ext w; simp [map_add]
      map_smul' := fun c ψ => by ext w; simp [map_smul] }
    ‖T‖
    (fun ψ => by
      change ‖condExpFun m T ψ‖ ≤ ‖T‖ * ‖ψ‖
      have h1 : ‖condExpFun m T ψ‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖ψ‖ ^ 2 := by
        have hLHS := lp.norm_rpow_eq_tsum (by norm_num) (condExpFun m T ψ)
        have hRHS := lp.norm_rpow_eq_tsum (by norm_num) ψ
        norm_cast at hLHS hRHS
        rw [hLHS, hRHS, ← Equiv.tsum_eq (wordSplitEquiv m).symm,
          ← Equiv.tsum_eq (Equiv.prodComm _ _)]
        have hsimp : ∀ q : { r : Word // splitLe m r = 0 } × { ℓ : Word // splitGt m ℓ = 0 },
            ‖condExpFun m T ψ (wordMul q.2.1 q.1.1)‖ ^ 2 =
            ‖(T (sliceProj m (leftOp q.1.1 ψ))) q.2.1‖ ^ 2 := by
          intro q
          have hle : splitLe m (wordMul q.2.1 q.1.1) = q.2.1 := by
            rw [splitLe_wordMul, q.1.2, wordMul_zero_right]
            simpa [q.2.2, wordMul_zero_right] using wordMul_splitLe_splitGt m q.2.1
          have hgt : splitGt m (wordMul q.2.1 q.1.1) = q.1.1 := by
            rw [splitGt_wordMul, q.2.2, wordMul_zero_left]
            simpa [q.1.2, wordMul_zero_left] using wordMul_splitLe_splitGt m q.1.1
          simp only [condExpFun_apply, hle, hgt]
        simp only [wordSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap, hsimp]
        have hmem2 : Summable (fun w : Word => ‖condExpFun m T ψ w‖ ^ 2) := by
          simpa using (lp.memℓp (condExpFun m T ψ)).summable
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have hswap_sum : Summable (fun q : { r : Word // splitLe m r = 0 } × { ℓ : Word // splitGt m ℓ = 0 } =>
            ‖(T (sliceProj m (leftOp q.1.1 ψ))) q.2.1‖ ^ 2) := by
          have hcomp := (hmem2.comp_injective (wordSplitEquiv m).symm.injective).comp_injective
            (Equiv.prodComm _ _).injective
          simpa only [Function.comp_def, wordSplitEquiv, Equiv.coe_fn_symm_mk,
            Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsimp] using hcomp
        have hprod := (summable_prod_of_nonneg (fun q => by dsimp; positivity)).mp hswap_sum
        rw [hswap_sum.tsum_prod' hprod.1]
        obtain ⟨hr_sum, hψ_eq⟩ := tsum_norm_sq_sliceProj_leftOp m ψ
        rw [hψ_eq, ← tsum_mul_left]
        exact hprod.2.tsum_le_tsum (condExp_slice_tsum_le m T ψ) (hr_sum.mul_left _)
      have hnonneg : 0 ≤ ‖T‖ * ‖ψ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (condExpFun m T ψ), mul_pow ‖T‖ ‖ψ‖ 2])

@[simp] lemma condExpOp_apply (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) (ψ : HyperHilb) (w : Word) :
    condExpOp m T ψ w = (T (sliceProj m (leftOp (splitGt m w) ψ))) (splitLe m w) := rfl

lemma condExpOp_basisVec_apply (m : ℤ) (T : HyperHilb →L[ℂ] HyperHilb) (u w : Word) :
    condExpOp m T (basisVec u) w =
      if splitGt m w = splitGt m u then (T (basisVec (splitLe m u))) (splitLe m w) else 0 := by
  rw [condExpOp_apply, leftOp_basisVec, map_smul, sliceProj_basisVec]
  have hgt : splitGt m (wordMul (splitGt m w) u) = wordMul (splitGt m w) (splitGt m u) := by
    rw [splitGt_wordMul]
    congr 1
    apply Finsupp.ext; intro j; by_cases h : m < j <;> simp [h]
  rw [hgt]
  by_cases heq : splitGt m w = splitGt m u
  · rw [ite_eq_left heq, heq, wordMul_self, ite_eq_left rfl]
    have hph : wordPhase (splitGt m u) u = 1 := by
      have h := wordPhase_split m (splitGt m u) u
      have hle0 : splitLe m (splitGt m u) = 0 := by
        apply Finsupp.ext; intro j
        by_cases h1 : j ≤ m
        · have h2 : ¬ m < j := by omega
          simp [h1, h2]
        · simp [h1]
      have hgt0 : splitGt m (splitGt m u) = splitGt m u := by
        apply Finsupp.ext; intro j; by_cases h1 : m < j <;> simp [h1]
      rw [h, hle0, wordPhase_zero_left, one_mul, hgt0, wordPhase_self]
    have hmul : wordMul (splitGt m u) u = splitLe m u := by
      calc wordMul (splitGt m u) u
          = wordMul (splitGt m u) (wordMul (splitLe m u) (splitGt m u)) := by
              rw [wordMul_splitLe_splitGt]
        _ = wordMul (splitGt m u) (wordMul (splitGt m u) (splitLe m u)) := by
              rw [wordMul_comm (splitLe m u)]
        _ = splitLe m u := wordMul_left_cancel _ _
    rw [hph, one_smul, hmul]
  · rw [ite_eq_right heq]
    have hne : wordMul (splitGt m w) (splitGt m u) ≠ 0 := by
      intro h0
      apply heq
      have := congrArg (wordMul (splitGt m w)) h0
      rw [wordMul_left_cancel, wordMul_zero_right] at this
      exact this.symm
    rw [ite_eq_right hne, smul_zero, map_zero]
    rfl

lemma condExpOp_mem_hyperFilt (m : ℤ) {T : HyperHilb →L[ℂ] HyperHilb} (hT : T ∈ hyperM) :
    condExpOp m T ∈ hyperFilt m := by
  rintro _ (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
  · apply clm_ext_of_basisVec; intro u
    ext w
    rw [clm_mul_apply, clm_mul_apply]
    have hRHS : (condExpOp m T) (rightOp v (basisVec u)) w =
        if splitGt m w = wordMul (splitGt m u) (splitGt m v) then
          wordPhase (splitGt m u) (splitGt m v) *
            ((T * rightOp (splitLe m v)) (basisVec (splitLe m u))) (splitLe m w)
        else 0 := by
      rw [rightOp_basisVec, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        condExpOp_basisVec_apply, splitGt_wordMul, splitLe_wordMul, wordPhase_split m u v]
      split_ifs with h
      · rw [clm_mul_apply, rightOp_basisVec, map_smul, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp
    have hLHS : rightOp v (condExpOp m T (basisVec u)) w =
        if splitGt m w = wordMul (splitGt m u) (splitGt m v) then
          wordPhase (splitGt m u) (splitGt m v) *
            ((rightOp (splitLe m v) * T) (basisVec (splitLe m u))) (splitLe m w)
        else 0 := by
      simp only [rightOp, weightedPermOp_apply, wordMulEquiv, Equiv.coe_fn_symm_mk,
        condExpOp_basisVec_apply, splitGt_wordMul, splitLe_wordMul]
      have hcomm_eq : (wordMul (splitGt m v) (splitGt m w) = splitGt m u) ↔
          (splitGt m w = wordMul (splitGt m u) (splitGt m v)) := by
        constructor
        · intro h
          rw [← h, wordMul_comm (splitGt m v), wordMul_right_cancel]
        · intro h
          rw [h, wordMul_comm (splitGt m u), wordMul_left_cancel]
      rw [if_congr hcomm_eq rfl rfl]
      split_ifs with h
      · dsimp only [clm_mul_apply, weightedPermOp_apply, wordMulEquiv, Equiv.coe_fn_symm_mk]
        rw [wordPhase_split m (wordMul w v) v, splitLe_wordMul, splitGt_wordMul, h,
          wordMul_right_cancel]
        ring
      · simp
    rw [hLHS, hRHS, hT (rightOp (splitLe m v)) ⟨splitLe m v, rfl⟩]
  · apply clm_ext_of_basisVec; intro u
    ext w
    rw [clm_mul_apply, clm_mul_apply]
    have hv_gt : splitGt m v = v := by
      simpa [hv, wordMul_zero_left] using wordMul_splitLe_splitGt m v
    simp only [leftOp_basisVec, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      condExpOp_basisVec_apply, splitGt_wordMul, splitLe_wordMul, hv, hv_gt, wordMul_zero_left]
    simp only [leftOp, weightedPermOp_apply, wordMulEquiv, Equiv.coe_fn_symm_mk,
      condExpOp_basisVec_apply, splitGt_wordMul, splitLe_wordMul, hv, hv_gt, wordMul_zero_left]
    have hiff : (wordMul v (splitGt m w) = splitGt m u) ↔ (splitGt m w = wordMul v (splitGt m u)) := by
      constructor
      · intro h; rw [← h, wordMul_left_cancel]
      · intro h; rw [h, wordMul_left_cancel]
    rw [if_congr hiff rfl rfl]
    split_ifs with h
    · have hph1 : wordPhase v (wordMul v w) = wordPhase v (splitGt m u) := by
        rw [wordPhase_split m v (wordMul v w), hv, wordPhase_zero_left, one_mul, hv_gt,
          splitGt_wordMul, hv_gt, h, wordMul_left_cancel]
      have hph2 : wordPhase v u = wordPhase v (splitGt m u) := by
        rw [wordPhase_split m v u, hv, wordPhase_zero_left, one_mul, hv_gt]
      rw [hph1, hph2]
    · simp

lemma condExpOp_trace_eq (m : ℤ) {Y T : HyperHilb →L[ℂ] HyperHilb}
    (hY : Y ∈ hyperFilt m) (_hT : T ∈ hyperM) :
    ⟪vacuum, (Y * condExpOp m T) vacuum⟫ = ⟪vacuum, (Y * T) vacuum⟫ := by
  have hYstar : star Y ∈ hyperFilt m := star_mem hY
  have hYstar_slice : sliceProj m ((star Y) vacuum) = (star Y) vacuum := by
    ext w
    rw [sliceProj_apply]
    split_ifs with hgt
    · rfl
    · symm
      have hne : ∃ j, m < j ∧ w j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hgt
        apply Finsupp.ext; intro j
        simp only [splitGt_apply, zero_apply]
        split_ifs with hj
        · exact hall j hj
        · rfl
      obtain ⟨j, hj, hwj⟩ := hne
      obtain ⟨b, hb⟩ := pauli_anticommute (w j) hwj
      let v : Word := Finsupp.single j b
      have hv_le : splitLe m v = 0 := by
        apply Finsupp.ext; intro i
        simp only [splitLe_apply, v, Finsupp.single_apply, zero_apply]
        split_ifs with hi1 hi2
        · omega
        · rfl
        · rfl
      have hLcomm : leftOp v * star Y = star Y * leftOp v :=
        hYstar (leftOp v) (Or.inr ⟨v, hv_le, rfl⟩)
      have hRcomm : rightOp v * star Y = star Y * rightOp v :=
        hYstar (rightOp v) (Or.inl ⟨v, rfl⟩)
      have heq_vec : leftOp v ((star Y) vacuum) = rightOp v ((star Y) vacuum) := by
        calc leftOp v ((star Y) vacuum)
            = (leftOp v * star Y) vacuum := rfl
          _ = (star Y * leftOp v) vacuum := by rw [hLcomm]
          _ = (star Y) (basisVec v) := by simp [leftOp_vacuum]
          _ = (star Y * rightOp v) vacuum := by simp [rightOp_vacuum]
          _ = (rightOp v * star Y) vacuum := by rw [← hRcomm]
          _ = rightOp v ((star Y) vacuum) := rfl
      have hcoord := congrArg (fun ψ : HyperHilb => ψ (wordMul v w)) heq_vec
      simp only [leftOp, rightOp, weightedPermOp_apply, wordMulEquiv, Equiv.coe_fn_symm_mk] at hcoord
      rw [wordMul_left_cancel, wordMul_comm v w, wordMul_right_cancel] at hcoord
      have hphL : wordPhase v w = pauliPhase b (w j) := by
        have hsupp : v.support ⊆ {j} := Finsupp.support_single_subset
        rw [wordPhase_eq_prod_of_subset hsupp, Finset.prod_singleton]
        simp [v]
      have hphR : wordPhase w v = pauliPhase (w j) b := by
        rw [← star_wordPhase, hphL, star_pauliPhase]
      rw [hphL, hphR, hb, neg_mul] at hcoord
      have h2 : (2 : ℂ) * (pauliPhase (w j) b * (star Y) vacuum w) = 0 := by
        linear_combination -hcoord
      have hnz : pauliPhase (w j) b ≠ 0 := by
        intro hz
        have := norm_pauliPhase (w j) b
        rw [hz, norm_zero] at this
        norm_num at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hnz
  have hcond_vac : condExpOp m T vacuum = sliceProj m (T vacuum) := by
    ext w
    rw [vacuum, condExpOp_basisVec_apply, sliceProj_apply]
    have hgt0 : splitGt m (0 : Word) = 0 := by apply Finsupp.ext; intro j; simp
    have hle0 : splitLe m (0 : Word) = 0 := by apply Finsupp.ext; intro j; simp
    rw [hgt0, hle0]
    split_ifs with h
    · have hw : splitLe m w = w := by simpa [h, wordMul_zero_right] using wordMul_splitLe_splitGt m w
      rw [hw]
    · rfl
  have hproj_self : ∀ a b : HyperHilb, ⟪sliceProj m a, b⟫ = ⟪a, sliceProj m b⟫ := by
    intro a b
    simp only [lp.inner_eq_tsum, sliceProj_apply]
    refine tsum_congr fun w => ?_
    split_ifs <;> simp
  calc ⟪vacuum, (Y * condExpOp m T) vacuum⟫
      = ⟪(star Y) vacuum, condExpOp m T vacuum⟫ := by
          rw [clm_mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪(star Y) vacuum, sliceProj m (T vacuum)⟫ := by rw [hcond_vac]
    _ = ⟪sliceProj m ((star Y) vacuum), T vacuum⟫ := (hproj_self _ _).symm
    _ = ⟪(star Y) vacuum, T vacuum⟫ := by rw [hYstar_slice]
    _ = ⟪vacuum, (Y * T) vacuum⟫ := by
          rw [clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]

/-- The `τ`-preserving conditional expectation `E_m : hyperM →L[ℂ] hyperM` onto `hyperFilt m`. -/
def hyperCondExp (m : ℤ) : VNAElem hyperM →L[ℂ] VNAElem hyperM :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨condExpOp m T, hyperFilt_le_hyperM m (condExpOp_mem_hyperFilt m T.2)⟩
      map_add' := fun A B => by
        apply Subtype.ext; apply clm_ext_of_basisVec; intro u; ext w
        change condExpOp m ((A : HyperHilb →L[ℂ] HyperHilb) + (B : HyperHilb →L[ℂ] HyperHilb)) (basisVec u) w =
          condExpOp m (A : HyperHilb →L[ℂ] HyperHilb) (basisVec u) w +
          condExpOp m (B : HyperHilb →L[ℂ] HyperHilb) (basisVec u) w
        simp only [condExpOp_basisVec_apply]
        split_ifs <;> simp
      map_smul' := fun c A => by
        apply Subtype.ext; apply clm_ext_of_basisVec; intro u; ext w
        change condExpOp m (c • (A : HyperHilb →L[ℂ] HyperHilb)) (basisVec u) w =
          c * condExpOp m (A : HyperHilb →L[ℂ] HyperHilb) (basisVec u) w
        simp only [condExpOp_basisVec_apply]
        split_ifs <;> simp }
    1
    (fun T => by
      rw [one_mul]
      change ‖condExpOp m (T : HyperHilb →L[ℂ] HyperHilb)‖ ≤ ‖(T : HyperHilb →L[ℂ] HyperHilb)‖
      unfold condExpOp
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)

instance instIsClosedHyperM :
    IsClosed (hyperM.toStarSubalgebra : Set (HyperHilb →L[ℂ] HyperHilb)) :=
  VonNeumannAlgebra.isClosed_carrier hyperM

lemma hyperCondExp_isTauCondExp (m : ℤ) :
    IsTauCondExp hyperFiniteVNA (hyperFilt m) (hyperFilt_le_hyperM m) (hyperCondExp m) where
  mem_sub x := condExpOp_mem_hyperFilt m x.2
  trace_eq y hy x := condExpOp_trace_eq m hy x.2
  pos_pres x := by
    change ∃ y : VNAElem hyperM, hyperCondExp m (star x * x) = star y * y
    set a : VNAElem hyperM := hyperCondExp m (star x * x)
    have ha_star : star (a : HyperHilb →L[ℂ] HyperHilb) = (a : HyperHilb →L[ℂ] HyperHilb) := by
      apply clm_ext_of_basisVec; intro u; ext w
      rw [← inner_basisVec_left w, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_basisVec_left,
        starRingEnd_apply]
      change star (condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb))
        (basisVec w) u) = condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb))
        (basisVec u) w
      rw [condExpOp_basisVec_apply, condExpOp_basisVec_apply]
      by_cases heq : splitGt m w = splitGt m u
      · rw [ite_eq_left heq.symm, ite_eq_left heq, ← inner_basisVec_left (splitLe m u),
          ← inner_basisVec_left (splitLe m w), ← starRingEnd_apply, inner_conj_symm]
        rw [clm_mul_apply, clm_mul_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_left]
      · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, star_zero]
    have ha_pos_op : ContinuousLinearMap.IsPositive (a : HyperHilb →L[ℂ] HyperHilb) := by
      rw [ContinuousLinearMap.isPositive_iff_complex]
      intro ψ
      have hinner_eq : ⟪(a : HyperHilb →L[ℂ] HyperHilb) ψ, ψ⟫ =
          ∑' r : { r : Word // splitLe m r = 0 },
            ((‖(x : HyperHilb →L[ℂ] HyperHilb) (sliceProj m (leftOp r.1 ψ))‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) *
          (x : HyperHilb →L[ℂ] HyperHilb)) ψ, ψ⟫ = _
        rw [lp.inner_eq_tsum, ← Equiv.tsum_eq (wordSplitEquiv m).symm,
          ← Equiv.tsum_eq (Equiv.prodComm _ _)]
        have hs : Summable (fun w : Word =>
            ⟪(condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) *
              (x : HyperHilb →L[ℂ] HyperHilb)) ψ) w, ψ w⟫) :=
          lp.summable_inner _ _
        have hsum_all : Summable (fun p : { r : Word // splitLe m r = 0 } × { ℓ : Word // splitGt m ℓ = 0 } =>
            ⟪(condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb)) ψ)
              (wordMul p.2.1 p.1.1), ψ (wordMul p.2.1 p.1.1)⟫) := by
          have hcomp := (hs.comp_injective (wordSplitEquiv m).symm.injective).comp_injective
            (Equiv.prodComm _ _).injective
          simpa only [Function.comp_def, wordSplitEquiv, Equiv.coe_fn_symm_mk,
            Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using hcomp
        simp only [wordSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap]
        have hrow : ∀ r : { r : Word // splitLe m r = 0 },
            Summable (fun ℓ : { ℓ : Word // splitGt m ℓ = 0 } =>
              ⟪(condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb)) ψ)
                (wordMul ℓ.1 r.1), ψ (wordMul ℓ.1 r.1)⟫) := fun r => by
          have hcomp := hsum_all.comp_injective (i := fun ℓ => (r, ℓ))
            (fun _ _ h => (Prod.mk.inj h).2)
          simpa only [Function.comp_def] using hcomp
        rw [hsum_all.tsum_prod' hrow]
        refine tsum_congr fun r => ?_
        set φ : HyperHilb := sliceProj m (leftOp r.1 ψ)
        have hterm : ∀ ℓ : { ℓ : Word // splitGt m ℓ = 0 },
            ⟪(condExpOp m (star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb)) ψ)
              (wordMul ℓ.1 r.1), ψ (wordMul ℓ.1 r.1)⟫ =
            ⟪((star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb)) φ) ℓ.1, φ ℓ.1⟫ := by
          intro ℓ
          have hle : splitLe m (wordMul ℓ.1 r.1) = ℓ.1 := by
            rw [splitLe_wordMul, r.2, wordMul_zero_right]
            simpa [ℓ.2, wordMul_zero_right] using wordMul_splitLe_splitGt m ℓ.1
          have hgt : splitGt m (wordMul ℓ.1 r.1) = r.1 := by
            rw [splitGt_wordMul, ℓ.2, wordMul_zero_left]
            simpa [r.2, wordMul_zero_left] using wordMul_splitLe_splitGt m r.1
          have hph : wordPhase r.1 (wordMul r.1 ℓ.1) = 1 := by
            rw [wordPhase_flip_eq_star, wordPhase_disjoint (by
              have hr' : r.1 = splitGt m r.1 := by
                simpa [r.2, wordMul_zero_left] using (wordMul_splitLe_splitGt m r.1).symm
              have hℓ' : ℓ.1 = splitLe m ℓ.1 := by
                simpa [ℓ.2, wordMul_zero_right] using (wordMul_splitLe_splitGt m ℓ.1).symm
              rw [hr', hℓ']
              exact (disjoint_splitLe_splitGt m ℓ.1 r.1).symm), star_one]
          rw [condExpOp_apply, hle, hgt]
          have hφ : φ ℓ.1 = ψ (wordMul ℓ.1 r.1) := by
            rw [show φ = sliceProj m (leftOp r.1 ψ) from rfl, sliceProj_apply, ite_eq_left ℓ.2,
              leftOp_apply, hph, one_mul, wordMul_comm r.1 ℓ.1]
          rw [hφ]
        simp_rw [hterm]
        have hsub : ∑' ℓ : { ℓ : Word // splitGt m ℓ = 0 },
            ⟪((star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb)) φ) ℓ.1, φ ℓ.1⟫ =
            ⟪(star (x : HyperHilb →L[ℂ] HyperHilb) * (x : HyperHilb →L[ℂ] HyperHilb)) φ, φ⟫ := by
          rw [lp.inner_eq_tsum,
            ← tsum_subtype_eq_of_support_subset (s := { ℓ : Word | splitGt m ℓ = 0 })]
          · rfl
          · intro u hu
            simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hu ⊢
            by_contra hne
            have h0 : φ u = 0 := by simp [φ, sliceProj_apply, hne]
            rw [h0, inner_zero_right] at hu
            exact hu rfl
        rw [hsub, clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      rw [hinner_eq, ← Complex.ofReal_tsum]
      exact ⟨by simp, by simpa using (tsum_nonneg fun r : { r : Word // splitLe m r = 0 } =>
        sq_nonneg ‖(x : HyperHilb →L[ℂ] HyperHilb) (sliceProj m (leftOp r.1 ψ))‖)⟩
    have ha_sa : IsSelfAdjoint a := Subtype.ext ha_star
    have ha_op_sa : IsSelfAdjoint (a : HyperHilb →L[ℂ] HyperHilb) := ha_star
    have hspecC : spectrum ℂ a = spectrum ℂ (a : HyperHilb →L[ℂ] HyperHilb) :=
      StarSubalgebra.spectrum_eq (S := hyperM.toStarSubalgebra) (a := a)
    have hspecR : spectrum ℝ a = spectrum ℝ (a : HyperHilb →L[ℂ] HyperHilb) := by
      rw [← ha_sa.spectrumRestricts.image, ← ha_op_sa.spectrumRestricts.image, hspecC]
    have hqspec : QuasispectrumRestricts a ContinuousMap.realToNNReal := by
      rw [QuasispectrumRestricts.nnreal_iff, quasispectrum_eq_spectrum_union_zero ℝ a, hspecR,
        ← quasispectrum_eq_spectrum_union_zero ℝ (a : HyperHilb →L[ℂ] HyperHilb),
        ← QuasispectrumRestricts.nnreal_iff]
      exact ha_pos_op.spectrumRestricts
    obtain ⟨y, hy_sa, -, hy_sq⟩ :=
      CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts ha_sa hqspec
    exact ⟨y, by rw [hy_sa.star_eq, hy_sq]⟩
  norm_le x := by
    change ‖condExpOp m (x : HyperHilb →L[ℂ] HyperHilb)‖ ≤ ‖(x : HyperHilb →L[ℂ] HyperHilb)‖
    unfold condExpOp
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Tail conditional expectation `E_𝒯(T) = τ(T) • 1` on `hyperM`. -/
def hyperCondExpTail : VNAElem hyperM →L[ℂ] VNAElem hyperM :=
  (hyperTau).smulRight (1 : VNAElem hyperM)

/-- Every element of `hyperTail` is a scalar multiple of `1` (`HasTrivialTail`). -/
lemma hyperTail_trivial (T : VNAElem hyperM) (hT : (T : HyperHilb →L[ℂ] HyperHilb) ∈ hyperTail) :
    T = hyperTau T • (1 : VNAElem hyperM) := by
  have h0 : (T - hyperTau T • (1 : VNAElem hyperM) : VNAElem hyperM) = 0 := by
    apply hyperFiniteVNA.τ_faithful
    have hvac : ((T - hyperTau T • (1 : VNAElem hyperM) : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb) vacuum = 0 := by
      ext w
      by_cases hw : w = 0
      · subst hw
        change ((T : HyperHilb →L[ℂ] HyperHilb) vacuum) 0 - hyperTau T * vacuum 0 = 0
        rw [← inner_basisVec_left 0 ((T : HyperHilb →L[ℂ] HyperHilb) vacuum), hyperTau_apply]
        simp [vacuum, basisVec]
      · have hne : ∃ j, w j ≠ 0 := by
          by_contra hall; push Not at hall; exact hw (by apply Finsupp.ext; intro j; exact hall j)
        obtain ⟨j, hwj⟩ := hne
        obtain ⟨b, hb⟩ := pauli_anticommute (w j) hwj
        let v : Word := Finsupp.single j b
        have hLcomm : leftOp v * (T : HyperHilb →L[ℂ] HyperHilb) =
            (T : HyperHilb →L[ℂ] HyperHilb) * leftOp v := hT (leftOp v) (Or.inr ⟨v, rfl⟩)
        have hRcomm : rightOp v * (T : HyperHilb →L[ℂ] HyperHilb) =
            (T : HyperHilb →L[ℂ] HyperHilb) * rightOp v := hT (rightOp v) (Or.inl ⟨v, rfl⟩)
        have heq_vec : leftOp v ((T : HyperHilb →L[ℂ] HyperHilb) vacuum) =
            rightOp v ((T : HyperHilb →L[ℂ] HyperHilb) vacuum) := by
          calc leftOp v ((T : HyperHilb →L[ℂ] HyperHilb) vacuum)
              = (leftOp v * (T : HyperHilb →L[ℂ] HyperHilb)) vacuum := rfl
            _ = ((T : HyperHilb →L[ℂ] HyperHilb) * leftOp v) vacuum := by rw [hLcomm]
            _ = (T : HyperHilb →L[ℂ] HyperHilb) (basisVec v) := by simp [leftOp_vacuum]
            _ = ((T : HyperHilb →L[ℂ] HyperHilb) * rightOp v) vacuum := by simp [rightOp_vacuum]
            _ = (rightOp v * (T : HyperHilb →L[ℂ] HyperHilb)) vacuum := by rw [← hRcomm]
            _ = rightOp v ((T : HyperHilb →L[ℂ] HyperHilb) vacuum) := rfl
        have hcoord := congrArg (fun ψ : HyperHilb => ψ (wordMul v w)) heq_vec
        simp only [leftOp, rightOp, weightedPermOp_apply, wordMulEquiv, Equiv.coe_fn_symm_mk] at hcoord
        rw [wordMul_left_cancel, wordMul_comm v w, wordMul_right_cancel] at hcoord
        have hphL : wordPhase v w = pauliPhase b (w j) := by
          rw [wordPhase_eq_prod_of_subset Finsupp.support_single_subset, Finset.prod_singleton]
          simp
        have hphR : wordPhase w v = pauliPhase (w j) b := by
          rw [← star_wordPhase, hphL, star_pauliPhase]
        rw [hphL, hphR, hb, neg_mul] at hcoord
        have h2 : (2 : ℂ) * (pauliPhase (w j) b * (T : HyperHilb →L[ℂ] HyperHilb) vacuum w) = 0 := by
          linear_combination -hcoord
        have hnz : pauliPhase (w j) b ≠ 0 := by
          intro hz; have := norm_pauliPhase (w j) b; rw [hz, norm_zero] at this; norm_num at this
        have hTw : (T : HyperHilb →L[ℂ] HyperHilb) vacuum w = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hnz
        change ((T : HyperHilb →L[ℂ] HyperHilb) vacuum) w - hyperTau T * vacuum w = 0
        rw [hTw, zero_sub, neg_eq_zero, mul_eq_zero]
        exact Or.inr (by simp [vacuum, basisVec, lp.single_apply_ne 2 0 1 hw])
    rw [hyperTau_apply]
    change ⟪vacuum, (star ((T - hyperTau T • (1 : VNAElem hyperM) : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb))
      (((T - hyperTau T • (1 : VNAElem hyperM) : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb) vacuum)⟫ = 0
    rw [hvac, map_zero, inner_zero_right]
  exact sub_eq_zero.mp h0

lemma hyperCondExpTail_isTauCondExp :
    IsTauCondExp hyperFiniteVNA hyperTail (fun _ hx => hyperFilt_le_hyperM 0 ((hyperTail_spec _).mp hx 0))
      hyperCondExpTail where
  mem_sub x := by
    change ((hyperTau x • (1 : VNAElem hyperM) : VNAElem hyperM) : HyperHilb →L[ℂ] HyperHilb) ∈ hyperTail
    exact hyperTail.toStarSubalgebra.smul_mem (one_mem hyperTail.toStarSubalgebra) (hyperTau x)
  trace_eq y hy x := by
    change hyperTau ((y : VNAElem hyperM) * hyperCondExpTail x) = hyperTau ((y : VNAElem hyperM) * x)
    have hyc : (y : VNAElem hyperM) = hyperTau y • (1 : VNAElem hyperM) := hyperTail_trivial y hy
    rw [hyc]
    have h1 : hyperTau (1 : VNAElem hyperM) = 1 := hyperFiniteVNA.τ_one
    simp [hyperCondExpTail, h1, mul_comm]
  pos_pres x := by
    have hpos : 0 ≤ (hyperTau (star x * x)).re ∧ (hyperTau (star x * x)).im = 0 :=
      hyperFiniteVNA.τ_pos x
    refine ⟨(Real.sqrt (hyperTau (star x * x)).re : ℂ) • (1 : VNAElem hyperM), ?_⟩
    change hyperTau (star x * x) • (1 : VNAElem hyperM) =
      star ((Real.sqrt (hyperTau (star x * x)).re : ℂ) • (1 : VNAElem hyperM)) *
      ((Real.sqrt (hyperTau (star x * x)).re : ℂ) • (1 : VNAElem hyperM))
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def, Complex.conj_ofReal]
    congr 1
    apply Complex.ext
    · rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt hpos.1]
    · rw [← Complex.ofReal_mul, Complex.ofReal_im, hpos.2]
  norm_le x := by
    change ‖hyperTau x • (1 : VNAElem hyperM)‖ ≤ ‖x‖
    rw [norm_smul]
    have h1 : ‖(1 : VNAElem hyperM)‖ ≤ 1 := by
      change ‖ContinuousLinearMap.id ℂ HyperHilb‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    have htau_op : ‖hyperTau‖ ≤ 1 := by
      unfold hyperTau
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    have htau : ‖hyperTau x‖ ≤ 1 * ‖x‖ :=
      (ContinuousLinearMap.le_opNorm hyperTau x).trans
        (mul_le_mul_of_nonneg_right htau_op (norm_nonneg x))
    calc ‖hyperTau x‖ * ‖(1 : VNAElem hyperM)‖
        ≤ ‖hyperTau x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖hyperTau x‖ := mul_one _
      _ ≤ 1 * ‖x‖ := htau
      _ = ‖x‖ := one_mul _

/-- The concrete `FilteredFiniteVNA HyperH` for the hyperfinite II₁ factor `⨂_ℤ (M₂(ℂ), tr₂)`. -/
@[reducible] def hyperFilteredVNA : FilteredFiniteVNA HyperH where
  toFiniteVNA := hyperFiniteVNA
  α := hyperAlpha
  α_tau x := by
    change hyperTau (hyperAlpha x) = hyperTau x
    rw [hyperTau_apply, hyperTau_apply]
    change ⟪vacuum, (shiftOp * (x : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) vacuum⟫ = _
    have hstar_vac : (star shiftOp) vacuum = vacuum := by
      have h0 : wordShiftEquiv.symm 0 = 0 := by apply Finsupp.ext; intro j; simp
      simpa [vacuum, h0] using shiftOp_star_basisVec 0
    rw [clm_mul_apply, clm_mul_apply, hstar_vac,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstar_vac]
  filt := hyperFilt
  filt_le := hyperFilt_le_hyperM
  filt_mono := hyperFilt_mono
  filt_cov m x := by
    constructor
    · intro hx _ hmem
      rcases hmem with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
      · exact (hyperAlpha x).2 (rightOp v) ⟨v, rfl⟩
      · have hL := hx (leftOp (wordShiftEquiv.symm v)) (Or.inr ⟨wordShiftEquiv.symm v, ?_, rfl⟩)
        · have hconj : leftOp v = shiftOp * leftOp (wordShiftEquiv.symm v) * star shiftOp := by
            simpa using (shiftOp_conj_leftOp (wordShiftEquiv.symm v)).symm
          rw [hconj]
          change (shiftOp * leftOp (wordShiftEquiv.symm v) * star shiftOp) *
              (shiftOp * (x : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) =
            (shiftOp * (x : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) *
              (shiftOp * leftOp (wordShiftEquiv.symm v) * star shiftOp)
          calc (shiftOp * leftOp (wordShiftEquiv.symm v) * star shiftOp) *
                (shiftOp * (x : HyperHilb →L[ℂ] HyperHilb) * star shiftOp)
              = shiftOp * (leftOp (wordShiftEquiv.symm v) * (star shiftOp * shiftOp) *
                  (x : HyperHilb →L[ℂ] HyperHilb)) * star shiftOp := by simp only [mul_assoc]
            _ = shiftOp * (leftOp (wordShiftEquiv.symm v) * (x : HyperHilb →L[ℂ] HyperHilb)) *
                  star shiftOp := by rw [shiftOp_star_mul, mul_one]
            _ = shiftOp * ((x : HyperHilb →L[ℂ] HyperHilb) * leftOp (wordShiftEquiv.symm v)) *
                  star shiftOp := by rw [hL]
            _ = shiftOp * ((x : HyperHilb →L[ℂ] HyperHilb) * (star shiftOp * shiftOp) *
                  leftOp (wordShiftEquiv.symm v)) * star shiftOp := by rw [shiftOp_star_mul, mul_one]
            _ = _ := by simp only [mul_assoc]
        · apply Finsupp.ext; intro j
          simp only [splitLe_apply, wordShiftEquiv_symm_apply, zero_apply]
          split_ifs with hj
          · have h1 : j + 1 ≤ m + 1 := by omega
            have h0 := congrArg (fun f : Word => f (j + 1)) hv
            simpa [h1] using h0
          · rfl
    · intro hx _ hmem
      rcases hmem with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
      · exact x.2 (rightOp v) ⟨v, rfl⟩
      · have hL := hx (leftOp (wordShiftEquiv v)) (Or.inr ⟨wordShiftEquiv v, ?_, rfl⟩)
        · have hconj : leftOp (wordShiftEquiv v) = shiftOp * leftOp v * star shiftOp :=
            (shiftOp_conj_leftOp v).symm
          rw [hconj] at hL
          change (shiftOp * leftOp v * star shiftOp) *
              (shiftOp * (x : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) =
            (shiftOp * (x : HyperHilb →L[ℂ] HyperHilb) * star shiftOp) *
              (shiftOp * leftOp v * star shiftOp) at hL
          have hstep := congrArg (fun A => star shiftOp * A * shiftOp) hL
          simpa only [mul_assoc, shiftOp_star_mul, shiftOp_star_mul_cancel, one_mul, mul_one] using hstep
        · apply Finsupp.ext; intro j
          simp only [splitLe_apply, wordShiftEquiv_apply, zero_apply]
          split_ifs with hj
          · have h1 : j - 1 ≤ m := by omega
            have h0 := congrArg (fun f : Word => f (j - 1)) hv
            simpa [h1] using h0
          · rfl
  filt_generates := hyperFilt_generates_raw
  tail := hyperTail
  tail_spec := hyperTail_spec
  E_filt := hyperCondExp
  isCondExp_filt := hyperCondExp_isTauCondExp
  E_tail := hyperCondExpTail
  isCondExp_tail := hyperCondExpTail_isTauCondExp

/-- Alias for `hyperFilteredVNA`. -/
abbrev hyperfiniteVNA : FilteredFiniteVNA HyperHilb := hyperFilteredVNA

@[simp] lemma hyperFilteredVNA_toFiniteVNA :
    hyperFilteredVNA.toFiniteVNA = hyperFiniteVNA := rfl

/-- WOT-generation of `hyperFilteredVNA.M` by `(hyperFilteredVNA.filt m)_{m ∈ ℤ}` (bicommutant form). -/
theorem hyperFilt_generates :
    Set.centralizer (Set.centralizer
      (⋃ m : ℤ, (hyperFilteredVNA.filt m : Set (HyperH →L[ℂ] HyperH)))) =
    (hyperFilteredVNA.M : Set (HyperH →L[ℂ] HyperH)) :=
  hyperFilt_generates_raw

/-! ### 6. Site-0 Pauli Observables, Noncommutativity, Trivial Tail, and `InNCLogDini` -/

/-- Site-0 Pauli `σ_x` operator in `hyperM`. -/
def pauliX0 : VNAElem hyperM :=
  ⟨leftOp (Finsupp.single 0 1), leftOp_mem_hyperM _⟩

/-- Site-0 Pauli `σ_z` operator in `hyperM`. -/
def pauliZ0 : VNAElem hyperM :=
  ⟨leftOp (Finsupp.single 0 3), leftOp_mem_hyperM _⟩

theorem hyperTrivialTail : hyperFilteredVNA.HasTrivialTail :=
  fun y hy => ⟨hyperTau y, hyperTail_trivial y hy⟩

lemma hyperfiniteVNA_hasTrivialTail : hyperfiniteVNA.HasTrivialTail :=
  hyperTrivialTail

theorem hyperM_noncommutative : pauliX0 * pauliZ0 ≠ pauliZ0 * pauliX0 := by
  intro heq
  have h1 := congrArg (fun T : VNAElem hyperM => (T : HyperHilb →L[ℂ] HyperHilb) vacuum (Finsupp.single 0 2)) heq
  change (leftOp (Finsupp.single 0 1) * leftOp (Finsupp.single 0 3)) vacuum (Finsupp.single 0 2) =
    (leftOp (Finsupp.single 0 3) * leftOp (Finsupp.single 0 1)) vacuum (Finsupp.single 0 2) at h1
  rw [leftOp_mul, leftOp_mul, clm_smul_apply, clm_smul_apply,
    leftOp_vacuum, leftOp_vacuum] at h1
  have hm1 : wordMul (Finsupp.single (0 : ℤ) (1 : Pauli)) (Finsupp.single 0 3) = Finsupp.single 0 2 := by
    apply Finsupp.ext; intro j
    by_cases hj : j = 0
    · subst hj; simp [pauliMul]
    · simp [hj, pauliMul]
  have hm2 : wordMul (Finsupp.single (0 : ℤ) (3 : Pauli)) (Finsupp.single 0 1) = Finsupp.single 0 2 := by
    rw [wordMul_comm, hm1]
  have hp1 : wordPhase (Finsupp.single (0 : ℤ) (1 : Pauli)) (Finsupp.single 0 3) = -Complex.I := by
    rw [wordPhase_eq_prod_of_subset Finsupp.support_single_subset, Finset.prod_singleton]
    simp [pauliPhase]
  have hp2 : wordPhase (Finsupp.single (0 : ℤ) (3 : Pauli)) (Finsupp.single 0 1) = Complex.I := by
    rw [wordPhase_eq_prod_of_subset Finsupp.support_single_subset, Finset.prod_singleton]
    simp [pauliPhase]
  rw [hm1, hm2, hp1, hp2] at h1
  simp [basisVec] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

theorem hyperFilteredVNA_noncommutative :
    ∃ a b : VNAElem hyperFilteredVNA.M, a * b ≠ b * a :=
  ⟨pauliX0, pauliZ0, hyperM_noncommutative⟩

lemma pauliZ0_isSelfAdjoint : IsSelfAdjoint pauliZ0 :=
  Subtype.ext (leftOp_star _)

lemma pauliZ0_star : star pauliZ0 = pauliZ0 :=
  pauliZ0_isSelfAdjoint

lemma pauliZ0_sq : pauliZ0 * pauliZ0 = 1 := by
  apply Subtype.ext
  change leftOp (Finsupp.single 0 3) * leftOp (Finsupp.single 0 3) = 1
  rw [leftOp_mul, wordMul_self, wordPhase_self, one_smul, leftOp_zero]

lemma pauliZ0_pow_two : pauliZ0 ^ 2 = 1 := by
  rw [sq, pauliZ0_sq]

lemma pauliZ0_norm : ‖pauliZ0‖ = 1 := by
  apply le_antisymm
  · change ‖leftOp (Finsupp.single 0 3)‖ ≤ 1
    unfold leftOp weightedPermOp
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have hvac : ‖vacuum‖ = 1 := by simp [vacuum, basisVec, lp.norm_single]
    have himg : ‖(pauliZ0 : HyperH →L[ℂ] HyperH) vacuum‖ = 1 := by
      change ‖leftOp (Finsupp.single 0 3) vacuum‖ = 1
      rw [leftOp_vacuum]
      simp [basisVec, lp.norm_single]
    calc (1 : ℝ) = ‖(pauliZ0 : HyperH →L[ℂ] HyperH) vacuum‖ := himg.symm
      _ ≤ ‖(pauliZ0 : HyperH →L[ℂ] HyperH)‖ * ‖vacuum‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖pauliZ0‖ := by rw [hvac, mul_one]; rfl

lemma pauliZ0_tau : hyperFilteredVNA.τ pauliZ0 = 0 := by
  change hyperTau pauliZ0 = 0
  rw [hyperTau_apply]
  change ⟪vacuum, leftOp (Finsupp.single 0 3) vacuum⟫ = 0
  rw [leftOp_vacuum, vacuum, inner_basisVec_basisVec, ite_eq_right]
  intro h
  have h0 := congrArg (fun f : Word => f 0) h
  simp at h0

lemma pauliZ0_ne_smul_one (c : ℂ) : pauliZ0 ≠ c • (1 : VNAElem hyperFilteredVNA.M) := by
  intro h
  have h1 : hyperFilteredVNA.τ pauliZ0 = hyperFilteredVNA.τ (c • (1 : VNAElem hyperFilteredVNA.M)) :=
    congrArg hyperFilteredVNA.τ h
  rw [pauliZ0_tau, map_smul, hyperFilteredVNA.τ_one, smul_eq_mul, mul_one] at h1
  subst h1
  have hnorm : ‖pauliZ0‖ = ‖(0 : ℂ) • (1 : VNAElem hyperFilteredVNA.M)‖ := congrArg norm h
  rw [pauliZ0_norm, zero_smul, norm_zero] at hnorm
  norm_num at hnorm

lemma pauliZ0_mem_filt_zero : (pauliZ0 : HyperH →L[ℂ] HyperH) ∈ hyperFilteredVNA.filt 0 := by
  apply leftOp_mem_hyperFilt
  apply Finsupp.ext; intro j
  simp only [splitGt_apply, Finsupp.single_apply, zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

lemma pauliZ0_E_filt_neg {m : ℤ} (hm : m < 0) : hyperFilteredVNA.E_filt m pauliZ0 = 0 := by
  apply Subtype.ext
  apply clm_ext_of_basisVec; intro u; ext w
  change condExpOp m (leftOp (Finsupp.single 0 3)) (basisVec u) w = 0
  rw [condExpOp_basisVec_apply]
  split_ifs with h
  · have hne : splitLe m w ≠ wordMul (Finsupp.single 0 3) (splitLe m u) := by
      intro heq
      have h0 := congrArg (fun f : Word => f 0) heq
      have hle : ¬ (0 : ℤ) ≤ m := by omega
      simp [hle, pauliMul] at h0
    rw [leftOp_basisVec, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, basisVec,
      lp.single_apply_ne 2 _ 1 hne, mul_zero]
  · rfl

lemma pauliZ0_E_filt_neg_one : hyperFilteredVNA.E_filt (-1) pauliZ0 = 0 :=
  pauliZ0_E_filt_neg (by decide)

lemma pauliZ0_E_filt_nonneg {m : ℤ} (hm : 0 ≤ m) : hyperFilteredVNA.E_filt m pauliZ0 = pauliZ0 := by
  have hmem : (pauliZ0 : HyperH →L[ℂ] HyperH) ∈ hyperFilteredVNA.filt m :=
    hyperFilteredVNA.filt_mono hm pauliZ0_mem_filt_zero
  have hdiff : hyperFilteredVNA.E_filt m pauliZ0 - pauliZ0 = 0 := by
    apply hyperFilteredVNA.τ_faithful
    set z := hyperFilteredVNA.E_filt m pauliZ0 - pauliZ0
    have hz_mem : (z : HyperH →L[ℂ] HyperH) ∈ hyperFilteredVNA.filt m :=
      sub_mem ((hyperFilteredVNA.isCondExp_filt m).mem_sub pauliZ0) hmem
    have htr := (hyperFilteredVNA.isCondExp_filt m).trace_eq (star z) (star_mem hz_mem) pauliZ0
    have hmul : star z * z = star z * hyperFilteredVNA.E_filt m pauliZ0 - star z * pauliZ0 :=
      mul_sub (star z) (hyperFilteredVNA.E_filt m pauliZ0) pauliZ0
    rw [hmul, map_sub, htr, sub_self]
  exact sub_eq_zero.mp hdiff

lemma pauliZ0_inNCLogDini : InNCLogDini hyperFilteredVNA pauliZ0 := by
  have h0 : ∀ L : ℕ, ((L : ℝ) + 1) * ncSymModulus hyperFilteredVNA pauliZ0 (2 ^ L) = 0 := by
    intro L
    have hpos : (1 : ℕ) ≤ 2 ^ L := Nat.one_le_two_pow
    have h1 : hyperFilteredVNA.E_filt ((2 ^ L : ℕ) : ℤ) pauliZ0 = pauliZ0 :=
      pauliZ0_E_filt_nonneg (by omega)
    have h2 : hyperFilteredVNA.E_filt (-((2 ^ L : ℕ) : ℤ)) pauliZ0 = 0 :=
      pauliZ0_E_filt_neg (by omega)
    have h3 : hyperFilteredVNA.E_tail pauliZ0 = 0 := by
      change hyperTau pauliZ0 • (1 : VNAElem hyperM) = 0
      rw [show hyperTau pauliZ0 = 0 from pauliZ0_tau, zero_smul]
    change ((L : ℝ) + 1) *
      (‖pauliZ0 - hyperFilteredVNA.E_filt ((2 ^ L : ℕ) : ℤ) pauliZ0‖ +
        ‖hyperFilteredVNA.E_filt (-((2 ^ L : ℕ) : ℤ)) pauliZ0 - hyperFilteredVNA.E_tail pauliZ0‖) = 0
    rw [h1, h2, h3, sub_self, sub_self, norm_zero, add_zero, mul_zero]
  rw [InNCLogDini]
  simp_rw [h0]
  exact summable_zero

/-- Shift iterate of `pauliZ0` is literally `leftOp (Finsupp.single n 3)` for every `n : ℤ`. -/
lemma iterAlpha_pauliZ0 (n : ℤ) :
    (iterStarAlgEquiv hyperFilteredVNA.α n pauliZ0 : HyperH →L[ℂ] HyperH) =
      leftOp (Finsupp.single n 3) := by
  have hnat : ∀ (m : ℕ),
      (iterNatStarAlgEquiv hyperAlpha m pauliZ0 : HyperH →L[ℂ] HyperH) =
        leftOp (Finsupp.single (m : ℤ) 3) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change shiftOp * (iterNatStarAlgEquiv hyperAlpha m pauliZ0 : HyperH →L[ℂ] HyperH) *
        star shiftOp = _
      rw [ih, shiftOp_conj_leftOp]
      congr 1
      apply Finsupp.ext; intro j
      simp only [wordShiftEquiv_apply, Finsupp.single_apply]
      by_cases h : j - 1 = (m : ℤ)
      · have h' : j = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : j ≠ ((m + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [ite_eq_right h, ite_eq_right h']
  have hneg : ∀ (m : ℕ),
      (iterNatStarAlgEquiv hyperAlpha.symm m pauliZ0 : HyperH →L[ℂ] HyperH) =
        leftOp (Finsupp.single (-(m : ℤ)) 3) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change star shiftOp * (iterNatStarAlgEquiv hyperAlpha.symm m pauliZ0 : HyperH →L[ℂ] HyperH) *
        shiftOp = _
      rw [ih]
      have hconj : star shiftOp * leftOp (Finsupp.single (-(m : ℤ)) 3) * shiftOp =
          leftOp (wordShiftEquiv.symm (Finsupp.single (-(m : ℤ)) 3)) := by
        calc star shiftOp * leftOp (Finsupp.single (-(m : ℤ)) 3) * shiftOp
            = star shiftOp * (shiftOp * leftOp (wordShiftEquiv.symm (Finsupp.single (-(m : ℤ)) 3)) *
                star shiftOp) * shiftOp := by
                rw [shiftOp_conj_leftOp, wordShiftEquiv.apply_symm_apply]
          _ = (star shiftOp * shiftOp) * leftOp (wordShiftEquiv.symm (Finsupp.single (-(m : ℤ)) 3)) *
                (star shiftOp * shiftOp) := by simp only [mul_assoc]
          _ = _ := by rw [shiftOp_star_mul, one_mul, mul_one]
      rw [hconj]
      congr 1
      apply Finsupp.ext; intro j
      simp only [wordShiftEquiv_symm_apply, Finsupp.single_apply]
      by_cases h : j + 1 = -(m : ℤ)
      · have h' : j = -((m + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : j ≠ -((m + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [ite_eq_right h, ite_eq_right h']
  cases n with
  | ofNat m => exact hnat m
  | negSucc m => exact hneg (m + 1)

end MultilinearErgodic.Hyperfinite
end
