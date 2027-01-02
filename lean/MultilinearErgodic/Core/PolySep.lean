-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Lemma 3.2: Polynomial Separation and Far-Range Martingale Peeling

Proves:
- Eventual strict monotonicity and linear separation `P_{σ(j+1)}(n) - P_{σ(j)}(n) ≥ c₀ n`
  for any admissible tuple `P_1, ..., P_k ∈ ℚ[X]`;
- Forward (if `P_{j_*}` increasing) or reversed (if `P_{j_*}` decreasing) martingale
  difference structure along residue classes mod `D_L = 2^{L+1} + 1` above the threshold
  `N_L ≥ max(n₀, ⌈4 · 2^L / c₀⌉)`, in both commutative and noncommutative settings.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter Set

namespace MultilinearErgodic

/-! ### 1. Auxiliary Lemmas for Polynomial Separation -/

private lemma evalInt_coe_rat {p : Polynomial ℚ} (hp : IsIntegerValued p) (n : ℤ) :
    ((evalInt p n : ℤ) : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨z, hz⟩ := hp n
  simp [evalInt, hz]

private lemma rat_pos_to_real (c : ℚ) (h : 0 < c) : (0 : ℝ) < (c : ℝ) := by
  exact_mod_cast h

private lemma rat_le_one_to_real (c : ℚ) (h : c ≤ 1) : (c : ℝ) ≤ 1 := by
  exact_mod_cast h

private lemma rat_mul_le_sub_to_real (c : ℚ) (n a b : ℤ)
    (h : c * (n : ℚ) ≤ (a : ℚ) - (b : ℚ)) :
    (c : ℝ) * (n : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
  have h1 : ((b : ℚ) + c * (n : ℚ) : ℚ) ≤ (a : ℚ) := by linarith
  have h2 : (((b : ℚ) + c * (n : ℚ) : ℚ) : ℝ) ≤ ((a : ℚ) : ℝ) := Rat.cast_mono h1
  push_cast at h2
  linarith

private lemma poly_linear_growth {q : Polynomial ℚ} (hq : 1 ≤ q.natDegree) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x : ℚ, (M : ℚ) ≤ x →
      (0 < q.leadingCoeff → (q.leadingCoeff / 2) * x ≤ q.eval x) ∧
      (q.leadingCoeff < 0 → q.eval x ≤ (q.leadingCoeff / 2) * x) ∧
      (|q.leadingCoeff| / 2) * x ≤ |q.eval x| := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hq
    omega
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hlc_abs : 0 < |q.leadingCoeff| := abs_pos.mpr hlc
  let d : ℕ := q.natDegree
  let B : ℚ := ∑ i ∈ Finset.range d, |q.coeff i|
  obtain ⟨M, hM⟩ := exists_nat_ge (max (1 : ℚ) (2 * B / |q.leadingCoeff|))
  have hM1_rat : (1 : ℚ) ≤ (M : ℚ) := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := by exact_mod_cast hM1_rat
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hx1 : (1 : ℚ) ≤ x := le_trans hM1_rat hx
  have hx0 : (0 : ℚ) ≤ x := by linarith
  have hxd : x ≤ x ^ d := by
    simpa [d] using pow_le_pow_right₀ hx1 hq
  have hrem : |q.eval x - q.leadingCoeff * x ^ d| ≤ (|q.leadingCoeff| / 2) * x ^ d := by
    have hsplit : q.eval x - q.leadingCoeff * x ^ d =
        ∑ i ∈ Finset.range d, q.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
      ring
    rw [hsplit]
    calc |∑ i ∈ Finset.range d, q.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |q.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range d, |q.coeff i| * x ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
      _ ≤ ∑ i ∈ Finset.range d, |q.coeff i| * x ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ d - 1 := by
            rw [Finset.mem_range] at hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi') (abs_nonneg _)
      _ = B * x ^ (d - 1) := by rw [← Finset.sum_mul]
      _ ≤ ((|q.leadingCoeff| / 2) * x) * x ^ (d - 1) := by
          have h2B : 2 * B ≤ (M : ℚ) * |q.leadingCoeff| :=
            (div_le_iff₀ hlc_abs).mp (le_trans (le_max_right _ _) hM)
          have hMx : |q.leadingCoeff| * (M : ℚ) ≤ |q.leadingCoeff| * x :=
            mul_le_mul_of_nonneg_left hx (le_of_lt hlc_abs)
          have hBx : B ≤ (|q.leadingCoeff| / 2) * x := by linarith
          exact mul_le_mul_of_nonneg_right hBx (pow_nonneg hx0 _)
      _ = (|q.leadingCoeff| / 2) * x ^ d := by
          rw [mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]
  have hpos : 0 < q.leadingCoeff → (q.leadingCoeff / 2) * x ≤ q.eval x := by
    intro hlc_pos
    have habs := abs_le.mp hrem
    have h1 : |q.leadingCoeff| = q.leadingCoeff := abs_of_pos hlc_pos
    rw [h1] at habs
    have h2 : (q.leadingCoeff / 2) * x ≤ (q.leadingCoeff / 2) * x ^ d :=
      mul_le_mul_of_nonneg_left hxd (by linarith)
    linarith [habs.1]
  have hneg : q.leadingCoeff < 0 → q.eval x ≤ (q.leadingCoeff / 2) * x := by
    intro hlc_neg
    have habs := abs_le.mp hrem
    have h1 : |q.leadingCoeff| = -q.leadingCoeff := abs_of_neg hlc_neg
    rw [h1] at habs
    have h2 : (-q.leadingCoeff / 2) * x ≤ (-q.leadingCoeff / 2) * x ^ d :=
      mul_le_mul_of_nonneg_left hxd (by linarith)
    linarith [habs.2]
  refine ⟨hpos, hneg, ?_⟩
  rcases lt_or_gt_of_ne hlc with hlt | hgt
  · have h1 := hneg hlt
    have h2 : |q.leadingCoeff| = -q.leadingCoeff := abs_of_neg hlt
    have h3 : q.eval x ≤ 0 := by
      have : (q.leadingCoeff / 2) * x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
      linarith
    rw [abs_of_nonpos h3, h2]
    linarith
  · have h1 := hpos hgt
    have h2 : |q.leadingCoeff| = q.leadingCoeff := abs_of_pos hgt
    have h3 : 0 ≤ q.eval x := by
      have : 0 ≤ (q.leadingCoeff / 2) * x :=
        mul_nonneg (by linarith) hx0
      linarith
    rw [abs_of_nonneg h3, h2]
    exact h1

private lemma poly_eventual_sign {r : Polynomial ℚ} (hr : r ≠ 0) :
    ∃ M : ℕ, 1 ≤ M ∧
      ((∀ x : ℚ, (M : ℚ) ≤ x → 0 < r.eval x) ∨
       (∀ x : ℚ, (M : ℚ) ≤ x → r.eval x < 0)) := by
  by_cases hd : r.natDegree = 0
  · refine ⟨1, le_rfl, ?_⟩
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc0 : r.coeff 0 ≠ 0 := by
      intro hc
      apply hr
      rw [hrC, hc, map_zero]
    rcases lt_or_gt_of_ne hc0 with hlt | hgt
    · right
      intro x _
      rw [hrC, Polynomial.eval_C]
      exact hlt
    · left
      intro x _
      rw [hrC, Polynomial.eval_C]
      exact hgt
  · have hd1 : 1 ≤ r.natDegree := by omega
    obtain ⟨M, hM1, hM⟩ := poly_linear_growth hd1
    have hlc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
    refine ⟨M, hM1, ?_⟩
    have hM1_rat : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM1
    rcases lt_or_gt_of_ne hlc with hlt | hgt
    · right
      intro x hx
      have hx_pos : (0 : ℚ) < x := lt_of_lt_of_le zero_lt_one (le_trans hM1_rat hx)
      have h1 := (hM x hx).2.1 hlt
      have h2 : (r.leadingCoeff / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx_pos
      linarith
    · left
      intro x hx
      have hx_pos : (0 : ℚ) < x := lt_of_lt_of_le zero_lt_one (le_trans hM1_rat hx)
      have h1 := (hM x hx).1 hgt
      have h2 : 0 < (r.leadingCoeff / 2) * x := mul_pos (by linarith) hx_pos
      linarith

private lemma comp_X_add_one_sub_ne_zero {q : Polynomial ℚ} (hq : 1 ≤ q.natDegree) :
    q.comp (Polynomial.X + 1) - q ≠ 0 := by
  intro hzero
  have hstep : ∀ x : ℚ, q.eval (x + 1) = q.eval x := by
    intro x
    have h1 : (q.comp (Polynomial.X + 1) - q).eval x = 0 := by rw [hzero, Polynomial.eval_zero]
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at h1
    linarith
  have hconst : ∀ m : ℕ, q.eval (m : ℚ) = q.eval 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [hstep, ih]
  obtain ⟨M, _, hM⟩ := poly_linear_growth hq
  have hq0 : q ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hq; omega
  have hlc_pos : 0 < |q.leadingCoeff| / 2 :=
    half_pos (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0))
  obtain ⟨m, hm⟩ := exists_nat_ge (max (M : ℚ) ((|q.eval 0| + 1) / (|q.leadingCoeff| / 2)))
  have hm1 : (M : ℚ) ≤ (m : ℚ) := le_trans (le_max_left _ _) hm
  have hm2 : |q.eval 0| + 1 ≤ (|q.leadingCoeff| / 2) * (m : ℚ) := by
    have := (div_le_iff₀ hlc_pos).mp (le_trans (le_max_right _ _) hm)
    linarith
  have hm3 : (|q.leadingCoeff| / 2) * (m : ℚ) ≤ |q.eval (m : ℚ)| := (hM (m : ℚ) hm1).2.2
  rw [hconst m] at hm3
  linarith

private lemma poly_eventual_mono {p : Polynomial ℚ} (hp_int : IsIntegerValued p)
    (hp_deg : 1 ≤ p.natDegree) :
    ∃ M : ℕ, 1 ≤ M ∧
      ((∀ n : ℤ, (M : ℤ) ≤ n → evalInt p n + 1 ≤ evalInt p (n + 1)) ∨
       (∀ n : ℤ, (M : ℤ) ≤ n → evalInt p (n + 1) + 1 ≤ evalInt p n)) := by
  obtain ⟨M, hM1, hsign⟩ := poly_eventual_sign (comp_X_add_one_sub_ne_zero hp_deg)
  refine ⟨M, hM1, ?_⟩
  rcases hsign with hpos | hneg
  · left
    intro n hn
    have hn_rat : (M : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h1 := hpos (n : ℚ) hn_rat
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at h1
    have h2 : ((evalInt p n : ℤ) : ℚ) < ((evalInt p (n + 1) : ℤ) : ℚ) := by
      rw [evalInt_coe_rat hp_int n, evalInt_coe_rat hp_int (n + 1)]
      push_cast
      linarith
    have h3 : evalInt p n < evalInt p (n + 1) := by exact_mod_cast h2
    omega
  · right
    intro n hn
    have hn_rat : (M : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h1 := hneg (n : ℚ) hn_rat
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at h1
    have h2 : ((evalInt p (n + 1) : ℤ) : ℚ) < ((evalInt p n : ℤ) : ℚ) := by
      rw [evalInt_coe_rat hp_int n, evalInt_coe_rat hp_int (n + 1)]
      push_cast
      linarith
    have h3 : evalInt p (n + 1) < evalInt p n := by exact_mod_cast h2
    omega

/-- **Lemma 3.2 (polynomial separation):** Eventual strict monotonicity and linear
separation of an admissible `k`-tuple of integer-valued polynomials. -/
theorem lemma_3_2_sep {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Polynomial ℚ}
    (hP : IsAdmissiblePoly P) :
    ∃ (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k)),
      1 ≤ n0 ∧ 0 < c0 ∧ c0 ≤ 1 ∧
      (∀ j : Fin k,
        (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
        (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n)) ∧
      (∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
        ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ)) := by
  let _ := hk
  rcases hP with ⟨hP_int, hP_deg, hP_diff⟩
  have hmono_ex : ∀ j : Fin k, ∃ M : ℕ, 1 ≤ M ∧
      ((∀ n : ℤ, (M : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
       (∀ n : ℤ, (M : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n)) :=
    fun j => poly_eventual_mono (hP_int j) (hP_deg j)
  choose M_mono _ hM_mono_spec using hmono_ex
  let M_diff : Fin k → Fin k → ℕ := fun i j =>
    if h : i ≠ j then Classical.choose (poly_linear_growth (hP_diff i j h)) else 1
  obtain ⟨n0, hn0_def⟩ : ∃ x : ℕ, x = 1 + Finset.univ.sup M_mono +
      Finset.univ.sup (fun p : Fin k × Fin k => M_diff p.1 p.2) := ⟨_, rfl⟩
  have hn0_ge_one : 1 ≤ n0 := by omega
  have hM_mono_le : ∀ j : Fin k, M_mono j ≤ n0 := fun j => by
    have : M_mono j ≤ Finset.univ.sup M_mono := Finset.le_sup (Finset.mem_univ j)
    omega
  have hM_diff_le : ∀ i j : Fin k, M_diff i j ≤ n0 := fun i j => by
    have : M_diff i j ≤ Finset.univ.sup (fun p : Fin k × Fin k => M_diff p.1 p.2) :=
      Finset.le_sup (f := fun p : Fin k × Fin k => M_diff p.1 p.2) (Finset.mem_univ (i, j))
    omega
  obtain ⟨v, hv_def⟩ : ∃ f : Fin k → ℤ, f = fun j => evalInt (P j) (n0 : ℤ) := ⟨_, rfl⟩
  obtain ⟨σ, hσ_def⟩ : ∃ e : Equiv.Perm (Fin k), e = Tuple.sort v := ⟨_, rfl⟩
  have hσ_mono : Monotone (v ∘ σ) := by rw [hσ_def]; exact Tuple.monotone_sort v
  have hmono_n0 : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n) := by
    intro j
    have hle : (M_mono j : ℤ) ≤ (n0 : ℤ) := by exact_mod_cast hM_mono_le j
    rcases hM_mono_spec j with hinc | hdec
    · exact Or.inl fun n hn => hinc n (le_trans hle hn)
    · exact Or.inr fun n hn => hdec n (le_trans hle hn)
  obtain ⟨S_pairs, hS_pairs_def⟩ : ∃ s : Finset (Fin k × Fin k),
      s = Finset.univ.filter (fun p => p.1 ≠ p.2) := ⟨_, rfl⟩
  by_cases hS : S_pairs.Nonempty
  · obtain ⟨f_lc, hf_lc_def⟩ : ∃ fn : Fin k × Fin k → ℚ,
        fn = fun p => |(P p.1 - P p.2).leadingCoeff| / 2 := ⟨_, rfl⟩
    obtain ⟨c_rat, hc_rat_def⟩ : ∃ c : ℚ, c = min 1 (S_pairs.inf' hS f_lc) := ⟨_, rfl⟩
    have hc_rat_pos : 0 < c_rat := by
      rw [hc_rat_def]
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro p hp
      rw [hS_pairs_def] at hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hdeg := hP_diff p.1 p.2 hp_ne
      have hne0 : P p.1 - P p.2 ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
      rw [hf_lc_def]
      exact half_pos (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne0))
    have hc_rat_le : c_rat ≤ 1 := by rw [hc_rat_def]; exact min_le_left _ _
    have hc_rat_le_pair : ∀ (a b : Fin k), a ≠ b →
        c_rat ≤ |(P a - P b).leadingCoeff| / 2 := by
      intro a b hab
      have hmem : (a, b) ∈ S_pairs := by
        rw [hS_pairs_def]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have h1 : c_rat ≤ S_pairs.inf' hS f_lc := by
        rw [hc_rat_def]; exact min_le_right _ _
      have h2 : S_pairs.inf' hS f_lc ≤ f_lc (a, b) :=
        Finset.inf'_le (s := S_pairs) f_lc hmem
      have h3 : c_rat ≤ f_lc (a, b) := le_trans h1 h2
      rwa [hf_lc_def] at h3
    refine ⟨n0, (c_rat : ℝ), σ, hn0_ge_one, rat_pos_to_real c_rat hc_rat_pos,
      rat_le_one_to_real c_rat hc_rat_le, hmono_n0, ?_⟩
    intro n hn i j hij
    have hσ_ne : σ j ≠ σ i := σ.injective.ne (ne_of_gt hij)
    have hv_le : v (σ i) ≤ v (σ j) := hσ_mono (le_of_lt hij)
    have hv_rat : (0 : ℚ) ≤ (P (σ j) - P (σ i)).eval (n0 : ℚ) := by
      have hv_q : ((v (σ i) : ℤ) : ℚ) ≤ ((v (σ j) : ℤ) : ℚ) := by exact_mod_cast hv_le
      rw [hv_def] at hv_q
      simp only [evalInt_coe_rat (hP_int (σ i)), evalInt_coe_rat (hP_int (σ j))] at hv_q
      push_cast at hv_q
      rw [Polynomial.eval_sub]
      linarith
    obtain ⟨M_ji, hM_ji_def⟩ : ∃ m : ℕ,
        m = Classical.choose (poly_linear_growth (hP_diff (σ j) (σ i) hσ_ne)) := ⟨_, rfl⟩
    have hspec_diff : ∀ x : ℚ, (M_ji : ℚ) ≤ x →
        (0 < (P (σ j) - P (σ i)).leadingCoeff →
          ((P (σ j) - P (σ i)).leadingCoeff / 2) * x ≤ (P (σ j) - P (σ i)).eval x) ∧
        ((P (σ j) - P (σ i)).leadingCoeff < 0 →
          (P (σ j) - P (σ i)).eval x ≤ ((P (σ j) - P (σ i)).leadingCoeff / 2) * x) ∧
        (|(P (σ j) - P (σ i)).leadingCoeff| / 2) * x ≤ |(P (σ j) - P (σ i)).eval x| := by
      rw [hM_ji_def]
      exact (Classical.choose_spec (poly_linear_growth (hP_diff (σ j) (σ i) hσ_ne))).2
    have hM_le_n0 : (M_ji : ℚ) ≤ (n0 : ℚ) := by
      have h1 : M_diff (σ j) (σ i) ≤ n0 := hM_diff_le (σ j) (σ i)
      dsimp only [M_diff] at h1
      split_ifs at h1
      rw [← hM_ji_def] at h1
      exact_mod_cast h1
    have hlc_ne : (P (σ j) - P (σ i)).leadingCoeff ≠ 0 := by
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h; have hd := hP_diff (σ j) (σ i) hσ_ne; rw [h, Polynomial.natDegree_zero] at hd; omega
    have hlc_pos : 0 < (P (σ j) - P (σ i)).leadingCoeff := by
      rcases lt_or_gt_of_ne hlc_ne with hlt | hgt
      · exfalso
        have hn0_pos : (0 : ℚ) < (n0 : ℚ) := by
          have : (1 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast hn0_ge_one
          linarith
        have h1 := (hspec_diff (n0 : ℚ) hM_le_n0).2.1 hlt
        have h2 : ((P (σ j) - P (σ i)).leadingCoeff / 2) * (n0 : ℚ) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hn0_pos
        linarith
      · exact hgt
    have hn_ge_n0_rat : (n0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hM_le_n : (M_ji : ℚ) ≤ (n : ℚ) := le_trans hM_le_n0 hn_ge_n0_rat
    have hgrowth_n : ((P (σ j) - P (σ i)).leadingCoeff / 2) * (n : ℚ) ≤
        (P (σ j)).eval (n : ℚ) - (P (σ i)).eval (n : ℚ) := by
      have h0 := (hspec_diff (n : ℚ) hM_le_n).1 hlc_pos
      rwa [Polynomial.eval_sub] at h0
    have hc_le_lc : c_rat ≤ (P (σ j) - P (σ i)).leadingCoeff / 2 := by
      have h0 := hc_rat_le_pair (σ j) (σ i) hσ_ne
      rwa [abs_of_pos hlc_pos] at h0
    have hn_nonneg : (0 : ℚ) ≤ (n : ℚ) := by
      have : (1 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast hn0_ge_one
      linarith
    have hfinal_rat : c_rat * (n : ℚ) ≤
        ((evalInt (P (σ j)) n : ℤ) : ℚ) - ((evalInt (P (σ i)) n : ℤ) : ℚ) := by
      rw [evalInt_coe_rat (hP_int (σ j)) n, evalInt_coe_rat (hP_int (σ i)) n]
      exact le_trans (mul_le_mul_of_nonneg_right hc_le_lc hn_nonneg) hgrowth_n
    exact rat_mul_le_sub_to_real c_rat n (evalInt (P (σ j)) n) (evalInt (P (σ i)) n) hfinal_rat
  · refine ⟨n0, 1, σ, hn0_ge_one, zero_lt_one, le_rfl, hmono_n0, ?_⟩
    intro n _ i j hij
    exfalso
    apply hS
    rw [hS_pairs_def]
    exact ⟨(σ j, σ i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective.ne (ne_of_gt hij)⟩⟩

/-! ### 2. Shared Arithmetic Lemmas for Far-Range Peeling -/

private lemma sep_index_le {k : ℕ} {P : Fin k → Polynomial ℚ}
    {n0 : ℕ} {c0 : ℝ} {σ : Equiv.Perm (Fin k)} (hc0 : 0 < c0)
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    {L NL : ℕ} (hNL1 : n0 ≤ NL) (hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ (NL : ℝ))
    {S : Finset (Fin k)} {jstar : Fin k}
    (hjmax : ∀ j ∈ S, σ.symm j ≤ σ.symm jstar)
    {n : ℤ} (hn : (NL : ℤ) ≤ n) {j : Fin k} (hjS : j ∈ S) (hjne : j ≠ jstar) :
    evalInt (P j) n + (2 ^ L : ℤ) ≤ evalInt (P jstar) n - (2 ^ L : ℤ) := by
  have hn0 : (n0 : ℤ) ≤ n := le_trans (by exact_mod_cast hNL1) hn
  have hlt : σ.symm j < σ.symm jstar :=
    lt_of_le_of_ne (hjmax j hjS) (σ.symm.injective.ne hjne)
  have h1 := hsep n hn0 (σ.symm j) (σ.symm jstar) hlt
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at h1
  have h2 : 4 * (2 ^ L : ℝ) ≤ c0 * (NL : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hNL2 (le_of_lt hc0)
    have hEq : c0 * ((4 / c0) * (2 ^ L : ℝ)) = 4 * (2 ^ L : ℝ) := by
      field_simp [ne_of_gt hc0]
    linarith
  have h3 : c0 * (NL : ℝ) ≤ c0 * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (le_of_lt hc0)
  have hpow : (0 : ℝ) ≤ (2 ^ L : ℝ) := by positivity
  have hreal : (((evalInt (P j) n + (2 ^ L : ℤ) : ℤ) : ℝ)) ≤
      (((evalInt (P jstar) n - (2 ^ L : ℤ) : ℤ) : ℝ)) := by
    push_cast
    linarith
  exact_mod_cast hreal

private lemma evalInt_inc_add_nat {p : Polynomial ℚ} {n0 : ℕ}
    (hinc : ∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt p n + 1 ≤ evalInt p (n + 1)) :
    ∀ (d : ℕ) {n : ℤ}, (n0 : ℤ) ≤ n → evalInt p n + (d : ℤ) ≤ evalInt p (n + (d : ℤ))
  | 0, _, _ => by simp
  | d + 1, n, hn => by
      have ih := evalInt_inc_add_nat hinc d hn
      have hn' : (n0 : ℤ) ≤ n + (d : ℤ) := by omega
      have hstep := hinc (n + (d : ℤ)) hn'
      have heq : n + ((d + 1 : ℕ) : ℤ) = n + (d : ℤ) + 1 := by push_cast; ring
      rw [heq]
      push_cast
      omega

private lemma evalInt_dec_add_nat {p : Polynomial ℚ} {n0 : ℕ}
    (hdec : ∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt p (n + 1) + 1 ≤ evalInt p n) :
    ∀ (d : ℕ) {n : ℤ}, (n0 : ℤ) ≤ n → evalInt p (n + (d : ℤ)) + (d : ℤ) ≤ evalInt p n
  | 0, _, _ => by simp
  | d + 1, n, hn => by
      have ih := evalInt_dec_add_nat hdec d hn
      have hn' : (n0 : ℤ) ≤ n + (d : ℤ) := by omega
      have hstep := hdec (n + (d : ℤ)) hn'
      have heq : n + ((d + 1 : ℕ) : ℤ) = n + (d : ℤ) + 1 := by push_cast; ring
      rw [heq] at *
      push_cast at *
      omega

private lemma peel_step_inc {p : Polynomial ℚ} {n0 L NL b : ℕ} (hNL1 : n0 ≤ NL)
    (hinc : ∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt p n + 1 ≤ evalInt p (n + 1))
    {m : ℕ} (hm : 1 ≤ m) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let nm : ℕ → ℤ := fun r => (NL + b + r * DL : ℕ)
    evalInt p (nm (m - 1)) + (2 ^ L : ℤ) ≤ evalInt p (nm m) - (2 ^ L : ℤ) := by
  intro DL nm
  have hn0 : (n0 : ℤ) ≤ nm (m - 1) := by
    dsimp only [nm]
    exact_mod_cast (show n0 ≤ NL + b + (m - 1) * DL by omega)
  have hnm : nm m = nm (m - 1) + (DL : ℤ) := by
    have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hnat : NL + b + m * DL = (NL + b + (m - 1) * DL) + DL := by
      calc NL + b + m * DL = NL + b + ((m - 1) + 1) * DL := by rw [hm_eq]
        _ = (NL + b + (m - 1) * DL) + DL := by ring
    dsimp only [nm]
    rw [hnat]
    push_cast
    rfl
  have hstep := evalInt_inc_add_nat hinc DL hn0
  rw [← hnm] at hstep
  have hDL : (DL : ℤ) = 2 * (2 ^ L : ℤ) + 1 := by
    dsimp only [DL]
    rw [pow_succ]
    push_cast
    ring
  omega

private lemma peel_step_dec {p : Polynomial ℚ} {n0 L NL b : ℕ} (hNL1 : n0 ≤ NL)
    (hdec : ∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt p (n + 1) + 1 ≤ evalInt p n)
    {M q : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let nm : ℕ → ℤ := fun r => (NL + b + r * DL : ℕ)
    evalInt p (nm (M - (q - 1))) + (2 ^ L : ℤ) ≤ evalInt p (nm (M - q)) - (2 ^ L : ℤ) := by
  intro DL nm
  have hn0 : (n0 : ℤ) ≤ nm (M - q) := by
    dsimp only [nm]
    exact_mod_cast (show n0 ≤ NL + b + (M - q) * DL by omega)
  have hnm : nm (M - (q - 1)) = nm (M - q) + (DL : ℤ) := by
    have hMq : M - (q - 1) = (M - q) + 1 := by omega
    have hnat : NL + b + (M - (q - 1)) * DL = (NL + b + (M - q) * DL) + DL := by
      rw [hMq]; ring
    dsimp only [nm]
    rw [hnat]
    push_cast
    rfl
  have hstep := evalInt_dec_add_nat hdec DL hn0
  rw [← hnm] at hstep
  have hDL : (DL : ℤ) = 2 * (2 ^ L : ℤ) + 1 := by
    dsimp only [DL]
    rw [pow_succ]
    push_cast
    ring
  omega

/-! ### 3. Commutative Far-Range Peeling Helpers -/

private lemma aeEqSigma_refl {X : Type*} {m : MeasurableSpace X} [m0 : MeasurableSpace X]
    (μ : Measure X) : AeEqSigma μ m m :=
  ⟨fun s hs => ⟨s, hs, ae_of_all μ (fun _ => Iff.rfl)⟩,
   fun t ht => ⟨t, ht, ae_of_all μ (fun _ => Iff.rfl)⟩⟩

private lemma aeEqSigma_symm {X : Type*} {m₁ m₂ : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} (h : AeEqSigma μ m₁ m₂) : AeEqSigma μ m₂ m₁ :=
  ⟨fun s hs => by obtain ⟨t, ht, hts⟩ := h.2 s hs; exact ⟨t, ht, hts.symm⟩,
   fun t ht => by obtain ⟨s, hs, hts⟩ := h.1 t ht; exact ⟨s, hs, hts.symm⟩⟩

private lemma aeEqSigma_trans {X : Type*} {m₁ m₂ m₃ : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} (h₁₂ : AeEqSigma μ m₁ m₂) (h₂₃ : AeEqSigma μ m₂ m₃) :
    AeEqSigma μ m₁ m₃ := by
  refine ⟨fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu, hsu⟩ := h₁₂.1 s hs
    obtain ⟨t, ht, hut⟩ := h₂₃.1 u hu
    exact ⟨t, ht, hsu.trans hut⟩
  · obtain ⟨u, hu, hut⟩ := h₂₃.2 t ht
    obtain ⟨s, hs, hsu⟩ := h₁₂.2 u hu
    exact ⟨s, hs, hsu.trans hut⟩

private lemma ae_comp_of_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → X} (he : MeasurePreserving e μ μ) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, p (e x) :=
  he.quasiMeasurePreserving.tendsto_ae.eventually hp

private lemma aeEqSigma_comap {X : Type*} {m₁ m₂ : MeasurableSpace X} [m0 : MeasurableSpace X]
    {μ : Measure X} (h : AeEqSigma μ m₁ m₂)
    {e : X → X} (he : MeasurePreserving e μ μ) :
    AeEqSigma μ (m₁.comap e) (m₂.comap e) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, huv⟩ := h.1 u hu
    exact ⟨e ⁻¹' v, ⟨v, hv, rfl⟩, ae_comp_of_measurePreserving he huv⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := h.2 v hv
    exact ⟨e ⁻¹' u, ⟨u, hu, rfl⟩, ae_comp_of_measurePreserving he huv⟩

private lemma iterNatEquiv_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) :
    ∀ n : ℕ, MeasurePreserving (iterNatEquiv e n) μ μ
  | 0 => MeasurePreserving.id μ
  | n + 1 => (iterNatEquiv_measurePreserving he n).trans he

private lemma iterEquiv_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    ∀ n : ℤ, MeasurePreserving (iterEquiv T n) μ μ
  | Int.ofNat m => iterNatEquiv_measurePreserving hT m
  | Int.negSucc m => iterNatEquiv_measurePreserving (MeasurePreserving.symm T hT) (m + 1)

private lemma covariant_symm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T) (a : ℤ) :
    AeEqSigma μ ((F.sigma a).comap T.symm) (F.sigma (a - 1)) := by
  have h1 := aeEqSigma_comap (F.covariant (a - 1)) (MeasurePreserving.symm T hT)
  have hcomp : ((F.sigma (a - 1)).comap T).comap T.symm = F.sigma (a - 1) := by
    rw [MeasurableSpace.comap_comp]
    have hid : (T ∘ T.symm : X → X) = id := funext T.apply_symm_apply
    rw [hid, MeasurableSpace.comap_id]
  have ha : a - 1 + 1 = a := by omega
  rw [hcomp, ha] at h1
  exact aeEqSigma_symm h1

private lemma covariant_iterNat_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T) :
    ∀ (k : ℕ) (a : ℤ), AeEqSigma μ ((F.sigma a).comap (iterNatEquiv T k)) (F.sigma (a + (k : ℤ)))
  | 0, a => by
      have hid : ((iterNatEquiv T 0 : X ≃ᵐ X) : X → X) = id := rfl
      rw [hid, MeasurableSpace.comap_id, Int.natCast_zero, add_zero]
      exact aeEqSigma_refl μ
  | k + 1, a => by
      have htrans : ((iterNatEquiv T (k + 1) : X ≃ᵐ X) : X → X) =
          (T : X → X) ∘ (iterNatEquiv T k : X → X) := rfl
      rw [htrans, ← MeasurableSpace.comap_comp]
      have h1 := aeEqSigma_comap (F.covariant a) (iterNatEquiv_measurePreserving hT k)
      have h2 := covariant_iterNat_pos hT F k (a + 1)
      have heq : a + 1 + (k : ℤ) = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at h2
      exact aeEqSigma_trans h1 h2

private lemma covariant_iterNat_neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T) :
    ∀ (k : ℕ) (a : ℤ),
      AeEqSigma μ ((F.sigma a).comap (iterNatEquiv T.symm k)) (F.sigma (a - (k : ℤ)))
  | 0, a => by
      have hid : ((iterNatEquiv T.symm 0 : X ≃ᵐ X) : X → X) = id := rfl
      rw [hid, MeasurableSpace.comap_id, Int.natCast_zero, sub_zero]
      exact aeEqSigma_refl μ
  | k + 1, a => by
      have htrans : ((iterNatEquiv T.symm (k + 1) : X ≃ᵐ X) : X → X) =
          (T.symm : X → X) ∘ (iterNatEquiv T.symm k : X → X) := rfl
      rw [htrans, ← MeasurableSpace.comap_comp]
      have h1 := aeEqSigma_comap (covariant_symm hT F a)
        (iterNatEquiv_measurePreserving (MeasurePreserving.symm T hT) k)
      have h2 := covariant_iterNat_neg hT F k (a - 1)
      have heq : a - 1 - (k : ℤ) = a - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at h2
      exact aeEqSigma_trans h1 h2

private lemma covariant_iterEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (F : CovariantFiltration μ T) (a n : ℤ) :
    AeEqSigma μ ((F.sigma a).comap (iterEquiv T n)) (F.sigma (a + n)) := by
  cases n with
  | ofNat k => exact covariant_iterNat_pos hT F k a
  | negSucc k =>
      have heq : a + Int.negSucc k = a - ((k + 1 : ℕ) : ℤ) := by omega
      rw [heq]
      exact covariant_iterNat_neg hT F (k + 1) a

private lemma aeEqSigma_aestronglyMeasurable {X : Type*} {m₁ m₂ : MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X}
    (h : AeEqSigma μ m₁ m₂) {f : X → ℂ}
    (hf : AEStronglyMeasurable[m₁] f μ) : AEStronglyMeasurable[m₂] f μ := by
  rcases hf with ⟨g, hg, hfg⟩
  have hsf : ∀ u : @SimpleFunc X m₁ ℂ,
      ∃ v : X → ℂ, StronglyMeasurable[m₂] v ∧ (u : X → ℂ) =ᵐ[μ] v := by
    intro u
    refine @SimpleFunc.induction X ℂ m₁ _
      (fun u => ∃ v : X → ℂ, StronglyMeasurable[m₂] v ∧ (u : X → ℂ) =ᵐ[μ] v)
      (fun c s hs => ?_) (fun u₁ u₂ _ ih₁ ih₂ => ?_) u
    · simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, Set.piecewise_eq_indicator]
      obtain ⟨t, ht, hst⟩ := h.1 s hs
      refine ⟨t.indicator (Function.const X c),
        (@stronglyMeasurable_const X ℂ m₂ _ c).indicator ht, ?_⟩
      filter_upwards [hst] with x hx
      have hmem : (x ∈ s) = (x ∈ t) := propext hx
      simp only [Set.indicator, Function.const_apply, hmem]
    · obtain ⟨v₁, hv₁, heq₁⟩ := ih₁
      obtain ⟨v₂, hv₂, heq₂⟩ := ih₂
      refine ⟨v₁ + v₂, hv₁.add hv₂, ?_⟩
      have hcoe : ((u₁ + u₂ : @SimpleFunc X m₁ ℂ) : X → ℂ) = (u₁ : X → ℂ) + (u₂ : X → ℂ) := rfl
      rw [hcoe]
      exact heq₁.add heq₂
  let fs : ℕ → @SimpleFunc X m₁ ℂ := hg.approx
  have hfs_lim : ∀ x : X, Tendsto (fun n => fs n x) atTop (𝓝 (g x)) := hg.tendsto_approx
  choose t ht_meas ht_ae using fun n : ℕ => hsf (fs n)
  let g₂ : X → ℂ := fun x => limUnder atTop (fun n => t n x)
  have hg₂_meas : StronglyMeasurable[m₂] g₂ :=
    @StronglyMeasurable.limUnder ℕ X ℂ m₂ _ _ atTop _ t _ _ ht_meas
  have hgg₂ : g =ᵐ[μ] g₂ := by
    filter_upwards [ae_all_iff.mpr ht_ae] with x hx
    have ht_lim : Tendsto (fun n => t n x) atTop (𝓝 (g x)) := by
      simpa only [hx] using hfs_lim x
    exact ht_lim.limUnder_eq.symm
  exact ⟨g₂, hg₂_meas, hfg.trans hgg₂⟩

private lemma aeEqSigma_condExp_ae_eq {X : Type*} {m₁ m₂ : MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ m0) (hm₂ : m₂ ≤ m0) (h : AeEqSigma μ m₁ m₂) {f : X → ℂ}
    (hf : Integrable f μ) :
    μ[f | m₁] =ᵐ[μ] μ[f | m₂] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₂ hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (aeEqSigma_aestronglyMeasurable h stronglyMeasurable_condExp.aestronglyMeasurable)
  obtain ⟨t, ht, hts⟩ := h.2 s hs
  rw [setIntegral_congr_set hts.symm, setIntegral_condExp hm₁ hf ht, setIntegral_congr_set hts]

private lemma condExp_comp_measurableEquiv {X : Type*} {m : MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ)
    (hm : m ≤ m0) {g : X → ℂ} (hg : Integrable g μ) :
    (fun x => (μ[g | m]) (e x)) =ᵐ[μ] μ[fun x => g (e x) | m.comap e] := by
  have hm_comap : m.comap e ≤ m0 :=
    (MeasurableSpace.comap_mono hm).trans e.measurable.comap_le
  have hge_int : Integrable (fun x => g (e x)) μ :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hg
  have hce_int : Integrable (fun x => (μ[g | m]) (e x)) μ :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr integrable_condExp
  have hce_meas : StronglyMeasurable[m.comap e] (fun x => (μ[g | m]) (e x)) :=
    stronglyMeasurable_condExp.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_comap hge_int
    (fun _ _ _ => hce_int.integrableOn) (fun s hs _ => ?_) hce_meas.aestronglyMeasurable
  rcases hs with ⟨t, ht, rfl⟩
  rw [he.setIntegral_preimage_emb e.measurableEmbedding (μ[g | m]) t,
    setIntegral_condExp hm hg ht,
    he.setIntegral_preimage_emb e.measurableEmbedding g t]

private lemma memLp_top_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f₁ f₂ : X → ℂ} (h₁ : MemLp f₁ ⊤ μ) (h₂ : MemLp f₂ ⊤ μ) :
    MemLp (f₁ * f₂) ⊤ μ :=
  (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin ⊤ h₁ h₂

private lemma memLp_top_finset_prod {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (A : Finset ι) {h : ι → X → ℂ} (hh : ∀ i ∈ A, MemLp (h i) ⊤ μ) :
    MemLp (fun x => ∏ i ∈ A, h i x) ⊤ μ := by
  induction A using Finset.induction_on with
  | empty =>
      simpa using (memLp_top_const (1 : ℂ) : MemLp (fun _ : X => (1 : ℂ)) ⊤ μ)
  | insert i s his ih =>
      have heq : (fun x => ∏ j ∈ insert i s, h j x) =
          h i * (fun x => ∏ j ∈ s, h j x) := by
        ext x
        simp [Finset.prod_insert his]
      rw [heq]
      exact memLp_top_mul (hh i (Finset.mem_insert_self i s))
        (ih (fun j hj => hh j (Finset.mem_insert_of_mem hj)))

private lemma aestronglyMeasurable_finset_prod {X : Type*} {m : MeasurableSpace X}
    [m0 : MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (A : Finset ι) {h : ι → X → ℂ}
    (hh : ∀ i ∈ A, AEStronglyMeasurable[m] (h i) μ) :
    AEStronglyMeasurable[m] (fun x => ∏ i ∈ A, h i x) μ := by
  induction A using Finset.induction_on with
  | empty =>
      simpa using (@stronglyMeasurable_const X ℂ m _ (1 : ℂ)).aestronglyMeasurable
  | insert i s his ih =>
      have heq : (fun x => ∏ j ∈ insert i s, h j x) =
          h i * (fun x => ∏ j ∈ s, h j x) := by
        ext x
        simp [Finset.prod_insert his]
      rw [heq]
      exact (hh i (Finset.mem_insert_self i s)).mul
        (ih (fun j hj => hh j (Finset.mem_insert_of_mem hj)))

/-- **Lemma 3.2 (commutative far-range peeling):** Above threshold `N_L`, residue-class
products `Y_m = ∏ g_j ∘ T^{P_j(n_m)}` form a forward (or reversed) martingale difference
sequence. -/
theorem lemma_3_2_peel_comm {X : Type*} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (F : CovariantFiltration μ T) {k : ℕ} {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    (L NL : ℕ) (hNL1 : n0 ≤ NL) (hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ (NL : ℝ))
    (S : Finset (Fin k)) (hS : S.Nonempty) (jstar : Fin k) (hjstar : jstar ∈ S)
    (hjmax : ∀ j ∈ S, σ.symm j ≤ σ.symm jstar)
    (g : Fin k → X → ℂ)
    (hg_bd : ∀ j, MemLp (g j) ⊤ μ)
    (hg_in : ∀ j ∈ S, StronglyMeasurable[F.sigma (2 ^ L : ℤ)] (g j) ∧
      μ[g j | F.sigma (-(2 ^ L : ℤ))] =ᵐ[μ] 0)
    (hg_out : ∀ j ∉ S, StronglyMeasurable[F.tailSigma] (g j))
    (b : ℕ) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let nm : ℕ → ℤ := fun m => (NL + b + m * DL : ℕ)
    let Y : ℕ → X → ℂ := fun m x => ∏ j : Fin k, g j (iterEquiv T (evalInt (P j) (nm m)) x)
    (∀ m : ℕ,
      AEStronglyMeasurable[F.sigma (evalInt (P jstar) (nm m) + (2 ^ L : ℤ))] (Y m) μ ∧
      μ[Y m | F.sigma (evalInt (P jstar) (nm m) - (2 ^ L : ℤ))] =ᵐ[μ] 0) ∧
    ((∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P jstar) n + 1 ≤ evalInt (P jstar) (n + 1)) →
      ∀ m : ℕ, 1 ≤ m →
        F.sigma (evalInt (P jstar) (nm (m - 1)) + (2 ^ L : ℤ)) ≤
          F.sigma (evalInt (P jstar) (nm m) - (2 ^ L : ℤ))) ∧
    ((∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P jstar) (n + 1) + 1 ≤ evalInt (P jstar) n) →
      ∀ (M q : ℕ), 1 ≤ q → q ≤ M →
        F.sigma (evalInt (P jstar) (nm (M - (q - 1))) + (2 ^ L : ℤ)) ≤
          F.sigma (evalInt (P jstar) (nm (M - q)) - (2 ^ L : ℤ))) := by
  let _ := hmono
  let _ := hS
  intro DL nm Y
  refine ⟨?_, ?_, ?_⟩
  · intro m
    obtain ⟨p_star, hp_star⟩ : ∃ z : ℤ, z = evalInt (P jstar) (nm m) := ⟨_, rfl⟩
    rw [← hp_star]
    obtain ⟨h, hh_def⟩ : ∃ fn : Fin k → X → ℂ,
        fn = fun j x => g j (iterEquiv T (evalInt (P j) (nm m)) x) := ⟨_, rfl⟩
    have hY_eq : Y m = fun x => ∏ j : Fin k, h j x := by
      rw [hh_def]
    have hNL_nm : (NL : ℤ) ≤ nm m := by
      dsimp only [nm]
      exact_mod_cast (show NL ≤ NL + b + m * DL by omega)
    have hh_memLp : ∀ j : Fin k, MemLp (h j) ⊤ μ := by
      intro j
      rw [hh_def]
      exact (hg_bd j).comp_measurePreserving (iterEquiv_measurePreserving hT (evalInt (P j) (nm m)))
    have hh_shift_meas : ∀ (j : Fin k) (a : ℤ),
        StronglyMeasurable[F.sigma a] (g j) →
        AEStronglyMeasurable[F.sigma (a + evalInt (P j) (nm m))] (h j) μ := by
      intro j a hgj
      let e := iterEquiv T (evalInt (P j) (nm m))
      have hcomp : StronglyMeasurable[(F.sigma a).comap e] (h j) := by
        rw [hh_def]
        exact hgj.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
      exact aeEqSigma_aestronglyMeasurable
        (covariant_iterEquiv hT F a (evalInt (P j) (nm m)))
        hcomp.aestronglyMeasurable
    have hh_minus : ∀ j : Fin k, j ≠ jstar →
        AEStronglyMeasurable[F.sigma (p_star - (2 ^ L : ℤ))] (h j) μ := by
      intro j hjne
      by_cases hjS : j ∈ S
      · have h1 := hh_shift_meas j (2 ^ L : ℤ) (hg_in j hjS).1
        have hle : (2 ^ L : ℤ) + evalInt (P j) (nm m) ≤ p_star - (2 ^ L : ℤ) := by
          have := sep_index_le hc0 hsep hNL1 hNL2 hjmax hNL_nm hjS hjne
          omega
        exact h1.mono (F.mono hle)
      · let a : ℤ := p_star - (2 ^ L : ℤ) - evalInt (P j) (nm m)
        have hga : StronglyMeasurable[F.sigma a] (g j) :=
          (hg_out j hjS).mono (F.tailSigma_le a)
        have h1 := hh_shift_meas j a hga
        have heq : a + evalInt (P j) (nm m) = p_star - (2 ^ L : ℤ) := by omega
        rw [heq] at h1
        exact h1
    have hh_plus : ∀ j : Fin k,
        AEStronglyMeasurable[F.sigma (p_star + (2 ^ L : ℤ))] (h j) μ := by
      intro j
      by_cases hjeq : j = jstar
      · rw [hjeq]
        have h1 := hh_shift_meas jstar (2 ^ L : ℤ) (hg_in jstar hjstar).1
        rw [← hp_star] at h1
        have heq : (2 ^ L : ℤ) + p_star = p_star + (2 ^ L : ℤ) := add_comm _ _
        rw [heq] at h1
        exact h1
      · have hle : p_star - (2 ^ L : ℤ) ≤ p_star + (2 ^ L : ℤ) := by
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          omega
        exact (hh_minus j hjeq).mono (F.mono hle)
    rw [hY_eq]
    refine ⟨aestronglyMeasurable_finset_prod Finset.univ (fun j _ => hh_plus j), ?_⟩
    let rest : X → ℂ := fun x => ∏ j ∈ Finset.univ.erase jstar, h j x
    have hY_split : (fun x => ∏ j : Fin k, h j x) = rest * h jstar := by
      ext x
      dsimp only [rest]
      rw [Pi.mul_apply, mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun j => h j x) (Finset.mem_univ jstar)).symm
    have hrest_meas : AEStronglyMeasurable[F.sigma (p_star - (2 ^ L : ℤ))] rest μ :=
      aestronglyMeasurable_finset_prod (Finset.univ.erase jstar)
        (fun j hj => hh_minus j (Finset.ne_of_mem_erase hj))
    have hY_int : Integrable (rest * h jstar) μ := by
      rw [← hY_split]
      exact (memLp_top_finset_prod Finset.univ (fun j _ => hh_memLp j)).integrable le_top
    have hjstar_int : Integrable (h jstar) μ := (hh_memLp jstar).integrable le_top
    have hpull : μ[rest * h jstar | F.sigma (p_star - (2 ^ L : ℤ))] =ᵐ[μ]
        fun x => rest x * (μ[h jstar | F.sigma (p_star - (2 ^ L : ℤ))] x) :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        hrest_meas hY_int hjstar_int
    have hjstar_ce_zero : μ[h jstar | F.sigma (p_star - (2 ^ L : ℤ))] =ᵐ[μ] 0 := by
      let e := iterEquiv T p_star
      have he : MeasurePreserving e μ μ := iterEquiv_measurePreserving hT p_star
      have hgj_int : Integrable (g jstar) μ := (hg_bd jstar).integrable le_top
      have hh_jstar_eq : h jstar = fun x => g jstar (e x) := by
        rw [hh_def]
        dsimp only [e]
        rw [hp_star]
      have hcov : AeEqSigma μ ((F.sigma (-(2 ^ L : ℤ))).comap e)
          (F.sigma (p_star - (2 ^ L : ℤ))) := by
        have h1 := covariant_iterEquiv hT F (-(2 ^ L : ℤ)) p_star
        have heq : -(2 ^ L : ℤ) + p_star = p_star - (2 ^ L : ℤ) := by omega
        rw [heq] at h1
        exact h1
      have hm_comap_le : (F.sigma (-(2 ^ L : ℤ))).comap e ≤ m0 :=
        (MeasurableSpace.comap_mono (F.le_ambient _)).trans e.measurable.comap_le
      have hce1 : μ[h jstar | F.sigma (p_star - (2 ^ L : ℤ))] =ᵐ[μ]
          μ[h jstar | (F.sigma (-(2 ^ L : ℤ))).comap e] :=
        (aeEqSigma_condExp_ae_eq hm_comap_le (F.le_ambient _) hcov hjstar_int).symm
      have hce2 : μ[h jstar | (F.sigma (-(2 ^ L : ℤ))).comap e] =ᵐ[μ]
          fun x => (μ[g jstar | F.sigma (-(2 ^ L : ℤ))]) (e x) := by
        rw [hh_jstar_eq]
        exact (condExp_comp_measurableEquiv he (F.le_ambient _) hgj_int).symm
      have hce3 : (fun x => (μ[g jstar | F.sigma (-(2 ^ L : ℤ))]) (e x)) =ᵐ[μ] 0 :=
        ae_comp_of_measurePreserving he (hg_in jstar hjstar).2
      exact hce1.trans (hce2.trans hce3)
    rw [hY_split]
    refine hpull.trans ?_
    filter_upwards [hjstar_ce_zero] with x hx
    simp [hx]
  · intro hinc m hm
    exact F.mono (peel_step_inc hNL1 hinc hm)
  · intro hdec M q hq1 hqM
    exact F.mono (peel_step_dec hNL1 hdec hq1 hqM)

/-! ### 4. Noncommutative Far-Range Peeling Helpers -/

section Noncommutative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isTauCondExp_eq_zero_of_trace (V : FiniteVNA H)
    (N : VonNeumannAlgebra H) {w : VNAElem V.M} (hw : (w : H →L[ℂ] H) ∈ N)
    (htr : ∀ z : VNAElem V.M, (z : H →L[ℂ] H) ∈ N → V.τ (z * w) = 0) :
    w = 0 :=
  V.τ_faithful w (htr (star w) (star_mem hw))

private lemma isTauCondExp_bimodule {V : FiniteVNA H}
    {N : VonNeumannAlgebra H} {hN : N ≤ V.M} {E : VNAElem V.M →L[ℂ] VNAElem V.M}
    (hE : IsTauCondExp V N hN E) {a b : VNAElem V.M}
    (ha : (a : H →L[ℂ] H) ∈ N) (hb : (b : H →L[ℂ] H) ∈ N) (x : VNAElem V.M) :
    E (a * x * b) = a * E x * b := by
  apply sub_eq_zero.mp
  refine isTauCondExp_eq_zero_of_trace V N
    (sub_mem (hE.mem_sub (a * x * b)) (mul_mem (mul_mem ha (hE.mem_sub x)) hb)) ?_
  intro z hz
  rw [mul_sub, map_sub, hE.trace_eq z hz (a * x * b)]
  have hbza : ((b * z * a : VNAElem V.M) : H →L[ℂ] H) ∈ N :=
    mul_mem (mul_mem hb hz) ha
  have h1 : V.τ (z * (a * E x * b)) = V.τ ((b * z * a) * E x) := by
    calc V.τ (z * (a * E x * b))
        = V.τ ((z * a * E x) * b) := by simp only [mul_assoc]
      _ = V.τ (b * (z * a * E x)) := V.τ_tracial _ _
      _ = V.τ ((b * z * a) * E x) := by simp only [mul_assoc]
  have h2 : V.τ ((b * z * a) * x) = V.τ (z * (a * x * b)) := by
    calc V.τ ((b * z * a) * x)
        = V.τ (b * (z * a * x)) := by simp only [mul_assoc]
      _ = V.τ ((z * a * x) * b) := V.τ_tracial _ _
      _ = V.τ (z * (a * x * b)) := by simp only [mul_assoc]
  rw [h1, hE.trace_eq (b * z * a) hbza x, h2, sub_self]

private lemma iterNatStarAlgEquiv_tau {V : FiniteVNA H}
    (β : VNAElem V.M ≃⋆ₐ[ℂ] VNAElem V.M) (hβ : ∀ x : VNAElem V.M, V.τ (β x) = V.τ x) :
    ∀ (k : ℕ) (x : VNAElem V.M), V.τ (iterNatStarAlgEquiv β k x) = V.τ x
  | 0, _ => rfl
  | k + 1, x => (hβ (iterNatStarAlgEquiv β k x)).trans (iterNatStarAlgEquiv_tau β hβ k x)

private lemma iterStarAlgEquiv_tau (V : FilteredFiniteVNA H) (n : ℤ) (x : VNAElem V.M) :
    V.τ (iterStarAlgEquiv V.α n x) = V.τ x := by
  cases n with
  | ofNat k => exact iterNatStarAlgEquiv_tau V.α V.α_tau k x
  | negSucc k =>
      have hsymm : ∀ w : VNAElem V.M, V.τ (V.α.symm w) = V.τ w := fun w => by
        rw [← V.α_tau (V.α.symm w), V.α.apply_symm_apply]
      exact iterNatStarAlgEquiv_tau V.α.symm hsymm (k + 1) x

private lemma filt_cov_symm (V : FilteredFiniteVNA H) (m : ℤ) (x : VNAElem V.M) :
    (x : H →L[ℂ] H) ∈ V.filt m ↔ (V.α.symm x : H →L[ℂ] H) ∈ V.filt (m - 1) := by
  have h := V.filt_cov (m - 1) (V.α.symm x)
  rw [V.α.apply_symm_apply, show m - 1 + 1 = m by omega] at h
  exact h.symm

private lemma iterNat_filt_cov_pos (V : FilteredFiniteVNA H) :
    ∀ (k : ℕ) (m : ℤ) (x : VNAElem V.M),
      (x : H →L[ℂ] H) ∈ V.filt m ↔
        (iterNatStarAlgEquiv V.α k x : H →L[ℂ] H) ∈ V.filt (m + (k : ℤ))
  | 0, m, x => by simp [iterNatStarAlgEquiv]
  | k + 1, m, x => by
      have ih := iterNat_filt_cov_pos V k m x
      have hstep := V.filt_cov (m + (k : ℤ)) (iterNatStarAlgEquiv V.α k x)
      have heq : m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at hstep
      exact ih.trans hstep

private lemma iterNat_filt_cov_neg (V : FilteredFiniteVNA H) :
    ∀ (k : ℕ) (m : ℤ) (x : VNAElem V.M),
      (x : H →L[ℂ] H) ∈ V.filt m ↔
        (iterNatStarAlgEquiv V.α.symm k x : H →L[ℂ] H) ∈ V.filt (m - (k : ℤ))
  | 0, m, x => by simp [iterNatStarAlgEquiv]
  | k + 1, m, x => by
      have ih := iterNat_filt_cov_neg V k m x
      have hstep := filt_cov_symm V (m - (k : ℤ)) (iterNatStarAlgEquiv V.α.symm k x)
      have heq : m - (k : ℤ) - 1 = m - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at hstep
      exact ih.trans hstep

private lemma iterStarAlgEquiv_filt_cov (V : FilteredFiniteVNA H) (m n : ℤ) (x : VNAElem V.M) :
    (x : H →L[ℂ] H) ∈ V.filt m ↔
      (iterStarAlgEquiv V.α n x : H →L[ℂ] H) ∈ V.filt (m + n) := by
  cases n with
  | ofNat k => exact iterNat_filt_cov_pos V k m x
  | negSucc k =>
      have heq : m + Int.negSucc k = m - ((k + 1 : ℕ) : ℤ) := by omega
      rw [heq]
      exact iterNat_filt_cov_neg V (k + 1) m x

private lemma iterStarAlgEquiv_E_filt (V : FilteredFiniteVNA H) (m n : ℤ) (x : VNAElem V.M) :
    iterStarAlgEquiv V.α n (V.E_filt m x) =
      V.E_filt (m + n) (iterStarAlgEquiv V.α n x) := by
  let Φ := iterStarAlgEquiv V.α n
  apply sub_eq_zero.mp
  have hmem1 : (Φ (V.E_filt m x) : H →L[ℂ] H) ∈ V.filt (m + n) :=
    (iterStarAlgEquiv_filt_cov V m n (V.E_filt m x)).mp ((V.isCondExp_filt m).mem_sub x)
  have hmem2 : (V.E_filt (m + n) (Φ x) : H →L[ℂ] H) ∈ V.filt (m + n) :=
    (V.isCondExp_filt (m + n)).mem_sub (Φ x)
  refine isTauCondExp_eq_zero_of_trace V.toFiniteVNA (V.filt (m + n)) (sub_mem hmem1 hmem2) ?_
  intro z hz
  have hz_symm : (Φ.symm z : H →L[ℂ] H) ∈ V.filt m := by
    apply (iterStarAlgEquiv_filt_cov V m n (Φ.symm z)).mpr
    change (Φ (Φ.symm z) : H →L[ℂ] H) ∈ V.filt (m + n)
    rw [Φ.apply_symm_apply]
    exact hz
  rw [mul_sub, map_sub, (V.isCondExp_filt (m + n)).trace_eq z hz (Φ x)]
  have h1 : V.τ (z * Φ (V.E_filt m x)) = V.τ (z * Φ x) := by
    calc V.τ (z * Φ (V.E_filt m x))
        = V.τ (Φ (Φ.symm z) * Φ (V.E_filt m x)) := by rw [Φ.apply_symm_apply]
      _ = V.τ (Φ (Φ.symm z * V.E_filt m x)) := by rw [← map_mul]
      _ = V.τ (Φ.symm z * V.E_filt m x) := iterStarAlgEquiv_tau V n _
      _ = V.τ (Φ.symm z * x) := (V.isCondExp_filt m).trace_eq (Φ.symm z) hz_symm x
      _ = V.τ (Φ (Φ.symm z * x)) := (iterStarAlgEquiv_tau V n _).symm
      _ = V.τ (z * Φ x) := by rw [map_mul, Φ.apply_symm_apply]
  rw [h1, sub_self]

private lemma foldl_mul_eq_mul_prod {A ι : Type*} [Monoid A] (f : ι → A) :
    ∀ (l : List ι) (init : A),
      l.foldl (fun acc j => acc * f j) init = init * (l.map f).prod
  | [], init => (mul_one init).symm
  | j :: js, init => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [foldl_mul_eq_mul_prod f js (init * f j), mul_assoc]

private lemma orderedProd_eq_list_prod {A : Type*} [Monoid A] {k : ℕ} (a : Fin k → A) :
    orderedProd a = ((List.finRange k).map a).prod := by
  rw [orderedProd, foldl_mul_eq_mul_prod, one_mul]

private lemma list_split_of_nodup_mem {ι : Type*} [DecidableEq ι] {x : ι} :
    ∀ {l : List ι}, l.Nodup → x ∈ l →
      ∃ l₁ l₂ : List ι, l = l₁ ++ x :: l₂ ∧ x ∉ l₁ ∧ x ∉ l₂
  | [], _, hx => by simp at hx
  | y :: ys, hnodup, hx => by
      rcases List.nodup_cons.mp hnodup with ⟨hy_not_mem, hys_nodup⟩
      by_cases hxy : y = x
      · subst hxy
        exact ⟨[], ys, rfl, by simp, hy_not_mem⟩
      · have hx_ys : x ∈ ys := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact absurd rfl hxy
          · exact hmem
        obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := list_split_of_nodup_mem hys_nodup hx_ys
        refine ⟨y :: l₁, l₂, rfl, ?_, hl₂⟩
        intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact hxy h.symm
        · exact hl₁ h

private lemma vna_list_prod_mem {M N : VonNeumannAlgebra H} {ι : Type*} (f : ι → VNAElem M) :
    ∀ (l : List ι), (∀ i ∈ l, (f i : H →L[ℂ] H) ∈ N) →
      (((l.map f).prod : VNAElem M) : H →L[ℂ] H) ∈ N
  | [], _ => one_mem N
  | i :: is, h => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_mem (h i (by simp))
        (vna_list_prod_mem f is (fun j hj => h j (List.mem_cons_of_mem i hj)))

end Noncommutative

/-- **Lemma 3.2 (noncommutative far-range peeling):** Preserving left-to-right product
order `j = 1, ..., k` in any `FilteredFiniteVNA H`. -/
theorem lemma_3_2_peel_nc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : FilteredFiniteVNA H) {k : ℕ} {P : Fin k → Polynomial ℚ}
    (n0 : ℕ) (c0 : ℝ) (σ : Equiv.Perm (Fin k))
    (hc0 : 0 < c0)
    (hmono : ∀ j : Fin k,
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) n + 1 ≤ evalInt (P j) (n + 1)) ∨
      (∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P j) (n + 1) + 1 ≤ evalInt (P j) n))
    (hsep : ∀ (n : ℤ), (n0 : ℤ) ≤ n → ∀ (i j : Fin k), i < j →
      ((evalInt (P (σ j)) n : ℝ) - (evalInt (P (σ i)) n : ℝ)) ≥ c0 * (n : ℝ))
    (L NL : ℕ) (hNL1 : n0 ≤ NL) (hNL2 : (4 / c0) * (2 ^ L : ℝ) ≤ (NL : ℝ))
    (S : Finset (Fin k)) (hS : S.Nonempty) (jstar : Fin k) (hjstar : jstar ∈ S)
    (hjmax : ∀ j ∈ S, σ.symm j ≤ σ.symm jstar)
    (y : Fin k → VNAElem V.M)
    (hy_in : ∀ j ∈ S, (y j : H →L[ℂ] H) ∈ V.filt (2 ^ L : ℤ) ∧
      V.E_filt (-(2 ^ L : ℤ)) (y j) = 0)
    (hy_out : ∀ j ∉ S, (y j : H →L[ℂ] H) ∈ V.tail)
    (b : ℕ) :
    let DL : ℕ := 2 ^ (L + 1) + 1
    let nm : ℕ → ℤ := fun m => (NL + b + m * DL : ℕ)
    let Y : ℕ → VNAElem V.M := fun m => orderedProd (fun j => iterStarAlgEquiv V.α (evalInt (P j) (nm m)) (y j))
    (∀ m : ℕ,
      (Y m : H →L[ℂ] H) ∈ V.filt (evalInt (P jstar) (nm m) + (2 ^ L : ℤ)) ∧
      V.E_filt (evalInt (P jstar) (nm m) - (2 ^ L : ℤ)) (Y m) = 0) ∧
    ((∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P jstar) n + 1 ≤ evalInt (P jstar) (n + 1)) →
      ∀ m : ℕ, 1 ≤ m →
        V.filt (evalInt (P jstar) (nm (m - 1)) + (2 ^ L : ℤ)) ≤
          V.filt (evalInt (P jstar) (nm m) - (2 ^ L : ℤ))) ∧
    ((∀ n : ℤ, (n0 : ℤ) ≤ n → evalInt (P jstar) (n + 1) + 1 ≤ evalInt (P jstar) n) →
      ∀ (M q : ℕ), 1 ≤ q → q ≤ M →
        V.filt (evalInt (P jstar) (nm (M - (q - 1))) + (2 ^ L : ℤ)) ≤
          V.filt (evalInt (P jstar) (nm (M - q)) - (2 ^ L : ℤ))) := by
  let _ := hmono
  let _ := hS
  intro DL nm Y
  refine ⟨?_, ?_, ?_⟩
  · intro m
    obtain ⟨p_star, hp_star⟩ : ∃ z : ℤ, z = evalInt (P jstar) (nm m) := ⟨_, rfl⟩
    rw [← hp_star]
    let f : Fin k → VNAElem V.M := fun j => iterStarAlgEquiv V.α (evalInt (P j) (nm m)) (y j)
    have hNL_nm : (NL : ℤ) ≤ nm m := by
      dsimp only [nm]
      exact_mod_cast (show NL ≤ NL + b + m * DL by omega)
    have hf_minus : ∀ j : Fin k, j ≠ jstar →
        (f j : H →L[ℂ] H) ∈ V.filt (p_star - (2 ^ L : ℤ)) := by
      intro j hjne
      by_cases hjS : j ∈ S
      · have h1 : (f j : H →L[ℂ] H) ∈ V.filt ((2 ^ L : ℤ) + evalInt (P j) (nm m)) :=
          (iterStarAlgEquiv_filt_cov V (2 ^ L : ℤ) (evalInt (P j) (nm m)) (y j)).mp
            (hy_in j hjS).1
        have hle : (2 ^ L : ℤ) + evalInt (P j) (nm m) ≤ p_star - (2 ^ L : ℤ) := by
          have := sep_index_le hc0 hsep hNL1 hNL2 hjmax hNL_nm hjS hjne
          omega
        exact V.filt_mono hle h1
      · let a : ℤ := p_star - (2 ^ L : ℤ) - evalInt (P j) (nm m)
        have hya : (y j : H →L[ℂ] H) ∈ V.filt a := (V.tail_spec (y j)).mp (hy_out j hjS) a
        have h1 : (f j : H →L[ℂ] H) ∈ V.filt (a + evalInt (P j) (nm m)) :=
          (iterStarAlgEquiv_filt_cov V a (evalInt (P j) (nm m)) (y j)).mp hya
        have heq : a + evalInt (P j) (nm m) = p_star - (2 ^ L : ℤ) := by omega
        rw [heq] at h1
        exact h1
    have hf_plus : ∀ j : Fin k, (f j : H →L[ℂ] H) ∈ V.filt (p_star + (2 ^ L : ℤ)) := by
      intro j
      by_cases hjeq : j = jstar
      · rw [hjeq]
        have h1 : (f jstar : H →L[ℂ] H) ∈ V.filt ((2 ^ L : ℤ) + p_star) := by
          dsimp only [f]
          rw [← hp_star]
          exact (iterStarAlgEquiv_filt_cov V (2 ^ L : ℤ) p_star (y jstar)).mp (hy_in jstar hjstar).1
        have heq : (2 ^ L : ℤ) + p_star = p_star + (2 ^ L : ℤ) := add_comm _ _
        rw [heq] at h1
        exact h1
      · have hle : p_star - (2 ^ L : ℤ) ≤ p_star + (2 ^ L : ℤ) := by
          have : (0 : ℤ) ≤ (2 ^ L : ℤ) := by positivity
          omega
        exact V.filt_mono hle (hf_minus j hjeq)
    have hY_eq : Y m = ((List.finRange k).map f).prod := orderedProd_eq_list_prod f
    refine ⟨?_, ?_⟩
    · rw [hY_eq]
      exact vna_list_prod_mem f (List.finRange k) (fun j _ => hf_plus j)
    · obtain ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩ :=
        list_split_of_nodup_mem (List.nodup_finRange k) (List.mem_finRange jstar)
      have hsplit : Y m = (l₁.map f).prod * f jstar * (l₂.map f).prod := by
        rw [hY_eq, hl_eq, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
          mul_assoc]
      have hl₁_mem : (((l₁.map f).prod : VNAElem V.M) : H →L[ℂ] H) ∈
          V.filt (p_star - (2 ^ L : ℤ)) :=
        vna_list_prod_mem f l₁ (fun j hj => hf_minus j (fun h => hl₁ (h ▸ hj)))
      have hl₂_mem : (((l₂.map f).prod : VNAElem V.M) : H →L[ℂ] H) ∈
          V.filt (p_star - (2 ^ L : ℤ)) :=
        vna_list_prod_mem f l₂ (fun j hj => hf_minus j (fun h => hl₂ (h ▸ hj)))
      have hfjstar_zero : V.E_filt (p_star - (2 ^ L : ℤ)) (f jstar) = 0 := by
        have hcov := iterStarAlgEquiv_E_filt V (-(2 ^ L : ℤ)) p_star (y jstar)
        have heq : -(2 ^ L : ℤ) + p_star = p_star - (2 ^ L : ℤ) := by omega
        rw [heq, (hy_in jstar hjstar).2, map_zero] at hcov
        have hfj : f jstar = iterStarAlgEquiv V.α p_star (y jstar) := by
          dsimp only [f]
          rw [hp_star]
        rw [hfj]
        exact hcov.symm
      rw [hsplit, isTauCondExp_bimodule (V.isCondExp_filt (p_star - (2 ^ L : ℤ)))
        hl₁_mem hl₂_mem (f jstar), hfjstar_zero, mul_zero, zero_mul]
  · intro hinc m hm
    exact V.filt_mono (peel_step_inc hNL1 hinc hm)
  · intro hdec M q hq1 hqM
    exact V.filt_mono (peel_step_dec hNL1 hdec hq1 hqM)

end MultilinearErgodic
end
