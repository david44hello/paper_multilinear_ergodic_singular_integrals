# Multilinear Ergodic Singular Integrals and Polynomial Carleson Operators Converge Pointwise and Noncommutatively for Log-Dini Filtered Observables

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/KKDTR.VNQKF  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25868138  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25868137

## Abstract

We establish pointwise almost-everywhere convergence, finite r-variation (r > 2), simultaneous all-degree polynomial Carleson control, higher-dimensional ℤ^d Calderón–Zygmund extensions, and noncommutative two-sided almost uniform convergence for multilinear ergodic singular integrals of arbitrary arity k ≥ 1—including the trilinear and k-linear ergodic Hilbert transforms (k ≥ 3) whose Euclidean L^p boundedness remains open. Every theorem is proved completely from first principles via multiscale martingale peeling, with zero external load-bearing citations and without standard Borel, separability, ergodicity, hyperfiniteness, or asymptotic abelianness hypotheses. On any invertible measure-preserving ℤ-system (X, B, μ, T) with a T-covariant filtration (F_m)_(m ∈ ℤ) and tail σ-algebra T := ⋂_(m ∈ ℤ) F_m, let D_log^p(X, μ, F_•) (p = 2 or ∞) denote the Log-Dini filtration space of bounded observables satisfying ∑_(L=0)^∞ (L + 1) ω_p(f; 2^L) < ∞ (containing all finite-cylinder observables, all Hölder-continuous observables on Bernoulli shifts, and all observables with polylogarithmic decay ω_p(f; m) = O((log(m + 2))^(-2 - δ)) (δ > 0)). For any admissible integer-valued polynomials P₁, …, P_k ∈ ℚ[n] with deg P_j ≥ 1 and pairwise non-constant differences deg(P_i − P_j) ≥ 1, and any discrete Calderón–Zygmund size-1 kernel |K(n)| ≤ C_K / |n|, we prove: (i) for f₁, …, f_k ∈ D_log², the tail-subtracted truncated singular integrals converge μ-a.e. (both one-sided halves separately) and in L² with finite L¹ r-variation for every r > 2 (yielding raw principal-value k-linear polynomial ergodic Hilbert transform convergence and r-variation on every K-system); (ii) for f₁, …, f_k ∈ D_log^∞, writing e(t) := exp(2πit), the polynomial-modulated singular integrals with phase e(Q(n)) are uniformly Cauchy and maximally finite over all real polynomials Q ∈ ℝ[n] of degree ≤ d, simultaneously for every d ≥ 0 on a single μ-full-measure set; (iii) via cone partitioning and coordinate-directed filtrations, all three properties extend to higher-dimensional ℤ^d Calderón–Zygmund kernels |K(n)| ≤ C_K ‖n‖_∞^(-d) along distinct nonzero linear integer dilations T^(c_j n) for every d ≥ 1 and k ≥ 1; (iv) via a self-contained dimension-free tracial noncommutative Azuma–Hoeffding inequality, simultaneous all-degree noncommutative multilinear polynomial Carleson two-sided almost uniform convergence holds for Log-Dini observables in arbitrary filtered finite von Neumann algebras (including the free group factor L(F_∞)); and (v) four sharpness counterexamples show the necessity of odd-kernel cancellation on the constant mode, pairwise non-constant polynomial differences, tail subtraction, and operator-projection cutoffs (alongside the logarithmic barrier to naive L^∞ triangle-inequality approximation).

## Contents

- `paper/multilinear_ergodic_singular_integrals_v1.pdf`: the paper (v1, 20 pages).
- `paper/multilinear_ergodic_singular_integrals_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 14:20:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982626** (`2027-01-01 14:37:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
