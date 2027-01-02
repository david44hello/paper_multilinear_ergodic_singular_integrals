<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved (zero custom Lean axioms; 10 of 13 compared declarations are unconditional, and the 3 declarations of Theorem 1.5 are proved given Umegaki's (1954) published theorem on tau-preserving conditional expectations supplied as structure fields of `FilteredFiniteVNA`, which are not formalized here).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof in the solution has the stated type. | Passed |
| nanoda | An independent proof checker accepted the solution. | Passed |
| Comparator | The 13 compared theorem declarations match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_multilinear_ergodic_singular_integrals/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Multilinear Ergodic Singular Integrals and Polynomial Carleson Operators Converge Pointwise and Noncommutatively for Log-Dini Filtered Observables

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_multilinear_ergodic_singular_integrals).

This Lean 4 formalization proves all five main theorems of version 1 of the paper (13 compared declarations covering Theorems 1.2–1.6: 10 unconditional and 3 conditional) together with all five supporting lemmas (Lemmas 2.1–2.3 and 3.1–3.2) in Lean 4.37.1 and Mathlib with zero custom or cited Lean axioms and zero external computer checks. Theorems 1.2, 1.3, 1.4, and 1.6 (10 declarations) are proved unconditionally; the 3 declarations of Theorem 1.5 (`theorem_1_5_ab`, `theorem_1_5_c`, `theorem_1_5_c_trivial_tail_criterion`) are proved given the published theorem of Umegaki (1954) on positive, operator-norm contractive, tau-preserving conditional expectations onto unital von Neumann subalgebras of a finite von Neumann algebra, supplied as explicit structure fields of `FilteredFiniteVNA` (these external inputs are not formalized here); see [WHAT_TO_READ.md](WHAT_TO_READ.md) for all modeling details.

- **Theorem 1.2 (`theorem_1_2_a`, `theorem_1_2_b`, `theorem_1_2_c`).** For every `k >= 1`, admissible tuple of integer-valued polynomials `P_1, ..., P_k`, discrete Calderón–Zygmund size-1 kernel `K`, invertible measure-preserving probability system with covariant filtration `F`, and observables in the Log-Dini space `D_log^2`, the tail-subtracted multilinear operators `H_R^+`, `H_R^-`, and `H_R` converge pointwise a.e. and in `L^2`, the one-sided operators `H_R^+` and `H_R^-` satisfy the `L^2` maximal bound and `L^1` `r`-variation bound (`r > 2`) with constants depending only on `k, P` (and `r`) (yielding a.e. finite `r`-variation for `H_R`), and two-sided `H_R` agrees a.e. with the raw uncentered principal-value operator `HRaw` on `K`-systems for odd kernels.
- **Theorem 1.3 (`theorem_1_3`).** For observables in `D_log^infty`, on a single full-measure set and simultaneously for every degree `d >= 0`, the polynomial-modulated operators `H_R^+(Q)` and `H_R^-(Q)` are uniformly Cauchy over all real polynomials `Q` of degree at most `d`, converge pointwise for every such `Q` (together with `H_R(Q)`), and have finite polynomial Carleson supremum.
- **Theorem 1.4 (`theorem_1_4_a`, `theorem_1_4_b`).** For every `d >= 1`, `k >= 1`, distinct nonzero integer dilations `c_1, ..., c_k`, invertible measure-preserving probability `Z^d`-action with coordinate-directed filtrations, and size-`d` kernel `K`, establishes `L^2` and a.e. convergence, the `L^2` maximal bound, finite `L^1` `r`-variation (`r > 2`), raw principal-value convergence under trivial common tail and vanishing shell sums (`D_log^{2,(d)}`), and simultaneous all-degree multivariate polynomial Carleson uniform Cauchy convergence and a.e. maximal finiteness (`D_log^{infty,(d)}`).
- **Theorem 1.5 (`theorem_1_5_ab`, `theorem_1_5_c`, `theorem_1_5_c_trivial_tail_criterion`).** For any filtered finite von Neumann algebra `(M, tau, alpha, M_bullet)` (with supplied tau-preserving conditional expectations), `k >= 1`, admissible integer-valued polynomials `P`, size-1 kernel `K`, observables in `D_log^infty(M, M_bullet)`, and `epsilon > 0`, constructs a single star projection `e` with `Re(tau(1 - e)) < epsilon` on which, simultaneously for all `d >= 0`, the noncommutative polynomial-modulated operators `H_R^{nc,±}(Q)` are two-sided almost uniformly Cauchy over `deg(Q) <= d`, converge in operator norm from both sides, and have finite two-sided Carleson supremum; proves raw principal-value convergence for trivial tail and odd kernels, together with the dense trace-independence criterion for trivial tail.
- **Theorem 1.6 (`theorem_1_6_a`, `theorem_1_6_b`, `theorem_1_6_c`, `theorem_1_6_d`).** Establishes all four sharpness counterexamples: (a) necessity of odd-kernel cancellation on constant observables; (b) existence of a `K`-system counterexample for every constant polynomial shift `b` (instantiated in the library on the two-sided Bernoulli shift); (c) existence of a non-K-system counterexample with mean-zero tail-measurable observables (instantiated in the library on a Bernoulli shift crossed with an irrational circle rotation); and (d) the naive `L^infty` logarithmic barrier, the explicit `2`-adic sign divergence identity, and existence of a noncommutative `FilteredFiniteVNA` with trivial tail and `u in M_0 cap D_log^infty` (`E_{-1}(u) = 0`, `tau(u) = 0`) whose two-sided `H_R^{nc}(0)` fails to be Cauchy in operator norm (instantiated in the library by the infinite tensor product `⨂_Z (M_2(C), tr_2)` and site-0 Pauli observable `sigma_z^{(0)}`).

## What the proof constructs

All core definitions appear in [Defs.lean](MultilinearErgodic/Defs.lean) and are replicated identically in the standalone challenge file [RegistryChallenge.lean](RegistryChallenge.lean). The library proves from scratch:
- Doob's `L^2` maximal inequality, the `L^2` disjoint-interval jump-counting bound, and the weak-`L^2` and `L^1` Lépingle `r`-variation inequalities ([Lepingle.lean](MultilinearErgodic/Engines/Lepingle.lean));
- Complex Azuma–Hoeffding and univariate/multivariate polynomial phase nets ([AzumaNet.lean](MultilinearErgodic/Engines/AzumaNet.lean));
- Hilbert-space polar decomposition in a von Neumann algebra, binary and unconditional countable Kaplansky projection subadditivity, Araki–Lieb–Thirring and tracial Golden–Thompson via Hadamard's three-lines theorem and Strang–Trotter, and dimension-free tracial noncommutative Azuma–Hoeffding via `2 x 2` Hermitian dilation ([NCAzuma.lean](MultilinearErgodic/Engines/NCAzuma.lean));
- Symmetric multiscale shell decompositions ([Shells.lean](MultilinearErgodic/Core/Shells.lean)) and polynomial separation with far-range martingale peeling ([PolySep.lean](MultilinearErgodic/Core/PolySep.lean));
- Concrete non-vacuity witnesses: 1D and 2D Bernoulli shifts ([Witnesses.lean](MultilinearErgodic/Witnesses.lean)) and the infinite tensor product von Neumann algebra `⨂_Z (M_2(C), tr_2)` on `ℓ²(Z ->₀ Fin 4)` ([Hyperfinite.lean](MultilinearErgodic/Hyperfinite.lean)).

The [claim map](CLAIM_MAP.tsv) lists all 13 compared main declarations and supporting lemmas. The [reading guide](WHAT_TO_READ.md) explains the mathematical structure, definitions, modeling choices, and verification checks.

## How to verify

Install Lean through `elan`, then run the following from this `lean/` directory. The pinned toolchain and Mathlib version are `4.37.1`. Building the full library from empty requires up to 16 GB RAM.

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator
```

The first command scans the sources, builds the solution and challenge modules, and verifies via [PrintAxioms.lean](PrintAxioms.lean) that all 13 compared declarations depend only on Lean's three standard axioms. The second command runs `lake comparator` to verify that the proved declarations in [RegistrySolution.lean](RegistrySolution.lean) match the stated declarations in [RegistryChallenge.lean](RegistryChallenge.lean). Only `RegistryChallenge.lean` contains open proof bodies. A successful comparator run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0; see [LICENSE](../LICENSE).
