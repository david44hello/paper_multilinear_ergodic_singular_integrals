-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultilinearErgodic.Defs
public import MultilinearErgodic.Engines.Lepingle
public import MultilinearErgodic.Engines.AzumaNet
public import MultilinearErgodic.Engines.NCAzuma
public import MultilinearErgodic.Core.Shells
public import MultilinearErgodic.Core.PolySep
public import MultilinearErgodic.Proofs.Theorem12
public import MultilinearErgodic.Proofs.Theorem13
public import MultilinearErgodic.Proofs.Theorem14
public import MultilinearErgodic.Proofs.Theorem15
public import MultilinearErgodic.Proofs.Theorem16

/-!
# Paper Statements Index (Version 1)

Theorem and lemma numbers as in version 1 of the paper:
* Lemma 2.1: `lemma_2_1_a`, `lemma_2_1_b`, `lemma_2_1_c`
* Lemma 2.2: `lemma_2_2_a`, `lemma_2_2_b`
* Lemma 2.3: `lemma_2_3_a`, `lemma_2_3_b`, `lemma_2_3_c`
* Lemma 3.1: `lemma_3_1_comm`, `lemma_3_1_comm_tendsto`, `lemma_3_1_nc`
* Lemma 3.2: `lemma_3_2_sep`, `lemma_3_2_peel_comm`, `lemma_3_2_peel_nc`
* Theorem 1.2: `theorem_1_2_a`, `theorem_1_2_b`, `theorem_1_2_c`
* Theorem 1.3: `theorem_1_3`
* Theorem 1.4: `theorem_1_4_a`, `theorem_1_4_b`
* Theorem 1.5: `theorem_1_5_ab`, `theorem_1_5_c`, `theorem_1_5_c_trivial_tail_criterion`
* Theorem 1.6: `theorem_1_6_a`, `theorem_1_6_b`, `theorem_1_6_c`, `theorem_1_6_d`
-/

@[expose] public section
noncomputable section

namespace MultilinearErgodic.Paper

export MultilinearErgodic (
  lemma_2_1_a lemma_2_1_b lemma_2_1_c
  lemma_2_2_a lemma_2_2_b
  lemma_2_3_a lemma_2_3_b lemma_2_3_c
  lemma_3_1_comm lemma_3_1_comm_tendsto lemma_3_1_nc
  lemma_3_2_sep lemma_3_2_peel_comm lemma_3_2_peel_nc
  theorem_1_2_a theorem_1_2_b theorem_1_2_c
  theorem_1_3
  theorem_1_4_a theorem_1_4_b
  theorem_1_5_ab theorem_1_5_c theorem_1_5_c_trivial_tail_criterion
  theorem_1_6_a theorem_1_6_b theorem_1_6_c theorem_1_6_d
)

end MultilinearErgodic.Paper
end
