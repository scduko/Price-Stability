<!--
Copyright (c) 2026 Joshua S. Gans and Scott Duke Kominers. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-->

# Price-Stability

Lean 4 formalization of [*Stability of an Equilibrium for a Competitive Economy*](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7893541) by Joshua S. Gans ⓡ Scott Duke Kominers,
including the Online Appendix.
It builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and [MathEconLib](https://github.com/matheconlib/matheconlib).

| Paper | Lean entry point |
| --- | --- |
| Theorem 1. Prices can stay fixed after demand changes | [Settled prices under sales-based rules](CompetitiveEquilibriumStability/Recovery/Rules.lean) |
| Theorem 3 and Corollary 2. Learning from sales and turnaways | [Cumulative pricing error and convergence](PostedPrices/Equilibrium/Convergence.lean) |
| Theorem 6. Price adjustment under recurrent shocks | [Expected pricing error](PostedPrices/Shocks/Bound.lean) and [undetected shocks](CompetitiveEquilibriumStability/Existence/Unnoticed.lean) |

The [main results](CompetitiveEquilibriumStability/MainResults.lean) and
[Online Appendix results](CompetitiveEquilibriumStability/OnlineAppendix.lean) state the numbered
theorems in paper order. The [paper-to-Lean guide](CompetitiveEquilibriumStability/README.md) links
to the proofs and explains their scope. The [core library](PostedPrices/README.md) defines posted
prices, observations, beliefs and optimal pricing rules. [Worked examples](CompetitiveEquilibriumStabilityExamples/),
[core tests](PostedPricesTest/), and [paper-specific tests](CompetitiveEquilibriumStabilityTest/) build separately.

## Build and use

With [elan](https://github.com/leanprover/elan) and Python 3.11 or later, clone the repository and run the checks.

```sh
git clone https://github.com/scduko/Price-Stability.git
cd Price-Stability
lake exe cache get
scripts/check.sh
```

The check builds the libraries, runs the linters and audits the proofs.
Use `import CompetitiveEquilibriumStability` for the full formalization or
`import PostedPrices` for the core.

## Citation and license

Please cite the paper and the commit of [scduko/Price-Stability](https://github.com/scduko/Price-Stability) that you used.
[Citation metadata](CITATION.cff) · [Apache License 2.0](LICENSE)
