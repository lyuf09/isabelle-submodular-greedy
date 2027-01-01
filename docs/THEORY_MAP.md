# Theory Map

The direct imports below come from the [official June 29, 2026 AFP source archive](https://isa-afp.org/release/afp-Submodular_Greedy-2026-06-29.tar.gz) for Isabelle2025-2. Its `ROOT` lists the eight theories in `Submodular_Greedy`. The table links to the AFP theory browser.

| Published theory | Direct imports | Role |
| --- | --- | --- |
| [`Submodular_Base`](https://isa-afp.org/thys/Submodular_Greedy/Submodular_Base.html) | `Complex_Main` | Normalized monotone submodular objectives, marginal gains, feasibility, and the cardinality-constrained optimum. |
| [`Greedy_Submodular_Construct`](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Construct.html) | `../Core/Submodular_Base` | Classical greedy construction, its choice-based maximum-gain selector, and facts about the resulting sets. |
| [`Greedy_Step_Spec`](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Step_Spec.html) | `../Algorithms/Greedy_Submodular_Construct` | Names `Greedy_Setup` with a selector as the `Greedy_Step_Oracle` locale. |
| [`Greedy_Submodular_Approx`](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Approx.html) | `Greedy_Step_Spec` | Classical finite-step and `1 − 1/e` value guarantees and their use with `Greedy_Step_Oracle`. |
| [`Lazy_Greedy_Oracle`](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Oracle.html) | `Greedy_Submodular_Construct` | Lazy maximum-gain selection using valid cached upper bounds. |
| [`Lazy_Greedy_Stateful`](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful.html) | `Lazy_Greedy_Oracle` | Iteration with a selected set and retained upper bounds, including cache validity. |
| [`Lazy_Greedy_Stateful_StepSpec`](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_StepSpec.html) | `../Algorithms/Lazy_Greedy_Stateful` | For the verified run, packages candidate membership, maximum gain, and the next-set update. |
| [`Lazy_Greedy_Stateful_Approx`](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_Approx.html) | `Greedy_Submodular_Approx`, `Lazy_Greedy_Stateful_StepSpec` | Combines the classical approximation machinery with the stateful step properties to bound the value after `k` steps. |

The stateful lazy proof uses properties of its concrete run at every iteration. The cached upper bounds are carried in the state, and the step-specification lemmas expose the gain-maximizing choice on the current remainder. The final proof uses those facts in a geometric gap bound.

## Source boundaries

| Source | Session and scope |
| --- | --- |
| [Official AFP publication](https://isa-afp.org/entries/Submodular_Greedy.html) | `Submodular_Greedy`, the authoritative distribution for the eight published theories. |
| [Historical GitHub release `v1.0-afp`](https://github.com/lyuf09/isabelle-submodular-greedy/releases/tag/v1.0-afp) | Tag commit `62fc5ee1df90262a560d27095cfbf958812318c9`. Its eight theory files match the dated AFP archive. The tag's `ROOT` declares `Submodular_Greedy` and its README records the older name `Submodular_Greedy_AFP`. |
| [Standalone repository `main`](../README.md#repository-overview) | `Submodular_Greedy_Experiments`, with versions of the classical and lazy developments plus stochastic greedy, oracle-cost analyses, coverage instances, and experiment theories. See [selected theorem interface differences](THEOREM_INDEX.md#standalone-repository-differences). |
| [Independent maximum-coverage example](../examples/downstream-client/README.md) | `Submodular_Greedy_Maximum_Coverage_Client`, a separate session that uses the published AFP session as its parent. |
