# Independent maximum-coverage client

Choose at most two service plans to reach the most households. The objective is the cardinality of the union of the selected service areas, coerced to `real`.

| Plan | Households served |
| --- | --- |
| Broad | 1, 2, 3, 4 |
| East | 1, 2, 5 |
| West | 3, 4, 6 |

[`Maximum_Coverage_Client.thy`](Maximum_Coverage_Client.thy) proves that the objective is normalized, monotone, and submodular. For submodularity it writes the coverage count as a sum of zero-one contributions over the six households and proves the inequality household by household. The theory interprets `Cardinality_Constraint` at budget two and uses AFP's `argmax_gain_some` in the `Greedy_Setup` interpretation. It supplies both the ground-set cardinality condition and the positive budget.

The separate [`ROOT`](ROOT) declares `Submodular_Greedy_Maximum_Coverage_Client` with the published AFP session `Submodular_Greedy` as its parent. The direct imports are `Submodular_Greedy.Greedy_Submodular_Approx` and `Submodular_Greedy.Lazy_Greedy_Stateful_Approx`. The example's bounds use the published optimum `OPT_k` for the instantiated objective.

| Client theorem | AFP result reused |
| --- | --- |
| `coverage_greedy_feasible` | `Greedy_Submodular_Approx.Greedy_Setup.greedy_feasible` gives a feasible set after two steps. |
| `coverage_greedy_finite_step` | `Greedy_Submodular_Approx.Greedy_Setup.greedy_sequence_bound` gives the factor `1 − (1 − 1/2)² = 3/4`. |
| `coverage_greedy_ratio` | `Greedy_Submodular_Approx.Greedy_Setup.greedy_approximation` gives the classical `1 − 1/e` value bound. |
| `coverage_lazy_ratio` | `Lazy_Greedy_Stateful_Approx.Cardinality_Constraint.lazy_stateful_approximation` gives the same `1 − 1/e` bound for the stateful lazy set. |

## Reproduce the build

Use [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/) and the [official June 29, 2026 entry archive](https://isa-afp.org/release/afp-Submodular_Greedy-2026-06-29.tar.gz). Its SHA-256 is `b6d98df907cab8745655126823a5e03c1595666f06712a351dffd454d6e67e55`.

From this example directory, run the following. The extracted AFP entry can be stored elsewhere by using its absolute path for `-d`.

```sh
isabelle version
curl -fLO https://isa-afp.org/release/afp-Submodular_Greedy-2026-06-29.tar.gz
tar -xzf afp-Submodular_Greedy-2026-06-29.tar.gz
isabelle build -d "$PWD/Submodular_Greedy" -d . Submodular_Greedy_Maximum_Coverage_Client
```

Both sessions built successfully on macOS arm64 with Isabelle2025-2. The verification used a copy of the two client source files outside the repository, with the dated AFP entry as the only added library session. See the [AFP Quick Start](../../docs/QUICKSTART.md) for full AFP registration and the [theorem index](../../docs/THEOREM_INDEX.md) for source links. Cite the published library using the [AFP BibTeX](../../README.md#citation), and identify this client by its repository revision.
