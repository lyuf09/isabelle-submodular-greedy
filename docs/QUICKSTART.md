# AFP Quick Start

Start with the [official AFP entry](https://isa-afp.org/entries/Submodular_Greedy.html) for downstream work on classical deterministic greedy and stateful lazy greedy. The entry links to all eight [browsable theories](THEORY_MAP.md), the proof outline, and the source archives under **Download**.

## Install and build the published session

Install the Isabelle version listed next to your archive on the AFP entry page. The examples here were checked with [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/) and the [June 29, 2026 AFP entry archive](https://isa-afp.org/release/afp-Submodular_Greedy-2026-06-29.tar.gz). Put the installation's `bin` directory on your `PATH` or invoke `isabelle` by its full path.

```sh
isabelle version
curl -fLO https://isa-afp.org/release/afp-Submodular_Greedy-2026-06-29.tar.gz
tar -xzf afp-Submodular_Greedy-2026-06-29.tar.gz
AFP_ENTRY="$PWD/Submodular_Greedy"
isabelle build -d "$AFP_ENTRY" Submodular_Greedy
```

The published `ROOT` declares `Submodular_Greedy` with parent `HOL` and lists the Isabelle distribution sessions `HOL-Library` and `HOL-Analysis`. It declares no additional AFP session dependencies, so the entry archive suffices. For a full matching [AFP distribution](https://isa-afp.org/download/), [register its `thys` directory](https://isa-afp.org/help/) with `isabelle components -u /path/to/afp/thys` and then build with `isabelle build Submodular_Greedy`. Use one registration path for the session.

## Build a minimal client

In a separate directory, save the following as `ROOT`.

```text
session Submodular_Greedy_Quickstart = Submodular_Greedy +
  theories
    AFP_Quickstart
```

Save the theory as `AFP_Quickstart.thy` beside it. The two imports expose the approximation results and their prerequisite theories.

```isabelle
theory AFP_Quickstart
  imports
    "Submodular_Greedy.Greedy_Submodular_Approx"
    "Submodular_Greedy.Lazy_Greedy_Stateful_Approx"
begin

thm Greedy_Submodular_Approx.Greedy_Setup.greedy_sequence_bound
thm Greedy_Submodular_Approx.Greedy_Setup.greedy_approximation
thm Lazy_Greedy_Stateful_Approx.Cardinality_Constraint.lazy_stateful_approximation

context Greedy_Setup
begin

lemma client_bound:
  assumes "0 < k"
  shows "(1 - (1 - 1 / real k) ^ k) * OPT_k \<le> f (greedy_set k)"
  by (rule greedy_sequence_bound[OF assms])

end
end
```

Set `QUICKSTART_DIR` to the absolute path of this directory, then run the build. In Isabelle/jEdit, open the theory with the same AFP session available and inspect the output of the three `thm` commands.

```sh
isabelle build -d "$AFP_ENTRY" -d "$QUICKSTART_DIR" Submodular_Greedy_Quickstart
isabelle jedit -d "$AFP_ENTRY" -l Submodular_Greedy "$QUICKSTART_DIR/AFP_Quickstart.thy"
```

## Instantiate a concrete objective

1. Fix a finite ground set `V` and a real-valued set function `f`. To interpret `Submodular_Func V f`, prove `finite V`, `f {} = 0`, monotonicity when `S ⊆ T ⊆ V`, and `f(S ∪ T) + f(S ∩ T) ≤ f(S) + f(T)` for `S,T ⊆ V`. Non-negativity on subsets follows from normalization and monotonicity.
2. Interpret `Cardinality_Constraint V f k` by also proving `k ≤ card V`. Its `OPT_k` is the maximum over subsets of `V` of size at most `k`. Prove `0 < k` separately for the approximation theorems.
3. For classical greedy, interpret `Greedy_Setup V f k argmax_gain`. The selector must return a member of each finite nonempty candidate set and maximize the marginal gain over that set. The AFP's `argmax_gain_some` supplies such a selector, with `argmax_gain_some_mem` and `argmax_gain_some_max` discharging the two obligations. Apply the interpreted `greedy_sequence_bound` or `greedy_approximation` to the proof of `0 < k`.
4. For stateful lazy greedy, apply `lazy_stateful_approximation` under the `Cardinality_Constraint` interpretation and the same positivity proof. The session provides the lazy state and proves the cache and selection properties.

The [independent maximum-coverage client](../examples/downstream-client/README.md) shows the complete concrete interpretation, the finite-step bound at `k = 2`, and the classical and lazy `1 − 1/e` bounds. See the [theorem index](THEOREM_INDEX.md) for exact fact names, assumptions, and source links.

## Troubleshooting

| Symptom | Check |
| --- | --- |
| `isabelle: command not found` or library/proof errors immediately after installation | Confirm `isabelle version` and use the archive listed for that version. |
| Unknown or duplicate `Submodular_Greedy` session | Pass `-d` the extracted directory containing the AFP `ROOT`, or use a single registered full AFP distribution. |
| Bad theory import | Use the quoted `Submodular_Greedy.Theory_Name` form and make `Submodular_Greedy` the client session's parent as shown above. The source subdirectories are internal to the published session. |
| Unsolved interpretation goals | Check the type of `f`, the restrictions to subsets of `V`, and the cardinality bound. A custom selector must satisfy membership and maximal gain on every finite nonempty candidate set in `Greedy_Setup`. |
| Approximation rule leaves a premise | Prove `0 < k`. Check that the theorem is from the AFP version and that the goal uses the same interpreted greedy set and `OPT_k`. |

## Source and citation

The [theory map](THEORY_MAP.md) distinguishes the AFP session, historical GitHub release, `Submodular_Greedy_Experiments` on `main`, and the downstream client. Cite Feier Lyu's AFP article using the [official BibTeX in the README](../README.md#citation) or [CITATION.cff](../CITATION.cff). See [ATTRIBUTION.md](../ATTRIBUTION.md) for repository and dataset provenance.
