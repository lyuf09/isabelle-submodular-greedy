# Published AFP Theorem Index

This index covers selected facts in the published `Submodular_Greedy` session. Names and propositions were queried in Isabelle2025-2 against the [June 29, 2026 AFP archive](https://isa-afp.org/release/afp-Submodular_Greedy-2026-06-29.tar.gz). The qualified names below can be passed directly to `thm` after importing the corresponding theory. See the [Quick Start](QUICKSTART.md) for the imports and the [theory map](THEORY_MAP.md) for direct dependencies.

## Assumptions and notation

Each theorem name identifies its defining theory and locale. The assumptions column adds the premises beyond that locale. Free set, element, and natural-number index variables are arbitrary subject to the stated premises.

| Locale | Assumptions |
| --- | --- |
| `Submodular_Func V f` | `V` is finite and `f` is real-valued with `f(∅) = 0`. For `S ⊆ T ⊆ V`, `f(S) ≤ f(T)`. For `S,T ⊆ V`, `f(S ∪ T) + f(S ∩ T) ≤ f(S) + f(T)`. |
| `Cardinality_Constraint V f k` | Extends `Submodular_Func` with a natural budget `k ≤ card V`. |
| `Greedy_Setup V f k argmax_gain` | Extends `Cardinality_Constraint`. For any `S` and finite nonempty `A`, the selector returns a member of `A` with gain at least that of every `y ∈ A`. |
| `Greedy_Step_Oracle V f k select` | The published step interface uses the assumptions of `Greedy_Setup` with `argmax_gain = select`. |

The theory defines `gain(S,x) = f(S ∪ {x}) − f(S)`, `feasible(S) ⟷ S ⊆ V ∧ card S ≤ k`, and `OPT_k = f(OPT_set)` for a maximizing feasible set. Let `Gᵢ = greedy_set i` and `Lᵢ = lazy_set i`. Index `0` is the empty set and index `i` is the state after `i` steps. The lazy state caches an upper bound on each remaining element's current marginal gain.

## Foundations and optimum

| Qualified theorem | Additional assumptions | Conclusion | Typical use | AFP source |
| --- | --- | --- | --- | --- |
| `Submodular_Base.Submodular_Func.f_nonneg` | S ⊆ V. | f(S) ≥ 0. | Use when a bound needs a nonnegative objective. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Submodular_Base.html) |
| `Submodular_Base.Submodular_Func.gain_nonneg` | S ⊆ V and x ∈ V − S. | gain(S,x) ≥ 0. | Show that a feasible insertion cannot reduce the objective. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Submodular_Base.html) |
| `Submodular_Base.Submodular_Func.gain_decreasing` | S ⊆ T ⊆ V and x ∈ V − T. | gain(T,x) ≤ gain(S,x). | Reuse an earlier gain as an upper bound after enlarging the selected set. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Submodular_Base.html) |
| `Submodular_Base.Cardinality_Constraint.exists_opt_set` | None. | There exists X ⊆ V with card X ≤ k and f(X) = OPT_k. | Choose an optimal feasible witness for comparison. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Submodular_Base.html) |
| `Submodular_Base.Cardinality_Constraint.OPT_k_upper_bound` | S is feasible, meaning S ⊆ V and card S ≤ k. | f(S) ≤ OPT_k. | Bound any feasible solution by the optimum. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Submodular_Base.html) |

## Classical construction and feasibility

| Qualified theorem | Additional assumptions | Conclusion | Typical use | AFP source |
| --- | --- | --- | --- | --- |
| `Greedy_Submodular_Construct.Submodular_Func.argmax_gain_some_mem` | A is finite and nonempty. | argmax_gain_some(S,A) ∈ A. | Discharge the selector membership obligation. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Construct.html) |
| `Greedy_Submodular_Construct.Submodular_Func.argmax_gain_some_max` | A is finite and nonempty, and y ∈ A. | gain(S,y) ≤ gain(S,argmax_gain_some(S,A)). | Discharge the selector maximality obligation for each candidate. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Construct.html) |
| `Greedy_Submodular_Construct.Greedy_Setup.greedy_subset_V` | None. | The greedy set Gᵢ is contained in V. | Maintain the ground-set invariant along the run. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Construct.html) |
| `Greedy_Submodular_Construct.Greedy_Setup.greedy_increment_nonempty` | The remainder V − Gᵢ is nonempty. | Gᵢ₊₁ inserts argmax_gain(Gᵢ,V − Gᵢ) into Gᵢ. | Unfold one step when a candidate remains. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Construct.html) |
| `Greedy_Submodular_Approx.Greedy_Setup.greedy_feasible` | i ≤ k. | Gᵢ ⊆ V and card Gᵢ ≤ k. | Compare the run at any step through k to a feasible optimum. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Approx.html) |

## Classical approximation

| Qualified theorem | Additional assumptions | Conclusion | Typical use | AFP source |
| --- | --- | --- | --- | --- |
| `Greedy_Submodular_Approx.Greedy_Setup.greedy_sequence_bound` | 0 < k. | After k steps, f(Gₖ) ≥ (1 − (1 − 1/real k)^k) · OPT_k. | Use the budget-dependent factor for a given k. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Approx.html) |
| `Greedy_Submodular_Approx.Greedy_Setup.greedy_approximation` | 0 < k. | After k steps, f(Gₖ) ≥ (1 − 1/exp(1)) · OPT_k. | Apply the uniform classical guarantee. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Approx.html) |

## Greedy step specification

| Qualified theorem | Additional assumptions | Conclusion | Typical use | AFP source |
| --- | --- | --- | --- | --- |
| `Greedy_Submodular_Approx.Greedy_Step_Oracle.greedy_step_oracle_approximation` | 0 < k. | The greedy set built with select after k steps has value at least (1 − 1/exp(1)) · OPT_k. | Transfer the guarantee to a selection procedure satisfying the interface. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Greedy_Submodular_Approx.html) |

## Lazy oracle, state invariant, and selection

| Qualified theorem | Additional assumptions | Conclusion | Typical use | AFP source |
| --- | --- | --- | --- | --- |
| `Lazy_Greedy_Oracle.Submodular_Func.lazy_argmax_gain_max` | A is finite and nonempty, and ub bounds every gain(S,y) for y ∈ A. | For all y ∈ A, gain(S,y) ≤ gain(S,lazy_argmax_gain(S,A,ub)). | Certify maximal true gain from a valid cache. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Oracle.html) |
| `Lazy_Greedy_Stateful.Cardinality_Constraint.lazy_state_ub_valid` | None. | The cache at state i bounds each marginal gain in the current remainder with respect to the selected set. | Discharge the cache premise for a step of the verified run. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful.html) |
| `Lazy_Greedy_Stateful_StepSpec.Cardinality_Constraint.lazy_choice_in_V_minus_S` | V − Lᵢ is nonempty. | lazy_choice(i) ∈ V − Lᵢ. | Show the next choice is a new ground-set element. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_StepSpec.html) |
| `Lazy_Greedy_Stateful_StepSpec.Cardinality_Constraint.lazy_choice_argmax_V_minus_S` | V − Lᵢ is nonempty. | For all y ∈ V − Lᵢ, gain(Lᵢ,y) ≤ gain(Lᵢ,lazy_choice(i)). | Use the concrete lazy choice in an approximation argument. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_StepSpec.html) |
| `Lazy_Greedy_Stateful_StepSpec.Cardinality_Constraint.lazy_set_Suc_insert_V_minus_S` | V − Lᵢ is nonempty. | Lᵢ₊₁ = insert(lazy_choice(i),Lᵢ). | Relate the selected element to the next selected set. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_StepSpec.html) |

## Stateful lazy feasibility and approximation

| Qualified theorem | Additional assumptions | Conclusion | Typical use | AFP source |
| --- | --- | --- | --- | --- |
| `Lazy_Greedy_Stateful_Approx.Cardinality_Constraint.lazy_set_feasible` | i ≤ k. | Lᵢ ⊆ V and card Lᵢ ≤ k. | Show that the lazy run respects the budget. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_Approx.html) |
| `Lazy_Greedy_Stateful_Approx.Cardinality_Constraint.gapL_geometric` | 0 < k and i ≤ k. | OPT_k − f(Lᵢ) ≤ (1 − 1/real k)^i · OPT_k. | Derive the finite-step value bound for the lazy run at i = k. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_Approx.html) |
| `Lazy_Greedy_Stateful_Approx.Cardinality_Constraint.lazy_stateful_approximation` | 0 < k. | After k steps, f(Lₖ) ≥ (1 − 1/exp(1)) · OPT_k. | Apply the uniform lazy guarantee directly to the stateful run. | [Theory](https://isa-afp.org/thys/Submodular_Greedy/Lazy_Greedy_Stateful_Approx.html) |

## Standalone repository differences

These names and statements describe the AFP archive. The historical GitHub `v1.0-afp` tag has the same theory files. The standalone `Submodular_Greedy_Experiments` session differs in the following ways. [Compared `main` revision](https://github.com/lyuf09/isabelle-submodular-greedy/tree/791dd95b65be96aae68efd3391f6d045a87a739b)

- AFP's `Submodular_Base.Submodular_Func.gain_decreasing` is stated in `Submodular_Base`. The standalone facts are `Greedy_Submodular_Approx.Greedy_Setup.gain_decreasing` and `Lazy_Greedy_Stateful.Cardinality_Constraint.gain_decreasing`.
- AFP defines `OPT_k` and proves `exists_opt_set` and `OPT_k_upper_bound` in `Submodular_Base.Cardinality_Constraint`. The standalone versions are in `Greedy_Submodular_Approx.Greedy_Setup` and use membership in `feasible_set_k` for feasibility.
- AFP provides `Greedy_Submodular_Approx.Greedy_Setup.greedy_feasible`. The standalone file's `Greedy_Setup.greedy_set_feasible` takes explicit subset and cardinality premises and concludes membership in `feasible_set_k`. The standalone `lazy_set_feasible` likewise concludes membership in `feasible_set_k`.
- The standalone versions of `greedy_sequence_bound`, `greedy_approximation`, `gapL_geometric`, and `lazy_stateful_approximation` expose `k ≤ card V` as an additional theorem premise. In AFP it is part of the locale.
- AFP's `Greedy_Step_Oracle` extends `Greedy_Setup` and has the indexed `greedy_step_oracle_approximation` corollary. The standalone locale derives a `Greedy_Setup` interpretation from its own selector assumptions.

## Machine-readable index

[`theorem-index.json`](theorem-index.json) uses schema version `1.0.0`. The `publication` and `source` objects identify the article and the archive checked. `publication_scope` applies to every theorem record. `categories` gives stable keys for grouping records, and `locales` gives the assumptions inherited by the corresponding theorem records. Each `qualified_name` uniquely identifies one fact. `assumptions` lists the extra premises as readable summaries, and `conclusion` and `typical_use` are explanatory text. `formal_proposition` is Isabelle's rendered full proposition, with locale premises and schematic variables, with presentation markup removed and whitespace normalized. `source_url` links to the defining theory in AFP's browsable edition.
