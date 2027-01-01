theory Maximum_Coverage_Client
  imports
    "Submodular_Greedy.Greedy_Submodular_Approx"
    "Submodular_Greedy.Lazy_Greedy_Stateful_Approx"
begin

text \<open>
  Choose at most two service plans to reach as many households as possible.
  The Broad plan reaches four households. East and West each reach three
  households and together reach all six.
\<close>

datatype plan = Broad | East | West

definition ground :: "plan set" where
  "ground = {Broad, East, West}"

fun service_area :: "plan \<Rightarrow> nat set" where
  "service_area Broad = {1, 2, 3, 4}"
| "service_area East = {1, 2, 5}"
| "service_area West = {3, 4, 6}"

definition households :: "nat set" where
  "households = {1, 2, 3, 4, 5, 6}"

definition served :: "plan set \<Rightarrow> nat set" where
  "served S = (\<Union>p\<in>S. service_area p)"

definition coverage :: "plan set \<Rightarrow> real" where
  "coverage S = real (card (served S))"

lemma served_subset_households: "served S \<subseteq> households"
proof -
  have "service_area p \<subseteq> households" for p
    by (cases p) (auto simp: households_def)
  then show ?thesis unfolding served_def by blast
qed

abbreviation reaches :: "plan set \<Rightarrow> nat \<Rightarrow> real" where
  "reaches S h \<equiv> if h \<in> served S then 1 else 0"

lemma coverage_sum: "coverage S = (\<Sum>h\<in>households. reaches S h)"
proof -
  have "finite households" by (simp add: households_def)
  moreover have "households \<inter> served S = served S"
    using served_subset_households by blast
  ultimately show ?thesis
    by (simp add: coverage_def sum.If_cases)
qed

interpretation Coverage: Cardinality_Constraint ground coverage 2
proof unfold_locales
  show "finite ground" by (simp add: ground_def)
  show "coverage {} = 0" by (simp add: coverage_def served_def)
  show "2 \<le> card ground" by (simp add: ground_def)
next
  fix S T
  assume "S \<subseteq> T" and "T \<subseteq> ground"
  then have "served S \<subseteq> served T"
    unfolding served_def by blast
  moreover have "finite (served T)"
    using served_subset_households by (rule finite_subset) (simp add: households_def)
  ultimately show "coverage S \<le> coverage T"
    unfolding coverage_def by (simp add: card_mono)
next
  fix S T
  assume "S \<subseteq> ground" and "T \<subseteq> ground"
  have pointwise:
    "reaches (S \<union> T) h + reaches (S \<inter> T) h \<le> reaches S h + reaches T h" for h
    by (auto simp: served_def split: if_splits)
  show "coverage (S \<union> T) + coverage (S \<inter> T) \<le> coverage S + coverage T"
    unfolding coverage_sum sum.distrib[symmetric]
    by (rule sum_mono) (rule pointwise)
qed

interpretation Classical: Greedy_Setup ground coverage 2 Coverage.argmax_gain_some
proof
  fix S :: "plan set" and A :: "plan set"
  assume fin: "finite A" and nonempty: "A \<noteq> {}"
  show "Coverage.argmax_gain_some S A \<in> A"
    by (rule Coverage.argmax_gain_some_mem[OF fin nonempty])
  show "\<forall>y\<in>A. Coverage.gain S y \<le> Coverage.gain S (Coverage.argmax_gain_some S A)"
    using Coverage.argmax_gain_some_max[OF fin nonempty] by blast
qed

lemma positive_budget: "0 < (2::nat)" by simp

theorem coverage_greedy_feasible: "Coverage.feasible (Classical.greedy_set 2)"
  by (rule Classical.greedy_feasible) simp

theorem coverage_greedy_finite_step:
  "(3 / 4) * Coverage.OPT_k \<le> coverage (Classical.greedy_set 2)"
  using Classical.greedy_sequence_bound[OF positive_budget]
  by (simp add: power2_eq_square)

theorem coverage_greedy_ratio:
  "(1 - 1 / exp 1) * Coverage.OPT_k \<le> coverage (Classical.greedy_set 2)"
  by (rule Classical.greedy_approximation[OF positive_budget])

theorem coverage_lazy_ratio:
  "(1 - 1 / exp 1) * Coverage.OPT_k \<le> coverage (Coverage.lazy_set 2)"
  by (rule Coverage.lazy_stateful_approximation[OF positive_budget])

end
