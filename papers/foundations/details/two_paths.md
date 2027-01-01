# The two paths: acting before and after aggregation

**Original forms used.** The theory names two paths of derivation from its common forms. The analysis path starts from given abstract elements and studies their properties, relations, interactions, transformations and compositions. The statistics path starts from abstract wholes and their statistical or aggregation properties. Neither is tied to particular mathematical tools, and a collective interaction alone does not define the statistics path.

**Proven results taken from other chapters.** This chapter uses actions on wholes and their composition (I.03.T03); the theorem that exactly the affine actions descend along the weighted mean (I.03.P01); the comparison of a restriction with an average (I.10.T03); the criterion of reduction (I.16.T01, I.16.T03); and states, weights and the selection of weights (I.13.T05).

**Choices introduced in this chapter.** The comparisons are made in specified models, each named where it is used: wholes as weights on a set; finite partitions with weights; finite-dimensional states with a self-adjoint generator; the two-mode model of Paper III. Neither path is identified with, or prescribes, specific mathematical tools.

**Notation.** $\mathcal A$ is an aggregation; $T$ an action on members; $\bar T$ an action on aggregates. *Acting first* is $\mathcal A\circ T$; *aggregating first* is $\bar T\circ\mathcal A$.

## The two paths

**I.17.D01 (Definition).** The *Abstract Analysis Path* starts from given abstract elements or subelements and studies their intrinsic properties, direct relations, interactions, transformations and possible compositions. It requires no explicit operation of decomposition or composition and no collective statistical quantity as a foundation. The *Abstract Statistics Path* starts from abstract wholes and their statistical or aggregation properties, and studies how collective modes, statistical properties and laws arise through differentiation across scales, structural characteristics and types of aggregation. It does not require the internal structure of subelements to be given in advance, and it is not restricted to conventional probability, averaging or entropy. 

The paths classify ways of derivation; they do not classify physical disciplines, symbols or mathematical tools, and both principles belong to both paths. A theory need not be derived on both; where both reach a law, the two results may be compared. 

**The two are treated equally.** Neither is taken as the foundation of the other in any statement below. In particular a statistical law is not treated as an approximation to an analytic one, nor the reverse.

## When the order can be changed: exact cases

**I.17.T01 (Theorem; composition is inherited; formal).** *(Proof: this is I.03.T03.)* In the representation of wholes as weights on a set, an action on elements induces an action on wholes, and $(g\circ f)_*=g_*\circ f_*$ (I.03.T03). Acting on elements and then forming the whole equals forming the whole and then acting with the induced action. Here the order can always be changed, because the induced action is defined so that it can. *(Formal: `whole_action_comp`; the exchange of acting and forming the whole, `whole_of_acted_elements`.)*

**I.17.T02 (Theorem; the mean and a law; formal).** *(Proof: this is I.03.P01.)* The weighted mean commutes with a change of values applied to every member, for all positive weights, exactly when the change is affine (I.03.P01). For a law that is not affine the mean of the transformed members is not in general the transform of the mean. *(Formal, for real values and every finite family: `mean_commutes_iff_affine`, `weighted_mean_affine`, `weighted_mean_not_square`, `mean_commutes_all_families_iff_affine`; for a law on a convex set of the line, `mean_commutes_on_convex_iff_affine`.)*

**I.17.T03 (Theorem; aggregation along two paths is consistent; formal).** *(Proof: Appendix M.9.)*

1. *Tower property.* Aggregating weights along a map and then along a second map gives the same result as aggregating along the composite.
2. *Path consistency.* For positive weights, averaging first inside the cells of a partition and then over the cells, with the totals of the weights as weights, gives the average over the whole.

*(Formal: `tower_property`, `aggregation_path_consistent`.)*

Two successive aggregations thus agree with one direct aggregation. It does not follow that a *reading transported* through an aggregation is multiplicative: in general the transported product of two readings is not the product of the transported readings.

**I.17.T04 (Theorem; an average against a restriction; formal).** *(Proof: this is I.10.T03.)* For positive weights $\mu_i$ summing to one, the average of $G^2$ equals the square of the average of $G$, $\sum_i\mu_iG_i^2=(\sum_i\mu_iG_i)^2$, exactly when $G$ does not vary over the support (I.10.T03). Forming the square before averaging thus gives the square of the average exactly for data that are constant on the support. An average may be the value on *some* slice (I.10.X01); whether it is the value on the slice at the mean scale depends on the function of the scale, and in general it is not. *(Formal: `average_equals_restriction_iff`.)*

**I.17.T05 (Theorem; a scale action and an aggregation; formal).** *(Proof: this is I.16.T03.)* For a linear aggregation, an induced scale action on the aggregate exists exactly when the kernel of the aggregation is kept by every weight projection (I.16.T03). *(Formal, over an infinite field: `induced_scale_action_iff_projections`, from `kernel_invariant_iff_projections`, and for linear maps in any dimension `induced_action_on_readings_iff`; that the induced maps are linear and form a scale action, `induced_scale_action`; an infinite set of ratios, `kernel_invariant_on_infinite_ratios`; `no_quotient_action`, an example in which no induced action exists.)*

## The two paths compared in specified models

**I.17.C01 (Conditional theorem; in one shared model; formal).** *(Proof: Appendix M.9.)* In the two-mode model with energies $E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$ of the states with $n$ quanta in the first mode and $m$ in the second, with lowering and raising operators $a_j$, $a_j^\dagger$ of the two modes, $[a_j,a_k^\dagger]=\delta_{jk}$, prepared in the state without quanta, the correlation functions $C_j=\langle a_j(t)a_j^\dagger\rangle$ and $D=\langle a_1(t)a_2(t)a_2^\dagger a_1^\dagger\rangle$ computed by the direct route (ordered products of evolved operators) and by the route of spectral sums agree: $C_j=e^{-i\theta\epsilon_j}$ and $D=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, with $\theta=t/\hbar$. For a diagonal mixture with weights $p_{nm}$ both routes give the same series, summable for the two-point functions when the mean occupations are finite and for the function $D$ when $\sum p_{nm}(n+1)(m+1)$ is finite; finite mean occupations alone do not suffice for $D$ (weights proportional to $j^{-3}$ on $n=m=j$ have finite means and a series that is not absolutely summable; it diverges at $\theta=0$ and whenever $g\theta$ is a multiple of $\pi$).

*(Formal: `two_point_value`, `four_point_value`, `mixture_two_point`, `two_routes`, `mixture_summable`, `two_point_value₂`; the direct-route terms for the second mode and for $D$ in every occupation state, `mixture_two_point_second`, `mixture_four_point`; the summability for $D$, `mixture_four_point_summable`; the summability for the second mode, `mixture_two_point_second_summable`; the counterexample at $\theta=0$, `mixture_four_point_counterexample`; when $g\theta$ is a multiple of $\pi$, that its series is not absolutely summable, `mixture_four_point_diverges`, and that its partial sums have no limit, `mixture_four_point_partial_sums_diverge`; the route by spectral sums from any occupation state (`sectorsFrom`) and its agreement with the direct route, `mixture_term_two_routes`; that for a diagonal mixture both routes give the same series for $C_1$, $C_2$ and $D$, `mixture_correlations_two_routes`, the correlation in the mixture being by definition the sum of those in the occupation states with the weights $p_{nm}$, `mixtureValue`.)*

The agreement holds within one shared model: the preparation, the evolution and the order of the insertions are common inputs. It is not a comparison of two independent theories.

**I.17.X01 (Counterexample; what the marginals do not fix; formal).** The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ have the same single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ by $e^{-i\theta\epsilon_1}(e^{-ig\theta}-1)/2$, which vanishes exactly when $g\theta$ is a multiple of $2\pi$, in particular for $g=0$, where the modes do not interact. Statistical data of the parts do not determine the reading of the whole. *(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`.)*

**I.17.C02 (Conditional theorem; a statistical state against a time average; formal).** *(Proof: Appendix M.9.)* Let $H$ be a self-adjoint generator on a space of finite dimension, with spectral projections $P_E$, $\rho$ a state, $\bar\rho$ its average over time, that is, the limit as $T\to\infty$ of the mean of $e^{-itH}\rho\,e^{itH}$ over $0\le t\le T$, and $\sigma$ the state of largest entropy with the same weights $w_E=\mathrm{Tr}(\rho P_E)$ in the sectors.

1. For every function of the label, $\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)w_E$. This follows from the shared weights alone and does not test the statistical law.
2. $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for every preparation exactly when every compression $P_EAP_E$ is a multiple of $P_E$.

*(Formal: the limit of the mean square over long times of a finite sum of oscillations with distinct frequencies, `tendsto_mean_square`; for the matrices $\sum_EP_E\rho P_E$ and $\sum_E(w_E/d_E)P_E$, with $\sum_Ef(E)P_E$ in the place of $f(H)$, statement 1, `state_reads_functions`, `dephase_reads_functions`, `statState_reads_functions`, and the two directions of statement 2, `agree_on_scalar_compressions`, `scalar_compressions_of_agree`; the largest entropy of equal weights on one sector, `entropy_max_uniform`. That $\bar\rho$ is the first matrix, entry by entry with the evolution in its spectral form, `time_average_tendsto_dephase`, and in the norm of matrices with the exponentials of $H$, `time_average_tends_to_dephase`, `spectral_exponential`; that $f(H)=\sum_Ef(E)P_E$, `spectral_weights_read_functions`. That $\sigma$ is the second matrix: this matrix is positive, `statState_posSemidef`, no state with the weights $w_E$ has a larger entropy, `entropy_le_statState`, and no other has the same, `statState_unique_largest_entropy`. Statement 2 as one equivalence, `agree_iff_scalar_compressions`.)*

*What is shared and what is added.* The two sides share the sectors of the generator, the trace, the observables, and the weights of the preparation in the sectors. Only the analytic side uses the values of the label and the whole of $\rho$. Only the statistical side uses the principle of largest entropy, which is not derived from the two principles. Both the removal of phases between sectors, $\rho\mapsto\bar\rho$, and the map to the uniform state in each sector, $\rho\mapsto\sigma$, commute with the evolution; inside a repeated sector the first keeps the state and the second replaces it by the uniform one (for $H=0$ on two dimensions they give $\rho$ and $\tfrac12$). *(Formal: that both maps commute with the evolution, `dephase_statState_commute_with_evolution`; that they differ for $H=0$, for $\rho=\mathrm{diag}(1,0)$, `dephase_ne_statState_example`.)*

## What does not define the statistical path

A collective interaction, that is, a term of a generator that involves many members at once, belongs to an analytic derivation as much as any other term: it is an action with several inputs (I.07.D01). The statistical path is characterized by its starting point, wholes and their properties of aggregation, and not by the presence of such a term. Nor is it characterized by the use of weights: in the representation of I.03.X01 a mixing is itself a weighted combination of maps of elements, and a derivation that uses it can also start from elements.

## The equations of chapter 17, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $(g\circ f)_*=g_*\circ f_*$ | wholes as weights on a set |
| mean of $\varphi(x_i)$ equals $\varphi$ of the mean | for all positive weights exactly when $\varphi$ is affine |
| $\mathcal A_{32}\mathcal A_{21}=\mathcal A_{31}$ | aggregation of weights along composable maps |
| $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for all preparations | exactly when each compression $P_EAP_E$ is a multiple of $P_E$ |
| two routes to a correlation agree | one shared model: preparation, evolution, order of insertions |

## Conditions and open points of chapter 17

**Conditional results.** The two routes to the correlations agree in one shared model (I.17.C01). A time average agrees with the state of largest entropy on a stated class of readings (I.17.C02).

**Representability alone.** That a derivation uses weights, or a collective term, does not place it on one path. An assignment of a derivation to a path records its starting point.

**Missing steps.**
- A general specification of the two paths, with their inputs, the order of operations and the common readings, and a criterion that decides to which path a derivation belongs. *(Open question I.17.Q01.)*
- Wholes that are not weights on a set of elements are not treated.
- The conditions for changing the order are given in the cases above, not in general.
- No statistical law with content of its own is confirmed by the analytic route beyond the class of readings of I.17.C02.
