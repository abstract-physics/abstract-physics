# Statements of: Simultaneous comparison for tensors

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| ATG.14.K01 | Known result | the height estimate: no simultaneous lowering of the cost at all places of a finite set | OpenAI (2026b), Lemma A.6 | NA |
| ATG.14.T01 | Theorem | the local envelope of the cited functional: subadditivity, bounds, limit, short decompositions | `envelope_limit` | L2: the existence of the limit of a subadditive sequence is formal; the subadditivity, the bounds and the short decompositions are by hand, from three properties of the cited functional |
| ATG.14.C01 | Conditional theorem | the weighted sum of the envelopes minus the geometric value is non-negative | ATG.14.K01; `exists_margin` | L2: the choice of the margin is formal; the grouping of a short decomposition, the contradiction with the cited estimate and the passage from the finite sets of places to all places are by hand |
| ATG.14.K02 | Known result | the envelope is the maximum of additive local functionals; the contribution of shared bits | OpenAI (2026b), Lemmas A.10, A.11 | NA |
| ATG.14.T02 | Theorem | common probability laws exist exactly when the inequality holds on all mixed products | `common_laws_iff`, `common_point_of_support`; program Q02 | L2: the criterion is formal for compact convex sets of vectors of expected values and real non-negative directions; that the laws give such sets, that the support function is the local maximum on the mixed product, and the passage from integer multiplicities to real directions are by hand |
| ATG.14.C02 | Conditional theorem | from the local bound and the global inequality: the finite losses are non-negative and bounded by the height at infinity | `finite_loss_bound`, `local_bound_at_integral_place`, `expected_local_bound`, `finite_loss_bound_all_places` | L3 |
| ATG.14.K03 | Known result | the adelic comparison for one number field, for all algebraic numbers and for every scale; the loss as a function of the scale | OpenAI (2026b), Theorem A.1; OpenAI (2026c), Theorem 1.3, Corollary 2.2; the slopes and losses of the two diagonal matrices by hand, from the formula of ATG.02.T05 | NA |
| ATG.14.T03 | Theorem | the rule of the scale keeps the law of block sums, for a width of first degree in the places | `soft_scale`, `block_sum_law_under_scale` | L3 |
