# Statements of: The two-error estimate

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| ATG.15.K01 | Known result | the inequality (D) for a product of shared labels with a norm error and a divisibility error | OpenAI (2026a), Lemmas 7.1, 8.2, Theorem 8.1 | NA |
| ATG.15.T01 | Theorem | the entropy over the main fraction does not decrease in the two error fractions | `entropy_ratio_deriv`, `entropy_ratio_deriv_nonneg`, `entropy_ratio_monotone`, `margin_for_D`, `entropyBits_eq`, `margin_for_D_base_two` | L3 |
| ATG.15.C01 | Conditional theorem | from (D) and the bounds of the two correction terms: the two-error estimate | `two_error_from_D`, `entropy_le_log_card` | L2: the inequality is formal from (D), the two bounds and the bound of the entropy; the two bounds are those of the cited work |
| ATG.15.C02 | Conditional theorem | for powers with both error fractions tending to zero the value per copy is not lowered (a corollary of OpenAI (2026a)) | `asymptotic_lower_bound`, `additive_on_powers` | L2: the limit is formal from the estimate, and so is the value of a power for any value that adds on products; that $\mathcal P$ and $\log_2D$ add on the powers of $Y$ and the last sentence on sums of products of wires, by ATG.12.T04, are by hand |
