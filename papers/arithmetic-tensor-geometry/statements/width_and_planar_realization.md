# Statements of: Width, the plane and planar realization

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| ATG.13.D01 | Definition | the candidate weight from an invariant mean of directional widths | a definition; the consequences stated with it: `dirWidth_bounded`, `dirWidth_image`, `candidate_weight_consequences`; the two values on the triangle by hand and by program Q01 | NA |
| ATG.13.T01 | Theorem | in the plane the coefficient is $\pi/2$ and the weight is half the perimeter of the convex hull | `segment_width_integral`; program Q01 | L2: the integral that gives the weight of a segment is formal; the uniqueness of the invariant mean and the formula for a convex polygon are by hand |
| ATG.13.K01 | Known result | compatible spectral functionals on the plane with the value of shared labels | OpenAI (2026a), Theorems 1.1, 4.2, 5.8, Proposition 3.1 | NA |
| ATG.13.T02 | Theorem | distances are realized in the plane exactly when the array $B$ is positive semidefinite of rank at most two | `gram_of_points`, `distances_of_gram`, `planar_gram_iff`, `planar_realization_iff` | L3 |
| ATG.13.X01 | Example | three sites at mutual distance one are planar, four are not | `no_four_unit_points`, `independent_of_unit_gram`, `three_unit_points_gram`, `unit_distance_array_eigenvalues`, `unit_distance_array_posSemidef`, `three_unit_sites_planar`; program Q01 | L3 |
