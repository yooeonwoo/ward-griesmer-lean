# Ward's conjecture on Griesmer codes

For a linear code of dimension *k* and minimum Hamming weight *d* over a field of order *q* = *p*ᶠ, the Griesmer bound is the sum of ⌈*d* / *q*ⁱ⌉ for 0 ≤ *i* < *k*. If the length attains this bound and *e* is the exponent of *p* in *d*, every codeword has weight divisible by *p* raised to max(0, *e* + 1 − *f*). The Lean statement uses natural-number subtraction in `d.factorization p + 1 - f`.

## Compared statements

| Declaration in `WardGriesmer` | Statement |
| --- | --- |
| `ward_conjecture` | The divisibility conclusion above, for every finite field, every positive dimension and every positive minimum distance. |
| `griesmer_bound` | Every linear code of positive dimension and positive minimum distance has length at least the Griesmer bound. |
| `shortening_divisibility_criterion` | If more than (*q* − 1)*p*ᵗ⁻¹ distinct projective shortenings are *p*ᵗ-divisible, the original code is *p*ᵗ-divisible. |
| `formal_polynomial_vanishing` | In the product of 1 + *L*ℓ(*X*)ᵠ⁻¹*Y* over the columns of a generator matrix, every coefficient of *Y*ʲ for 0 < *j* < *p*ᵗ is zero in the multivariate polynomial ring whenever the code is *p*ᵗ-divisible. |

The source uses a shared counter for lemmas and theorems. Its labels `prop:formal` and `thm:shortening` compile as Proposition 3.4 and Theorem 3.5, respectively. The challenge lists these same statements as Proposition 3.3 and Theorem 3.4.

## Definitions

| Name | Meaning |
| --- | --- |
| `hammingWeight` | Number of nonzero coordinates. |
| `griesmerBound` | Sum of exact integer ceilings. |
| `IsLinearCodeWithMinDist` | Finite rank, lower bound on all nonzero weights, and a nonzero word attaining that bound. |
| `IsGriesmerCode` | A code with these parameters whose length attains the bound. |
| `IsDivisibleCode` | Every codeword's weight is a multiple of the given integer. |
| `shortenedSubcode` | The kernel of a linear form on the code, embedded in the original ambient space. |
| `weightCoefficient` | The formal coefficient of the specified power of *Y* in the column product. |

## Proof architecture

1. **Griesmer bound.** Pick a minimum-weight message and a coordinate where it is nonzero. On the kernel of that coordinate, restrict to positions where the minimum word vanishes. Summing the weights of the translates along the minimum word gives the ceiling bound on every residual weight. Induction on dimension gives the result. [Griesmer.lean](WardGriesmer/Griesmer.lean)
2. **Endpoint geometry.** The bound applied to each shortened code limits its point multiplicity. For a fixed nonzero word, normalize each visible point to take the value one on that word. The resulting affine hyperplane has *q*ᵏ⁻¹ forms. Counting its endpoint contributions gives a new code of minimum weight at least η and proves the endpoint-count bound. Double counting all weights gives the constant-weight case. [Endpoints.lean](WardGriesmer/Endpoints.lean) · [Constant.lean](WardGriesmer/Constant.lean) · [Ward.lean](WardGriesmer/Ward.lean)
3. **Formal vanishing.** Over a finite-field vector space, count linear forms taking the value one at a message. The incidence counts isolate the product over the scalar multiples of each column. For an affine subspace of dimension *s* ≥ 1, the product of the linear factors agrees with one through all positive degrees below (*q* − 1)*q*ˢ⁻¹. Frobenius raises this precision at divisible weights. Coefficient comparison after the substitution *Y* = −*T*ᵠ⁻¹ gives the asserted identity. [Incidence.lean](WardGriesmer/Incidence.lean) · [Simplex.lean](WardGriesmer/Simplex.lean) · [Formal.lean](WardGriesmer/Formal.lean)
4. **Shortening and dimension induction.** A generic line turns the specified hyperplanes into distinct roots of a univariate polynomial. Its degree is at most (*q* − 1)*p*ᵃ for each base-*p* digit tested. The root bound forces these polynomials to vanish. The binomial coefficient identity recovers weight divisibility. Shortening at the endpoints now proves Ward's assertion in dimension *k* from dimension *k* − 1. [Coefficients.lean](WardGriesmer/Coefficients.lean) · [Shortening.lean](WardGriesmer/Shortening.lean) · [Ward.lean](WardGriesmer/Ward.lean)

**Ward’s Teichmüller criterion (Theorem 3.2).** The library also proves the valuation bound as divisibility in `WittVector p F`. On a prime-field coordinate grid, multiplying a coefficient by *p* permits an additional *p* − 1 powers of the coordinates. The binomial expansion preserves this condition under *p*th powers of weighted-degree-one functions. Lifting an affine form to successively higher precision and summing over the grid bounds each Teichmüller moment by the sum of the base-*p* digits of its exponents. Applying the incidence identity to these moments gives Ward’s bound. The digit quotient is proved integral. The interpolation normalization matters here. For the function *a* ↦ *T*(*a*) over the field of three elements, the coefficient of the first power is 1. Summing *T*(*a*)² over the two units gives 2 in the Witt ring, so recovering that coefficient requires division by 2. [LiftedDegree.lean](WardGriesmer/LiftedDegree.lean) · [Moments.lean](WardGriesmer/Moments.lean) · [WittCriterion.lean](WardGriesmer/WittCriterion.lean)

## Verification

The project pins Lean and Mathlib v4.35.0-rc2. The challenge contains the seven shared definitions and four theorems with intentional `sorry` placeholders. All four solution declarations are imported independently from the proof library. The comparator selects the four theorem names (`definition_names: []`), checks that all definitions reachable from those statements match between `Challenge` and `Solution`, and allows only `propext`, `Quot.sound`, and `Classical.choice`. The local commands, their output, and their exit statuses are recorded in [.lake/verification.txt](.lake/verification.txt).

## References

Haihua Deng and Weiye Zhang, *A proof of Ward's conjecture on Griesmer codes* (2026). The supplied LaTeX source and local Mathlib were the mathematical inputs for this implementation. [arXiv:2610.29275](https://arxiv.org/abs/2610.29275)
