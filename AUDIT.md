# Verification and scope

## Mathematical review

- **Predicate and cost.** The input is a complete table of length D = 2ⁿ, with the integer cap fixed externally. A free choice of output wire allows no free sign. Constants and fanout are free. All ordered binary masks cost one. A graph rule must work on all words at once. Choosing rules at every node and inducting on levels rules out arbitrary truth annotations. Either Boolean mode alone gives a minimum by explicit enumeration. Unreachable vertices count and cannot help.
- **Lower endpoint.** From n ≤ 2s and n ≥ 10 one has s ≥ 5 and n+s+2 ≤ 4s. The factorial saving gives |Y| ≤ 4s(1024s)^s ≤ 2^((h+12)s). Sparsity uses 4(h+12) ≤ n⁴. Since n+3 ≤ 3s, enumeration adds at most 15s to sh. The collision proof absorbs log₂ 882 < 10 ≤ n. In the smaller interval use n+s+2 ≤ 2s, a 9s counting overhead and n+3 ≤ s. Neither proof uses monotonicity of minimum recognition size.
- **Uniformity and predecessor.** Doubling the earlier precision parameter and taking n at least twice the resulting threshold plus six suffices. For n ≥ 32, n⁵ ≤ 2ⁿ by induction from 32⁵ = 2²⁵. Thus n−1 lies in the interval eventually. The formal predecessor theorem centers the relative error at (n−1)log₂(n−1). The explicit additive estimate follows by applying errorWide. Changing the main term to n log₂ n costs O(log n) on paper.
- **Simulation.** A query uses two literals, two decomposable ANDs and an OR. Guesses and exits cost one vertex each. Sharing gives W_D ≤ 5 W_P. The DNNF lower bound and the program upper bound therefore suffice for both leading constants. The Lean proof handles each mode directly.
- **Adaptive cuts.** A large parent need not have a large true OR child for arbitrary languages. Here the fixed exterior, chosen support and at most one guard force acceptance. Sparsity gives the needed size. At AND the sibling remains true by disjointness. Repeated queries on inconsistent paths would invalidate the freshness argument. No polynomial-size conversion between node conventions is used.
- **Collision test.** A per-rectangle square-root estimate loses half the exponent. Choose exactly one class per source before counting. One correlated endpoint plus its role identifies the masked list for the other, even on the diagonal and with overlapping covers. At most 21 choices each give 882 ordered pairs globally. The image need only be accepted. This avoids assuming that hybrids stay in the code.
- **Separation and cost.** A difference needs 128 distinct rows, not rank 128. Distinctness suffices for the off-diagonal second moment. The two banks are independent because their raw bits are disjoint. The two-stage powering argument accounts for each exceptional field element and uses the bound 2b³ for multiplication in an arbitrary basis. All subset parities are charged even when unused. Rounding q first and leaving floor(s/h) spare gates protects the cap. The proof uses constant separation and quarter cuts only.
- **Leading term.** Padding distinct formal subterms before naming them justifies the factorial saving even for duplicate or unused gates. The lower estimate subtracts the entire log count of accepted words once. The finite error is at most (20d+36)s throughout the enlarged interval and (20d+31)s when s ≥ n+3 for h = ceil(log₂ s), d = ceil(log₂ h), n ≥ 10 and d ≥ 128 under the cap hypotheses. The very large cutoff is sufficient only. The same epsilon threshold works for all admissible caps and both modes.

## Scope

See the paper for the comparison with earlier results. The proof uses the full binary basis and the stated syntactic restrictions. We make no claim of priority or independent human review.

## Verification evidence

See [source hashes](reference/source-sha256.json), [named reports](reference/audit.json), [closure](reference/closure.stdout) and [guard records](reference/results.json). Lean 4.37.0-rc1 and external dependency builds remain trusted.
