# JSP-000428 (Erdős Problem #534): Lean 4 Formalization

Complete, independent Lean 4 and Mathlib formalization of **Erdős Problem #534** (**JSP-000428** in The Justin Sun Prize catalog), originally resolved mathematically by Rudolf Ahlswede and Levon H. Khachatrian (1996).

## Mathematical Problem

Given an integer $N \ge 2$, what is the largest cardinality of a subset $A \subseteq \{1, \dots, N\}$ containing $N$ such that $\gcd(a, b) > 1$ for all $a, b \in A$?

Ahlswede and Khachatrian (1996) proved that the maximum is always achieved by one of the explicit families
$$H_q(N) = \left\{ m \in \{1, \dots, N\} : \left(\prod_{\substack{p \mid N \\ p \le q}} p\right) \mid m \;\text{ or }\; \exists p \mid N,\; p \le q \text{ and } 2p \mid m \right\}$$
for some prime divisor $q \mid N$ (with $H_2(N)$ being the even integers in $\{1, \dots, N\}$ when $N$ is even). More generally, Theorem 1 of Ahlswede and Khachatrian (1996) determines the maximum cardinality of a pairwise noncoprime subset of $\{1, \dots, n\}$ whose elements each have a prime factor from a prescribed nonempty set $Q$ of odd primes with $\prod_{q \in Q} q \le n$.

## References

* P. Erdős, *Problems and results on combinatorial number theory*, in A Survey of Combinatorial Theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo., 1971), North Holland, 1973, pp. 117 to 138. DOI: [10.1016/b978-0-7204-2262-7.50017-x](https://doi.org/10.1016/b978-0-7204-2262-7.50017-x)
* R. Ahlswede and L. H. Khachatrian, *Sets of integers with pairwise common divisor and a factor from a specified set of primes*, Acta Arithmetica 75 (1996), no. 3, pp. 259 to 276. DOI: [10.4064/aa-75-3-259-276](https://doi.org/10.4064/aa-75-3-259-276)

## Main Declarations

All main theorems are proved with zero `sorry`, zero `admit`, zero `native_decide`, and depend exclusively on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

* `JSP000428.erdos_534` in `JSP000428/Main.lean`: for all `N : ℕ` with `2 ≤ N`, there exists `q ∈ N.primeFactors` such that `IsAdmissible N (ahlswedeKhachatrian N q)` and `maxCard N = (ahlswedeKhachatrian N q).card`.
* `JSP000428.erdos_534_explicit` in `JSP000428/Main.lean`: equivalent formulation without `sSup`, stating `∀ A : Finset ℕ, IsAdmissible N A → A.card ≤ (ahlswedeKhachatrian N q).card`.
* `JSP000428.ahlswede_khachatrian_thm1` in `JSP000428/Main.lean`: Theorem 1 of Ahlswede and Khachatrian (1996) for an arbitrary nonempty finite set `Q` of odd primes with `∏ q ∈ Q, q ≤ n`.

## Module Architecture

* `JSP000428/Defs.lean`: canonical problem definitions (`IsAdmissible`, `maxCard`, `primePrefix`, `ahlswedeKhachatrian`), generalized Ahlswede and Khachatrian objects (`IsQAdmissible`, `maxQCard`, `IsQOptimal`, `multiples`, `primitive`, `rad`, `akSet`, `phiSet`), and the even case (`erdos_534_even`).
* `JSP000428/Compression.lean`: upset and radical closure of optimal families, left pushing (`swapPQ`, `leftPush`), preservation of admissibility and maximal prime bounds (Lemma 4), and existence of optimal left compressed families (Lemma 1).
* `JSP000428/PrimeBounds.lean`: elementary prime counting bounds `3 * π(x) ≤ π(p * x)` for `31 ≤ p ≤ x` and `2 * π(x) ≤ π(p * x)` for `11 ≤ p, x`, derived from Mathlib's Chebyshev bounds (`Chebyshev.pi_ge` and `Chebyshev.theta_le_log4_mul_x`) together with a finite four step ladder on `[11, 1000]`.
* `JSP000428/Lemma2.lean`: Ahlswede and Khachatrian Lemma 2, exact inclusion exclusion for `phiSet`, the sufficient condition (3.18), and Theorem 3 for all `p_s ≥ 11`.
* `JSP000428/PhiBound.lean`: periodic inclusion exclusion bounds for `p_s ∈ {3, 5, 7}` with `|T_2| ≤ 2`, completing Theorem 3 for all odd primes `p_s ≥ 3` (`theorem3_phiSet`) and the `T_2 = ∅` doubling corollary (`two_mul_phiSet_le_empty`).
* `JSP000428/Main.lean`: Section 5 Part 1 (`exists_optimal_maxPrimeOutside_le_two`), Section 5 Part 2 (`ahlswede_khachatrian_thm1`), and the main theorems `erdos_534` and `erdos_534_explicit`.
* `JSP000428.lean`: root import module.

## Reproduction

Toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.34.1`.
Dependencies pinned in `lake-manifest.json` (Mathlib `v4.34.1`).

```bash
lake exe cache get
lake build
```

Axiom audit:

```bash
lake env lean --stdin <<'EOF'
import JSP000428
#print axioms JSP000428.erdos_534
#print axioms JSP000428.erdos_534_explicit
#print axioms JSP000428.ahlswede_khachatrian_thm1
EOF
```

## Verification Report

See `verification/report.md` for the full independent `lean-verify` audit report, clean build logs, and `audit.py` outputs.

## License

MIT License. See `LICENSE`.
