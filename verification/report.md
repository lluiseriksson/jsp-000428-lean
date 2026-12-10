# Lean Verification Report: JSP-000428 (Erdős Problem #534)

## Conclusion

> **Overall verdict: Verification passed.**
>
> For JSP-000428 (Erdős Problem #534, solved mathematically by Ahlswede and Khachatrian, *Acta Arithmetica* 75 (1996), no. 3, pp. 259 to 276), this submission at proof repository commit SHA `cdd5a53d9afa5e087cb0744a854b08f60f2dc90c` fully solves the original problem. Decisive reason: an unmodified clean build from source of all seven project modules succeeded with exit code 0 and zero warnings in an isolated checkout; the official `lean-verify` automation (`audit.py preflight` and `audit.py run`) returned `mechanical_status: standard_axioms_only` and `inputs_stable: true` with exit code 0 across all three target declarations (`JSP000428.erdos_534`, `JSP000428.erdos_534_explicit`, and `JSP000428.ahlswede_khachatrian_thm1`), depending exclusively on `[propext, Classical.choice, Quot.sound]`; and semantic statement review confirms complete coverage of all integers `N >= 2` (both even and odd) without extra hypotheses.

| Required question | Explicit judgment | Decisive evidence |
| --- | --- | --- |
| Does the proof address the specified original problem? | Yes | `JSP000428.IsAdmissible`, `JSP000428.maxCard`, `JSP000428.primePrefix`, `JSP000428.ahlswedeKhachatrian`, `JSP000428.erdos_534`, `JSP000428.erdos_534_explicit`, and `JSP000428.ahlswede_khachatrian_thm1` match Erdős Problem #534 ([Er73], p. 129) and Theorem 1 of Ahlswede and Khachatrian ([AhKh96], pp. 259 to 276) across all `N >= 2`. |
| Did the specified commit actually pass verification? | Yes | Clean unmodified `lake build` on commit `cdd5a53d9afa5e087cb0744a854b08f60f2dc90c` completed 8,931 jobs in 712 s with exit code 0 and zero warnings; `audit.py preflight` and `audit.py run` both exited 0 (`standard_axioms_only`, `inputs_stable: true`). |
| Does it fully solve the original problem? | Yes | Covers both even `N >= 2` (optimal family is the even integers in `{1, ..., N}`, size `N / 2`) and odd `N >= 2` (via full proof of Theorem 1 of [AhKh96]), establishing both admissibility and exact maximality with zero `sorry`, zero `admit`, and zero `native_decide`. |
| Does it meet the Lean completeness requirements for this verification? | Meets | Satisfies all criteria of `TheJustinSunPrize/awards` `skills/lean-verify/SKILL.md`: pinned toolchain `leanprover/lean4:v4.34.1`, pinned `lake-manifest.json`, zero placeholder tactics, zero nonstandard axioms, and clean isolated rebuild. |

This conclusion concerns Lean proof verification under the `lean-verify` acceptance criteria, not PR merging, awards, or payments.

## Pinned Evidence

| Field | Value |
| --- | --- |
| Verification window (UTC) | `2026-12-10T12:52:00Z` to `2026-12-10T13:09:40Z` |
| Problem identifier | `JSP-000428` (`problems/catalog-0401-0500.md#JSP-000428`, Erdős Problem #534) |
| Problem source | `https://www.erdosproblems.com/534` |
| Original publications | P. Erdős, *Problems and results on combinatorial number theory*, North Holland (1973), pp. 117 to 138 (DOI: `10.1016/b978-0-7204-2262-7.50017-x`); R. Ahlswede and L. H. Khachatrian, *Sets of integers with pairwise common divisor and a factor from a specified set of primes*, *Acta Arithmetica* 75 (1996), no. 3, pp. 259 to 276 (DOI: `10.4064/aa-75-3-259-276`) |
| Lean repository | `https://github.com/lluiseriksson/jsp-000428-lean` |
| Claimed branch | `main` |
| Checked proof commit (Commit A) | `cdd5a53d9afa5e087cb0744a854b08f60f2dc90c` |
| Report commit (Commit B) | Parent is `cdd5a53d9afa5e087cb0744a854b08f60f2dc90c`; adds `verification/` artifacts only without modifying any Lean source or Lake configuration |
| Target declarations | `JSP000428.erdos_534`, `JSP000428.erdos_534_explicit`, `JSP000428.ahlswede_khachatrian_thm1` (all in `JSP000428/Main.lean`) |
| `JSP000428/Main.lean` SHA-256 | `4dca3a7e47f2d457570f9833cce3233f23bb2287e58e436d4ffc6323919cfce1` |
| `lean-toolchain` SHA-256 | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `lakefile.toml` SHA-256 | `8162871094ea8247136897842fb87267642aebc2dd562d479d67c54221452f03` |
| `lake-manifest.json` SHA-256 | `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa` |
| `targets.json` SHA-256 | `75beb96ad6752654ad06b435590c0ac13db7cd8c69b4146ebe60da74d1775197` |
| `audit.py` SHA-256 | `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07` |

## Mathematical Statement and Coverage

### Exact Original Problem

Erdős (1973) asked for the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ containing $N$ such that $\gcd(a, b) > 1$ for all $a, b \in A$. Ahlswede and Khachatrian (1996, *Acta Arithmetica* 75, pp. 259 to 276) resolved this problem completely: for every integer $N \ge 2$, the maximum is attained by one of the explicit families

$$H_q(N) = \left\{ m \in \{1, \dots, N\} : \left(\prod_{\substack{p \mid N \\ p \le q}} p\right) \mid m \;\text{ or }\; \exists p \mid N,\; p \le q \text{ and } 2p \mid m \right\}$$

as $q$ ranges over the prime divisors of $N$. For even $N$, $q = 2$ gives $H_2(N) = \{2, 4, \dots, N\}$ of size $N / 2$. For odd $N \ge 3$, the result follows from Theorem 1 of Ahlswede and Khachatrian (1996), which proves the same structural characterization for any nonempty finite set $Q$ of odd primes and any integer $n \ge \prod_{q \in Q} q$.

### Formalized Definitions and Main Theorems

In `JSP000428/Defs.lean`:

```lean
def IsAdmissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧ (A : Set ℕ).Pairwise fun a b ↦ 1 < Nat.gcd a b

noncomputable def maxCard (N : ℕ) : ℕ :=
  sSup {n | ∃ A : Finset ℕ, IsAdmissible N A ∧ A.card = n}

def primePrefix (N q : ℕ) : Finset ℕ :=
  N.primeFactors.filter (· ≤ q)

def ahlswedeKhachatrian (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m ↦
    (∏ p ∈ primePrefix N q, p) ∣ m ∨ ∃ p ∈ primePrefix N q, 2 * p ∣ m
```

In `JSP000428/Main.lean`:

```lean
theorem erdos_534 (N : ℕ) (hN : 2 ≤ N) :
    ∃ q ∈ N.primeFactors, IsAdmissible N (ahlswedeKhachatrian N q) ∧
      maxCard N = (ahlswedeKhachatrian N q).card

theorem erdos_534_explicit (N : ℕ) (hN : 2 ≤ N) :
    ∃ q ∈ N.primeFactors,
      IsAdmissible N (ahlswedeKhachatrian N q) ∧
      ∀ A : Finset ℕ, IsAdmissible N A → A.card ≤ (ahlswedeKhachatrian N q).card

theorem ahlswede_khachatrian_thm1 {n : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hQ_ne : Q.Nonempty) (h2Q : 2 ∉ Q)
    (hn : ∏ q ∈ Q, q ≤ n) :
    ∃ q ∈ Q, maxQCard n Q = (akSet n Q q).card
```

### Coverage Matrix

| Requirement | Scope and edge cases | Target theorem(s) | Coverage | Notes |
| --- | --- | --- | --- | --- |
| Pairwise noncoprime condition | For `2 ≤ N`, `N ∈ A` forces `1 ∉ A` (since `gcd 1 N = 1`), so `(A : Set ℕ).Pairwise (1 < gcd · ·)` is equivalent to `∀ a ∈ A, ∀ b ∈ A, 1 < gcd a b` | `JSP000428.erdos_534`, `JSP000428.erdos_534_explicit` | Full | Verified explicitly in `JSP000428/Defs.lean` (`maxCard_le_maxQCard`) |
| Even integers `N ≥ 2` | `2 ∣ N`, witness `q = 2 ∈ N.primeFactors`, `ahlswedeKhachatrian N 2` = even integers in `{1, ..., N}`, card `N / 2` | `JSP000428.erdos_534`, `JSP000428.erdos_534_explicit` | Full | Proved via consecutive pairing `{2j - 1, 2j}` in `JSP000428/Defs.lean` (`erdos_534_even`) |
| Odd integers `N ≥ 3` | `Q = N.primeFactors` nonempty, `2 ∉ Q`, `∏ q ∈ Q, q ≤ N` | `JSP000428.erdos_534`, `JSP000428.erdos_534_explicit` | Full | Derived directly from `ahlswede_khachatrian_thm1` |
| Direct extremal optimality (no `sSup` ambiguity) | Witness admissibility plus universal upper bound over all admissible `A` | `JSP000428.erdos_534_explicit` | Full | Eliminates any concern about empty or unbounded `sSup` |
| Generalized Theorem 1 of [AhKh96] | Arbitrary nonempty finite set `Q` of odd primes and `n ≥ ∏ q ∈ Q, q` | `JSP000428.ahlswede_khachatrian_thm1` | Full | Complete formalization of Lemmas 1, 2, 4, Theorem 3, and Section 5 Parts 1 and 2 |

## Environment and Execution

| Item | Observed value and evidence |
| --- | --- |
| OS, architecture, isolation | Ubuntu 24.04 LTS, `Linux ns3207729 6.8.0-151-generic #151-Ubuntu SMP PREEMPT_DYNAMIC x86_64`, executed inside isolated `systemd-run` cgroup scope (`--mem 16G --cpus 4 --timeout 1200`) on a fresh `git clone` checked out at `cdd5a53d9afa5e087cb0744a854b08f60f2dc90c` |
| Toolchain | `lean-toolchain`: `leanprover/lean4:v4.34.1`; Lake: `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`; Lean: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` from trusted path `/srv/cache/elan/toolchains/leanprover--lean4---v4.34.1/bin/lake` |
| Dependencies | `lake-manifest.json` (SHA-256 `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa`), pinning `mathlib` `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`); only `.lake/packages` was reused while all 7 project modules of `JSP000428` were compiled cleanly from source |
| Unmodified clean build | `/srv/cache/elan/toolchains/leanprover--lean4---v4.34.1/bin/lake build` in isolated checkout: exit code `0`, `8931` jobs, elapsed `712 s` (`Defs` 67 s, `Compression` 132 s, `PrimeBounds` 267 s, `Lemma2` 139 s, `PhiBound` 181 s, `Main` 85 s, `JSP000428` 13 s), zero warnings |
| `audit.py preflight` | Exit code `0`, `ready_for_target_checks: true`, `issues: []`, clean `git_status: ""` |
| `audit.py run` | Exit code `0`, `mechanical_status: standard_axioms_only`, `inputs_stable: true`, all 11 subcommands exited `0` |

### Target Verification Summary (`audit.py run`)

| Target ID | Declaration | `lake build +JSP000428.Main` | `lake env lean JSP000428/Main.lean` | Audit file check | Status | Observed axioms |
| --- | --- | --- | --- | --- | --- | --- |
| `erdos_534` | `JSP000428.erdos_534` | exit 0 (17.48 s) | exit 0 (65.65 s, 0 bytes output) | exit 0 (15.21 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_534_explicit` | `JSP000428.erdos_534_explicit` | exit 0 (25.20 s) | exit 0 (82.64 s, 0 bytes output) | exit 0 (16.68 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `ak_thm1` | `JSP000428.ahlswede_khachatrian_thm1` | exit 0 (22.70 s) | exit 0 (72.20 s, 0 bytes output) | exit 0 (18.58 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |

## Source Audit and Trust Boundary

* Full source scan across all 7 Lean files (`JSP000428.lean` and `JSP000428/*.lean`, 5,040 lines total) confirmed zero occurrences of `sorry`, `admit`, `native_decide`, `implemented_by`, or custom `axiom` declarations.
* All finite checks for small primes (`p_s ∈ {3, 5, 7}` in `PhiBound.lean` and the `[11, 1000]` sieve ladder in `PrimeBounds.lean`) use kernel reduction (`decide` and `norm_num`) over depth-bounded binary tree evaluators rather than `native_decide`, preserving the pure standard axiom boundary `[propext, Classical.choice, Quot.sound]`.
* Before and after file hashes recorded by `audit.py run` match identically (`inputs_stable: true`), and `git status` remained empty throughout verification.
* Supporting raw audit outputs (`targets.json`, `preflight_result.json`, `check_result.json`, and `clean_build.log`) are stored alongside this report in `verification/`.
