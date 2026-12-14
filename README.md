# Erdős Problem 708: the unrestricted factor-two bound

For any set A of n distinct integers at least 2, and any interval I of
max(A) consecutive positive integers, there is B ⊆ I with |B| ≤ 2n
whose product is divisible by the product of A. Thus g(n) ≤ 2n for
every n. The bound is for a set of **at most** 2n distinct sites; it
does not assert that 2n sites are always necessary or available.

**Earlier proof by Ali Romman.** On November 28, 2026, Ali Romman
[publicly posted a Lean proof](https://github.com/aliromman/math/blob/96b1fe6931e208eac114c9d70b424017af5d360d/conjectures/ErdosSuranyi708/Proof.lean#L25)
of the unrestricted bound g(n) ≤ 2n for every n. His theorem
`ErdosSuranyi708.pointwise_resolution` appeared in GitHub push 28662286847
at 22:00:34 UTC. [PR #120](https://github.com/aliromman/math/pull/120)
merged the following day. This repository's [proof](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/commit/6219cdae3c8231dd1f90c8592f893a3cda472f8e)
appeared on December 12, 2026. It uses a different argument based on
two-color Hall matchings and a signed sieve.

## Repository contents

- `Challenge.lean` contains the two exact statements. Its declaration
  holes are only the comparison targets.
- `Solution.lean` proves both statements with no holes. Its full proof
  is in `Erdos708/`. The main declarations are
  `Erdos708.Unrestricted.cover` and `Erdos708.Unrestricted.two_n`.
- `comparator.json` allows only `propext`, `Quot.sound`, and
  `Classical.choice`. The four definition bodies match Formal Conjectures
  [PR #8104](https://github.com/google-deepmind/formal-conjectures/pull/8104)
  at the revision listed in the Challenge. This is not an upstream
  merge or an endorsement.
- `paper/` contains the manuscript source, including the exact arithmetic
  interfaces and the distinction between finite checks and the unbounded
  induction.

## Reproduce

Install the Lean version pinned in `lean-toolchain`, and use the Mathlib
and dependency revisions in `lake-manifest.json`. In a clean checkout:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```

The standard Comparator check uses a sandbox. The intended warnings about
the two statement holes in Challenge are not Solution warnings.

## Credits and scope

John Tripodo directed this AI-assisted project. See `formalization.yaml`
and the manuscript for sources and disclosure. No journal peer review,
priority claim, or platform endorsement is claimed. Lean source is
Apache-2.0. The manuscript is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
