# Independent arithmetic replay

From the repository root:

```sh
sha256sum -c verification/SHA256SUMS
python3 verification/finite_replay.py paper/normalization.tex
```

This standard-library-only checker regenerates the prime and prime-power
lists and interval cells and verifies the floor, clock, profile, signed
sieve, and payment inequalities using integers and exact rational
arithmetic. Any decimal diagnostics are for display, not decisions.
It is an independent reconstruction from the written proof, not a
replacement for the Lean kernel replay.
