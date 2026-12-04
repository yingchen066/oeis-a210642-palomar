# Unconditional Prime-Modulus Reduction and Composite Exclusion for OEIS A210642

Machine-checked Lean 4 formalization by Ying Chen (`@yingchen066`), prepared for the [Palomar Registry](https://palomar-registry.org/) (submission form: https://submit.palomar-registry.org/) and [google-deepmind/formal-conjectures Issue #8025](https://github.com/google-deepmind/formal-conjectures/issues/8025).

## Proved Theorems (`Challenge.lean` / `Solution.lean`)

- `OeisA210642.a_exceptions`: `a 4 = 4 ∧ a 6 = 9`
- `OeisA210642.le_a`: `∀ n : ℕ, n ≤ a n`
- `OeisA210642.a_eq_self_iff_prime`: `n ≠ 4 → (a n = n ↔ n.Prime)`
- `OeisA210642.composite_window_dvd_factorial_pred`: for `7 ≤ n`, every composite `m ∈ [2, 2n)` divides `(n - 1)!`, and if `¬ n.Prime` then `2n ∣ (n - 1)!`
- `OeisA210642.a_ne_two_mul`: `2 ≤ n → a n ≠ 2 * n`
- `OeisA210642.prime_and_lt_two_mul_iff_le_two_mul`: for `6 < n`, `((a n).Prime ∧ n ≤ a n ∧ a n < 2 * n) ↔ a n ≤ 2 * n`

## Verification & Submission

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submit a pinned 40-character commit SHA at https://submit.palomar-registry.org/ .

Licensed under the Apache License 2.0 (`LICENSE`).
