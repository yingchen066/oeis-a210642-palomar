module

public import Mathlib

/-!
# Unconditional Prime-Modulus Reduction and Composite Exclusion for OEIS A210642

For `n ≥ 1`, OEIS sequence A210642 defines `a(n)` as the least integer `m > 1` such that
`k! ≡ n! (mod m)` holds for no integer `k` with `0 < k < n`. An open conjecture recorded on
OEIS A210642 and in `google-deepmind/formal-conjectures` (Issue #8025) asserts that for all
`n > 6`, `a(n)` is prime and `a(n) ≤ 2n` (with `a(4) = 4` and `a(6) = 9` as the only composite
values for `n ≥ 1`).

This statement module records six unconditional results proven in `Solution.lean`:
1. `a_exceptions`: Exact values `a(4) = 4` and `a(6) = 9` for the two composite exceptions.
2. `le_a`: Universal sharp lower bound `n ≤ a(n)` for every `n : ℕ`.
3. `a_eq_self_iff_prime`: Exact characterization `a(n) = n ↔ n.Prime` for all `n ≠ 4`.
4. `composite_window_dvd_factorial_pred`: Every composite `m ∈ [2, 2n)` divides `(n - 1)!`
   for `n ≥ 7`, and `2n` also divides `(n - 1)!` when `n ≥ 7` is composite.
5. `a_ne_two_mul`: Exclusion of the `2n` endpoint (`a(n) ≠ 2n`) for all `n ≥ 2`.
6. `prime_and_lt_two_mul_iff_le_two_mul`: Unconditional logical reduction showing that for all
   `n > 6`, `a(n) ≤ 2n` is equivalent to `a(n).Prime ∧ n ≤ a(n) ∧ a(n) < 2n`.
-/

@[expose] public section

namespace OeisA210642

/-- `a n` (OEIS A210642) is the least integer `m > 1` such that `k! ≡ n! (mod m)` holds for no
integer `k` with `0 < k < n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])}

/-- The two composite exceptional values `a(4) = 4` and `a(6) = 9` in OEIS A210642. -/
theorem a_exceptions : a 4 = 4 ∧ a 6 = 9 := by
  sorry

/-- Universal sharp lower bound: `n ≤ a(n)` holds for every natural number `n`. -/
theorem le_a (n : ℕ) : n ≤ a n := by
  sorry

/-- Exact diagonal characterization: for every `n ≠ 4`, `a(n) = n` if and only if `n` is prime. -/
theorem a_eq_self_iff_prime {n : ℕ} (hn : n ≠ 4) : a n = n ↔ n.Prime := by
  sorry

/-- Composite exclusion on `[2, 2n]`: for all `n ≥ 7`, every composite `m` with `2 ≤ m < 2n`
divides `(n - 1)!`, and for composite `n ≥ 7` the endpoint `2n` also divides `(n - 1)!`. -/
theorem composite_window_dvd_factorial_pred {n : ℕ} (hn : 7 ≤ n) :
    (∀ m, 2 ≤ m → m < 2 * n → ¬ m.Prime → m ∣ (n - 1).factorial) ∧
    (¬ n.Prime → 2 * n ∣ (n - 1).factorial) := by
  sorry

/-- Endpoint exclusion: `a(n) ≠ 2n` for every integer `n ≥ 2`. -/
theorem a_ne_two_mul {n : ℕ} (hn : 2 ≤ n) : a n ≠ 2 * n := by
  sorry

/-- Equivalent reduction of the OEIS A210642 conjecture: for every `n > 6`, the upper bound
`a(n) ≤ 2n` automatically forces `a(n)` to be prime and strictly less than `2n`. -/
theorem prime_and_lt_two_mul_iff_le_two_mul {n : ℕ} (hn : 6 < n) :
    ((a n).Prime ∧ n ≤ a n ∧ a n < 2 * n) ↔ a n ≤ 2 * n := by
  sorry

end OeisA210642
