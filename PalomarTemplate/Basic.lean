module

public import Mathlib

/-!
# Factorial Divisibility Lemmas for Composite Windows

This module provides self-contained arithmetic lemmas showing that:
- distinct positive integers `a < b ≤ N` have their product `a * b` dividing `N!`;
- no prime `p` divides `k!` for `k < p`;
- every composite integer `m > 4` divides `(m - 1)!`;
- for `n ≥ 7`, every composite integer `m` with `2 ≤ m < 2n` divides `(n - 1)!`;
- for composite `n ≥ 7`, the even boundary `2n` also divides `(n - 1)!`.
-/

@[expose] public section

namespace OeisA210642Proofs

/-- If `0 < a < b ≤ N`, then `a * b` divides `N!`. -/
theorem mul_dvd_factorial_of_lt {a b N : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ N) :
    a * b ∣ N.factorial := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [Nat.factorial_succ]
    by_cases hbn : b ≤ n
    · obtain ⟨c, hc⟩ := ih hbn
      refine ⟨(n + 1) * c, ?_⟩
      rw [hc, ← Nat.mul_assoc (n + 1) (a * b) c, Nat.mul_comm (n + 1) (a * b),
        Nat.mul_assoc (a * b) (n + 1) c]
    · have hb_eq : b = n + 1 := by omega
      subst hb_eq
      have ha_le : a ≤ n := by omega
      obtain ⟨c, hc⟩ := Nat.dvd_factorial ha ha_le
      refine ⟨c, ?_⟩
      rw [hc, ← Nat.mul_assoc, Nat.mul_comm (n + 1) a]

/-- A prime `p` never divides `k!` when `k < p`. -/
theorem not_dvd_factorial_of_lt_prime {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ¬ p ∣ k.factorial := by
  induction k with
  | zero =>
    rw [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · have hle : p ≤ m + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

/-- Every composite integer `m ≥ 2` factors as `m = d * q` with `2 ≤ d < m` and `2 ≤ q < m`. -/
theorem exists_nontrivial_factors_of_not_prime {m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ m.Prime) :
    ∃ d q, m = d * q ∧ 2 ≤ d ∧ d < m ∧ 2 ≤ q ∧ q < m := by
  obtain ⟨d, hd_dvd, hd2, hdm⟩ := Nat.exists_dvd_of_not_prime2 hm2 hnp
  obtain ⟨q, hmq⟩ := hd_dvd
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q'
    · rw [Nat.mul_zero] at hmq; omega
    · rw [Nat.mul_one] at hmq; omega
    · omega
  have hqm : q < m := by
    have hle : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
    omega
  exact ⟨d, q, hmq, hd2, hdm, hq2, hqm⟩

/-- Classical composite factorial lemma: every composite `m > 4` divides `(m - 1)!`. -/
theorem dvd_factorial_pred_of_composite {m : ℕ} (hm4 : 4 < m) (hnp : ¬ m.Prime) :
    m ∣ (m - 1).factorial := by
  obtain ⟨d, q, hmq, hd2, hdm, hq2, hqm⟩ :=
    exists_nontrivial_factors_of_not_prime (by omega) hnp
  by_cases hdq_lt : d < q
  · have h := mul_dvd_factorial_of_lt (by omega : 0 < d) hdq_lt (by omega : q ≤ m - 1)
    rw [← hmq] at h
    exact h
  · by_cases hqd_lt : q < d
    · have h := mul_dvd_factorial_of_lt (by omega : 0 < q) hqd_lt (by omega : d ≤ m - 1)
      rw [Nat.mul_comm q d, ← hmq] at h
      exact h
    · have hdq : d = q := by omega
      subst hdq
      by_cases hd2_eq : d = 2
      · subst hd2_eq; omega
      · have hd3 : 3 ≤ d := by omega
        have h3d : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
        have h2d_le : 2 * d ≤ m - 1 := by omega
        obtain ⟨c, hc⟩ := mul_dvd_factorial_of_lt (by omega : 0 < d) (by omega : d < 2 * d) h2d_le
        have hdd : d * d ∣ (m - 1).factorial := by
          refine ⟨2 * c, ?_⟩
          calc
            (m - 1).factorial = d * (2 * d) * c := hc
            _ = d * (d * 2) * c := by rw [Nat.mul_comm 2 d]
            _ = d * d * 2 * c := by rw [← Nat.mul_assoc d d 2]
            _ = d * d * (2 * c) := by rw [Nat.mul_assoc (d * d) 2 c]
        rw [← hmq] at hdd
        exact hdd

/-- For every `n ≥ 7`, every composite integer `m` with `2 ≤ m < 2n` divides `(n - 1)!`. -/
theorem dvd_factorial_pred_of_composite_lt_two_mul {n m : ℕ}
    (hn : 7 ≤ n) (hm2 : 2 ≤ m) (hmlt : m < 2 * n) (hnp : ¬ m.Prime) :
    m ∣ (n - 1).factorial := by
  by_cases hm_small : m ≤ n - 1
  · exact Nat.dvd_factorial (by omega) hm_small
  · obtain ⟨d, q, hmq, hd2, _, hq2, _⟩ := exists_nontrivial_factors_of_not_prime hm2 hnp
    have h2q : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
    have h2d : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq2
    rw [Nat.mul_comm q d] at h2d
    have hq_le : q ≤ n - 1 := by omega
    have hd_le : d ≤ n - 1 := by omega
    by_cases hdq_lt : d < q
    · have h := mul_dvd_factorial_of_lt (by omega : 0 < d) hdq_lt hq_le
      rw [hmq]
      exact h
    · by_cases hqd_lt : q < d
      · have h := mul_dvd_factorial_of_lt (by omega : 0 < q) hqd_lt hd_le
        rw [hmq, Nat.mul_comm d q]
        exact h
      · have hdq : d = q := by omega
        subst hdq
        by_cases hd2_eq : d = 2
        · subst hd2_eq; omega
        · have h2d_le : 2 * d ≤ n - 1 := by
            by_cases hd3_eq : d = 3
            · subst hd3_eq; omega
            · have hd4 : 4 ≤ d := by omega
              have h4d : 4 * d ≤ d * d := Nat.mul_le_mul_right d hd4
              omega
          obtain ⟨c, hc⟩ :=
            mul_dvd_factorial_of_lt (by omega : 0 < d) (by omega : d < 2 * d) h2d_le
          have hdd : d * d ∣ (n - 1).factorial := by
            refine ⟨2 * c, ?_⟩
            calc
              (n - 1).factorial = d * (2 * d) * c := hc
              _ = d * (d * 2) * c := by rw [Nat.mul_comm 2 d]
              _ = d * d * 2 * c := by rw [← Nat.mul_assoc d d 2]
              _ = d * d * (2 * c) := by rw [Nat.mul_assoc (d * d) 2 c]
          rw [hmq]
          exact hdd

/-- For every composite integer `n ≥ 7`, `2n` divides `(n - 1)!`. -/
theorem two_mul_dvd_factorial_pred_of_composite {n : ℕ} (hn : 7 ≤ n) (hnp : ¬ n.Prime) :
    2 * n ∣ (n - 1).factorial := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨r, hnr⟩ := h2
    by_cases hr4 : r = 4
    · have hn8 : n = 8 := by omega
      subst hn8
      exact ⟨315, by decide⟩
    · have hr5 : 4 < r := by omega
      have hr_le : r ≤ n - 1 := by omega
      have h := mul_dvd_factorial_of_lt (by omega : 0 < 4) hr5 hr_le
      have h2n : 2 * n = 4 * r := by omega
      rw [h2n]
      exact h
  · obtain ⟨d, q, hn_eq, hd2, _, hq2, _⟩ :=
      exists_nontrivial_factors_of_not_prime (by omega) hnp
    have hd_odd : d % 2 = 1 := by
      by_contra h_even
      have hd0 : d % 2 = 0 := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd0
      exact h2 ⟨k * q, by rw [hn_eq, hk, Nat.mul_assoc]⟩
    have hq_odd : q % 2 = 1 := by
      by_contra h_even
      have hq0 : q % 2 = 0 := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hq0
      exact h2 ⟨d * k, by rw [hn_eq, hk, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]⟩
    have hd3 : 3 ≤ d := by omega
    have hq3 : 3 ≤ q := by omega
    have h3d : d * 3 ≤ d * q := Nat.mul_le_mul_left d hq3
    rw [Nat.mul_comm d 3] at h3d
    have h3q : 3 * q ≤ d * q := Nat.mul_le_mul_right q hd3
    have h2d_le : 2 * d ≤ n - 1 := by omega
    have hq_le : q ≤ n - 1 := by omega
    by_cases hlt : 2 * d < q
    · obtain ⟨c, hc⟩ := mul_dvd_factorial_of_lt (by omega : 0 < 2 * d) hlt hq_le
      refine ⟨c, ?_⟩
      calc
        (n - 1).factorial = 2 * d * q * c := hc
        _ = 2 * (d * q) * c := by rw [Nat.mul_assoc 2 d q]
        _ = 2 * n * c := by rw [← hn_eq]
    · have hgt : q < 2 * d := by omega
      obtain ⟨c, hc⟩ := mul_dvd_factorial_of_lt (by omega : 0 < q) hgt h2d_le
      refine ⟨c, ?_⟩
      calc
        (n - 1).factorial = q * (2 * d) * c := hc
        _ = 2 * d * q * c := by rw [Nat.mul_comm q (2 * d)]
        _ = 2 * (d * q) * c := by rw [Nat.mul_assoc 2 d q]
        _ = 2 * n * c := by rw [← hn_eq]

end OeisA210642Proofs
- distinct positive integers `a < b ≤ N` have their product `a * b` dividing `N!`;
- no prime `p` divides `k!` for `k < p`;
- every composite integer `m > 4` divides `(m - 1)!`;
- for `n ≥ 7`, every composite integer `m` with `2 ≤ m < 2n` divides `(n - 1)!`;
- for composite `n ≥ 7`, the even boundary `2n` also divides `(n - 1)!`.
-/

@[expose] public section

namespace OeisA210642Proofs

/-- If `0 < a < b ≤ N`, then `a * b` divides `N!`. -/
theorem mul_dvd_factorial_of_lt {a b N : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ N) :
    a * b ∣ N.factorial := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [Nat.factorial_succ]
    by_cases hbn : b ≤ n
    · obtain ⟨c, hc⟩ := ih hbn
      refine ⟨(n + 1) * c, ?_⟩
      rw [hc, ← Nat.mul_assoc (n + 1) (a * b) c, Nat.mul_comm (n + 1) (a * b),
        Nat.mul_assoc (a * b) (n + 1) c]
    · have hb_eq : b = n + 1 := by omega
      subst hb_eq
      have ha_le : a ≤ n := by omega
      obtain ⟨c, hc⟩ := Nat.dvd_factorial ha ha_le
      refine ⟨c, ?_⟩
      rw [hc, ← Nat.mul_assoc, Nat.mul_comm (n + 1) a]

/-- A prime `p` never divides `k!` when `k < p`. -/
theorem not_dvd_factorial_of_lt_prime {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ¬ p ∣ k.factorial := by
  induction k with
  | zero =>
    rw [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · have hle : p ≤ m + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

/-- Every composite integer `m ≥ 2` factors as `m = d * q` with `2 ≤ d < m` and `2 ≤ q < m`. -/
theorem exists_nontrivial_factors_of_not_prime {m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ m.Prime) :
    ∃ d q, m = d * q ∧ 2 ≤ d ∧ d < m ∧ 2 ≤ q ∧ q < m := by
  obtain ⟨d, hd_dvd, hd2, hdm⟩ := Nat.exists_dvd_of_not_prime2 hm2 hnp
  obtain ⟨q, hmq⟩ := hd_dvd
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q'
    · rw [Nat.mul_zero] at hmq; omega
    · rw [Nat.mul_one] at hmq; omega
    · omega
  have hqm : q < m := by
    have hle : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
    omega
  exact ⟨d, q, hmq, hd2, hdm, hq2, hqm⟩

/-- Classical composite factorial lemma: every composite `m > 4` divides `(m - 1)!`. -/
theorem dvd_factorial_pred_of_composite {m : ℕ} (hm4 : 4 < m) (hnp : ¬ m.Prime) :
    m ∣ (m - 1).factorial := by
  obtain ⟨d, q, hmq, hd2, hdm, hq2, hqm⟩ :=
    exists_nontrivial_factors_of_not_prime (by omega) hnp
  by_cases hdq_lt : d < q
  · have h := mul_dvd_factorial_of_lt (by omega : 0 < d) hdq_lt (by omega : q ≤ m - 1)
    rwa [← hmq] at h
  · by_cases hqd_lt : q < d
    · have h := mul_dvd_factorial_of_lt (by omega : 0 < q) hqd_lt (by omega : d ≤ m - 1)
      rwa [Nat.mul_comm q d, ← hmq] at h
    · have hdq : d = q := by omega
      subst hdq
      by_cases hd2_eq : d = 2
      · subst hd2_eq; omega
      · have hd3 : 3 ≤ d := by omega
        have h3d : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
        have h2d_le : 2 * d ≤ m - 1 := by omega
        obtain ⟨c, hc⟩ := mul_dvd_factorial_of_lt (by omega : 0 < d) (by omega : d < 2 * d) h2d_le
        rw [hmq]
        refine ⟨2 * c, ?_⟩
        calc
          (m - 1).factorial = d * (2 * d) * c := hc
          _ = d * (d * 2) * c := by rw [Nat.mul_comm 2 d]
          _ = d * d * 2 * c := by rw [← Nat.mul_assoc d d 2]
          _ = d * d * (2 * c) := by rw [Nat.mul_assoc (d * d) 2 c]

/-- For every `n ≥ 7`, every composite integer `m` with `2 ≤ m < 2n` divides `(n - 1)!`. -/
theorem dvd_factorial_pred_of_composite_lt_two_mul {n m : ℕ}
    (hn : 7 ≤ n) (hm2 : 2 ≤ m) (hmlt : m < 2 * n) (hnp : ¬ m.Prime) :
    m ∣ (n - 1).factorial := by
  by_cases hm_small : m ≤ n - 1
  · exact Nat.dvd_factorial (by omega) hm_small
  · obtain ⟨d, q, hmq, hd2, _, hq2, _⟩ := exists_nontrivial_factors_of_not_prime hm2 hnp
    have h2q : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
    have h2d : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq2
    have hqd_comm : q * d = d * q := Nat.mul_comm q d
    have hq_le : q ≤ n - 1 := by omega
    have hd_le : d ≤ n - 1 := by omega
    by_cases hdq_lt : d < q
    · have h := mul_dvd_factorial_of_lt (by omega : 0 < d) hdq_lt hq_le
      rwa [← hmq] at h
    · by_cases hqd_lt : q < d
      · have h := mul_dvd_factorial_of_lt (by omega : 0 < q) hqd_lt hd_le
        rwa [Nat.mul_comm q d, ← hmq] at h
      · have hdq : d = q := by omega
        subst hdq
        by_cases hd2_eq : d = 2
        · subst hd2_eq; omega
        · have h2d_le : 2 * d ≤ n - 1 := by
            by_cases hd3_eq : d = 3
            · subst hd3_eq; omega
            · have hd4 : 4 ≤ d := by omega
              have h4d : 4 * d ≤ d * d := Nat.mul_le_mul_right d hd4
              omega
          obtain ⟨c, hc⟩ :=
            mul_dvd_factorial_of_lt (by omega : 0 < d) (by omega : d < 2 * d) h2d_le
          rw [hmq]
          refine ⟨2 * c, ?_⟩
          calc
            (n - 1).factorial = d * (2 * d) * c := hc
            _ = d * (d * 2) * c := by rw [Nat.mul_comm 2 d]
            _ = d * d * 2 * c := by rw [← Nat.mul_assoc d d 2]
            _ = d * d * (2 * c) := by rw [Nat.mul_assoc (d * d) 2 c]

/-- For every composite integer `n ≥ 7`, `2n` divides `(n - 1)!`. -/
theorem two_mul_dvd_factorial_pred_of_composite {n : ℕ} (hn : 7 ≤ n) (hnp : ¬ n.Prime) :
    2 * n ∣ (n - 1).factorial := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨r, hnr⟩ := h2
    by_cases hr4 : r = 4
    · have hn8 : n = 8 := by omega
      subst hn8
      exact ⟨315, rfl⟩
    · have hr5 : 4 < r := by omega
      have hr_le : r ≤ n - 1 := by omega
      have h := mul_dvd_factorial_of_lt (by omega : 0 < 4) hr5 hr_le
      have h2n : 2 * n = 4 * r := by omega
      rwa [h2n]
  · obtain ⟨d, q, hn_eq, hd2, _, hq2, _⟩ :=
      exists_nontrivial_factors_of_not_prime (by omega) hnp
    have hd_odd : d % 2 = 1 := by
      by_contra h_even
      have hd0 : d % 2 = 0 := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd0
      exact h2 ⟨k * q, by rw [hn_eq, hk, Nat.mul_assoc]⟩
    have hq_odd : q % 2 = 1 := by
      by_contra h_even
      have hq0 : q % 2 = 0 := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hq0
      exact h2 ⟨d * k, by rw [hn_eq, hk, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]⟩
    have hd3 : 3 ≤ d := by omega
    have hq3 : 3 ≤ q := by omega
    have h3d : d * 3 ≤ d * q := Nat.mul_le_mul_left d hq3
    have h3q : 3 * q ≤ d * q := Nat.mul_le_mul_right q hd3
    have h2d_le : 2 * d ≤ n - 1 := by omega
    have hq_le : q ≤ n - 1 := by omega
    have hneq : 2 * d ≠ q := by omega
    by_cases hlt : 2 * d < q
    · obtain ⟨c, hc⟩ := mul_dvd_factorial_of_lt (by omega : 0 < 2 * d) hlt hq_le
      rw [Nat.mul_assoc 2 d q, ← hn_eq] at hc
      exact ⟨c, hc⟩
    · have hgt : q < 2 * d := by omega
      obtain ⟨c, hc⟩ := mul_dvd_factorial_of_lt (by omega : 0 < q) hgt h2d_le
      rw [Nat.mul_comm q (2 * d), Nat.mul_assoc 2 d q, ← hn_eq] at hc
      exact ⟨c, hc⟩

end OeisA210642Proofs
