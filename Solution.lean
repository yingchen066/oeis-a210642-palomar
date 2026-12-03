module

public import Mathlib
public import PalomarTemplate.Basic

/-!
# Complete Machine-Checked Proofs for OEIS A210642 (`Solution`)

This module proves every theorem declared in `Challenge.lean` without `sorry`, custom axioms,
or `native_decide`.
-/

@[expose] public section

namespace OeisA210642

/-- `a n` (OEIS A210642) is the least integer `m > 1` such that `k! ≡ n! (mod m)` holds for no
integer `k` with `0 < k < n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])}

private theorem factorial_lt_factorial {k n : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    k.factorial < n.factorial := by
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  have h2 : 2 * k.factorial ≤ (k + 1) * k.factorial :=
    Nat.mul_le_mul_right k.factorial (by omega : 2 ≤ k + 1)
  have hsucc : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hle : (k + 1).factorial ≤ n.factorial := Nat.factorial_le (by omega : k + 1 ≤ n)
  omega

private theorem validSet_nonempty (n : ℕ) :
    {m : ℕ | 1 < m ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])}.Nonempty := by
  refine ⟨n.factorial + 2, ?_, ?_⟩
  · have hpos : 0 < n.factorial := Nat.factorial_pos n
    omega
  · intro k hk0 hkn hmod
    have hlt : k.factorial < n.factorial := factorial_lt_factorial hk0 hkn
    have hkM : k.factorial < n.factorial + 2 := by omega
    have hnM : n.factorial < n.factorial + 2 := by omega
    have heq : k.factorial % (n.factorial + 2) = n.factorial % (n.factorial + 2) := hmod
    rw [Nat.mod_eq_of_lt hkM, Nat.mod_eq_of_lt hnM] at heq
    omega

private theorem a_eq_of_valid_of_forall_lt {n m : ℕ}
    (hm1 : 1 < m)
    (hvalid : ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m]))
    (hmin : ∀ d, 1 < d → d < m → ∃ k, 0 < k ∧ k < n ∧ k.factorial ≡ n.factorial [MOD d]) :
    a n = m := by
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨hm1, hvalid⟩
  · have hmem : a n ∈ {x : ℕ | 1 < x ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD x])} :=
      csInf_mem (validSet_nonempty n)
    by_contra hlt
    have hlt' : a n < m := Nat.lt_of_not_le hlt
    obtain ⟨k, hk0, hkn, hmod⟩ := hmin (a n) hmem.1 hlt'
    exact hmem.2 k hk0 hkn hmod

private theorem a_ne_of_dvd_factorial_pred {n m : ℕ}
    (hn2 : 2 ≤ n) (hdvd : m ∣ (n - 1).factorial) : a n ≠ m := by
  have hmem : a n ∈ {x : ℕ | 1 < x ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD x])} :=
    csInf_mem (validSet_nonempty n)
  intro heq
  rw [heq] at hmem
  have hdn : m ∣ n.factorial :=
    Nat.dvd_trans hdvd (Nat.factorial_dvd_factorial (by omega : n - 1 ≤ n))
  have hmod : (n - 1).factorial ≡ n.factorial [MOD m] := by
    change (n - 1).factorial % m = n.factorial % m
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_zero_of_dvd hdn]
  exact hmem.2 (n - 1) (by omega) (by omega) hmod

/-- The two composite exceptional values `a(4) = 4` and `a(6) = 9` in OEIS A210642. -/
theorem a_exceptions : a 4 = 4 ∧ a 6 = 9 := by
  constructor
  · apply a_eq_of_valid_of_forall_lt (by decide)
    · intro k hk0 hk4
      rcases k with _ | _ | _ | _ | k
      · omega
      · decide
      · decide
      · decide
      · omega
    · intro d hd1 hd4
      rcases d with _ | _ | _ | _ | d
      · omega
      · omega
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · omega
  · apply a_eq_of_valid_of_forall_lt (by decide)
    · intro k hk0 hk6
      rcases k with _ | _ | _ | _ | _ | _ | k
      · omega
      · decide
      · decide
      · decide
      · decide
      · decide
      · omega
    · intro d hd1 hd9
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d
      · omega
      · omega
      · exact ⟨5, by decide, by decide, by decide⟩
      · exact ⟨5, by decide, by decide, by decide⟩
      · exact ⟨5, by decide, by decide, by decide⟩
      · exact ⟨5, by decide, by decide, by decide⟩
      · exact ⟨5, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨5, by decide, by decide, by decide⟩
      · omega

/-- Universal sharp lower bound: `n ≤ a(n)` holds for every natural number `n`. -/
theorem le_a (n : ℕ) : n ≤ a n := by
  have hmem : a n ∈ {x : ℕ | 1 < x ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD x])} :=
    csInf_mem (validSet_nonempty n)
  have ha1 : 1 < a n := hmem.1
  by_cases hn2 : 2 ≤ n
  · by_contra hlt
    have han_le : a n ≤ n - 1 := by omega
    have hdvd : a n ∣ (n - 1).factorial := Nat.dvd_factorial (by omega) han_le
    exact a_ne_of_dvd_factorial_pred hn2 hdvd rfl
  · omega

private theorem a_eq_self_of_prime {p : ℕ} (hp : p.Prime) : a p = p := by
  apply le_antisymm
  · refine csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨hp.one_lt, ?_⟩
    intro k hk0 hkp hmod
    have hmod' : k.factorial % p = p.factorial % p := hmod
    have hdiv_p : p ∣ p.factorial := Nat.dvd_factorial hp.pos (Nat.le_refl p)
    rw [Nat.mod_eq_zero_of_dvd hdiv_p] at hmod'
    exact OeisA210642Proofs.not_dvd_factorial_of_lt_prime hp hkp (Nat.dvd_of_mod_eq_zero hmod')
  · exact le_a p

/-- Exact diagonal characterization: for every `n ≠ 4`, `a(n) = n` if and only if `n` is prime. -/
theorem a_eq_self_iff_prime {n : ℕ} (hn : n ≠ 4) : a n = n ↔ n.Prime := by
  constructor
  · intro ha
    have hmem : a n ∈ {x : ℕ | 1 < x ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD x])} :=
      csInf_mem (validSet_nonempty n)
    have hn1 : 1 < n := by rw [← ha]; exact hmem.1
    by_contra hnp
    by_cases hn2 : n = 2
    · subst hn2; exact hnp (by decide)
    by_cases hn3 : n = 3
    · subst hn3; exact hnp (by decide)
    have hn4 : 4 < n := by omega
    have hdvd : n ∣ (n - 1).factorial :=
      OeisA210642Proofs.dvd_factorial_pred_of_composite hn4 hnp
    exact a_ne_of_dvd_factorial_pred (by omega) hdvd ha
  · exact a_eq_self_of_prime

/-- Composite exclusion on `[2, 2n]`: for all `n ≥ 7`, every composite `m` with `2 ≤ m < 2n`
divides `(n - 1)!`, and for composite `n ≥ 7` the endpoint `2n` also divides `(n - 1)!`. -/
theorem composite_window_dvd_factorial_pred {n : ℕ} (hn : 7 ≤ n) :
    (∀ m, 2 ≤ m → m < 2 * n → ¬ m.Prime → m ∣ (n - 1).factorial) ∧
    (¬ n.Prime → 2 * n ∣ (n - 1).factorial) :=
  ⟨fun _ hm2 hmlt hmp =>
      OeisA210642Proofs.dvd_factorial_pred_of_composite_lt_two_mul hn hm2 hmlt hmp,
   fun hnp => OeisA210642Proofs.two_mul_dvd_factorial_pred_of_composite hn hnp⟩

/-- Endpoint exclusion: `a(n) ≠ 2n` for every integer `n ≥ 2`. -/
theorem a_ne_two_mul {n : ℕ} (hn : 2 ≤ n) : a n ≠ 2 * n := by
  by_cases hn7 : 7 ≤ n
  · by_cases hnp : n.Prime
    · have ha : a n = n := a_eq_self_of_prime hnp
      omega
    · exact a_ne_of_dvd_factorial_pred hn
        (OeisA210642Proofs.two_mul_dvd_factorial_pred_of_composite hn7 hnp)
  · by_cases hn2 : n = 2
    · subst hn2; have ha : a 2 = 2 := a_eq_self_of_prime (by decide); omega
    by_cases hn3 : n = 3
    · subst hn3; have ha : a 3 = 3 := a_eq_self_of_prime (by decide); omega
    by_cases hn4 : n = 4
    · subst hn4; have ha : a 4 = 4 := a_exceptions.1; omega
    by_cases hn5 : n = 5
    · subst hn5; have ha : a 5 = 5 := a_eq_self_of_prime (by decide); omega
    have hn6 : n = 6 := by omega
    subst hn6
    have ha : a 6 = 9 := a_exceptions.2
    omega

/-- Equivalent reduction of the OEIS A210642 conjecture: for every `n > 6`, the upper bound
`a(n) ≤ 2n` automatically forces `a(n)` to be prime and strictly less than `2n`. -/
theorem prime_and_lt_two_mul_iff_le_two_mul {n : ℕ} (hn : 6 < n) :
    ((a n).Prime ∧ n ≤ a n ∧ a n < 2 * n) ↔ a n ≤ 2 * n := by
  constructor
  · intro h
    exact Nat.le_of_lt h.2.2
  · intro hle
    have hge : n ≤ a n := le_a n
    have hne : a n ≠ 2 * n := a_ne_two_mul (by omega)
    have hlt : a n < 2 * n := by omega
    refine ⟨?_, hge, hlt⟩
    by_contra hnp
    have hdvd : a n ∣ (n - 1).factorial :=
      OeisA210642Proofs.dvd_factorial_pred_of_composite_lt_two_mul (by omega) (by omega) hlt hnp
    exact a_ne_of_dvd_factorial_pred (by omega) hdvd rfl

end OeisA210642
