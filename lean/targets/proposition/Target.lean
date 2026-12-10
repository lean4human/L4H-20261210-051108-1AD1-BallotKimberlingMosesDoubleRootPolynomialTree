import Mathlib

open Polynomial

/-- The monic divisor in the double-root row of Table 5. -/
noncomputable def bkmDoubleRootDivisor : Polynomial ℤ :=
  X ^ 2 - 2 * X + 1

noncomputable def bkmDoubleRootAddChild
    (p : Polynomial ℤ) : Polynomial ℤ :=
  (p + 1) %ₘ bkmDoubleRootDivisor

noncomputable def bkmDoubleRootMulChild
    (p : Polynomial ℤ) : Polynomial ℤ :=
  (X * p) %ₘ bkmDoubleRootDivisor

/-- Distinct labels reachable from zero in at most the given number of steps. -/
noncomputable def bkmDoubleRootSeen : ℕ → Finset (Polynomial ℤ)
  | 0 => {0}
  | n + 1 => bkmDoubleRootSeen n ∪ (bkmDoubleRootSeen n).image bkmDoubleRootAddChild ∪ (bkmDoubleRootSeen n).image bkmDoubleRootMulChild

/-- Labels that first occur at the given depth. -/
noncomputable def bkmDoubleRootGeneration : ℕ → Finset (Polynomial ℤ)
  | 0 => {0}
  | n + 1 => bkmDoubleRootSeen (n + 1) \ bkmDoubleRootSeen n

noncomputable def bkmDoubleRootCount (n : ℕ) : ℕ :=
  (bkmDoubleRootGeneration n).card

/-- Ballot, Kimberling and Moses, Table 5, printed p. 23. -/
def wishpool_target_prop : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    (bkmDoubleRootCount n : ℤ) =
      3 * (bkmDoubleRootCount (n - 1) : ℤ) - 3 * (bkmDoubleRootCount (n - 2) : ℤ) +
        (bkmDoubleRootCount (n - 3) : ℤ)
