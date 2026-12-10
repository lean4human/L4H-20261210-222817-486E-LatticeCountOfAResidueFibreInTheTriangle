import Mathlib

-- Lemma (lattice count): the integer pairs (m,k) with 0 <= k < m < n, m + k >= n,
-- m congruent to a and k congruent to b modulo M are at most (n + 2M)^2 / (4 M^2)
-- in number. The set lies in the square [0,n) x [0,n), so ncard is its size.
def wishpool_target_prop : Prop :=
  ∀ n M : ℤ, 1 ≤ n → 1 ≤ M → ∀ a b : ℤ,
    ((Set.ncard {p : ℤ × ℤ | 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < n ∧ n ≤ p.1 + p.2 ∧
        p.1 ≡ a [ZMOD M] ∧ p.2 ≡ b [ZMOD M]} : ℕ) : ℝ)
      ≤ ((n : ℝ) + 2 * (M : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2)
