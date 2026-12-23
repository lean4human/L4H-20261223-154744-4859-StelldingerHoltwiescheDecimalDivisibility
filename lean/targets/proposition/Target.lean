import Mathlib.Data.Nat.Prime.Basic

def sixRoot (k : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 6).Prime ∧ k ^ 2 = p + (p + 6)

def wishpool_target_prop : Prop :=
  sixRoot 4 ∧ (∀ k : ℕ, sixRoot k → 4 ≤ k) ∧
  (∀ k : ℕ, sixRoot k → k ≠ 4 → 10 ∣ k ∧ 100 ∣ k ^ 2)
