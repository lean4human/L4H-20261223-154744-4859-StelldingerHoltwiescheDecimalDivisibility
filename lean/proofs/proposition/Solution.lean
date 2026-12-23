import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic

private theorem sixProof.squareResidue (k : ℕ) : k^2 % 5 = 0 ∨ k^2 % 5 = 1 ∨ k^2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have h : k%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hr : k%5 <;> norm_num

private theorem sixProof.five_dvd {k p : ℕ} (hp : p.Prime) (hq : (p+6).Prime)
    (hsq : k^2 = p + (p+6)) (hk : k ≠ 4) : 5 ∣ k := by
  have he : k^2 = 2*p+6 := by omega
  have hm : k^2 % 5 = (2 * (p%5) + 1) % 5 := by
    rw [he]
    have hpmod : p ≡ p % 5 [MOD 5] := (Nat.mod_modEq p 5).symm
    exact ((Nat.ModEq.refl 2).mul hpmod).add (show 6 ≡ 1 [MOD 5] by decide)
  have hpmod : p%5 < 5 := Nat.mod_lt _ (by decide)
  have hres := sixProof.squareResidue k
  have htarget : k^2%5 = 0 := by
    interval_cases hr : p%5
    · have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hr
      have heq : p = 5 := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide) |>.symm
      have he' : k^2 = (4:ℕ)^2 := by rw [hsq, heq]; decide
      exact (hk (Nat.pow_left_injective (by decide) he')).elim
    · norm_num at hm
      rcases hres with h | h | h <;> omega
    · simpa using hm
    · norm_num at hm
      rcases hres with h | h | h <;> omega
    · have hd : 5 ∣ p+6 := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hr]
      have heq := ((Nat.dvd_prime hq).mp hd).resolve_left (by decide)
      omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.pow_mod] at htarget
  have hkmod : k % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hr : k%5 <;> norm_num at *

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨5, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro k hk
    obtain ⟨p, hp, _, he⟩ := hk
    have hmin := hp.two_le
    by_contra! h
    have hle : k ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) _
    omega
  · intro k hk hne
    obtain ⟨p, hp, hq, he⟩ := hk
    have heven : 2 ∣ k := by
      apply Nat.dvd_of_mod_eq_zero
      have hsq : k^2%2 = 0 := by rw [he]; omega
      rw [Nat.pow_mod] at hsq
      have h := Nat.mod_lt k (show 0 < 2 by decide)
      interval_cases hm : k%2 <;> norm_num at *
    have hfive := sixProof.five_dvd hp hq he hne
    have hten : 10 ∣ k :=
      (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd heven hfive
    refine ⟨hten, ?_⟩
    exact pow_dvd_pow_of_dvd hten 2
