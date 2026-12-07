import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
FrodoPIR query-secret reuse and uncentered rounding counterexamples.

A correct client samples a fresh LWE secret `s` and error `e` for every query.
Reusing `(s, e)` lets the server subtract two query vectors and read the rows
that were marked with the encoding spike `Δ`. Refreshing only `e` still leaves
that spike. A modulus that is too small for the noise also mis-rounds a record.
-/

namespace VerifiedFrodoPIR.FrodoPIRSoundnessExtractor

/-- Reusing one ephemeral pair `(s, e)` on two distinct rows lets the server
recover both indices: `q1 - q2` is `+Δ` at `r1`, `-Δ` at `r2`, and `0` elsewhere. -/
theorem reusing_ephemeral_lwe_secret_and_error_exposes_both_queried_rows
    (A : ℕ → ℤ) (s : ℤ) (e : ℕ → ℤ) (Δ : ℤ) (r1 r2 : ℕ) (hrr : r1 ≠ r2) (hΔ : Δ ≠ 0) :
    let q1 : ℕ → ℤ := fun i => A i * s + e i + (if i = r1 then Δ else 0)
    let q2 : ℕ → ℤ := fun i => A i * s + e i + (if i = r2 then Δ else 0)
    (q1 r1 - q2 r1 = Δ) ∧ (q1 r2 - q2 r2 = -Δ) ∧
      (∀ i, i ≠ r1 → i ≠ r2 → q1 i - q2 i = 0) := by
  have _hΔ : Δ ≠ 0 := hΔ
  refine ⟨?_, ?_, ?_⟩
  · dsimp; split_ifs <;> omega
  · dsimp; split_ifs <;> omega
  · intro i h1 h2; dsimp; split_ifs <;> omega

/-- Refreshing the ternary error while keeping `s` still leaves an encoding spike
far larger than the fresh error gap `|e1 - e2| ≤ 2`. -/
theorem reusing_s_with_fresh_ternary_e_still_leaks_large_delta_spike
    (A s e1 e2 : ℤ) (hgap : |e1 - e2| ≤ 2) :
    (A * s + e1 + 8388608) - (A * s + e2) = 8388608 + (e1 - e2) ∧
      8388608 + (e1 - e2) ≥ 8388606 ∧ (8388606 : ℤ) > 2 := by
  have hsup : (e1 - e2) ⊔ -(e1 - e2) ≤ 2 := by
    simpa [abs] using hgap
  have hhi : e1 - e2 ≤ 2 := le_trans le_sup_left hsup
  have hlo : -(e1 - e2) ≤ 2 := le_trans le_sup_right hsup
  omega

/-- Independent secrets and errors hide the row spike behind a fresh LWE sample. -/
theorem fresh_s_and_e_masks_query_difference (A s1 s2 e1 e2 Δ : ℤ) :
    (A * s1 + e1 + Δ) - (A * s2 + e2) = A * (s1 - s2) + (e1 - e2) + Δ := by
  ring

/-- With `q = 100`, `p = 10`, `Δ = 10`, noise `6` pushes the uncentered
quotient off the plaintext record `3`. -/
theorem modulus_too_small_wraps_delta_times_record :
    ((10 * 3 + 6 + 5 : ℤ) / 10) = 4 ∧ ((10 * 3 + 6 + 5 : ℤ) / 10) ≠ 3 := by
  decide

end VerifiedFrodoPIR.FrodoPIRSoundnessExtractor
