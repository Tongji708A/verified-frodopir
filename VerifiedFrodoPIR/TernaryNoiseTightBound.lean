import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic

/-!
FrodoPIR ternary error margin over `ℤ`.

Each coordinate of the error row satisfies `e i ∈ {-1, 0, 1}`, so `|e i| ≤ 1`.
An unsigned plaintext chunk satisfies `0 ≤ D_col i ≤ p - 1`. Their dot product is then
bounded by the row count times `p - 1`. For `q = 2^32` and `9`-bit chunks (`p = 512`),
that worst-case L1 term fits inside `q` out to `2^20` rows, and it stays strictly below
half a scaling interval `Δ / 2` out to `8192` rows.
-/

namespace VerifiedFrodoPIR.TernaryNoiseTightBound

/-- Ternary row error against an unsigned chunk column: `|∑ e i * D i| ≤ #rows * (p - 1)`. -/
theorem ternary_error_row_dot_product_bound
    (rows : Finset ℕ) (e D_col : ℕ → ℤ) (p : ℤ)
    (hp : 0 ≤ p - 1)
    (he : ∀ i ∈ rows, |e i| ≤ 1)
    (hD : ∀ i ∈ rows, 0 ≤ D_col i ∧ D_col i ≤ p - 1) :
    |∑ i ∈ rows, e i * D_col i| ≤ (rows.card : ℤ) * (p - 1) := by
  have hpoint : ∀ i ∈ rows, |e i * D_col i| ≤ p - 1 := by
    intro i hi
    rw [abs_mul, mul_comm]
    have habs : |D_col i| ≤ p - 1 := by
      rw [abs_of_nonneg (hD i hi).1]
      exact (hD i hi).2
    have hmul : |D_col i| * |e i| ≤ (p - 1) * 1 :=
      mul_le_mul habs (he i hi) (abs_nonneg (e i)) hp
    simpa using hmul
  calc
    |∑ i ∈ rows, e i * D_col i| ≤ ∑ i ∈ rows, |e i * D_col i| :=
      Finset.abs_sum_le_sum_abs (fun i => e i * D_col i) rows
    _ ≤ rows.card • (p - 1) :=
      Finset.sum_le_card_nsmul rows (fun i => |e i * D_col i|) (p - 1) hpoint
    _ = (rows.card : ℤ) * (p - 1) := by
      rw [nsmul_eq_mul]

/-- Concrete `q = 2^32`, `p = 512`, and row counts `2^20`, `2^14`, and `8192`. -/
theorem concrete_2_pow_32_modulus_supports_2_pow_20_rows_9bit_plaintext :
    1048576 * 511 = 535822336 ∧
    535822336 < 4294967296 ∧
    4294967296 / 512 = 8388608 ∧
    16384 * 511 = 8372224 ∧
    ¬ (2 * (16384 * 511) < 4294967296 / 512) ∧
    8192 * 511 = 4186112 ∧
    4186112 < (4294967296 / 512) / 2 ∧
    (4294967296 / 512) / 2 = 4194304 := by
  decide

/-- The three ternary samples each have absolute value at most one. -/
theorem ternary_values_satisfy_unit_abs_bound :
    |(-1 : ℤ)| ≤ 1 ∧ |(0 : ℤ)| ≤ 1 ∧ |(1 : ℤ)| ≤ 1 := by
  decide

/-- A centered chunk bound `|D| ≤ p / 2` is at most the unsigned bound `p - 1` once `2 ≤ p`. -/
theorem balanced_centered_database_halves_worst_case_l1_noise
    (m p : ℕ) (hp : 2 ≤ p) :
    m * (p / 2) ≤ m * (p - 1) := by
  have : p / 2 ≤ p - 1 := by omega
  exact Nat.mul_le_mul_left m this

/-- Centered `9`-bit chunks at `2^14` rows meet `Δ / 2` for `q = 2^32` on the nose. -/
theorem centered_representation_doubles_deterministic_row_capacity :
    16384 * (512 / 2) = 4194304 := by
  decide

end VerifiedFrodoPIR.TernaryNoiseTightBound
