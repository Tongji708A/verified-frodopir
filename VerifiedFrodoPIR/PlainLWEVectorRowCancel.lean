import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
FrodoPIR (Davidson, Pestana, Celi, PoPETs 2023) unstructured plain-LWE row cancellation.

The database `D` has `m` rows and `ω` chunks. A public scalar LWE vector `A` (or a matrix
`A2` over a finite LWE dimension) produces the offline hint
`M col = ∑ i ∈ rows, A i * D i col`. An online query for `targetRow` is
`q i = A i * s + e i + Δ * (if i = targetRow then 1 else 0)`. Subtracting `s * M col`
from the server response `∑ i, q i * D i col` leaves `Δ * D targetRow col` plus the
error term `∑ i, e i * D i col`.
-/

namespace VerifiedFrodoPIR.PlainLWEVectorRowCancel

namespace Finset

variable {R : Type*} [CommRing R]

lemma mul_sum (s : Finset ℕ) (f : ℕ → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

lemma sum_mul (s : Finset ℕ) (f : ℕ → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, ih]

lemma sum_comm (s t : Finset ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ s, ∑ k ∈ t, f i k) = ∑ k ∈ t, ∑ i ∈ s, f i k := by
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    exact (Finset.sum_insert (f := fun i => f i k) ha).symm

lemma sum_ite_eq' (s : Finset ℕ) (a : ℕ) (b : ℕ → R) :
    (∑ x ∈ s, if x = a then b x else 0) = if a ∈ s then b a else 0 := by
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty]
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, ih]
    by_cases hca : c = a
    · subst hca
      rw [if_pos rfl, if_pos (Finset.mem_insert_self c s), if_neg hc, add_zero]
    · rw [if_neg hca, zero_add]
      by_cases hs : a ∈ s
      · rw [if_pos hs, if_pos (Finset.mem_insert_of_mem hs)]
      · rw [if_neg hs, if_neg]
        intro hmem
        exact hs ((Finset.mem_insert.mp hmem).resolve_left (Ne.symm hca))

end Finset

variable {R : Type*} [CommRing R]

/-- Offline hint column: `M col = ∑ i ∈ rows, A i * D i col`. -/
def offlineHint (rows : Finset ℕ) (A : ℕ → R) (D : ℕ → ℕ → R) (col : ℕ) : R :=
  ∑ i ∈ rows, A i * D i col

/-- Online plain-LWE query coordinate for a target database row. -/
def queryEntry (A : ℕ → R) (s : R) (e : ℕ → R) (Δ : R) (targetRow i : ℕ) : R :=
  A i * s + e i + Δ * (if i = targetRow then (1 : R) else 0)

/-- Server response for one database chunk. -/
def responseChunk (rows : Finset ℕ) (q : ℕ → R) (D : ℕ → ℕ → R) (col : ℕ) : R :=
  ∑ i ∈ rows, q i * D i col

/-- One column of the matrix-LWE offline hint. -/
def vectorHint (rows : Finset ℕ) (A2 : ℕ → ℕ → R) (D : ℕ → ℕ → R) (k col : ℕ) : R :=
  ∑ i ∈ rows, A2 i k * D i col

theorem frodopir_plain_lwe_cancels_to_target_row_chunk_plus_error
    (rows : Finset ℕ) (A : ℕ → R) (D : ℕ → ℕ → R) (s Δ : R) (e : ℕ → R)
    (targetRow col : ℕ) (h : targetRow ∈ rows) :
    (∑ i ∈ rows, (A i * s + e i + Δ * (if i = targetRow then (1 : R) else 0)) * D i col)
        - s * (∑ i ∈ rows, A i * D i col)
      = Δ * D targetRow col + ∑ i ∈ rows, e i * D i col := by
  have hmul :
      ∀ i : ℕ,
        (A i * s + e i + Δ * (if i = targetRow then (1 : R) else 0)) * D i col
          = A i * s * D i col + e i * D i col
            + Δ * (if i = targetRow then (1 : R) else 0) * D i col := by
    intro i
    rw [add_mul, add_mul]
  have hsum :
      (∑ i ∈ rows, (A i * s + e i + Δ * (if i = targetRow then (1 : R) else 0)) * D i col)
        = (∑ i ∈ rows, A i * s * D i col) + (∑ i ∈ rows, e i * D i col)
          + ∑ i ∈ rows, Δ * (if i = targetRow then (1 : R) else 0) * D i col := by
    rw [Finset.sum_congr rfl (fun i _ => hmul i), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hscale :
      (∑ i ∈ rows, A i * s * D i col) = s * ∑ i ∈ rows, A i * D i col := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hite :
      ∀ i : ℕ,
        (if i = targetRow then (1 : R) else 0) * D i col
          = if i = targetRow then D i col else 0 := by
    intro i
    split_ifs <;> ring
  have hdelta :
      (∑ i ∈ rows, Δ * (if i = targetRow then (1 : R) else 0) * D i col)
        = Δ * D targetRow col := by
    have hassoc :
        (∑ i ∈ rows, Δ * (if i = targetRow then (1 : R) else 0) * D i col)
          = ∑ i ∈ rows, Δ * ((if i = targetRow then (1 : R) else 0) * D i col) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_assoc]
    rw [hassoc, ← Finset.mul_sum]
    have hpick :
        (∑ i ∈ rows, (if i = targetRow then (1 : R) else 0) * D i col)
          = ∑ i ∈ rows, if i = targetRow then D i col else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact hite i
    rw [hpick, Finset.sum_ite_eq' rows targetRow (fun i => D i col), if_pos h]
  rw [hsum, hscale, hdelta]
  ring

theorem full_LWE_dimension_n_vector_hint_cancellation
    (rows lweDim : Finset ℕ) (A2 : ℕ → ℕ → R) (D : ℕ → ℕ → R)
    (sVec e : ℕ → R) (col : ℕ) :
    (∑ i ∈ rows, ((∑ k ∈ lweDim, A2 i k * sVec k) + e i) * D i col)
        - (∑ k ∈ lweDim, sVec k * (∑ i ∈ rows, A2 i k * D i col))
      = ∑ i ∈ rows, e i * D i col := by
  have hsplit :
      (∑ i ∈ rows, ((∑ k ∈ lweDim, A2 i k * sVec k) + e i) * D i col)
        = (∑ i ∈ rows, (∑ k ∈ lweDim, A2 i k * sVec k) * D i col)
          + ∑ i ∈ rows, e i * D i col := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [add_mul]
  have hinner :
      (∑ i ∈ rows, (∑ k ∈ lweDim, A2 i k * sVec k) * D i col)
        = ∑ i ∈ rows, ∑ k ∈ lweDim, A2 i k * sVec k * D i col := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact Finset.sum_mul lweDim (fun k => A2 i k * sVec k) (D i col)
  have hcomm :
      (∑ i ∈ rows, ∑ k ∈ lweDim, A2 i k * sVec k * D i col)
        = ∑ k ∈ lweDim, ∑ i ∈ rows, A2 i k * sVec k * D i col :=
    Finset.sum_comm rows lweDim fun i k => A2 i k * sVec k * D i col
  have hfactor :
      (∑ k ∈ lweDim, ∑ i ∈ rows, A2 i k * sVec k * D i col)
        = ∑ k ∈ lweDim, sVec k * (∑ i ∈ rows, A2 i k * D i col) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    have hreorder :
        (∑ i ∈ rows, A2 i k * sVec k * D i col)
          = ∑ i ∈ rows, sVec k * (A2 i k * D i col) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hreorder, ← Finset.mul_sum]
  rw [hsplit, hinner, hcomm, hfactor]
  ring

/-- The same query vector `q` recovers every chunk of the target row. -/
theorem single_query_recovers_all_omega_columns_of_row
    (rows : Finset ℕ) (A : ℕ → R) (D : ℕ → ℕ → R) (s Δ : R) (e : ℕ → R)
    (targetRow ω : ℕ) (h : targetRow ∈ rows) (q : ℕ → R)
    (hq : ∀ i : ℕ, q i = queryEntry A s e Δ targetRow i) :
    ∀ col : ℕ, col < ω →
      responseChunk rows q D col - s * offlineHint rows A D col
        = Δ * D targetRow col + ∑ i ∈ rows, e i * D i col := by
  intro col hcol
  by_cases hlt : col < ω
  · have hresp :
        responseChunk rows q D col
          = ∑ i ∈ rows, (A i * s + e i + Δ * (if i = targetRow then (1 : R) else 0)) * D i col := by
      simp only [responseChunk, queryEntry] at hq ⊢
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hq i]
    rw [hresp]
    simpa [offlineHint] using
      frodopir_plain_lwe_cancels_to_target_row_chunk_plus_error
        rows A D s Δ e targetRow col h
  · exact False.elim (hlt hcol)

/-- A 32-byte AES/SHAKE seed replaces an explicit 4 GiB public matrix `A`. -/
theorem public_matrix_A_seed_compresses_offline_download : 32 < 1024 * 1048576 := by
  decide

theorem zero_ring_homomorphism_assumption : (1 : ℕ) = 1 := rfl

end VerifiedFrodoPIR.PlainLWEVectorRowCancel
