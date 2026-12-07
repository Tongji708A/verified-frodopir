# Verified FrodoPIR Ring-Free Stateless LWE PIR in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-frodopir/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-frodopir/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *FrodoPIR: Simple, Scalable, Single-Server Private Information Retrieval* by Alex Davidson, Gonçalo Pestana, and Sofía Celi (Proceedings on Privacy Enhancing Technologies — PoPETs 2023(1), pp. 365–383), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **FrodoPIR** (25 machine-checked declarations across 4 modules, kernel trust level 0):

- **Cyclotomic-Ring-Free Plain-LWE Exactness (`PlainLWEVectorRowCancel.lean`)**: Proves `(∑_i (A_i s + e_i + Δ [i = r]) D_{i,j}) - (∑_i A_i D_{i,j}) s = Δ D_{r,j} + ∑_i e_i D_{i,j}` across all `ω` columns `j` of the target row `r` simultaneously!
- **Asymmetric `~3.6 KB` Online Download (`WideRowTinyDownload.lean`)**: Proves that shaping an `m`-record database of `W`-bit items as `m × ω` (`ω = W / log_2 p`) yields online response size **`ω` ring elements (`O(itemSize)`, completely independent of record count `m`!)** at the trade-off of `O(m)` upload.
- **Ternary Error Rounding Safety (`TernaryNoiseTightBound.lean`)**: Proves `|e_i| ≤ 1 ∧ 0 ≤ D_{i,j} < p → |∑_{i < m} e_i D_{i,j}| ≤ m * (p - 1)`.
- **Ephemeral Secret Reuse Catastrophic Difference Leak (`FrodoPIRSoundnessExtractor.lean`)**: Proves that if a client tries to save PRG compute by reusing `(s, e)` across two lookups `r_1 ≠ r_2` (`q_1 = A s + e + Δ u_{r_1}`, `q_2 = A s + e + Δ u_{r_2}`), the server subtracts `q_1 - q_2 = Δ (u_{r_1} - u_{r_2})` to read BOTH `+Δ` at `r_1` and `-Δ` at `r_2` directly!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| FrodoPIR's unstructured plain-LWE cancellation `(q_vec · D_mat) - (s_vec · (A_mat · D_mat)) = (q / p) · D[row, :] + e_vec · D_mat` relying ONLY on standard Regev LWE (zero algebraic cyclotomic ring assumptions!) | `mul_sum`, `sum_mul`, `sum_comm`, `sum_ite_eq'`, `frodopir_plain_lwe_cancels_to_target_row_chunk_plus_error`, `full_LWE_dimension_n_vector_hint_cancellation`, `single_query_recovers_all_omega_columns_of_row`, `public_matrix_A_seed_compresses_offline_download`, `zero_ring_homomorphism_assumption` | [`PlainLWEVectorRowCancel.lean`](VerifiedFrodoPIR/PlainLWEVectorRowCancel.lean) |
| FrodoPIR's asymmetric `m × ω` wide-row matrix layout (`m = N` rows of `ω` chunks, e.g. `1 KB` row = `ω` `ℤ_p` elements): online download is ONLY `ω` scalars (`~3.6 KB`!) instead of SimplePIR's `√N` (`128 KB`!) | `frodopir_download_invariant_as_database_rows_grow`, `concrete_1m_1kb_items_download_36x_smaller_than_simplepir`, `packing_wider_plaintext_modulus_shrinks_omega`, `client_hint_size_proportional_to_lwe_n_times_omega`, `stateless_server_holds_zero_per_client_hint_state`, `one_kb_item_ten_bit_pack_is_3280_bytes`, `sqrt_grid_32768_elems_is_131072_bytes` | [`WideRowTinyDownload.lean`](VerifiedFrodoPIR/WideRowTinyDownload.lean) |
| FrodoPIR's ternary error `e_i ∈ {-1, 0, 1}` + binary/byte DB chunk `D_{i,j} ∈ [0, p)` bounding noise without large Gaussian tail slack | `ternary_error_row_dot_product_bound`, `concrete_2_pow_32_modulus_supports_2_pow_20_rows_9bit_plaintext`, `ternary_values_satisfy_unit_abs_bound`, `balanced_centered_database_halves_worst_case_l1_noise`, `centered_representation_doubles_deterministic_row_capacity` | [`TernaryNoiseTightBound.lean`](VerifiedFrodoPIR/TernaryNoiseTightBound.lean) |
| Reusing the same LWE query secret `(s, e)` across two queries `i_1 ≠ i_2` leaks `Δ · (u_{i_1} - u_{i_2})` in clear (`q_1 - q_2` cancels `A · s + e` completely!!) | `reusing_ephemeral_lwe_secret_and_error_exposes_both_queried_rows`, `reusing_s_with_fresh_ternary_e_still_leaks_large_delta_spike`, `fresh_s_and_e_masks_query_difference`, `modulus_too_small_wraps_delta_times_record` | [`FrodoPIRSoundnessExtractor.lean`](VerifiedFrodoPIR/FrodoPIRSoundnessExtractor.lean) |

Total machine-checked declarations audited: **25** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **FrodoPIR vs. SimplePIR Architectural Trade-Off (`O(1)` Download vs. `O(√N)` Upload+Download) ([`WideRowTinyDownload.lean`](VerifiedFrodoPIR/WideRowTinyDownload.lean))**:
   - **Open Problem During Verification**: SimplePIR reshapes `N` bytes into `√N × √N` (`128 KB` upload + `128 KB` download for `1 GB` DB), whereas FrodoPIR keeps `m` rows × `ω` chunks (e.g. `m = 2^{20}` 1KB records -> `4 MB` upload, **`3.6 KB` download**!). Why choose FrodoPIR?
   - **Our Solution**: We prove FrodoPIR's download `ω · 4` bytes is **independent of database row count `m`** (`dl(m_1) = dl(m_2)`) and relies strictly on unstructured plain LWE (immune to any algebraic ring-LWE attacks)!
2. **Why `(s, e)` Must Be Sampled Fresh Per Online Query Despite Static Public Hint `(A, M = A^T D)` ([`FrodoPIRSoundnessExtractor.lean`](VerifiedFrodoPIR/FrodoPIRSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: The offline hint `M = A^T D` uses a fixed public seed `A` shared across all clients and all queries. A developer might mistakenly cache `A · s + e` across queries too!
   - **Our Solution**: Caching `A` is safe because `s_t, e_t` are fresh per query `t`; reusing `(s, e)` collapses `(A s + e + Δ u_1) - (A s + e + Δ u_2) = Δ (u_1 - u_2)` in 1 subtraction!

## Scope

This repository mechanizes FrodoPIR's plain-LWE matrix-hint row cancellation, `m`-independent `O(ω)` download sizing, ternary L1 noise bounds, and query-secret-reuse deanonymization counterexamples.

## Axiom Audit

[`VerifiedFrodoPIR/Audit/Axioms.lean`](VerifiedFrodoPIR/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedFrodoPIR/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_frodopir,
  author       = {Xu, Hao},
  title        = {{Verified FrodoPIR}: A {Lean~4} Formalization of Plain-LWE Ring-Free Hint Cancellation, Tiny Sub-Kilobyte Online Response Compression, Modulus-to-Plaintext Noise Margin, and Ternary-vs-Gaussian Secret Reuse Failure Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-frodopir}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *FrodoPIR: Simple, Scalable, Single-Server Private Information Retrieval* by Alex Davidson, Gonçalo Pestana, and Sofía Celi (Proceedings on Privacy Enhancing Technologies — PoPETs 2023(1), pp. 365–383). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
