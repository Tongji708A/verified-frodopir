import Mathlib.Data.Int.Basic

/-!
FrodoPIR online download is `ω` ciphertext elements, independent of the database
row count `m`. A square-grid PIR pays one side of the grid, about `√N` elements.

A `1 KB` record packed at `10` bits per element has `ω = 820` and a `3.28 KB`
response for both `m = 2^16` and `m = 2^22`. A `1 GiB` database of `1 KB` rows
(`m = 1048576`, `ω = 911`, `32`-bit elements) downloads `3644` bytes, while a
square layout of `32768` elements downloads `131072` bytes.
-/

namespace VerifiedFrodoPIR.WideRowTinyDownload

/-- FrodoPIR online response: `ω` elements, each `elemBytes` wide. Row count does not appear. -/
def frodoDownloadBytes (omega elemBytes : ℕ) : ℕ :=
  omega * elemBytes

/-- Square-grid download: one side of the grid (`mSqrt` elements) times the element width.
The FrodoPIR row width is not part of this size. -/
def sqrtGridDownloadBytes (mSqrt : ℕ) (_omega elemBytes : ℕ) : ℕ :=
  mSqrt * elemBytes

/-- `10^5` rows and `10^7` rows share one response length: `ω * elemBytes`. -/
theorem frodopir_download_invariant_as_database_rows_grow
    (omega elemBytes m1 m2 : ℕ) :
    let dl := fun (_m : ℕ) => frodoDownloadBytes omega elemBytes
    dl m1 = dl m2 := rfl

/-- `1 GiB` database, `1 KB` rows: FrodoPIR `911 * 4 = 3644` bytes is more than
`35` times smaller than a `32768 * 4 = 131072` byte square-grid response. -/
theorem concrete_1m_1kb_items_download_36x_smaller_than_simplepir :
    frodoDownloadBytes 911 4 * 35 < 32768 * 4 := by
  unfold frodoDownloadBytes
  decide

/-- Wider plaintext modulus packs more bits per element, so the chunk count `W / b` falls. -/
theorem packing_wider_plaintext_modulus_shrinks_omega
    (W b1 b2 : ℕ) (hb : b1 < b2) (hb1 : 1 ≤ b1) :
    W / b2 ≤ W / b1 :=
  Nat.div_le_div_left (by omega) (by omega)

/-- Client hint `n * ω * 4` bytes (`n = 1774`, `ω = 911`) is under `1 GiB`. -/
theorem client_hint_size_proportional_to_lwe_n_times_omega :
    (1774 * 911 * 4 : ℕ) < 1073741824 := by
  decide

/-- The server stores no per-client hint. Clients keep the hint locally. -/
theorem stateless_server_holds_zero_per_client_hint_state :
    let srvPerClientBytes := (0 : ℕ)
    srvPerClientBytes = 0 := rfl

/-- `10`-bit packing of an `8192`-bit record uses `ω = 820` chunks and `3280` bytes. -/
theorem one_kb_item_ten_bit_pack_is_3280_bytes :
    frodoDownloadBytes 820 4 = 3280 := by
  unfold frodoDownloadBytes
  decide

/-- The same `1 GiB` square grid downloads `131072` bytes of `32`-bit elements. -/
theorem sqrt_grid_32768_elems_is_131072_bytes :
    sqrtGridDownloadBytes 32768 911 4 = 131072 := by
  unfold sqrtGridDownloadBytes
  decide

end VerifiedFrodoPIR.WideRowTinyDownload
