# Cryptographic Timestamp Proof — paper_full-exceptional-collections-spinor-varieties (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_full-exceptional-collections-spinor-varieties (v2)`
- **Proof Package Generated:** `2026-12-23 11:40:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `53a82b5b4058927a1c50eacb9066eaa4f5df143968cf6948986766c0e21ef990`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:40:15 UTC** (signed by DigiCert, serial `0x60E70AB69DFBD04EB81723B25B14BA1E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `full_exceptional_collections_spinor_varieties_v2_frozen.pdf` | 677,359 | `9034b4597194916a5739fdda2c2d368478bbdb3aac335a360527e0efba951323` |
| `full_exceptional_collections_spinor_varieties_v2.tex` | 116,335 | `b418d755fcf43f58954bb801fc3f3163ee66c8ee4145a63cd631cc6f712395d6` |
| `full_exceptional_collections_spinor_varieties_v2_source.zip` | 30,294 | `db5ea0da64214e998f9451e952d4199e3078ae9af1d23780ac82523cb03e2f56` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `53a82b5b4058927a1c50eacb9066eaa4f5df143968cf6948986766c0e21ef990`) at **`2026-12-23 11:40:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `full_exceptional_collections_spinor_varieties_v2_frozen.pdf.tsr` certifies `full_exceptional_collections_spinor_varieties_v2_frozen.pdf` (SHA-256 `9034b4597194916a5739fdda2c2d368478bbdb3aac335a360527e0efba951323`) at **`2026-12-23 11:40:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `53a82b5b4058927a1c50eacb9066eaa4f5df143968cf6948986766c0e21ef990`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `full_exceptional_collections_spinor_varieties_v2_frozen.pdf.ots` certifies `full_exceptional_collections_spinor_varieties_v2_frozen.pdf` (SHA-256 `9034b4597194916a5739fdda2c2d368478bbdb3aac335a360527e0efba951323`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563628
- **GitHub:** https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563628`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `full_exceptional_collections_spinor_varieties_v2_frozen.pdf` and `full_exceptional_collections_spinor_varieties_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
