# Cryptographic Timestamp Proof — paper_2d-thermal-triviality-joint-separability-barriers (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-thermal-triviality-joint-separability-barriers (v5)`
- **Proof Package Generated:** `2026-12-26 05:55:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `850c22990f6e261d4e1735bdc69004366beddac6e495f0f4e03ac3f8bba1fb44`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 05:55:21 UTC** (signed by DigiCert, serial `0xCC33BF2CBAF90AB04504CC0455D8CB26`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `2d_thermal_triviality_joint_separability_barriers_v5.pdf` | 518,615 | `bbe8c99273f97689a7ebc2a89b5b20440dc8e93dbc9010f0337dd3ff656da5c0` |
| `2d_thermal_triviality_joint_separability_barriers_v5.tex` | 94,361 | `009e8789d17ec4e78be7c5af768ad46da79c32439c6ee3ec256a9fca8ba2fc57` |
| `2d_thermal_triviality_joint_separability_barriers_v5_source.zip` | 33,877 | `cd75aa441e23efa28189ee0938ad67e646978ac5e76d5e99bbc8f0017aa64e57` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `850c22990f6e261d4e1735bdc69004366beddac6e495f0f4e03ac3f8bba1fb44`) at **`2026-12-26 05:55:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_thermal_triviality_joint_separability_barriers_v5.pdf.tsr` certifies `2d_thermal_triviality_joint_separability_barriers_v5.pdf` (SHA-256 `bbe8c99273f97689a7ebc2a89b5b20440dc8e93dbc9010f0337dd3ff656da5c0`) at **`2026-12-26 05:55:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `850c22990f6e261d4e1735bdc69004366beddac6e495f0f4e03ac3f8bba1fb44`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `2d_thermal_triviality_joint_separability_barriers_v5.pdf.ots` certifies `2d_thermal_triviality_joint_separability_barriers_v5.pdf` (SHA-256 `bbe8c99273f97689a7ebc2a89b5b20440dc8e93dbc9010f0337dd3ff656da5c0`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25648073
- **GitHub:** https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25648073`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-thermal-triviality-joint-separability-barriers (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_thermal_triviality_joint_separability_barriers_v5.pdf` and `2d_thermal_triviality_joint_separability_barriers_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
