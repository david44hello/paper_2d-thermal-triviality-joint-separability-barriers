# Cryptographic Timestamp Proof — paper_2d-thermal-triviality-joint-separability-barriers (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-thermal-triviality-joint-separability-barriers (v3)`
- **Proof Package Generated:** `2026-12-20 03:24:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9d3aefdfc291cbab823ede827e741e8bfeaeb14dc90cc07e5e170ee5f56419ae`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 03:24:40 UTC** (signed by DigiCert, serial `0xD7BE2CCF01489441AC7DE9C358532AE9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980874 at 2026-12-20 04:17:55 UTC** (block hash `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 4,869 | `ef17dfcc9aca31a1b3237ddb01aecfe4da57632ab0cde5199b3b11bdad09b359` |
| `2d_thermal_triviality_joint_separability_barriers_v3.pdf` | 501,731 | `811c3de41edd68a1fba5f0e26a3e5724efea494f3fc2d5c9b08125043b6ce314` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9d3aefdfc291cbab823ede827e741e8bfeaeb14dc90cc07e5e170ee5f56419ae`) at **`2026-12-20 03:24:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_thermal_triviality_joint_separability_barriers_v3.pdf.tsr` certifies `2d_thermal_triviality_joint_separability_barriers_v3.pdf` (SHA-256 `811c3de41edd68a1fba5f0e26a3e5724efea494f3fc2d5c9b08125043b6ce314`) at **`2026-12-20 03:24:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9d3aefdfc291cbab823ede827e741e8bfeaeb14dc90cc07e5e170ee5f56419ae`) — **Confirmed in Bitcoin block #980874 at `2026-12-20 04:17:55 UTC`** (block `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`).
- **OpenTimestamps (`.ots`):** `2d_thermal_triviality_joint_separability_barriers_v3.pdf.ots` certifies `2d_thermal_triviality_joint_separability_barriers_v3.pdf` (SHA-256 `811c3de41edd68a1fba5f0e26a3e5724efea494f3fc2d5c9b08125043b6ce314`) — **Confirmed in Bitcoin block #980874 at `2026-12-20 04:17:55 UTC`** (block `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v3
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-thermal-triviality-joint-separability-barriers (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_thermal_triviality_joint_separability_barriers_v3.pdf` and `2d_thermal_triviality_joint_separability_barriers_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
