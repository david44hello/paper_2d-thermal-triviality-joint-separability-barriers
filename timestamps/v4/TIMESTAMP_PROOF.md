# Cryptographic Timestamp Proof — paper_2d-thermal-triviality-joint-separability-barriers (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-thermal-triviality-joint-separability-barriers (v4)`
- **Proof Package Generated:** `2026-12-23 13:50:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `80ae1af0d3b37436db9405b9826a48f53cfade6e54848691d7198a35a95f01ba`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:50:19 UTC** (signed by DigiCert, serial `0x6A77261153EC10DEF5E5584F31B10062`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `2d_thermal_triviality_joint_separability_barriers_v4.pdf` | 516,201 | `e594ec5a11bba344bf31606c1ce54be4fb49566adf2d143bb072b36f677d654a` |
| `2d_thermal_triviality_joint_separability_barriers_v4.tex` | 94,959 | `7adac93b1a9bd9b4023e155d4d9ce3c71a84ae0188c440f2967c3e5942493289` |
| `2d_thermal_triviality_joint_separability_barriers_v4_source.zip` | 34,145 | `a34d3049f56005d240c68c417f5a0203ed9a8472fc7661ce3aa1598d2763f850` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `80ae1af0d3b37436db9405b9826a48f53cfade6e54848691d7198a35a95f01ba`) at **`2026-12-23 13:50:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_thermal_triviality_joint_separability_barriers_v4.pdf.tsr` certifies `2d_thermal_triviality_joint_separability_barriers_v4.pdf` (SHA-256 `e594ec5a11bba344bf31606c1ce54be4fb49566adf2d143bb072b36f677d654a`) at **`2026-12-23 13:50:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `80ae1af0d3b37436db9405b9826a48f53cfade6e54848691d7198a35a95f01ba`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `2d_thermal_triviality_joint_separability_barriers_v4.pdf.ots` certifies `2d_thermal_triviality_joint_separability_barriers_v4.pdf` (SHA-256 `e594ec5a11bba344bf31606c1ce54be4fb49566adf2d143bb072b36f677d654a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567728
- **GitHub:** https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567728`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-thermal-triviality-joint-separability-barriers (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_thermal_triviality_joint_separability_barriers_v4.pdf` and `2d_thermal_triviality_joint_separability_barriers_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
