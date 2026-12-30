# Five Exact 3D Laws Break Zener's (1937) Thin-Body Barrier in Thermoelastic Damping

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/XJBCH.PHFXR  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25757606  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25757605

## Abstract

A vibrating solid loses energy because heat flows between its compressed and stretched parts. This thermoelastic damping limits small mechanical resonators and adds noise to gravitational-wave detectors. Since Zener (1937) and Biot (1956), exact results mostly needed weak coupling or thin bodies. We prove five laws for the full linear equations in three dimensions, at any coupling strength, for bounded Lipschitz bodies made of several anisotropic materials with thermal contact resistance; some parts need further assumptions. (1) At prescribed displacement, the loss tangent has a closed-form ceiling, and a logarithmic integral of the loss over all frequencies does not change with the conductivity or with contact resistances that stay finite. In a connected homogeneous isotropic body that is free and has no inner insulating barriers, the relaxation strength can reach $3/(1-2\nu)$ times Zener's one-dimensional value, with Poisson ratio $\nu$ ($5.36$ times for polycrystalline silicon). With the whole surface clamped and nonzero thermal expansion, the limit is strictly smaller. (2) The dissipated power and the quasistatic thermoelastic noise of a mirror have variational upper and lower bounds without a gap. (3) Every oscillating mode lies in an explicit region of the complex plane. If the ratio of the heat capacities at constant stress and strain has its maximum below nine, scaling the conductivity cannot make such a mode overdamped, and nine is sharp. (4) At a real prescribed displacement, we determine exactly when the power stays bounded at high frequency, and its leading coefficient if perfect contacts or an isothermal surface make it grow like the square root of frequency. (5) Several modes obey matrix sum rules. With uniform coefficients and perfect contacts, the diameter of a convex insulated body, or the volume of a body with isothermal surface, limits the damping at low frequency.

## Contents

- `paper/thermoelastic_damping_five_laws_v1.pdf`: the paper (v1, 32 pages).
- `paper/thermoelastic_damping_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_3d_amplification_and_feps3.pdf, paper/fig2_law3_3d_semicircle_and_delta8.pdf, paper/fig3_gw_mirror_law2_and_law4_kapitza.pdf, paper/fig4_candler_3d_slotted_and_law5.pdf`: the figures.
- `lean/`: partial Lean 4 formalization of Lemma 2.2 and Theorems 3.1, 4.1, 5.1, 6.1, and 7.1 (see `lean/README.md`).
- `LICENSE`: license terms for the Lean formalization.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_thermoelastic_damping_five_laws/tree/main/lean

This repository includes a **partial** Lean 4 (`v4.37.1`) formalization covering 26 compared declarations for Lemma 2.2 and Theorems 3.1, 4.1, 5.1, 6.1, and 7.1 (Laws 1–5) of version 1 of the paper, with no `sorry` placeholders and no custom axioms (only Lean's three standard logical axioms). Of the 26 declarations, 16 are proved directly from Mathlib (9 self-contained analytical/algebraic results and 7 abstract-operator / spectral-measure results) and 10 are proved conditionally on explicit named typed hypotheses encoding both cited PDE/spectral/isoperimetric results from the literature and unformalized 3D Sobolev PDE steps of this paper's own proof. Specific sub-part PDE/sharpness arguments and Section 8 numerical illustrations are not formalized; see [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the complete item-by-item breakdown.

All 26 compared declarations are checked independently by Lean 4, `nanoda`, and `lake comparator` against `lean/RegistryChallenge.lean` (`lake build ThermoelasticDamping RegistrySolution && lake env lean PrintAxioms.lean` and `lake --no-cache comparator --config=comparator.json` from `lean/`).

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thermoelastic_damping_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_thermoelastic_damping_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 14:41:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982185** (`2026-12-29 14:53:56 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thermoelastic_damping_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_thermoelastic_damping_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (23 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 18:33:28 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 18:33 UTC` (pending confirmation)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thermoelastic_damping_five_laws/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_thermoelastic_damping_five_laws/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (23 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 00:06:49 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 00:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
