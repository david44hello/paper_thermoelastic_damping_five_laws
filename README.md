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
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 14:41:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982185** (`2026-12-29 14:53:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
