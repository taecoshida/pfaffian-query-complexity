# Two-batch recovery on a nonzero Pfaffian level (R6 reproducibility guide)

Public experimental research artifact, 17 December 2026. Prepared with AI assistance. No claim of priority or human peer review. Begin with MTG_007_D3_Expert_Brief_R6.md and MTG_007_D3_Technical_Note_R6.pdf.

Verification requires Python 3.11+ and Lean 4.37.0 with Std only. From this extracted archive, use:

    python check_all.py
    python check_all.py path/to/lean
    python check_all.py --experiments-only

The first two verify the SHA-256 manifest, repeat the experiments and run independent fresh builds of D3 and Binary. The third runs the manifest and experiments without Lean. Assertions must be enabled.

All 36 Lean sources, both build scripts, their recorded build logs and the two original finite experiments are byte-identical to the independently rechecked R2 proof package. R4 changes only the manuscript and its delivery materials. D3/Main.lean contains the full entry-query theorem D3.exactTwoBatches. Binary/Mixed.lean contains the binary construction MTG.Holes.strategy. D3/Promises.lean and D3/Boundary.lean address other Pfaffian promises and residual difference lemmas. The full negative direction of the mixed-query theorem is presented as a paper proof. The order-six mixed minimum is a finite enumeration.

Additional independent computational review can be repeated with:

    python independent_review/audit.py
    python independent_review/rebuild.py path/to/this_archive.zip path/to/lean

The latter runs without calling the original verification scripts or using cached olean files. rebuild_R2.log records the previous independent build of exactly the same formal sources. The new package retains all source hashes and includes a complete manifest. The two developments must be built using separate LEAN_PATH roots. The first script writes its result to independent_review/audit.json; keep an untouched copy when running a manifest check again.

The material is published for public inspection. Human expert review, mathematical priority, and formal scholarly publication are pending. 
