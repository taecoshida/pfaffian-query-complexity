# SageMath example: four-variable binary alternating matrix recovery

This independent, AI-assisted example accompanies the public Mathematical Theory Genesis project results and the MTG-007 companion note by Tae Coshida. It uses SageMath APIs, not copied SageMath source or external datasets. Code: MIT under the repository's existing license, to the extent applicable rights exist. This original note is CC BY 4.0 under LICENSE-NOTE.md to the extent rights exist. Preserve the repository's attribution and notices. No claim of ownership over mathematical facts is made.

## Run

Install SageMath separately, then run `sage examples/sage_triple_recovery.sage` or paste the Sage script in an authorized SageMathCell session (Language: Sage).

The example enumerates all 64 alternating 4-by-4 binary matrices, keeps the 28 nonsingular matrices, constructs each homogeneous quadratic Boolean function, and checks bentness through `BooleanFunction.is_bent()`. It normalizes the sign of the truth table, obtains the three pair entries on the first three coordinates from triple correlations, then makes two more triple-correlation queries. The kernel of the 3-by-3 alternating block identifies the omitted entry; nonsingularity fixes its value. All reconstructed matrices must equal the input; every query count must equal five. This is a finite positive-construction demonstration, not a general theorem proof, a proof of optimality, or a claim of priority. It does not reconstruct a general unknown Boolean function or account for the cost of querying a truth-table oracle.

Expected: `PASS d=4 all 28 families, 5 queries` (with Sage version). The standalone script was run separately in authorized SageMathCell on SageMath 10.10 and displayed the expected result; the combined anonymous synthetic test also passed. No SageMath distribution, source, or documentation is redistributed; install Sage separately and comply with its license. This is a standalone example in the research repository, not a SageMath upstream contribution or endorsement.
