# Computer-assisted sign of the parity coefficient

Supplement to Appendix J of *A periodic asymptotic expansion for the n-queens problem*.

## Reproduction

Work from the directory containing this file. Keep the supplied files unchanged. The full command verifies the local manifest, makes a fresh temporary directory, checks the continuous profile, and runs the fixed computation there.

~~~powershell
python -B reproduce.py
~~~

The reference machine used Windows x64, CPython 3.12.14, NumPy 2.3.5, and Visual Studio 18 Build Tools with the x64 compiler. The path to vcvars64.bat is in build.cmd. If the installation differs, copy the folder, verify the hashes before changing anything and run profile_input.py and run.py in the copy using the local path in build.cmd. The numerical contract requires binary64, round-to-nearest, the assertions, /fp:precise and no reassociation. The rational input and the printed rows can be checked separately. The code does not accept counts or fitted amplitudes.

The quick command below requires only Python. It reads the individual radii from rows.txt, checks the order and the number of rows, adds the decimal allowances and prints outward bounds. It checks addition only.

~~~powershell
python -B sumup.py
~~~

## Audit trail

- The sign criterion was fixed before the computation. The wider displayed interval was chosen for readability after a diagnostic run.
- profile_input.py uses the original paneles.py and suelo.py routines and the archived integer interpolant. The remaining routines for older profiles in those libraries are never called. The coefficient unit is 10^−45. The output is in profile_check.txt.
- verify_table.py validates the distributed table directly by rational Bernstein coefficients. NumPy is imported by perfil.py. Generating a replacement table by fitting polynomial coefficients is unnecessary. No measured amplitude enters the table.
- hinge.py checks the polynomial used to integrate the moving corner, its conditional means and second moments. Its output is in limites.txt.
- mean.cpp, tri.h, joint.h and corr.h implement Appendix I and the inverse tests of Appendix J. The intermediate matrix file is generated locally. Its reference SHA-256 is 905fc6c332d276f47b33a63e5c499a33039b9afa52453a02ccf997ca3878ded9. The independent residual bounds determine validity. The temporary iteration for obtaining candidate inverses is not a convergence hypothesis.
- cubo.cpp, obli.h, sources.h, cub.h, poly.h, t1.h and resto.h implement the signed formulas in Appendices G to J. The variables in a cell are in [0,1] in the integral calls. Each unit cell is internally mapped to [−1,1] per coordinate. The mesh for the inverse is 32. The integration grids in one through four variables have 128, 64, 32, 32 subdivisions per axis.
- rows.txt gives identifier, dimension, approximate centre, absolute radius, cell count and elapsed seconds. Its final line is a convenience summary. sumup.py uses the 49 individual rows and rational addition. The two rows with zero centre for the K functional are placeholders. All adjoint terms are included once at the end.
- result.txt contains the reference enclosure. Profiles and timing diagnostics may use a different text encoding from the English manuscript. Timings are for planning only.

No part of this calculation is formalized as an end-to-end Lean proof. The article gives the mathematical reductions and the floating-point error contract. This supplement provides the finite verification under that contract.
