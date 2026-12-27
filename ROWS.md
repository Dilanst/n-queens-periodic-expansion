# From the certificate to the paper

This file accompanies the directory `certificate`, which contains the programs of Appendix J and their results. It says which
integral of the paper each row of `rows.txt` encloses, and it updates the references that the files make to an earlier
version of the text. Equation and table numbers are those of *A periodic asymptotic expansion for the n-queens problem*.

## References inside the certificate

The comments of four files mention working notes that are not distributed, and use the numbers of their formulas. The
formulas are these.

| File | In the comments | In the paper |
|---|---|---|
| `t1.h` | `T1.md` | (44), with its five terms |
| `t1.h` | (7), (8), (10), (11), (12)–(14), (15) | (48), (49), (50), (51), (52)–(54), (56) |
| `resto.h` | `RESTO.md`, (16) | (72) |
| `resto.h` | (7), (8), (12), (13) | (62), (63), (67), (68) |
| `obli.h` | `RESTO.md`, (7) | (62) |
| `sources.h` | `RESTO`, (15) and (16) | (71) and (72) |
| `sources.h` | `PROYECCION`, section 2 | the proof of (80) |

The result of the calculation in `sources.h` is (81), in the form (87). The function `innerTrace` of
`obli.h`, lines 40 to 53, is not called by any row.

## The 49 rows

The variables are those of the paper. “Volume” is the volume of the domain inside the unit cube of the program; it is one
when the integral is over the whole cube. All the formulas are taken at z = 1. The factor is the one that multiplies the
integrand in the program, after the symmetries and the changes of variable have been used.

| No. | Row | Program | Term of the paper | Substitution and domain | Volume | Factor |
|---|---|---|---|---|---|---|
| 1 | `T1_raices` | t1.h 25–36, 96–98 | (48) | c in [0,1] | 1 | 1/2, with weight w² |
| 2 | `T1_una_cubo` | t1.h 39–52, 101–104 | Table 7, row 1 | c, s, d in [0,1] | 1 | as printed, times −2w²p |
| 3 | `T1_una_R` | t1.h 105–108 | Table 7, row 2 | s = 0 | 1 | as printed, times −2w²p |
| 4 | `T1_una_directa` | t1.h 109–113 | Table 7, row 3 | s = 1+d−c, d ≤ c; Jacobian 1 | 1/2 | as printed, times −2w²p |
| 5 | `T1_una_A` | t1.h 114–118 | Table 7, row 4 | s = c−d, d ≤ c; Jacobian 1 | 1/2 | as printed, times −2w²p |
| 6 | `T1_una_igual` | t1.h 119–122 | Table 7, row 5 | s = 0, d = c; two identities | 1 | as printed, times −2w²p |
| 7 | `T1_una_doble` | t1.h 123–127 | Table 7, row 6 | s = 1/2, d = c−1/2, c ≥ 1/2; determinant 2 | 1/2 | as printed, times −2w²p |
| 8 | `T1_dist_vol` | t1.h 55–60, 130–133 | the display after (50), integral 1 | none | 1 | 1/2 |
| 9 | `T1_dist_simple` | t1.h 134–138 | the same, integrals 2 and 3 together | r = q and r = 1−q, where q = abs(c−d) | 1 | −1/2 each |
| 10 | `T1_dist_doble` | t1.h 139–142 | the same, integral 4 | r = 1/2, d = c+1/2, c ≤ 1/2 | 1/2 | 1/2 |
| 11 | `T1_centro_O_vol` | t1.h 16–18, 145–148 | (51), integral 1 | none | 1 | 1/2 |
| 12 | `T1_centro_O_igual` | t1.h 149–151 | (51), integral 2 | Y = X | 1 | −3/2 |
| 13 | `T1_centro_C_vol_D` | cubo.cpp 34–39; t1.h 154–156 | Table 8, row 1, j = D | reduced form of Appendix J, on the product of two simplices | 1/4 | 2, after the reduction |
| 14 | `T1_centro_C_vol_A` | cubo.cpp 34–39; t1.h 157–159 | Table 8, row 1, j = A | reduced form of Appendix J, on the product of two simplices | 1/4 | 2, after the reduction |
| 15 | `T1_centro_C_R` | t1.h 63–71, 160–163 | Table 8, row 2, j = D and A | s = r | 1 | −1 |
| 16 | `T1_centro_C_C` | t1.h 164–167 | Table 8, row 3, j = D and A | d = c | 1 | −1 |
| 17 | `T1_centro_C_A` | t1.h 168–174 | Table 8, row 4, j = D | d = r+c−s | 2/3 | −1 |
| 18 | `T1_centro_C_igual` | t1.h 175–178 | Table 8, row 5 | Y = X | 1 | 3 for j = D, 1 for j = A |
| 19 | `T1_centro_C_doble_D` | t1.h 84–93, 181–183 | Table 9, row 1 | d = s−h, h = 1+r−c | 1/6 | 1 |
| 20 | `T1_centro_C_doble_A` | t1.h 184–186 | Table 9, row 2 | d = 1+h−s, h = c−r | 1/3 | 1 |
| 21 | `T1_centro_C_doble_D_A` | t1.h 187–192 | Table 9, row 3 | s = r+1/2, d = c−1/2; determinant 2 | 1/4 | −1/2 |
| 22 | `T1_centro_C_doble_A_R` | t1.h 193–198 | Table 9, row 4 | s = r, d = 1+c−2r | 1/4 | −1 |
| 23 | `T1_centro_C_doble_A_C` | t1.h 199–203 | Table 9, row 5 | s = 1−r, d = c | 1/2 | −1 |
| 24 | `T1_centro_C_doble_A_igual` | t1.h 204–208 | Table 9, row 6 | r = s = 1/2, d = c | 1/2 | 1/2 |
| 25 | `resto_P_C` | resto.h 10–20, 46–50 | P₁(pW) in (72), first integral of P in (63) | X = (0,c); Y = 0 in W | 1 | 1 |
| 26 | `resto_P_DA` | resto.h 51–54 | P₁(pW), second integral, without the double delta | Y = 0 in W | 1 | 1 |
| 27 | `resto_P_DA_dd` | resto.h 55–60 | P₁(pW), second integral, double delta of (62) | r = 1/2, c = 1/2+t, t = v/2; Y = 0 in W | 1 | 1/4: 1/2 from δ(2r−1) and 1/2 from dc |
| 28 | `resto_K_C` | resto.h 61–63 | K₁(Z), first integral of K in (63) | Z = 0 | 1 | vanishes |
| 29 | `resto_K_D` | resto.h 64–67 | K₁(Z), second integral of K in (63) | Z = 0 | 1 | vanishes |
| 30 | `resto_J0J1` | resto.h 27–29, 68–71 | third term of (72) | none | 1 | 1/2 |
| 31 | `resto_T2_id` | resto.h 72–76 | fourth term of (72) | none | 1 | −1, for the two orders i ≠ j |
| 32 | `resto_T2_C` | resto.h 80–83 | (67), line 1; line 1 of (62) | none | 1 | 2 |
| 33 | `resto_T2_C_d0` | resto.h 84–89 | (67), line 1; line 2 of (62) | t = −X_D > 0 | 1/2 | −2 |
| 34 | `resto_T2_C_d1` | resto.h 90–95 | (67), line 1; line 3 of (62) | t = X_A > 0 | 1/2 | −2 |
| 35 | `resto_T2_C_dd` | resto.h 96–100 | (67), line 1; line 4 of (62) | r = 1/2, t = c−1/2 | 1 | 1/2: 2 times 1/4 |
| 36 | `resto_T2_D1_d` | resto.h 35–38, 103–105 | (67), line 2, delta of F | x = 1−c | 1 | 4 |
| 37 | `resto_T2_D1` | resto.h 106–109 | (67), line 2, term −G of F | x = 2v−1, dx = 2dv | 1 | −8 |
| 38 | `resto_T2_D2` | resto.h 113–118 | (67), line 3, without the double delta, i = D and A | x = 2v−1, dx = 2dv | 1 | −8 |
| 39 | `resto_T2_D2_DD_dd` | resto.h 119–124 | (67), line 3, double delta, i = D | x = X_D−1, X_D > 0 | 1/2 | −4 |
| 40 | `resto_T2_D2_DA_dd` | resto.h 125–130 | (67), line 3, double delta, i = A | x = −X_A, X_A > 0 | 1/2 | −4 |
| 41 | `resto_T3_O` | resto.h 40–42, 134–137 | (68), line 1, without the double delta | dx dy = 4 du dv | 1 | 16: 2, times 2 by reflection, times 4 |
| 42 | `resto_T3_O_dd` | resto.h 138–140 | (68), line 1, double delta | x = −t; y = 1−t (D), y = t (A) | 1 | 4 |
| 43 | `resto_T3_C` | resto.h 141–144 | (68), line 2, term GG | dx = 2dv | 1 | −8: −2, times 2 by reflection, times 2 |
| 44 | `resto_T3_C_d` | resto.h 145–149 | (68), line 2, the two terms with one delta | x = −c and x = 1−c | 1 | 4 |
| 45 | `resto_T3_repetida` | resto.h 150–153 | (68), line 3 | none | 1 | −2 |
| 46 | `src_K` | sources.h 236–241, 269–270, 288–290 | (87), line 1 | none | 1 | as printed |
| 47 | `src_regular` | sources.h 248–274, 280–285, 291–294 | (87), line 2 | none | 1 | −2 |
| 48 | `src_bordes` | sources.h 246, 276, 295–297 | (87), line 3, ends | r = 0 | 1 | −4λ₀ |
| 49 | `src_centro` | sources.h 246, 277, 298–300 | (87), line 3, midpoint | r = 1/2 | 1 | −2λ_m |

Rows 1 to 24 cover (44), rows 25 to 45 cover (72) with Y = Z = 0, and rows 46 to 49 are the number S of
(81) in the form (87). No term is repeated and none is missing.

In rows 2, 4, 5 and 7, in rows 25, 44 and 48, and in part of row 37, a direct crossing lies on the boundary of the board
along the whole section. The program takes there its full interior value, as the paper prescribes.

## What the certificate does not test

The programs do not test that the cells of a row cover its domain. This is checked in `certificate_checks`. They do not test
either that the integrands and the input kernels are those of the paper. This has to be verified by reading the functions
listed above, together with the following ones.

| Function | What it evaluates |
|---|---|
| `density`, `strip` in `mean.cpp` | the density p and the kernel S of (73) |
| `ko` in `tri.h` | the kernel K of (73) |
| `V`, `U` in `cubo.cpp`, lines 10 to 26 | V, and U by (78) and (79) |
| `G` in `cubo.cpp`, line 27 | the function G of (47) |
| `L` in `cubo.cpp`, lines 28 to 31, and `setup` in `obli.h`, lines 10 to 38 | the regular part S_j of (55) |
| `mean4` in `cubo.cpp`, lines 34 to 39 | the reduced form of the four-dimensional integral, Appendix J |
