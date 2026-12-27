# Two additional checks of the certificate

These programs and results accompany Appendix J of *A periodic asymptotic expansion for the n-queens problem*.
They do not change any file of `../certificate`. They use no value of Q(n) and no fitted number.

## 1. The same computation under Linux

The certificate was computed under Windows with the Microsoft compiler. The same programs were compiled and run under Linux
with g++ 13.3, Python 3 and NumPy, in a copy of the directory.

```sh
cp -r ../certificate work && cd work
python3 -B hinge.py > limites.txt
python3 -B verify_table.py
python3 -B profile_input.py
g++ -O2 -std=c++17 -ffp-contract=off -DDGR=7 mean.cpp -o mean7
g++ -O2 -std=c++17 -ffp-contract=off -DDGR=7 cubo.cpp -o cubo7
./mean7 32 > inverse.txt
sha256sum matrix32_7.bin
./cubo7 32 1 4 128 64 32 32 > rows.txt
python3 -B sumup.py > result.txt
```

The option `-ffp-contract=off` forbids fused products and sums, as the arithmetic of Appendix J requires. The assertions
remain active. The outputs are in `linux/`.

| Test | Result |
|---|---|
| SHA-256 of the intermediate matrix | 905fc6c332d276f47b33a63e5c499a33039b9afa52453a02ccf997ca3878ded9, the reference value |
| Center, radius and number of cells of the 49 rows | Identical to `../certificate/rows.txt`; only the times differ |
| Sum of the rows | PASS: −1.28 < B₂ < −1.01 |

It takes about two and a half minutes on one core.

## 2. The cells cover the domains

The programs of the certificate divide the unit cube into cells, but they do not test that the cells of a row cover its
domain. This is done here in rational arithmetic.

```sh
cp -r ../certificate work2
python3 instrument.py work2
cd work2
g++ -O2 -std=c++17 -ffp-contract=off -DDGR=7 mean.cpp -o mean7
g++ -O2 -std=c++17 -ffp-contract=off -DDGR=7 cubo.cpp -o cubo7
./mean7 32 > inverse.txt
./cubo7 32 1 4 128 64 32 32 > rows.txt 2> signs.txt
python3 ../coverage.py tree.txt > coverage.txt
```

`instrument.py` adds output statements to a copy of `cub.h` and `poly.h`. The numerical part does not change, and the 49 rows
are again identical. The new file `tree.txt` (28 MB, not included) contains the integer plane of every division and the number
of base boxes that reach each cell. `coverage.py` rebuilds every polytope from these planes and verifies the following.

1. The two parts of every division have together the volume of the divided polytope. The volumes of the cells of each row add
   up to exactly one, and the first and second moments are those of the unit cube.
2. The volume and the first and second moments of the cells inside the domain are exactly those of the domain given in the
   paper.
3. The computed volumes, centroids and covariances agree with the exact ones within the errors used in Appendix J.

The result is in `coverage.txt`: 49 rows, 20 952 574 cells, all the equalities hold. The largest relative error of a volume is
2.9·10⁻¹⁶, and the largest error of a centroid or a covariance is 3.4·10⁻¹⁶. The last line of `signs.txt` shows that the
1 625 802 471 signs of affine forms used in the divisions were also evaluated with integers, without a single difference.
