import ReinasC2Articulo
/-! Coeficientes de la parte ordinaria de la integral axial de enlace.tex
antes del logaritmo. Los momentos se evalúan en el funcional de la biblioteca. -/
namespace ReinasC2Filas.Momentos
open Finset ReinasMarca PowerSeries
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000

theorem mono {R : Type} [CommRing R] (v a : R) (n : ℕ) :
    gaussFormal v (Polynomial.C a * Polynomial.X ^ n) = momentoG v n * a := by
  rw [Polynomial.C_mul_X_pow_eq_monomial,gauss_monomio]

theorem potenciaW (i j : ℕ) :
    wick (varV ^ i * varW ^ j) = momentoG (1/4:ℝ) i * momentoG (1/2:ℝ) j := by
  have he (k : ℕ) : momentoG (Polynomial.C (1/4:ℝ)) k =
      Polynomial.C (momentoG (1/4:ℝ) k) := by
    induction k using Nat.twoStepInduction with
    | zero => simp [momentoG]
    | one => simp [momentoG]
    | more k ih _ => simp [momentoG, show momentoG (Polynomial.C (4:ℝ)⁻¹) k = Polynomial.C (momentoG (4:ℝ)⁻¹ k) by simpa using ih]
  rw [wick,mul_comm,varV,varW,← map_pow,mono,he,mono,mul_comm]

def L (k : ℕ) := (varV + varW)^k + (varV - varW)^k

theorem momento4 : wick (L 4) = 27/8 := by
  have h : L 4 =
      (2:ℕ) * (varV ^ 4 * varW ^ 0) +
      (12:ℕ) * (varV ^ 2 * varW ^ 2) +
      (2:ℕ) * (varV ^ 0 * varW ^ 4) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem momento33 : wick (L 3 * L 3) = 159/16 := by
  have h : L 3 * L 3 =
      (4:ℕ) * (varV ^ 6 * varW ^ 0) +
      (24:ℕ) * (varV ^ 4 * varW ^ 2) +
      (36:ℕ) * (varV ^ 2 * varW ^ 4) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem momento6 : wick (L 6) = 405/32 := by
  have h : L 6 =
      (2:ℕ) * (varV ^ 6 * varW ^ 0) +
      (30:ℕ) * (varV ^ 4 * varW ^ 2) +
      (30:ℕ) * (varV ^ 2 * varW ^ 4) +
      (2:ℕ) * (varV ^ 0 * varW ^ 6) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem momento35 : wick (L 3 * L 5) = 3555/64 := by
  have h : L 3 * L 5 =
      (4:ℕ) * (varV ^ 8 * varW ^ 0) +
      (52:ℕ) * (varV ^ 6 * varW ^ 2) +
      (140:ℕ) * (varV ^ 4 * varW ^ 4) +
      (60:ℕ) * (varV ^ 2 * varW ^ 6) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem momento44 : wick (L 4 * L 4) = 4953/64 := by
  have h : L 4 * L 4 =
      (4:ℕ) * (varV ^ 8 * varW ^ 0) +
      (48:ℕ) * (varV ^ 6 * varW ^ 2) +
      (152:ℕ) * (varV ^ 4 * varW ^ 4) +
      (48:ℕ) * (varV ^ 2 * varW ^ 6) +
      (4:ℕ) * (varV ^ 0 * varW ^ 8) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem momento334 : wick (L 3 * L 3 * L 4) = 48465/128 := by
  have h : L 3 * L 3 * L 4 =
      (8:ℕ) * (varV ^ 10 * varW ^ 0) +
      (96:ℕ) * (varV ^ 8 * varW ^ 2) +
      (368:ℕ) * (varV ^ 6 * varW ^ 4) +
      (480:ℕ) * (varV ^ 4 * varW ^ 6) +
      (72:ℕ) * (varV ^ 2 * varW ^ 8) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem momento3333 : wick (L 3 * L 3 * L 3 * L 3) = 703755/256 := by
  have h : L 3 * L 3 * L 3 * L 3 =
      (16:ℕ) * (varV ^ 12 * varW ^ 0) +
      (192:ℕ) * (varV ^ 10 * varW ^ 2) +
      (864:ℕ) * (varV ^ 8 * varW ^ 4) +
      (1728:ℕ) * (varV ^ 6 * varW ^ 6) +
      (1296:ℕ) * (varV ^ 4 * varW ^ 8) := by
    unfold L
    push_cast
    ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]
theorem a1 : coeff PolVW 1 accionVW = (escP ((3:ℝ)⁻¹) * L 3) := by
  rw [accionVW,map_add,lado,coeff_mk,lado,coeff_mk]
  norm_num [L]
  <;> ring

theorem a2 : coeff PolVW 2 accionVW = -(escP ((4:ℝ)⁻¹) * L 4) := by
  rw [accionVW,map_add,lado,coeff_mk,lado,coeff_mk]
  norm_num [L]
  <;> ring

theorem a3 : coeff PolVW 3 accionVW = (escP ((5:ℝ)⁻¹) * L 5) := by
  rw [accionVW,map_add,lado,coeff_mk,lado,coeff_mk]
  norm_num [L]
  <;> ring

theorem a4 : coeff PolVW 4 accionVW = -(escP ((6:ℝ)⁻¹) * L 6) := by
  rw [accionVW,map_add,lado,coeff_mk,lado,coeff_mk]
  norm_num [L]
  <;> ring

theorem potencia (k n : ℕ) : coeff PolVW n (accionVW ^ (k+1)) =
    ∑ i ∈ range (n+1), coeff PolVW i (accionVW ^ k) * coeff PolVW (n-i) accionVW := by
  rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem termino (n : ℕ) : coeff PolVW n (expFis accionVW) =
    ∑ i ∈ range (n+1), escP ((i.factorial:ℝ)⁻¹) * coeff PolVW n (accionVW ^ i) := by
  rw [expFis,coeff_mk,parcialExp,map_sum]
  exact sum_congr rfl fun i _ => coeff_C_mul _ _ _

theorem uno :
    wick (coeff PolVW 2 (expFis accionVW)) = -7/24 := by
  have h : coeff PolVW 2 (expFis accionVW) =
      -(escP ((4:ℝ)⁻¹) * L 4) +
      escP ((2:ℝ)⁻¹) * (escP ((3:ℝ)⁻¹) * (escP ((3:ℝ)⁻¹) * (L 3 * L 3))) := by
    rw [termino]
    norm_num [Finset.sum_range_succ,potencia,coeff_zero_eq_constantCoeff_apply,
      inicialAccion,coeff_one,a1,a2,Nat.factorial,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    <;> ring
  rw [h]
  simp only [wick_suma,wick_menos,ReinasC2Conjunto.Marca.escalaW,momento4,momento33]
  norm_num

theorem dos :
    wick (coeff PolVW 4 (expFis accionVW)) = 193/1152 := by
  have h : coeff PolVW 4 (expFis accionVW) =
      -(escP ((6:ℝ)⁻¹) * L 6) +
      escP ((2:ℝ)⁻¹) * ((2:ℕ) * (escP ((3:ℝ)⁻¹) * (escP ((5:ℝ)⁻¹) * (L 3 * L 5))) +
        escP ((4:ℝ)⁻¹) * (escP ((4:ℝ)⁻¹) * (L 4 * L 4))) +
      -(escP ((6:ℝ)⁻¹) * ((3:ℕ) * (escP ((3:ℝ)⁻¹) * (escP ((3:ℝ)⁻¹) *
        (escP ((4:ℝ)⁻¹) * (L 3 * L 3 * L 4)))))) +
      escP ((24:ℝ)⁻¹) * (escP ((3:ℝ)⁻¹) * (escP ((3:ℝ)⁻¹) * (escP ((3:ℝ)⁻¹) *
        (escP ((3:ℝ)⁻¹) * (L 3 * L 3 * L 3 * L 3))))) := by
    rw [termino]
    norm_num [Finset.sum_range_succ,potencia,coeff_zero_eq_constantCoeff_apply,
      inicialAccion,coeff_one,a1,a2,a3,a4,Nat.factorial,pow_succ accionVW,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    <;> ring
  rw [h]
  simp only [wick_suma,wick_menos,wick_nat,ReinasC2Conjunto.Marca.escalaW,
    momento6,momento35,momento44,momento334,momento3333]
  norm_num

theorem sumaUno : ReinasC2Conjunto.Marca.suma ReinasC2Conjunto.Marca.bruto 2 = -7/24 := by
  have h := ReinasC2Conjunto.Marca.sin 1
  simp only [ReinasComponentes.brutoW,pow_zero,mul_one,leeW,show 2*1 = (2:ℕ) from rfl,uno] at h
  exact_mod_cast h.symm

theorem sumaDos : ReinasC2Conjunto.Marca.suma ReinasC2Conjunto.Marca.bruto 4 = 193/1152 := by
  have h := ReinasC2Conjunto.Marca.sin 2
  simp only [ReinasComponentes.brutoW,pow_zero,mul_one,leeW,show 2*2 = (4:ℕ) from rfl,dos] at h
  exact_mod_cast h.symm

end
end ReinasC2Filas.Momentos
