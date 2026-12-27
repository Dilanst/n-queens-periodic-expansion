import ReinasFormulas.FondoTresB

/-! # Los dos números de la integral axial: b₆ = −37427/414720 y el momento marcado 269/3072 -/
namespace ReinasTercero.FondoTres
open Finset PowerSeries ReinasMarca
open ReinasC2Filas.Momentos (L a1 a2 a3 a4)
open ReinasC2Conjunto.Marca (escalaW)
noncomputable section
set_option maxHeartbeats 2000000

theorem ft_a5 : coeff PolVW 5 accionVW = escP ((7:ℝ)⁻¹) * L 7 := by
  rw [accionVW,map_add,lado,coeff_mk,lado,coeff_mk]
  norm_num [L]
  ring

theorem ft_a6 : coeff PolVW 6 accionVW = -(escP ((8:ℝ)⁻¹) * L 8) := by
  rw [accionVW,map_add,lado,coeff_mk,lado,coeff_mk]
  norm_num [L]
  ring

theorem ft_seis : wick (ft_e 6) = -37427/414720 := by
  have h : ((720:ℕ):PolVW) * ft_e 6 =
      escP ((3:ℝ)⁻¹^6) * L 3^6 - (30:ℕ)*(escP ((3:ℝ)⁻¹^4*(4:ℝ)⁻¹) * (L 3^4*L 4)) +
      (180:ℕ)*(escP ((3:ℝ)⁻¹^2*(4:ℝ)⁻¹^2) * (L 3^2*L 4^2)) - (120:ℕ)*(escP ((4:ℝ)⁻¹^3) * L 4^3) +
      (120:ℕ)*(escP ((3:ℝ)⁻¹^3*(5:ℝ)⁻¹) * (L 3^3*L 5)) -
      (720:ℕ)*(escP ((3:ℝ)⁻¹*(4:ℝ)⁻¹*(5:ℝ)⁻¹) * (L 3*L 4*L 5)) + (360:ℕ)*(escP ((5:ℝ)⁻¹^2) * L 5^2) -
      (360:ℕ)*(escP ((3:ℝ)⁻¹^2*(6:ℝ)⁻¹) * (L 3^2*L 6)) + (720:ℕ)*(escP ((4:ℝ)⁻¹*(6:ℝ)⁻¹) * (L 4*L 6)) +
      (720:ℕ)*(escP ((3:ℝ)⁻¹*(7:ℝ)⁻¹) * (L 3*L 7)) - (720:ℕ)*(escP ((8:ℝ)⁻¹) * L 8) := by
    rw [ft_e6]
    unfold ft_a
    rw [a1,a2,a3,a4,ft_a5,ft_a6]
    simp only [map_mul,map_pow]
    ring
  have k := congrArg wick h
  simp only [wick_suma,wick_resta,wick_nat,escalaW,ft_m333333,ft_m33334,ft_m3344,ft_m444,ft_m3335,ft_m345,
    ft_m55,ft_m336,ft_m46,ft_m37,ft_m8] at k
  norm_num at k
  linarith

theorem ft_marcado : wick (varV * ft_e 5) = 269/3072 := by
  have h : ((120:ℕ):PolVW) * (varV * ft_e 5) =
      escP ((3:ℝ)⁻¹^5) * (varV*(L 3^5)) - (20:ℕ)*(escP ((3:ℝ)⁻¹^3*(4:ℝ)⁻¹) * (varV*(L 3^3*L 4))) +
      (60:ℕ)*(escP ((3:ℝ)⁻¹*(4:ℝ)⁻¹^2) * (varV*(L 3*L 4^2))) +
      (60:ℕ)*(escP ((3:ℝ)⁻¹^2*(5:ℝ)⁻¹) * (varV*(L 3^2*L 5))) -
      (120:ℕ)*(escP ((4:ℝ)⁻¹*(5:ℝ)⁻¹) * (varV*(L 4*L 5))) -
      (120:ℕ)*(escP ((3:ℝ)⁻¹*(6:ℝ)⁻¹) * (varV*(L 3*L 6))) + (120:ℕ)*(escP ((7:ℝ)⁻¹) * (varV*(L 7))) := by
    rw [mul_left_comm,ft_e5]
    unfold ft_a
    rw [a1,a2,a3,a4,ft_a5]
    simp only [map_mul,map_pow]
    ring
  have k := congrArg wick h
  simp only [wick_suma,wick_resta,wick_nat,escalaW,ft_mv33333,ft_mv3334,ft_mv344,ft_mv335,
    ft_mv45,ft_mv36,ft_mv7] at k
  norm_num at k
  linarith

/-- Los mismos números en la notación de las listas de nudos. -/
theorem ft_b6 : ReinasC2Conjunto.Marca.suma ReinasC2Conjunto.Marca.bruto 6 = -37427/414720 := by
  have h := ReinasC2Conjunto.Marca.sin 3
  simp only [ReinasComponentes.brutoW,pow_zero,mul_one,leeW,show 2*3 = (6:ℕ) from rfl] at h
  rw [show wick (coeff PolVW 6 (expFis accionVW)) = _ from ft_seis] at h
  exact_mod_cast h.symm

theorem ft_abierta : ReinasC2Campo.Marca.abierta 2 = 269/3072 := by
  have h := ReinasC2Campo.Marca.abreCentro 2
  unfold ReinasC2Campo.Marca.centro at h
  rw [show wick (varV * coeff PolVW (2*2+1) (expFis accionVW)) = _ from ft_marcado] at h
  exact_mod_cast h.symm

/-! ## La parte marcada: V₃ = 9/1024 -/

theorem ft_V3 : ReinasCoste.V 3 (ReinasConjunto.torresLazos 1) = 9/1024 := by
  have h := ReinasC2Conjunto.Marca.sinSitios 3 2 (by decide) (by decide)
  have h1 := ReinasC2Comparacion.escala.mpr ReinasC2Conjunto.Marca.saldoEntero
  have b1 := ReinasC2Conjunto.Marca.sin 1
  have b2 := ReinasC2Conjunto.Marca.sin 2
  rw [show 2*1 = (2:ℕ) from rfl,ReinasC2Filas.Momentos.sumaUno] at b1
  rw [show 2*2 = (4:ℕ) from rfl,ReinasC2Filas.Momentos.sumaDos] at b2
  simp only [sum_range_succ,sum_range_zero,ft_abierta] at h
  norm_num [ReinasComponentes.brutoInicial,b1,b2,h1,show ReinasC2Campo.Marca.firma 0 = 0 from rfl,
    show ReinasC2Campo.Marca.firma 1 = 3/8 from rfl] at h
  have h3 : ReinasC2Campo.Marca.firma 3 = 9/1024 := by linear_combination -h
  change ((∑ d ∈ ReinasC2Campo.Marca.nudos 3, ReinasPuente.Fondo.escalar d : ℝ) : ℂ) = 9/1024 at h3
  rw [ReinasC2Campo.Marca.escalarV]
  exact Complex.ofReal_injective (by rw [h3]; norm_num)

end
end ReinasTercero.FondoTres
#print axioms ReinasTercero.FondoTres.ft_V3
