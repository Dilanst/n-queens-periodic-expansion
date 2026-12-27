import ReinasDiscos.Catalogo

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}

open PowerSeries

/-- Completa la recurrencia en h=0 por integración por partes, sin
    introducir potencias negativas de la densidad. -/
theorem inicioCentro (g : ℕ) :
    momento 0 g = leeW (2*g) (expFis accionVW * centroVW) := by
  have he : X*(dv (expFis accionVW) - C PolVW (4*varV)*expFis accionVW) =
      2 * (integrando 0 - expFis accionVW * centroVW) := by
    rw [dvExpFis inicialAccion, map_mul,map_ofNat]
    calc
      _ = expFis accionVW * (X*(dv accionVW - 4*C PolVW varV)) := by ring
      _ = _ := by rw [dAccion,integrando,pow_one]; ring
  have h := ibpSerie (expFis accionVW) (2*g)
  rw [he,show (2:Formal) = ((2:ℕ):Formal) by simp,leeNat,ReinasMarca.leeResta] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

/-- Con el contacto incluido, basta multiplicar la densidad sin marca
    por el centro. Vale también cuando el soporte está vacío. -/
theorem contactoCentro (h g : ℕ) :
    ReinasOperador.marca momento h g =
      leeW (2*g) (expFis accionVW * centroVW * inversoVW^h) := by
  cases h with
  | zero =>
    rw [pow_zero,mul_one,← inicioCentro]
    cases g <;> simp [ReinasOperador.marca]
  | succ h => exact recurrencia h g

theorem diferenciaCentro (h g : ℕ) :
    diferenciaW h g =
      (leeW (2*g) (PowerSeries.X*(C PolVW varV*(expFis accionVW * inversoVW^h))) : ℂ) := by
  rw [diferenciaW,contactoCentro,brutoW,← Complex.ofReal_sub,← ReinasMarca.leeResta]
  apply congrArg (fun F : Formal => (leeW (2*g) F:ℂ))
  rw [centroVW,eje]
  ring

theorem wickV2 : wick (varV^2) = 1/4 := by
  rw [wick,varV,Polynomial.X_pow_eq_monomial,gauss_monomio]
  simp [momentoG,gauss_constante]

theorem wickV4 : wick (varV^4) = 3/16 := by
  rw [wick,varV,Polynomial.X_pow_eq_monomial,gauss_monomio]
  simp only [momentoG,Nat.cast_ofNat,Nat.cast_zero,zero_add,mul_one]
  have eq : Polynomial.C (1/4:ℝ)* (2+1) * Polynomial.C (1/4:ℝ) =
      Polynomial.C (3/16:ℝ) := by
    rw [← map_one (Polynomial.C : ℝ →+* Polynomial ℝ),
      ← map_ofNat (Polynomial.C : ℝ →+* Polynomial ℝ) 2,← map_add,← map_mul,← map_mul]
    norm_num
  rw [eq,gauss_constante]

theorem wickMixto : wick (varW^2 * varV^2) = 1/8 := by
  rw [wick,varW,varV,← map_pow,Polynomial.C_mul_X_pow_eq_monomial,gauss_monomio]
  simp only [momentoG,Nat.cast_zero,zero_add,mul_one]
  rw [Polynomial.C_mul_X_pow_eq_monomial,gauss_monomio]
  norm_num [momentoG]

theorem leePrimeroExp :
    coeff PolVW 1 (expFis accionVW) = coeff PolVW 1 accionVW := by
  rw [expFis,coeff_mk,parcialExp,sum_range_succ,sum_range_succ,sum_range_zero]
  simp [esc,escP,coeff_one]

theorem tripleLado (p : PolVW) :
    3 * coeff PolVW 1 (ReinasMarca.lado p) = p^3 := by
  have ht : (3:PolVW) * escP (3:ℝ)⁻¹ = 1 := by
    rw [← map_ofNat escP 3,← map_mul]; norm_num
  rw [ReinasMarca.lado,coeff_mk]
  change (3:PolVW) * -(escP ((↑(0+3:ℕ):ℝ)⁻¹) * (-p)^3) = _
  rw [Nat.zero_add,Nat.cast_ofNat]
  calc
    _ = (3 * escP (3:ℝ)⁻¹) * p^3 := by ring
    _ = _ := by rw [ht,one_mul]

theorem primeroWick (h : ℕ) :
    wick (varV * coeff PolVW 1 (expFis accionVW * inversoVW^h)) =
      3/8 - (h:ℝ)/2 := by
  have hi : coeff PolVW 1 inversoVW = -2*varV := by
    rw [inversoVW,coeff_one_mul,invInicial,invInicial,invEje,invEje,coeff_mk,coeff_mk]
    ring
  have hc : constantCoeff PolVW inversoVW = 1 := by
    rw [inversoVW,map_mul,invInicial,invInicial,one_mul]
  have he : 3 * coeff PolVW 1 (expFis accionVW) =
      2*varV^3 + 6*varW^2*varV := by
    rw [leePrimeroExp,accionVW,map_add,mul_add,tripleLado,tripleLado];ring
  have hh : 3 * (varV * coeff PolVW 1 (expFis accionVW * inversoVW^h)) =
      2 * varV^4 + 6 * (varW^2*varV^2) - 6 * ((h:PolVW)*varV^2) := by
    rw [coeff_one_mul,map_pow,hc,one_pow,expInicial,coeff_one_pow,hc,one_pow,hi]
    calc
      _ = varV * (3 * coeff PolVW 1 (expFis accionVW)) - 6 * ((h:PolVW)*varV^2) := by ring
      _ = _ := by rw [he];ring
  have h₃ (p : PolVW) : wick (3*p) = 3*wick p := by simpa using wick_nat 3 p
  have h₂ (p : PolVW) : wick (2*p) = 2*wick p := by simpa using wick_nat 2 p
  have h₆ (p : PolVW) : wick (6*p) = 6*wick p := by simpa using wick_nat 6 p
  have e := congrArg wick hh
  rw [h₃,wick_resta,wick_suma,h₂,h₆,h₆,wick_nat,wickV2,wickV4,wickMixto] at e
  linarith

theorem valorUno (h : ℕ) : diferenciaW h 1 = 3/8 - (h:ℂ)/2 := by
  rw [diferenciaCentro,leeW,show (2*1:ℕ)=1+1 by rfl,coeff_succ_X_mul,
    coeff_C_mul,primeroWick]
  push_cast
  ring

theorem dosMomentos (b : Serie2) (a : ℕ) :
    marcaWick b a 1 =
      3/8 * transformada b a 0 - 1/2 * transformada b a 1 := by
  rw [marcaUno,valorUno,valorUno,Nat.cast_zero,Nat.cast_one]
  ring

end
end ReinasDiscos
