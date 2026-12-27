import ReinasC2Respuesta.Fuente
import ReinasC2Respuesta.Red

/-! A orden de sitio uno, el producto de las masas en las dos
direcciones axiales libres desaparece por los márgenes. El coste
sólo depende de las parejas vetadas y de cuántos ejes llevan. -/
namespace ReinasC2Respuesta.Compresion
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open ReinasC2Conjunto.Pares
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

open Fuente

theorem margen (i : ℕ) (hi : i ∈ L) (k : ℕ) :
    (∑ e ∈ activos n D L, if i ∈ e then amplitud Y k e else 0) = 0 := by
  rw [← sum_filter]
  simp only [amplitud,← mul_sum,ReinasC2Campo.Marca.margen Y i hi k,mul_zero]

theorem axial (k : ℕ) :
    (∑ e ∈ activos n D L, if Fuente.cuenta R e = 1 then amplitud Y k e else 0) = 0 := by
  calc
    _ = ∑ e ∈ activos n D L, ∑ i ∈ R, if i ∈ e then amplitud Y k e else 0 := by
      refine sum_congr rfl fun e he => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]
      have h : Fuente.cuenta R e ≤ 1 := (Y.H.ejes e he).2
      change _ = (Fuente.cuenta R e : ℂ) * _
      rcases Nat.eq_zero_or_pos (Fuente.cuenta R e) with ha|ha
      · simp [ha]
      · simp [show Fuente.cuenta R e = 1 by omega]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun i hi => margen Y i (Y.H.filas hi) k

def marcaNormal (h : ℕ) := Fuente.escala * (fact h - Fuente.normal h)
def fondoU := Fuente.normal 2 - Fuente.normal 1 * Fuente.normal 1
def fondoV := Fuente.escala * (fact 2 - 1 + (Fuente.normal 1-1)*(Fuente.normal 1-1) - fondoU)

def comun (F : ℕ → Aux) (B : Aux) (n : ℕ) (D L R : Finset ℕ) (e z : At) : Aux :=
  (if Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1 then B else 0) -
  if juntos n D L e z then 0 else F (Fuente.cuenta R e + Fuente.cuenta R z)

include Y in
theorem unifica (e z : At) (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    covU n D L R e z = comun Fuente.normal fondoU n D L R e z ∧
    covV n D L R e z = comun marcaNormal fondoV n D L R e z := by
  have h : Fuente.cuenta R e ≤ 1 := (Y.H.ejes e he).2
  have k : Fuente.cuenta R z ≤ 1 := (Y.H.ejes z hz).2
  have a : Fuente.cuenta R e = 0 ∨ Fuente.cuenta R e = 1 := by omega
  have b' : Fuente.cuenta R z = 0 ∨ Fuente.cuenta R z = 1 := by omega
  unfold covV covU comun brutoPar
  rcases a with ha|ha <;> rcases b' with hb|hb <;> by_cases h' : juntos n D L e z <;>
    simp [ha,hb,h',normalCero,marcaNormal,factUno (show 0 ≤ 1 by decide),
      factUno (show 1 ≤ 1 by decide),fondoV,fondoU] <;> ring

def peso (q k i : ℕ) : ℂ :=
  Red.proyecta Y k i fun e z =>
    if juntos n D L e z then 0 else if Fuente.cuenta R e + Fuente.cuenta R z = q then 1 else 0

def valor (F : ℕ → Aux) (k i g : ℕ) : ℂ :=
  -(peso Y 0 k i * PowerSeries.coeff ℂ g (F 0) +
    peso Y 1 k i * PowerSeries.coeff ℂ g (F 1) +
    peso Y 2 k i * PowerSeries.coeff ℂ g (F 2))

theorem elimina (k i : ℕ) (v : ℂ) :
    Red.proyecta Y k i (fun e z => if Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1 then v else 0) = 0 := by
  unfold Red.proyecta
  refine sum_eq_zero fun e _ => ?_
  rw [← mul_sum]
  by_cases he : Fuente.cuenta R e = 1
  · have t := congrArg (fun c : ℂ => c*v) (axial Y i)
    dsimp only at t
    simp only [sum_mul,ite_mul,zero_mul] at t
    simp only [he,true_and,mul_ite,mul_zero,t]
  · simp [he]

theorem comprime (F : ℕ → Aux) (B : Aux) (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => PowerSeries.coeff ℂ g (comun F B n D L R e z)) =
      valor Y F k i g := by
  have t := elimina Y k i (PowerSeries.coeff ℂ g B)
  rw [← zero_add (valor Y F k i g),← t]
  simp only [Red.proyecta,valor,peso,sum_mul,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  have h : Fuente.cuenta R e + Fuente.cuenta R z ≤ 2 := Nat.add_le_add (Y.H.ejes e he).2 (Y.H.ejes z hz).2
  unfold comun
  rw [map_sub]
  by_cases hh : juntos n D L e z
  · by_cases hu : Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1 <;> simp [hh,hu]
  have tr : Fuente.cuenta R e + Fuente.cuenta R z = 0 ∨ Fuente.cuenta R e + Fuente.cuenta R z = 1 ∨ Fuente.cuenta R e + Fuente.cuenta R z = 2 := by omega
  rcases tr with h'|h'|h' <;>
    by_cases hu : Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1 <;> simp [hh,hu,h'] <;> ring

theorem fuenteU (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => lee (ReinasC2Conjunto.Pares.ordinaria Y e z) 0 g) = valor Y Fuente.normal k i g := by
  rw [← comprime Y Fuente.normal fondoU]
  unfold Red.proyecta
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  dsimp only
  rw [toma,evalU Y e z he hz,(unifica Y e z he hz).1]

theorem fuenteV (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => lee (ReinasC2Conjunto.Pares.marcada Y e z) 0 g) = valor Y marcaNormal k i g := by
  rw [← comprime Y marcaNormal fondoV]
  unfold Red.proyecta
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  dsimp only
  rw [toma,evalV Y e z he hz,(unifica Y e z he hz).2]

theorem solo (G : At → At → Dos) (F : Respuesta) (g : ℕ) :
    lado Y G F 1 g =
      Red.proyecta Y 0 0 (fun e z => lee (G e z) 0 g) - red Y F 0 1 g := by
  rw [ReinasC2Conjunto.Pares.uno]
  simp only [mul_sub,mul_sum,sum_sub_distrib,Red.proyecta,ReinasC2Conjunto.Pares.red]

theorem cotejoU (hN : 1 < ordenInsercion J n) (g : ℕ) :
    lado Y (ReinasC2Conjunto.Pares.ordinaria Y) (redU Y 1 g) 1 g =
      valor Y Fuente.normal 0 0 g - Red.proyecta Y 0 0 (Red.nucleoU Y g) := by
  rw [solo,fuenteU,Red.paresU Y hN g]

theorem cotejoV (hN : 1 < ordenInsercion J n) (g : ℕ) :
    lado Y (ReinasC2Conjunto.Pares.marcada Y) (redV Y 1 g) 1 g =
      valor Y marcaNormal 0 0 g - Red.proyecta Y 0 0 (Red.nucleoV Y g) := by
  rw [solo,fuenteV,Red.paresV Y hN g]

end
end ReinasC2Respuesta.Compresion
