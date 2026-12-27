import ReinasFibras.Lineas
import ReinasFirmada.Simetria

namespace ReinasFibras.Fibra
open Finset Filter Topology MeasureTheory ReinasTaylor ReinasGanancia ReinasOperador
open ReinasEnergia ReinasFirmada ReinasFirmada.Doble
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2500

variable {n : ℕ} {x : Linea} {j : Fin 6} {t : ℝ}

open ReinasExtraccion (nucleoFisicoJ)
open ReinasDoble.Inversa (NucleoL discrepancia integralPar parContinuo defectoPar)
variable {P : Perfil} {N : NucleoL} {y : Linea}

/-- Para una entrada oblicua se elige la salida de paridad contraria.
Sólo importan las elecciones que conservan un enlace. -/
def elige (i k : Fin 6) : Fin 6 :=
  if k.val < 2 ∨ i.val % 2 ≠ k.val % 2 then k else cambiaHoja k

def plegada (N : NucleoL) (i : Fin 6) (y u : Linea) :=
  if i.val < 2 then (1/2:ℝ) * (N.J u y + N.J u (otraCopia y))
  else N.J (elige i u.1,u.2) y

theorem involucion (u : Linea) : otraCopia (otraCopia u) = u :=
  Prod.ext (cambiaDos u.1) rfl

theorem axialFija (hx : x.1.val < 2) : otraCopia x = x := by
  rcases x with ⟨i,t⟩
  fin_cases i <;> first | rfl | (norm_num at hx)

theorem paridadElegida (i k : Fin 6) : elige i (cambiaHoja k) = elige i k := by
  fin_cases i <;> fin_cases k <;> decide

theorem plegadaComun (hN : nucleoFisicoJ P N) (i : Fin 6) (y : Linea) :
    Comun (plegada N i y) := by
  intro k l h s
  have hkl : l = k ∨ l = cambiaHoja k := by
    fin_cases k <;> fin_cases l <;> first | decide | (norm_num [geoId] at h <;> contradiction)
  rcases hkl with rfl | rfl
  · rfl
  let u : Linea := (k,s)
  change plegada N i y u = plegada N i y (otraCopia u)
  have he : N.J (otraCopia u) y = N.J u (otraCopia y) := by
    simpa only [involucion] using inversaOtra hN u (otraCopia y)
  simp only [plegada,otraPrimera,otraSegunda,paridadElegida,he,inversaOtra hN]
  rw [add_comm]

theorem oblicuaPuntual (hN : nucleoFisicoJ P N) (hx : ¬ x.1.val < 2) (y u : Linea) :
    N.H x u * plegada N x.1 y u = parContinuo N x y u := by
  rw [plegada,if_neg hx,parContinuo]
  by_cases hu : u.2 ∈ activo x u.1
  · have h : u.1.val < 2 ∨ x.1.val % 2 ≠ u.1.val % 2 := hu.1.2.resolve_left hx
    rw [elige,if_pos h]
  · have h : omegaRC x.1 = 0 := by
      simp [omegaRC,show x.1.val ≠ 0 by omega,show x.1.val ≠ 1 by omega]
    simp only [hN.choose_spec.1,Hfis,if_neg hu,proy,h,zero_mul,zero_div,zero_add]

theorem integralPlegada (hN : nucleoFisicoJ P N) (x y : Linea) :
    Integrable (fun u => N.H x u * plegada N x.1 y u) tab ∧
    (∫ u, N.H x u * plegada N x.1 y u ∂tab) = ∫ u, parContinuo N x y u ∂tab := by
  by_cases hx : x.1.val < 2
  · have e : (fun u => N.H x u * plegada N x.1 y u) =
        fun u => (1/2:ℝ) * (parContinuo N x y u + parContinuo N x (otraCopia y) u) := by
      funext u
      simp only [plegada,if_pos hx,parContinuo]
      ring
    obtain ⟨h₁,h₃⟩ := integralPar hN x y
    obtain ⟨h₂,h₄⟩ := integralPar hN x (otraCopia y)
    have hj := inversaOtra hN x y
    have hh := nucleoOtra hN x y
    rw [axialFija hx] at hj hh
    rw [e]
    refine ⟨(h₁.add h₂).const_mul _,?_⟩
    rw [integral_const_mul,integral_add h₁ h₂,h₃,h₄,hj,hh]
    ring
  · have e : (fun u => N.H x u * plegada N x.1 y u) = parContinuo N x y :=
      funext (oblicuaPuntual hN hx y)
    rw [e]
    exact ⟨(integralPar hN x y).1,rfl⟩

theorem plegadaIntegrable (hN : nucleoFisicoJ P N) (x y : Linea) (j : Fin 6) :
    IntervalIntegrable (fun t => plegada N x.1 y (j,t)) volume (origenHoja j) (finHoja j) := by
  letI : IsFiniteMeasure tab := ReinasL2.finita
  have hi (y : Linea) : Integrable (fun u => N.J u y) tab :=
    ((ReinasGanancia.caras N (seccionesPotencial hN)).2.1 y).1.integrable (by norm_num)
  by_cases hx : x.1.val < 2
  · simp only [plegada,if_pos hx]
    exact (((integralTab _ (hi y)).1 j).add ((integralTab _ (hi (otraCopia y))).1 j)).const_mul _
  · have ho : origenHoja (elige x.1 j) = origenHoja j ∧
        finHoja (elige x.1 j) = finHoja j := by
      unfold elige
      split
      · exact ⟨rfl,rfl⟩
      exact ⟨(datosCopia j).1,by rw [finHoja,finHoja,(datosCopia j).1,(datosCopia j).2.1]⟩
    have h := (integralTab _ (hi y)).1 (elige x.1 j)
    rw [ho.1,ho.2] at h
    simp only [plegada,if_neg hx]
    exact h

/-- Sólo puede contribuir la entrada axial con columna oblicua.
El factor 1/2 permanece dentro de cada diferencia. -/
def alterna (N : NucleoL) (hn : 0 < n) (x y : Linea) :=
  if x.1.val < 2 ∧ ¬ y.1.val < 2 then
    ∑ k : Etiqueta n hn, N.H x (lineaFis k) *
      ((N.J (lineaFis k) y - N.J (lineaFis k) (otraCopia y))/2)
  else 0

theorem opuestas (hN : nucleoFisicoJ P N) (hx : x.1.val < 2) (y u : Linea) :
    N.H x (otraCopia u) * ((N.J (otraCopia u) y - N.J (otraCopia u) (otraCopia y))/2) =
    -(N.H x u * ((N.J u y - N.J u (otraCopia y))/2)) := by
  have he : N.J (otraCopia u) y = N.J u (otraCopia y) := by
    simpa only [involucion] using inversaOtra hN u (otraCopia y)
  have hh := nucleoOtra hN x u
  rw [axialFija hx] at hh
  rw [hh,he,inversaOtra hN]
  ring

theorem alternaInvierte (N : NucleoL) (hn : 0 < n) (x y : Linea) :
    alterna N hn x (otraCopia y) = -alterna N hn x y := by
  have h : (otraCopia y).1.val < 2 ↔ y.1.val < 2 := by
    rw [otraPrimera]
    generalize y.1 = k
    fin_cases k <;> decide
  simp only [alterna,h,involucion]
  split
  · rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · exact (neg_zero : -(0:ℝ) = 0).symm

theorem restaCopias (hN : nucleoFisicoJ P N) (hn : 0 < n) (x y : Linea) :
    (∑ k : Etiqueta n hn, parContinuo N x y (lineaFis k)) =
    (∑ k : Etiqueta n hn, N.H x (lineaFis k) * plegada N x.1 y (lineaFis k)) +
      alterna N hn x y := by
  by_cases hx : x.1.val < 2
  · by_cases hy : y.1.val < 2
    · simp only [alterna,hy,not_true_eq_false,and_false,if_false,add_zero]
      apply sum_congr rfl
      intro k _
      rw [parContinuo,plegada,if_pos hx,axialFija hy]
      ring
    · rw [alterna,if_pos ⟨hx,hy⟩,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [parContinuo,plegada,if_pos hx]
      ring
  · simp only [alterna,hx,false_and,if_false,oblicuaPuntual hN hx,add_zero]

theorem discrepanciaJ (hN : nucleoFisicoJ P N) (hn : 0 < n) (i : Etiqueta n hn) (y : Linea) :
    -((n:ℝ)*discrepancia hn (parContinuo N (lineaFis i) y)) =
      (∑ j, parte P (plegada N (lineaFis i).1 y) n (lineaFis i) j) +
        alterna N hn (lineaFis i) y := by
  let x := lineaFis i
  let f := plegada N x.1 y
  have hx : LineaDiscreta n x := ((lineasExactas n hn).2 _).mp ⟨i,rfl⟩
  have hi : Integrable (fun u => Hfis P x u * f u) tab := by
    rw [← hN.choose_spec.1]
    exact (integralPlegada hN x y).1
  have he := integralFila P f (red hn hx).1 hi (plegadaIntegrable hN x y)
  have hs := filaFisica P (plegadaComun hN x.1 y) hn i
  rw [← hN.choose_spec.1] at he hs
  dsimp only [f,x] at he hs
  rw [discrepancia,← (integralPlegada hN (lineaFis i) y).2,restaCopias hN,he,hs]
  simp only [parte,axial,resto,sum_add_distrib]
  have e (A B C : Fin 6 → ℝ) :
      (∑ j, A j * ((n:ℝ)*(1/n * B j - C j))) =
      (n:ℝ)*(1/n * (∑ j, A j * B j) - (∑ j, A j * C j)) := by
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,e]
  have hp : (0:ℝ) < n := by positivity
  have hu (u : ℝ) : (n:ℝ) * ((1/n)*u) = u := by field_simp
  simp only [mul_sub,mul_add,hu]
  ring

theorem primeraJ (hN : nucleoFisicoJ P N) (hn : 0 < n) (i k : Etiqueta n hn) :
    (n:ℝ) * ReinasOperador.compone (1/(n:ℝ)) (Hm N hn) (Jm N hn) i k =
      (∑ j, parte P (plegada N (lineaFis i).1 (lineaFis k)) n (lineaFis i) j) +
        alterna N hn (lineaFis i) (lineaFis k) := by
  have he := discrepanciaJ hN hn i (lineaFis k)
  rw [← (defectoPar hN hn i k).2,Matrix.neg_apply,mul_neg,neg_neg] at he
  exact he

end
end ReinasFibras.Fibra
