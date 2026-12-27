import ReinasRamas.Residuo
import ReinasRamas.Lectura
import ReinasRamas.Paso
import ReinasRamas.Llegada

namespace ReinasRamas.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {lam : ℝ} {n m p J : ℕ}


variable {s d : ℕ}

/-- Un criterio local sin cocientes ni logaritmos de masas no vacías. -/
def Guardas (a : Escala lam) (d : ℕ) (n m J p : ℕ) (η R Z V : ℝ) : Prop :=
  ∃ (κ : Type) (A : Finset κ) (r : κ → Fin m) (Zs : Finset κ → ℝ)
    (F : Finset (Fin m) → ℂ → ℂ) (c U C : ℝ),
    Z = Real.exp c * Zs A ∧ V = c + (F univ 1).re ∧
    R^2 ≤ 4/3 ∧ 0 ≤ C ∧ U + 24*C ≤ caja (comun a J)*(n:ℝ)^2 ∧ (∃ (o : κ → ℕ) (v e : κ → Finset κ → ℝ),
      0 < Zs ∅ ∧ Set.InjOn o (↑A : Set κ) ∧ Residuo.Control A Zs o v e ∧
      |Real.log (Zs ∅)| + 4*(∑ i ∈ A, Residuo.precio (Perdidas.anteriores A o i) (v i) (e i)) + 1 ≤ U) ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ C) ∧
    GermenComun F ∧
    ∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η*m →
      ∃ (D : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva D w L = Real.exp c * porFilas A r Zs Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p D w T L Y.card


theorem porGuardas {a : Escala lam} {η R Z V : ℝ} (hm : 0 < m)
    (h : Guardas a d n m J p η R Z V) : Activacion a d n m J p η R Z V := by
  obtain ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,⟨o,v,e,h0,ho,hg,hw⟩,ha,hf,hf',hY⟩ := h
  exact ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,Residuo.carga hm h0 ho hg hw,ha,hf,hf',hY⟩

end
end ReinasRamas.Llegada

namespace ReinasRamas.Cierre
open Filter Topology ReinasFirmada.Cierre ReinasFila.Fisico ReinasPaso ReinasMetas
open ReinasTasas
open ReinasFibras.Cierre (Interior)
noncomputable section

/-- La primera meta no usa la llegada, y la segunda no usa la fila. -/
theorem transferencia (filas : Paso.Cataloga) (hojas : Llegada.Construccion) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ⟨Paso.transferencia filas,Llegada.transferencia hojas⟩

theorem objetivo (filas : Paso.Cataloga) (hojas : Llegada.Construccion) :
    ObjetivoFinal ↔ Interior := by
  obtain ⟨hf,hl⟩ := transferencia filas hojas
  rw [reduccionFisica hf hl,Interior]
  exact exists_congr ReinasFibras.Malla.reduce

theorem identifica (filas : Paso.Cataloga) (hojas : Llegada.Construccion) (b : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal + corrUno) (b + corrDos) ↔
      Tendsto ReinasFibras.Malla.conjunto atTop (𝓝 b) :=
  (cierreConTubo (ReinasFibras.Paso.porRamas (Paso.exterior filas))
    (Llegada.transferencia hojas) b).trans (ReinasFibras.Malla.reduce b)

theorem suficiente (filas : Paso.Cataloga) (hojas : Llegada.Construccion)
    (contactos : Interior) : ObjetivoFinal :=
  (objetivo filas hojas).mpr contactos

end
end ReinasRamas.Cierre

