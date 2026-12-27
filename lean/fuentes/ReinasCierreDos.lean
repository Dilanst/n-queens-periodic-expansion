import ReinasCierreDos.Marca
import ReinasCierreDos.Productos
import ReinasCierreDos.Paso

/-! Sólo c₂. Los argumentos que no han sido construidos se mantienen
en las firmas, tanto en la rama madre como en cada una de sus hijas. -/
namespace ReinasCierreDos
open ReinasEnlace
open ReinasCoste (sumasFinitas)
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 2500
variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)



namespace Borde
open ReinasUnion.Identidad ReinasEnlace.General
open ReinasRamas

/-- Índices donde no hace falta una comparación de redes nueva. -/
def bajoU (a g : ℕ) : Prop := a = 0 ∨ (a = 1 ∧ g ≤ 1) ∨ (a = 2 ∧ g = 0)
def bajoV (a g : ℕ) : Prop := g = 0 ∨ a = 1 ∨ (a ≤ 2 ∧ g = 1)

theorem coefU (a g : ℕ) (ha : a < ordenInsercion J n) (h : bajoU a g) :
    fondoN Y a g = libre Y a g := by
  rcases h with rfl|⟨rfl,hg⟩|⟨rfl,rfl⟩
  · simpa only [ReinasUnion.Identidad.libre,if_true] using (General.sinLineal Y g).1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with rfl|rfl
    · simpa [ReinasUnion.Identidad.libre,ordinaria] using
        (General.sinCociente Y 1 0).mp (ReinasSaldo.Fila.par Y ha)
    simpa [ReinasUnion.Identidad.libre] using rectaU Y
  · simpa [ReinasUnion.Identidad.libre,ordinaria] using
      (General.sinCociente Y 2 0).mp
        (ReinasEnlace.Triple.desdeUniversal Y ha ReinasRealiza.Cuentas.universal)

theorem coefV (a g : ℕ) (h : bajoV a g) : selloN Y a g = conMarcaU Y a g := by
  rcases h with rfl|rfl|⟨ha,rfl⟩
  · simpa [conMarcaU] using ceroV Y a
  · simpa [conMarcaU] using (General.sinLineal Y g).2
  interval_cases a
  · simpa [conMarcaU] using origenV Y
  · simpa [conMarcaU] using (General.sinLineal Y 1).2
  · simpa [conMarcaU] using dosV Y

theorem ordinarioBajo (a g : ℕ) (ha : a < ordenInsercion J n) (h : bajoU a g) :
    prodZ (libre Y) (fondo Y) a g = ((a:ℂ)+1) * fondo Y (a+1) g := by
  refine Eq.trans ?_ (General.leyes Y a g).1
  unfold prodZ estrella
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [coefU Y i j (lt_of_le_of_lt hi' ha) (by unfold bajoU at h ⊢; omega)]

theorem marcadoBajo (a g : ℕ) (h : bajoV a g) :
    prodZ (conMarcaU Y) (fondo Y) a g = sello Y a g := by
  refine Eq.trans ?_ (General.leyes Y a g).2
  unfold prodZ estrella
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases hl : a = 1 ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := hl
    have hz : fondo Y 1 (g-j) = 0 := by
      rw [← General.sin]
      have hb : ∀ h, Balance.pares Y 1 h = 0 := fun _ => rfl
      simp [fondoW,hb]
    rw [Nat.sub_zero,hz,mul_zero,mul_zero]
  rw [coefV Y i j (by unfold bajoV at h ⊢; omega)]

/-- En cada rama el único trabajo pendiente de los dos productos en la
base original son los índices exteriores a las fronteras anteriores. -/
def Interior : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g →
    prodZ (libre Y) (fondo Y) a g = ((a:ℂ)+1) * fondo Y (a+1) g) ∧
  (∀ a ≤ N, ∀ g ≤ G, ¬ bajoV a g →
    prodZ (conMarcaU Y) (fondo Y) a g = sello Y a g)

theorem restoExacto : ReinasUnion.Fila.rama Y ↔ Interior Y := by
  rw [ReinasUnion.Fila.rama,and_iff_left (Marca.linealV Y)]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨fun a ha g hg _ => h a ha g hg, fun a ha g hg _ => h' a ha g hg⟩
  rintro ⟨h,h'⟩
  constructor
  · intro a ha g hg
    by_cases u : bajoU a g
    · exact ordinarioBajo Y a g ha u
    exact h a ha g hg u
  intro a ha g hg
  by_cases v : bajoV a g
  · exact marcadoBajo Y a g v
  exact h' a ha g hg v

end Borde

theorem rama : ReinasUnion.Fila.rama Y ↔ Productos.Redes Y := by
  rw [ReinasUnion.Fila.rama,and_iff_left (Marca.linealV Y),Productos.sinCiclos]

def PendienteB5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      Productos.Redes Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, Productos.Redes (Z.hija d hd)



theorem b5 : ReinasFisica.Cierre.B5 ↔ PendienteB5 := by
  rw [ReinasUnion.Fila.transferencia]
  simp only [ReinasUnion.Fila.Pendiente,PendienteB5,rama]

theorem tasas (h5 : PendienteB5) (h6 : ReinasCierreDos.Llegada.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (b5.mpr h5) (ReinasCierreDos.Llegada.transferencia h6)

theorem objetivo (h5 : PendienteB5) (h6 : ReinasCierreDos.Llegada.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasTriple.Malla.exterior atTop (𝓝 b) :=
  (ReinasFisica.Cierre.objetivo (b5.mpr h5) (ReinasCierreDos.Llegada.transferencia h6)).trans
    ReinasTriple.Malla.reduce

end
end ReinasCierreDos
