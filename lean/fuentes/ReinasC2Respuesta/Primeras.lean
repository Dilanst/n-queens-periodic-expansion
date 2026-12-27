import ReinasC2Respuesta.Choques
import ReinasC2Respuesta.RedDos

/-! Comparación conjunta en grado de inserción uno.
Sólo los grados g ≥ 2 son incógnitas. La prolongación en los grados
bajos se toma de la serie física y se mantiene dentro de la convolución. -/
namespace ReinasC2Respuesta.Primeras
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


open ReinasC2Conjunto

def ordinario (g : ℕ) := Red.proyecta Y 0 0 (Red.finU Y g)
def conMarca (g : ℕ) := Red.proyecta Y 0 0 (Red.finV Y g)

def completo : Aux := PowerSeries.mk fun g =>
  if 2 ≤ g then ordinario Y g else Choques.precio Y Fuente.normal 0 0 g

def sinMarca (G : ℕ) : Prop :=
  ∀ g ≤ G, 2 ≤ g → Choques.precio Y Fuente.normal 0 0 g = ordinario Y g

def conjuntos (G : ℕ) : Prop :=
  ∀ g ≤ G, 2 ≤ g →
    conMarca Y g + PowerSeries.coeff ℂ g (Fuente.escala * completo Y) =
      PowerSeries.coeff ℂ g (Fuente.escala * (PowerSeries.C ℂ (Choques.sobra Y 0 0) -
        PowerSeries.C ℂ (Compresion.peso Y 2 0 0) * (Fuente.fact 2 - 1)))

theorem coincide {G : ℕ} (h : sinMarca Y G) {g : ℕ} (hg : g ≤ G) :
    PowerSeries.coeff ℂ g (Fuente.escala * completo Y) =
    PowerSeries.coeff ℂ g (Fuente.escala * Choques.serie Y Fuente.normal 0 0) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have he := mem_antidiagonal.mp hx
  have hx' : x.2 ≤ G := by omega
  rw [completo,PowerSeries.coeff_mk,Choques.leeSerie]
  by_cases hm : 2 ≤ x.2
  · rw [if_pos hm,h _ hx' hm]
  · rw [if_neg hm]

theorem equivalencia {G : ℕ} (h : sinMarca Y G) :
    conjuntos Y G ↔ ∀ g ≤ G, 2 ≤ g →
      Choques.precio Y Compresion.marcaNormal 0 0 g = conMarca Y g := by
  have hm (g : ℕ) (hg : g ≤ G) :
      conMarca Y g + PowerSeries.coeff ℂ g (Fuente.escala * completo Y) =
      PowerSeries.coeff ℂ g (Fuente.escala * (PowerSeries.C ℂ (Choques.sobra Y 0 0) -
        PowerSeries.C ℂ (Compresion.peso Y 2 0 0) * (Fuente.fact 2 - 1))) ↔
      Choques.precio Y Compresion.marcaNormal 0 0 g = conMarca Y g := by
    rw [coincide Y h hg,← Choques.sumaFuentes,map_add,Choques.leeSerie,add_left_inj,eq_comm]
  exact ⟨fun h1 g hg ht => (hm g hg).mp (h1 g hg ht),
    fun h2 g hg ht => (hm g hg).mpr (h2 g hg ht)⟩

theorem ordinariaIff (hn : 1 < ordenInsercion J n) (g : ℕ) :
    lado Y (Pares.ordinaria Y) (redU Y 1 g) 1 g = 0 ↔
      Choques.precio Y Fuente.normal 0 0 g = ordinario Y g := by
  have e : Red.nucleoU Y g = Red.finU Y g :=
    funext fun i => funext fun j => Red.nucleoReducidoU Y hn g i j
  rw [Choques.inicioU Y hn,e,sub_eq_zero]
  rfl

theorem marcaIff (hn : 1 < ordenInsercion J n) (g : ℕ) :
    lado Y (Pares.marcada Y) (redV Y 1 g) 1 g = 0 ↔
      Choques.precio Y Compresion.marcaNormal 0 0 g = conMarca Y g := by
  have e : Red.nucleoV Y g = Red.finV Y g :=
    funext fun i => funext fun j => Red.nucleoReducidoV Y hn g i j
  rw [Choques.inicioV Y hn,e,sub_eq_zero]
  rfl

theorem juntas (hn : 1 < ordenInsercion J n) (G : ℕ) :
    ((∀ g ≤ G, ¬ bajoU 1 g → lado Y (Pares.ordinaria Y) (redU Y 1 g) 1 g = 0) ∧
     (∀ g ≤ G, ¬ bajoV (1+1) g → lado Y (Pares.marcada Y) (redV Y 1 g) 1 g = 0)) ↔
     sinMarca Y G ∧ conjuntos Y G := by
  have hu (g : ℕ) : (¬ bajoU 1 g) ↔ 2 ≤ g := by unfold bajoU; omega
  have hv (g : ℕ) : (¬ bajoV (1+1) g) ↔ 2 ≤ g := by unfold bajoV; omega
  simp only [hu,hv,ordinariaIff Y hn,marcaIff Y hn]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨u,(equivalencia Y u).mpr v⟩
  rintro ⟨u,v⟩
  exact ⟨u,(equivalencia Y u).mp v⟩

end
end ReinasC2Respuesta.Primeras
