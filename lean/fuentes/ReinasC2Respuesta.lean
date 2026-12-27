import ReinasC2Respuesta.Cruces
import ReinasC2Respuesta.RedCuatro
import ReinasC2Respuesta.Local
import ReinasC2Respuesta.Triangulo
import ReinasC2Respuesta.Primeras
import ReinasC2Respuesta.CosteCuatro
import ReinasC2Respuesta.CrucesTres

/-! Tres obligaciones para el segundo coeficiente del predictor.
El contacto de orden cero de la respuesta se evalúa en todos los
sumandos del operador. Se conserva el grado auxiliar sin truncarlo. -/
namespace ReinasC2Respuesta.Cotejo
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

def repetidas (k i : ℕ) :=
  ∑ e ∈ activos n D L, if Fuente.cuenta R e = 0 then amplitud Y k e * amplitud Y i e else 0

def dobles (k i : ℕ) :=
  Local.propio Y k i + Local.lateral Y k i + Local.lateral Y i k

def valor (g : ℕ) :=
  dobles Y 0 0 * PowerSeries.coeff ℂ g (Fuente.normal 2) -
    repetidas Y 0 0 * (PowerSeries.coeff ℂ g (Fuente.normal 0) -
      2*PowerSeries.coeff ℂ g (Fuente.normal 1) + PowerSeries.coeff ℂ g (Fuente.normal 2))

def plana (g : ℕ) := Red.proyecta Y 0 0 (Red.planaU Y g)

def conserva : Aux :=
  PowerSeries.mk fun g => if 2 ≤ g then plana Y g else ReinasC2Respuesta.Cotejo.valor Y g

def primera (G : ℕ) : Prop :=
  (∀ g ≤ G, 2 ≤ g → ReinasC2Respuesta.Cotejo.valor Y g = plana Y g) ∧
  (∀ g ≤ G, 2 ≤ g →
    Primeras.conMarca Y g + PowerSeries.coeff ℂ g (Fuente.escala * conserva Y) =
    PowerSeries.coeff ℂ g (Fuente.escala * (PowerSeries.C ℂ (dobles Y 0 0) -
     PowerSeries.C ℂ (repetidas Y 0 0 - dobles Y 0 0) * (Fuente.fact 2 - 1))))

theorem valores (g : ℕ) : Choques.precio Y Fuente.normal 0 0 g = ReinasC2Respuesta.Cotejo.valor Y g := by
  rw [Choques.precio,Local.localiza,Choques.vacantes]
  rfl

theorem iguales : Primeras.completo Y = conserva Y := by
  unfold Primeras.completo conserva
  apply congrArg
  funext g
  split
  · rename_i hg
    exact Red.sinAro Y 0 0 g hg
  · exact valores Y g

theorem inicial (G : ℕ) :
    (Primeras.sinMarca Y G ∧ Primeras.conjuntos Y G) ↔ primera Y G := by
  have ht : Compresion.peso Y 2 0 0 = repetidas Y 0 0 - dobles Y 0 0 := by
    have h := Choques.soloDos Y 0 0
    rw [Choques.vacantes,Local.localiza] at h
    unfold repetidas dobles
    linear_combination h
  unfold primera Primeras.sinMarca Primeras.conjuntos
  rw [iguales,ht,Local.localiza]
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hg
  simp only [valores,Primeras.ordinario,Red.sinAro Y 0 0 g hg,plana]

def reducida : Prop :=
    (1 < ordenInsercion J n → primera Y (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → Triangulo.resto Y (ReinasC2Conjunto.Pares.ordinaria Y) Fuente.normal
         (Red.podadoU Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → Triangulo.resto Y (ReinasC2Conjunto.Pares.marcada Y) Compresion.marcaNormal
         (Red.podadoV Y a g) a g = 0)

theorem reduccion : ReinasC2Conjunto.Pares.Igualdad Y ↔ reducida Y := by
  constructor
  · intro ht
    refine ⟨fun hn => (inicial Y _).mp ((Primeras.juntas Y hn _).mp ⟨ht.1 1 hn,ht.2 1 hn⟩),?_,?_⟩
    · intro a ha _ g hg hu
      rw [← Red.identidadU]
      exact (Triangulo.comunU Y a g ha).symm.trans (ht.1 a ha g hg hu)
    intro a ha _ g hg hv
    rw [← Red.identidadV]
    exact (Triangulo.comunV Y a g ha).symm.trans (ht.2 a ha g hg hv)
  rintro ⟨h₁,h₂,h₃⟩
  constructor
  · intro a ha g hg hu
    by_cases h : 2 ≤ a
    · have e := h₂ a ha h g hg hu
      rw [← Red.identidadU] at e
      exact (Triangulo.comunU Y a g ha).trans e
    have h' : a = 1 := by unfold bajoU at hu; omega
    subst a
    exact ((Primeras.juntas Y ha _).mpr ((inicial Y _).mpr (h₁ ha))).1 g hg hu
  intro a ha g hg hv
  by_cases h : 2 ≤ a
  · have e := h₃ a ha h g hg hv
    rw [← Red.identidadV] at e
    exact (Triangulo.comunV Y a g ha).trans e
  have h' : a = 1 := by unfold bajoV at hv; omega
  subst a
  exact ((Primeras.juntas Y ha _).mpr ((inicial Y _).mpr (h₁ ha))).2 g hg hv

end
end ReinasC2Respuesta.Cotejo

namespace ReinasC2Respuesta
open ReinasC2Radios
open ReinasC2Campo.Marca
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
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option maxRecDepth 1200
open ReinasCierreDos.Borde (bajoU bajoV)

def Inserciones : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      Cotejo.reducida Z.padre ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, Cotejo.reducida (Z.hija d hd)

theorem inserciones : Inserciones ↔ ReinasC2Conjunto.Inserciones := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hh hP Z hz
    obtain ⟨hy,hc⟩ := h hJ hb hb' hK hA hB hs hh hP Z hz
    exact ⟨(Cotejo.reduccion _).mpr hy, fun i hi => (Cotejo.reduccion _).mpr (hc i hi)⟩
  intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hh hP Z hz
  obtain ⟨hy,hc⟩ := h hJ hb hb' hK hA hB hs hh hP Z hz
  exact ⟨(Cotejo.reduccion _).mp hy, fun i hi => (Cotejo.reduccion _).mp (hc i hi)⟩

theorem conValor (hi : Inserciones) (hl : Coste.condicion) (r : ℝ) :
    ConcluyeDos predictorFis ReinasC2Conjunto.primero (Cruces.segundo r) ↔
      Tendsto Cruces.saldo atTop (𝓝 r) :=
  Cruces.valor (ReinasC2Conjunto.convierte (inserciones.mp hi)) (Coste.transferencia.mpr hl) r

theorem existeIff (hi : Inserciones) (hl : Coste.condicion) :
    ObjetivoFinal ↔ ReinasC2Conjunto.Malla.Refina Cruces.saldo :=
  Cruces.objetivo (ReinasC2Conjunto.convierte (inserciones.mp hi)) (Coste.transferencia.mpr hl)

theorem segundo (hi : Inserciones) (hl : Coste.condicion)
    (hm : ReinasC2Conjunto.Malla.Refina Cruces.saldo) : ObjetivoFinal :=
  (existeIff hi hl).mpr hm

theorem recinto (hi : Inserciones) (hl : Coste.condicion)
    (hm : ReinasC2Conjunto.Malla.Refina Cruces.saldo) (a b : ℝ) :
    (∃ y, ConcluyeDos predictorFis ReinasC2Conjunto.primero y ∧ a ≤ y ∧ y ≤ b) ↔
    ReinasC2Conjunto.Banda a b :=
  ReinasC2Conjunto.recinto (inserciones.mp hi)
    (ReinasC2Conjunto.Entrada.transferencia.mp (Coste.transferencia.mpr hl))
    (Cruces.refina.mpr hm) a b

end
end ReinasC2Respuesta
