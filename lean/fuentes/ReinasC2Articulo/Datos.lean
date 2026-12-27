import ReinasC2Articulo.Llegada
import ReinasC2Articulo.Insercion

namespace ReinasC2Articulo.Datos
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

open ReinasC2Articulo.Corte
set_option maxRecDepth 2500

/-- Se proyecta la salida de la primera inserción sobre el catálogo previo
sin pasar por la conclusión de fila a orden tres. -/
theorem catalogo (h : Insercion.condicion) : ReinasRamas.Paso.Cataloga := by
  have hi : ReinasC2Conjunto.Inserciones := ReinasC2Respuesta.inserciones.mp
    (ReinasC2Catalogo.inserciones.mp (Insercion.inserciones.mp h))
  apply ReinasFisica.Cierre.reduce.mp
  apply ReinasC2Campo.b5
  apply ReinasC2Radios.inserciones.mp
  apply ReinasC2Comparacion.filaIff.mp
  intro n t j J p b B K A r L hJ hb hb' hK hA hB hs hh hP Z hz
  obtain ⟨hy,hc⟩ := hi hJ hb hb' hK hA hB hs hh hP Z hz
  exact ⟨ReinasC2Conjunto.Marca.grafo _, (ReinasC2Conjunto.Pares.exacta _).mp hy,
    fun i hi' => (ReinasC2Conjunto.Pares.exacta _).mp (hc i hi')⟩

theorem exterior (h : Insercion.condicion) : ReinasInserta.Exterior :=
  ReinasInserta.exteriorDeMascaras (ReinasRecorte.exteriorListo
    (ReinasCorrespondencia.preparaExterior (ReinasFirmada.exteriorDeTubo
      (ReinasFibras.Paso.porRamas (ReinasRamas.Paso.exterior (catalogo h))))))

/-- Se reutilizan el escalado físico y la norma del logaritmo del cubo.
El argumento se detiene antes de transportar el error desde las caras. -/
theorem sitios (h : ReinasC2Radios.Caras.Pendiente) : InterioresSitios :=
  sitiosDelBosque (ReinasRecorte.interiorListo (ReinasCorrespondencia.preparaInterior
    (ReinasRamas.Llegada.interior (ReinasC2Radios.Caras.construye ReinasC2Cambio.analitica h))))

theorem enRadio {n m J p : ℕ} {B lam η R Z V : ℝ}
    (h : DatosSitios n m J p B lam η R Z V) :
    DatosSitios n m J p B lam η Corte.radio Z V := by
  obtain ⟨κ,A,r,G,F,c,U,C,hZ,hV,_,h⟩ := h
  exact ⟨κ,A,r,G,F,c,U,C,hZ,hV,radioArticulo.2.2.le,h⟩

/-- Cuando las entradas disponibles dan todos los cortes y órdenes,
se extrae de ellas exclusivamente el corte y el J de la proposición. -/
theorem restringe (h₅ : ReinasInserta.Exterior) (h₆ : InterioresSitios) : Corte.Entradas := by
  intro M hM
  obtain ⟨α₀,h0,h6⟩ := h₆ M hM
  let α := min α₀ (1/2)
  have ha : 0 < α := lt_min h0 (by norm_num)
  have ha' : α ≤ 1/2 := min_le_right _ _
  have hb : 0 < α/8 := by positivity
  have hb' : α/8 < 1 := by linarith
  obtain ⟨q,hq⟩ := h₅ (α/8) hb hb'
  obtain ⟨p,lam,η,R,hl,he,he',_,_,hp⟩ := h6 α ha (min_le_left _ _) (α/8) hb hb'
  refine ⟨α,lam,η,p,q,ha,ha',hl,he,he',?_⟩
  intro J hJ r hr
  have hj : 3 ≤ J := by
    have ht : ReinasInserta.tasa q ≤ 1 := by
      unfold ReinasInserta.tasa
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h4 := hJ.2.2.2.2.trans (mul_le_of_le_one_left (by positivity) ht)
    push_cast at h4
    exact_mod_cast (show (3:ℝ) ≤ J by linarith)
  obtain ⟨v,hv,hv'⟩ := hq J hj
  obtain ⟨u,hu,hu'⟩ := hp J hJ.1
  let ρ := min (min r v) (min u (α/2*(α/8)))
  have hρ : 0 < ρ := lt_min (lt_min hr hv) (lt_min hu (by positivity))
  have hρ' : ρ ≤ min (min r v) (min u (α/2*(α/8))) := le_rfl
  simp only [le_min_iff] at hρ'
  have hc : α/8 + ρ/(α/8) < α := by
    have := (div_le_iff₀ hb).mpr hρ'.2.2
    linarith
  obtain ⟨mu,hmu⟩ := hu' ρ hρ hρ'.2.1 hc
  obtain ⟨mv,hmv⟩ := hv' ρ hρ hρ'.1.2
  refine ⟨ρ,hρ,hρ'.1.1,?_⟩
  intro m₀
  let m := mu+mv+m₀
  refine ⟨m,by unfold m; omega,hmv m (by unfold m; omega),?_⟩
  obtain ⟨B,hB,N,hN⟩ := hmu m (by unfold m; omega)
  refine ⟨B,hB,N,?_⟩
  intro n hn hn0 π z hz hd hc' ha
  exact enRadio (hN n hn hn0 π z hz hd hc' ha)

theorem alCorte (hi : Insercion.condicion) (ha : ReinasC2Radios.Caras.Pendiente) : Corte.T :=
  Corte.transferencia (restringe (exterior hi) (sitios ha))

end
end ReinasC2Articulo.Datos
