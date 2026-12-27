import ReinasC2Restos

/-! Artículo 6. El mismo cotejo factorial en la rama padre y en cada
hija. Se conserva la ventana de la marca, incluida la masa sin sitios. -/
namespace ReinasC2Pesos.Ramas
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasConjunto ReinasOperador ReinasFibras.Insercion ReinasUnica.Bloques
open ReinasCoste (sumasFinitas)
open ReinasFirmada (TieneTubo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3400

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def rama : Prop :=
  ReinasUnica.Canon.cotejo (Balance.motor Y) (catalogo n D) L R C (viva L Y.x) r
    (ordenInsercion J n) (gradoAux (ordenInsercion J n) J)

/-- La normalización del vacío marcado es una consecuencia del mismo
catálogo de coste 1. El sector se reduce antes de leer el peso. -/
theorem inicio : lee (serieV (Balance.motor Y) 3) 0 1 = 3/8 := by
  have h (j : ℕ) := ReinasC2Paso.Ensamble.agrega Y (sumasFinitas j (Balance.motor Y).T).2.choose
    (fun d hd => (((sumasFinitas j (Balance.motor Y).T).2.choose_spec.1 d).mp hd).1)
  simp only [serieV,leeDilata,ReinasUnica.pos,leeFin,leeDos,conMarca,h]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide : 0 < 3))]
  · rw [ReinasC2Campo.Marca.sector Y 1, ReinasC2Articulo.MarcaFondo.uno]
    norm_num
  intro k _ hk
  exact ReinasC2Campo.Marca.descarta Y _ _ (by omega)

theorem regular (e : Finset ℕ) (he : e ∈ catalogo n D) :
    AnalyticAt ℂ (viva L Y.x e) 0 := by
  by_cases h : e ⊆ L
  · exact (caminoDeRama Y).pesos e (mem_filter.mpr ⟨he,h⟩)
  rw [show viva L Y.x e = fun _ => 0 by funext z; simp [viva,h]]
  exact analyticAt_const

/-- Las dos ramas usan las fibras del exterior de partida. El soporte
efectivo cambia por `viva`, sin alterar la definición de la suma física. -/
theorem localIff : rama Y ↔ Balance.Local Y := by
  unfold rama Balance.Local
  rw [soloDos _ Y.H (regular Y) r,
    mismaPrueba _ Y.H (caminoDeRama Y) r _ _ (inicio Y),
    Balance.equivalencia _ (Balance.origen Y) (fun _ => rfl) (Balance.diagonal Y)]
  rfl

theorem balance : rama Y ↔ ReinasC2Gamma.Balanceado Y :=
  (localIff Y).trans <| (ReinasFisica.Cierre.rama Y).symm.trans <|
    (ReinasContraccion.Fila.ramaExacta Y).trans <| (ReinasSaldo.Fila.rama Y).trans <|
    (ReinasTriple.Fila.rama Y).trans <| (ReinasRealiza.Cuentas.rama Y).trans <|
    (ReinasUnion.Fila.criterio Y).trans <| (ReinasC2Paso.Ensamble.rama Y).trans <|
    (ReinasC2Avance.Interior.criterio Y).trans (ReinasC2Gamma.criterio Y)

/-- Se eliminan las dos proyecciones lineales a la vez. La marca sin
sitios ya procede de la inscripción de grafos del fondo de torres. -/
theorem firmadas : ReinasC2Gamma.Balanceado Y ↔ ∃ x y, ReinasC2Campo.Marca.Firmadas Y x y := by
  constructor
  · intro h
    refine ⟨0,0,?_,?_⟩
    · intro a ha g hg he
      rw [ReinasC2Campo.Marca.reduce]
      exact h.2.1 a ha g hg he
    intro a ha g hg he
    rw [ReinasC2Campo.Marca.reduce]
    exact h.2.2 a ha g hg he
  rintro ⟨x,y,h⟩
  exact ReinasC2Campo.Marca.balanceado Y (ReinasC2Conjunto.Marca.sinSitios _) h

theorem red : rama Y ↔ ReinasC2Filas.rama Y := by
  have h : ReinasC2Filas.rama Y ↔ ReinasC2Articulo.Insercion.rama Y := by
    simp only [ReinasC2Filas.rama, ReinasC2Articulo.Insercion.rama,
      ReinasC2Filas.Redes.primeraIff]
  exact (balance Y).trans <| (firmadas Y).trans <|
    (ReinasC2Radios.Firma.fija Y).symm.trans <|
    (ReinasC2Comparacion.Respuestas.compensa Y).trans <|
    (ReinasC2Conjunto.Pares.exacta Y).symm.trans <|
    (ReinasC2Respuesta.Cotejo.reduccion Y).trans <|
    (ReinasC2Catalogo.EntradaRed.equivale Y).symm.trans <|
    (ReinasC2Articulo.Insercion.ramaIff Y).symm.trans h.symm

theorem hija : rama Y ↔ ReinasC2Restos.hija Y :=
  (red Y).trans <| (ReinasC2Cierre.Inserciones.hijaIff Y).trans <|
    (ReinasC2Fisica.hijaIff Y).trans (ReinasC2Restos.hijaIff Y)

theorem padre (Z : MotoresFila n s j J p b B K r L) (h : TieneTubo Z A) :
    rama Z.padre ↔ ReinasC2Restos.padre Z :=
  (red Z.padre).trans <| (ReinasC2Cierre.Inserciones.padreIff Z h).trans <|
    (ReinasC2Fisica.padreIff Z).trans (ReinasC2Restos.padreIff Z h)

def filas : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      rama Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, rama (Z.hija d hd)

theorem equivale : filas ↔ ReinasC2Restos.Inserciones := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
    obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
    exact ⟨(padre Z hZ).mp hp,fun d hd => (hija _).mp (hh d hd)⟩
  intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
  obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
  exact ⟨(padre Z hZ).mpr hp,fun d hd => (hija _).mpr (hh d hd)⟩

end
end ReinasC2Pesos.Ramas
