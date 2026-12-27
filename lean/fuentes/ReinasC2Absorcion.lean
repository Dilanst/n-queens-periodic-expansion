import ReinasC2Absorcion.Red

/-! Artículo 6. Las dos especializaciones usan la misma ley de absorción.
La evaluación por soportes y la acotación en el disco son obligaciones
distintas de la identidad de cambio de coordenadas. -/

namespace ReinasC2Absorcion
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasConjunto ReinasOperador ReinasFibras.Insercion ReinasUnica.Bloques
open ReinasFirmada (TieneTubo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3400

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- Se puede restituir el peso de todas las componentes restantes.
El mismo recorte sirve para la serie con marca y para la derivada.
El testigo W puede ser la serie física de las partes sin raíz. -/
theorem conEntorno {M : Motor s K} (U : Red.Datos M) (m : Bool) (W : Dos) (N G : ℕ) :
    ReinasUnica.Cerca (if m then N+1 else N) G
      (dos (Red.coeficiente U m) * W)
      ((if m then serieV M (N+3*G) else dz (serieU M (N+3*G))) * W) := by
  apply ReinasUnica.Cerca.por
  intro a ha g hg
  rw [leeDos,Red.coeficiente]
  cases m
  · simp only [Bool.false_eq_true,if_false] at ha ⊢
    rw [leeD,Red.wick U false _ _ _ le_rfl,ReinasC2Pesos.Comun.leeWick]
    exact congrArg (((a:ℂ)+1) * ·)
      (ReinasC2Pesos.Fibras.exacta M false (N+3*G) (a+1) g (by omega)).symm
  · simp only [if_true] at ha ⊢
    rw [Red.wick U true _ _ _ le_rfl,ReinasC2Pesos.Comun.leeWick]
    exact (ReinasC2Pesos.Fibras.exacta M true (N+3*G) a g (by omega)).symm

section Rama
open ReinasC2Paso.Ensamble

/-- En la trayectoria física no se piden como hipótesis ni la
simetría ni la identificación de las etiquetas locales. -/
def datosFila : Red.Datos (Balance.motor Y) where
  S := soporte n L
  B := pTorres (soporte n R) (soporte n C) s
  H := _
  β := tramosTorres (soporte n R) (soporte n C) s
  δ := indice Y
  E := eTorres (soporte n R) (soporte n C) s
  N := ordenInsercion J n
  sim := simetria Y
  localiza := coincide Y
  recorte := by
    intro d y l m hv hl hm hn
    exact fuera Y d y l m (fun hp => hn (coloca Y d y l m hv hp hl hm))
  puro := fun _ _ => rfl

theorem absorcionFisica (marca : Bool) (a g : ℕ) :
    Red.coeficiente (datosFila Y) marca a g =
      ReinasC2Pesos.Comun.diagramas (Balance.motor Y) marca a g :=
  Red.interior (datosFila Y) marca a g

theorem valorMarca :
    Red.amplitud (datosFila Y) true 3 0 1 = 3/8 := by
  rw [Red.leeRed]
  exact ReinasC2Pesos.Ramas.inicio Y

end Rama

open ReinasC2Pesos.Comun (fisica tabla)

def resto (N G : ℕ) : Prop :=
  ∀ (m : Bool) (a : ℕ), (if m then 2 ≤ a ∧ a ≤ N else 1 ≤ a ∧ a < N) →
    ∀ g ≤ G, (m = true → 0 < g) →
    Red.coeficiente (datosFila Y) m a g =
      fisica (tabla (catalogo n D) L R (viva L Y.x) r) m a g

theorem ventana (N G : ℕ) :
    resto Y N G ↔ ReinasC2Pesos.Bajas.restante Y N G := by
  simp only [resto,ReinasC2Pesos.Bajas.restante,absorcionFisica]

theorem inicio (N : ℕ) (hN : N ≤ 1) (ht : N ≤ ordenInsercion J n) (G : ℕ)
    (m : Bool) (a : ℕ) (ha : if m then a ≤ N else a < N) (g : ℕ) (hg : g ≤ G) :
    Red.coeficiente (datosFila Y) m a g =
      fisica (tabla (catalogo n D) L R (viva L Y.x) r) m a g :=
  (absorcionFisica Y m a g).trans (ReinasC2Pesos.Bajas.corto Y hN ht G m a ha g hg)

def rama : Prop :=
  resto Y (ordenInsercion J n) (gradoAux (ordenInsercion J n) J)

theorem ramaIff : rama Y ↔ ReinasC2Pesos.rama Y := ventana Y _ _

def filas : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      rama Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, rama (Z.hija d hd)



theorem filasIff : filas ↔ ReinasC2Pesos.filas := by
  simp only [filas,ReinasC2Pesos.filas,ramaIff]

section Hoja
open ReinasComponentes.Llegada
open ReinasC2Restos.Recorte (brutaHoja)

variable {M : Motor s K} (U : Red.Datos M) (T : Fin s → Fin s → ℝ)

/-- La tabla de soportes de la hoja es la que ya se estableció para
la trayectoria equilibrada. Los extremos nulos no se borran. -/
def hoja (ρ : ℝ) (N G : ℕ) : Prop :=
  ∀ (m : Bool) (a : ℕ), (if m then a ≤ N else a < N) →
    ∀ g ≤ G, Red.coeficiente U m a g = fisica (brutaHoja T ρ) m a g

theorem hojaIff (hs : 0 < s) (hf : ∀ i, ∑ j, T i j = 1) (ρ : ℝ) (N G : ℕ) :
    hoja U T ρ N G ↔ ReinasC2Pesos.hoja M T ρ N G := by
  simp only [hoja,ReinasC2Pesos.hoja,ReinasC2Pesos.Comun.Iguales,Red.interior,
    tabla,ReinasC2Pesos.Torres.brutaExacta hs hf]

theorem terminal (hs : 0 < s) (hf : ∀ i, ∑ j, T i j = 1) (ρ : ℝ) (N G : ℕ) :
    hoja U T ρ N G ↔ ReinasC2Restos.Recorte.Primitivas M T ρ N G :=
  (hojaIff U T hs hf ρ N G).trans (ReinasC2Pesos.viaHoja M hs hf ρ N G)

end Hoja
open Topology ReinasC2Articulo ReinasPuente ReinasPaso ReinasAnaliticas ReinasMomentos


/-- No se asume el resultado de c₂. Se identifican sus dos entradas
pendientes y se reutiliza la transferencia sin volver a demostrarla. -/
theorem segundo (hi : filas) (ha : ReinasC2Pesos.Llegada) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos ReinasFila.Fisico.predictorCanonico (ReinasC2Cierre.Primera.valorUno+u)
        (ReinasC2Cierre.Trazas.valorDos+v) :=
  ReinasC2Pesos.segundo (filasIff.mp hi) ha

end
end ReinasC2Absorcion
