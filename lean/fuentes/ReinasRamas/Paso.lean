import ReinasRamas.Fisica
import ReinasRamas.Extremos
import ReinasRamas.Primera

namespace ReinasRamas.Paso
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
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


variable {Z : MotoresFila n (n-t) j J p b B K r L}

/-- Quedan los coeficientes del catálogo en el origen, en la misma fila.
    La cota de las deformaciones y los dos extremos se deducen. -/
def Locales (Z : MotoresFila n s j J p b B K r L) :=
  Balance.Local Z.padre ∧
  ∀ d, ∀ hd : d ∈ opciones n L j, Balance.Local (Z.hija d hd)

theorem exacta (hZ : TieneTubo Z A) (hw : PesosFila n (n-t) L B)
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hs : 1 < n-t)
    (hu : 76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ)) :
    Locales Z ↔ Faltan Z t (4*Catalogo.precio (Fisica.maximo A K B) J) := by
  obtain ⟨hp,hf⟩ := listos hZ hw hA hB hs hu
  constructor
  · intro hl
    exact ⟨(Balance.localIff _).mp hl.1,fun d hd => (Balance.localIff _).mp (hl.2 d hd),
      Fisica.precioFila hZ hw hA hB hs hu,Extremos.inicio (Z:=Z) hw hp,
      Extremos.finales (Z:=Z) hw hf⟩
  · intro h
    exact ⟨(Balance.localIff _).mpr h.padre,fun d hd => (Balance.localIff _).mpr (h.hijas d hd)⟩

/-- La versión uniforme sólo lleva una entrada local. Se explicita el
    dominio de la comparación para no pedirla en tableros abstractos. -/
def Cataloga : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A → Locales Z

theorem exterior (h : Cataloga) : ReinasFibras.Paso.Exterior := by
  intro b hb hb' B hB A hA
  refine ⟨1,zero_lt_one,?_⟩
  intro r p _ _ J hJ
  let W := 76800*(2*(2*A))^2*B/4915200
  obtain ⟨N,hN⟩ := eventually_atTop.mp (corteComun (B:=W) hb hb' J)
  refine ⟨1,zero_lt_one,fun _ _ _ => ⟨0,fun _ _ =>
    ⟨4*Catalogo.precio (Fisica.maximo A (6/b) B) J,N,?_⟩⟩⟩
  intro n hn _ π t ht hs z _ _ _ hw Z hZ
  obtain ⟨hs₁,hs₂,_⟩ := hN n hn π t hs z
  have hu : 76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) := by
    dsimp only [W] at hs₂
    linarith only [hs₂]
  exact (exacta hZ hw hA hB hs₁ hu).mp
    (h (n:=n) (t:=t) hJ hb hb' rfl hA hB hs₁ hu hw Z hZ)

theorem transferencia (h : Cataloga) : FilaCuarta 3 :=
  ReinasFibras.Paso.exterior (exterior h)

end
end ReinasRamas.Paso
