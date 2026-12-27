import ReinasExtraccion.Puerta
import ReinasExtraccion.Menores
import ReinasExtraccion.Ejes
import ReinasExtraccion.Raiz
import ReinasExtraccion.CargaJ

namespace ReinasExtraccion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasTasas ReinasTrayecto
open ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Sólo quedan las estimaciones de la hoja equilibrada y el precio de
    su cambio de escala. No se pide una función de completaciones. -/
def Equilibra {s : ℕ} {U : Atomos} {D : Finset ℕ} {w : Finset ℕ → ℝ}
    (H : PlanoTorres s U D w) (P l : ℝ) : Prop :=
  ∃ (A : Fin s → Fin s → ℝ) (a b : Fin s → ℝ) (q g δ : ℝ),
    (∀ i j, H.entrada i j = a i * b j * A i j) ∧
    (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, b j) = Real.exp q ∧
    |Hhoja A * Real.exp (-g) - 1| ≤ δ ∧ δ ≤ 1/2 ∧ |q + logUnif s + g - P| + 2*δ ≤ l

theorem llegadaEnHoja {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {U : Atomos}
    {D : Finset ℕ} {w : Finset ℕ → ℝ} {Y T : Finset (Fin n)} {P l : ℝ}
    (ht : t ≤ n) (hz : ParcialLegal π t z)
    (hy : Y.card < n-t) (hu : Tipos Y U w (vivas π t z))
    (ha : Alcance U w (vivas π t z) Y D T) (hs : SoloTorres U w D)
    (hv : ∀ v ∈ vivas π t z, 2*n ≤ v → {v} ∈ U)
    (hc : Equilibra (Classical.choice (planoDeHoja ht hz hy hu ha hs hv).2) P l) :
    ControlHoja U w D P l := by
  have h := (planoDeHoja ht hz hy hu ha hs hv).1
  let H := Classical.choice (planoDeHoja ht hz hy hu ha hs hv).2
  obtain ⟨A,a,b,q,g,δ,hA,hq,hd,hd',hp⟩ := hc
  exact ⟨_,h,A,q,g,δ,H.enlaza A a b q hA hq,hd,hd',hp⟩

/-- Se escoge una sola vez el núcleo obtenido con el perfil físico. -/
def testigoRaiz := criterioCorta cargaFisicaDeKUno.choose_spec
def nucleoEscogido := testigoRaiz.choose_spec.choose

def AfinRaiz : Prop :=
  ∃ a b : ℝ, Tendsto (fun n : ℕ => fijaJ nucleoEscogido.J n - n*a) atTop (𝓝 b)

theorem identificacionRaiz : nucleoFisicoJ testigoRaiz.choose nucleoEscogido :=
  testigoRaiz.choose_spec.choose_spec.1

theorem errorRaiz :
    Tendsto (fun n => sumaPares n - fijaJ nucleoEscogido.J n) atTop (𝓝 0) :=
  testigoRaiz.choose_spec.choose_spec.2.1

theorem afinIff : MallaPares ↔ AfinRaiz := testigoRaiz.choose_spec.choose_spec.2.2

/-- El límite afín y los dos cuantificadores físicos son premisas.
    El control de carga de kUno se ha descargado para la raíz real. -/
theorem c2PorExtraccion (hf : ExteriorAbierto) (hi : InteriorAbierto)
    (hm : AfinRaiz) : ReinasFila.Fisico.ObjetivoFinal :=
  c2PorInserciones (exteriorListo hf) (interiorListo hi) (afinIff.mpr hm)

end
end ReinasExtraccion
