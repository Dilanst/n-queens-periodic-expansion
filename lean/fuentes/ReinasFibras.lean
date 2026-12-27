import ReinasFibras.Paso
import ReinasFibras.Lecturas
import ReinasFibras.Trazas
import ReinasFibras.Permutaciones
import ReinasFibras.Contacto
import ReinasFibras.Paridad
import ReinasFibras.Mayorante
import ReinasFibras.Circulos

namespace ReinasFibras.Hoja
open Filter Topology ReinasDoble.Borde
open ReinasFibras.Ramas
noncomputable section
set_option maxHeartbeats 1200000

/-- La única comparación de tamaños es la desigualdad gráfica a cada
grado. No se exige que el límite de los sumandos exista por separado. -/
theorem prefijoUniforme {C ρ X Y a q U A : ℝ} (hC : 0 ≤ C) (hx : 0 < X) (hy : X < Y)
    (hg : Y*ρ < 1) (ha : 1 < a) (hU : 0 < U) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hsq : q^2 < 1) (hq' : a*q < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : Fin s → Fin s → ℝ) (u H : ℕ → ℝ),
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      (∀ i, 0 ≤ u i) → u 0 ≤ 1 → Recurre u A q (gradoCorte s C ρ Y X / 2) →
      Sucesion ((s:ℝ)/U^3) H →
      (∀ j, j ≤ s → bajo s C ρ Y X j →
        gasto D X j ≤ mezcla u (majorada q ((s:ℝ)/U^3) H) j) →
      prefijo D C ρ Y X ≤ (cotaCirculos A q * (1/(1-a*q)))^2 := by
  filter_upwards [ventana ha hU ((coste C ρ Y + 1)/Real.log (Y/X)),eventually_gt_atTop 0]
    with s hs hs₀
  intro D u H hf hc hu hu₀ hr h hG
  have ht : 0 < (s:ℝ)/U^3 := by positivity
  have hm := hs _ (gradoMenor s hC hx hy hg)
  exact prefijoConvolucion hs₀ hf hc (fun _ hj hb => gradoIncluye hx hy hj hb)
    hu hu₀ hA hsq hr (noNegativa ht hq H) (acumulada h ha ht hq hq' hm) hG

end
end ReinasFibras.Hoja

namespace ReinasFibras.Cierre
open Filter Topology ReinasFirmada.Cierre ReinasFibras.Paso
open ReinasFila.Fisico ReinasPaso ReinasMetas
open ReinasFibras.Hoja (InteriorPrefijo)
open scoped Classical
noncomputable section

/-- El límite es de la suma firmada con base común. -/
def Interior : Prop := ∃ b : ℝ, Tendsto ReinasFibras.Malla.conjunto atTop (𝓝 b)

theorem objetivo (exteriorListo : Exterior) (hojas : InteriorPrefijo) :
    ObjetivoFinal ↔ Interior := by
  obtain ⟨hf,hl⟩ := transfiere exteriorListo hojas
  rw [reduccionFisica hf hl,Interior]
  exact exists_congr ReinasFibras.Malla.reduce

theorem identifica (exteriorListo : Exterior) (hojas : InteriorPrefijo) (b : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal + corrUno) (b + corrDos) ↔
      Tendsto ReinasFibras.Malla.conjunto atTop (𝓝 b) :=
  (cierreConTubo (porRamas exteriorListo) (ReinasFibras.Hoja.transferencia hojas) b).trans
    (ReinasFibras.Malla.reduce b)

theorem suficiente (exteriorListo : Exterior) (hojas : InteriorPrefijo)
    (contactos : Interior) : ObjetivoFinal :=
  (objetivo exteriorListo hojas).mpr contactos

end
end ReinasFibras.Cierre
