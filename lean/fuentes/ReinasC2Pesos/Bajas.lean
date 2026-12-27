import ReinasC2Pesos.Comun
import ReinasC2Pesos.Ramas


/-! Artículo 6. Ventana física completa con a lo sumo una activación,
    a cualquier grado auxiliar. Se reutiliza el cálculo del vacío. -/

namespace ReinasC2Pesos.Bajas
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


open ReinasC2Avance ReinasC2Paso ReinasEnlace ReinasUnion

/-- Las dos lecturas coinciden sobre el primer tramo, incluso si N=0.
No se presupone la coincidencia sobre la ventana grande. -/
theorem corto {N : ℕ} (hN : N ≤ 1) (ht : N ≤ ordenInsercion J n) (G : ℕ) :
    Comun.Iguales (Balance.motor Y) (catalogo n D) L R (viva L Y.x) r N G := by
  apply (Comun.correspondencia _ Y.H (Ramas.regular Y) r N G).mp
  rw [soloDos _ Y.H (Ramas.regular Y) r,
    mismaPrueba _ Y.H (caminoDeRama Y) r _ _ (Ramas.inicio Y)]
  apply (Balance.equivalencia _ (Balance.origen Y) (fun _ => rfl) (Balance.diagonal Y)).mp
  constructor
  · intro a ha g _ hne hp
    have he : a = 0 := by omega
    subst a
    rw [General.sinCociente, (General.sinLineal Y g).1]
    rw [ReinasUnion.Fila.sinSitios Y (by omega) (by omega : 2 ≤ g),mul_zero]
  · exact fun _ _ => ReinasEmpareja.Bloque.uno Y 4
  · intro _ hn
    omega
  · intro _ a ha h2
    omega
  · intro a ha g hg
    have h2 := (mem_Icc.mp hg).1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ha.trans hN) with rfl|rfl
    · rw [General.conCociente]
      have hx : ¬ ReinasCierreDos.Borde.bajoV 0 g := by
        unfold ReinasCierreDos.Borde.bajoV
        omega
      have hu := ReinasC2Campo.Marca.sinSitios Y (ReinasC2Conjunto.Marca.sinSitios G)
        g (mem_Icc.mp hg).2 hx
      rw [Interior.base Y _ _ _ (Nat.lt_succ_self g),Interior.marcada,leeDos,
        ← Ensamble.sectorV Y] at hu
      simpa [Identidad.conMarcaU,Identidad.marcada,show g ≠ 0 by omega,show g ≠ 1 by omega] using hu
    · rw [General.diagonalLineal]
      exact ReinasCierreDos.Marca.serie Y (by omega) _ _

/-- V no tiene grado auxiliar cero, para ningún número de activaciones,
en cualquier motor. -/
theorem sinGrado {s' : ℕ} {K' : ℝ} (M : Motor s' K') (β : Serie2) (a : ℕ) :
    Comun.diagramas M true a 0 = Comun.fisica β true a 0 :=
  (Comun.marcada M β a 0).mp (ReinasDiscos.localCero M β a)

/-- Quedan sólo las entradas que no se deducen de las ventanas anteriores. -/
def restante (N G : ℕ) : Prop :=
  ∀ (m : Bool) (a : ℕ), (if m then 2 ≤ a ∧ a ≤ N else 1 ≤ a ∧ a < N) →
    ∀ g ≤ G, (m = true → 0 < g) →
    Comun.diagramas (Balance.motor Y) m a g =
      Comun.fisica (Comun.tabla (catalogo n D) L R (viva L Y.x) r) m a g

theorem basta {N G : ℕ} (ht : N ≤ ordenInsercion J n) :
    restante Y N G ↔
    Comun.Iguales (Balance.motor Y) (catalogo n D) L R (viva L Y.x) r N G := by
  constructor
  · intro h m a ha g hg
    have hc := corto Y (min_le_right N 1) ((min_le_left N 1).trans ht) G
    cases m
    · change a < N at ha
      by_cases h0 : a = 0
      · exact hc false a (show a < min N 1 from lt_min ha (by omega)) g hg
      · exact h false a (show 1 ≤ a ∧ a < N from ⟨by omega,ha⟩) g hg (by simp)
    · change a ≤ N at ha
      by_cases h1 : a ≤ 1
      · exact hc true a (show a ≤ min N 1 from le_min ha h1) g hg
      · cases g with
        | zero => exact sinGrado _ _ _
        | succ j => exact h true a (show 2 ≤ a ∧ a ≤ N from ⟨by omega,ha⟩) _ hg (fun _ => Nat.succ_pos j)
  · intro h m a ha g hg _
    cases m <;> simp only [Bool.false_eq_true,if_false,if_true] at ha
    · exact h false a ha.2 g hg
    · exact h true a ha.2 g hg

end
end ReinasC2Pesos.Bajas
