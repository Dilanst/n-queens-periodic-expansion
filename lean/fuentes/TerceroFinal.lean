import Corolario3
import ReinasTercero.Cierre3

/-!
# El tercer coeficiente, sin hipótesis y con enunciado elemental

`Elemental.lean` y `Elemental3.lean` sólo importan la biblioteca general y definen con las palabras de los
artículos el recuento, la entropía, su maximizador, ℓ_n, el perfil continuo y b₃. Quien los lea sabe qué se ha
demostrado sin leer nada más del proyecto.
-/
namespace Puente

/-- `thm:third`, sin las fórmulas de K₃ y de B₂. -/
theorem terceroFinal : Elemental.EnunciadoTercero := terceroElemental ReinasTercero.tercerCoeficiente

/-- c₃ se repite cada seis y todo periodo suyo es múltiplo de tres. -/
theorem periodosFinal {c : ℕ → ℤ → ℝ} (hc : Elemental.Desarrollo c) :
    (∀ z, c 3 (z+6) = c 3 z) ∧ ∀ m : ℕ, (∀ z, c 3 (z+m) = c 3 z) → 3 ∣ m :=
  Elemental.periodos terceroFinal hc

end Puente
#print axioms Puente.terceroFinal
#print axioms Puente.periodosFinal
