import ReinasGanancia.EnunciadosFinal
import ReinasGanancia.Escala
import ReinasGanancia.Divide
import ReinasGanancia.Alinea
import ReinasGanancia.Perdidas
import ReinasExistencia.Enteros

namespace ReinasGanancia
open ReinasTaylor ReinasExistencia ReinasAnaliticas

theorem completa : LeyCompleta := completaCon divide alinea

theorem fibra : LeyFibra := by
  intro P g L hp hr he
  have una (f : ℕ → ℝ) (h : ∀ p, Piezas p f) : ∃ A, ∀ p, Corte f A p := by
    obtain ⟨A,hA⟩ := compatible (fun _ => f) (fun _ _ p => piezas (h p))
    exact ⟨A 1, hA 1 le_rfl⟩
  exact ⟨una _ (fun p => (completa P g L hp hr he p).1),
    fun activo e => una _ (fun p => (completa P g L hp hr he p).2 activo e)⟩

theorem hojas : LeyHojas := by
  intro P p f hp h
  induction h with
  | lista h => exact h
  | fibra g L r t => exact (completa P g L hp r t p).1
  | cruceL g L r t a e => exact (completa P g L hp r t p).2 a e
  | suma s f _ ih => exact Piezas.suma s f ih

theorem ramas : LeyRamas := by
  intro P p f hp h
  induction h with
  | hoja hh => exact piezas (hojas hp hh)
  | @paso p f g aprox _ ih =>
    -- Se comprime cada hijo a sus coeficientes cíclicos ya demostrados.
    -- Así se reutiliza el pliegue triangular sin igualar las profundidades.
    apply arbol (d:=2)
    apply Arbol.paso g aprox
    intro i hi
    obtain ⟨A,hA,hE⟩ := ih i hi
    exact Arbol.paso A hE (fun j hj => Arbol.hoja (hA j hj))

theorem globalReducida : LeyGlobalReducida := by
  intro P D ℓ u hp hr hb h
  have hm : Mallas u := fun j hj p => ramas hp (h j hj p)
  obtain ⟨_,hq,htr⟩ := transferenciaPerdidas D ℓ u hr hb hm
  obtain ⟨A,_,dev,_⟩ := existenciaLocal _ _ htr hm
  exact ⟨hq, serieZ _ (Diagonal A) dev⟩

end ReinasGanancia
