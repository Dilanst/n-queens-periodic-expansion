import ReinasFisica.Suma
import ReinasFisica.Enlace

/-! Transferencia de orden dos. Se indican en la firma las dos entradas
pendientes y se preservan las tasas de la fila y de llegada. -/
namespace ReinasFisica.Cierre
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas
noncomputable section
set_option maxHeartbeats 3000000


section DosPruebas
open Finset ReinasCorrespondencia ReinasMascara ReinasExtraccion ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRecorte

/-- Para un sitio basta evaluar dos intersecciones canónicas. El segundo
átomo ya no forma parte de las entradas. -/
theorem dosPruebas {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)
    (hn : 0 < ReinasInserta.ordenInsercion J n) (dos : Ordinarios.constante = valorDos)
    (uno : ∀ i j : Fin n, cuatro i j ∈ fibrasFila (catalogo n D) L →
      UnSitio.contacto n s L R C (cuatro i j) (cuatro i j) = 0 ∧
      UnSitio.contacto n s L R C (cuatro i j) {i.val,n+j.val} = 0) :
    ReinasRetorno.Cierre.ordinario Y = ((2*r:ℝ):ℂ)^2 * ReinasRetorno.Cierre.precio Y := by
  apply recuento Y hn dos
  intro a ha e he h₁ h₂
  rw [pagos.2]
  obtain ⟨i,j,rfl⟩ : ∃ i j : Fin n, a = cuatro i j := by
    rcases Peso.clasifica ha with h|h|⟨i,_,j,_,rfl⟩
    · exact h
    · omega
    have hl := card_insert_le i ({j} : Finset ℕ)
    rw [card_singleton] at hl
    omega
  rcases Peso.clasifica he with ⟨u,v,rfl⟩|he'|⟨u,hu,v,hv,rfl⟩
  · have ht : (i,j) = (u,v) := by
      by_contra hn'
      have := encuentro i j u v hn'
      omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    rw [inter_self]
    exact (uno i j ha).1
  · have := (card_le_card (inter_subset_right : cuatro i j ∩ e ⊆ e)).trans he'
    omega
  have ht : cuatro i j ∩ {u,v} = ({u,v}:Finset ℕ) := by
    apply eq_of_subset_of_card_le inter_subset_right
    have hl := card_insert_le u ({v} : Finset ℕ)
    rw [card_singleton] at hl
    omega
  have hf : u ∈ cuatro i j := (mem_inter.mp (show u ∈ cuatro i j ∩ {u,v} by rw [ht];simp)).1
  have hg : v ∈ cuatro i j := (mem_inter.mp (show v ∈ cuatro i j ∩ {u,v} by rw [ht];simp)).1
  obtain ⟨hR,hC⟩ := cortesCuatro (show cuatro i j ⊆ L from (mem_filter.mp ha).2)
  have hu' : u = i.val := mem_singleton.mp (by rw [←hR];exact mem_inter.mpr ⟨hf,hu⟩)
  have hv' : v = n+j.val := mem_singleton.mp (by rw [←hC];exact mem_inter.mpr ⟨hg,hv⟩)
  rw [ht,hu',hv']
  exact (uno i j ha).2

end DosPruebas

theorem transferencia (filas : B5) (hojas : ReinasFisica.Hoja.B6) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasRetorno.Cierre.transferencia
    (ReinasRetorno.Cierre.reduce.mpr (reduce.mp filas)) (ReinasFisica.Hoja.reduce hojas)

theorem objetivo (filas : B5) (hojas : ReinasFisica.Hoja.B6) :
    ObjetivoFinal ↔ ReinasFibras.Cierre.Interior :=
  ReinasRetorno.Cierre.objetivo
    (ReinasRetorno.Cierre.reduce.mpr (reduce.mp filas)) (ReinasFisica.Hoja.reduce hojas)

end
end ReinasFisica.Cierre
