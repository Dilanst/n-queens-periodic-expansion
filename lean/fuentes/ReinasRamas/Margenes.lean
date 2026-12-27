import ReinasFibras

namespace ReinasRamas.Margenes
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior ReinasRefina ReinasFibras.Insercion
open ReinasTrayecto ReinasMascara ReinasPaso ReinasEstabilidad ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C e : Finset ℕ}
  {w : Finset ℕ → ℂ → ℂ}

theorem unEje (Y : DatosRama n s J p b B K r D L R C w)
    (he : e ∈ fibrasFila (catalogo n D) L) : (e ∩ R).card ≤ 1 :=
  (Y.H.ejes e he).2

/-- Una fila del catálogo exterior no puede admitirse como vacante.
Esto se aplica también al restringir una rama a sus líneas vivas. -/
theorem sinVacante {i : ℕ} (hi : i ∈ ReinasCorrespondencia.filas n D) : ({i} : Finset ℕ) ∉ catalogo n D := by
  intro h
  have he := (ejesCatalogo h).1
  have hn : i ∉ ReinasCorrespondencia.columnas n D := disjoint_left.mp (ReinasCorrespondencia.separacion n D) hi
  simp [singleton_inter_of_mem hi,singleton_inter_of_not_mem hn] at he

/-- Fuera de los dos ejes, el fondo exige una vacante por cada índice.
Toda pieza de cardinal mayor que uno contiene una fila del catálogo. -/
theorem sola (Y : DatosRama n s J p b B K r D L R C w)
    (he : e ∈ fibrasFila (catalogo n D) L) (hz : (e ∩ R).card = 0) : e.card = 1 := by
  have hc : (e ∩ C).card = 0 := (Y.H.ejes e he).1.symm.trans hz
  have h (i : ℕ) (hi : i ∈ e) (hf : i ∈ ReinasCorrespondencia.filas n D) : False := by
    have hr : i ∉ R := fun h => (show 0 < (e ∩ R).card from
      card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,h⟩⟩).ne' hz
    have hk : i ∉ C := fun h => (show 0 < (e ∩ C).card from
      card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,h⟩⟩).ne' hc
    exact sinVacante hf (Y.H.vac i ((mem_filter.mp he).2 hi) hr hk)
  rcases enCatalogo.mp (mem_filter.mp he).1 with ha|⟨i,hi,j,_,rfl⟩
  · obtain ⟨hs,ha⟩ := memAtomo.mp ha
    rcases ha with ⟨i,j,rfl⟩|⟨k,_,_,rfl⟩
    · have hi := (filasOriginales i j i).mpr rfl
      exact (h i.val hi (enFilas.mpr ⟨hs hi,i.isLt⟩)).elim
    · exact card_singleton _
  · exact (h i (mem_insert_self _ _) hi).elim

/-- La derivada en el origen se cancela en cada línea viva, incluidas
las oblicuas. Se diferencia la identidad de margen en un entorno. -/
theorem derivada (Y : DatosRama n s J p b B K r D L R C w) {i : ℕ} (hi : i ∈ L) :
    (∑ e ∈ fibrasFila (catalogo n D) L, if i ∈ e then dx (viva L Y.x) 0 e else 0) = 0 := by
  rw [← sum_filter]
  have h := HasDerivAt.sum (u:=ramaFila (catalogo n D) L i) (A:=viva L Y.x)
    (A':=dx (viva L Y.x) 0) (x:=(0:ℂ))
    (fun a ha => ((caminoDeRama Y).pesos a (mem_filter.mp ha).1).differentiableAt.hasDerivAt)
  apply h.unique
  exact (hasDerivAt_const (0:ℂ) (1:ℂ)).congr_of_eventuallyEq
    (Y.hm.mono fun _ hm => margenVivo hm i hi)

end
end ReinasRamas.Margenes
