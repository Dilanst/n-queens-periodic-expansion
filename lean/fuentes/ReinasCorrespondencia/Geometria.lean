import ReinasCorrespondencia.Tablero
import ReinasCorrespondencia.Cruces

namespace ReinasCorrespondencia
open Finset ReinasInserta ReinasExtraccion ReinasTrayecto ReinasMascara ReinasPaso
open ReinasEstabilidad ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

variable {n : ℕ} {L : Finset ℕ} {i j : Linea} {c : Linea → ℕ}

theorem aridadCatalogo (n : ℕ) (L : Finset ℕ) :
    ∀ e ∈ catalogo n L, e.card ≤ 4 := by
  intro e he
  rcases enCatalogo.mp he with h|⟨a,_,b,_,rfl⟩
  · rcases (memAtomo.mp h).2 with ⟨a,b,rfl⟩|⟨k,_,_,rfl⟩
    · exact (ReinasMascara.cardCuatro a b).le
    · simp
  · exact (card_insert_le _ _).trans (by simp)

theorem dosFijanSitio {a b : ℕ} (h : a ≠ b) {u v r t : Fin n}
    (ha : a ∈ cuatro u v) (hb : b ∈ cuatro u v)
    (ha' : a ∈ cuatro r t) (hb' : b ∈ cuatro r t) :
    cuatro u v = cuatro r t := by
  simp only [cuatro,mem_insert,mem_singleton,ReinasEnergia.idD,ReinasEnergia.idA] at ha hb ha' hb'
  have hh : u.val = r.val ∧ v.val = t.val := by omega
  rw [Fin.ext hh.1,Fin.ext hh.2]

theorem formaDeCruce {e : Finset ℕ} (hc : Function.Injective c)
    (he : e ∈ catalogo n L) (h : comun c i j e) :
    e = {c i,c j} ∨ ∃ u v : Fin n, e = cuatro u v := by
  obtain ⟨hne,hi,hj⟩ := h
  have h' := hc.ne hne
  rcases enCatalogo.mp he with hh|⟨a,_,b,_,rfl⟩
  · rcases (memAtomo.mp hh).2 with ⟨u,v,rfl⟩|⟨k,_,_,rfl⟩
    · exact Or.inr ⟨u,v,rfl⟩
    · simp only [mem_singleton] at hi hj
      exact False.elim (h' (hi.trans hj.symm))
  · left
    simp only [mem_insert,mem_singleton] at hi hj
    ext k
    simp only [mem_insert,mem_singleton]
    omega

theorem multiplicidadDos (n : ℕ) (L : Finset ℕ) (hc : Function.Injective c)
    (i j : Linea) : ((catalogo n L).filter (comun c i j)).card ≤ 2 := by
  let S := (catalogo n L).filter (comun c i j)
  by_cases h : ∃ u v : Fin n, cuatro u v ∈ S
  · obtain ⟨u,v,hu⟩ := h
    obtain ⟨hne,hi,hj⟩ := (mem_filter.mp hu).2
    have hs : S ⊆ { {c i,c j},cuatro u v } := by
      intro e he
      obtain ⟨hm,hx⟩ := mem_filter.mp he
      rw [mem_insert,mem_singleton]
      rcases formaDeCruce hc hm hx with hp|⟨r,t,rfl⟩
      · exact Or.inl hp
      · exact Or.inr (dosFijanSitio (hc.ne hne) hx.2.1 hx.2.2 hi hj)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  · have hs : S ⊆ { {c i,c j} } := by
      intro e he
      obtain ⟨hm,hx⟩ := mem_filter.mp he
      rw [mem_singleton]
      rcases formaDeCruce hc hm hx with hp|⟨r,t,rfl⟩
      · exact hp
      · exact False.elim (h ⟨r,t,he⟩)
    exact (card_le_card hs).trans (by simp)

theorem incidenciasCatalogo {s : ℕ} {B R : ℝ} {S : Finset Linea}
    {x : Finset ℕ → ℂ → ℂ} (hs : 0 < s) (hb : 0 ≤ B) (hc : Function.Injective c)
    (hf : ∀ e ∈ catalogo n L, DifferentiableOn ℂ (x e) (Metric.closedBall 0 R))
    (hm : ∀ z : ℂ, ‖z‖ = R → ∀ i, precioLinea (catalogo n L) x z (c i) ≤ B)
    (hp : ∀ i j, ∀ e ∈ catalogo n L, comun c i j e →
      ∀ z : ℂ, ‖z‖ = R → ‖x e z - x e 0‖ ≤ 2*B/s) :
    Incidencias S (catalogo n L) (cruce c x) R (4*B) s :=
  incidenciasFisicas hs hb hc.injOn (aridadCatalogo n L) hf hm (multiplicidadDos n L hc) hp

end
end ReinasCorrespondencia
