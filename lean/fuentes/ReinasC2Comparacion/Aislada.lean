import ReinasC2Soportes

/-! La aproximación del menor comparte las cancelaciones de la legalidad.
Las afirmaciones también sirven para funciones de la carta no aproximadas. -/
namespace ReinasC2Comparacion.Aislada
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja
open ReinasEmpareja.Local (Sitio)
open ReinasInserta (diferenciaActiva invierteActiva)
open ReinasC2Soportes
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600

open ReinasC2Paso.Campo (Escalar)
open ReinasRealiza.Puente (extremo)
open ReinasNexos.Aisladas (cubierta)
open ReinasExtraccion (ejesLibres)
variable {s : ℕ} {M : Fin s → Fin s → ℝ} {D : Sitio s → Sitio s → Prop}
  {f : Escalar s} {i j : Sitio s} {U Y : Finset (Sitio s)}

theorem cero (hs : Symmetric D) (hi : i ∈ U) (ha : ∀ j ∈ U, j ≠ i → ¬ D i j) :
    Coef.pieza M D f U = 0 := by
  unfold Coef.pieza
  rw [ReinasNexos.Aisladas.sola hs hi ha]
  simp

theorem misma (hs : Symmetric D) (hi : i ∉ Y) (ha : ∀ j ∈ Y, ¬ D i j) :
    Bloque.masa M D f (insert i Y) = Bloque.masa M D f Y := by
  unfold Bloque.masa
  rw [sum_powerset_insert hi]
  have hz : (∑ Z ∈ Y.powerset, Coef.pieza M D f (insert i Z)) = 0 := by
    refine sum_eq_zero fun Z hZ => cero hs (mem_insert_self _ _) ?_
    intro j hj hneq
    exact ha j (mem_powerset.mp hZ ((mem_insert.mp hj).resolve_left hneq))
  rw [hz,add_zero]

theorem descarta (hs : Symmetric D) (hu : ¬ cubierta D U) :
    diferenciaActiva (Bloque.aprox M D f) U = 0 := by
  unfold cubierta at hu
  push_neg at hu
  obtain ⟨i,hi,ha⟩ := hu
  have hz := ReinasRamas.Perdidas.diferenciaInserta (not_mem_erase i U) (Bloque.aprox M D f)
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at hz
  rw [insert_erase hi] at hz
  rw [hz,diferenciaActiva]
  refine sum_eq_zero fun V hV => ?_
  have hv (j) (hj : j ∈ V) := mem_erase.mp (mem_powerset.mp hV hj)
  have h₀ : i ∉ V := fun h => (hv i h).1 rfl
  have he := misma (M:=M) (f:=f) hs h₀ (fun j hj => ha j (hv j hj).2 (hv j hj).1)
  simp only [Bloque.aprox,he,sub_self,mul_zero]

theorem quitaFiltro (hs : Symmetric D) (A : Finset (Sitio s)) (d : ℕ) :
    Conteo.corte A D (Bloque.aprox M D f) d =
    extremo A (Bloque.aprox M D f) d := by
  rw [Conteo.corte,ReinasRealiza.Puente.extremo,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : cubierta D U
  · simp only [h,and_true]
  simp [descarta (M:=M) (f:=f) hs h]

theorem vacio (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop) (hf : f ∅ = 0) :
    Bloque.aprox M D f ∅ = 0 := by
  simp [Bloque.aprox,Bloque.masa,Coef.vacia M D hf]

theorem unica (M : Fin s → Fin s → ℝ) (hs : Symmetric D) (hf : f ∅ = 0) (i : Sitio s) :
    Bloque.aprox M D f {i} = 0 := by
  exact (congrArg Real.log (misma (M:=M) (f:=f) hs (not_mem_empty i)
    (by simp))).trans (vacio M D hf)

theorem par (hs : Symmetric D) (hf : f ∅ = 0)
    (hne : i ≠ j) (hd : D i j) (hl : ejesLibres {i,j}) :
    diferenciaActiva (Bloque.aprox M D f) {i,j} =
      Real.log (1 - M i.1 i.2 * M j.1 j.2 * Real.exp (f {i,j})) := by
  have hi : i ∉ ({j} : Finset (Sitio s)) := by simpa using hne
  have hi0 : Coef.pieza M D f {i} = 0 := cero hs (mem_singleton_self i)
    (fun a h hne' => False.elim (hne' (mem_singleton.mp h)))
  have hj0 : Coef.pieza M D f {j} = 0 := cero hs (mem_singleton_self j)
    (fun a h hne' => False.elim (hne' (mem_singleton.mp h)))
  have hij : Coef.pieza M D f {i,j} = -(M i.1 i.2 * M j.1 j.2 * Real.exp (f {i,j})) := by
    have e := Oblicuas.par D hne hd
    rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
      (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at e
    rw [Coef.pieza,if_pos hl,e,prod_insert hi,prod_singleton]
    ring
  have hp := ReinasTerna.Pares.forma hne (Bloque.aprox M D f)
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at hp
  rw [hp,unica M hs hf j,unica M hs hf i,vacio M D hf]
  simp only [sub_zero]
  unfold Bloque.aprox Bloque.masa
  rw [sum_powerset_insert hi]
  rw [show ({j} : Finset (Sitio s)) = insert j ∅ by rfl,
    sum_powerset_insert (not_mem_empty j),sum_powerset_insert (not_mem_empty j)]
  simp [Coef.vacia M D hf,hi0,hj0,hij,sub_eq_add_neg]

end
end ReinasC2Comparacion.Aislada
