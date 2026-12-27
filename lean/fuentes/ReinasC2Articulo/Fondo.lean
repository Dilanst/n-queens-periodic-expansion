import ReinasC2Articulo.Segundo
import ReinasC2Articulo.Stirling
import ReinasC2Articulo.MarcaFondo

namespace ReinasC2Articulo.Fondo
open ReinasCoste ReinasConjunto ReinasPuente Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Lema del fondo, enlace.tex. Sólo nudos libres, sin inserciones y sin marca.
El tipo y la lista son los de coste del artículo. -/
def libres (j : ℕ) := (rd_U j).choose.filter fun D => D.q = 0

def vacio (j : ℕ) : ℝ := ∑ D ∈ libres j, ReinasPuente.Fondo.escalar D

theorem caracterizacion (j : ℕ) (D : Diagrama) :
    D ∈ libres j ↔ D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = j ∧ D.q = 0 := by
  rw [libres,mem_filter,(rd_U j).choose_spec.1]
  tauto

theorem suma (j : ℕ) : U j (torresLazos 1) = vacio j := by
  rw [(rd_U j).choose_spec.2, vacio, libres, sum_filter]
  refine sum_congr rfl ?_
  intro D hD
  have hv := ((rd_U j).choose_spec.1 D).mp hD
  split_ifs with h
  · rw [ReinasPuente.Fondo.sumaAxial hv.1 h (by decide : 0 < (1:ℕ))]
    simp
  · exact ReinasPuente.Fondo.nulo h 1

theorem primero : torresB 1 1 = vacio 1 + 3/8 := by
  have s : Icc 1 (1:ℕ) = {1} := by decide
  rw [torresB,ReinasCoste.B,s, sum_singleton,suma]
  norm_num [composiciones,List.range_succ,MarcaFondo.uno]

theorem segundo : torresB 2 1 = vacio 2 - 1/8 := by
  have s : Icc 1 (2:ℕ) = {1,2} := by decide
  rw [torresB,ReinasCoste.B,s,sum_insert (by decide),sum_singleton,suma]
  rw [show vacio 2 - 1/8 = vacio 2 + (-1/8) by ring, ← MarcaFondo.logDos]
  norm_num [composiciones,List.range_succ] <;> ring

/-- Parte exacta que queda por identificar con la integral axial. -/
def SinMarca : Prop := vacio 1 = -7/24 ∧ vacio 2 = 1/8

theorem equivalencia : ReinasPuente.FondoDos ↔ SinMarca := by
  rw [Segundo.fondoIff,primero,segundo,Stirling.uno,Stirling.dos,SinMarca]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end
end ReinasC2Articulo.Fondo
