import ReinasUnion.Fila
import ReinasUnion.Actividad

namespace ReinasUnion.Terminal
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasComponentes ReinasNexos ReinasInserta ReinasDiscos
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFisica ReinasFibras.Insercion
open ReinasTrayecto hiding soporte accion valor
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
variable {n s J p : ℕ} {L R C U : Finset ℕ} {b B K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

/-- La etiqueta axial del extremo de la marca se puede sumar con cualquiera
de las orientaciones del campo. El factor c es independiente de esa etiqueta. -/
theorem sale (hN : 0 < ordenInsercion J n) {i : Linea} (hi : i ∈ Vacio.eje n R C)
    (F : Fam) (hf : Extremos.eje F) (x y giro : Bool) (c : ℂ) :
    (∑ μ ∈ (Balance.motor Y).T.lineas F, c *
      (if giro then Vacio.campoLeido (Balance.motor Y).etiquetas (Vacio.modelo x y) (F,μ) i
       else Vacio.campoLeido (Balance.motor Y).etiquetas (Vacio.modelo x y) i (F,μ))) = 0 := by
  let z : ℂ := if x = false ∧ y = false then ((2*r:ℝ):ℂ) else 0
  have he (μ) (hm : μ ∈ (Balance.motor Y).T.lineas F) :
      (if giro then Vacio.campoLeido (Balance.motor Y).etiquetas (Vacio.modelo x y) (F,μ) i
       else Vacio.campoLeido (Balance.motor Y).etiquetas (Vacio.modelo x y) i (F,μ)) =
        z * Vacio.H Y i (F,μ) := by
    have hv : (F,μ) ∈ soporte n L :=
      (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (F,μ)).mp hm
    have ha := Vacio.enEje Y hv hf
    split
    · rw [Vacio.campoInsertado Y hN x y ha hi,Vacio.simetria Y (F,μ) i]
      simp [z,ite_mul]
    rw [Vacio.campoInsertado Y hN x y hi ha]
    simp [z,ite_mul]
  rw [← mul_sum,sum_congr rfl he,← mul_sum,Vacio.porFamilia Y hi F hf,mul_zero,mul_zero]

end
end ReinasUnion.Terminal

namespace ReinasUnion
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas Filter Topology

/-- La comparación de inserciones y la llegada física son independientes. -/
theorem tasas (h5 : ReinasUnion.Fila.Pendiente) (h6 : ReinasUnion.Empalme.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (Fila.transferencia.mpr h5) (Empalme.transferencia h6)

/-- Estado del segundo coeficiente. La existencia del límite de malla
es una proposición separada y el teorema conserva las dos premisas. -/
theorem objetivo (h5 : ReinasUnion.Fila.Pendiente) (h6 : ReinasUnion.Empalme.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasTriple.Malla.exterior atTop (𝓝 b) :=
  (ReinasFisica.Cierre.objetivo (Fila.transferencia.mpr h5) (Empalme.transferencia h6)).trans
    ReinasTriple.Malla.reduce

end ReinasUnion
