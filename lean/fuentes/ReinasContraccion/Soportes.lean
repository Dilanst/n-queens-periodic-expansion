import ReinasContraccion.Cruda
import ReinasContraccion.Inversa

/-! El polinomio de parciales se reconstruye sumando los monomios de
soporte simple después de invertir la forma cuadrática. -/
namespace ReinasContraccion.Soportes
open Finset ReinasTransferencias ReinasCatalogo ReinasCatalogo.Masa
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

theorem soporte (j : ℕ) (f : Fin (2*j) → Lado k)
    (hf : f ∈ Piernas.etiquetas (Lado k) (2*j)) :
    Piernas.wick (fun a b => Canonico.axial Y (f a) (f b)) j univ =
      ∑ S : Finset (Lado k), if univ.image f = S then Cruda.W Y j S.val else 0 := by
  have hi := Wick.numeracion.mp hf
  rw [← Cruda.lee Y j f _ (by simp)]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]
  rw [Finset.image_val,Multiset.dedup_eq_self.mpr
      ((Multiset.nodup_map_iff_of_injective hi).mpr univ.nodup)]

theorem simple (j : ℕ) : Wick.desnudo Y j = ∑ S : Finset (Lado k), Cruda.W Y j S.val := by
  have hx (f : Fin (2*j) → Lado k) (hf : f ∈ Piernas.etiquetas (Lado k) (2*j)) :=
    soporte Y j f hf
  rw [Wick.desnudo,Wick.suma]
  simp only [one_mul]
  rw [sum_congr rfl hx,sum_comm,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : S.card = 2*j
  · rw [← sum_filter,sum_const,Wick.multiplicidad hs,nsmul_eq_mul,inv_mul_cancel_left₀]
    exact_mod_cast (Nat.factorial_pos (2*j)).ne'
  · have h0 := Cruda.cero Y j S.val hs
    simp [h0]

def campo (j : ℕ) := Inversa.H (Cruda.W Y) j

theorem centrada (hf : ∀ i, ∑ t, Y i t = 1) (hc : ∀ t, ∑ i, Y i t = 1)
    (j p : ℕ) :
    Inversa.centrada (Pares.V (Cruda.W Y) j p) :=
  Inversa.vestida _ _ _ (Inversa.cruda _ (Canonico.axial Y)
    (Wick.centrado Y hf hc) (Cruda.abre Y) (Cruda.cero Y) j)

theorem lineal (hf : ∀ i, ∑ t, Y i t = 1) (hc : ∀ t, ∑ i, Y i t = 1)
    (j : ℕ) : Inversa.centrada (campo Y j) := by
  intro u
  simp only [campo,Inversa.H,Multiset.card_cons]
  exact centrada Y hf hc j ((u.card+1)/2) u

theorem impar (j : ℕ) (u : Multiset (Lado k)) (ho : u.card % 2 ≠ 0) : campo Y j u = 0 := by
  unfold campo Inversa.H Pares.V
  rw [Pares.grado (Cruda.W Y) (Cruda.cero Y) j _ u (by omega), mul_zero]

theorem grande (j : ℕ) (u : Multiset (Lado k)) (ho : 2*j < u.card) : campo Y j u = 0 := by
  unfold campo Inversa.H Pares.V
  rw [Pares.grado (Cruda.W Y) (Cruda.cero Y) j _ u (by omega), mul_zero]

theorem reconstruye (j : ℕ) :
    Wick.desnudo Y j =
    ∑ S : Finset (Lado k), Inversa.expPar j (campo Y j) S.val := by
  rw [simple]
  exact sum_congr rfl fun S _ => (Inversa.deshace (Cruda.W Y) (Cruda.cero Y) j S.val).symm

end
end ReinasContraccion.Soportes

