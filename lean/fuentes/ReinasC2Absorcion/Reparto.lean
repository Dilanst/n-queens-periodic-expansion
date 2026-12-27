import ReinasUnica.Doble

/-! Artículo 6, distribución de las etiquetas de los sitios cuadráticos.
Se permite la misma etiqueta de línea en cualquier número de puertos.
Los sitios sí son distinguibles, y hay un único factorial global. -/
namespace ReinasC2Absorcion.Reparto
open Finset ReinasUnica
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type} [Fintype ι] (l : ι → ℕ) (S : Type) [Fintype S]

abbrev Sitios := Σ i, Fin (l i)

def gira (b : Bool) : S × S ≃ S × S :=
  if b then Equiv.prodComm S S else Equiv.refl _

/-- Reparte primero los nombres y después fija el sentido de cada sitio. -/
def distribuye (σ : Equiv.Perm (Sitios l)) (ε : Sitios l → Bool) :
    (Sitios l → S × S) ≃ ((i : ι) → Fin (l i) → S × S) :=
  (Equiv.arrowCongr σ.symm (Equiv.refl (S × S))).trans
    ((Equiv.piCongrRight fun z : Sitios l => gira S (ε z)).trans
      (Equiv.piCurry (fun i (_ : Fin (l i)) => S × S)))

variable (F : ∀ i : ι, (Fin (l i) → S × S) → Dos)

theorem distribucion (σ : Equiv.Perm (Sitios l)) (ε : Sitios l → Bool) :
    (∑ x : Sitios l → S × S, ∏ i, F i (distribuye l S σ ε x i)) =
      ∏ i, ∑ y, F i y := by
  rw [Finset.prod_univ_sum (fun i => (univ : Finset (Fin (l i) → S × S))) F]
  have h : Fintype.piFinset (fun i => (univ : Finset (Fin (l i) → S × S))) = univ := by
    ext y
    simp
  rw [h]
  exact Equiv.sum_comp (distribuye l S σ ε) (fun y => ∏ i, F i (y i))

def suma : Dos :=
  fija ((2^(∑ i, l i) * ((∑ i, l i).factorial : ℂ))⁻¹) *
    ∑ σ : Equiv.Perm (Sitios l), ∑ ε : Sitios l → Bool,
      ∑ x : Sitios l → S × S, ∏ i, F i (distribuye l S σ ε x i)

/-- Ninguna independencia estocástica. Las dos sumas internas recorren
funciones arbitrarias. La identidad incluye la familia vacía. -/
theorem cancela : suma l S F = ∏ i, ∑ y, F i y := by
  have hl : Fintype.card (Sitios l) = ∑ i, l i := by
    simp only [Sitios,Fintype.card_sigma,Fintype.card_fin]
  unfold suma
  simp_rw [distribucion]
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_perm,hl,← mul_assoc,← mul_assoc,
    ← map_natCast fija,← map_natCast fija,← map_mul,← map_mul]
  have hn : (2:ℂ)^(∑ i, l i) * ((∑ i, l i).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast (Nat.factorial_pos (∑ i, l i)).ne')
  push_cast
  rw [mul_assoc _ (((∑ i, l i).factorial : ℂ)) _,mul_comm (((∑ i, l i).factorial : ℂ)),
    inv_mul_cancel₀ hn,map_one,one_mul]

end
end ReinasC2Absorcion.Reparto
