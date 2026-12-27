import ReinasC2Absorcion.Reparto
import ReinasC2Absorcion.Caminos

/-! Del puerto de los dos extremos a TODOS los sitios de una red.
El reparto común actúa sólo sobre los sitios y no mueve los extremos.
La pareja que ocupa el índice cero se suma por separado. -/
namespace ReinasC2Absorcion.Producto
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos ReinasC2Paso.Ensamble
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ)

def separa (k : ℕ) :
    (S × S) × (Fin k → S × S) ≃ (PuertoDoble k → S) :=
  (Fin.consEquiv (fun _ : Fin (k+1) => S × S)).trans
    ((Equiv.piCongrRight fun _ : Fin (k+1) => (Equiv.boolArrowEquivProd ↥S).symm).trans
      (Equiv.curry (Fin (k+1)) Bool ↥S).symm)

def patron (k : ℕ) : Abierto k :=
  Classical.choice (Fintype.card_pos_iff.mp (by rw [cuentaAbiertos]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos k)))

def largo (o : Option (Fin N)) : ℕ := o.elim 0 (fun l => l.val+1)

/-- La ausencia de un sitio se representa por la columna directa,
que todavía distingue qué terminal pide una identidad. -/
def tramoFisico (t : Perfil) (i j : S) :
    (o : Option (Fin N)) → (Fin (largo N o) → S × S) → Dos
  | none, _ => directa (punta t.1) (punta t.2) E i j
  | some l, x => (-1:Dos)^l.val * ∑ e : S × S,
      Caminos.peso S β δ t i j (patron (l.val+1)) (separa S (l.val+1) (e,x))

theorem porOpcion (t : Perfil) (i j : S) (l : Fin N) :
    (∑ x, tramoFisico S β δ E N t i j (some l) x) =
      (-1:Dos)^l.val * Caminos.suma S β δ l.val t i j := by
  rw [Caminos.porLongitud,← Caminos.unCamino S β δ l.val t i j (patron (l.val+1)),
    ← Equiv.sum_comp (separa S (l.val+1))
      (Caminos.peso S β δ t i j (patron (l.val+1))),Fintype.sum_prod_type]
  simp only [tramoFisico,← mul_sum]
  rw [sum_comm]
  rfl

theorem porEnlace (t : Perfil) (i j : S) :
    (∑ o : Option (Fin N), ∑ x, tramoFisico S β δ E N t i j o x) =
      matrizFinita S β δ E N t i j := by
  rw [← Caminos.absorbe,Caminos.emparejada,Fintype.sum_option]
  simp_rw [porOpcion]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  change (∑ _ : Fin 0 → S × S, directa (punta t.1) (punta t.2) E i j) = _
  simp

variable {ι : Type} [Fintype ι] (t : ι → Perfil) (i j : ι → S)

def todas : Dos :=
  ∑ o : ι → Option (Fin N),
    Reparto.suma (fun p => largo N (o p)) ↥S
      (fun p => tramoFisico S β δ E N (t p) (i p) (j p) (o p))

/-- El mismo factorial se cancela incluso cuando coinciden las líneas,
y el producto se toma antes de extraer el coeficiente auxiliar. -/
theorem producto :
    todas S β δ E N t i j = ∏ p, matrizFinita S β δ E N (t p) (i p) (j p) := by
  unfold todas
  simp_rw [Reparto.cancela,← porEnlace]
  rw [Finset.prod_univ_sum (fun _ : ι => (univ : Finset (Option (Fin N))))
    (fun p o => ∑ x, tramoFisico S β δ E N (t p) (i p) (j p) o x)]
  have h : Fintype.piFinset (fun _ : ι => (univ : Finset (Option (Fin N)))) = univ := by
    ext y
    simp
  rw [h]

/-- En una sola identidad, reparto global y suma directa sobre
todos los emparejamientos abiertos de cada enlace. -/
theorem emparejamientos :
    todas S β δ E N t i j =
      ∏ p, Caminos.emparejada S β δ E N (t p) (i p) (j p) := by
  rw [producto]
  exact prod_congr rfl fun p _ => (Caminos.absorbe S β δ E N (t p) (i p) (j p)).symm

end
end ReinasC2Absorcion.Producto
