import ReinasEmpareja.Precios

/-! B6. Transporte de los rellenos de la máscara física a las permutaciones
de la matriz cuadrada. Se conservan las distancias en el tablero original. -/
namespace ReinasEmpareja.Rellenos
open Finset
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal filasRuta)
open ReinasTrayecto (numerados)
open ReinasPaso (FilaLibre ColumnaLibre Relleno SinAtaques)
open ReinasExistencia (terminan)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

variable {n t s : ℕ} {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}

def eje {S : Finset (Fin n)} {f : Fin s → Fin n}
    (hi : Function.Injective f) (he : univ.image f = S) : Fin s ≃ ↥S := by
  have hm (i : Fin s) : f i ∈ S := by rw [← he]; exact mem_image_of_mem f (mem_univ i)
  refine Equiv.ofBijective (fun i => ⟨f i,hm i⟩) ⟨?_,?_⟩
  · intro i j hij
    exact hi (congrArg Subtype.val hij)
  · intro x
    have hx : x.val ∈ univ.image f := by rw [he]; exact x.property
    obtain ⟨i,_,hi'⟩ := mem_image.mp hx
    exact ⟨i,Subtype.ext hi'⟩

def filas (h : numerados π t z R G) : Fin (n-t) ≃ FilaLibre (filasRuta π t) :=
  eje h.1 h.2.2.1

def columnas (h : numerados π t z R G) : Fin (n-t) ≃ ColumnaLibre (filasRuta π t) z :=
  eje h.2.1 h.2.2.2

def rellena (h : numerados π t z R G) :
    Equiv.Perm (Fin (n-t)) ≃ Relleno (filasRuta π t) z :=
  (filas h).equivCongr (columnas h)

theorem lectura (h : numerados π t z R G) (σ : Equiv.Perm (Fin (n-t))) (i : Fin (n-t)) :
    rellena h σ (filas h i) = columnas h (σ i) := by
  rw [rellena,Equiv.equivCongr_apply_apply,Equiv.symm_apply_apply]

/-- El primer filtro comprueba el prefijo fijo. El segundo comprueba
los ataques entre dos elecciones nuevas dentro de la permutación. -/
theorem legal (h : numerados π t z R G) (σ : Equiv.Perm (Fin (n-t))) :
    SinAtaques (filasRuta π t) z (rellena h σ) ↔
      (∀ i, (i,σ i) ∈ Precios.mascara π t z R G) ∧
      (∀ i j, i ≠ j → ¬Precios.original R G (i,σ i) (j,σ j)) := by
  have sitio (i : Fin (n-t)) :
      (i,σ i) ∈ Precios.mascara π t z R G ↔
        ReinasPaso.mascara (filasRuta π t) z (filas h i) (columnas h (σ i)) := by
    rw [Precios.mascara,mem_filter,and_iff_right (mem_univ _)]
    exact Precios.vivaIff π t z (filas h i) (columnas h (σ i))
  constructor
  · rintro ⟨hm,hd⟩
    constructor
    · intro i
      have hs := hm (filas h i)
      rw [lectura] at hs
      exact (sitio i).mpr hs
    · intro i j hij ha
      have he := hd (filas h i) (filas h j) (fun e => hij ((filas h).injective e))
      rw [lectura,lectura] at he
      exact he ((Precios.porDistancia R G (i,σ i) (j,σ j)).mp ha).2
  · rintro ⟨hm,hd⟩
    constructor
    · intro x
      obtain ⟨i,rfl⟩ := (filas h).surjective x
      rw [lectura]
      exact (sitio i).mp (hm i)
    · intro x y
      obtain ⟨i,rfl⟩ := (filas h).surjective x
      obtain ⟨j,rfl⟩ := (filas h).surjective y
      intro hne
      have hij : i ≠ j := fun e => hne (congrArg (filas h) e)
      rw [lectura,lectura]
      intro he
      exact hd i j hij ((Precios.porDistancia R G (i,σ i) (j,σ j)).mpr
        ⟨fun e => hij (Prod.mk.inj e).1,he⟩)

/-- Identidad de conteo antes de introducir los pesos de las torres. -/
theorem cuenta (hz : ParcialLegal π t z) (h : numerados π t z R G) :
    terminan (filasRuta π t) z =
      (((univ : Finset (Equiv.Perm (Fin (n-t)))).filter (fun σ =>
        (∀ i, (i,σ i) ∈ Precios.mascara π t z R G) ∧
        (∀ i j, i ≠ j → ¬Precios.original R G (i,σ i) (j,σ j)))).card : ℝ) := by
  have he : terminan (filasRuta π t) z = ReinasPaso.cuentaResidual (filasRuta π t) z :=
    ReinasPaso.terminanMascara (show ReinasPaso.LegalEn (filasRuta π t) z from hz.2)
  rw [he,ReinasPaso.cuentaResidual,ReinasPaso.residuales]
  refine congrArg (Nat.cast : ℕ → ℝ) ?_
  symm
  refine Finset.card_equiv (rellena h) fun σ => ?_
  simp only [mem_filter,mem_univ,true_and]
  exact (legal h σ).symm

end
end ReinasEmpareja.Rellenos
