import ReinasEmpareja.Precios
import ReinasEmpareja.Prescribe

/-! B6. Un mismo etiquetado de los ejes, un mismo soporte físico y una
sola ley de prescripciones para el precio por sitio y el precio total. -/
namespace ReinasEmpareja.Local
open Finset Filter ReinasRecorte ReinasExtraccion ReinasRamas.Perdidas
open ReinasInserta (diferenciaActiva)
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasTrayecto (numerados Corto atomos vivas)
open ReinasMascara (cuatro)
open ReinasDiscos.Ancla (Clase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2200

abbrev Sitio (s : ℕ) := Fin s × Fin s

variable {s n t L : ℕ} {C ρ K α : ℝ}
    {π : OrdenFila n} {z : Posicion n}
    {R G : Fin (n-t) → Fin n}

/-- El orden usado para revelar sitios no identifica los dos ejes. -/
def orden (i : Sitio s) : ℕ := Nat.pair i.1.val i.2.val

theorem inyectivo : Function.Injective (orden (s:=s)) := by
  intro i j he
  unfold orden at he
  rw [Nat.pair_eq_pair] at he
  exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

def v (D : Sitio s → Sitio s → Prop) (P : Finset (Sitio s) → ℝ) (i : Sitio s) :=
  Precios.lineal D i (fun j => P {i,j})

/-- K uniformiza todas las prescripciones. En los pares usados por v
se conserva la constante explícita 2 C². -/
structure Cotas (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (P : Finset (Sitio s) → ℝ) (C K α : ℝ) : Prop where
  ley : P = pIncluye M
  positiva : 0 < perHoja M
  origen : P ∅ = 1
  noNeg : ∀ T, 0 ≤ P T
  todas : ∀ T, |P T| ≤ (K/s)^T.card
  par : ∀ T : Finset (Sitio s), T.card = 2 → |P T| ≤ (2*C^2/s)^2
  tam : A.card ≤ s^2
  grado : ∀ i ∈ A, ((A.filter (fun j => D i j)).card:ℝ) ≤ 2*α*s
  sitio : ∀ r i, i ∈ A →
    normaSitios (anteriores A r i) (v D P i) ≤ 4*α*(2*C^2)^2/s
  total : ∀ r, (∑ i ∈ A, normaSitios (anteriores A r i) (v D P i)) ≤ 4*α*(2*C^2)^2*s

theorem Cotas.activacion {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {P : Finset (Sitio s) → ℝ}
    (h : Cotas A D M P C K α) (g : Finset (Sitio s) → ℝ) (h0 : g ∅ = 1) :
    activaMenor M g ∅ = 1 ∧
    ∀ T, diferenciaActiva (activaMenor M g) T = diferenciaActiva g T * P T := by
  have hf (T : Finset (Sitio s)) :
      diferenciaActiva (activaMenor M g) T = diferenciaActiva g T * P T := by
    rw [h.ley,diferenciaMenor]
  exact ⟨by simpa [diferenciaActiva,h0,h.origen] using hf ∅,hf⟩

/-- Reserva la mitad del umbral de la guarda para el defecto de grado superior. -/
theorem Cotas.cuarto {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {P : Finset (Sitio s) → ℝ}
    (h : Cotas A D M P C K α) (hs : 16*α*(2*C^2)^2 ≤ (s:ℝ))
    (r : Sitio s → ℕ) {i : Sitio s} (hi : i ∈ A) :
    normaSitios (anteriores A r i) (v D P i) ≤ 1/4 := by
  have hp : (0:ℝ) < s := by exact_mod_cast Nat.zero_lt_of_lt i.1.isLt
  refine (h.sitio r i hi).trans ((div_le_iff₀ hp).mpr ?_)
  linarith only [hs]

theorem porMascara (hα : 0 ≤ α) (hc : Corto π t z α) (he : numerados π t z R G)
    {M : Fin (n-t) → Fin (n-t) → ℝ} (h : Clase M C ρ)
    (hf : ∀ i, ∑ j, M i j = 1) (hg : ∀ j, ∑ i, M i j = 1)
    (m : Prescribe.Margen C ρ L) (hs : 4*(L:ℝ)*(L+2)*C^2 ≤ ((n-t:ℕ):ℝ))
    (hu : ∀ T, |pIncluye M T| ≤ (K/((n-t:ℕ):ℝ))^T.card) :
    Cotas (Precios.mascara π t z R G) (Precios.original R G) M (pIncluye M) C K α := by
  have hp := Prescribe.dos h hf hg m hs
  have hl : 4*(L:ℝ)*L*C^2 ≤ ((n-t:ℕ):ℝ) := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (L:ℝ) ≤ L+2 by linarith) (by positivity : (0:ℝ) ≤ 4*L)) (sq_nonneg C)).trans hs
  have hz := (Real.exp_pos _).trans_le (Prescribe.piso h hf hg m hl)
  refine ⟨rfl,hz,?_,fun T => div_nonneg (Prescribe.masaPos h T) hz.le,hu,hp,?_,?_,?_,?_⟩
  · rw [pIncluye,show masaPrescrita M ∅ = perHoja M by simp [masaPrescrita,enPerm,perHoja],
      div_self hz.ne']
  · have ht := card_le_card (subset_univ (Precios.mascara π t z R G))
    rw [card_univ,Fintype.card_prod,Fintype.card_fin] at ht
    rw [sq]
    exact ht
  · exact fun _ hi => Precios.dosTramos hc he.1 he.2.1 Precios.disponibleMascara hi
  · exact fun r _ hi => Precios.porSitio hc he.1 he.2.1 Precios.disponibleMascara M hp r hi
  · exact fun r => Precios.suma hc he.1 he.2.1 Precios.disponibleMascara M hp r hα

/-- El umbral se escoge una vez para la clase, antes de la trayectoria
y de la matriz. La máscara se construye a partir de las líneas vivas.
Las cotas valen para toda matriz de la clase con ambas sumas unitarias,
en particular para una matriz equilibrada sobre ese soporte. -/
theorem fisica (C : ℝ) (hC : 1 ≤ C) (hρ : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ s₀ : ℕ,
    ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {α : ℝ},
      t ≤ n → s₀ ≤ n-t → ParcialLegal π t z → 0 ≤ α → Corto π t z α →
      ∃ R G, numerados π t z R G ∧ Symmetric (Precios.original R G) ∧
        let A := Precios.mascara π t z R G
        Set.InjOn orden (↑A : Set (Sitio (n-t))) ∧
        A.image (fun i => cuatro (R i.1) (G i.2)) =
          (atomos n (vivas π t z)).filter (fun S => S.card = 4) ∧
        ∀ M : Fin (n-t) → Fin (n-t) → ℝ, Clase M C ρ →
          (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
          ∃ P, Cotas A (Precios.original R G) M P C K α := by
  obtain ⟨L,m⟩ := Prescribe.existeMargen C hρ
  obtain ⟨K,hK,hu⟩ := Prescribe.uniforme hC hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(L:ℝ)*(L+2)*C^2)))
  refine ⟨K,hK,N,?_⟩
  intro n t π z α ht hs hz hα hc
  obtain ⟨R,G,he,_,hd⟩ := Precios.geometria ht hz
  refine ⟨R,G,he,hd,inyectivo.injOn,Precios.imagen he,?_⟩
  intro M h hf hg
  obtain ⟨h₁,h₂⟩ := hN (n-t) hs
  exact ⟨pIncluye M,porMascara hα hc he h hf hg m h₂ (h₁ M h hf hg)⟩

end
end ReinasEmpareja.Local
