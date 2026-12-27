import ReinasC2Radios.Wick

namespace ReinasC2Radios.Firma
open ReinasC2Campo.Marca
open ReinasMarca
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasConjunto ReinasCoste ReinasUnion ReinasOperador
open ReinasC2Paso ReinasC2Gamma ReinasC2Avance
open ReinasMetas.Puertos (aristaInicial lecturaCero sinNombresCoste)
open ReinasCierreDos.Borde (bajoU bajoV)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


open Raiz (activos evalua Respuesta fuenteU fuenteV redU redV)

/-- El primer contraste de los diagramas es una igualdad escalar exacta.
En particular un error aquí no se absorbe en ningún coste siguiente. -/
theorem dos : Componentes 2 ↔ firma 2 = -7/128 := by
  constructor
  · intro hc
    exact (reconstruye hc ∅ 3 2 (by decide) le_rfl).symm.trans (marcaDos ∅)
  intro h g h₁ h₂
  have : g = 1 := by omega
  subst g
  have hz := congrArg Complex.ofReal controlDos
  push_cast at hz
  have hb : brutoW 0 1 = (leeW 2 (expFis accionVW) : ℂ) := by simp [brutoW]
  change (abierta 1 : ℂ) = ∑ j ∈ range 3, firma j * brutoW 0 (2-j)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  norm_num [h,show firma 0 = 0 from rfl,show firma 1 = 3/8 from rfl,hb,brutoInicial]
  linear_combination hz

theorem escalones (G : ℕ) (hg : 2 ≤ G) :
    Componentes G ↔
      firma 2 = -7/128 ∧ ∀ g, 2 ≤ g → g < G →
        (abierta g : ℂ) = ∑ j ∈ range (g+2), firma j * brutoW 0 (g+1-j) := by
  constructor
  · intro h
    exact ⟨dos.mp (fun g i j => h g i (lt_of_lt_of_le j hg)),
      fun g i j => h g (by omega) j⟩
  rintro ⟨h₁,h₂⟩ g i j
  by_cases hl : 2 ≤ g
  · exact h₂ g hl j
  exact (dos.mpr h₁) g i (by omega)

def amplitud (k : ℕ) (e : Finset ℕ) : ℂ :=
  ((k:ℂ)+1) * escalon (2*r) (viva L Y.x e) k

def vertical (x y a g : ℕ) (F : Respuesta) : ℂ :=
  ∑ k ∈ range (a+1), ∑ e ∈ interior n D L R C x y,
    amplitud Y k e * Wick.cambio R C F e (a-k) g

def ejes (x y a g : ℕ) (F : Respuesta) : ℂ :=
  let U := interior n D L R C x y
  ∑ k ∈ range (a+1), ∑ z ∈ U.image (Wick.axial R C),
    (∑ e ∈ U with Wick.axial R C e = z, amplitud Y k e) * mixta R C x y F z (a-k) g

/-- Se agrupa por la misma pareja de ejes antes de tomar el producto. -/
theorem reparte (x y a g : ℕ) (F : Respuesta) :
    suma Y x y a g F = vertical Y x y a g F + ejes Y x y a g F := by
  unfold suma vertical ejes
  dsimp only
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  exact Wick.dosRespuestas R C x y F (interior n D L R C x y) (amplitud Y k) (a-k) g

theorem sinAncla (x y x' y' a g : ℕ) (F : Respuesta) :
    vertical Y x y a g F + ejes Y x y a g F =
    vertical Y x' y' a g F + ejes Y x' y' a g F := by
  rw [← reparte,← reparte,ReinasC2Campo.Marca.reduce,ReinasC2Campo.Marca.reduce]

def Compensa : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g →
    vertical Y 0 0 a g (fuenteU Y - redU Y a g) = -ejes Y 0 0 a g (fuenteU Y - redU Y a g)) ∧
  (∀ a < N, ∀ g ≤ G, ¬ bajoV (a+1) g →
    vertical Y 0 0 a g (fuenteV Y - redV Y a g) = -ejes Y 0 0 a g (fuenteV Y - redV Y a g))

theorem fija : Compensa Y ↔ ∃ x y, Firmadas Y x y := by
  constructor
  · intro h
    refine ⟨0,0,?_,?_⟩
    · intro a ha g hg hv
      rw [reparte]
      exact eq_neg_iff_add_eq_zero.mp (h.1 a ha g hg hv)
    · intro a ha g hg hv
      rw [reparte]
      exact eq_neg_iff_add_eq_zero.mp (h.2 a ha g hg hv)
  rintro ⟨x,y,h⟩
  constructor
  · intro a ha g hg hv
    rw [eq_neg_iff_add_eq_zero,sinAncla Y 0 0 x y,← reparte]
    exact h.1 a ha g hg hv
  · intro a ha g hg hv
    rw [eq_neg_iff_add_eq_zero,sinAncla Y 0 0 x y,← reparte]
    exact h.2 a ha g hg hv

end
end ReinasC2Radios.Firma
