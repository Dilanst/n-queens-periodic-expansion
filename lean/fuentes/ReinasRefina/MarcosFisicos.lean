import ReinasRefina.Marcos

namespace ReinasRefina.Marcos
open Finset MeasureTheory ReinasDoble.Borde ReinasDiscos.Ancla ReinasComponentes.Llegada
open ReinasDiscos.Wick
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {u : Ω → Fin s → ℂ} {μ : Measure Ω} {A B : Marco D}

abbrev Prueba (s : ℕ) (Ω : Type*) := (Fin s → ℝ) → Ω → ℂ

def inversa (u : Ω → Fin s → ℂ) (θ : Ω) (j : Fin s) := conj (u θ j)

def exterior (μ : Measure Ω) (F : Prueba s Ω) (x : Fin s → ℝ) :=
  (radial x : ℂ) * ∫ θ, F x θ ∂μ

def media (μ : Measure Ω) (F : Prueba s Ω) := ∫ x, exterior μ F x

def regular (μ : Measure Ω) (F : Prueba s Ω) : Prop :=
  (∀ x, Integrable (F x) μ) ∧ Integrable (exterior μ F)

/-- Linealidad de la doble integral para una suma finita de pruebas.
    Se controla la integrabilidad en ambos pasos por separado. -/
theorem desarrolla {F : Prueba s Ω} {G : Fin s → Prueba s Ω} (c : Fin s → ℂ)
    (hf : regular μ F) (hg : ∀ k, regular μ (G k)) :
    media μ (fun x θ => F x θ + ∑ k, c k * G k x θ) =
      media μ F + ∑ k, c k * media μ (G k) := by
  have h (x : Fin s → ℝ) :
      exterior μ (fun x θ => F x θ + ∑ k, c k * G k x θ) x =
        exterior μ F x + ∑ k, c k * exterior μ (G k) x := by
    have hi (k : Fin s) : Integrable (fun θ => c k * G k x θ) μ :=
      ((hg k).1 x).const_mul _
    unfold exterior
    rw [integral_add (hf.1 x) (integrable_finset_sum univ (f:=fun k θ => c k * G k x θ)
      (fun k _ => hi k)),integral_finset_sum univ (f:=fun k θ => c k * G k x θ)
      (fun k _ => hi k),mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
  have hi (k : Fin s) : Integrable (fun x => c k * exterior μ (G k) x) :=
    (hg k).2.const_mul _
  unfold media
  rw [funext h,integral_add hf.2 (integrable_finset_sum univ
    (f:=fun k x => c k * exterior μ (G k) x) (fun k _ => hi k)),
    integral_finset_sum univ (f:=fun k x => c k * exterior μ (G k) x) (fun k _ => hi k)]
  simp_rw [integral_const_mul]

def bloque (A B : Marco D) (u : Ω → Fin s → ℂ) (v : ℂ) (S T : Finset (Fin s)) :
    Prueba s Ω := fun x θ =>
  (∏ i ∈ S, (1 + v * campo A u x θ i)) * ∏ j ∈ T, (1 + v * campo B (inversa u) x θ j)

def inserta (D : Fin s → Fin s → ℝ) (u : Ω → Fin s → ℂ) (k : Fin s) (F : Prueba s Ω) :
    Prueba s Ω := fun x θ => amplitud D u x θ k * F x θ

def enlace (A B : Marco D) (i j : Fin s) : ℂ :=
  ∑ k, A.U i k * (sigma D k:ℂ) * B.U j k

/-- Integración por partes de una coordenada circular. Sólo deriva las
    columnas, que contienen la fase conjugada. -/
def PorPartes (μ : Measure Ω) (A B : Marco D) (u : Ω → Fin s → ℂ) : Prop :=
  ∀ (v : ℂ) (S T : Finset (Fin s)), regular μ (bloque A B u v S T) ∧
    ∀ k, regular μ (inserta D u k (bloque A B u v S T)) ∧
      media μ (inserta D u k (bloque A B u v S T)) =
        (sigma D k:ℂ) * ∑ j ∈ T, v * B.U j k * media μ (bloque A B u v S (T.erase j))

omit [MeasurableSpace Ω] in
theorem abreFila (A B : Marco D) (u : Ω → Fin s → ℂ) (v : ℂ)
    {S : Finset (Fin s)} {i : Fin s} (hi : i ∉ S) (T : Finset (Fin s)) :
    bloque A B u v (insert i S) T =
    fun x θ => bloque A B u v S T x θ +
      ∑ k, (v*A.U i k) * inserta D u k (bloque A B u v S T) x θ := by
  funext x θ
  unfold bloque inserta
  rw [prod_insert hi,add_mul,one_mul,add_mul]
  congr 1
  rw [campo,mul_sum,sum_mul,sum_mul]
  exact sum_congr rfl fun k _ => by ring

theorem pasoFila (h : PorPartes μ A B u) (v : ℂ) {S : Finset (Fin s)} {i : Fin s}
    (hi : i ∉ S) (T : Finset (Fin s)) :
    media μ (bloque A B u v (insert i S) T) = media μ (bloque A B u v S T) +
      ∑ j ∈ T, (v^2 * enlace A B i j) * media μ (bloque A B u v S (T.erase j)) := by
  obtain ⟨hf,hg⟩ := h v S T
  rw [abreFila A B u v hi T,desarrolla (G:=fun k => inserta D u k (bloque A B u v S T))
    (fun k => v*A.U i k) hf (fun k => (hg k).1)]
  congr 1
  simp_rw [fun k => (hg k).2,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [enlace,mul_sum,sum_mul]
  exact sum_congr rfl fun k _ => by ring

omit [MeasurableSpace Ω] in
theorem invierte (A B : Marco D) (u : Ω → Fin s → ℂ) (v : ℂ) (S T : Finset (Fin s)) :
    bloque A B u v S T = bloque B A (inversa u) v T S := by
  have he : inversa (inversa u) = u := by funext θ j; simp [inversa]
  funext x θ
  rw [bloque,bloque,he,mul_comm]

variable [IsProbabilityMeasure μ]

theorem normalizacion (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ) :
    media μ (fun (_ : Fin s → ℝ) _ => 1) = 1 := by
  have hr : (∫ x : Fin s → ℝ, radial x) = 1 := by
    unfold radial
    rw [integral_fintype_prod_eq_prod (Fin s) (E:=fun _ => ℝ) (fun _ => eje 0)]
    simp [(laplaceEje zero_lt_one).2]
  unfold media exterior
  have hi : (∫ _θ : Ω, (1:ℂ) ∂μ) = 1 := by simp
  simp only [hi,mul_one]
  rw [integral_complex_ofReal,hr,Complex.ofReal_one]

theorem sinFilas (h : PorPartes μ B A (inversa u)) (v : ℂ) (T : Finset (Fin s)) :
    media μ (bloque A B u v ∅ T) = 1 := by
  rw [invierte]
  induction T using Finset.induction_on with
  | empty =>
    have he : bloque B A (inversa u) v ∅ ∅ = fun _ _ => 1 := by
      funext x θ
      simp [bloque]
    rw [he,normalizacion]
  | @insert i T hi ih =>
    rw [pasoFila h v hi,ih,sum_empty,add_zero]

/-- El paso de una fila coincide con la recurrencia de emparejamientos
    parciales ya demostrada para un rectángulo arbitrario. -/
theorem contraccion (h : PorPartes μ A B u) (h' : PorPartes μ B A (inversa u))
    (he : ∀ i j, (centrada D (i,j):ℂ) = enlace A B i j)
    (v : ℂ) (S T : Finset (Fin s)) :
    media μ (bloque A B u v S T) = generador (bilineal D (v^2)) S T := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have h0 : ReinasExtraccion.ejesLibres (∅ : Finset (Fin s × Fin s)) := by
      simp [ReinasExtraccion.ejesLibres]
    rw [sinFilas h' v T]
    simp [generador,libresST,filter_singleton,h0]
  | @insert i S hi ih =>
    rw [pasoFila h v hi T,fila _ hi T,ih T]
    simp only [bilineal,he,ih]

theorem wickRadial (h : PorPartes μ A B u) (h' : PorPartes μ B A (inversa u))
    (he : ∀ i j, (centrada D (i,j):ℂ) = enlace A B i j) (v : ℂ) :
    parcialesZ D (v^2) =
      ∫ x, (radial x:ℂ) * fase μ (campo A u) (campo B (inversa u)) v x := by
  rw [← generadorCuadrado,← contraccion h h' he]
  rfl

/-- A partir de las ecuaciones de márgenes ya no se piden ni marcos
    singulares ni la identidad integral de Wick como datos. -/
theorem camposFisicos (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hu : ∀ θ j, ‖u θ j‖ = 1)
    (hp : ∀ A B : Marco D, PorPartes μ A B u ∧ PorPartes μ B A (inversa u)) :
    Nonempty (Campos D μ) := by
  obtain ⟨A,B,he⟩ := marcos hf hc
  obtain ⟨h,h'⟩ := hp A B
  exact ⟨desdeMarcos A B u hu (wickRadial h h' he)⟩

end
end ReinasRefina.Marcos
