import ReinasEtiquetas
import ReinasCatalogo.Canonico
import ReinasCatalogo.Uno
import ReinasCatalogo.Dos
import ReinasCatalogo.Bloque
import ReinasCatalogo.Segundo
import ReinasCatalogo.Lectura
import ReinasCatalogo.Gauss

/-! Síntesis de las dos obligaciones de segundo orden. -/
namespace ReinasCatalogo.Nudos
open ReinasFisica ReinasEtiquetas Finset
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRecorte
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

def uno :=
  ∑ D ∈ UnSitio.lista Ordinarios.referencia with D.m = 1,
    ∑ v ∈ UnSitio.permitidos D, Ejes.importe D v

def dos := Siete.importe .simple + Siete.importe .doble + Siete.importe .cuatro +
  Siete.importe .fijos + Siete.importe .libre + Siete.importe .mixto

theorem sinNudos :
    (∑ D ∈ UnSitio.lista Ordinarios.referencia with D.m = 0,
      ∑ v ∈ UnSitio.permitidos D, Ejes.importe D v) + Siete.importe .sin = 1 := by
  rw [Uno.exacta,Dos.importe]
  norm_num

theorem reduce : Fila.coef = 1 + (uno + dos) := by
  rw [Fila.siete,Uno.resta,Dos.importe]
  unfold uno dos
  ring

theorem equivalencia : Fila.coef = -1 ↔ uno + dos = -2 := by
  rw [reduce]
  constructor <;> intro h <;> linear_combination h

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem ordinaria (hn : 0 < ordenInsercion J n) :
    ReinasRetorno.Cierre.ordinario Y = ((2*r:ℝ):ℂ)^2 * ReinasRetorno.Cierre.precio Y ↔
    uno + dos = -2 ∨ ((2*r:ℝ):ℂ)^2 * ReinasRetorno.Cierre.precio Y = 0 := by
  rw [Fila.criterio Y hn,equivalencia]

theorem contacto (hn : 2 ≤ ordenInsercion J n) (h : uno + dos = -2) :
    ReinasFisica.Cierre.contactosDos Y ↔ Fila.marca Y :=
  Fila.soloMarca Y hn (equivalencia.mpr h)

end
end ReinasCatalogo.Nudos

namespace ReinasCatalogo.Enlace
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open ReinasCatalogo.Fuente ReinasCatalogo.Masa ReinasCatalogo.Lectura
open ReinasExtraccion ReinasInserta ReinasComponentes.Llegada
open Finset Filter Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2400

variable {s : ℕ} {b a c L C R : ℝ} (P : Fuente.Datos s b a c L C R)

/-- Ecuación del resolvente multiplicada por su denominador.
A es la matriz sin propagar, dividida por el tamaño vivo.
La entrada de supervivencia ya contiene el factor de tamaño. -/
def Resuelve (x : E s) : Prop :=
  ∃ A : Lado s → Lado s → ℂ, (∀ i, A i i = 0) ∧
    ∀ i j, ∀ᶠ z : ℂ in 𝓝 0,
      P.K x z i j = z * (A i j - ∑ t, A i t * viva x t * P.K x z t j)

theorem ordenes (hR : 1 < R) {x : E s} (hx : x ∈ ball (0:E s) (c*s)) (hr : Resuelve P x) :
    (∀ i j, DivisibleOrigen 1 (fun z => P.K x z i j)) ∧
    (∀ i, DivisibleOrigen 2 (fun z => P.K x z i i)) := by
  obtain ⟨A,hA,he⟩ := hr
  have hz : (0:ℂ) ∈ closedBall (0:ℂ) R := mem_closedBall_self (by linarith)
  have h₁ (i j : Lado s) : DivisibleOrigen 1 (fun z => P.K x z i j) := by
    refine ⟨fun z => A i j - ∑ t, A i t * viva x t * P.K x z t j,?_,?_⟩
    · apply DifferentiableAt.sub (differentiableAt_const _)
      apply DifferentiableAt.sum
      intro t _
      exact (differentiableAt_const _).mul (P.enK x hx t j 0 hz).differentiableAt
    · simpa only [pow_one] using he i j
  refine ⟨h₁,?_⟩
  intro i
  have hg : DivisibleOrigen 1 (fun z => ∑ t, A i t * viva x t * P.K x z t i) := by
    apply Corte.agrega
    intro t _
    exact Corte.porConstante _ (h₁ t i)
  obtain ⟨f,hf,he'⟩ := hg
  refine ⟨fun z => -f z,hf.neg,?_⟩
  filter_upwards [he i i,he'] with z h h'
  rw [h,hA,h']
  ring

theorem analitica (hR : 1 < R) {x : E s} (hx : x ∈ ball (0:E s) (c*s)) (q : ℕ) :
    AnalyticAt ℂ (pol P q x) 0 := by
  have hz : (0:ℂ) ∈ closedBall (0:ℂ) R := mem_closedBall_self (by linarith)
  exact Piernas.regularS (w:= fun _ => viva x) (K:=P.K x) (fun _ => analyticAt_const)
    (fun i j => P.enK x hx i j 0 hz) (P.enD x hx 0 hz) q

theorem estabiliza (hR : 1 < R) {x : E s} (hx : x ∈ ball (0:E s) (c*s)) (hr : Resuelve P x)
    {q j : ℕ} (hj : j < q+3) :
    lee j (pol P q x) = lee j (pol P (j-2) x) := by
  obtain ⟨h₁,h₂⟩ := ordenes P hR hx hr
  have hz : (0:ℂ) ∈ closedBall (0:ℂ) R := mem_closedBall_self (by linarith)
  have hh := Corte.cola (viva x) (K:=P.K x) h₁ h₂
    (P.enD x hx 0 hz).differentiableAt (show j-2 ≤ q by omega)
  exact necesaria (analitica P hR hx q) (analitica P hR hx (j-2)) hh j (by omega)

/-- Sólo j−2 excesos para leer j. El lado derecho es una suma de torres
parciales en la matriz centrada del menor. -/
def Identidad {k : ℕ} (x : E s) (Y : Fin k → Fin k → ℝ) (q : ℕ) :=
  ∀ j < q, lee j (pol P (j-2) x) =
    ∑ U ∈ parciales k with U.card = j, ((∏ e ∈ U, centrada Y e : ℝ):ℂ)

theorem coeficientes (hR : 1 < R) {x : E s} (hx : x ∈ ball (0:E s) (c*s)) (hr : Resuelve P x)
    {k q : ℕ} (Y : Fin k → Fin k → ℝ) :
    DivisibleOrigen q (fun z => parcialesZ Y z - pol P q x z) ↔ Identidad P x Y q := by
  have hf : AnalyticAt ℂ (parcialesZ Y) 0 := by
    unfold parcialesZ
    apply Finset.analyticAt_sum
    intro i _
    exact ((show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id).fun_pow _).fun_mul analyticAt_const
  constructor
  · intro hd j hj
    rw [←estabiliza P hR hx hr (show j < q+3 by omega),←Lectura.precio Y j]
    exact (necesaria hf (analitica P hR hx q) hd j hj).symm
  · intro hi
    apply suficiente hf (analitica P hR hx q)
    intro j hj
    rw [estabiliza P hR hx hr (show j < q+3 by omega),Lectura.precio Y j,hi j hj]



theorem vacio {k : ℕ} (Y : Fin k → Fin k → ℝ) :
    (∑ U ∈ parciales k with U.card = 0, ((∏ e ∈ U, centrada Y e : ℝ):ℂ)) = 1 := by
  have h : ∅ ∈ parciales k := by simp [parciales,ejesLibres]
  simp [card_eq_zero,sum_filter,h]

theorem primero {k : ℕ} (Y : Fin k → Fin k → ℝ)
    (hf : ∀ i, ∑ j, Y i j = 1) :
    (∑ U ∈ parciales k with U.card = 1, ((∏ e ∈ U, centrada Y e : ℝ):ℂ)) = 0 := by
  have he : (parciales k).filter (fun U => U.card = 1) =
      (univ : Finset (Fin k × Fin k)).image (fun z => ({z}:Finset _)) := by
    ext U
    constructor
    · intro hu
      obtain ⟨z,rfl⟩ := card_eq_one.mp (mem_filter.mp hu).2
      exact mem_image.mpr ⟨z,mem_univ _,rfl⟩
    · intro hu
      obtain ⟨z,_,rfl⟩ := mem_image.mp hu
      simp [parciales,ejesLibres]
  have hi : Function.Injective (fun z : Fin k × Fin k => ({z}:Finset _)) :=
    fun _ _ he => Finset.singleton_injective he
  rw [he,sum_image hi.injOn,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k from Nat.zero_lt_of_lt i.isLt).ne'
  simp only [prod_singleton,←Complex.ofReal_sum,centrada,sum_sub_distrib,hf,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hk,sub_self,Complex.ofReal_zero]

theorem base {k : ℕ} {x : E s} (Y : Fin k → Fin k → ℝ) (hR : 1 < R)
    (hx : x ∈ ball (0:E s) (c*s)) (hf : ∀ i, ∑ j, Y i j = 1)
    (hc : ∀ j, ∑ i, Y i j = 1)
    (hd : P.det x = ReinasDiscos.Ancla.raiz Y) (j : ℕ) (hj : j < 3) :
    lee j (pol P (j-2) x) = ∑ U ∈ parciales k with U.card = j, ((∏ e ∈ U, centrada Y e : ℝ):ℂ) := by
  have hp : pol P 0 x = ReinasDiscos.Ancla.raiz Y := by
    funext z
    simp [pol,Piernas.S,hd]
  interval_cases j
  · rw [show 0-2 = (0:ℕ) by decide,hp,vacio,Lectura.lee]
    simp [ReinasDiscos.Ancla.raiz,ReinasDiscos.Ancla.logRaiz]
  · rw [show 1-2 = (0:ℕ) by decide,primero Y hf,Lectura.lee,Lectura.lee,dslope_same]
    have he : (fun z => pol P 0 x (-z)) = pol P 0 x := by
      funext z
      simp only [hp,ReinasDiscos.Ancla.raiz,ReinasDiscos.Ancla.logRaiz,neg_sq]
    have h₁ := (analitica P hR hx 0).differentiableAt.hasDerivAt
    have h₂ : HasDerivAt (fun z => pol P 0 x (-z)) (deriv (pol P 0 x) 0 * (-1)) 0 := by
      simpa only [Function.comp_def,neg_zero] using
        (show HasDerivAt (pol P 0 x) (deriv (pol P 0 x) 0) (-(0:ℂ)) by simpa using h₁).comp
          (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg
    rw [he] at h₂
    linear_combination (1/2:ℂ) * (h₁.unique h₂)
  · rw [show 2-2=(0:ℕ) by decide,hp]
    exact Segundo.precio Y hf hc


theorem desdeTres {k q : ℕ} {x : E s} (Y : Fin k → Fin k → ℝ) (hR : 1 < R)
    (hx : x ∈ ball (0:E s) (c*s)) (hf : ∀ i, ∑ j, Y i j = 1)
    (hc : ∀ j, ∑ i, Y i j = 1)
    (hd : P.det x = ReinasDiscos.Ancla.raiz Y) :
    Identidad P x Y q ↔ ∀ j < q, 3 ≤ j → lee j (pol P (j-2) x) =
      ∑ U ∈ parciales k with U.card = j, ((∏ e ∈ U, centrada Y e : ℝ):ℂ) := by
  refine ⟨fun h j hj _ => h j hj,?_⟩
  intro h j hj
  rcases lt_or_ge j 3 with h'|h'
  · exact base P Y hR hx hf hc hd j h'
  · exact h j hj h'

/-- Comprobación que solo habla de la matriz viva y de j ≥ 3.
La diagonal del determinante se identifica en la misma máscara. -/
def Altos {k : ℕ} (x : E s) (Y : Fin k → Fin k → ℝ) (e : Lado k → Lado s) (q : ℕ) : Prop :=
  P.det x = ReinasDiscos.Ancla.raiz Y ∧
  ∀ j < q, 3 ≤ j →
    lee j (fun z => Piernas.S (fun _ : Lado k => (1:ℂ))
       (fun i t => P.K x z (e i) (e t)) (ReinasDiscos.Ancla.raiz Y z) (j-2)) =
    ∑ U ∈ parciales k with U.card = j, ((∏ u ∈ U, centrada Y u : ℝ):ℂ)

theorem vivos {k q : ℕ} {x : E s} {Y : Fin k → Fin k → ℝ} {e : Lado k → Lado s}
    (hR : 1 < R) (hx : x ∈ ball (0:E s) (c*s))
    (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1)
    (he : Function.Injective e) (hw : Bloque.carga e (viva x)) (h : Altos P x Y e q) :
    Identidad P x Y q := by
  apply (desdeTres P Y hR hx hf hc h.1).mpr
  intro j hj h₃
  have hp : pol P (j-2) x = fun z => Piernas.S (fun _ : Lado k => (1:ℂ))
      (fun i t => P.K x z (e i) (e t)) (ReinasDiscos.Ancla.raiz Y z) (j-2) := by
    funext z
    unfold pol
    rw [Bloque.pasa he hw,h.1]
  rw [hp]
  exact h.2 j hj h₃

/-- No se presupone una carta, una integral ni un error de aproximación.
El corte de las identidades locales queda dado por el índice leído. -/
def Fisica (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (ζ c δ b a R L C β : ℝ) : Prop :=
  ∀ u v : Campo s, Equilibrado M u v c δ →
    ∃ P : Fuente.Datos s b a c L C R,
      (∀ x ∈ ball (0:E s) (c*s), Resuelve P x) ∧
      Identidad P 0 M ⌊β*s⌋₊ ∧
      ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
        Identidad P (borra U) (Vivos.matriz M u v hu) ⌊β*s⌋₊

def Mascaras (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (ζ c δ b a R L C β : ℝ) : Prop :=
  ∀ u v : Campo s, Equilibrado M u v c δ →
    ∃ P : Fuente.Datos s b a c L C R,
      (∀ x ∈ ball (0:E s) (c*s), Resuelve P x) ∧
      Altos P 0 M id ⌊β*s⌋₊ ∧
      ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
        Altos P (borra U) (Vivos.matriz M u v hu) (Bloque.vivo hu) ⌊β*s⌋₊

theorem cargaCero : Bloque.carga (id : Lado s → Lado s) (viva (0:E s)) := by
  constructor
  · rintro (i|i) <;> simp [viva,eje]
  · exact fun i hi => (hi ⟨i,rfl⟩).elim

/-- La comparación formal se plantea una sola vez por matriz centrada.
No depende de s, x, de la máscara exterior ni de la forma de borrado. -/
def Wick {k : ℕ} (Y : Fin k → Fin k → ℝ) (q : ℕ) : Prop :=
  ∀ j < q, 3 ≤ j →
    Lectura.lee j (fun z => Piernas.S (fun _ : Lado k => (1:ℂ))
      (Canonico.libre (Canonico.axial Y) z) (ReinasDiscos.Ancla.raiz Y z) (j-2)) =
    ∑ U ∈ parciales k with U.card = j, ((∏ u ∈ U, centrada Y u : ℝ):ℂ)

/-- Datos de llegada sin igualdades de coeficientes. -/
def Coincide {k : ℕ} (x : E s) (Y : Fin k → Fin k → ℝ) (e : Lado k → Lado s) : Prop :=
  P.det x = ReinasDiscos.Ancla.raiz Y ∧
  ∃ A : Lado s → Lado s → ℂ, (∀ i j, A (e i) (e j) = Canonico.axial Y i j) ∧
    ∀ i j, ∀ᶠ z : ℂ in 𝓝 0,
      P.K x z i j = z * (A i j - ∑ t, A i t * viva x t * P.K x z t j)

theorem canoniza {k q : ℕ} {x : E s} {Y : Fin k → Fin k → ℝ} {e : Lado k → Lado s}
    (he : Function.Injective e) (hw : Bloque.carga e (viva x))
    (h : Coincide P x Y e) (hd : Wick Y q) : Altos P x Y e q := by
  obtain ⟨h₀,A,ha,hk⟩ := h
  refine ⟨h₀,?_⟩
  intro j hj h₃
  refine Eq.trans ?_ (hd j hj h₃)
  apply Canonico.lectura
  filter_upwards [Canonico.unico Y he hw A (P.K x) ha hk] with z hz
  have hK : (fun i t => P.K x z (e i) (e t)) = Canonico.libre (Canonico.axial Y) z := hz
  rw [hK]

def Espectral (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (ζ c δ b a R L C : ℝ) : Prop :=
  ∀ u v : Campo s, Equilibrado M u v c δ →
    ∃ P : Fuente.Datos s b a c L C R,
      (∀ x ∈ ball (0:E s) (c*s), Resuelve P x) ∧
      Coincide P 0 M id ∧
      ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
        Coincide P (borra U) (Vivos.matriz M u v hu) (Bloque.vivo hu)

def WickUniversal : Prop :=
  ∀ k : ℕ, ∀ Y : Fin k → Fin k → ℝ, (∀ i, ∑ j, Y i j = 1) →
    (∀ j, ∑ i, Y i j = 1) → ∀ q, Wick Y q

theorem separa {T : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {ζ δ β : ℝ}
    (hz : ζ ≤ c) (hf : ∀ i, ∑ j, M i j = 1) (hg : ∀ j, ∑ i, M i j = 1)
    (h : Espectral T M ζ c δ b a R L C) (ha : WickUniversal) :
    Mascaras T M ζ c δ b a R L C β := by
  intro u v he
  obtain ⟨D,hr,h₀,hU⟩ := h u v he
  refine ⟨D,hr,?_,?_⟩
  · exact canoniza D (fun _ _ h => h) cargaCero h₀ (ha s M hf hg _)
  intro U ht hu hu'
  obtain ⟨hr',hc'⟩ := he.balance U hu
    (hu'.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg s)))
  exact canoniza D (Bloque.inyectivo hu) (Bloque.supervivencia hu)
    (hU U ht hu hu') (ha _ _ hr' hc' _)

theorem arma {T : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {ζ δ β : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hR : 1 < R) (hz : ζ ≤ c)
    (hf : ∀ i, ∑ j, M i j = 1) (hg : ∀ j, ∑ i, M i j = 1)
    (h : Mascaras T M ζ c δ b a R L C β) :
    Fisica T M ζ c δ b a R L C β := by
  intro u v he
  obtain ⟨D,hK,h₀,hU⟩ := h u v he
  refine ⟨D,hK,?_,?_⟩
  · exact vivos D hR (mem_ball_self (by positivity)) hf hg (fun _ _ h => h) cargaCero h₀
  intro U ht hu hu'
  have hm := hu'.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg s))
  have hx' : borra U ∈ ball (0:E s) (c*s) := by
    rw [mem_ball_zero_iff]
    exact (ReinasFisica.Coordenadas.tam U).trans_lt hm
  obtain ⟨hr,hc'⟩ := he.balance U hu hm
  exact vivos D hR hx' hr hc' (Bloque.inyectivo hu) (Bloque.supervivencia hu) (hU U ht hu hu')

theorem resto {T : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {ζ δ β : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hδ : c ≤ 1/2) (hC : 0 ≤ C)
    (hR : 1 < R) (hz : ζ ≤ c) (h : Fisica T M ζ c δ b a R L C β) :
    Gauss.Resto T M ζ c δ b a R L (24*C) β := by
  intro u v he
  obtain ⟨P,hK,h₀,hU⟩ := h u v he
  have hx : (0:E s) ∈ ball (0:E s) (c*s) := mem_ball_self (by positivity)
  refine ⟨pol P ⌊β*s⌋₊,P.W,banda P ⌊β*s⌋₊,tabla P hδ hC hR _,
    (coeficientes P hR hx (hK _ hx) M).mpr h₀,?_⟩
  intro U ht hu hu'
  have hx' : borra U ∈ ball (0:E s) (c*s) := by
    rw [mem_ball_zero_iff]
    exact (ReinasFisica.Coordenadas.tam U).trans_lt
      (hu'.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg s)))
  exact (coeficientes P hR hx' (hK _ hx') _).mpr (hU U ht hu hu')

theorem transferencia {C₀ σ : ℝ} (hC : 1 ≤ C₀) (hs : σ < 1) :
    ∃ b a R c δ : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧ a < R ∧ 1-b ≤ R-1 ∧
      R * (1-(1-σ)/2) < 1 ∧ Radios C₀ (1-σ) c δ ∧ c ≤ 1/2 ∧
    ∀ t : ℝ, 0 < t → t ≤ c → Radios C₀ (1-σ) t δ ∧
    ∀ L C' : ℝ, 1 ≤ C' →
    ∃ β B d : ℝ, 0 < β ∧ 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ) (ζ : ℝ), ζ ≤ t → ReinasNexos.Escala.Equilibrio T C₀ σ M u v →
        Espectral T M ζ t δ b a R L C' → WickUniversal →
          ReinasFisica.Enlace.Fisica T M C₀ σ ζ B d ∧ ReinasRetorno.Menores.HayCarta T M ζ B d := by
  obtain ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,hf⟩ := Gauss.seleccion hC hs
  refine ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,?_⟩
  intro t ht htc
  have hr' := Gauss.reduce hC (sub_pos.mpr hs) hr ht htc
  refine ⟨hr',?_⟩
  intro L C' hC'
  have hf' : 4*t*a^2 ≤ b := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htc (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg a)).trans hf
  obtain ⟨β,B,d,hβ,hB,hd,hp⟩ := Gauss.planComun hb hib ha hR hi hg hr'
    (htc.trans hc) hf' L (24*C') (by linarith)
  refine ⟨β,B,d,hβ,hB,hd,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with s hp' hs'
  intro T M u v ζ hz he hF hA
  have hh := hp' T M ζ hz (resto hs' ht (htc.trans hc) (zero_le_one.trans hC')
    (ha.trans hR) hz (arma hs' ht (ha.trans hR) hz he.2.1 he.2.2.1 (separa hz he.2.1 he.2.2.1 hF hA)))
  have H := ReinasEtiquetas.Llegada.fisica (Gauss.insumos he hh)
  exact ⟨H,ReinasFisica.Enlace.carta he hs H⟩

end
end ReinasCatalogo.Enlace
