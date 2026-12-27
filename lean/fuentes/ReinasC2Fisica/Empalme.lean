import ReinasC2Fisica.Ventana
import ReinasC2Fisica.Hijas
import ReinasC2Fisica.Cara

/-! Artículo 6. Ensamble de la primera inserción, las hijas y las caras activas. -/
namespace ReinasC2Fisica
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasC2Respuesta ReinasC2Catalogo ReinasC2Filas
open ReinasFirmada (TieneTubo)
open Raiz
open ReinasC2Cierre.Inserciones (cincoCostes sumaCinco)
open ReinasC2Paso.Ensamble (Perfil Admitida izq der)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

open ReinasFibras.Insercion ReinasFibras.Tubo
open ReinasC2Cierre.Inserciones (contraste ordinarios)
def hija : Prop :=
    (1 < ordenInsercion J n → Ventana.primera Y (gradoAux (ordenInsercion J n) J)) ∧
    ∃ x ∈ R, ∃ y ∈ C, Hijas.hojas Y x y

theorem hijaIff : ReinasC2Cierre.Inserciones.ramaHija Y ↔ hija Y := by
  rw [Hijas.hijaIff,Hijas.condicion,hija]
  simp only [Ventana.primeraIff]

variable (Z : MotoresFila n s j J p b B K r L)

def padre : Prop :=
    (1 < ordenInsercion J n → Ventana.primera Z.padre (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → contraste n s L (Pares.ordinaria Z.padre) (ordinarios Z.padre a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → contraste n s L (Pares.marcada Z.padre) (Red.podadoV Z.padre a g) a g = 0)

theorem padreIff : ReinasC2Cierre.Inserciones.ramaPadre Z ↔ padre Z := by
  rw [ReinasC2Cierre.Inserciones.ramaPadre,padre]
  simp only [Ventana.primeraIff]

def condicion : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      padre Z ∧ ∀ d, ∀ hd : d ∈ opciones n L j, hija (Z.hija d hd)

theorem condicionIff : ReinasC2Cierre.Inserciones.condicion ↔ condicion := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
    obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
    exact ⟨(padreIff Z).mp hp,fun d hd => (hijaIff _).mp (hh d hd)⟩
  intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
  obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
  exact ⟨(padreIff Z).mpr hp,fun d hd => (hijaIff _).mpr (hh d hd)⟩

end
end ReinasC2Fisica

namespace ReinasC2Fisica.Cara
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000


open ReinasRamas.Llegada (Ramas Corta)
variable {n s : ℕ} {lam : ℝ}

def FinDisponible : Prop :=
  ∀ {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)}
    {Y : Finset (Fin s)} {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
    {D : Finset ℕ} {T : Finset (Fin n)}, Function.Injective R → Function.Injective G →
    ReinasNexos.Escala.Equilibrio A C σ M u v → 3*C*(Y.card:ℝ) < (s:ℝ) →
    Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) D T →
    (SoloTorres (atomos R G A Y) (fun _ => 1) D ↔ T = ∅)

/-- Obligaciones de la trayectoria para la máscara canónica. En las ramas
activas se evalúan sólo casillas originales que caben en la línea viva. -/
def locales (a : Escala lam) (d J p : ℕ) (R G : Fin s → Fin n)
    (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (P : Finset ℕ → ℝ) : Prop :=
  let U := atomos R G A Y
  let w : Finset ℕ → ℝ := fun _ => 1
  ∀ D T, Alcance U w (lineas R G) (Y.image R) D T →
    (T = ∅ → Corta a d n J U w D (P D)) ∧
    (T ≠ ∅ → ∃ i ∈ Y, R i ∈ T ∧ ∃ W F,
      CampoLocal n J p a.c (base a) (comun a J) U D (R i).val W F ∧
      ∀ j, (i,j) ∈ A → cuatro (R i) (G j) ⊆ D →
        pesoMascara D W F (cuatro (R i) (G j)) 1 =
          ((Real.exp (P (D \ cuatro (R i) (G j)) - P D) : ℝ) : ℂ))

theorem ramas {a : Escala lam} {d J p : ℕ} {R G : Fin s → Fin n}
    {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)} {P : Finset ℕ → ℝ}
    {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
    (fin : FinDisponible) (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hy : 3*C*(Y.card:ℝ) < (s:ℝ))
    (h : locales a d J p R G A Y P) :
    Ramas a d n J p (atomos R G A Y) (fun _ => 1) P (lineas R G) Y.card := by
  refine ⟨Y.image R,card_image_le,tipos R G A Y,?_⟩
  intro D T hT
  obtain ⟨hs,hb⟩ := h D T hT
  have hf := fin hR hG he hy hT
  refine ⟨fun hq => hs (hf.mp hq),?_⟩
  intro hq
  obtain ⟨i,hi,hit,W,F,hf,hp⟩ := hb (mt hf.mpr hq)
  refine ⟨R i,hit,W,F,hf,?_⟩
  intro e he
  rw [ramaActiva hR A Y D hi] at he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hd⟩ := (mem_filter.mp hj).2
  simpa only [one_mul] using hp j ha hd

end
end ReinasC2Fisica.Cara

namespace ReinasC2Fisica.Mascaras
open ReinasC2Cierre.Mascaras
open Finset Metric ReinasFisica ReinasNexos ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto tramoD vivas atomos celda cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasMascara (cuatro cardCuatro)
open ReinasC2Filas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

open ReinasInserta ReinasExtraccion
/-- Potencial del artículo 6, evaluado sólo en los ceros del margen físico. -/
def Potencial {n : ℕ} {lam : ℝ} (C σ α : ℝ) (a : ReinasFibras.Hoja.Escala lam)
    (d J p : ℕ) (η : ℝ) (π : OrdenFila n) (t : ℕ) (q : Posicion n) (V : ℝ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ 4 + 24*W ≤ caja (ReinasFibras.Hoja.comun a J) ∧
    ∀ (R G : Fin (n-t) → Fin n), numerados π t q R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      let F := fisico R G (Precios.mascara π t q R G) M
      let r := 32*K C σ*(α*C)
      ∃ Q : (Fin (n-t) → ℂ) × Estado n (n-t) → ℂ,
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < r → F (y,x) = 0 →
        AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (b : ℂ), ‖b‖ = 4 → ∀ x, ‖x‖ < r →
        F (rayo Y b,x) = 0 → ‖Q (rayo Y b,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < r → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < r → F (bandera Y,x) = 0 →
        ∃ T : Finset ℕ → ℝ, T (Cara.lineas R G) = c + (Q (bandera Y,x)).re ∧
          Cara.locales a d J p R G (Precios.mascara π t q R G) Y T)

theorem potencial {n : ℕ} {lam C σ α : ℝ} {a : ReinasFibras.Hoja.Escala lam}
    {d J p : ℕ} {η : ℝ} {π : OrdenFila n} {t : ℕ} {q : Posicion n} {V : ℝ}
    (fin : Cara.FinDisponible) (hC : 1 ≤ C)
    (h : Potencial C σ α a d J p η π t q V) :
    ReinasC2Cierre.Mascaras.Potencial C σ α a d J p (min η (1/(6*C))) π t q V := by
  obtain ⟨W,hn,hw,H⟩ := h
  refine ⟨W,hn,hw,?_⟩
  intro R G hRG M u v he
  obtain ⟨Q,ht,hc,hu,hy⟩ := H R G hRG M u v he
  refine ⟨Q,ht,hc,hu,?_⟩
  intro Y hY x hx hF
  obtain ⟨T,hT,hr⟩ := hy Y (hY.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) x hx hF
  have h₁ := hY.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have h₂ : (Y.card:ℝ) * (6*C) ≤ ((n-t:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,one_mul] at h₁
    exact (le_div_iff₀ (by linarith : (0:ℝ) < 6*C)).mp h₁
  have h₃ : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast he.1.tam
  have h₄ : 3*C*(Y.card:ℝ) < ((n-t:ℕ):ℝ) := by linarith
  exact ⟨Cara.atomos R G (Precios.mascara π t q R G) Y,fun _ => 1,T,Cara.lineas R G,
    Cara.masa hRG.1 hRG.2.1 _ Y,hT,Cara.ramas fin hRG.1 hRG.2.1 he h₄ hr⟩

end
end ReinasC2Fisica.Mascaras

namespace ReinasC2Fisica
open ReinasC2Radios.Cubo
open ReinasUnion
open ReinasSaldo ReinasContraccion ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000



/-- El mismo orden de los cuantificadores de Caras, con el radio del disco
de transferencia. Al restringir la carga no se modifica el corte elegido. -/
def Llegada : Prop :=

  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧ R^2 ≤ 4/3 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Mascaras.Potencial C σ α a d J p η π (parada b n) z (P J m b ρ π (parada b n) z)

theorem transfiere (fin : Cara.FinDisponible) (h : Llegada) : ReinasC2Cierre.Llegada := by
  intro C σ hC hσ
  obtain ⟨α₀,h₀,hα₀⟩ := h C σ hC hσ
  refine ⟨α₀,h₀,?_⟩
  intro α hα ht b hb hbb
  obtain ⟨p,lam,η,R,hl,hη,he,hr,hr',hs,hj⟩ := hα₀ α hα ht b hb hbb
  have hc : 0 < C := by linarith
  refine ⟨p,lam,min η (1/(6*C)),R,hl,lt_min hη (by positivity),
    (min_le_left _ _).trans he,hr,hr',hs,?_⟩
  intro J hJ
  obtain ⟨r,hrr,hρ⟩ := hj J hJ
  refine ⟨r,hrr,?_⟩
  intro ρ hp hpr ha
  obtain ⟨m₀,hm⟩ := hρ ρ hp hpr ha
  refine ⟨m₀,?_⟩
  intro m hmn
  obtain ⟨a,d,hac,had,hf⟩ := hm m hmn
  refine ⟨a,d,hac,had,?_⟩
  filter_upwards [hf] with n hn
  intro hpos π z hz hd hc
  exact Mascaras.potencial fin hC (hn hpos π z hz hd hc)

end
end ReinasC2Fisica
