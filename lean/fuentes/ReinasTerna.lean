import ReinasTerna.Borrado
import ReinasTerna.Vuelta
import ReinasTerna.Puerto
import ReinasTerna.Pago
import ReinasTerna.Logaritmos

/-! Dos reducciones de orden dos. La transferencia final conserva
las hipótesis que aún requieren demostración. -/
namespace ReinasTerna.Hoja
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

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}


open ReinasEmpareja.Local (Sitio Cotas)

/-- El radio de Taylor y la cota relativa se unifican por máximos,
sin cambiar el orden de las diferencias ni ajustar las masas. -/
theorem desdeTaylor {A : Finset (Sitio s)} {f : Finset (Sitio s) → ℝ}
    {ζ D L a : ℝ} (hs : 0 < (s:ℝ)) (hB : 0 ≤ B) (hD : 0 < D)
    (hL : Borrado.radio D ≤ L) (ha : 2*B*Borrado.radio D ≤ a)
    (ht : ∀ T ⊆ A, ejesLibres T → (T.card:ℝ) < ζ*s → 3 ≤ T.card →
      Borrado.Aproxima T (fun S => Real.log (f S)) B D s) :
    Logaritmos.Menores A f ζ a L := by
  intro T hT he hn h3
  have hp : 0 < Borrado.radio D := by unfold Borrado.radio; positivity
  have hz : 0 ≤ a := (show 0 ≤ 2*B*Borrado.radio D by positivity).trans ha
  refine (Borrado.menor (ht T hT he hn h3) (card_pos.mp (by omega)) hs hD hB).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity))
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hL hs.le) _)
    (by positivity) (by positivity)

/-- Se puede aplicar cualquiera de las dos reducciones sobre la misma
matriz física. Sus constantes se fijan antes de escoger la máscara. -/
def Trabajo (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (K L C ζ t Y : ℝ) : Prop :=
  let P := pIncluye M
  ∀ α : ℝ, Cotas A D M P C K α → Relativa.Ley M P L C →
    (∃ X : ℝ, L ≤ Y ∧ 32*C ≤ X ∧ L*ζ ≤ 1 ∧ t = 4*Real.exp 1*X ∧
      Pago.Cambio A D P ζ X Y ∧ Pago.Cuatro A D M ζ t Y) ∨
    (∃ a : ℝ, 3 ≤ a ∧ 2*L*ζ ≤ 1 ∧ t = Polimeros.escala K 1 * Real.exp (a+1) ∧ Y = 2*L ∧
      Logaritmos.Menores A P ζ a L ∧ Logaritmos.Redes A D M P ζ)

theorem precio {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {L σ ζ t Y : ℝ} {u v : Fin s → ℝ}
    (hw : Trabajo A D M K L C ζ t Y)
    (hy : Symmetric D) (hk : 0 < K) (h : Cotas A D M (pIncluye M) C K α)
    (eq : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (l : Relativa.Ley M (pIncluye M) L C) :
    Tercera.DesdeTres A D M ζ t Y := by
  rcases hw α h l with ⟨X,hY,hX,hz,rfl,hc,h4⟩ | ⟨a,ha,hz,rfl,rfl,hm,hr⟩
  · exact Pago.reduce h hy l hY hX hz hc h4
  exact Logaritmos.precio l eq h hk ha hz hm hr

/-- Separa la actividad física de grupos disjuntos y la comparación
analítica de las ramas. Se recibe la matriz ya construida. -/
def Entradas (C σ ζ t₀ L₀ K L : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    Trabajo A D M K L C ζ t₀ L₀ ∧
    ∃ (F : Finset (Fin (n-t)) → ℂ → ℂ) (B : ℝ),
    V = c + (F univ 1).re ∧ ρ^2 ≤ 4/3 ∧ 0 ≤ B ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*B ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) ∧
    GermenComun F ∧
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p U w T L Y.card)

def B6 : Prop :=
  ∀ C σ K B : ℝ, 1 ≤ C → σ < 1 → 0 < K → 0 < B → ∃ L ζ t₀ L₀ α₀ : ℝ,
    B ≤ L ∧
    0 < ζ ∧ 0 < t₀ ∧ 0 < L₀ ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Entradas C σ ζ t₀ L₀ K L a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)

theorem ampliaLey {M : Fin s → Fin s → ℝ} {φ : Finset (ReinasEmpareja.Local.Sitio s) → ℝ}
    {L : ℝ} (h : Relativa.Ley M φ B C) (hl : B ≤ L) : Relativa.Ley M φ L C := by
  refine ⟨h.tam,h.pos.trans_le hl,h.techo,h.sitio,h.inicio,h.masas,?_⟩
  intro T x hn he ht
  have h' := mul_le_mul_of_nonneg_right hl (show 0 ≤ (T.card:ℝ)+1 by positivity)
  exact (h.paso hn he (h'.trans ht)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h' h.tam.le)
      (mul_nonneg (h.sitio _ _).1 (h.masas _)))

/-- Las condiciones de la máscara se construyen una vez para todas las hojas
y no se pasan al usuario como cotas asintóticas nuevas. -/
theorem reduce (h : B6) : ReinasNexos.Empalme.B6 := by
  intro C σ hC hσ
  obtain ⟨K,hK,hun⟩ := Prescribe.uniforme hC hσ
  obtain ⟨B,hB,hl⟩ := Relativa.uniforme hC hσ
  obtain ⟨q,hmar⟩ := Prescribe.existeMargen C hσ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hun.and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(q:ℝ)*(q+2)*C^2)))
  obtain ⟨L,ζ,t₀,L₀,u,hL,hζ,ht,hY,hu,ha⟩ := h C σ K B hC hσ hK hB
  refine ⟨ζ,t₀,L₀,u,hζ,ht,hY,hu,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hla,hη,hη',hR,hR',hi⟩ := ha α hα hα' b hb hb'
  refine ⟨p,lam,η,R,hla,hη,hη',hR,hR',?_⟩
  intro J hJ
  obtain ⟨r,hr,hj⟩ := hi J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hcut
  obtain ⟨m₀,hm⟩ := hj ρ hρ hρ' hcut
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨a,d,hc,hd,hn⟩ := hm m hm'
  refine ⟨a,d,hc,hd,?_⟩
  filter_upwards [hn,eventually_ge_atTop N,eventually_ge_atTop ⌈(N:ℝ)/b⌉₊] with n hn' hnN hw
  intro hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  have hle : N ≤ n-parada b n := by
    have hbig := (Nat.le_ceil ((N:ℝ)/b)).trans (Nat.cast_le.mpr hw)
    have hx : (N:ℝ) ≤ b*n := by rw [mul_comm];exact (div_le_iff₀ hb).mp hbig
    have hy : N ≤ ⌈b*(n:ℝ)⌉₊ := Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
    unfold parada
    omega
  obtain ⟨hpu,hrest⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  have hcl := he.1
  have hf := he.2.1
  have hg := he.2.2.1
  obtain ⟨hs₁,hs₂⟩ := hN (n-parada b n) hle
  have hcot := Local.porMascara hα.le hco hRG hcl hf hg hmar hs₂ (hs₁ M hcl hf hg)
  have hy : Symmetric (Precios.original R' G) :=
    Precios.simetria (fun i => (R' i).val) (fun j => (G j).val)
  exact ⟨precio hpu hy hK hcot he (ampliaLey (hl hcl hf hg hcot) hL),hrest⟩

end
end ReinasTerna.Hoja

namespace ReinasTerna.Cierre
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}

variable {γ A : ℝ}


open ReinasRamas

open Balance (motor pares)


/-- Las dos sumas usan solamente diagramas de coste uno. La segunda
se restringe además a la lista de cuatro perfiles marcados. -/
def contactosDos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := dx (viva L Y.x) 0
  let c := (((2*r)^2:ℝ):ℂ)/2
  Vuelta.vacio Y = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoVacio ∧
  (s:ℂ) * (Catalogo.suma (motor Y).etiquetas (Puerto.sinSitio (motor Y).T) + Puerto.suma Y) = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoMarca


theorem anterior (Y : DatosRama n s J p b B K r D L R C w) (hn : 2 ≤ ordenInsercion J n) :
    contactosDos Y ↔ ReinasEmpareja.Cierre.contactosDos Y := by
  rw [← ReinasNexos.Cierre.anterior Y hn]
  dsimp only [contactosDos,ReinasNexos.Cierre.contactosDos]
  rw [Vuelta.fisica Y hn,Puerto.fisica Y (by omega)]

def correspondencia (Y : DatosRama n s J p b B K r D L R C w) :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → 2 ≤ N → contactosDos Y) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)


theorem rama (Y : DatosRama n s J p b B K r D L R C w) :
    correspondencia Y ↔ Balance.Local Y := by
  rw [← ReinasEmpareja.Cierre.rama]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (anterior Y hn).mp (h₂ hg hn),h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (anterior Y hn).mpr (h₂ hg hn),h₃,h₄⟩

def B5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      correspondencia Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, correspondencia (Z.hija d hd)

theorem reduce : B5 ↔ ReinasRamas.Paso.Cataloga := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
    obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
    exact ⟨(rama _).mp h₁,fun d hd => (rama _).mp (h₂ d hd)⟩
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
    obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
    exact ⟨(rama _).mpr h₁,fun d hd => (rama _).mpr (h₂ d hd)⟩


theorem transferencia (filas : B5) (hojas : ReinasTerna.Hoja.B6) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasRamas.Cierre.transferencia (reduce.mp filas) (Umbral.construye (Empalme.alUmbral (ReinasTerna.Hoja.reduce hojas)))

end
end ReinasTerna.Cierre


