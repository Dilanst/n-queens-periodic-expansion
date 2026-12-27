import ReinasFisica.Vivos
import ReinasFisica.Ventana

/-! Herencia de la brecha en el menor normalizado. Las coordenadas
eliminadas se rellenan con ceros antes de invocar la cota de la madre. -/
namespace ReinasFisica.Brecha
open Finset Metric ReinasFisica.Coordenadas ReinasFisica.Newton
open ReinasFisica.Fisico ReinasNexos ReinasDiscos.Ancla ReinasExtraccion
open ReinasMascara ReinasEstabilidad ReinasDiscrepancia ReinasTrayecto
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2100
variable {s l : ℕ} {M : Fin s → Fin s → ℝ} {C γ c δ : ℝ}

theorem restriccion (hg : segunda M γ)
    {f g : Fin l → Fin s} (hf : Function.Injective f) (hh : Function.Injective g) :
    segunda (fun i j => M (f i) (g j)) γ := by
  classical
  intro y hy
  let z := Function.extend g y (fun _ => (0:ℝ))
  have hz (i) : z (g i) = y i := hh.extend_apply _ _ _
  have suma (u : Fin s → ℝ → ℝ) (h : ∀ j, u j 0 = 0) :
      ∑ j, u j (z j) = ∑ i, u (g i) (y i) := by
    rw [← sum_subset (f:=fun j => u j (z j)) (subset_univ (univ.image g))
      (fun j _ hj => ?_),sum_image hh.injOn]
    · simp only [hz]
    have hv : ¬ ∃ i, g i = j := by simpa using hj
    change u j (z j) = 0
    rw [show z j = 0 by simp [z,Function.extend,hv],h]
  have h0 : ∑ j, z j = 0 := (suma (fun _ t => t) (fun _ => rfl)).trans hy
  have h2 := hg z h0
  have hw (i : Fin s) : ∑ j, M i j * z j = ∑ j, M i (g j)*y j :=
    suma (fun j t => M i j * t) (fun _ => mul_zero _)
  have hsq : ∑ j, z j ^ 2 = ∑ j, y j ^ 2 :=
    suma (fun _ t => t^2) (fun _ => by norm_num)
  simp only [hw,hsq] at h2
  refine le_trans ?_ h2
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=fun i => (∑ j, M i (g j)*y j)^2)
    (subset_univ (univ.image f)) (fun _ _ _ => sq_nonneg _)
  rwa [sum_image hf.injOn] at h3

theorem limites (hr : Radios C γ c δ) (hc : 1 ≤ C) (hg : 0 < γ) :
    (4*δ+c)*C ≤ γ/2 := by
  have h1 := hr.c0
  have h2 := hr.d0
  have hp := zero_lt_one.trans_le hc
  have hm : 4*C/γ ≤ Escala.coste C γ := by unfold Escala.coste; linarith
  have ht : 4 * (4*C/γ) * (24*δ+8*C*c) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
       (by positivity)).trans hr.contrae
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hg] at ht
  have h3 := mul_le_mul_of_nonneg_right hc (show 0 ≤ C*c by positivity)
  nlinarith only [ht,h3,mul_pos h2 hp,mul_pos hp h1,hg]

theorem escala {a b : Campo s} (hm : Datos M C γ) (hr : Radios C γ c δ)
    (h : Equilibrado M a b c δ) {U : Finset (Sit s)} (hu : ejesLibres U)
    (hU : (U.card:ℝ) < c*s) :
    Clase (Vivos.matriz M a b hu) (2*C) (1-γ/2) := by
  obtain ⟨ht,hz⟩ := Vivos.corto hr.c1 le_rfl hU
  have hs := hm.pos
  have hk : 0 < k U := by unfold k; rw [vivos hu]; omega
  have hk' : 0 < (k U:ℝ) := by exact_mod_cast hk
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hf : Function.Injective (izq U) := fun _ _ he =>
    (ReinasExtraccion.libres (U.image Prod.fst)).injective (Subtype.ext he)
  have hd : Function.Injective (der hu) := fun _ _ he => hf ((prolonga hu).injective he)
  have hgap := restriccion hm.gap hf hd
  have hC := hm.capacidad
  have hδ := hr.d0
  have hc := hr.c0
  have hγ := hm.g0
  have hprec (i j : Fin (k U)) :
      |Vivos.matriz M a b hu i j - M (izq U i) (der hu j)| ≤ (γ/2)/(k U:ℝ) := by
    let t := -(Vivos.ejeA a U i + Vivos.ejeB b hu j)
    let v := M (izq U i) (der hu j)
    have hv : 0 ≤ v := (hm.entrada _ _).1
    have hv' : (s:ℝ)*v ≤ C := by
      rw [mul_comm]; exact (le_div_iff₀ hs').mp (hm.entrada _ _).2
    have ha : |Vivos.ejeA a U i| ≤ δ := by
      rw [Vivos.ejeA,abs_neg]
      exact (Complex.abs_re_le_norm _).trans (h.ca _ _ hz)
    have hb : |Vivos.ejeB b hu j| ≤ δ := by
      rw [Vivos.ejeB,abs_neg]
      exact (Complex.abs_re_le_norm _).trans (h.cb _ _ hz)
    have ht' : |t| ≤ 2*δ := by
      unfold t
      rw [abs_neg]
      exact (abs_add_le _ _).trans (by linarith)
    have he := Real.abs_exp_sub_one_le (show |t| ≤ 1 by linarith [hr.d1])
    have hu' : (U.card:ℝ)*v ≤ c*C := by
      refine (mul_le_mul_of_nonneg_right hU.le hv).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv' hc.le
    have hid : (k U:ℝ) + U.card = s := by
      exact_mod_cast (show k U + U.card = s by unfold k; rw [vivos hu]; omega)
    change |(s:ℝ)/(k U:ℝ) * (v*Real.exp t) - v| ≤ _
    rw [le_div_iff₀ hk']
    conv_lhs => arg 2; rw [← abs_of_pos hk']
    rw [←abs_mul,show ((s:ℝ)/(k U:ℝ) * (v*Real.exp t) - v) * (k U:ℝ) =
        s*v*(Real.exp t-1) + U.card*v by
      rw [sub_mul,mul_right_comm,div_mul_cancel₀ _ hk'.ne']
      linear_combination -v*hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (mul_nonneg hs'.le hv),abs_of_nonneg (by positivity : 0 ≤ (U.card:ℝ)*v)]
    have hl := mul_le_mul hv' (he.trans (by linarith : 2*|t| ≤ 4*δ)) (abs_nonneg _)
      (by linarith : 0 ≤ C)
    linarith only [hl,hu',limites hr hC hγ]
  refine Escala.perturba hk hgap hm.g0 hm.g1 (h.balance U hu hU).1 hC ?_ hprec
  intro i j
  refine ⟨Vivos.positiva (fun i j => (hm.entrada i j).1) hu i j,?_⟩
  have hx : (k U:ℝ) ≤ s := by exact_mod_cast (show k U ≤ s from Nat.sub_le _ _)
  have ht' := (hm.entrada (izq U i) (der hu j)).2.trans
    (div_le_div_of_nonneg_left (by linarith : 0 ≤ C) hk' hx)
  have hl := (abs_le.mp (hprec i j)).2
  change _ ≤ 2*C/(k U:ℝ)
  have hu' : (γ/2)/(k U:ℝ) ≤ C/(k U:ℝ) :=
    div_le_div_of_nonneg_right (by linarith [hm.g1]) hk'.le
  rw [mul_div_assoc]
  exact (sub_le_iff_le_add.mp hl).trans (by linarith)

end
end ReinasFisica.Brecha




namespace ReinasFisica.Enlace
open ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open Finset Filter Metric MeasureTheory ReinasExtraccion ReinasRecorte
open ReinasDoble.Borde ReinasDiscos.Ancla ReinasInserta ReinasRetorno
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3600000
variable {s : ℕ} {T : Finset (Sit s)} {M : Fin s → Fin s → ℝ}
    {K ρ L C σ R α b N c δ B d ζ β : ℝ} {u v : Fin s → ℝ}

/-- Datos que faltan para el germen en un menor físico. El error del
permanente no es un campo de esta estructura. -/
def Local (α b R N : ℝ) (q k : ℕ) (Y : Fin k → Fin k → ℝ) (h : ℂ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_h : IsProbabilityMeasure μ),
    Nonempty (ReinasDoble.Borde.Campos Y μ) ∧
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (closedBall 0 R) ∧
      (∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ N) ∧
      ReinasInserta.DivisibleOrigen q (fun z => ReinasComponentes.Llegada.parcialesZ Y z - F z) ∧
      h = Gamma.media (Set.Icc b α) (Gamma.nucleo k) (fun y => F y)

structure Plan (s : ℕ) (K ρ L α b R N β B d : ℝ) : Prop where
  izq : 1 < α
  der : 0 < b
  der' : b < 1
  disco : α < R
  gap : R * ρ < 1
  techo : 0 ≤ N
  fraccion : 0 < β
  coste : ∀ k : ℕ, s ≤ 2*k → k ≤ s →
    Gamma.precio k ⌊β*s⌋₊ K ρ α b R N L ≤ B * Real.exp (-(s/d))

theorem constantes (K ρ L : ℝ) (hα : 1 < α) (hb : 0 < b) (hb' : b < 1)
    (hR : α < R) (hg : R*ρ < 1) (hN : 0 ≤ N) (hβ : 0 < β) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ s : ℕ in atTop, Plan s K ρ L α b R N β B d := by
  obtain ⟨B,d,hB,hd,he⟩ := Ventana.uniforme K ρ L hα hb hb' hR hN
    (show 0 < 2/β by positivity)
  refine ⟨B,d,hB,hd,?_⟩
  filter_upwards [he,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/β)]
    with m hcost hsize
  refine ⟨hα,hb,hb',hR,hg,hN,hβ,fun k hk hk' => hcost k _ hk hk' ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hβ]
  linarith only [(div_le_iff₀ hβ).mp hsize,Nat.lt_floor_add_one (β*m)]

theorem aplica {k : ℕ} {Y : Fin k → Fin k → ℝ} {H W : E s → ℂ} {x : E s}
    (h : Plan s K ρ L α b R N β B d) (hg : Gamma.Carta H W (c*s) L)
    (hx : x ∈ ball (0:E s) (c*s)) (h₁ : s ≤ 2*k) (h₂ : k ≤ s)
    (hY : Clase Y K ρ) (ht : Local α b R N ⌊β*s⌋₊ k Y (H x)) :
    ‖(Hhoja Y:ℂ) - H x‖ * (2*Real.exp L) ≤ B*Real.exp (-(s/d)) := by
  obtain ⟨Ω,m,μ,hμ,⟨f⟩,F,hF,hN,hd,he⟩ := ht
  exact Ventana.compara hg hx hY h.izq h.der h.der' h.disco h.gap
    f hF h.techo hN hd he (h.coste _ h₁ h₂)

def Fisica (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (C σ ζ B d : ℝ) : Prop :=
  ∃ c δ L α b R N β : ℝ,
    Radios C (1-σ) c δ ∧ ζ ≤ c ∧ ζ ≤ 1/2 ∧ 2 ≤ c*d ∧ 4*δ ≤ B ∧ L+1 ≤ B ∧
    Plan s (2*C) (1-(1-σ)/2) L α b R N β B d ∧
    ∀ a f : Campo s, Equilibrado M a f c δ →
      ∃ H W : E s → ℂ, Gamma.Carta H W (c*s) L ∧
        Local α b R N ⌊β*s⌋₊ s M (H 0) ∧
        ∀ U ⊆ T, ∀ h : ejesLibres U, (U.card:ℝ) < ζ*s →
          Local α b R N ⌊β*s⌋₊ _ (Vivos.matriz M a f h) (H (borra U))

theorem carta (he : ReinasNexos.Escala.Equilibrio T C σ M u v) (hσ : σ < 1)
    (hp : Fisica T M C σ ζ B d) : Menores.HayCarta T M ζ B d := by
  obtain ⟨c,δ,L,α,b,R,N,β,hr,hζ,hζ',hd,hB,hL,plan,hh⟩ := hp
  obtain ⟨a,f,hf⟩ := construccion (deClase he hσ) hr
  obtain ⟨H,W,hg,h0,hU⟩ := hh a f hf
  have hs := he.1.tam
  have hc := hr.c0
  refine Vivos.carta hs (fun i j => (he.1.entrada i j).1) hc hr.c1 hd hζ
    hr.d0.le hB hL hf.ha hf.ca hf.hb hf.cb hg ⟨?_,?_⟩
  · have hu : Clase M (2*C) (1-(1-σ)/2) := by
      refine ⟨hs,by linarith [he.1.uno],fun i j => ⟨(he.1.entrada i j).1,?_⟩,he.1.operador.trans (by linarith)⟩
      linarith [(he.1.entrada i j).2,he.1.uno]
    exact aplica (k:=s) plan hg (mem_ball_self (by positivity)) (by omega) le_rfl hu h0
  intro U hu hu' hh'
  have hc' := hh'.trans_le (mul_le_mul_of_nonneg_right hζ' (Nat.cast_nonneg _))
  have hcard : 2 * U.card < s := by exact_mod_cast (show 2 * (U.card:ℝ) < s by linarith)
  exact aplica (k:=s-(U.image Prod.fst).card) plan hg (Vivos.corto hr.c1 hζ hh').2 (by rw [vivos hu']; omega)
    (Nat.sub_le _ _) (Brecha.escala (deClase he hσ) hr hf hu' (hh'.trans_le
      (mul_le_mul_of_nonneg_right hζ (Nat.cast_nonneg _)))) (hU U hu hu' hh')

end
end ReinasFisica.Enlace

namespace ReinasFisica.Hoja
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

/-- En cada máscara se usan dos funciones holomorfas en una bola común.
El resto del empalme de la hoja se conserva. -/
def Entradas (C σ ζ B₁ d₁ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    Enlace.Fisica A M C σ ζ B₁ d₁ ∧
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
  ∀ C σ K B : ℝ, 1 ≤ C → σ < 1 → 0 < K → 0 < B → ∃ L ζ B₁ d₁ α₀ : ℝ,
    B ≤ L ∧
    0 < ζ ∧ 0 ≤ B₁ ∧ 0 < d₁ ∧ d₁ ≤ L ∧ ReinasTerna.Borrado.radio d₁ ≤ L ∧ 4 ≤ L ∧ ReinasTerna.Borrado.radio 4 ≤ L ∧ 2*L*ζ ≤ 1 ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Entradas C σ ζ B₁ d₁ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)

theorem reduce (h : B6) : ReinasRetorno.Hoja.B6 := by
  intro C σ K B hC hσ hK hB
  obtain ⟨L,ζ,B₁,d₁,u,hL,hζ,hb₁,hd₁,hL₁,hr₁,hL₄,hr₄,hz₁,hu,ha⟩ := h C σ K B hC hσ hK hB
  refine ⟨L,ζ,B₁,d₁,u,hL,hζ,hb₁,hd₁,hL₁,hr₁,hL₄,hr₄,hz₁,hu,?_⟩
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
  filter_upwards [hn] with n hn'
  intro hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  obtain ⟨hp,hrest⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  exact ⟨Enlace.carta he hσ hp,hrest⟩

end
end ReinasFisica.Hoja

