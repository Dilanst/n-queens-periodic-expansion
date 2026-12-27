import ReinasNudos.Marcada
import ReinasNudos.Seis
import ReinasNudos.Germen
import ReinasNudos.Disco
import ReinasNudos.Jacobi
import ReinasNudos.Puentes
import ReinasNudos.Sitio

/-! Síntesis para el segundo coeficiente. -/
namespace ReinasNudos.Matriz
open ReinasCatalogo ReinasCatalogo.Masa ReinasComponentes.Llegada
open ReinasDiscos.Ancla ReinasExtraccion Finset Filter Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 2400

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

def O := Canonico.axial Y

def R (z : ℂ) := (1 + z • O Y)⁻¹ * O Y

theorem regular (i j : Lado k) : AnalyticAt ℂ (fun z => R Y z i j) 0 := by
  refine Disco.cociente (D := fun z : ℂ => 1 + z • O Y) (B := fun _ => O Y)
    ?_ (fun _ _ => analyticAt_const) (by simp) i j
  intro u v
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

theorem valor : R Y 0 = O Y := by simp [R]

theorem raizRegular : AnalyticAt ℂ (raiz Y) 0 := by
  have hh : AnalyticAt ℂ (Segundo.auxiliar Y) ((0:ℂ)^2) := by simpa using Segundo.regular Y
  exact hh.comp (f := fun z : ℂ => z^2) ((show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id).fun_pow 2)

def precio (Y : Fin k → Fin k → ℝ) (j : ℕ) :=
    Lectura.lee j (fun z => Piernas.S (fun _ : Lado k => (1:ℂ))
      (Canonico.libre (Canonico.axial Y) z) (raiz Y z) (j-2))

theorem contraccion : precio Y 3 =
    (2/3:ℂ) * ∑ e : Fin k × Fin k, (centrada Y e:ℂ)^3 := by
  have hg (z : ℂ) : Canonico.libre (Canonico.axial Y) z = (fun i j => z * R Y z i j) := by
    unfold Canonico.libre R O
    rw [mul_smul_comm]
    rfl
  have hn (i : Lado k) : R Y 0 i i = 0 := by rw [valor];exact Canonico.nula Y i
  have hp : ∀ z : ℂ, raiz Y (-z) = raiz Y z := by
    intro z; simp only [raiz,logRaiz,neg_sq]
  unfold precio
  simp_rw [hg]
  have hh := Germen.lectura (fun _ => (1:ℂ)) (R Y) (regular Y) hn (raizRegular Y) (raizInicio Y) hp
  rw [valor] at hh
  exact hh.trans (Seis.principal Y)

theorem tercerGrado (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) :
    precio Y 3 =
      ∑ U ∈ parciales k with U.card = 3, ((∏ u ∈ U, centrada Y u : ℝ):ℂ) := by
  rw [contraccion,←Complex.ofReal_sum]
  change _ = Complex.ofReal (∑ U ∈ Marcada.nivel k 3, ∏ e ∈ U, centrada Y e)
  rw [Marcada.tres Y hf hc]
  push_cast
  rfl

def DesdeCuatro : Prop :=
  ∀ k : ℕ, ∀ Y : Fin k → Fin k → ℝ, (∀ i, ∑ j, Y i j = 1) →
    (∀ j, ∑ i, Y i j = 1) → ∀ j, 4 ≤ j →
      precio Y j = ∑ U ∈ parciales k with U.card = j, ((∏ u ∈ U, centrada Y u : ℝ):ℂ)

theorem equivalencia : Enlace.WickUniversal ↔ DesdeCuatro := by
  constructor
  · intro h k Y hf hc j hj
    exact h k Y hf hc (j+1) j (by omega) (by omega)
  · intro h k Y hf hc q j _ hj
    rcases eq_or_lt_of_le hj with hj|hj
    · subst j; exact tercerGrado Y hf hc
    · exact h k Y hf hc j hj

end
end ReinasNudos.Matriz

namespace ReinasNudos.Cinco
open ReinasFisica ReinasEtiquetas ReinasCatalogo Finset
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRecorte
open scoped Classical
noncomputable section

theorem cancela : Ejes.constante = 0 := by
  rw [Uno.resta]
  change -(1/4:ℂ) + Nudos.uno = 0
  rw [Sitio.exacta]
  ring

def resto := Siete.importe .doble + Siete.importe .cuatro + Siete.importe .fijos +
  Siete.importe .libre + Siete.importe .mixto

theorem reduce : Fila.coef = -(1/4) + resto := by
  rw [Fila.siete,cancela,Dos.importe,Puentes.importe]
  unfold resto
  ring

theorem criterio : Fila.coef = -1 ↔ resto = -(3/4) := by
  rw [reduce]
  constructor <;> intro h <;> linear_combination h

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem ordinaria (hn : 0 < ordenInsercion J n) :
    ReinasRetorno.Cierre.ordinario Y = ((2*r:ℝ):ℂ)^2 * ReinasRetorno.Cierre.precio Y ↔
    resto = -(3/4) ∨ ((2*r:ℝ):ℂ)^2 * ReinasRetorno.Cierre.precio Y = 0 := by
  rw [Fila.criterio Y hn,criterio]

theorem contacto (hn : 2 ≤ ordenInsercion J n) (h : resto = -(3/4)) :
    ReinasFisica.Cierre.contactosDos Y ↔ Fila.marca Y :=
  Fila.soloMarca Y hn (criterio.mpr h)

end
end ReinasNudos.Cinco


namespace ReinasNudos.Paso
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open ReinasCatalogo ReinasCatalogo.Masa ReinasExtraccion ReinasInserta ReinasComponentes.Llegada
open ReinasNudos.Disco ReinasEtiquetas.Integral
open Finset Filter Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2600

variable {s : ℕ} {b a c C R ρ : ℝ}

/-- La rama se pide normalizada, sin estimaciones cuantitativas. -/
structure Logaritmo (P : BloqueBase s c C ρ) (b a R : ℝ) where
  F : E s → ℂ → ℂ
  DB : E s → Banda b a
  cero : ∀ x ∈ ball (0:E s) (c*s), F x 0 = 0
  identidad : ∀ x ∈ ball (0:E s) (c*s), ∀ t ∈ closedBall (0:ℂ) R,
    ∀ᶠ y : ℂ in 𝓝 t, Complex.exp (-2 * F x y) = (Disco.den x (P.A x) y).det
  enD : ∀ x ∈ ball (0:E s) (c*s), AnalyticOnNhd ℂ (F x) (closedBall 0 R)
  uno : AnalyticOnNhd ℂ (fun x => F x 1) (ball 0 (c*s))
  banda : AnalyticOnNhd ℂ DB (ball 0 (c*s))
  evalua : ∀ x ∈ ball (0:E s) (c*s), ∀ y : ↥(Set.Icc b a), DB x y = Complex.exp (F x y.val)

def limite (R C ρ : ℝ) := 3 * Jacobi.mayor R C ρ / 2 * R

theorem acota (hs : 0 < s) (hc : c ≤ 1/2) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hg : R * ρ < 1) {P : BloqueBase s c C ρ} (W : Logaritmo P b a R)
    (x : E s) (hx : x ∈ ball (0:E s) (c*s)) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖W.F x z‖ ≤ limite R C ρ := by
  have hp := Disco.precioUno hR hC hg
  have hp' : 0 ≤ Disco.precio R C ρ := by linarith
  have hC' : 0 ≤ C := by linarith
  apply le_trans (Jacobi.uniforme hs hC hR (Masa.mayorante hc x hx) (P.tam x hx)
    (P.operador x hx) hg (fun t ht => (W.enD x hx t ht).differentiableAt)
    (W.cero x hx) (W.identidad x hx) hz)
  exact mul_le_mul_of_nonneg_left hz (by unfold Jacobi.mayor; positivity)

def rama (hs : 0 < s) (hc : c ≤ 1/2) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hg : R * ρ < 1) {P : BloqueBase s c C ρ} (V : Logaritmo P b a R) :
    Rama s b a c (limite R C ρ) R where
  det := fun x y => Complex.exp (V.F x y)
  W := fun x => V.F x 1
  DB := V.DB
  det1 := fun _ _ => rfl
  limite := fun x hx => acota hs hc hC hR hg V x hx 1 (by simpa using hR)
  logDet := V.uno
  evaluacionD := V.evalua
  reglaD := V.banda
  enD := fun x hx t ht => analyticAt_cexp.comp (V.enD x hx t ht)
  precioD := by
    intro x hx y hy
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (acota hs hc hC hR hg V x hx y (mem_closedBall_zero_iff.mp hy)))

def Datos {s : ℕ} (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
    (ζ c δ b a R C ρ : ℝ) : Prop :=
  ∀ u v : Campo s, Equilibrado M u v c δ →
    ∃ (P : BloqueBase s c C ρ) (D : Logaritmo P b a R),
      ((fun z => Complex.exp (D.F 0 z)) = ReinasDiscos.Ancla.raiz M ∧ P.A 0 = Canonico.axial M) ∧
      ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
        (fun z => Complex.exp (D.F (borra U) z)) = ReinasDiscos.Ancla.raiz (Vivos.matriz M u v hu) ∧
        ∀ i j, P.A (borra U) (Bloque.vivo hu i) (Bloque.vivo hu j) =
          Canonico.axial (Vivos.matriz M u v hu) i j

theorem transferencia {C₀ σ : ℝ} (hC : 1 ≤ C₀) (hs : σ < 1) :
    ∃ b a R c δ : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧ a < R ∧ 1-b ≤ R-1 ∧
      R * (1-(1-σ)/2) < 1 ∧ Radios C₀ (1-σ) c δ ∧ c ≤ 1/2 ∧
    ∀ t : ℝ, 0 < t → t ≤ c → Radios C₀ (1-σ) t δ ∧
    ∀ C' ρ : ℝ, 1 ≤ C' → R*ρ < 1 →
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ) (ζ : ℝ), ζ ≤ t → ReinasNexos.Escala.Equilibrio T C₀ σ M u v →
        Datos T M ζ t δ b a R C' ρ → Matriz.DesdeCuatro →
          ReinasFisica.Enlace.Fisica T M C₀ σ ζ B d ∧ ReinasRetorno.Menores.HayCarta T M ζ B d := by
  obtain ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,h⟩ := ReinasCatalogo.Enlace.transferencia hC hs
  refine ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,?_⟩
  intro t ht htc
  obtain ⟨hr',hp⟩ := h t ht htc
  refine ⟨hr',?_⟩
  intro C' ρ hC' hg'
  obtain ⟨_,B,d,_,hB,hd,hEv⟩ := hp (limite R C' ρ) (Disco.precio R C' ρ)
    (Disco.precioUno (ha.trans hR).le hC' hg')
  refine ⟨B,d,hB,hd,?_⟩
  filter_upwards [hEv,eventually_gt_atTop (0:ℕ)] with s he hs'
  intro T M u v ζ hz h0 h1 h2
  refine he T M u v ζ hz h0 (Disco.espectral hs' (htc.trans hc) (zero_le_one.trans hC')
    hb hR.le hg' (by linarith) ht hz ?_) (Matriz.equivalencia.mpr h2)
  intro u' v' he'
  obtain ⟨P,D,h₀,hU⟩ := h1 u' v' he'
  exact ⟨P,rama hs' (htc.trans hc) hC' (ha.trans hR).le hg' D,h₀,hU⟩

end
end ReinasNudos.Paso
