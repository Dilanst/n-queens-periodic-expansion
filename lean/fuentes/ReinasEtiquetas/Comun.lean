import ReinasEtiquetas.Integral
import ReinasEtiquetas.Momentos
import ReinasEtiquetas.Disco

/-! La misma aplicación T ↦ H(T) para todos los menores. El término de
exceso se estima antes de promediar, pero la parte lineal se paga sólo
después de integrar. -/
namespace ReinasEtiquetas.Comun
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Gamma
open ReinasEtiquetas.Integral
open ReinasFisica.Newton ReinasFisica.Fisico
open Finset Filter Metric MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2000

variable {s q : ℕ} {a b c L A R : ℝ}

def techo (L : ℝ) := 2 * Real.exp L
def fijo (L A : ℝ) := 2 * Real.exp L * Exceso.coste A
def error (b a L A R : ℝ) := 2 * fijo L A + Momentos.constante b a *
  (Disco.cuadratico (techo L) R + Disco.lineal (techo L) R)

structure Datos (s q : ℕ) (b a c L A R : ℝ) : Prop where
  pos : 0 < s
  hb : 0 < b
  izq : b < 1
  der : 1 < a
  cin : c ≤ 1/2
  fase : 4*c*a^2 ≤ b
  radio : a < R
  sim : 1-b ≤ R-1
  carga : 1 ≤ A
  corto : 4 * Exceso.coste A * q ≤ (s:ℝ)
  grande : 2 * Exceso.coste A ≤ (s:ℝ)
  admite : error b a L A R * Real.exp L ≤ (s:ℝ)/2

/-- Estas son entradas del truncamiento, sin información sobre la integral
ni sobre su logaritmo. Para acotar sólo se miran el centro 1 y la circunferencia. -/
structure Tabla (s q : ℕ) (b a c L A R : ℝ)
    (S : E s → ℂ → ℂ) (W : E s → ℂ) (F : E s → Banda b a) : Prop where
  suave : AnalyticOnNhd ℂ F (ball 0 (c*s))
  coincide : ∀ x ∈ ball (0:E s) (c*s), ∀ y : ↥(Set.Icc b a), F x y = S x y.val
  logDet : AnalyticOnNhd ℂ W (ball 0 (c*s))
  limite : ∀ x ∈ ball (0:E s) (c*s), ‖W x‖ ≤ L
  disco : ∀ x ∈ ball (0:E s) (c*s), DifferentiableOn ℂ (S x) (closedBall 0 R)
  centro : ∀ x ∈ ball (0:E s) (c*s), Exceso.acopla s q A (Complex.exp (W x)) (S x 1)
  borde : ∀ x ∈ ball (0:E s) (c*s), ∀ z : ℂ, ‖z‖ = R →
    ∃ d : ℂ, ‖d‖ ≤ Real.exp L ∧ Exceso.acopla s q A d (S x z)

variable {S : E s → ℂ → ℂ} {W : E s → ℂ} {F : E s → Banda b a} {x : E s}
    (h : Datos s q b a c L A R) (g : Tabla s q b a c L A R S W F)

include h g in
theorem circulo (hx : x ∈ ball (0:E s) (c*s)) (z : ℂ) (hz : ‖z‖ = R) :
    ‖S x z‖ ≤ techo L := by
  obtain ⟨d,hd,hS⟩ := g.borde x hx z hz
  exact (Exceso.errores h.carga h.pos h.corto h.grande hd hS).2

include h g in
theorem taylor (hx : x ∈ ball (0:E s) (c*s)) :
    ‖deriv (S x) 1‖ ≤ Disco.lineal (techo L) R ∧
    ∀ y ∈ Set.Icc b a,
    ‖S x y - Complex.exp (W x) - ((y:ℂ)-1)*deriv (S x) 1‖ ≤
      fijo L A / s + Disco.cuadratico (techo L) R * (y-1)^2 := by
  have hd : ‖Complex.exp (W x)‖ ≤ Real.exp L := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (g.limite x hx))
  have hc := (Exceso.errores h.carga h.pos h.corto h.grande hd (g.centro x hx)).1
  obtain ⟨hp,he⟩ := Disco.segundo (h.der.trans h.radio) (g.disco x hx) (circulo h g hx)
  refine ⟨hp,fun y hy => ?_⟩
  have hsmall : |y-1| ≤ R-1 := abs_le.mpr
    ⟨by linarith [hy.1,h.sim],by linarith [hy.2,h.radio]⟩
  rw [show S x y - Complex.exp (W x) - ((y:ℂ)-1)*deriv (S x) 1 =
      (S x 1 - Complex.exp (W x)) + (S x y - S x 1 - ((y:ℂ)-1)*deriv (S x) 1) by ring]
  exact (norm_add_le _ _).trans (add_le_add hc (he y hsmall))

include h in
theorem momentos (hx : x ∈ ball (0:E s) (c*s)) :
    let w := nucleo (Integral.tam x)
    let J := ∫ y in Set.Icc b a, w y
    J ≠ 0 ∧ m0 (Set.Icc b a) w ≤ 2 * ‖J‖ ∧
    m1 (Set.Icc b a) w ≤ Momentos.constante b a / s * ‖J‖ ∧
    m2 (Set.Icc b a) w ≤ Momentos.constante b a / s * ‖J‖ := by
  have hs : (0:ℝ) < s := by exact_mod_cast h.pos
  have hk : ‖Integral.tam x - ((s:ℝ):ℂ)‖ ≤ c*s := by
    rw [Complex.ofReal_natCast]
    exact (tamCerca x).trans (mem_ball_zero_iff.mp hx).le
  obtain ⟨hr,him⟩ := Momentos.desdeDisco h.hb hs h.cin h.fase hk
  exact Momentos.normalizados h.hb h.izq h.der hs hr him

include h g in
theorem distancia (hx : x ∈ ball (0:E s) (c*s)) :
    let w := nucleo (Integral.tam x)
    let U := Set.Icc b a
    (m0 U w * (fijo L A / s) + m2 U w * Disco.cuadratico (techo L) R +
      m1 U w * ‖deriv (S x) 1‖) / ‖∫ y in U, w y‖ ≤ error b a L A R / s := by
  obtain ⟨hj,h0,h1,h2⟩ := momentos h hx
  have hD := (Momentos.constantePos h.hb h.izq h.der).le
  have hr : 0 < R-1 := sub_pos.mpr (h.der.trans h.radio)
  have hQ : 0 ≤ Disco.cuadratico (techo L) R := by
    unfold Disco.cuadratico Disco.lineal techo
    positivity
  have hp := Exceso.positivo h.carga
  have hA : 0 ≤ fijo L A / (s:ℝ) := by unfold fijo; positivity
  dsimp only
  rw [div_le_iff₀ (norm_pos_iff.mpr hj)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h0 hA)
    (mul_le_mul_of_nonneg_right h2 hQ))
    (mul_le_mul h1 (taylor h g hx).1 (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold error
  ring

def H (b a : ℝ) (S : E s → ℂ → ℂ) (x : E s) : ℂ :=
  media (Set.Icc b a) (nucleo (Integral.tam x)) (fun y => S x y)

include h g in
theorem construye : Carta (H b a S) W (c*s) L := by
  have hba := h.izq.le.trans h.der.le
  have he (x : E s) (hx : x ∈ ball (0:E s) (c*s)) (y : ℝ) (hy : y ∈ Set.Icc b a) :
      ext hba (F x) y = S x y := by
    rw [Integral.ext,Set.projIcc_of_mem hba hy]
    exact g.coincide x hx ⟨y,hy⟩
  have hn : AnalyticOnNhd ℂ
      (fun z => ∫ y in Set.Icc b a, nucleo (Integral.tam z) y * S z y) (ball (0:E s) (c*s)) := by
    intro z hz
    apply (mediaAnalitica h.hb hba (g.suave z hz)).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp only [he x hx y hy]
  refine desdeMomentos (w:=fun x => nucleo (Integral.tam x)) (f:=fun x y => S x y)
    (p:=fun x => deriv (S x) 1) (A:=fijo L A/s) (B:=Disco.cuadratico (techo L) R)
    measurableSet_Icc g.logDet g.limite hn (fun x _ => masaAnalitica h.hb hba x)
    (fun x hx => (momentos h hx).1) ?_ (fun x hx => (taylor h g hx).2) ?_
  · intro x hx
    obtain ⟨h₀,h₁,h₂⟩ := Momentos.integrables (a:=a) (Integral.tam x) h.hb
    refine ⟨h₀,h₁,h₂,?_⟩
    have hf : ContinuousOn (fun y : ℝ => S x y) (Set.Icc b a) :=
      (extCont hba (F x)).continuousOn.congr (fun y hy => (he x hx y hy).symm)
    exact ((Momentos.continua (Integral.tam x) h.hb).mul hf).integrableOn_Icc
  intro x hx
  have hs : (0:ℝ) < s := by exact_mod_cast h.pos
  apply (mul_le_mul_of_nonneg_right (distancia h g hx) (Real.exp_pos _).le).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hs]
  linarith only [h.admite]


section Fisicos
open ReinasInserta ReinasExtraccion ReinasDoble.Borde ReinasComponentes.Llegada

/-- Insumos de campos y de coincidencia local del punto físico. La cota del
borde, la media y el logaritmo ya no figuran en la hipótesis. -/
def Germen {k : ℕ} (q : ℕ) (Y : Fin k → Fin k → ℝ) (P : ℂ → ℂ) : Prop :=
  (∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_h : IsProbabilityMeasure μ),
    Nonempty (Campos Y μ)) ∧
  DivisibleOrigen q (fun z => parcialesZ Y z - P z)

include h g in
theorem localFisico {k : ℕ} {Y : Fin k → Fin k → ℝ}
    (hx : x ∈ ball (0:E s) (c*s)) (hk : Integral.tam x = k) (he : Germen q Y (S x)) :
    Enlace.Local a b R (techo L) q k Y (H b a S x) := by
  obtain ⟨⟨Ω,m,μ,hμ,f⟩,hg⟩ := he
  refine ⟨Ω,m,μ,hμ,f,S x,g.disco x hx,circulo h g hx,hg,?_⟩
  rw [H,hk]

include h g in
theorem todos {M : Fin s → Fin s → ℝ} {T : Finset (Sit s)}
    {u v : Campo s} {ζ : ℝ} (hc : 0 < c) (hz : ζ ≤ c)
    (h0 : Germen q M (S 0))
    (hp : ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
      Germen q (Vivos.matriz M u v hu) (S (borra U))) :
    Carta (H b a S) W (c*s) L ∧
    Enlace.Local a b R (techo L) q s M (H b a S 0) ∧
    ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
      Enlace.Local a b R (techo L) q _ (Vivos.matriz M u v hu) (H b a S (borra U)) := by
  have hs := h.pos
  refine ⟨construye h g, localFisico h g (mem_ball_self (by positivity)) tamCero h0,?_⟩
  intro U hU hu hu'
  refine localFisico h g ?_ (tamBorra hu) (hp U hU hu hu')
  rw [mem_ball_zero_iff]
  exact (ReinasFisica.Coordenadas.tam U).trans_lt (hu'.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)))

/-- Los requisitos de tamaño de la truncación se satisfacen desde un
umbral común. Sólo el radio de la bola, el disco y los precios son fijos. -/
theorem umbral {β : ℝ} (hb : 0 < b) (hib : b < 1) (ha : 1 < a)
    (hδ : c ≤ 1/2) (hφ : 4*c*a^2 ≤ b)
    (hR : a < R) (hi : 1-b ≤ R-1) (hA : 1 ≤ A)
    (hβ : 4 * Exceso.coste A * β ≤ 1) (hβ0 : 0 < β) (L : ℝ) :
    ∀ᶠ s : ℕ in atTop, Datos s ⌊β*s⌋₊ b a c L A R := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*Exceso.coste A),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
      (2*(error b a L A R * Real.exp L))] with m hm he hh
  refine ⟨hm,hb,hib,ha,hδ,hφ,hR,hi,hA,?_,he,by linarith⟩
  have hcost := Exceso.positivo hA
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ β*(m:ℝ)))
    (show 0 ≤ 4*Exceso.coste A by positivity)).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ (m:ℝ))).trans (by simp)

end Fisicos

end
end ReinasEtiquetas.Comun

namespace ReinasEtiquetas.Llegada
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open ReinasEtiquetas.Comun ReinasEtiquetas.Integral
open ReinasExtraccion ReinasDiscos.Ancla ReinasRetorno
open Finset Filter Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

variable {s : ℕ} {C σ ζ B d : ℝ} {T : Finset (Sit s)} {M : Fin s → Fin s → ℝ}

/-- Las funciones de la integral y de su logaritmo no son datos de entrada. -/
def Insumos (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (C σ ζ B d : ℝ) : Prop :=
  ∃ c δ L a b R A β : ℝ,
    Radios C (1-σ) c δ ∧ ζ ≤ c ∧ ζ ≤ 1/2 ∧ 2 ≤ c*d ∧ 4*δ ≤ B ∧ L+1 ≤ B ∧
    Enlace.Plan s (2*C) (1-(1-σ)/2) L a b R (techo L) β B d ∧
    Comun.Datos s ⌊β*s⌋₊ b a c L A R ∧
    ∀ u v : Campo s, Equilibrado M u v c δ →
      ∃ (S : E s → ℂ → ℂ) (W : E s → ℂ) (F : E s → Banda b a),
        Tabla s ⌊β*s⌋₊ b a c L A R S W F ∧
        Comun.Germen ⌊β*s⌋₊ M (S 0) ∧
        ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
          Comun.Germen ⌊β*s⌋₊ (Vivos.matriz M u v hu) (S (borra U))

theorem fisica (h : Insumos T M C σ ζ B d) : Enlace.Fisica T M C σ ζ B d := by
  obtain ⟨c,δ,L,a,b,R,A,β,hr,hz,hz',hd,hδ,hL,hp,hD,hh⟩ := h
  refine ⟨c,δ,L,a,b,R,techo L,β,hr,hz,hz',hd,hδ,hL,hp,?_⟩
  intro u v he
  obtain ⟨S,W,F,hS,h0,hU⟩ := hh u v he
  exact ⟨H b a S,W,todos hD hS hr.c0 hz h0 hU⟩

theorem aplica {u v : Fin s → ℝ}
    (he : ReinasNexos.Escala.Equilibrio T C σ M u v) (hs : σ < 1)
    (h : Insumos T M C σ ζ B d) : Menores.HayCarta T M ζ B d :=
  Enlace.carta he hs (fisica h)

/-- Un mismo corte lineal sirve para la comparación exponencial en todos
los menores y para la suma de excesos de la integral en toda la bola. -/
theorem compatibles {b a c R A : ℝ} (K ρ L : ℝ)
    (hb : 0 < b) (hib : b < 1) (ha : 1 < a)
    (hδ : c ≤ 1/2) (hφ : 4*c*a^2 ≤ b)
    (hR : a < R) (hi : 1-b ≤ R-1) (hg : R*ρ < 1) (hA : 1 ≤ A) :
    ∃ β B d : ℝ, 0 < β ∧ 0 < B ∧ 0 < d ∧ ∀ᶠ s : ℕ in atTop,
      Enlace.Plan s K ρ L a b R (techo L) β B d ∧
      Comun.Datos s ⌊β*s⌋₊ b a c L A R := by
  let β := (4 * Exceso.coste A)⁻¹
  have hc := Exceso.positivo hA
  have hp : 0 < β := by unfold β; positivity
  have ht : 4 * Exceso.coste A * β ≤ 1 := (mul_inv_cancel₀ (by positivity : 4 * Exceso.coste A ≠ 0)).le
  obtain ⟨B,d,hB,hd,hp'⟩ := Enlace.constantes K ρ L ha hb hib hR hg
    (show 0 ≤ Comun.techo L by unfold Comun.techo; positivity) hp
  exact ⟨β,B,d,hp,hB,hd,hp'.and (umbral hb hib ha hδ hφ hR hi hA ht hp L)⟩

end
end ReinasEtiquetas.Llegada

