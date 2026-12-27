import ReinasTerna
import ReinasRetorno.Factorial
import ReinasRetorno.Peldano
import ReinasRetorno.Cociente
import ReinasRetorno.Enlaces

/-! Las dos piezas analíticas y la razón factorial de la carta del artículo 6 se usan a escala de una
misma máscara. El umbral de tamaño y el radio son uniformes en sus caras. -/
namespace ReinasRetorno.Menores
open Finset Filter Topology Metric ReinasExtraccion ReinasRecorte ReinasEmpareja
open ReinasEmpareja.Local (Sitio Cotas)
open ReinasTerna ReinasNexos ReinasInserta ReinasNexos.Mezcla ReinasRamas.Perdidas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 1800
variable {s : ℕ} {A T : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {D : Sitio s → Sitio s → Prop} {ζ B d K L C σ α a : ℝ}
  {u v : Fin s → ℝ}

def ajuste {κ : Type} (s : ℕ) (U : Finset κ) := Real.log (Cociente.razon s (s - U.card))

def normal (M : Fin s → Fin s → ℝ) (U : Finset (Sitio s)) :=
  pIncluye M U * Real.exp (-ajuste s U)

/-- El dato de gamma se pide por separado para el numerador y la base.
Se permite un espacio complejo de distinta dimensión en cada máscara. -/
structure Carta (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (ζ B d : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  t : Sitio s → E
  k : ℝ
  c : ℝ
  hk : 0 < k
  hc : 0 < c
  escala : 2*k ≤ c*d
  sitio : ∀ i ∈ A, ‖t i‖ ≤ k
  S : E → ℂ
  G : E → ℂ
  ana : ∀ f ∈ ({S,G} : Finset (E → ℂ)), AnalyticOnNhd ℂ f (ball 0 (c*s))
  norma : ∀ f ∈ ({S,G} : Finset (E → ℂ)), ∀ x ∈ ball (0:E) (c*s), ‖f x‖ ≤ B*s
  base : ∃ y : ℝ, |y| ≤ B*Real.exp (-(s/d)) ∧
    Hhoja M = Real.exp (G 0).re * (1+y)
  menorFisico : ∀ U ⊆ A, ∀ hU : ejesLibres U, (U.card:ℝ) < ζ*s →
    let x := ∑ i ∈ U, t i
    Cociente.datos (menor (U.image Prod.fst) (prolonga hU) M)
      s (S x).re (ajuste s U) (G x).re (B*Real.exp (-(s/d)))

def HayCarta (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ) (ζ B d : ℝ) : Prop :=
  ∃ (E : Type) (_e : NormedAddCommGroup E) (_h : NormedSpace ℂ E),
    Nonempty (Carta A M ζ B d E)

def apta (B d : ℝ) (s : ℕ) := 1 ≤ (s:ℝ) ∧ 4*B*Real.exp (-(s/d)) ≤ 1/2

theorem umbral (B : ℝ) (hd : 0 < d) : ∀ᶠ s : ℕ in atTop, apta B d s := by
  have h : Tendsto (fun s : ℕ => 4*B*Real.exp (-((s:ℝ)/d))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const hd)
    simpa only [Function.comp_def,mul_zero] using ht.const_mul (4*B)
  exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1).and
    (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))

theorem aprox (eq : Escala.Equilibrio A C σ M u v)
    (hc : HayCarta A M ζ B d) (hs : apta B d s) (hb : 0 ≤ B) (hd : 0 < d)
    (hz : 2*d*ζ ≤ 1) (ht : T ⊆ A) (he : ejesLibres T)
    (hj : (T.card:ℝ) < ζ*s) (hj' : 3 ≤ T.card) :
    Borrado.Aproxima T (fun R => Real.log (normal M R)) (2*(4*B)) d s := by
  obtain ⟨E,hE,hN,⟨P⟩⟩ := hc
  let g : E → ℂ := fun x => P.S x + P.G x - P.G 0
  have hpos : 0 < (s:ℝ) := zero_lt_one.trans_le hs.1
  have hm (i : Sitio s) (hi : i ∈ T) : 0 < M i.1 i.2 := by
    refine lt_of_le_of_ne (eq.1.entrada _ _).1 ?_
    intro hh
    have hh' := eq.2.2.2.1 i.1 i.2
    rw [if_pos (ht hi),← hh,mul_zero] at hh'
    exact one_ne_zero hh'
  have j : 2*(T.card:ℝ)*d ≤ s := by
    have hu := mul_le_of_le_one_left hpos.le hz
    linarith only [mul_lt_mul_of_pos_left hj (by positivity : 0 < 2*d),hu]
  have hdg : AnalyticOnNhd ℂ g (ball 0 (P.c*s)) := by
    intro x hx
    exact ((P.ana P.S (by simp) x hx).add
      (P.ana P.G (by simp) x hx)).sub analyticAt_const
  refine Caras.aproxima (fun i : Sitio s => M i.1 i.2) hm P.t g
    (by positivity) hs.1 P.hk P.hc P.escala hd (by omega) j
    (fun i hi => P.sitio i (ht hi)) hdg ?_ hs.2 ?_
  · intro x hx
    have h₁ := P.norma P.S (by simp) x hx
    have h₃ := P.norma P.G (by simp) x hx
    have h₄ := P.norma P.G (by simp) 0 (mem_ball_self (mul_pos P.hc hpos))
    unfold g
    refine (norm_sub_le _ _).trans ?_
    linarith only [h₁,h₃,h₄,norm_add_le (P.S x) (P.G x), mul_nonneg hb hpos.le]
  intro U hu
  have hh := DosGrupos.restringe he hu
  have hjU := (show (U.card:ℝ) ≤ T.card from Nat.cast_le.mpr (card_le_card hu)).trans_lt hj
  have hε : B*Real.exp (-(s/d)) ≤ 1/2 := by
    linarith only [hs.2,mul_nonneg hb (Real.exp_pos (-(s/d))).le]
  obtain ⟨δ,hδ,heq⟩ := Cociente.inclusion hh (Nat.cast_pos.mp hpos) hε
    P.base (P.menorFisico U (hu.trans ht) hh hjU)
  refine ⟨δ,by rw [mul_assoc 4 B]; exact hδ,?_⟩
  rw [normal,heq,mul_right_comm _ (1+δ),mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  dsimp only [g,Complex.sub_re,Complex.add_re]
  ring_nf

theorem factorial {κ : Type} {T : Finset κ} (ht : 3 ≤ T.card)
    (hc : 8*(T.card:ℝ) ≤ s) (hL : Borrado.radio 4 ≤ L) :
    |diferenciaActiva (ajuste s) T| ≤ 4 * (T.card.factorial:ℝ) * (L/s)^(T.card-1) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  let V := T.erase x
  have hn : x ∉ V := by simp [V]
  have he : insert x V = T := insert_erase hx
  have hcard : V.card + 1 = T.card := (card_insert_of_not_mem hn).symm.trans (congrArg card he)
  have hcn : 8*T.card ≤ s := by exact_mod_cast hc
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs : 2 ≤ (s:ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hcv : 8*(V.card:ℝ) ≤ s := by exact_mod_cast (show 8*V.card ≤ s by omega)
  have ha : 0 < Borrado.radio 4 := by unfold Borrado.radio; positivity
  unfold ajuste
  rw [← he,Peldano.baja hn (by omega),he]
  refine (Factorial.paso hs hcv (by omega)).trans ?_
  rw [show T.card-1 = V.card by omega]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.factorial_le (show V.card ≤ T.card by omega))) (by norm_num))
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hL hp.le) _)
    (by positivity) (by positivity)

def parte (B d : ℝ) := max 3 (2*(2*(4*B))*Borrado.radio d)
def amplitud (B d : ℝ) := parte B d + 4
def cargo (K B d : ℝ) := Polimeros.escala K 1 * Real.exp (amplitud B d + 1)

/-- El mismo corte controla el disco y el presupuesto de enlaces. -/
theorem trabajo (eq : Escala.Equilibrio A C σ M u v) (hy : Symmetric D)
    (hc : HayCarta A M ζ B d) (hs : apta B d s) (hb : 0 ≤ B) (hd : 0 < d)
    (hl : d ≤ L) (hr : Borrado.radio d ≤ L) (hl4 : 4 ≤ L) (hr4 : Borrado.radio 4 ≤ L) (hz : 2*L*ζ ≤ 1) (hp : 0 < ζ) :
    Hoja.Trabajo A D M K L C ζ (cargo K B d) (2*L) := by
  intro α h l
  have hcut : 2*d*ζ ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right hl hp.le,hz]
  have ha : 3 ≤ parte B d := le_max_left _ _
  have hn : Logaritmos.Menores A (normal M) ζ (parte B d) L :=
    Hoja.desdeTaylor l.tam (by positivity : 0 ≤ 2*(4*B)) hd hr (le_max_right _ _)
      (fun _ ht he hj hj' => aprox eq hc hs hb hd hcut ht he hj hj')
  refine Or.inr ⟨amplitud B d,by unfold amplitud; linarith,hz,rfl,rfl,?_,Enlaces.fisica h hy l eq hz⟩
  intro T ht he hj hj'
  have hsm : 2*L*T.card < (s:ℝ) := by
    refine (mul_lt_mul_of_pos_left hj (by have := l.pos; positivity : 0 < 2*L)).trans_le ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left l.tam.le hz
  have h8 : 8*(T.card:ℝ) ≤ s := by
    linarith only [hsm,mul_le_mul_of_nonneg_right hl4 (Nat.cast_nonneg T.card : (0:ℝ) ≤ T.card)]
  have hh : diferenciaActiva (fun U => Real.log (pIncluye M U)) T =
      diferenciaActiva (fun U => Real.log (normal M U)) T + diferenciaActiva (ajuste s) T := by
    unfold diferenciaActiva
    rw [← sum_add_distrib]
    refine sum_congr rfl fun U hu => ?_
    have hu' := mem_powerset.mp hu
    have hl' : L*U.card < (s:ℝ) := by
      have hv := mul_le_mul_of_nonneg_left (show (U.card:ℝ) ≤ T.card from
        Nat.cast_le.mpr (card_le_card hu')) l.pos.le
      linarith only [hv,hsm,l.tam]
    have hv := Relativa.enMascara l (DosGrupos.restringe he hu') hl' (hu'.trans ht) eq
    change (-1:ℝ)^(T.card-U.card) * Real.log (pIncluye M U) =
      (-1:ℝ)^(T.card-U.card) * Real.log (pIncluye M U * Real.exp (-ajuste s U)) +
      (-1:ℝ)^(T.card-U.card) * ajuste s U
    rw [Real.log_mul hv.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh]
  refine (abs_add_le _ _).trans ((add_le_add (hn T ht he hj hj') (factorial hj' h8 hr4)).trans_eq ?_)
  unfold amplitud
  ring

end
end ReinasRetorno.Menores

namespace ReinasRetorno.Hoja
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
    Menores.HayCarta A M ζ B₁ d₁ ∧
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

theorem reduce (h : B6) : ReinasTerna.Hoja.B6 := by
  intro C σ K B hC hσ hK hB
  obtain ⟨L,ζ,B₁,d₁,u,hL,hζ,hb₁,hd₁,hL₁,hr₁,hL₄,hr₄,hz₁,hu,ha⟩ := h C σ K B hC hσ hK hB
  have hpos : 0 < L := hB.trans_le hL
  have ht : 0 < Menores.cargo K B₁ d₁ := by
    unfold Menores.cargo Polimeros.escala
    positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Menores.umbral B₁ hd₁)
  refine ⟨L,ζ,Menores.cargo K B₁ d₁,2*L,u,hL,hζ,ht,by positivity,hu,?_⟩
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
  have hy : Symmetric (Precios.original R' G) :=
    Precios.simetria (fun i => (R' i).val) (fun j => (G j).val)
  exact ⟨Menores.trabajo he hy hpu (hN _ hle) hb₁ hd₁ hL₁ hr₁ hL₄ hr₄ hz₁ hζ,hrest⟩

end
end ReinasRetorno.Hoja
