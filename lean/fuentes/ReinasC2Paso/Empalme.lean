import ReinasC2Paso.Aplicacion
import ReinasC2Paso.Tramos

/-! La llegada desde la carta física. Precios de los coeficientes y
cola sólo en uniones axiales. No se supone dado el punto fijo. -/
namespace ReinasC2Paso.Aplicacion
open Finset ReinasCierreDos ReinasUnion ReinasExtraccion ReinasNexos ReinasRecorte
open ReinasUnion.Norma (precio)
open ReinasUnion.Actividad (choque Admite piezasZ)
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open Punto (Bola fijoEn)
open Campo (Escalar t gas volumen prima)
open ReinasEmpareja
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000
variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
  {M : Fin s → Fin s → ℝ} {ε u : ℝ} {d : ℕ}

def PorTramos (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (d : ℕ) (ε u : ℝ) (x : Campo.Vector s) (P : Escalar s) : Prop :=
  ∃ (p : ℕ) (b : (l : ℕ) → (Fin l → Sitio s) → Escalar s) (w : ℕ → ℝ) (C c : ℝ),
    let E := Campo.evalua x
    let W := Fisica.actividad D M E
    4*Real.exp (C+c+1)^2*(exponente s ε+p) ≤ s ∧
    36*Real.exp (C+c+1)^2*(exponente s ε+1) ≤ s ∧
    (∀ l ∈ Icc 2 p, Cola.Mayor A Prod.fst d b w
      (Real.exp (-c) * Real.sqrt ((s:ℝ)*l)) (Real.exp (C*l))) ∧
    ∀ H ∈ Centrado.familias (choque D) (piezas D A), ejesLibres (unionDe H) →
      Tramos.Condicion A Prod.fst d (choque D) W (piezas D A) t H p b w
        (Fisica.correccion M E P H) (cola s ε u + ∑ i ∈ H, u*i.card)

theorem porTramos (hs : 0 < s) (he : 0 ≤ ε) {x : Campo.Vector s} {P : Escalar s}
    (h : PorTramos D A M d ε u x P) : Serie D A M d ε u x P := by
  obtain ⟨p,b,w,C,c,hp,h1,ha,ht⟩ := h
  have hm : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hB : 0 ≤ exponente s ε := by unfold exponente masa Paso.gasto; positivity
  have hw := Cola.coeficientes p hm.le (c:=c) ha
  refine ⟨p,b,w,C+c,hp,h1,hw,?_⟩
  intro H hH hh
  exact Tramos.precioResto p hm hB hp hw (ht H hH hh)

end
end ReinasC2Paso.Aplicacion


/-! De las hipótesis locales sobre L, su gradiente y la serie al enunciado B6. -/
namespace ReinasC2Paso.Empalme
open ReinasCierreDos
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRealiza.Empalme (largo)
open ReinasRealiza.Puente (extremo)
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

def Local (C σ θ B u₀ α : ℝ) (J : ℕ) {n : ℕ}
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := largo n J θ
    ∃ (L : Campo.Vector (n-t) → Campo.Escalar (n-t))
      (g : Campo.Vector (n-t) → Campo.Vector (n-t)) (K : ℝ),
      let q := Aplicacion.masa (n-t) (α*C)
      0 ≤ K ∧ K*(1+2*q) ≤ 1 ∧ K*Campo.pendiente q ≤ 1/2 ∧
      Campo.Regular A d q K L g ∧
      ∀ x : Campo.Vector (n-t), Punto.Bola A Prod.fst d x →
      Campo.volumen A d (Campo.gas D A M x) ≤ 2*q →
      Punto.fijoEn A (fun ξ => g (Campo.gas D A M ξ)) x →
      let E := Campo.evalua x
      let p := Campo.prima L x (Campo.gas D A M x)
      Aplicacion.PorTramos D A M d (α*C) u₀ x p ∧
      |V - ReinasEmpareja.Llegada.origen u v M -
        (p A + Real.log (piezasZ D A (Fisica.actividad D M E) A) +
         Real.log (1+extremo A (Fisica.error M E p D A) d))| ≤ B*pesoOrden n J θ

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ u₀ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Local C σ θ B u₀ α J π (parada b n) z (P J m b ρ π (parada b n) z)




theorem lineal {ε B : ℝ} (hB : 0 ≤ B) (s n : ℕ) (hs : s ≤ n)
    (hr : 4*Arbol.escala (4+1)^2*(2+2*ε)*ε ≤ 1/2) :
    4*Aplicacion.masa s ε ≤ (B+1)*(n:ℝ) := by
  have h : 16 * Arbol.escala (4+1)^2 * ε ≤ 1 := by
    calc
      _ = 2*(4*Arbol.escala (4+1)^2*(2+2*ε)*ε) -
          16*(Arbol.escala (4+1)*ε)^2 := by ring
      _ ≤ 2*(4*Arbol.escala (4+1)^2*(2+2*ε)*ε) := sub_le_self _ (by positivity)
      _ ≤ 2*((1:ℝ)/2) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = 1 := by norm_num
  calc
    _ = 16 * Arbol.escala (4+1)^2 * ε * (s:ℝ) := by
      unfold Aplicacion.masa Paso.gasto
      ring
    _ ≤ 1 * (s:ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (B+1)*(n:ℝ) := mul_le_mul (by linarith) (by exact_mod_cast hs) (by positivity) (by positivity)

theorem anterior (h : Pendiente) : ReinasUnion.Empalme.Pendiente := by
  intro C σ hC hσ
  obtain ⟨u₀,α₀,hα₀,hr⟩ := h C σ hC hσ
  obtain ⟨c,hc,hu⟩ := Arbol.umbralCosto (4+1) hC (β:=1/2) (by norm_num)
  obtain ⟨c',hc',hu'⟩ := Arbol.umbralCosto (1+1) hC (β:=1/2) (by norm_num)
  obtain ⟨c₃,hc₃,hu₃⟩ := Arbol.umbralCosto (1+u₀) hC (β:=1/2) (by norm_num)
  refine ⟨1,min α₀ (min c (min c' c₃)),lt_min hα₀ (lt_min hc (lt_min hc' hc₃)),?_⟩
  intro α hα ha b hb hb'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  obtain ⟨h₃,h₄⟩ := hu α hα.le (le_min_iff.mp h₂).1
  obtain ⟨h₅,h₆⟩ := hu' α hα.le (le_min_iff.mp (le_min_iff.mp h₂).2).1
  obtain ⟨h₇,_⟩ := hu₃ α hα.le (le_min_iff.mp (le_min_iff.mp h₂).2).2
  obtain ⟨θ,hθ,hj⟩ := hr α hα h₁ b hb hb'
  refine ⟨θ,hθ,?_⟩
  intro J hJ
  obtain ⟨r,hr,hρ⟩ := hj J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ₁ hρ₂ hρ₃
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₁ hρ₂ hρ₃
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [hn] with n h'
  intro hpos π z hz hv hco R G hRG M u v he
  obtain ⟨L,g,K,hK,h1,h2,hreg,hL⟩ := h' hpos π z hz hv hco R G hRG M u v he
  have hd : Symmetric (Precios.original R G) :=
    Precios.simetria (fun i => (R i).val) (fun j => (G j).val)
  have hh := fun i j => (he.1.entrada i j).1
  have hε := mul_nonneg hα.le (zero_le_one.trans hC)
  have hca := Arbol.fisica hα.le hco hRG he h₃
  have hcb := Arbol.fisica hα.le hco hRG he h₅
  have hcc := Arbol.fisica hα.le hco hRG he h₇
  have hB' : 0 ≤ Aplicacion.masa (n-parada b n) (α*C) := by
    unfold Aplicacion.masa Paso.gasto
    positivity
  obtain ⟨x,hx,hμ,hf,_,hP⟩ := Campo.existe hd hh hca h₄
    (le_refl (Aplicacion.masa _ _)) hB' hK h1 h2 hreg
  obtain ⟨hser,hV⟩ := hL x hx hμ hf
  obtain ⟨hw,hF,he'⟩ := Aplicacion.suma he.1.tam hd hh hε ⟨hcc,hca,h₄,hcb,h₆⟩ hx
    (Aplicacion.porTramos he.1.tam hε hser)
  have hpay := lineal hB _ n (Nat.sub_le n (parada b n)) h₄
  have hpo : 0 ≤ pesoOrden n J θ := by unfold ReinasInserta.pesoOrden; positivity
  exact ⟨_,_,_,hw,hF,hP.trans hpay,he',
    hV.trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+1) hpo)⟩

theorem transferencia (h : Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasUnion.Empalme.transferencia (anterior h)

end
end ReinasC2Paso.Empalme





