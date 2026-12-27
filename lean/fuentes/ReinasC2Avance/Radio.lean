import ReinasC2Avance.Cortos

/-! Una cota analítica para todos los radios, antes de elegir las
constantes de carga. La serie completa sólo se evalúa en el tramo corto. -/
namespace ReinasC2Avance.Radio
open Finset Filter Topology ReinasCierreDos ReinasUnion ReinasExtraccion
open ReinasNexos ReinasRecorte ReinasC2Paso ReinasEmpareja
open ReinasC2Paso.Aplicacion
open ReinasUnion.Norma (precio)
open ReinasUnion.Actividad (choque)
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open ReinasC2Avance.Escala (Datos grado tasa Apto)
open ReinasC2Avance.Largos (h)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 4000
variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
  {M : Fin s → Fin s → ℝ} {d : ℕ} {κ a γ C α c₀ r B : ℝ} {R : Datos}
  {x : Campo.Vector s} {P f : Campo.Escalar s}

def datos (K D₁ : ℝ) : Datos := ⟨|K|,D₁,0,abs_nonneg _⟩

def FisicaSerie (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (d : ℕ) (D₁ : ℝ) (a r₀ : ℝ) (x : Campo.Vector s)
    (P f : Campo.Escalar s) : Prop :=
  ∃ (b : (l : ℕ) → (Fin l → Sitio s) → Campo.Escalar s) (w : ℕ → ℝ),
    let E := Campo.evalua x
    let W := Fisica.actividad D M E
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r₀*s → Cola.Mayor A Prod.fst d b w ρ
      (Real.exp (D₁*ρ^2/s))) ∧
    ∀ H ∈ Centrado.familias (choque D) (piezas D A), ejesLibres (unionDe H) → h H ≤ a*s →
    ∀ Y ⊆ A, Tendsto (fun n => Media.polinomio (choque D) W (piezas D A)
      Campo.t n b H Y) atTop
        (𝓝 (Real.exp (f (unionDe H)) * Real.exp (-(P Y + ∑ U ∈ H, E U Y))))


theorem serie {r₀ K D₁ : ℝ} (hs : 0 < s) (hr : 0 < r₀)
    (ha : 0 < a) (har : 4*a ≤ r₀) (hk : 0 < κ) (hk' : κ ≤ r₀^2)
    (ht : D₁ * (4*a)^2 ≤ tasa κ)
    (hf : FisicaSerie D A M d D₁ a r₀ x P f) :
    Cortos.serie D A M d (datos K D₁) κ a (4*a) x P f := by
  obtain ⟨b,w,hw,hf⟩ := hf
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  refine ⟨b,w,?_,?_,hf⟩
  · intro l hl
    have hl' : (l:ℝ) ≤ κ*s := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans
      (Nat.floor_le (by positivity : 0 ≤ κ*(s:ℝ)))
    have hh : Real.sqrt ((s:ℝ)*l) ≤ r₀*s := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      calc
        _ ≤ (s:ℝ)*(r₀^2*s) := mul_le_mul_of_nonneg_left (hl'.trans
          (mul_le_mul_of_nonneg_right hk' hp.le)) hp.le
        _ = _ := by ring
    have h := hw _ (Real.sqrt_nonneg _) hh
    rw [Real.sq_sqrt (by positivity), show D₁*((s:ℝ)*l)/s = D₁*l by rw [div_eq_iff hp.ne']; ring] at h
    simpa only [datos,neg_zero,Real.exp_zero,one_mul] using h
  · have h := hw (4*a*s) (by positivity) (mul_le_mul_of_nonneg_right har hp.le)
    refine ⟨h.1,fun n => (h.2 n).trans (Real.exp_le_exp.mpr ?_)⟩
    rw [div_le_iff₀ hp]
    convert mul_le_mul_of_nonneg_right ht (sq_nonneg (s:ℝ)) using 1 <;> ring


theorem acorta {a₀ r₀ : ℝ} (D₁ : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hk : 0 < κ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ a₀ ∧ 4*t ≤ r₀ ∧ D₁*(4*t)^2 ≤ tasa κ := by
  have ht := ReinasC2Avance.Escala.tasaPos hk
  let t := min a₀ (min (r₀/4) (min (1/4) (tasa κ/(4*(|D₁|+1)))))
  have h : 0 < t := by unfold t; positivity
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_refl t :
    t ≤ min a₀ (min (r₀/4) (min (1/4) (tasa κ/(4*(|D₁|+1))))))
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  have h₇ := (le_div_iff₀ (by positivity : 0 < 4*(|D₁|+1))).mp h₆
  refine ⟨t,h,h₁,by linarith only [h₃],?_⟩
  calc
    _ ≤ |D₁| * (4*t)^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |D₁| * (4*t) := mul_le_mul_of_nonneg_left
      (by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) (by linarith only [h₅])) (abs_nonneg _)
    _ ≤ _ := by linarith only [h₇,h]

theorem cortaSerie {a₀ D₁ : ℝ} (ha : a ≤ a₀)
    (hf : FisicaSerie D A M d D₁ a₀ r x P f) :
    FisicaSerie D A M d D₁ a r x P f := by
  obtain ⟨b,w,hb,hH⟩ := hf
  exact ⟨b,w,hb,fun H hu he hh => hH H hu he
    (hh.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg s)))⟩

theorem cortaGamma {a₀ : ℝ} (ha : a ≤ a₀)
    (hf : Cortos.Gamma A M a₀ γ f) : Cortos.Gamma A M a γ f :=
  fun U hu he hh => hf U hu he (hh.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg s)))

end
end ReinasC2Avance.Radio
namespace ReinasC2Avance.Llegada
open ReinasC2Paso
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

def Local (C σ θ B α K D₁ a γ r₀ : ℝ) (J : ℕ) {n : ℕ}
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := largo n J θ
    ∃ (L : Campo.Vector (n-t) → Campo.Escalar (n-t))
      (g : Campo.Vector (n-t) → Campo.Vector (n-t)),
      let f : Campo.Escalar (n-t) := fun U => L (fun i _ => Campo.t U i) ∅
      let q := Aplicacion.masa (n-t) (α*C)
      Cortos.Gamma A M a γ f ∧
      Campo.Regular A d q (|K| / ((n-t:ℕ):ℝ)) L g ∧
      ∀ x : Campo.Vector (n-t), Punto.Bola A Prod.fst d x →
      Campo.volumen A d (Campo.gas D A M x) ≤ 2*q →
      Punto.fijoEn A (fun ξ => g (Campo.gas D A M ξ)) x →
      let E := Campo.evalua x
      let p := Campo.prima L x (Campo.gas D A M x)
      Radio.FisicaSerie D A M d D₁ a r₀ x p f ∧
      |V - ReinasEmpareja.Llegada.origen u v M -
        (p A + Real.log (piezasZ D A (Fisica.actividad D M E) A) +
         Real.log (1+extremo A (Fisica.error M E p D A) d))| ≤ B*pesoOrden n J θ

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ K D₁ r₀ : ℝ, 0 < r₀ ∧
    ∃ a γ α₀ : ℝ, 0 < a ∧ 0 < γ ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Local C σ θ B α K D₁ a γ r₀ J π (parada b n) z (P J m b ρ π (parada b n) z)




theorem entrada (hp : Pendiente) : ReinasC2Paso.Empalme.Pendiente := by
  intro C σ hC hσ
  obtain ⟨c₀,hc,ht⟩ := Largos.uniforme C hC hσ
  obtain ⟨K,D₁,r₀,hr,a₀,γ,α₀,ha₀,hγ,hα₀,hY⟩ := hp C σ hC hσ
  obtain ⟨δ,hδ,hf⟩ := ReinasC2Avance.Escala.elige C (Radio.datos K D₁)
  let κ := min δ (r₀^2)
  have hk : 0 < κ := lt_min hδ (by positivity)
  have k₁ : κ ≤ δ := min_le_left _ _
  have k₂ : κ ≤ r₀^2 := min_le_right _ _
  obtain ⟨a,ha,hle,har,hg⟩ := Radio.acorta D₁ ha₀ hr hk
  obtain ⟨t,pt,he⟩ := hf κ hk k₁ a γ (c₀+2) ha hγ
  refine ⟨c₀+2,min t α₀,lt_min pt hα₀,?_⟩
  intro α pα hα b hb hb'
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp hα
  have hinf := ReinasTransferencias.Llegada.tamano hb hb'
  obtain ⟨θ,hθ,hj⟩ := hY α pα t₂ b hb hb'
  refine ⟨θ,hθ,?_⟩
  intro J hJ
  obtain ⟨r,pr,hρ⟩ := hj J hJ
  refine ⟨r,pr,?_⟩
  intro ρ hρ₁ hρ₂ hρ₃
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₁ hρ₂ hρ₃
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨B,hB,?_⟩
  filter_upwards [hn, hinf.eventually ht, hinf.eventually (he α pα t₁)] with n hy hU hs
  intro hpos π z hz hv hco R G hRG M u v hM
  obtain ⟨L,g,hPhysical,hreg,hL⟩ := hy hpos π z hz hv hco R G hRG M u v hM
  refine ⟨L,g,|K| / ((n-parada b n:ℕ):ℝ),by positivity,hs.campo,hs.contra,hreg,?_⟩
  intro x hx hμ hfix
  obtain ⟨hser,hV⟩ := hL x hx hμ hfix
  refine ⟨?_,hV⟩
  have hP := Campo.primera hreg hs.campo x _ hx hμ
  exact Cortos.porTramos hc (le_refl (4*a)) ha pα hC hs (hU hM) (Radio.cortaGamma hle hPhysical) hx hμ hP
    (Radio.serie (K:=K) hs.pos hr ha har hk k₂ hg (Radio.cortaSerie hle hser))

theorem transferencia (hp : Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasC2Paso.Empalme.transferencia (entrada hp)

end
end ReinasC2Avance.Llegada


