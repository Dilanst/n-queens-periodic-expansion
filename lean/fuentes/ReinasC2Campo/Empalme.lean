import ReinasC2Campo.Serie
import ReinasC2Campo.Elegida

/-! Se fija la elección de Newton. No se pide prolongar cartas arbitrarias.
La comparación corta procede de la carta elegida, mientras que las series
usan su levantamiento explícito en las caras. -/
namespace ReinasC2Campo.Empalme
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasC2Gamma.Carta (valor)
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Norma (precio)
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


variable {s : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {u v : Fin s → ℝ} {C σ ζ χ δ K B a : ℝ}

/-- Cotas de la segunda derivada y su identificación cara a cara, sin
la estimación lineal ni condición adicional de normalización. -/
def Derivadas (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) (d : ℕ) (q K : ℝ) : Prop :=
  ∃ H : Gradiente.Hess s,
  (∀ μ, Campo.volumen A d μ ≤ 2*q → ∀ i j, precio A Prod.fst d (H μ i j) ≤ K/s) ∧
  ∀ μ ν, Campo.volumen A d μ ≤ 2*q → Campo.volumen A d ν ≤ 2*q →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ Y ⊆ A,
    HasDerivAt (fun z => eleva P (Derivada.recta μ ν z) Y)
      (Campo.empareja (grad P (Derivada.recta μ ν t)) (ν-μ) Y) t ∧
    ∀ i, HasDerivAt (fun z => grad P (Derivada.recta μ ν z) i Y)
      (Campo.empareja (H (Derivada.recta μ ν t) i) (ν-μ) Y) t

theorem regular {P : ReinasC2Gamma.Carta.Datos A M ζ χ δ} {d : ℕ} {q : ℝ}
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hr : Ramificada P) (hz : 0 < ζ) (hb : 0 ≤ χ) (hq : 0 ≤ q)
    (hk : 0 < K) (hc : (2*χ+1)/ζ ≤ K) (hd : Derivadas P d q K) :
    Campo.Regular A d q (|K|/s) (eleva P) (grad P) := by
  rw [abs_of_pos hk]
  obtain ⟨H,hS,hR⟩ := hd
  refine Gradiente.regular (H:=H) ⟨fun Y _ => enCero P hr Y,?_,hS,hR⟩ (by positivity) hq
  intro i
  exact (precioGrad P he hσ hr hz hb d i).trans (div_le_div_of_nonneg_right hc (by positivity))

/-- La única serie requerida es la del logaritmo con el término
lineal retirado. La exponencial y la cota de todos los radios se deducen. -/
def Coeficientes (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (d : ℕ) (a K : ℝ) (μ : Campo.Vector s) : Prop :=
  ∃ w : Palabra.Coef (Sitio s) (Sitio s),
    Palabra.Acota A Prod.fst d w (Mayor.peso K s) ∧
    ∀ U ⊆ A, ejesLibres U → (U.card:ℝ) ≤ a*s →
    ∀ Y ⊆ A, HasSum (Palabra.eval (Inclinada.delta U μ Y) Y w)
      (Inclinada.logR (ReinasC2Gamma.Carta.valor P) (eleva P) (grad P) μ U Y)

theorem serie {P : ReinasC2Gamma.Carta.Datos A M ζ χ δ} {d : ℕ}
    {D : Sitio s → Sitio s → Prop} {x : Campo.Vector s}
    (hs : 0 < s) (hk : 0 < K) (ha : a ≤ 1/8)
    (hf : Punto.fijoEn A (fun z => grad P (Campo.gas D A M z)) x)
    (hc : Coeficientes P d a K (Campo.gas D A M x)) :
    ReinasC2Avance.Radio.FisicaSerie D A M d (2*K) a (1/(2*K)) x
      (Campo.prima (eleva P) x (Campo.gas D A M x))
      (fun U => eleva P (fun i _ => Campo.t U i) ∅) := by
  obtain ⟨w,hw,ht⟩ := hc
  apply Inclinada.aSerie hf
  refine ⟨w,Mayor.peso K s,hw,by simp [Mayor.peso],by simp [Mayor.peso],
    fun _ hr h => Mayor.suma hk (by positivity) hr h,?_⟩
  intro U hu he hl Y hy
  have ht' := hl.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  have hs' : 8*U.card ≤ s := by exact_mod_cast (show 8*(U.card:ℝ) ≤ s by linarith)
  simpa only [Inclinada.logR,restituye P U hs'] using ht U hu he hl Y hy

def Local (C σ θ B α K a ζ χ δ : ℝ) (hσ : σ < 1) (J : ℕ) {n : ℕ}
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ∀ he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v,
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := largo n J θ
    ∀ hp : ReinasFisica.Enlace.Fisica A M C σ ζ χ δ,
      let P := Elegida.rama he hσ hp
      let q := Aplicacion.masa (n-t) (α*C)
      Derivadas P d q K ∧
      ∀ x : Campo.Vector (n-t), Punto.Bola A Prod.fst d x →
      Campo.volumen A d (Campo.gas D A M x) ≤ 2*q →
      Punto.fijoEn A (fun ξ => grad P (Campo.gas D A M ξ)) x →
      let E := Campo.evalua x
      let p := Campo.prima (eleva P) x (Campo.gas D A M x)
      Coeficientes P d a K (Campo.gas D A M x) ∧
      |V - ReinasEmpareja.Llegada.origen u v M -
        (p A + Real.log (piezasZ D A (Fisica.actividad D M E) A) +
         Real.log (1+extremo A (Fisica.error M E p D A) d))| ≤ B*pesoOrden n J θ

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → ∀ hσ : σ < 1,
    ∀ ζ χ δ : ℝ, 0 < ζ → 0 < χ → 0 < δ → ∃ K : ℝ, 0 < K ∧ (2*χ+1)/ζ ≤ K ∧
    ∃ a α₀ : ℝ, 0 < a ∧ a ≤ 1/8 ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Local C σ θ B α K a ζ χ δ hσ J π (parada b n) z (P J m b ρ π (parada b n) z)


/-- La cota de gamma y el origen no forman parte de las premisas.
El mismo P se conserva hasta la comparación en la trayectoria. -/
theorem transfiere (hp : Pendiente) : ReinasC2Avance.Llegada.Pendiente := by
  intro C σ hC hσ
  obtain ⟨ζ,χ,δ,hζ,hχ,hδ,hy⟩ := ReinasContraccion.Junta.gamma hC hσ
  obtain ⟨K,hK,hc,a₀,α₀,ha₀,h8,hα₀,hY⟩ := hp C σ hC hσ ζ χ δ hζ hχ hδ
  have hC' := zero_lt_one.trans_le hC
  let a₁ := ReinasC2Gamma.Carta.corto ζ C
  have ha₁ : 0 < a₁ := by unfold a₁ ReinasC2Gamma.Carta.corto; positivity
  let a := min a₀ a₁
  have ha : 0 < a := lt_min ha₀ ha₁
  have hl : a ≤ a₀ := min_le_left _ _
  have hh : a ≤ a₁ := min_le_right _ _
  refine ⟨K,2*K,1/(2*K),by positivity,a,1/(2*δ),α₀,ha,by positivity,hα₀,?_⟩
  intro α pα hα b hb hb'
  have hinf := ReinasTransferencias.Llegada.tamano hb hb'
  obtain ⟨θ,hθ,hj⟩ := hY α pα hα b hb hb'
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
  filter_upwards [hn,hinf.eventually hy,
    hinf.eventually (ReinasC2Gamma.Ventana.umbral hχ.le hδ hζ)] with n hloc hall hv
  intro hpos π z hz hdes hco R G hRG M u v hM
  have he := (hall _ M u v ζ le_rfl hM).1
  let P := Elegida.rama hM hσ he
  have hr : Ramificada P := Elegida.ecuacion hM hσ he
  obtain ⟨hder,hL⟩ := hloc hpos π z hz hdes hco R G hRG M u v hM he
  have hq : 0 ≤ Aplicacion.masa (n-parada b n) (α*C) := by
    unfold Aplicacion.masa ReinasCierreDos.Paso.gasto
    positivity
  refine ⟨eleva P,grad P,?_,regular hM hσ hr hζ hχ.le hq hK hc hder,?_⟩
  · intro U hu hu' hs
    have ht := hs.trans (mul_le_mul_of_nonneg_right (hl.trans h8) (Nat.cast_nonneg _))
    have h8' : 8*U.card ≤ n-parada b n := by
      exact_mod_cast (show 8*(U.card:ℝ) ≤ ((n-parada b n:ℕ):ℝ) by linarith)
    simp only [restituye P U h8']
    exact ReinasC2Gamma.Carta.aplica hM hσ hζ hv P U hu hu'
      (hs.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)))
  intro x hx hμ hfix
  obtain ⟨hser,hV⟩ := hL x hx hμ hfix
  exact ⟨ReinasC2Avance.Radio.cortaSerie hl (serie hM.1.tam hK h8 hfix hser),hV⟩

theorem b6 (hp : Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasC2Avance.Llegada.transferencia (transfiere hp)

end
end ReinasC2Campo.Empalme

