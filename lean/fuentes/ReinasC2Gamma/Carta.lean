import ReinasC2Gamma.Coste
import ReinasC2Gamma.Menor

/-! De la comparación holomorfa ya disponible al pago corto. Se retienen
los campos de la máscara para construir después el desarrollo inclinado. -/
namespace ReinasC2Gamma.Carta
open Finset Filter Metric ReinasExtraccion ReinasRecorte ReinasRetorno
open ReinasFisica ReinasFisica.Coordenadas
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {s : ℕ} {A : Finset (Sit s)} {M : Fin s → Fin s → ℝ}
  {u v : Fin s → ℝ} {C σ ζ B d a γ : ℝ}

structure Datos (A : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (ζ B d : ℝ) where
  iz : Campo s
  de : Campo s
  H : E s → ℂ
  W : E s → ℂ
  c : ℝ
  δ : ℝ
  L : ℝ
  pos : 0 < c
  uno : c ≤ 1
  radio : ζ ≤ c
  campo : 4*δ ≤ B
  techo : L+1 ≤ B
  escala : Fisico.Equilibrado M iz de c δ
  carta : Gamma.Carta H W (c*s) L
  compara : Vivos.Compara M iz de H A ζ L B d

def valor (P : Datos A M ζ B d) (U : Finset (Sit s)) : ℝ :=
  (S P.iz P.de (borra U) + Gamma.campo P.H P.W (borra U) -
    Gamma.campo P.H P.W 0).re + Menores.ajuste s U

theorem existe (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hp : ReinasFisica.Enlace.Fisica A M C σ ζ B d) : Nonempty (Datos A M ζ B d) := by
  obtain ⟨c,δ,L,α,b,R,N,β,hr,hζ,hζ',_,hb,hL,plan,hh⟩ := hp
  have hm := Fisico.deClase he hσ
  obtain ⟨p,f,hf⟩ := Fisico.construccion hm hr
  obtain ⟨H,W,hg,h0,hU⟩ := hh p f hf
  have hs := he.1.tam
  have hc := hr.c0
  refine ⟨⟨p,f,H,W,c,δ,L,hc,hr.c1,hζ,hb,hL,hf,hg,?_,?_⟩⟩
  · have hu : ReinasDiscos.Ancla.Clase M (2*C) (1-(1-σ)/2) := by
      refine ⟨hs,by linarith [he.1.uno],fun i j => ⟨(he.1.entrada i j).1,?_⟩,he.1.operador.trans (by linarith)⟩
      linarith [(he.1.entrada i j).2,he.1.uno]
    exact ReinasFisica.Enlace.aplica (k:=s) plan hg (mem_ball_self (by positivity))
      (by omega) le_rfl hu h0
  intro U hu hu' hh'
  have hc' := hh'.trans_le (mul_le_mul_of_nonneg_right hζ' (Nat.cast_nonneg _))
  have hcard : 2 * U.card < s := by exact_mod_cast (show 2 * (U.card:ℝ) < s by linarith)
  exact ReinasFisica.Enlace.aplica (k:=s-(U.image Prod.fst).card) plan hg
    (Vivos.corto hr.c1 hζ hh').2 (by rw [vivos hu']; omega) (Nat.sub_le _ _)
    (Brecha.escala hm hr hf hu' (hh'.trans_le (mul_le_mul_of_nonneg_right hζ
      (Nat.cast_nonneg _)))) (hU U hu hu' hh')

theorem vacia (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (P : Datos A M ζ B d) : valor P ∅ = 0 := by
  have h := Coste.origen (Fisico.deClase he hσ) P.escala P.pos
  simp [valor,borra,h,Menores.ajuste,Cociente.razon,
    show (s.factorial:ℝ) ≠ 0 by positivity]

def corto (ζ C : ℝ) := min (ζ/2) (1/(8*C))

theorem aplica (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hz : 0 < ζ) (hs : Ventana.lista B d ζ s) (P : Datos A M ζ B d) :
    ReinasC2Avance.Cortos.Gamma A M (corto ζ C) (1/(2*d)) (valor P) := by
  intro U hu hU hh
  have hm := Fisico.deClase he hσ
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hm.pos
  have hc := hm.capacidad
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hζ : (U.card:ℝ) < ζ*s :=
    hh.trans_lt (mul_lt_mul_of_pos_right ((min_le_left (ζ/2) (1/(8*C))).trans_lt
      (by linarith only [hz])) hp)
  have ht := hζ.trans_le (mul_le_mul_of_nonneg_right P.radio hp.le)
  have hu' : 8*C*(U.card:ℝ) ≤ s := by
    have h := hh.trans (mul_le_mul_of_nonneg_right (min_le_right (ζ/2) (1/(8*C))) hp.le)
    rw [div_mul_eq_mul_div,one_mul] at h
    exact (le_div_iff₀' (by positivity : 0 < 8*C)).mp h
  have ht' : 8*U.card ≤ s := by
    exact_mod_cast (show 8*(U.card:ℝ) ≤ s by
      nlinarith only [hu',mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) U.card)])
  constructor
  · have h₁ := Coste.potencial hm P.escala hU ht hu'
    have h₂ := Coste.factorial (U:=U) hm.pos ht'
    have h₃ := Ventana.regular P.carta P.techo
      (hs.2.2.trans (mul_le_mul_of_nonneg_right P.radio hp.le)) ht
    unfold valor
    rw [Complex.sub_re,Complex.add_re]
    linarith only [h₁,h₂,h₃]
  obtain ⟨e,he',hval⟩ := Menor.fisica hm.pos (fun i j => (hm.entrada i j).1) P.pos
    P.uno P.radio P.carta P.compara hs.1 hu hU hζ
  exact ⟨e,hval,he'.trans hs.2.1⟩

/-- El corte, el radio y las tasas no dependen del tamaño ni de los sitios
elegidos. La conclusión incluye todas las prescripciones en una misma carta. -/
theorem uniforme (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ ζ B d a γ : ℝ, 0 < ζ ∧ 0 < B ∧ 0 < d ∧ 0 < a ∧ 0 < γ ∧
      ∀ᶠ s : ℕ in atTop, ∀ {A : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      Nonempty (Datos A M ζ B d) ∧
        ∀ P : Datos A M ζ B d, ReinasC2Avance.Cortos.Gamma A M a γ (valor P) := by
  obtain ⟨ζ,B,d,hz,hb,hd,h⟩ := ReinasContraccion.Junta.gamma hC hσ
  have hc := zero_lt_one.trans_le hC
  refine ⟨ζ,B,d,corto ζ C,1/(2*d),hz,hb,hd,by unfold corto; positivity,by positivity,?_⟩
  filter_upwards [h,Ventana.umbral hb.le hd hz] with s hs ht
  intro A M u v he
  exact ⟨existe he hσ (hs A M u v ζ le_rfl he).1,aplica he hσ hz ht⟩

theorem fisica (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ a γ : ℝ, 0 < a ∧ 0 < γ ∧ ∀ᶠ s : ℕ in atTop,
      ∀ {A : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∃ f, ReinasC2Avance.Cortos.Gamma A M a γ f := by
  obtain ⟨ζ,B,d,a,γ,_,_,_,ha,hg,h⟩ := uniforme hC hσ
  refine ⟨a,γ,ha,hg,?_⟩
  filter_upwards [h] with s hs
  intro A M u v he
  obtain ⟨⟨P⟩,hp⟩ := hs he
  exact ⟨valor P,hp P⟩

end
end ReinasC2Gamma.Carta

namespace ReinasC2Gamma.Puente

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

def Local (C σ θ B α K D₁ a r₀ ζ χ δ : ℝ) (J : ℕ) {n : ℕ}
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := largo n J θ
    ∀ P : ReinasC2Gamma.Carta.Datos A M ζ χ δ,
    ∃ (L : Campo.Vector (n-t) → Campo.Escalar (n-t))
      (g : Campo.Vector (n-t) → Campo.Vector (n-t)),
      let f : Campo.Escalar (n-t) := fun U => L (fun i _ => Campo.t U i) ∅
      let q := Aplicacion.masa (n-t) (α*C)
      (∀ U ⊆ A, ejesLibres U → (U.card:ℝ) ≤ a*((n-t:ℕ):ℝ) → f U = Carta.valor P U) ∧
      Campo.Regular A d q (|K| / ((n-t:ℕ):ℝ)) L g ∧
      ∀ x : Campo.Vector (n-t), Punto.Bola A Prod.fst d x →
      Campo.volumen A d (Campo.gas D A M x) ≤ 2*q →
      Punto.fijoEn A (fun ξ => g (Campo.gas D A M ξ)) x →
      let E := Campo.evalua x
      let p := Campo.prima L x (Campo.gas D A M x)
      ReinasC2Avance.Radio.FisicaSerie D A M d D₁ a r₀ x p f ∧
      |V - ReinasEmpareja.Llegada.origen u v M -
        (p A + Real.log (piezasZ D A (Fisica.actividad D M E) A) +
         Real.log (1+extremo A (Fisica.error M E p D A) d))| ≤ B*pesoOrden n J θ

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 →
    ∀ ζ χ δ : ℝ, 0 < ζ → 0 < χ → 0 < δ → ∃ K D₁ r₀ : ℝ, 0 < r₀ ∧
    ∃ a α₀ : ℝ, 0 < a ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Local C σ θ B α K D₁ a r₀ ζ χ δ J π (parada b n) z (P J m b ρ π (parada b n) z)

/-- La extensión diferencial se comprueba en una ventana reducida.
No se exige una comparación del permanente para producirla. -/
theorem transfiere (hp : Pendiente) : ReinasC2Avance.Llegada.Pendiente := by
  intro C σ hC hσ
  obtain ⟨ζ,χ,δ,a₁,γ,hζ,hχ,hδ,ha₁,hγ,hy⟩ := Carta.uniforme hC hσ
  obtain ⟨K,D₁,r₀,hr,a₀,α₀,ha₀,hα₀,hY⟩ := hp C σ hC hσ ζ χ δ hζ hχ hδ
  let a := min a₀ a₁
  have ha : 0 < a := lt_min ha₀ ha₁
  have hl : a ≤ a₀ := min_le_left _ _
  have hh : a ≤ a₁ := min_le_right _ _
  refine ⟨K,D₁,r₀,hr,a,γ,α₀,ha,hγ,hα₀,?_⟩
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
  filter_upwards [hn,hinf.eventually hy] with n hloc hall
  intro hpos π z hz hv hco R G hRG M u v hM
  obtain ⟨⟨P⟩,hALL⟩ := hall hM
  obtain ⟨L,g,hval,hreg,hL⟩ := hloc hpos π z hz hv hco R G hRG M u v hM P
  refine ⟨L,g,?_,hreg,?_⟩
  · intro U hu he hs
    rw [hval U hu he (hs.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)))]
    exact ReinasC2Avance.Radio.cortaGamma hh (hALL P) U hu he hs
  intro x hx hμ hfix
  obtain ⟨hser,hV⟩ := hL x hx hμ hfix
  exact ⟨ReinasC2Avance.Radio.cortaSerie hl hser,hV⟩

theorem b6 (hp : Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasC2Avance.Llegada.transferencia (transfiere hp)

end
end ReinasC2Gamma.Puente

