import ReinasC2Comparacion.Activa
import ReinasC2Comparacion.Aislada
import ReinasC2Comparacion.Borde

/-! Acuerdo de llegada. Se toman todas las diferencias antes del valor
absoluto. Los fondos del último nivel no dependen del potencial. -/
namespace ReinasC2Comparacion.Acuerdo
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja
open ReinasEmpareja.Local (Sitio)
open ReinasInserta (diferenciaActiva invierteActiva)
open ReinasC2Soportes
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600


open ReinasC2Gamma
open ReinasRealiza.Puente (extremo)
open ReinasTasas (LlegaTres)
variable {s n t d : ℕ} {A : Finset (Sitio s)}
    {M : Fin s → Fin s → ℝ} {D : Sitio s → Sitio s → Prop}
    {C σ ζ χ δ : ℝ} {u v : Fin s → ℝ}

theorem pareja (hs : Symmetric D)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (p : Carta.Datos A M ζ χ δ) {i j : Sitio s} (hne : i ≠ j)
    (hd : D i j) (hl : ReinasExtraccion.ejesLibres {i,j}) :
    diferenciaActiva (Bloque.aprox M D (Carta.valor p)) {i,j} =
      Real.log (1 - M i.1 i.2 * M j.1 j.2 * Real.exp (Carta.valor p {i,j})) :=
  Aislada.par hs (Carta.vacia he hσ p) hne hd hl

theorem corta (F G : Finset (Sitio s) → ℝ) :
    Borde.bajo A (d+1) (fun V => F V - G V) =
      Borde.bajo A (d+1) F - ReinasRealiza.Puente.extremo A G d := by
  unfold Borde.bajo ReinasRealiza.Puente.extremo
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases hc : U.card ≤ d
  · simp only [Nat.lt_succ_iff,hc,if_true,diferenciaActiva,mul_sub,sum_sub_distrib]
  · simp only [Nat.lt_succ_iff,hc,if_false,sub_zero]

/-- Saldo de todas las caras de tamaño menor que k, y un solo nivel de
diferencias en fondos disjuntos. No se filtra la parte del predictor. -/
def saldo (u v : Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (p : Carta.Datos A M ζ χ δ) (k : ℕ) (H : Finset (Sitio s) → ℝ)
    (V : Finset (Sitio s) → Finset (Sitio s)) :=
  Borde.bajo A k (fun U => H U - Bloque.aprox M D (Carta.valor p) U) -
    Ancla.valor u v p + Borde.frente A k V H

theorem suma (hs : Symmetric D) (p : Carta.Datos A M ζ χ δ)
    (H : Finset (Sitio s) → ℝ) {V} (hv : Borde.Regla A (d+1) V) :
    saldo u v D p (d+1) H V = H A - Modelo.valor u v D p d := by
  rw [saldo,corta,Modelo.valor,Aislada.quitaFiltro hs]
  linarith only [hv.2 H]

theorem activa {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (h : numerados π t z R G) {M : Fin (n-t) → Fin (n-t) → ℝ}
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ)
    {V} (hv : Borde.Regla (Precios.mascara π t z R G) (d+1) V)
    (m : ℕ) (b ρ : ℝ) (u v : Fin (n-t) → ℝ) :
    saldo u v (Precios.original R G) p (d+1)
      (Activa.predictor n (n-t) (vivas π t z) R G) V =
      ReinasTasas.P 2 m b ρ π t z - Modelo.valor u v (Precios.original R G) p d := by
  rw [suma (D:=Precios.original R G) (Precios.simetria (fun i => (R i).val) (fun j => (G j).val)) p _ hv,Activa.fisico h m b ρ]

/-- La prueba de la cota puede elegir los fondos. La suma completa es la misma. -/
theorem independiente (hs : Symmetric D) (p : Carta.Datos A M ζ χ δ)
    (H : Finset (Sitio s) → ℝ) {V W} (hv : Borde.Regla A (d+1) V)
    (hw : Borde.Regla A (d+1) W) :
    saldo u v D p (d+1) H V = saldo u v D p (d+1) H W :=
  (suma hs p H hv).trans (suma hs p H hw).symm

/-- En una misma máscara física se permiten dos numeraciones, dos
equilibrios y dos cartas. Ninguna de estas elecciones altera el término
de orden tres de la comparación. -/
def Observa (C σ ζ χ δ : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (x : ℝ) : Prop :=
  ∃ R G : Fin (n-t) → Fin n, numerados π t z R G ∧
  ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v ∧
    ∃ p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ,
    ∃ V, Borde.Regla (Precios.mascara π t z R G) (5*Nat.clog 2 n+1) V ∧
      x = saldo u v (Precios.original R G) p (5*Nat.clog 2 n+1)
        (Activa.predictor n (n-t) (vivas π t z) R G) V

theorem estable (hC : 1 ≤ C) (hσ : σ < 1) (hz : 0 < ζ) (hx : 0 < χ) (hd : 0 < δ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
    Corto π (parada b n) z α →
    ∀ x y, Observa C σ ζ χ δ π (parada b n) z x →
      Observa C σ ζ χ δ π (parada b n) z y →
      |x - y| ≤ 4/(n:ℝ)^4 := by
  obtain ⟨a,ha,h⟩ := Corte.mascara hC hσ hz hx hd
  refine ⟨a,ha,?_⟩
  intro α hα hα' b hb hb'
  filter_upwards [h α hα hα' b hb hb',eventually_gt_atTop 0] with n h₀ hn
  intro π z hl hc x y h₁ h₂
  obtain ⟨R,G,hg,M,u,v,he,p,V,hV,rfl⟩ := h₁
  obtain ⟨R',G',hg',M',u',v',he',p',V',hV',rfl⟩ := h₂
  rw [activa hg p hV 0 b 0,activa hg' p' hV' 0 b 0]
  have h₁ := abs_le.mp (h₀ π z hl hc R G hg he p).2
  have h₂ := abs_le.mp (h₀ π z hl hc R' G' hg' he' p').2
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [show (4:ℝ)/(n:ℝ)^4 = 2*((2/(n:ℝ))*(1/(n:ℝ)^3)) by field_simp; ring]
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Reserva de orden tres para la frontera firmada. Sólo se pide
un control cuadrático tras la inclinación de radio dos. -/
theorem reserva (hn : 0 < n) {H : Finset (Sitio s) → ℝ} {V : Finset (Sitio s) → Finset (Sitio s)}
    (h : (2:ℝ)^(5*Nat.clog 2 n+1) * |Borde.frente A (5*Nat.clog 2 n+1) V H| ≤ C * (n:ℝ)^2) :
    |Borde.frente A (5*Nat.clog 2 n+1) V H| ≤ (C/2)/(n:ℝ)^3 := by
  have h₁ : (n:ℝ) ≤ (2:ℝ)^Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have h₂ : 2 * (n:ℝ)^5 ≤ (2:ℝ)^(5*Nat.clog 2 n+1) := by
    conv_rhs => rw [pow_succ,Nat.mul_comm 5,pow_mul]
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 5) (by norm_num)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^3)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2*(n:ℝ)^2)
  have ht := (mul_le_mul_of_nonneg_right h₂
    (abs_nonneg (Borde.frente A (5*Nat.clog 2 n+1) V H))).trans h
  linarith only [ht]

/-- Criterio suficiente que separa el ancla del nivel móvil. -/
theorem presupuesto (hn : 0 < n) (p : Carta.Datos A M ζ χ δ)
    {H : Finset (Sitio s) → ℝ} {V : Finset (Sitio s) → Finset (Sitio s)}
    {L : ℝ}
    (hc : |Borde.bajo A (5*Nat.clog 2 n+1)
        (fun U => H U - Bloque.aprox M D (Carta.valor p) U) - Ancla.valor u v p| ≤ L/(n:ℝ)^3)
    (hf : (2:ℝ)^(5*Nat.clog 2 n+1) * |Borde.frente A (5*Nat.clog 2 n+1) V H| ≤ C*(n:ℝ)^2) :
    |saldo u v D p (5*Nat.clog 2 n+1) H V| ≤ (L + C/2)/(n:ℝ)^3 := by
  rw [saldo,add_div]
  exact (abs_add_le _ _).trans (add_le_add hc (reserva hn hf))

theorem lectura {π : OrdenFila n} {z : Posicion n} {m : ℕ} {b ρ B : ℝ} :
    (∃ x, Observa C σ ζ χ δ π t z x ∧ |x| ≤ B/(n:ℝ)^3) ↔
    Corte.lectura C σ ζ χ δ B π t z (ReinasTasas.P 2 m b ρ π t z) := by
  constructor
  · rintro ⟨x,⟨R,G,hg,M,u,v,he,p,V,hV,rfl⟩,hx⟩
    rw [activa hg p hV m b ρ] at hx
    exact ⟨R,G,hg,M,u,v,he,p,hx⟩
  · rintro ⟨R,G,hg,M,u,v,he,p,hx⟩
    obtain ⟨V,hV⟩ := Borde.existe (Precios.mascara π t z R G) (5*Nat.clog 2 n+1)
    exact ⟨_,⟨R,G,hg,M,u,v,he,p,V,hV,rfl⟩,by rw [activa hg p hV m b ρ]; exact hx⟩

def Local : Prop :=
  ∃ C σ ζ χ δ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧
    ∀ K : ℝ, 0 < K → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ b : ℝ, 0 < b → b < 1 → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m 2 n).masas π (parada b n) z) (K*α) →
        ∃ x, Observa C σ ζ χ δ π (parada b n) z x ∧ |x| ≤ B/(n:ℝ)^3

theorem compara : Local ↔ Corte.condicion := by
  unfold Local Corte.condicion
  simp only [← lectura]

theorem exacta : LlegaTres 2 ↔ Local :=
  Corte.equivalente.trans compara.symm

end
end ReinasC2Comparacion.Acuerdo
