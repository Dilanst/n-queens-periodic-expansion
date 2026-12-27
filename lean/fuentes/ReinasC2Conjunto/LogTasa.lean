import ReinasC2Conjunto.Log

/-! La absorción del precio de Möbius usa una potencia cúbica del
logaritmo. Las constantes son uniformes en los datos de cada máscara. -/
namespace ReinasC2Conjunto.Log
open Finset Filter ReinasC2Soportes ReinasEmpareja ReinasC2Gamma
open ReinasEmpareja.Local (Sitio)
open ReinasTasas ReinasTrayecto ReinasFila ReinasFila.Fisico
open ReinasC2Paso ReinasC2Avance ReinasCierreDos
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3600

variable {s d n : ℕ} {A : Finset (Sitio s)} {C σ ζ χ δ b : ℝ}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
  {D : Sitio s → Sitio s → Prop}

def valor (u v : Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (p : Carta.Datos A M ζ χ δ) (d : ℕ) : ℝ :=
  Ancla.valor u v p + Conteo.corte A D (pol M D (Carta.valor p) d) d

theorem mitad {c : ℝ} (hc : 0 ≤ c) (hs : 1 ≤ (s:ℝ))
    (h : 8*(2*c)^3*(d:ℝ)^3 ≤ s) :
    2*(1+(s:ℝ)^2)*(2*((d:ℝ)*(c/s)))^3 ≤ 1/2 := by
  have hp := zero_lt_one.trans_le hs
  have hl : 2*(1+(s:ℝ)^2) ≤ 4*(s:ℝ)^2 := by
    linarith only [one_le_pow₀ hs (n:=2)]
  refine (mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (2*((d:ℝ)*(c/s)))^3 by positivity)).trans ?_
  rw [show 4*(s:ℝ)^2*(2*((d:ℝ)*(c/s)))^3 = (4*(2*c)^3*(d:ℝ)^3)/s by
    field_simp; ring]
  exact (div_le_iff₀ hp).mpr (by linarith only [h])

theorem base (hb : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let s := n - parada b n
      let d := 5*Nat.clog 2 n
      2*(1+(s:ℝ)^2)*(2*((d:ℝ)*(2*Real.exp 1*C/s)))^3 ≤ 1/2 := by
  let K := 5*(1/Real.log 2 + 1)
  let c := 2*Real.exp 1*C
  have hc : 0 ≤ c := by
    have := zero_le_one.trans hC
    unfold c
    positivity
  obtain ⟨N,hN⟩ := ReinasTrayecto.corte hb hb1
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ReinasInserta.potenciaLogFila hb 3 (8*(2*c)^3*K^3)] with n hn hn' hl hp
  change 1 ≤ Real.log n at hl
  let s := n - parada b n
  let d := 5*Nat.clog 2 n
  have hs : b*(n:ℝ) ≤ s := (hN n hn' hn).2.2 _ le_rfl
  have hsp : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hs' : 1 ≤ (s:ℝ) := by
    have ht : 0 < s := by exact_mod_cast hsp
    exact_mod_cast (show 1 ≤ s from ht)
  have hd : (d:ℝ) ≤ K * Real.log n := by
    unfold d K
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Tasa.logaritmo hl) (by norm_num)
  refine mitad (d:=d) hc hs' ?_
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 3)
    (show 0 ≤ 8*(2*c)^3 by positivity)
  rw [mul_pow K,← mul_assoc (8*(2*c)^3) (K^3) ((Real.log n)^3)] at h
  exact h.trans (hp.trans hs)

theorem tasa (hn : 0 < n) : 2*((1:ℝ)/2)^(5*Nat.clog 2 n) ≤ 2/(n:ℝ)^5 := by
  have h : (n:ℝ) ≤ 2^Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,Nat.mul_comm 5,pow_mul]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) h 5)

/-- Una misma cota para toda numeración, equilibrio, relación y carta. -/
theorem uniforme (hb : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C) (hσ : σ < 1)
    (hz : 0 < ζ) (hx : 0 < χ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let s := n - parada b n
      let d := 5*Nat.clog 2 n
      ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, ∀ p : Carta.Datos A M ζ χ δ,
      |Modelo.valor u v D p d - valor u v D p d| ≤ 2/(n:ℝ)^5 := by
  have hc := zero_lt_one.trans_le hC
  have ha : 0 < Carta.corto ζ C := by unfold Carta.corto; positivity
  have hinf := ReinasTransferencias.Llegada.tamano hb hb1
  filter_upwards [hinf.eventually (Ventana.umbral hx.le hd hz),
    Tasa.tasa hb hb1 zero_lt_one 2 hC zero_lt_one ha,
    base hb hb1 hC,eventually_gt_atTop 0] with n ht hr hm hn
  simp only [Paso.largo] at hr
  try dsimp only
  intro A M u v he D p
  have hg := Carta.aplica he hσ hz ht p
  rw [Modelo.valor,valor,add_sub_add_left_eq_sub]
  refine (total he hσ hg (Carta.vacia he hσ p) hr.1 hr.2.1).trans ?_
  refine le_trans ?_ (tasa hn)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by norm_num)

end
end ReinasC2Conjunto.Log

namespace ReinasC2Conjunto.Log
open ReinasC2Soportes
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700
variable {n : ℕ} {C σ ζ χ δ : ℝ}

/-- Lectura finita con el ancla y el logaritmo truncado a grado 3d. -/
def lectura (C σ ζ χ δ B : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∃ R G : Fin (n-t) → Fin n, numerados π t z R G ∧
    ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v ∧
      ∃ p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ,
        |V - valor u v (Precios.original R G) p (5*Nat.clog 2 n)| ≤ B/(n:ℝ)^3

def condicion : Prop :=
  ∃ C σ ζ χ δ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧
    ∀ K : ℝ, 0 < K → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ b : ℝ, 0 < b → b < 1 → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m 2 n).masas π (parada b n) z) (K*α) →
        lectura C σ ζ χ δ B π (parada b n) z (P 2 m b ρ π (parada b n) z)


/-- Error frente al logaritmo físico, con ambos precios separados. -/
theorem mascara (hC : 1 ≤ C) (hσ : σ < 1) (hz : 0 < ζ) (hx : 0 < χ)
    (hd : 0 < δ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
    Corto π (parada b n) z α →
    ∀ R G : Fin (n-parada b n) → Fin n, numerados π (parada b n) z R G →
    ∀ {M : Fin (n-parada b n) → Fin (n-parada b n) → ℝ} {u v : Fin (n-parada b n) → ℝ},
    ReinasNexos.Escala.Equilibrio (Precios.mascara π (parada b n) z R G) C σ M u v →
    ∀ p : Carta.Datos (Precios.mascara π (parada b n) z R G) M ζ χ δ,
      0 < terminan (filasRuta π (parada b n)) z ∧
      |Real.log (terminan (filasRuta π (parada b n)) z) -
        valor u v (Precios.original R G) p (5*Nat.clog 2 n)| ≤
        2/(n:ℝ)^4 + 2/(n:ℝ)^5 := by
  obtain ⟨a,ha,h⟩ := Corte.mascara hC hσ hz hx hd
  refine ⟨a,ha,?_⟩
  intro α hα hα' b hb hb'
  filter_upwards [h α hα hα' b hb hb',uniforme hb hb' hC hσ hz hx hd]
    with n h₁ h₂
  intro π z hl hc R G hRG M u v he p
  obtain ⟨hp,ht⟩ := h₁ π z hl hc R G hRG he p
  rw [show (2/(n:ℝ))*(1/(n:ℝ)^3) = 2/(n:ℝ)^4 by ring] at ht
  refine ⟨hp,?_⟩
  exact (abs_sub_le _ (Modelo.valor u v (Precios.original R G) p (5*Nat.clog 2 n)) _).trans
    (add_le_add ht (h₂ he (Precios.original R G) p))

theorem mueve {X Y Z B : ℝ} (hn : 0 < n)
    (h : |X-Y| ≤ B/(n:ℝ)^3) (he : |Y-Z| ≤ 2/(n:ℝ)^5) :
    |X-Z| ≤ (B+2)/(n:ℝ)^3 := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  rw [add_div]
  refine (abs_sub_le X Y Z).trans (add_le_add h (he.trans ?_))
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ h₁ (by norm_num : 3 ≤ 5))

/-- Las mismas constantes iniciales y los mismos testigos sirven en
ambas direcciones. La holgura en B es independiente de la posición. -/
theorem equivalente : condicion ↔ Corte.condicion := by
  constructor
  all_goals
    rintro ⟨C,σ,ζ,χ,δ,hC,hσ,hz,hx,hd,h⟩
    refine ⟨C,σ,ζ,χ,δ,hC,hσ,hz,hx,hd,?_⟩
    intro K hK
    obtain ⟨a,ha,hk⟩ := h K hK
    refine ⟨a,ha,?_⟩
    intro α hα hα' b hb hb'
    obtain ⟨r,hr,hρ⟩ := hk α hα hα' b hb hb'
    refine ⟨r,hr,?_⟩
    intro ρ hρ₀ hρ' hc
    obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ' hc
    refine ⟨m₀,?_⟩
    intro m hm'
    obtain ⟨B,hB,hn⟩ := hm m hm'
    refine ⟨B+2,by positivity,?_⟩
    filter_upwards [hn,uniforme hb hb' hC hσ hz hx hd] with n h₁ h₂
    intro hpos π z hl hdev hco hba
    obtain ⟨R,G,hRG,M,u,v,he,p,hg⟩ := h₁ hpos π z hl hdev hco hba
    refine ⟨R,G,hRG,M,u,v,he,p,mueve hpos hg ?_⟩
    have h₃ := h₂ he (Precios.original R G) p
  · rw [abs_sub_comm]
    exact h₃
  · exact h₃

theorem llegada : LlegaTres 2 ↔ condicion :=
  Corte.equivalente.trans equivalente.symm

/-- Existencia conjunta de las elecciones físicas sin suponer la cota
de llegada. Ni Baja ni la existencia de un proceso previo sin salida
son necesarias para construir estas elecciones. -/
theorem testigos :
    ∃ C σ ζ χ δ a : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧ 0 < a ∧
      ∀ α, 0 < α → α ≤ a → ∀ b : ℝ, 0 < b → b < 1 →
      ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        ∃ R G : Fin (n-parada b n) → Fin n, numerados π (parada b n) z R G ∧
          ∃ (M : Fin (n-parada b n) → Fin (n-parada b n) → ℝ)
            (u v : Fin (n-parada b n) → ℝ),
          ReinasNexos.Escala.Equilibrio (Precios.mascara π (parada b n) z R G) C σ M u v ∧
          Nonempty (Carta.Datos (Precios.mascara π (parada b n) z R G) M ζ χ δ) := by
  obtain ⟨C,σ,a,hC,hσ,ha,hbase⟩ := ReinasNexos.Escala.fisica
  obtain ⟨ζ,χ,δ,_,_,hz,hx,hd,_,_,hcarta⟩ := Carta.uniforme hC hσ
  obtain ⟨_,_,N,hN⟩ := ReinasEmpareja.Local.fisica C hC hσ
  refine ⟨C,σ,ζ,χ,δ,a,hC,hσ,hz,hx,hd,ha,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨r,hr,hρ⟩ := hbase α hα hα' b hb hb'
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ'
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ'
  refine ⟨m₀,?_⟩
  intro m hm'
  have hinf := ReinasTransferencias.Llegada.tamano hb hb'
  filter_upwards [hm m hm',hinf.eventually hcarta,hinf.eventually (eventually_ge_atTop N)]
    with n hesc hca hn
  intro hpos π z hlegal hdev hco
  obtain ⟨R,G,hRG,_⟩ := hN (show parada b n ≤ n from Nat.sub_le _ _) hn hlegal hα.le hco
  obtain ⟨M,u,v,he⟩ := hesc hpos π z hlegal hdev hco R G hRG
  exact ⟨R,G,hRG,M,u,v,he,(hca he).1⟩

end
end ReinasC2Conjunto.Log
