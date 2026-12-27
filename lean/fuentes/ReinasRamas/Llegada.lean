import ReinasRamas.Capas
import ReinasRamas.Prefijo

namespace ReinasRamas.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {lam : ℝ} {n m p J : ℕ}


variable {s d : ℕ}

/-- El radio y la separación espectral son fijos, incluso si cambia la máscara.
    T es una salida del argumento combinatorio, no una constante solicitada. -/
theorem sinPrefijo (a : Escala lam) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ, Clase D a.C a.ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      ∀ n : ℕ, 0 < n → ∀ J : ℕ, |Hhoja D - corta D (largo d J n)| ≤ B/(n:ℝ)^(J+2) := by
  obtain ⟨T,ht,hT⟩ := Prefijo.uniforme hC (positivo a) a.hy a.hg
  let u : Escala lam := {a with T:=T, ht:=ht}
  have hR := radio u
  have hp := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR)
  have hB : 0 ≤ exterior u+1 := add_nonneg (Real.sqrt_nonneg _) zero_le_one
  refine ⟨_,div_nonneg hB hp.le,?_⟩
  filter_upwards [hT,disco u] with s h₁ h₂
  intro D h hf hc n hn J
  have hb := h₂ D h hf hc (h₁ D h hf hc)
  exact (colaFinita h.tam hR hB hb _).trans (reduceCola hd hR hB hn J)

theorem uniformeRelativa (a : Escala lam) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ), a.c*(n:ℝ) ≤ s →
      Clase D a.C a.ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      ∀ g : ℝ, -g ≤ a.W → ∀ J : ℕ,
      |Hhoja D * Real.exp (-g) - corta D (largo d J n) * Real.exp (-g)| ≤ 1/(n:ℝ)^(J+1) := by
  obtain ⟨B,hB,h⟩ := sinPrefijo a hC hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_gt_atTop 0,hNat.eventually_ge_atTop (B*Real.exp a.W),
    (hNat.const_mul_atTop a.hc).eventually_ge_atTop (N:ℝ)] with n hn hn' hs
  intro s D hs' h hf hc g hg J
  have hNs : N ≤ s := by exact_mod_cast (show (N:ℝ) ≤ s from hs.trans hs')
  have hn0 : (0:ℝ) < n := by positivity
  rw [← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul (hN s hNs D h hf hc n hn J) (Real.exp_le_exp.mpr hg)
    (Real.exp_pos _).le (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hn' (by positivity : 0 ≤ (n:ℝ)^(J+2))).trans_eq ?_
  rw [pow_succ _ (J+1)]
  field_simp
  exact mul_comm _ _

/-- La prueba local de la hoja sólo usa la suma sobre soportes estrictamente
    menores que d(ordenInsercion + 1). No se incluye la cola en esa suma. -/
def Corta (a : Escala lam) (d n J : ℕ) (U : Atomos) (w : Finset ℕ → ℝ)
    (L : Finset ℕ) (V : ℝ) : Prop :=
  ∃ (s : ℕ) (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ)
    (f g : Fin s → ℝ) (q : ℝ),
    a.c*(n:ℝ) ≤ (s:ℝ) ∧ Clase D a.C a.ρ ∧
    (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1) ∧
    (∀ i j, H.entrada i j = f i * g j * D i j) ∧
    (∏ v ∈ H.V, w {v}) * ((∏ i, f i) * ∏ j, g j) = Real.exp q ∧
    let u := V-q-logUnif s;
    -u ≤ a.W ∧ 2*(|corta D (largo d J n)*Real.exp (-u)-1| + 1/(n:ℝ)^(J+1)) ≤
      caja (comun a J)*pesoOrden n J lam

theorem menor (a : Escala lam) (J : ℕ) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {U : Atomos} {w : Finset ℕ → ℝ} {L : Finset ℕ} {V : ℝ},
      Corta a d n J U w L V → ControlHoja U w L V (caja (comun a J)*pesoOrden n J lam) := by
  filter_upwards [uniformeRelativa a hC hd,encogeAncla a.hl J (comun a J)] with n hn hs
  rintro U w L V ⟨s,H,D,f,g,q,hc,h,hf,hj,he,hq,hu,ht⟩
  let u := V-q-logUnif s
  let v := corta D (largo d J n)*Real.exp (-u)
  have hw := hn D hc h hf hj u hu J
  have ht' : 2*(|v-1| + 1/(n:ℝ)^(J+1)) ≤ caja (comun a J)*pesoOrden n J lam := ht
  refine ⟨s,h.tam,D,q,u,|v-1| + 1/(n:ℝ)^(J+1),H.enlaza D f g q he hq,?_,?_,?_⟩
  · rw [show Hhoja D * Real.exp (-u) - 1 = v-1 + (Hhoja D * Real.exp (-u)-v) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hw)
  · linarith only [ht',hs]
  · rw [show q + logUnif s + u - V = 0 by unfold u; ring,abs_zero,zero_add]
    exact ht'

def Ramas (a : Escala lam) (d : ℕ) (n J p : ℕ) (U : Atomos) (w P : Finset ℕ → ℝ)
    (L : Finset ℕ) (h : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Y.card ≤ h ∧ Tipos Y U w L ∧
    ∀ D T, Alcance U w L Y D T →
      (SoloTorres U w D → Corta a d n J U w D (P D)) ∧
      (¬SoloTorres U w D → ∃ j ∈ T, ∃ W F,
        CampoLocal n J p a.c (base a) (comun a J) U D j.val W F ∧
        ∀ e ∈ ramaFila U D j.val, pesoMascara D W F e 1 =
          ((w e * Real.exp (P (D \ e) - P D) : ℝ) : ℂ))

def Activacion (a : Escala lam) (d : ℕ) (n m J p : ℕ) (η R Z V : ℝ) : Prop :=
  ∃ (κ : Type) (A : Finset κ) (r : κ → Fin m) (Zs : Finset κ → ℝ)
    (F : Finset (Fin m) → ℂ → ℂ) (c U C : ℝ),
    Z = Real.exp c * Zs A ∧ V = c + (F univ 1).re ∧
    R^2 ≤ 4/3 ∧ 0 ≤ C ∧ U + 24*C ≤ caja (comun a J)*(n:ℝ)^2 ∧ Carga A Zs m U ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ C) ∧
    GermenComun F ∧
    ∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η*m →
      ∃ (D : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva D w L = Real.exp c * porFilas A r Zs Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p D w T L Y.card


theorem activa (a : Escala lam) (J : ℕ) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {m p : ℕ} {η R Z V : ℝ},
      Activacion a d n m J p η R Z V →
      MasasCampos n m J p a.c (base a) (comun a J) lam η R Z V := by
  filter_upwards [menor a J hC hd] with n hn
  rintro m p η R Z V ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,ht,ha,hf,hg,hY⟩
  refine ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,ht,ha,hf,hg,?_⟩
  intro Y h
  obtain ⟨D,w,T,L,hm,he,W,hW,hw,hF⟩ := hY Y h
  refine ⟨D,w,T,L,hm,he,W,hW,hw,?_⟩
  intro D' T' h'
  obtain ⟨hs,hb⟩ := hF D' T' h'
  exact ⟨fun e => hn (hs e),hb⟩

def Construccion : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        Activacion a d n (n-parada b n) J p η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)

theorem interior (h : Construccion) : InteriorCampos := by
  intro M hM
  obtain ⟨α₀,hα₀,h₀⟩ := h M hM
  refine ⟨α₀,hα₀,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,l,η,R,hl,he,he',hr,hr',h₁⟩ := h₀ α hα hα' b hb hb'
  refine ⟨p,l,η,R,hl,he,he',hr,hr',?_⟩
  intro J hJ
  obtain ⟨r,hr,h₂⟩ := h₁ J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hs
  obtain ⟨m₀,h₃⟩ := h₂ ρ hρ hρ' hs
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨e,d,hC,hpow,hm'⟩ := h₃ m hm
  have ha : 0 ≤ base e := by unfold base; positivity
  refine ⟨e.c,base e,comun e J,e.hc,ha,recorteComun e J,eventually_atTop.mp ?_⟩
  filter_upwards [hm',activa e J hC hpow] with n hn hn'
  exact fun h0 π z hz hd hc hb => hn' (hn h0 π z hz hd hc hb)

theorem transferencia (h : Construccion) : LlegaTres 2 :=
  llegadaDelBosque (interiorListo (preparaInterior (interior h)))

end
end ReinasRamas.Llegada

