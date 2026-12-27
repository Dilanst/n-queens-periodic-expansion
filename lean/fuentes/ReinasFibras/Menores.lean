import ReinasFibras.Hoja
import ReinasFirmada

namespace ReinasFibras.Hoja
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {lam : ℝ} {n m p J : ℕ}

/-- El exponente se escoge antes del orden. Los radios de la hoja
    pueden depender del orden si conservan el mismo exponente. El
    tamaño de los menores es al menos c·n, con c independiente de n. -/
structure Escala (lam : ℝ) where
  c : ℝ
  K : ℝ
  r : ℝ
  R : ℝ
  E : ℝ
  X : ℝ
  Y : ℝ
  ρ : ℝ
  C : ℝ
  W : ℝ
  T : ℝ
  reserva : ℝ
  hc : 0 < c
  hk : 1 ≤ K
  hr : 0 < r
  hr0 : r ≤ 1/288
  hR : 2*r ≤ R
  he : R < E
  hx : E < X
  hy : X < Y
  hρ : 0 ≤ ρ
  hg : Y*ρ < 1
  hl : 0 < lam
  hl1 : lam ≤ 1
  enlace : Real.log R = lam*(Real.log R - Real.log r)
  ht : 0 ≤ T

variable (a : Escala lam)

def base (a : Escala lam) := baseDiagramas * a.K^18

def exterior (a : Escala lam) := Real.sqrt ((a.T+1)/(1-(a.E/a.X)^2))

/-- Se deja espacio para el coste de las ramas y las activaciones. -/
def tope (a : Escala lam) (J : ℕ) := max a.reserva
  (max (constanteRecorte a.c (baseCoste (base a)) J) ((exterior a + 1)*Real.exp a.W))

def comun (a : Escala lam) (J : ℕ) := 2*tope a J

theorem recorte (J : ℕ) : constanteRecorte a.c (baseCoste (base a)) J ≤ tope a J :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem recorteComun (J : ℕ) : constanteRecorte a.c (baseCoste (base a)) J ≤ comun a J := by
  have h := recorte a J
  have hp : 1 ≤ tope a J := (le_max_left _ _).trans h
  unfold comun
  linarith

theorem positivo : 0 < a.X := by linarith only [a.hr,a.hR,a.he,a.hx]

theorem presupuesto : (exterior a)^2 * (1-(a.E/a.X)^2) = a.T+1 := by
  have he : 0 < a.E := by linarith only [a.hr,a.hR,a.he]
  have hx := positivo a
  have h0 : 0 ≤ a.E/a.X := by positivity
  have h1 : a.E/a.X < 1 := (div_lt_one hx).mpr a.hx
  have hd : 0 < 1-(a.E/a.X)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr h1) (show 0 < 1+a.E/a.X by positivity)]
  have ht := a.ht
  rw [exterior,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hd.ne']

theorem cuadraticaPrefijo {s : ℕ} {D : Fin s → Fin s → ℝ}
    (hd : Clase D a.C a.ρ) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (ht : prefijo D a.C a.ρ a.Y a.X ≤ a.T) :
    cuadratica D a.X ≤ (exterior a)^2 * (1-(a.E/a.X)^2) := by
  rw [presupuesto]
  refine (reduceGrados hd (positivo a) a.hy a.hg hf hc).trans (add_le_add ht ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Una hoja especifica sus pesos y su potencial, incluida la comparación
    local. No se pide una segunda prueba para la masa ni para la cola. -/
def Menor (a : Escala lam) (n J : ℕ) (U : Atomos) (w : Finset ℕ → ℝ) (L : Finset ℕ)
    (V : ℝ) : Prop :=
  ∃ (s : ℕ) (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ)
      (f g : Fin s → ℝ) (q : ℝ) (P : ℂ → ℂ) (M : Motor s a.K),
    a.c*(n:ℝ) ≤ (s:ℝ) ∧ Clase D a.C a.ρ ∧
    (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1) ∧
    (∀ i j, H.entrada i j = f i * g j * D i j) ∧
    (∏ v ∈ H.V, w {v}) * ((∏ i, f i) * ∏ j, g j) = Real.exp q ∧
    DifferentiableOn ℂ P (closedBall 0 a.R) ∧ P 0 = logPlano s ∧ P 1 = ((V-q:ℝ):ℂ) ∧
    PruebaLocal M (bruta (auxiliar H) L (curva H D)
      (fun _ => accion (auxiliar H) (curva H D) 0) (cuentaFila (filasDe H)) a.r)
      (ordenInsercion J n) (gradoAux (ordenInsercion J n) J) ∧
    CampoConexo M P (fun _ => accion (auxiliar H) (curva H D) 0) a.r J
      (ordenInsercion J n) ∧
    (∀ z ∈ closedBall (0:ℂ) a.R, logUnif s - (P z).re ≤ a.W) ∧
    prefijo D a.C a.ρ a.Y a.X ≤ a.T

theorem controlaMenores (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {U : Atomos} {w : Finset ℕ → ℝ} {L : Finset ℕ} {V : ℝ},
      Menor a n J U w L V → ControlHoja U w L V (caja (comun a J)*pesoOrden n J lam) := by
  have hg := (mul_le_mul_of_nonneg_right (a.hx.trans a.hy).le a.hρ).trans_lt a.hg
  have hw : (exterior a+1)*Real.exp a.W ≤ tope a J :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm : 0 ≤ exterior a := Real.sqrt_nonneg _
  filter_upwards [controlCuadratico (C:=a.C) a.hr a.hr0 a.hR a.he a.hx hg a.hl a.hl1
    a.enlace a.hc a.hk (recorte a J) hm hw] with n hn
  rintro U w L V ⟨s,H,D,f,g,q,P,M,hs,hd,hf,hc,he,hq,hp,hp0,hp1,hl,hk,hW,hT⟩
  exact hn H D f g q V P M hs hd hf hc he hq hp hp0 hp1 hl hk hW
    (cuadraticaPrefijo a hd hf hc hT)

/-- En cada alcance la alternativa depende sólo de SoloTorres.
    El mismo presupuesto se usa en las ramas que todavía se abren. -/
def Filas (a : Escala lam) (n J p : ℕ) (U : Atomos) (w P : Finset ℕ → ℝ)
    (L : Finset ℕ) (h : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Y.card ≤ h ∧ Tipos Y U w L ∧
    ∀ D T, Alcance U w L Y D T →
      (SoloTorres U w D → Menor a n J U w D (P D)) ∧
      (¬SoloTorres U w D → ∃ j ∈ T, ∃ W F,
        CampoLocal n J p a.c (base a) (comun a J) U D j.val W F ∧
        ∀ e ∈ ramaFila U D j.val, pesoMascara D W F e 1 =
          ((w e * Real.exp (P (D \ e) - P D) : ℝ) : ℂ))

theorem controlaFilas (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p h : ℕ} {U : Atomos} {w P : Finset ℕ → ℝ} {L : Finset ℕ},
      Filas a n J p U w P L h → FilasCampos n J p a.c (base a) (comun a J)
        (caja (comun a J)*pesoOrden n J lam) U w P L h := by
  filter_upwards [controlaMenores a J] with n hn
  rintro p h U w P L ⟨Y,hY,ht,ha⟩
  refine ⟨Y,hY,ht,?_⟩
  intro D T hd
  obtain ⟨hs,hb⟩ := ha D T hd
  exact ⟨fun h => hn (hs h),hb⟩

def Activas (a : Escala lam) (n m J p : ℕ) (η R Z V : ℝ) : Prop :=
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
      Filas a n J p D w T L Y.card

theorem controlaActivas (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {m p : ℕ} {η R Z V : ℝ},
      Activas a n m J p η R Z V →
      MasasCampos n m J p a.c (base a) (comun a J) lam η R Z V := by
  filter_upwards [controlaFilas a J] with n hn
  rintro m p η R Z V ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,ht,ha,hf,hg,hY⟩
  refine ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,ht,ha,hf,hg,?_⟩
  intro Y h
  obtain ⟨D,w,T,L,hm,he,hF⟩ := hY Y h
  exact ⟨D,w,T,L,hm,he,hn hF⟩

/-- Se respeta el orden de elección de las tasas. El radio R de las
    activaciones y el radio a.R de una hoja tienen funciones distintas. -/
def InteriorPrefijo : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ a : Escala lam, ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        Activas a n (n-parada b n) J p η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)

theorem interior (h : InteriorPrefijo) : InteriorCampos := by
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
  obtain ⟨e,hm'⟩ := h₃ m hm
  have ha : 0 ≤ base e := by unfold base; positivity
  refine ⟨e.c,base e,comun e J,e.hc,ha,recorteComun e J,eventually_atTop.mp ?_⟩
  filter_upwards [hm',controlaActivas e J] with n hn hn'
  exact fun h0 π z hz hd hc hb => hn' (hn h0 π z hz hd hc hb)

theorem transferencia (h : InteriorPrefijo) : LlegaTres 2 :=
  llegadaDelBosque (interiorListo (preparaInterior (interior h)))

end
end ReinasFibras.Hoja
