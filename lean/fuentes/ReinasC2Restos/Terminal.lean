import ReinasC2Restos.Plano
import ReinasC2Restos.Recorte

/-! Lado de llegada del artículo 6. Se toma el menor superviviente, con sus
propios pesos de equilibrado, antes de aplicar el recorte a la misma matriz. -/
namespace ReinasC2Restos.Terminal
open Finset Filter Topology Metric ReinasRecorte ReinasInserta ReinasExtraccion
open ReinasComponentes.Llegada ReinasCorrespondencia ReinasComponentes
open ReinasUnica ReinasMarca ReinasUnica.Bloques
open ReinasOperador (gradoAux)
open ReinasC2Fisica.Cara
open ReinasDiscos.Ancla (Clase)
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Corta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2600

variable {lam : ℝ} {s n d : ℕ}

/-- Datos del catálogo sobre la matriz viva. No se supone una cota del error
del recorte, de la pérdida de logaritmo ni una aproximación del permanente. -/
def Germen (a : Escala lam) (J N : ℕ) (D : Fin s → Fin s → ℝ) (v : ℝ) : Prop :=
  ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 a.R) ∧
    P 1 = ((v-logUnif s:ℝ):ℂ) ∧ (∀ z ∈ closedBall (0:ℂ) a.R, ‖P z‖ ≤ a.W) ∧
    ∃ (M : Motor s a.K) (x : SitiosZ M.T) (b : AristasZ) (c : ℂ → ℂ),
     (∀ F i j, Ajuste a.r N (x F i j) (sitioZ M.etiquetas F i j)) ∧
     (∀ i j, Ajuste a.r N (b i j) (campoZ M.etiquetas i j)) ∧
     AlRadio a.r N c (olvidaG M.ciclos) ∧
     (P =ᶠ[𝓝 0] fun z => potencialZ s J (fun _ => 0) c x b z - logPlano s) ∧
     Recorte.Primitivas M D a.r N (gradoAux N J)

/-- Una representación de la hoja, con su propia matriz y su constante q.
La propiedad F tiene que valer en esa misma representación. -/
def Carta (a : Escala lam) (m : ℕ) (U : Atomos) (L : Finset ℕ)
    (F : (Fin m → Fin m → ℝ) → ℝ → Prop) : Prop :=
  ∃ (H : PlanoTorres m U L (fun _ => 1)) (D : Fin m → Fin m → ℝ)
    (f g : Fin m → ℝ) (q : ℝ), Clase D a.C a.ρ ∧
    (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1) ∧
    (∀ i j, H.entrada i j = f i * g j * D i j) ∧
    (∏ _v ∈ H.V, (1:ℝ)) * ((∏ i, f i) * ∏ j, g j) = Real.exp q ∧ F D q

/-- A partir de la existencia de un plano equilibrado basta construir
el germen en una carta admisible. No se exige invarianza del catálogo
bajo todos los cambios de numeración ni unicidad del escalado. -/
def Datos (a : Escala lam) (J n m : ℕ) (U : Atomos) (L : Finset ℕ) (V : ℝ) : Prop :=
  Carta a m U L (fun _ _ => True) →
  Carta a m U L (fun D q => Germen a J (ordenInsercion J n) D (V-q))

theorem deCatalogo (a : Escala lam) (J : ℕ)
    (hK : ReinasDiscos.Ancla.techo a.C a.E a.ρ + 1 + a.W ≤ tope a J)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)}
      {Y : Finset (Fin s)} {C σ c δ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
      {L : Finset ℕ} {V : ℝ}, Function.Injective R → Function.Injective G →
    ReinasNexos.Escala.Equilibrio A C σ M u v → σ < 1 →
    ReinasFisica.Newton.Radios C (1-σ) c δ → (Y.card:ℝ) < c*s →
    a.C = 2*C → a.ρ = 1-(1-σ)/2 → a.c*n ≤ ((s-Y.card : ℕ):ℝ) →
    Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) L ∅ →
    Datos a J n (s-Y.card) (atomos R G A Y) L V →
    Corta a d n J (atomos R G A Y) (fun _ => 1) L V := by
  have hb : 0 ≤ baseCoste (base a) := by
    apply baseCoste_nn
    unfold base
    have := a.hk
    positivity
  filter_upwards [ReinasC2Fisica.Ancla.hojaFisica a J hb
    (ReinasFibras.Hoja.recorte a J) hK hC hd,
    umbralOrdenInsercion a.hc (show (0:ℝ) ≤ 0 by exact le_rfl) J] with n hfin ht
  intro s R G A Y C σ c δ M u v L V hR hG he hσ hr hy hC' hρ hs hl hP
  obtain ⟨H₀,D₀,f₀,g₀,q₀,hD₀,hf₀,hg₀,hmat₀,hq₀⟩ := Plano.equilibra hR hG he hσ hr hy hl
  rw [← hC',← hρ] at hD₀
  obtain ⟨H,D,f,g,q,hD,hf,hg,hmat,hq,hgerm⟩ :=
    hP ⟨H₀,D₀,f₀,g₀,q₀,hD₀,hf₀,hg₀,hmat₀,hq₀,trivial⟩
  obtain ⟨P,hp,h1,hw,T,x,b,z,hx,hb',hz,hp',hpr⟩ := hgerm
  have h0 : P 0 = 0 := by
    have hval := hp'.eq_of_nhds
    simpa only [planoZ,sub_self] using hval
  have hN : ordenInsercion J n ≤ s-Y.card := by
    have hk := (ht _ hs).2.1
    have hsq : ordenInsercion J n ≤ (2*ordenInsercion J n)^2 := by
      generalize ordenInsercion J n = k
      cases k with
      | zero => decide
      | succ k => nlinarith
    exact hsq.trans (by exact_mod_cast hk)
  have hR0 : 0 < a.R := by linarith [a.hR,a.hr]
  have hp0 : AnalyticAt ℂ P 0 :=
    hp.analyticAt (closedBall_mem_nhds _ hR0)
  exact hfin H D f g q V hs hD hf hg hmat hq P hp h0 h1 hw
    (Recorte.catalogo T a.hk hD hf a.hr.le (by linarith [a.hr0]) hN hp0 hx hb' hz hp' hpr)

end
end ReinasC2Restos.Terminal
