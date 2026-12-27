import ReinasFibras.Deriva
namespace ReinasFibras.Insercion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {s : ℕ} {U Y : Atomos} {L R C e : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {z : ℂ} {u : Finset ℕ → ℂ}


variable {P : ℂ → ℂ}

def dx (x : Finset ℕ → ℂ → ℂ) (z : ℂ) (e : Finset ℕ) := deriv (x e) z

/-- Hipótesis locales comunes a la hoja y a las ramas. -/
structure Camino (U : Atomos) (L R : Finset ℕ)
    (x : Finset ℕ → ℂ → ℂ) (P : ℂ → ℂ) : Prop where
  pesos : ∀ e ∈ fibrasFila U L, AnalyticAt ℂ (x e) 0
  accionA : AnalyticAt ℂ P 0
  enlace : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt P (∑ e ∈ fibrasFila U L, dx x z e) z ∧
    tangente U L R (dx x z) = 0

theorem entorno (hx : ∀ e ∈ fibrasFila U L, AnalyticAt ℂ (x e) 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ e ∈ fibrasFila U L, HasDerivAt (x e) (dx x z e) z := by
  rw [eventually_all_finset]
  intro a ha
  exact (hx a ha).eventually_analyticAt.mono fun t h => h.differentiableAt.hasDerivAt

theorem caminoVivo (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ fibrasFila U L, AnalyticAt ℂ (x e) 0)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), Margen U L x z) :
    Camino U L R (viva L x) (accion U (viva L x)) := by
  let y := viva L x
  have hy : ∀ e ∈ fibrasFila U L, AnalyticAt ℂ (y e) 0 := by
    intro a ha
    rw [show y a = x a from activa ha]
    exact hx a ha
  have he : accion U y = fun z => ∑ e ∈ fibrasFila U L, y e z := by
    funext z
    rw [fibrasFila,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ⊆ L <;> simp [y,viva,h]
  refine ⟨hy,?_,?_⟩
  · change AnalyticAt ℂ (accion U y) 0
    rw [he]
    exact Finset.analyticAt_sum (f:=y) _ hy
  · filter_upwards [entorno hy,hm.eventually_nhds] with z hz ht
    refine ⟨?_,planoFisico H hz (ht.mono fun _ h => margenVivo h)⟩
    change HasDerivAt (accion U y) _ z
    rw [he]
    exact HasDerivAt.sum hz

open ReinasMetas.Hojas
variable {w : Finset ℕ → ℝ}

theorem unaEnPar (A : PlanoTorres s U L w) (i j : Fin s) :
    (A.par i j ∩ filasDe A).card = 1 := by
  have h : A.par i j ∩ filasDe A = {A.fila i} := by
    ext k
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hk,hk'⟩
      obtain ⟨a,rfl⟩ := (enFilas A k).mp hk'
      rw [(A.enParFila _ _ _).mp hk]
    · rintro rfl
      exact ⟨(A.enParFila _ _ _).mpr rfl,(enFilas A _).mpr ⟨i,rfl⟩⟩
  rw [h,card_singleton]

theorem caminoTorres (A : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ)
    (hs : 0 < s) (hD : ∀ i, ∑ j, D i j = 1) :
    Camino (auxiliar A) L (filasDe A) (curva A D)
      (fun _ => accion (auxiliar A) (curva A D) 0) := by
  refine ⟨fun e _ => curvaAnalitica A D e,analyticAt_const,?_⟩
  have h0 : fibrasFila (auxiliar A) L = auxiliar A :=
    filter_true_of_mem (todosDentro A)
  filter_upwards [entorno (U:=auxiliar A) (L:=L) (fun e _ => curvaAnalitica A D e)] with z hz
  rw [h0] at hz
  have h1 : HasDerivAt (accion (auxiliar A) (curva A D))
      (∑ e ∈ auxiliar A, dx (curva A D) z e) z := HasDerivAt.sum hz
  rw [show accion (auxiliar A) (curva A D) = (fun _ => accion (auxiliar A) (curva A D) 0)
      from funext (accionConstante A hs hD)] at h1
  refine ⟨by rw [h0]; exact h1,?_⟩
  rw [tangente,h0,← h1.unique (hasDerivAt_const z _)]
  refine sum_congr rfl fun a ha => ?_
  rcases (enAuxiliar A).mp ha with ⟨i,j,rfl⟩|⟨v,hv,rfl⟩
  · rw [unaEnPar,Nat.cast_one,one_mul]
  have e : dx (curva A D) z {v} = 0 :=
    (hz _ ha).unique ((hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall (curvaVacante A D hv)))
  rw [e,mul_zero]

theorem analiticaMasa (W : Camino U L R x P) (F : ℕ → ℂ) :
    AnalyticAt ℂ (masa U L R x P F) 0 :=
  Finset.analyticAt_sum
    (f:=fun Y z => F (cuentaFila R Y) * ReinasExtraccion.pieza P x Y z) _
    fun _ hY => analyticAt_const.mul (piezaAnalitica W.accionA
      fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hY)).1 he))

def fuente (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (F : ℕ → ℂ) (z : ℂ) :=
  -choques U L R x P F (dx x z) z

theorem germen (H : FondoAxial U L R C s) (W : Camino U L R x P) (F : ℕ → ℂ) :
    deriv (masa U L R x P F) =ᶠ[𝓝 (0:ℂ)] fuente U L R x P F := by
  filter_upwards [entorno W.pesos,W.enlace] with z hx h
  exact (soloChoques H F hx h.1 h.2).deriv

def indicador (h k : ℕ) : ℂ := if h = k then 1 else 0

theorem leeBruta (W : Camino U L R x P) (r : ℝ) (k h : ℕ) :
    bruta U L x P (cuentaFila R) r k h =
      ((2*r)^k) • jet (masa U L R x P (indicador h)) k := by
  have hy : ∀ Y ∈ juegos U L, AnalyticAt ℂ (ReinasExtraccion.pieza P x Y) 0 :=
    fun _ hY => piezaAnalitica W.accionA
      fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hY)).1 he)
  unfold masa
  rw [ReinasExtraccion.jetFinito (juegos U L)
    (fun Y z => indicador h (cuentaFila R Y) * ReinasExtraccion.pieza P x Y z)
    (fun Y hY => analyticAt_const.mul (hy Y hY)),Finset.smul_sum]
  have e : bruta U L x P (cuentaFila R) r k h =
      ∑ Y ∈ juegos U L, if cuentaFila R Y = h then
        ((2*r)^k) • jet (ReinasExtraccion.pieza P x Y) k else 0 := by
    simp only [bruta,juegos,sum_filter,ite_and]
  rw [e]
  refine sum_congr rfl fun a ha => ?_
  rw [jetEscala _ (hy a ha)]
  by_cases hh : cuentaFila R a = h
  · simp [indicador,hh]
  · simp [indicador,hh,Ne.symm hh]

/-- Cada orden positivo se lee en el orden anterior de los conflictos. -/
theorem unOrdenMenos (H : FondoAxial U L R C s) (W : Camino U L R x P)
    (r : ℝ) (k h : ℕ) :
    ((k:ℂ)+1) * bruta U L x P (cuentaFila R) r (k+1) h =
      ((2*r)^(k+1)) • jet (fuente U L R x P (indicador h)) k := by
  rw [leeBruta W,← jetCongr (germen H W (indicador h)),jetDeriv (analiticaMasa W _)]
  exact mul_smul_comm _ _ _

theorem primeraNula (H : FondoAxial U L R C s) (W : Camino U L R x P)
    (r : ℝ) (h : ℕ) : bruta U L x P (cuentaFila R) r 1 h = 0 := by
  have e := unOrdenMenos H W r 0 h
  simpa only [jetCero,fuente,nulaEnCero H,neg_zero,smul_zero,Nat.cast_zero,zero_add,one_mul]
    using e

end
end ReinasFibras.Insercion
namespace ReinasFibras.Insercion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {s : ℕ} {U Y : Atomos} {L R C e : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {z : ℂ} {u : Finset ℕ → ℂ}


variable {P : ℂ → ℂ}

def parOrdenado (U : Atomos) (L R : Finset ℕ)
    (u : Finset ℕ → ℂ) (F : ℕ → ℂ) : ℂ :=
  ∑ a ∈ fibrasFila U L, u a *
    ∑ e ∈ vetos U L {a}, F ((a ∩ R).card + (e ∩ R).card) * u e

def bloque (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (F : ℕ → ℂ) (Y : Atomos) (z : ℂ) :=
  ∑ a ∈ vetos U L Y, F (cuentaFila R Y + (a ∩ R).card) * dx x z a

theorem regularBloque (W : Camino U L R x P) (F : ℕ → ℂ) (Y : Atomos) :
    AnalyticAt ℂ (bloque U L R x F Y) 0 := by
  apply Finset.analyticAt_sum
  intro a ha
  exact analyticAt_const.mul (W.pesos a (mem_sdiff.mp ha).1).deriv

theorem unAtomo (W : Camino U L R x P) (hY : Y ∈ juegos U L) :
    AnalyticAt ℂ (ReinasExtraccion.pieza P x Y) 0 :=
  piezaAnalitica W.accionA (fun a ha => W.pesos a ((seleccionCabe (enJuegos.mp hY)).1 ha))

theorem leeAtomo (W : Camino U L R x P) (he : e ∈ fibrasFila U L) :
    jet (ReinasExtraccion.pieza P x {e}) 1 = dx x 0 e := by
  have H : AnalyticAt ℂ (fun z => Complex.exp (P 0-P z)) 0 :=
    (analyticAt_const.sub W.accionA).cexp
  have h : ReinasExtraccion.pieza P x {e} = fun z =>
      (x e z - x e 0) * Complex.exp (P 0-P z) := by
    funext z
    simp [ReinasExtraccion.pieza,cambio]
  have hs : AnalyticAt ℂ (fun z => x e z - x e 0) 0 :=
    (W.pesos e he).sub analyticAt_const
  rw [h,jetProducto hs H,Finset.sum_range_succ]
  have e1 : jet (fun z => x e z - x e 0) 1 = dx x 0 e := by
    rw [jetSig _ 0,jetCero,dslope_same]
    exact ((W.pesos e he).differentiableAt.hasDerivAt.sub_const (x e 0)).deriv
  simp only [sum_range_one,Nat.sub_zero,Nat.sub_self,jetCero,e1,sub_self,zero_mul,zero_add,
    Complex.exp_zero,mul_one]

theorem parInicial (H : FondoAxial U L R C s) (W : Camino U L R x P) (F : ℕ → ℂ) :
    jet (fuente U L R x P F) 1 = -parOrdenado U L R (dx x 0) F := by
  let q := fun Y z => ReinasExtraccion.pieza P x Y z * bloque U L R x F Y z
  have hq : ∀ Y ∈ juegos U L, AnalyticAt ℂ (q Y) 0 :=
    fun Y hY => (unAtomo W hY).mul (regularBloque W F Y)
  change jet (fun z => -(∑ Y ∈ juegos U L, q Y z)) 1 = _
  have eq : (fun z => -(∑ Y ∈ juegos U L, q Y z)) =
      (fun z => (-1:ℂ)*(∑ Y ∈ juegos U L, q Y z)) := by funext z;rw [neg_one_mul]
  rw [eq,jetEscala (-1) (Finset.analyticAt_sum (f:=q) _ hq),ReinasExtraccion.jetFinito _ _ hq,
      neg_one_mul,neg_inj]
  have red : ∑ Y ∈ juegos U L, jet (q Y) 1 =
      ∑ Y ∈ (juegos U L).filter (fun T => T.card=1), jet (q Y) 1 := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro Y hY h
    have hn : Y.card ≠ 1 := fun he => h (mem_filter.mpr ⟨hY,he⟩)
    rcases Y.eq_empty_or_nonempty with he | hpos
    · subst Y
      have hz : q ∅ = fun _ => 0 := by funext z; simp [q,bloque,sinVetos H]
      rw [hz,jetNulo]
    have h2 : 1 < Y.card := by have := card_pos.mpr hpos; omega
    dsimp only [q]
    rw [jetProducto (unAtomo W hY) (regularBloque W F Y)]
    refine sum_eq_zero fun i hi => ?_
    rw [anulaPieza W.accionA
      (fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hY)).1 he))
      i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) h2),zero_mul]
  rw [red]
  symm
  refine sum_bij (fun a _ => ({a} : Atomos)) ?_ ?_ ?_ ?_
  · exact fun a ha => mem_filter.mpr ⟨uno H ha,card_singleton a⟩
  · exact fun _ _ _ _ h => singleton_injective h
  · intro Y hY
    obtain ⟨hy,hc⟩ := mem_filter.mp hY
    obtain ⟨a,rfl⟩ := card_eq_one.mp hc
    exact ⟨a,(seleccionCabe (enJuegos.mp hy)).1 (mem_singleton_self _),rfl⟩
  · intro a ha
    dsimp only [q]
    rw [jetProducto (unAtomo W (uno H ha)) (regularBloque W F {a}),
      Finset.sum_range_succ,leeAtomo W ha]
    simp [jetCero,ReinasExtraccion.pieza,cambio,bloque,cuentaFila]

theorem segundoExacto (H : FondoAxial U L R C s) (W : Camino U L R x P)
    (r : ℝ) (h : ℕ) :
    2 * bruta U L x P (cuentaFila R) r 2 h =
      ((2*r)^2) • (-parOrdenado U L R (dx x 0) (indicador h)) := by
  have e := unOrdenMenos H W r 1 h
  rw [parInicial H W] at e
  simpa only [Nat.cast_one,one_add_one_eq_two] using e

end
end ReinasFibras.Insercion
