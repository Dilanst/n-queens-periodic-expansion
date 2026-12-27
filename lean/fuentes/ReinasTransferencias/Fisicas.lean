import ReinasTransferencias.Origen
import ReinasTransferencias.Brecha
import ReinasTransferencias.Radio
/-! Identificación de la rama por restricción al soporte vivo. -/
namespace ReinasTransferencias.Fisicas
open ReinasNudos ReinasFisica.Coordenadas ReinasCatalogo ReinasCatalogo.Masa
open ReinasDiscos.Ancla ReinasFisica ReinasExtraccion
open Finset Filter Metric Matrix
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 2700

variable {s k : ℕ} {b a c C R ρ : ℝ} {x : E s} {A : Disco.Mat s}
    {e : Lado k → Lado s} {Y : Fin k → Fin k → ℝ}

theorem reduce (hi : Function.Injective e) (hw : Bloque.carga e (viva x))
    (he : ∀ i j, A (e i) (e j) = Canonico.axial Y i j) (z : ℂ) :
    (Disco.den x A z).det = (1 + z • Canonico.axial Y).det := by
  let L : Matrix (Lado s) (Lado k) ℂ := Matrix.of fun i j => A i (e j)
  let J : Matrix (Lado k) (Lado s) ℂ := Matrix.of fun i j => if j = e i then 1 else 0
  have hL : L * J = Disco.base x A := by
    ext i j
    rw [Disco.base,Matrix.mul_diagonal]
    simp only [L,J,Matrix.mul_apply,Matrix.of_apply]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨l,rfl⟩ := hj
      simp [hi.eq_iff,hw.1]
    · have ht (l) : j ≠ e l := fun h => hj ⟨l,h.symm⟩
      simp [ht,hw.2 _ hj]
  have hJ : J * L = Canonico.axial Y := by
    ext i j
    simp [L,J,Matrix.mul_apply,he]
  rw [Disco.den,← hL,← Matrix.smul_mul,Matrix.det_one_add_mul_comm,Matrix.mul_smul,hJ]

theorem axial (Y : Fin k → Fin k → ℝ) (z : ℂ) :
    (1 + z • Canonico.axial Y).det = ReinasDiscos.Ancla.determinante Y z := by
  let D := ReinasDiscos.Ancla.axial Y
  have h : 1 + z • Canonico.axial Y =
      Matrix.fromBlocks 1 (z • D) (z • Dᴴ) 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks,Matrix.one_apply,D,Canonico.axial,ReinasDiscos.Ancla.axial]
  rw [h,Matrix.det_fromBlocks_one₁₁,smul_mul_assoc,mul_smul_comm,smul_smul,← sq]
  rfl

theorem modo (hn : ∀ z : ℂ, ‖z‖ ≤ R → ReinasDiscos.Ancla.determinante Y z ≠ 0)
    (hR : 0 < R) (i : Fin k) : R^2*ReinasDiscos.Ancla.modo Y i < 1 := by
  let r := ReinasDiscos.Ancla.modo Y i
  change R^2*r < 1
  by_contra! h
  have hr : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le h) (sq_nonneg R)
  let t := Real.sqrt r⁻¹
  have ht : t^2 = r⁻¹ := Real.sq_sqrt (by positivity)
  have ht' : t ≤ R := by
    apply le_of_sq_le_sq _ hR.le
    rw [ht,inv_eq_one_div,div_le_iff₀ hr]
    exact h
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hv := hn (t:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0];exact ht')
  rw [productoModos] at hv
  apply hv
  apply Finset.prod_eq_zero (mem_univ i)
  change 1 - (t:ℂ)^2*(r:ℂ) = 0
  rw [← Complex.ofReal_pow,ht,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast hr.ne'),sub_self]

theorem interior {P : Disco.BloqueBase s c C ρ} (D : Paso.Logaritmo P b a R)
    (hx : x ∈ ball (0:E s) (c*s)) (hR : 0 < R) (hg : R*ρ < 1)
    (hi : Function.Injective e) (hw : Bloque.carga e (viva x))
    (he : ∀ i j, P.A x (e i) (e j) = Canonico.axial Y i j) :
    Set.EqOn (D.F x) (logRaiz Y) (closedBall 0 R) := by
  have hd (z : ℂ) : (Disco.den x (P.A x) z).det =
      ReinasDiscos.Ancla.determinante Y z := (reduce hi hw he z).trans (axial Y z)
  have hn (z : ℂ) (hz : ‖z‖ ≤ R) : ReinasDiscos.Ancla.determinante Y z ≠ 0 := by
    rw [← hd]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Disco.unidad (P.operador x hx) hg hz)).ne_zero
  have hl (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) (i : Fin k) :
      1 - z^2 * (ReinasDiscos.Ancla.modo Y i:ℂ) ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (modoNoNeg Y i)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z)
      (mem_closedBall_zero_iff.mp hz) 2) (modoNoNeg Y i)).trans_lt (modo hn hR i)
  have hlr : AnalyticOnNhd ℂ (logRaiz Y) (closedBall (0:ℂ) R) := by
    intro z hz
    unfold logRaiz
    apply AnalyticAt.fun_div _ analyticAt_const (by norm_num : (2:ℂ) ≠ 0)
    apply AnalyticAt.neg
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.fun_sub ((analyticAt_id.fun_pow 2).fun_mul analyticAt_const)).clog (hl z hz i)
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) R := mem_closedBall_self hR.le
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (D.enD x hx) hlr
    (convex_closedBall (0:ℂ) R).isPreconnected h0
  have cerca (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
      ∀ᶠ z in 𝓝 (0:ℂ), Complex.log (Complex.exp (-2*g z)) = -2*g z := by
    have hc : ContinuousAt (fun z => ‖(-2:ℂ)*g z‖) 0 :=
      (continuousAt_const.mul hg.continuousAt).norm
    filter_upwards [hc.eventually (gt_mem_nhds (show ‖(-2:ℂ)*g 0‖ < Real.pi by
      rw [h0,mul_zero,norm_zero];exact Real.pi_pos))] with z hz
    have hh := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
    exact Complex.log_exp hh.1 hh.2.le
  filter_upwards [cerca _ (D.enD x hx 0 h0) (D.cero x hx),
    cerca _ (hlr 0 h0) (by simp [logRaiz]), D.identidad x hx 0 h0,
    closedBall_mem_nhds (0:ℂ) hR] with z hz hz' hz'' hz₁
  have eq : Complex.exp (-2*logRaiz Y z) = ReinasDiscos.Ancla.determinante Y z := by
    rw [logRaiz,show ∀ u : ℂ, -2 * (-u/2) = u from fun u => by ring,Complex.exp_sum,productoModos]
    exact Finset.prod_congr rfl (fun i _ => Complex.exp_log (Complex.slitPlane_ne_zero (hl z hz₁ i)))
  apply mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0)
  rw [← hz,← hz',hz'',hd,eq]

/- Fuera del disco el formato antiguo pide una función total. Esta
unicidad depende del polinomio, no del orden de los índices vivos. -/
theorem mismos {ι η : Type} (u : ι → ℂ) (v : η → ℂ) (g : ℂ → ℂ) (hg : g 0 = 0)
    (I : Finset ι) (J : Finset η)
    (h : ∀ t : ℂ, ∏ i ∈ I, (1-t*u i) = ∏ j ∈ J, (1-t*v j)) :
    ∑ i ∈ I, g (u i) = ∑ j ∈ J, g (v j) := by
  classical
  induction I using Finset.induction_on generalizing J with
  | empty =>
    rw [sum_empty]
    symm
    apply sum_eq_zero
    intro j hj
    by_cases hv : v j = 0
    · exact (congrArg g hv).trans hg
    have h0 := h (v j)⁻¹
    rw [prod_empty,prod_eq_zero hj (by rw [inv_mul_cancel₀ hv,sub_self])] at h0
    exact (one_ne_zero h0).elim
  | @insert i I hi ih =>
    by_cases hu : u i = 0
    · rw [sum_insert hi,hu,hg,zero_add]
      exact ih J (fun t => by simpa [hi,hu] using h t)
    have h0 := h (u i)⁻¹
    rw [prod_insert hi,inv_mul_cancel₀ hu,sub_self,zero_mul] at h0
    obtain ⟨j,hj,hv⟩ := Finset.prod_eq_zero_iff.mp h0.symm
    have eq : v j = u i := by
      have he := (sub_eq_zero.mp hv).symm
      apply mul_left_cancel₀ (inv_ne_zero hu)
      exact he.trans (inv_mul_cancel₀ hu).symm
    rw [sum_insert hi,← add_sum_erase J _ hj,eq]
    congr 1
    refine ih (J.erase j) ?_
    let f (S : Finset η) (t : ℂ) := ∏ l ∈ S, (1-t*v l)
    have ha : AnalyticOnNhd ℂ (fun t : ℂ => ∏ l ∈ I, (1-t*u l)) Set.univ := by
      intro t _
      apply Finset.analyticAt_prod
      exact fun l _ => analyticAt_const.fun_sub (analyticAt_id.fun_mul analyticAt_const)
    have hb : AnalyticOnNhd ℂ (f (J.erase j)) Set.univ := by
      intro t _
      apply Finset.analyticAt_prod
      exact fun l _ => analyticAt_const.fun_sub (analyticAt_id.fun_mul analyticAt_const)
    have hne : ∀ᶠ t : ℂ in 𝓝 0, 1 - t*u i ≠ 0 :=
      (show ContinuousAt (fun t : ℂ => 1 - t*u i) 0 by fun_prop).eventually_ne (by simp)
    have hp : (fun t : ℂ => ∏ l ∈ I, (1-t*u l)) =ᶠ[𝓝 0] f (J.erase j) := by
      filter_upwards [hne] with t ht
      have h' := h t
      rw [prod_insert hi,← mul_prod_erase J _ hj,eq] at h'
      exact mul_left_cancel₀ ht h'
    exact fun t => ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ
      (Set.mem_univ 0) hp (Set.mem_univ t)

theorem mismaRama {l : ℕ} {V : Fin l → Fin l → ℝ} (h : ∀ z : ℂ,
    ReinasDiscos.Ancla.determinante Y z = ReinasDiscos.Ancla.determinante V z) :
    logRaiz Y = logRaiz V := by
  funext z
  unfold logRaiz
  have hh := mismos (fun i => (ReinasDiscos.Ancla.modo Y i:ℂ))
    (fun i => (ReinasDiscos.Ancla.modo V i:ℂ))
    (fun r => Complex.log (1-z^2*r)) (by simp) univ univ (fun t => by
      have sqt : ∃ a : ℂ, a^2 = t := by
        by_cases ht : t = 0
        · exact ⟨0,by simp [ht]⟩
        · exact ⟨Complex.exp (Complex.log t/2),by
            rw [sq,← Complex.exp_add,add_halves,Complex.exp_log ht]⟩
      obtain ⟨a,ha⟩ := sqt
      have he := h a
      rw [productoModos,productoModos,ha] at he
      exact he)
  exact congrArg (fun t : ℂ => -t/2) hh

def Admite (x : E s) (A : Disco.Mat s) (g : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (Y : Fin k → Fin k → ℝ), g = logRaiz Y ∧
    ∀ z : ℂ, (Disco.den x A z).det = ReinasDiscos.Ancla.determinante Y z

def prolonga (x : E s) (A : Disco.Mat s) : ℂ → ℂ :=
  if h : ∃ g, Admite x A g then Classical.choose h else 0

theorem fuera (hi : Function.Injective e) (hw : Bloque.carga e (viva x))
    (he : ∀ i j, A (e i) (e j) = Canonico.axial Y i j) : prolonga x A = logRaiz Y := by
  have hd (z : ℂ) := (reduce hi hw he z).trans (axial Y z)
  have hh : ∃ g, Admite x A g := ⟨_,k,Y,rfl,hd⟩
  rw [prolonga,dif_pos hh]
  obtain ⟨l,V,heq,hv⟩ := Classical.choose_spec hh
  exact heq.trans (mismaRama (fun z => (hv z).symm.trans (hd z)))

end
end ReinasTransferencias.Fisicas

/-! De la clase inicial al mismo disco para toda la familia de menores. -/
namespace ReinasTransferencias.Union
open ReinasNudos ReinasFisica ReinasFisica.Newton ReinasFisica.Fisico ReinasFisica.Coordenadas
open ReinasCatalogo ReinasCatalogo.Masa ReinasExtraccion
open Finset Filter Metric
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2700

variable {s k : ℕ} {C γ δ ρ c σ : ℝ} {T : Finset (Sit s)}
    {M : Fin s → Fin s → ℝ} {ζ b a R r : ℝ}
    {x : E s} {P : Disco.BloqueBase s c C ρ}

theorem cubierta (hM : Newton.Datos M C γ) (hr : Radios C γ c δ) (hc : c ≤ 1/2)
    {u v : Campo s} (h : Centro.Campos M u v c δ)
    (hσ : ‖ReinasDiscos.Ancla.axial M‖ ≤ σ)
    (hρ : σ + 8*Centro.coste C*Real.sqrt c + 2*Brecha.error C c δ ≤ ρ) :
    ∀ x ∈ ball (0:E s) (c*s), ‖Disco.sim x (Centro.bloque M u v x)‖ ≤ ρ := by
  intro y hy
  have hp := zero_lt_one.trans_le hM.capacidad
  have hz : 0 ≤ Centro.coste C := by unfold Centro.coste; positivity
  refine le_trans (Brecha.operador hM.pos hr.c0.le hc hy hz ?_ (Origen.original hσ)
    (Origen.diferencia hM hr hc h hy)) hρ
  intro i j
  have h0 : ‖(0:ℂ)‖ ≤ Centro.coste C/s := by rw [norm_zero]; positivity
  rcases i with i|i <;> rcases j with j|j
  · exact h0
  · exact Centro.cota hM hr hc h hy i j
  · exact Centro.cota hM hr hc h hy j i
  · exact h0

def extension (D : Paso.Logaritmo P b a r) (x : E s) (z : ℂ) :=
  if ‖z‖ ≤ r then D.F x z else Fisicas.prolonga x (P.A x) z

theorem vecindad (D : Paso.Logaritmo P b a r) {z : ℂ} (hz : ‖z‖ < r) (x : E s) :
    D.F x =ᶠ[𝓝 z] extension D x := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  rw [extension,if_pos (show ‖y‖ ≤ r from (show ‖y‖ < r from hy).le)]

def ajusta (D : Paso.Logaritmo P b a r) (hR : 1 ≤ R) (hr : R < r)
    (hb : 0 < b) (ha : a ≤ R) : Paso.Logaritmo P b a R where
  F := extension D
  DB := D.DB
  cero := by
    intro y hy
    rw [extension,if_pos (by rw [norm_zero]; linarith),D.cero y hy]
  identidad := by
    intro y hy z hz
    have hz' := (mem_closedBall_zero_iff.mp hz).trans_lt hr
    filter_upwards [D.identidad y hy z (mem_closedBall_zero_iff.mpr hz'.le),
      vecindad D hz' y] with w hw hw'
    exact (congrArg (fun u => Complex.exp (-2*u)) hw'.symm).trans hw
  enD := by
    intro y hy z hz
    have hz' := (mem_closedBall_zero_iff.mp hz).trans_lt hr
    exact (D.enD y hy z (mem_closedBall_zero_iff.mpr hz'.le)).congr (vecindad D hz' y)
  uno := by
    simp only [extension,if_pos (show ‖(1:ℂ)‖ ≤ r by rw [norm_one];exact hR.trans hr.le)]
    exact D.uno
  banda := D.banda
  evalua := by
    intro y hy t
    rw [extension,if_pos ((Rama.magnitud hb ha t).trans hr.le)]
    exact D.evalua y hy t

theorem coincide (D : Paso.Logaritmo P b a r) (hr : 0 < r) (hg : r*ρ < 1)
    (hx : x ∈ ball (0:E s) (c*s)) {e : Lado k → Lado s} {Y : Fin k → Fin k → ℝ}
    (hi : Function.Injective e) (hw : Bloque.carga e (viva x))
    (he : ∀ i j, P.A x (e i) (e j) = Canonico.axial Y i j) :
    (fun z => Complex.exp (extension D x z)) = ReinasDiscos.Ancla.raiz Y := by
  funext z
  rw [extension,ReinasDiscos.Ancla.raiz]
  split
  · next hz =>
      rw [Fisicas.interior D hx hr hg hi hw he (mem_closedBall_zero_iff.mpr hz)]
  · rw [Fisicas.fuera hi hw he]

theorem amplia (hg : R*ρ < 1) : ∃ r, R < r ∧ r*ρ < 1 := by
  have hc : ContinuousAt (fun t : ℝ => t*ρ) R := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] R, t*ρ < 1 := (hc.eventually (gt_mem_nhds hg)).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t in 𝓝[>] R, R < t from self_mem_nhdsWithin).and h).exists

theorem completa (hb : 0 < b) (ha : a ≤ R) (hR : 1 ≤ R) (hg : R*ρ < 1)
    (hσ : ‖ReinasDiscos.Ancla.axial M‖ ≤ σ) (hz : ζ ≤ c)
    (hρ : σ + 8*Centro.coste C*Real.sqrt c + 2*Brecha.error C c δ ≤ ρ) :
    ReinasNudos.Fisica.Pendiente T M C γ ζ c δ b a R ρ := by
  intro hM hr hc u v h
  let ho := cubierta hM hr hc h hσ hρ
  let P := Centro.paquete hM hr hc h ho
  obtain ⟨r,hl,hrho⟩ := amplia hg
  have hr' := hR.trans hl.le
  have hpos := zero_lt_one.trans_le hr'
  obtain ⟨D⟩ := Rama.existe P hb (ha.trans hl.le) hr' hrho
  refine ⟨ho,ajusta D hR hl hb ha,?_,?_⟩
  · have hs := hM.pos
    have hc' := hr.c0
    have hw : Bloque.carga id (viva (0:E s)) := by
      constructor
      · intro i;cases i <;> simp [viva,eje]
      · intro i hi;exact (hi ⟨i,rfl⟩).elim
    refine coincide D hpos hrho (x := (0:E s)) (Y := M) (mem_ball_self (by positivity)) Function.injective_id hw ?_
    intro i j
    change Centro.bloque M u v 0 i j = _
    rw [Centro.inicio hM.pos h]
  intro U _ hu hh
  have ht := hh.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
  have hx : borra U ∈ ball (0:E s) (c*s) :=
    mem_ball_zero_iff.mpr ((ReinasFisica.Coordenadas.tam U).trans_lt ht)
  exact coincide D hpos hrho (Y := Vivos.matriz M u v hu) hx (Bloque.inyectivo hu) (Bloque.supervivencia hu)
    (Centro.menor h hu ht)

theorem transferencia {C₀ : ℝ} (hC : 1 ≤ C₀) (hs : σ < 1) :
    ∃ t B d : ℝ, 0 < t ∧ 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ) (ζ : ℝ), ζ ≤ t → ReinasNexos.Escala.Equilibrio T C₀ σ M u v →
        Matriz.DesdeCuatro →
          ReinasFisica.Enlace.Fisica T M C₀ σ ζ B d ∧ ReinasRetorno.Menores.HayCarta T M ζ B d := by
  obtain ⟨b,a,R,c,δ,hb,_,ha,hR,_,hg,hr,_,h⟩ := ReinasNudos.Fisica.transferencia hC hs
  obtain ⟨w,hw,hw',hρ⟩ := Brecha.radio hs C₀ c δ
  obtain ⟨hr',B,d,hB,hd,hf⟩ := h w hw hw'
  refine ⟨w*c,B,d,hr'.c0,hB,hd,?_⟩
  filter_upwards [hf] with s hn
  intro T M u v ζ hz he h4
  exact hn T M u v ζ hz he (completa hb hR.le (ha.trans hR).le hg he.1.operador hz hρ) h4

end
end ReinasTransferencias.Union

