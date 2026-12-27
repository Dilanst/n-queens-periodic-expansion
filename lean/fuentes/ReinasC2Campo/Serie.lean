import ReinasC2Gamma.Carta
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exponenciación de la serie centrada. La convolución escalar controla
tanto las evaluaciones con signo como la mayorante de precios. -/
namespace ReinasC2Campo.Serie
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

def prod (u v : ℕ → ℝ) (n : ℕ) := ∑ p ∈ antidiagonal n, u p.1 * v p.2

def pot (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => if n = 0 then 1 else 0
  | k+1 => prod u (pot u k)

def serie (u : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), pot u k n / (k.factorial:ℝ)

variable {u v : ℕ → ℝ} {x : ℝ}

theorem triangulo (hz : u 0 = 0) {n k : ℕ} (h : n < k) : pot u k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pot,prod]
    refine sum_eq_zero fun p hp => ?_
    have h' : p.1 + p.2 = n := mem_antidiagonal.mp hp
    by_cases e : p.1 = 0
    · rw [e,hz,zero_mul]
    · rw [ih (show p.2 < k by omega),mul_zero]

theorem positivo (hu : 0 ≤ u) (k : ℕ) : 0 ≤ pot u k := by
  induction k with
  | zero => intro n; simp only [pot,Pi.zero_apply]; split <;> norm_num
  | succ k ih =>
    intro n
    rw [pot,prod]
    exact sum_nonneg fun p _ => mul_nonneg (hu p.1) (ih p.2)

theorem domina (hu : ∀ n, |u n| ≤ v n) (k n : ℕ) : |pot u k n| ≤ pot v k n := by
  induction k generalizing n with
  | zero => simp only [pot]; split <;> simp
  | succ k ih =>
    rw [pot,pot,prod,prod]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hu _) (ih _) (abs_nonneg _) ((abs_nonneg _).trans (hu _))

theorem sumaPot (hu : HasSum u x) (k : ℕ) : HasSum (pot u k) (x^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h := hasSum_single (f:=pot u 0) 0 (fun i hi => by simp [pot,hi])
    simpa [pot] using h
  | succ k ih =>
    rw [pow_succ',pot]
    have h := summable_sum_mul_antidiagonal_of_summable_norm'
      hu.summable.norm hu.summable ih.summable.norm ih.summable
    apply h.hasSum_iff.mpr
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      hu.summable.norm ih.summable.norm,hu.tsum_eq,ih.tsum_eq]

theorem expReal (a : ℝ) :
    HasSum (fun k : ℕ => a^k / (k.factorial:ℝ)) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ a

def tabla (u : ℕ → ℝ) (p : ℕ × ℕ) := pot u p.1 p.2 / (p.1.factorial:ℝ)

theorem absTabla (hv : 0 ≤ v) (hs : HasSum v x) : Summable (tabla v) := by
  apply (summable_prod_of_nonneg (f:=tabla v) (fun p =>
    div_nonneg (positivo hv _ _) (by positivity))).mpr
  refine ⟨fun k => ((sumaPot hs k).div_const k.factorial).summable, ?_⟩
  exact (expReal x).summable.congr fun k => ((sumaPot hs k).div_const k.factorial).tsum_eq.symm

theorem tablaSum (hu : Summable u) : Summable (tabla u) := by
  have hs := absTabla (v:=fun j => ‖u j‖) (fun j => norm_nonneg _) hu.norm.hasSum
  refine .of_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_)
  rw [Real.norm_eq_abs,tabla,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.1.factorial)]
  exact div_le_div_of_nonneg_right (domina (fun j => (Real.norm_eq_abs (u j)).ge) _ _)
    (by positivity)

theorem exponente (hz : u 0 = 0) (hu : HasSum u x) :
    HasSum (serie u) (Real.exp x) := by
  have h := tablaSum hu.summable
  have ht : ∀ n, (∑' k, tabla u (k,n)) = serie u n := by
    intro n
    apply tsum_eq_sum
    intro k hk
    simp only [mem_range,not_lt] at hk
    rw [tabla,triangulo hz (show n < k by omega),zero_div]
  have hs : ∀ k, (∑' n, tabla u (k,n)) = x^k / k.factorial :=
    fun k => ((sumaPot hu k).div_const k.factorial).tsum_eq
  have he : (∑' p, tabla u p) = Real.exp x := by
    rw [h.tsum_prod]
    simp_rw [hs]
    exact (expReal x).tsum_eq
  let e := Equiv.prodComm ℕ ℕ
  have hg : HasSum (tabla u) (Real.exp x) := h.hasSum_iff.mpr he
  have g : HasSum (fun p : ℕ × ℕ => tabla u (p.2,p.1)) (Real.exp x) :=
    (e.hasSum_iff.mpr hg : HasSum (tabla u ∘ e) (Real.exp x))
  exact g.prod_fiberwise fun n =>
    (h.prod_symm.prod_factor n).hasSum_iff.mpr (ht n)

theorem serie0 (u : ℕ → ℝ) : serie u 0 = 1 := by simp [serie,pot]

theorem serie1 (h : u 1 = 0) : serie u 1 = 0 := by
  simp [serie,sum_range_succ,pot,prod]
  apply sum_eq_zero
  intro p hp
  have he : p.1 + p.2 = 1 := mem_antidiagonal.mp hp
  split <;> simp_all

theorem seriePos (hu : 0 ≤ u) (n : ℕ) : 0 ≤ serie u n :=
  sum_nonneg fun k _ => div_nonneg (positivo hu _ _) (by positivity)

theorem radio (u : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    serie u n * r^n = serie (fun i => u i * r^i) n := by
  have aux (k n : ℕ) : pot u k n * r^n = pot (fun i => u i * r^i) k n := by
    induction k generalizing n with
    | zero => by_cases h : n = 0 <;> simp [pot,h]
    | succ k ih =>
      rw [pot,pot,prod,prod,sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [← ih,← mem_antidiagonal.mp hp,pow_add]
      ring
  rw [serie,serie,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← aux]
  ring

theorem precio {r x C : ℝ} (hu : 0 ≤ u) (hz : u 0 = 0) (hr : 0 ≤ r)
    (hs : HasSum (fun i => u i * r^i) x) (hc : x ≤ C) (n : ℕ) :
    (∑ i ∈ Icc 2 n, serie u i * r^i) ≤ Real.exp C := by
  simp_rw [radio]
  have h := exponente (u:=fun i => u i * r^i) (by simp [hz]) hs
  exact (h.summable.sum_le_tsum _ (fun i _ =>
    seriePos (fun i => mul_nonneg (hu i) (pow_nonneg hr i)) i)).trans
    (h.tsum_eq.le.trans (Real.exp_le_exp.mpr hc))

theorem centrada (h0 : u 0 = 0) (h1 : u 1 = 0) (hu : HasSum u x) :
    Tendsto (fun n => 1 + ∑ l ∈ Icc 2 n, serie u l) atTop (𝓝 (Real.exp x)) := by
  have h := (exponente h0 hu).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (∑ i ∈ range (n+1), serie u i) = _
  have hI : Icc 2 n = Ico 2 (n+1) := by ext; simp [Nat.lt_succ_iff]
  rw [hI,sum_Ico_eq_sub _ (by omega)]
  have he : (∑ i ∈ range 2, serie u i) = 1 := by
    simp [sum_range_succ,serie0 u,serie1 h1]
  rw [he]
  ring

end
end ReinasC2Campo.Serie



/-! Coeficientes por palabras. Los pesos se multiplican en la misma cara.
Se mantiene el orden interno de cada factor al concatenar, sin multiplicar
el precio por el número de sitios o por un factorial de simetrización. -/
namespace ReinasC2Campo.Palabra
open Finset ReinasUnion.Norma ReinasCierreDos ReinasC2Paso
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2500

abbrev Coef (τ κ : Type) := (n : ℕ) → (Fin n → τ) → Finset κ → ℝ

variable {s : ℕ} {τ κ : Type} {A : Finset κ} {r : κ → Fin s} {d : ℕ}
    {u v : Coef τ κ} {a b : ℕ → ℝ}

def Acota (A : Finset κ) (r : κ → Fin s) (d : ℕ) (u : Coef τ κ) (a : ℕ → ℝ) : Prop :=
  0 ≤ a ∧ ∀ n i, precio A r d (u n i) ≤ a n

def une (u v : Coef τ κ) {m k n : ℕ} (h : m+k=n)
    (i : Fin n → τ) (Y : Finset κ) :=
  u m (fun j => i (Fin.cast h (Fin.castAdd k j))) Y *
  v k (fun j => i (Fin.cast h (Fin.natAdd m j))) Y

def conv (u v : Coef τ κ) : Coef τ κ := fun n i Y =>
  ∑ p ∈ (antidiagonal n).attach, une u v (mem_antidiagonal.mp p.2) i Y

def pot (u : Coef τ κ) : ℕ → Coef τ κ
  | 0 => fun n _ _ => if n = 0 then 1 else 0
  | k+1 => conv u (pot u k)

def exp (u : Coef τ κ) : Coef τ κ :=
  fun n i Y => ∑ k ∈ range (n+1), (k.factorial:ℝ)⁻¹ * pot u k n i Y

theorem conv_precio (hu : Acota A r d u a) (hv : Acota A r d v b) :
    Acota A r d (conv u v) (Serie.prod a b) := by
  refine ⟨fun n => by unfold Serie.prod; exact sum_nonneg (fun p _ => mul_nonneg (hu.1 _) (hv.1 _)), ?_⟩
  intro n i
  unfold conv Serie.prod
  refine (Centrado.lineal A r d (antidiagonal n).attach
    (fun p => une u v (mem_antidiagonal.mp p.2) i)).trans ?_
  rw [← sum_attach (antidiagonal n) (fun p => a p.1 * b p.2)]
  refine sum_le_sum fun p _ => ?_
  unfold une
  exact (producto A r d _ _).trans
    (mul_le_mul (hu.2 _ _) (hv.2 _ _) (pago _ _ _ _) (hu.1 _))

theorem pot_precio (hu : Acota A r d u a) (k : ℕ) :
    Acota A r d (pot u k) (Serie.pot a k) := by
  induction k with
  | zero =>
    refine ⟨Serie.positivo hu.1 _,fun n i => ?_⟩
    simp only [pot,Serie.pot,Centrado.cte]
    split <;> simp
  | succ k ih => exact conv_precio hu ih

theorem exp_precio (hu : Acota A r d u a) :
    Acota A r d (exp u) (Serie.serie a) := by
  refine ⟨Serie.seriePos hu.1,fun n i => ?_⟩
  refine (Centrado.lineal A r d (range (n+1))
    (fun k Y => (k.factorial:ℝ)⁻¹ * pot u k n i Y)).trans ?_
  refine sum_le_sum fun k _ => ?_
  rw [Derivada.homogenea,abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹),
      div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((pot_precio hu k).2 n i) (by positivity)

variable [Fintype τ] (z : τ → ℝ) (Y : Finset κ)

def eval (z : τ → ℝ) (Y : Finset κ) (u : Coef τ κ) (n : ℕ) :=
  ∑ i, u n i Y * ∏ j, z (i j)

theorem une_eval (u v : Coef τ κ) {m k n : ℕ} (h : m+k=n) :
    (∑ i, une u v h i Y * ∏ j, z (i j)) = eval z Y u m * eval z Y v k := by
  subst n
  let F := fun i : (Fin m → τ) × (Fin k → τ) =>
    (u m i.1 Y * ∏ j, z (i.1 j)) * (v k i.2 Y * ∏ j, z (i.2 j))
  trans ∑ p, F p
  · apply Fintype.sum_equiv (Fin.appendEquiv m k).symm
    intro i
    rw [Fin.prod_univ_add]
    change (u m (fun j => i (Fin.castAdd k j)) Y * v k (fun j => i (Fin.natAdd m j)) Y) * _ = (u m (fun j => i (Fin.castAdd k j)) Y * ∏ j, z (i (Fin.castAdd k j))) * (v k (fun j => i (Fin.natAdd m j)) Y * ∏ j, z (i (Fin.natAdd m j)))
    ring
  · rw [Fintype.sum_prod_type]
    simp only [eval,F,sum_mul,mul_sum]
    rw [sum_comm]

theorem conv_eval (u v : Coef τ κ) :
    eval z Y (conv u v) = Serie.prod (eval z Y u) (eval z Y v) := by
  funext n
  rw [eval,Serie.prod,← sum_attach (antidiagonal n)
    (fun p => eval z Y u p.1 * eval z Y v p.2)]
  simp only [conv,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => une_eval z Y u v (mem_antidiagonal.mp p.2)

theorem pot_eval (u : Coef τ κ) (k : ℕ) :
    eval z Y (pot u k) = Serie.pot (eval z Y u) k := by
  induction k with
  | zero =>
    funext n
    by_cases h : n = 0
    · subst n
      simp [eval,pot,Serie.pot]
    · simp [eval,pot,Serie.pot,h]
  | succ k ih => rw [pot,Serie.pot,conv_eval,ih]

theorem exp_eval (u : Coef τ κ) :
    eval z Y (exp u) = Serie.serie (eval z Y u) := by
  funext n
  rw [eval,Serie.serie]
  simp only [exp,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← pot_eval z Y u k,eval,div_eq_inv_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

end
end ReinasC2Campo.Palabra



/-! Paso de la expansión logarítmica del campo a la serie física.
Sólo se consulta el potencial en la unión compatible, nunca en una
elección de componentes que dependa de la cara Y. -/
namespace ReinasC2Campo.Inclinada
open Finset Filter Topology ReinasCierreDos ReinasUnion ReinasExtraccion
open ReinasNexos ReinasRecorte ReinasC2Paso ReinasEmpareja
open ReinasUnion.Norma (precio)
open ReinasUnion.Actividad (choque)
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open ReinasC2Avance
open ReinasC2Avance.Largos (h)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 2400
variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
  {M : Fin s → Fin s → ℝ} {d : ℕ} {a D₁ r₀ : ℝ}
  {x μ : Campo.Vector s} {f : Campo.Escalar s}
  {L : Campo.Vector s → Campo.Escalar s} {g : Campo.Vector s → Campo.Vector s}
  {H : Finset (Finset (Sitio s))}

theorem mismas (hh : H ∈ Centrado.familias (choque D) (piezas D A)) :
    H ∈ UnionFisica.grupos D A := by
  simpa only [UnionFisica.grupos,Oblicuas.vale,Centrado.familias,mem_filter] using hh

theorem prescripcion (hh : H ∈ Centrado.familias (choque D) (piezas D A))
    (i : Sitio s) : ∑ U ∈ H, Campo.t U i = Campo.t (unionDe H) i := by
  rw [UnionFisica.abre]
  by_cases hi : i ∈ H.biUnion id
  · obtain ⟨U,hu,hiU⟩ := mem_biUnion.mp hi
    rw [sum_eq_single_of_mem U hu]
    · simp [Campo.t,hi,show i ∈ U from hiU]
    intro V hv ne
    have hn : i ∉ V := fun h' => (mem_filter.mp (mismas hh)).2 V hv U hu ne
      ⟨i,h',i,hiU,Or.inl rfl⟩
    simp [Campo.t,hn]
  · rw [sum_eq_zero]
    · simp [Campo.t,hi]
    intro U hu
    have hiU : i ∉ U := fun h' => hi (mem_biUnion.mpr ⟨U,hu,h'⟩)
    simp [Campo.t,hiU]

theorem tamano (hh : H ∈ Centrado.familias (choque D) (piezas D A)) :
    (↑(unionDe H).card : ℝ) = h H := by
  have he (V : Finset (Sitio s)) : (V.card:ℝ) = ∑ i, Campo.t V i := by
    rw [← Campo.tam]
    exact sum_congr rfl fun i _ => abs_of_nonneg (by unfold Campo.t; split <;> norm_num)
  rw [he]
  simp_rw [← prescripcion hh]
  rw [sum_comm]
  exact sum_congr rfl fun U _ => (he U).symm

def delta (U : Finset (Sitio s)) (μ : Campo.Vector s) (Y : Finset (Sitio s))
    (i : Sitio s) := Campo.t U i - μ i Y

def logR (f : Campo.Escalar s) (L : Campo.Vector s → Campo.Escalar s)
    (g : Campo.Vector s → Campo.Vector s) (μ : Campo.Vector s) (U Y : Finset (Sitio s)) :=
  f U - L μ Y - ∑ i, g μ i Y * delta U μ Y i

theorem cancela (hh : H ∈ Centrado.familias (choque D) (piezas D A))
    (hf : Punto.fijoEn A (fun ξ => g (Campo.gas D A M ξ)) x)
    (f : Campo.Escalar s) (L : Campo.Vector s → Campo.Escalar s)
    {Y : Finset (Sitio s)} (hy : Y ⊆ A) :
    let μ := Campo.gas D A M x
    Real.exp (logR f L g μ (unionDe H) Y) =
      Real.exp (f (unionDe H)) * Real.exp (-(Campo.prima L x μ Y +
        ∑ U ∈ H, Campo.evalua x U Y)) := by
  dsimp only
  rw [← Real.exp_add]
  apply congrArg Real.exp
  have he : ∀ i, g (Campo.gas D A M x) i Y = x i Y := fun i => hf i Y hy
  unfold logR Campo.prima Campo.empareja Campo.evalua delta
  rw [sum_comm (s:=H)]
  simp_rw [he,← prescripcion hh,mul_sub,sum_sub_distrib]
  simp_rw [← mul_sum]
  ring

/-- Sólo se requieren coeficientes de la función escalar sin exponenciar.
El resto comienza en grado dos. -/
def Logaritmo (A : Finset (Sitio s)) (d : ℕ) (a r₀ D₁ : ℝ)
    (L : Campo.Vector s → Campo.Escalar s) (g : Campo.Vector s → Campo.Vector s)
    (μ : Campo.Vector s) (f : Campo.Escalar s) : Prop :=
  ∃ (u : Palabra.Coef (Sitio s) (Sitio s)) (w : ℕ → ℝ),
    Palabra.Acota A Prod.fst d u w ∧ w 0 = 0 ∧ w 1 = 0 ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ r₀*s →
      ∃ b, HasSum (fun i => w i * r^i) b ∧ b ≤ D₁*r^2/s) ∧
    ∀ U ⊆ A, ejesLibres U → (U.card:ℝ) ≤ a*s →
    ∀ Y ⊆ A, HasSum (Palabra.eval (delta U μ Y) Y u) (logR f L g μ U Y)

theorem cero {u : Palabra.Coef (Sitio s) (Sitio s)} {w : ℕ → ℝ}
    (hu : Palabra.Acota A Prod.fst d u w) {k : ℕ} (hk : w k = 0)
    (z : Sitio s → ℝ) {Y : Finset (Sitio s)} (hy : Y ⊆ A) :
    Palabra.eval z Y u k = 0 := by
  refine sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
  exact abs_nonpos_iff.mp (((Norma.evalua _ _ _ _ hy).trans (hu.2 k i)).trans_eq hk)

theorem aSerie (hf : Punto.fijoEn A (fun ξ => g (Campo.gas D A M ξ)) x)
    (hl : Logaritmo A d a r₀ D₁ L g (Campo.gas D A M x) f) :
    Radio.FisicaSerie D A M d D₁ a r₀ x (Campo.prima L x (Campo.gas D A M x)) f := by
  obtain ⟨u,w,hu,h0,h1,hb,hl⟩ := hl
  have hv := Palabra.exp_precio hu
  refine ⟨Palabra.exp u,Serie.serie w,?_,?_⟩
  · intro r hr ht
    obtain ⟨b,hs,hg⟩ := hb r hr ht
    exact ⟨fun n _ => ⟨hv.1 n,hv.2 n⟩,Serie.precio hu.1 h0 hr hs hg⟩
  intro H hh he ha Y hy
  have hz := hl (unionDe H) (UnionFisica.cubre (mismas hh)) he
    ((tamano hh).le.trans ha) Y hy
  rw [← cancela hh hf f L hy]
  have hc := Serie.centrada (cero hu h0 _ hy) (cero hu h1 _ hy) hz
  rw [← Palabra.exp_eval] at hc
  refine hc.congr fun n => ?_
  refine congrArg (fun t : ℝ => 1+t) (sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_)
  refine congrArg (fun t : ℝ => (Palabra.exp u l i Y)*t) (prod_congr rfl fun j _ => ?_)
  change Campo.t (unionDe H) (i j) - Campo.gas D A M x (i j) Y =
    (∑ U ∈ H, Campo.t U (i j)) - _
  rw [prescripcion hh]
  rfl

end
end ReinasC2Campo.Inclinada


/-! Las estimaciones se hacen sobre caras con la norma ponderada,
incluso en el camino que une dos medias. -/
namespace ReinasC2Campo.Gradiente
open Finset ReinasUnion.Norma ReinasCierreDos ReinasC2Paso
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2700
variable {s : ℕ} {A : Finset (Sitio s)} {d : ℕ} {B K : ℝ}
  {L : Campo.Vector s → Campo.Escalar s} {g : Campo.Vector s → Campo.Vector s}
  {μ ν : Campo.Vector s}

abbrev Hess (s : ℕ) := Campo.Vector s → Sitio s → Campo.Vector s

/-- La parte que hay que controlar al prolongar la carta. -/
structure Datos (A : Finset (Sitio s)) (d : ℕ) (B K : ℝ)
    (L : Campo.Vector s → Campo.Escalar s) (g : Campo.Vector s → Campo.Vector s)
    (H : Hess s) : Prop where
  base : ∀ Y ⊆ A, L 0 Y = 0
  lineal : ∀ i, precio A Prod.fst d (g 0 i) ≤ K
  segunda : ∀ μ, Campo.volumen A d μ ≤ 2*B → ∀ i j, precio A Prod.fst d (H μ i j) ≤ K
  recta : ∀ μ ν, Campo.volumen A d μ ≤ 2*B → Campo.volumen A d ν ≤ 2*B →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ Y ⊆ A,
    HasDerivAt (fun u => L (Derivada.recta μ ν u) Y)
      (Campo.empareja (g (Derivada.recta μ ν t)) (ν-μ) Y) t ∧
    ∀ i, HasDerivAt (fun u => g (Derivada.recta μ ν u) i Y)
      (Campo.empareja (H (Derivada.recta μ ν t) i) (ν-μ) Y) t

theorem dentro (hm : Campo.volumen A d μ ≤ 2*B) (hn : Campo.volumen A d ν ≤ 2*B)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Campo.volumen A d (Derivada.recta μ ν t) ≤ 2*B := by
  refine le_trans (b := (1-t)*Campo.volumen A d μ + t*Campo.volumen A d ν) ?_ ?_
  · unfold Campo.volumen
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := triangular A Prod.fst d (fun Y => (1-t)*μ i Y) (ν i) t
    rw [Derivada.homogenea,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1] at h
    exact h
  · nlinarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hn ht.1]

theorem cambio (F : Campo.Vector s → Campo.Escalar s) (G : Campo.Vector s → Campo.Vector s)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ Y ⊆ A,
      HasDerivAt (fun z => F (Derivada.recta μ ν z) Y)
        (Campo.empareja (G (Derivada.recta μ ν t)) (ν-μ) Y) t)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ j, precio A Prod.fst d (G (Derivada.recta μ ν t) j) ≤ K) :
    precio A Prod.fst d (fun Y => F ν Y - F μ Y) ≤ K * Campo.volumen A d (ν-μ) := by
  have h := Derivada.valorMedio A Prod.fst d
    (fun z (_ : Unit) => F (Derivada.recta μ ν z))
    (fun t _ => Campo.empareja (G (Derivada.recta μ ν t)) (ν-μ))
    (K * Campo.volumen A d (ν-μ)) (fun t ht _ => hd t ht) (by
      intro t ht
      simp only [Fintype.sum_unique]
      exact Taylor.pareja A Prod.fst d univ _ _ (fun i _ => hc t ht i))
  have h1 : Derivada.recta μ ν 1 = ν := by funext i Y; simp [Derivada.recta]
  have h0 : Derivada.recta μ ν 0 = μ := by funext i Y; simp [Derivada.recta]
  simpa only [Fintype.sum_unique,h1,h0] using h

theorem regular {H : Hess s} (h : Datos A d B K L g H) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    Campo.Regular A d B K L g := by
  have hg (μ ν : Campo.Vector s) (hm : Campo.volumen A d μ ≤ 2*B)
      (hn : Campo.volumen A d ν ≤ 2*B) (i : Sitio s) :
      precio A Prod.fst d (fun Y => g ν i Y - g μ i Y) ≤ K * Campo.volumen A d (ν-μ) :=
    cambio (fun z => g z i) (fun z => H z i)
      (fun t ht Y hy => (h.recta μ ν hm hn t ht Y hy).2 i)
      (fun t ht => h.segunda _ (dentro hm hn ht) i)
  refine ⟨h.lineal,hg,?_⟩
  intro μ hm
  have hz : Campo.volumen A d (0 : Campo.Vector s) ≤ 2*B := by
    simpa [Campo.volumen,precio,ReinasInserta.diferenciaActiva] using (show 0 ≤ 2*B by positivity)
  have hl (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Sitio s) :
      precio A Prod.fst d (g (Derivada.recta 0 μ t) i) ≤ K * (1+2*B) := by
    let z := Derivada.recta 0 μ t
    have hp := dentro hz hm ht
    have he := hg 0 z hz hp i
    rw [sub_zero] at he
    have hc := triangular A Prod.fst d (fun Y => g z i Y - g 0 i Y) (g 0 i) 1
    simp only [one_mul,sub_add_cancel,abs_one] at hc
    exact hc.trans ((add_le_add (he.trans (mul_le_mul_of_nonneg_left hp hK))
      (h.lineal i)).trans_eq (by ring))
  have hh := cambio (μ:=0) (ν:=μ) L g
    (fun t ht Y hy => (h.recta 0 μ hz hm t ht Y hy).1) hl
  rw [sub_zero] at hh
  exact (coincide A Prod.fst d (L μ) (fun Y => L μ Y - L 0 Y) (fun Y hy => by simpa only [h.base Y hy,sub_zero])).le.trans hh

end
end ReinasC2Campo.Gradiente
namespace ReinasC2Campo.Mayor
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def peso (K s : ℝ) (l : ℕ) : ℝ :=
  if 2 ≤ l then (K/s)*(K/s)^(l-2) else 0

theorem suma {K s r : ℝ} (hK : 0 < K) (hs : 0 < s) (hr : 0 ≤ r)
    (hr' : r ≤ 1/(2*K)*s) :
    ∃ b, HasSum (fun l : ℕ => peso K s l * r^l) b ∧ b ≤ (2*K)*r^2/s := by
  have ht : K/s*r ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ K/s)).trans_eq ?_
    field_simp
    ring
  have he := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ K/s*r)
      (ht.trans_lt (by norm_num))).mul_left (K/s*r^2)
  have hj : HasSum (fun i : ℕ => peso K s (i+2) * r^(i+2)) (K/s*r^2*(1-K/s*r)⁻¹) := by
    convert he using 1
    funext i
    simp only [peso,show 2 ≤ i+2 by omega,if_true,Nat.add_sub_cancel,pow_add,mul_pow]
    ring
  refine ⟨_,(hasSum_nat_add_iff (f:=fun l => peso K s l * r^l) 2).mp hj,?_⟩
  · simp only [sum_range_succ,sum_range_zero,peso,show ¬ 2 ≤ (0:ℕ) by omega,
      show ¬ 2 ≤ (1:ℕ) by omega,if_false,zero_mul,add_zero]
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1-K/s*r)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1-K/s*r by linarith) (by positivity : 0 ≤ 2*K*r^2/s))
    exact le_of_eq (by ring)

end
end ReinasC2Campo.Mayor

