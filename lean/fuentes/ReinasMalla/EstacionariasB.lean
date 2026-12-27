import ReinasMalla.Nucleos
import ControlMallas

/-! # Familias con chorros mansos en t = 0

Una familia f(n, x, t) tiene r chorros mansos si es analítica en t = 0 desde un tamaño y sus derivadas de orden
menor que r en 0 son funciones mansas de (n, x). La potencia de n puede crecer con el orden de la derivada. La
propiedad pasa a sumas, productos, sumas en una etiqueta, 1/(1 − f) y log(1 − f) + f. -/
namespace ReinasMalla
open Finset Filter Topology ReinasCoste
open ReinasTasas (dM dMc dM0 dMs dMadd dMsub dMmul dMsum restoLog)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V W : Type} [Fintype V] [Fintype W] {r : ℕ} {f g : ℕ → (V → ℤ) → ℝ → ℝ}

theorem es_desde {u v : ℕ → (V → ℤ) → ℝ} (h : Mansa u) (e : ∀ᶠ n : ℕ in atTop, ∀ x, v n x = u n x) :
    Mansa v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp e
  exact h.cambia fun _ => ⟨N,fun n hn _ x _ => hN n hn x⟩

/-- Analítica en t = 0, desde un tamaño común a todas las etiquetas. -/
def es_An (f : ℕ → (V → ℤ) → ℝ → ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ x, AnalyticAt ℝ (f n x) 0

/-- Los r primeros chorros en t = 0 son mansos. -/
def es_Ch (r : ℕ) (f : ℕ → (V → ℤ) → ℝ → ℝ) : Prop :=
  es_An f ∧ ∀ i < r, Mansa fun n x => dM i (f n x)

theorem es_An.cambia (h : es_An f) (e : ∀ᶠ n : ℕ in atTop, ∀ x, g n x =ᶠ[𝓝 0] f n x) : es_An g := by
  filter_upwards [h,e] with n a b x
  exact (a x).congr (b x).symm

theorem es_An.deriv (h : es_An f) : es_An fun n x => _root_.deriv (f n x) := by
  filter_upwards [h] with n a x using (a x).deriv

theorem es_An.mas (hf : es_An f) (hg : es_An g) : es_An fun n x t => f n x t + g n x t := by
  filter_upwards [hf,hg] with n a b x using (a x).fun_add (b x)

theorem es_An.por (hf : es_An f) (hg : es_An g) : es_An fun n x t => f n x t * g n x t := by
  filter_upwards [hf,hg] with n a b x using (a x).fun_mul (b x)

theorem es_Ch.cambia (h : es_Ch r f) (e : ∀ᶠ n : ℕ in atTop, ∀ x, g n x =ᶠ[𝓝 0] f n x) : es_Ch r g := by
  refine ⟨h.1.cambia e,fun i hi => es_desde (h.2 i hi) ?_⟩
  filter_upwards [e] with n a x using dMc i (a x)

theorem es_Ch.igual (h : es_Ch r f) (e : ∀ n : ℕ, 0 < n → ∀ x t, g n x t = f n x t) : es_Ch r g :=
  h.cambia (by filter_upwards [eventually_gt_atTop 0] with n hn x using Eventually.of_forall (e n hn x))

theorem es_Ch.baja {s : ℕ} (h : es_Ch s f) (hr : r ≤ s) : es_Ch r f :=
  ⟨h.1,fun i hi => h.2 i (hi.trans_le hr)⟩

theorem es_Ch.deriv (h : es_Ch (r+1) f) : es_Ch r fun n x => _root_.deriv (f n x) :=
  ⟨h.1.deriv,fun i hi => by simpa only [← dMs] using h.2 (i+1) (Nat.succ_lt_succ hi)⟩

/-- Regla de integración: valor inicial manso y derivada con r chorros mansos dan r + 1. -/
theorem es_Ch.sube (ha : es_An f) (h0 : Mansa fun n x => f n x 0)
    (e : ∀ᶠ n : ℕ in atTop, ∀ x, _root_.deriv (f n x) =ᶠ[𝓝 0] g n x) (h : es_Ch r g) : es_Ch (r+1) f := by
  refine ⟨ha,fun i hi => ?_⟩
  cases i with
  | zero => simpa only [dM0] using h0
  | succ i =>
    simp only [dMs]
    exact (h.cambia e).2 i (Nat.lt_of_succ_lt_succ hi)

theorem es_Ch.mas (hf : es_Ch r f) (hg : es_Ch r g) : es_Ch r fun n x t => f n x t + g n x t := by
  refine ⟨hf.1.mas hg.1,fun i hi => es_desde ((hf.2 i hi).mas (hg.2 i hi)) ?_⟩
  filter_upwards [hf.1,hg.1] with n a b x using dMadd i (a x) (b x)

theorem es_Ch.cte {c : ℕ → (V → ℤ) → ℝ} (h : Mansa c) : es_Ch r fun n x (_ : ℝ) => c n x := by
  induction r generalizing c with
  | zero => exact ⟨Eventually.of_forall fun _ _ => analyticAt_const,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ r ih =>
    refine es_Ch.sube (g := fun _ _ _ => 0) (Eventually.of_forall fun _ _ => analyticAt_const) h ?_
      (ih (mansa_cte 0))
    exact Eventually.of_forall fun n x => Eventually.of_forall fun t => by simp

/-- La variable t. -/
theorem es_Ch.t : es_Ch r fun _ (_ : V → ℤ) (t : ℝ) => t := by
  cases r with
  | zero => exact ⟨Eventually.of_forall fun _ _ => analyticAt_id,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ r =>
    refine es_Ch.sube (g := fun _ _ _ => 1) (Eventually.of_forall fun _ _ => analyticAt_id) (mansa_cte 0) ?_
      (es_Ch.cte (mansa_cte 1))
    exact Eventually.of_forall fun n x => Eventually.of_forall fun t => by simp

theorem es_Ch.por (hf : es_Ch r f) (hg : es_Ch r g) : es_Ch r fun n x t => f n x t * g n x t := by
  induction r generalizing f g with
  | zero => exact ⟨hf.1.por hg.1,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ r ih =>
    refine es_Ch.sube (hf.1.por hg.1) ?_ ?_
      ((ih hf.deriv (hg.baja (Nat.le_succ r))).mas (ih (hf.baja (Nat.le_succ r)) hg.deriv))
    · have := (hf.2 0 (Nat.succ_pos r)).por (hg.2 0 (Nat.succ_pos r))
      simpa only [dM0] using this
    · filter_upwards [hf.1,hg.1] with n a b x
      filter_upwards [(a x).eventually_analyticAt,(b x).eventually_analyticAt] with t ha hb
      exact (ha.differentiableAt.hasDerivAt.mul hb.differentiableAt.hasDerivAt).deriv

theorem es_Ch.escala (h : es_Ch r f) (c : ℝ) : es_Ch r fun n x t => c * f n x t :=
  (es_Ch.cte (mansa_cte c)).por h

theorem es_Ch.menos (hf : es_Ch r f) (hg : es_Ch r g) : es_Ch r fun n x t => f n x t - g n x t :=
  (hf.mas (hg.escala (-1))).igual fun n _ x t => by ring

theorem es_Ch.suma {ι : Type} (s : Finset ι) {u : ι → ℕ → (V → ℤ) → ℝ → ℝ} (h : ∀ i ∈ s, es_Ch r (u i)) :
    es_Ch r fun n x t => ∑ i ∈ s, u i n x t := by
  induction s using Finset.induction_on with
  | empty => simpa using es_Ch.cte (r := r) (mansa_cte (V := V) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

/-! ## Etiquetas -/

theorem es_Ch.afina {f : ℕ → (W → ℤ) → ℝ → ℝ} (h : es_Ch r f) (s : Cambio W V) :
    es_Ch r fun n (y : V → ℤ) t => f n (s.forma n y) t :=
  ⟨h.1.mono fun _ a _ => a _,fun i hi => (h.2 i hi).afina s⟩

theorem es_Ch.renombra {f : ℕ → (W → ℤ) → ℝ → ℝ} (h : es_Ch r f) (s : W → V) :
    es_Ch r fun n (y : V → ℤ) t => f n (fun w => y (s w)) t :=
  ⟨h.1.mono fun _ a _ => a _,fun i hi => (h.2 i hi).renombra s⟩

/-- Lectura en x = (c y + a n + b)/(m + 1), y cero donde no es entero. -/
theorem es_Ch.lee {f : ℕ → (W → ℤ) → ℝ → ℝ} (h : es_Ch r f) (s : Cambio W V) (m : ℕ) :
    es_Ch r fun n (y : V → ℤ) t => s.lee m (fun n x => f n x t) n y := by
  constructor
  · filter_upwards [h.1] with n a y
    unfold Cambio.lee
    by_cases hd : ∀ w, ((m:ℤ)+1) ∣ s.forma n y w
    · simp only [if_pos hd]; exact a _
    · simp only [if_neg hd]; exact analyticAt_const
  · intro i hi
    have hz : dM i (fun _ : ℝ => (0:ℝ)) = 0 := by
      have := dMmul i 0 (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0)
      simpa using this
    have hm : Mansa fun n y => s.lee m (fun n x => dM i (f n x)) n y := by
      obtain ⟨E,hE⟩ := h.2 i hi
      refine ⟨E,fun S => ((hE S).lee s m).igual fun n _ y => ?_⟩
      unfold Cambio.lee
      by_cases hd : ∀ w, ((m:ℤ)+1) ∣ s.forma n y w
      · simp only [if_pos hd]
      · simp only [if_neg hd,zero_div]
    refine hm.igual fun n _ y => ?_
    unfold Cambio.lee
    by_cases hd : ∀ w, ((m:ℤ)+1) ∣ s.forma n y w
    · simp only [if_pos hd]
    · simp only [if_neg hd,hz]

theorem es_Ch.caja (hS : LeySuma) {f : ℕ → (Option V → ℤ) → ℝ → ℝ} (h : es_Ch r f) (K : ℕ) :
    es_Ch r fun n x t => ∑ v ∈ Icc (-((K:ℤ)*n)) ((K:ℤ)*n), f n (pon v x) t := by
  constructor
  · filter_upwards [h.1] with n a x
    exact Finset.analyticAt_sum (f := fun v t => f n (pon v x) t) _ fun v _ => a _
  · intro i hi
    refine es_desde ((h.2 i hi).caja hS K) ?_
    filter_upwards [h.1] with n a x using dMsum _ (fun v t => f n (pon v x) t) i fun v => a _

theorem es_Ch.total (hS : LeySuma) (h : es_Ch r f) (K : ℕ) :
    es_Ch r fun n (_ : Empty → ℤ) t => ∑ x ∈ cajaT V K n, f n x t := by
  constructor
  · filter_upwards [h.1] with n a _
    exact Finset.analyticAt_sum (f := fun x t => f n x t) _ fun x _ => a _
  · intro i hi
    refine es_desde ((h.2 i hi).total hS K) ?_
    filter_upwards [h.1] with n a _ using dMsum _ (fun x t => f n x t) i fun x => a _

/-! ## 1/(1 − f) y log(1 − f) + f, con f(0) = 0 -/

theorem es_anInversa (h : es_An f) (h0 : ∀ᶠ n : ℕ in atTop, ∀ x, f n x 0 = 0) :
    es_An fun n x t => 1/(1-f n x t) := by
  filter_upwards [h,h0] with n a b x
  exact analyticAt_const.fun_div (analyticAt_const.fun_sub (a x)) (by simp [b x])

theorem es_lejos {u : ℝ → ℝ} (h : AnalyticAt ℝ u 0) (h0 : u 0 = 0) : ∀ᶠ t : ℝ in 𝓝 0, 1-u t ≠ 0 :=
  (continuousAt_const.sub h.continuousAt).eventually_ne (by simp [h0])

theorem es_Ch.inversa (h : es_Ch r f) (h0 : ∀ᶠ n : ℕ in atTop, ∀ x, f n x 0 = 0) :
    es_Ch r fun n x t => 1/(1-f n x t) := by
  induction r with
  | zero => exact ⟨es_anInversa h.1 h0,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ r ih =>
    have hi := ih (h.baja (Nat.le_succ r))
    refine es_Ch.sube (es_anInversa h.1 h0) (es_desde (mansa_cte 1) ?_) ?_ (h.deriv.por (hi.por hi))
    · filter_upwards [h0] with n b x
      simp [b x]
    · filter_upwards [h.1,h0] with n a b x
      filter_upwards [es_lejos (a x) (b x),(a x).eventually_analyticAt] with t ht ha
      have hd := (ha.differentiableAt.hasDerivAt.const_sub 1).inv ht
      simp only [one_div]
      rw [hd.deriv,neg_neg,div_eq_mul_inv,sq,mul_inv]

theorem es_Ch.resto (h : es_Ch r f) (h0 : ∀ᶠ n : ℕ in atTop, ∀ x, f n x 0 = 0) :
    es_Ch r fun n x => restoLog (f n x) := by
  have ha : es_An fun n x => restoLog (f n x) := by
    filter_upwards [h.1,h0] with n a b x using ReinasTasas.analiticaR (a x) (b x)
  cases r with
  | zero => exact ⟨ha,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ r =>
    refine es_Ch.sube ha (es_desde (mansa_cte 0) ?_) ?_
      (((h.baja (Nat.le_succ r)).por (h.deriv.por ((h.inversa h0).baja (Nat.le_succ r)))).escala (-1))
    · filter_upwards [h0] with n b x
      simp [restoLog,b x]
    · filter_upwards [h.1,h0] with n a b x
      filter_upwards [es_lejos (a x) (b x),(a x).eventually_analyticAt] with t ht ha
      have hu := ha.differentiableAt.hasDerivAt
      have hl : HasDerivAt (restoLog (f n x))
          (-_root_.deriv (f n x) t / (1-f n x t) + _root_.deriv (f n x) t) t :=
        ((hu.const_sub 1).log ht).add hu
      rw [hl.deriv]
      field_simp
      ring

end
end ReinasMalla
