import ReinasTercero.Comun3

/-! # Chorros en t = 0 dentro de una clase cerrada por sumas y productos

Una familia f(n, i, t), con i en un tipo de índices que depende de n, tiene r chorros en una clase si es
analítica en t = 0 desde un tamaño y sus derivadas de orden menor que r en 0 son de la clase. Las dos clases que
se usan son las tablas de casillas y los vectores de líneas regulares. No hay potencias de n libres: todo va
normalizado. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasTasas (dM dMc dM0 dMs dMadd dMsub dMmul dMsum restoLog)
noncomputable section
open scoped Classical

variable {ι : ℕ → Type}

/-- Clase de familias cerrada por igualdad desde un tamaño, sumas y productos, con las constantes. -/
structure fi_Clase (ι : ℕ → Type) where
  es : (∀ n, ι n → ℝ) → Prop
  desde : ∀ {u v : ∀ n, ι n → ℝ}, es u → (∀ᶠ n : ℕ in atTop, ∀ i, v n i = u n i) → es v
  mas : ∀ {u v : ∀ n, ι n → ℝ}, es u → es v → es fun n i => u n i + v n i
  por : ∀ {u v : ∀ n, ι n → ℝ}, es u → es v → es fun n i => u n i * v n i
  cte : ∀ c : ℝ, es fun _ _ => c

/-- Las tablas de casillas regulares. -/
def fi_tablas : fi_Clase fun n => Fin n × Fin n where
  es u := TablaRegular fun n i j => u n (i,j)
  desde h e := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact h.co_error (C := 0) (N := N) le_rfl fun n hn _ i j => by simp [hN n hn (i,j)]
  mas h g := h.co_mas g
  por h g := h.co_mul g
  cte c := co_tablaCte c

/-- Los vectores de líneas regulares. -/
def fi_lineas : fi_Clase LinFis where
  es u := LineaRegular u
  desde h e := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact h.co_error (C := 0) (N := N) le_rfl fun n hn _ l => by simp [hN n hn l]
  mas h g := h.co_mas g
  por h g := h.co_mul g
  cte c := co_lineaCte fun _ => c

/-- Analítica en t = 0, desde un tamaño común a todos los índices. -/
def fi_An (f : ∀ n, ι n → ℝ → ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ i, AnalyticAt ℝ (f n i) 0

/-- Los r primeros chorros en t = 0 son de la clase. -/
def fi_Ch (K : fi_Clase ι) (r : ℕ) (f : ∀ n, ι n → ℝ → ℝ) : Prop :=
  fi_An f ∧ ∀ k < r, K.es fun n i => dM k (f n i)

variable {K : fi_Clase ι} {r : ℕ} {f g : ∀ n, ι n → ℝ → ℝ}

theorem fi_An.cambia (h : fi_An f) (e : ∀ᶠ n : ℕ in atTop, ∀ i, g n i =ᶠ[𝓝 0] f n i) : fi_An g := by
  filter_upwards [h,e] with n a b i using (a i).congr (b i).symm

theorem fi_An.deriv (h : fi_An f) : fi_An fun n i => _root_.deriv (f n i) := by
  filter_upwards [h] with n a i using (a i).deriv

theorem fi_An.mas (hf : fi_An f) (hg : fi_An g) : fi_An fun n i t => f n i t + g n i t := by
  filter_upwards [hf,hg] with n a b i using (a i).fun_add (b i)

theorem fi_An.por (hf : fi_An f) (hg : fi_An g) : fi_An fun n i t => f n i t * g n i t := by
  filter_upwards [hf,hg] with n a b i using (a i).fun_mul (b i)

theorem fi_Ch.cambia (h : fi_Ch K r f) (e : ∀ᶠ n : ℕ in atTop, ∀ i, g n i =ᶠ[𝓝 0] f n i) : fi_Ch K r g := by
  refine ⟨h.1.cambia e,fun k hk => K.desde (h.2 k hk) ?_⟩
  filter_upwards [e] with n a i using dMc k (a i)

theorem fi_Ch.igual (h : fi_Ch K r f) (e : ∀ n : ℕ, 0 < n → ∀ i t, g n i t = f n i t) : fi_Ch K r g :=
  h.cambia (by filter_upwards [eventually_gt_atTop 0] with n hn i using Eventually.of_forall (e n hn i))

theorem fi_Ch.baja {s : ℕ} (h : fi_Ch K s f) (hr : r ≤ s) : fi_Ch K r f :=
  ⟨h.1,fun k hk => h.2 k (hk.trans_le hr)⟩

theorem fi_Ch.deriv (h : fi_Ch K (r+1) f) : fi_Ch K r fun n i => _root_.deriv (f n i) :=
  ⟨h.1.deriv,fun k hk => by simpa only [← dMs] using h.2 (k+1) (Nat.succ_lt_succ hk)⟩

/-- Sin chorros sólo se pide que sea analítica. -/
theorem fi_Ch.nada (h : fi_An f) : fi_Ch K 0 f := ⟨h,fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- Regla de integración: valor inicial en la clase y derivada con r chorros dan r + 1. -/
theorem fi_Ch.sube (ha : fi_An f) (h0 : K.es fun n i => f n i 0)
    (e : ∀ᶠ n : ℕ in atTop, ∀ i, _root_.deriv (f n i) =ᶠ[𝓝 0] g n i) (h : fi_Ch K r g) : fi_Ch K (r+1) f := by
  refine ⟨ha,fun k hk => ?_⟩
  cases k with
  | zero => simpa only [dM0] using h0
  | succ k =>
    simp only [dMs]
    exact (h.cambia e).2 k (Nat.lt_of_succ_lt_succ hk)

theorem fi_Ch.mas (hf : fi_Ch K r f) (hg : fi_Ch K r g) : fi_Ch K r fun n i t => f n i t + g n i t := by
  refine ⟨hf.1.mas hg.1,fun k hk => K.desde (K.mas (hf.2 k hk) (hg.2 k hk)) ?_⟩
  filter_upwards [hf.1,hg.1] with n a b i using dMadd k (a i) (b i)

theorem fi_Ch.cte {c : ∀ n, ι n → ℝ} (h : K.es c) : fi_Ch K r fun n i (_ : ℝ) => c n i := by
  induction r generalizing c with
  | zero => exact fi_Ch.nada (Eventually.of_forall fun _ _ => analyticAt_const)
  | succ r ih =>
    refine fi_Ch.sube (g := fun _ _ _ => 0) (Eventually.of_forall fun _ _ => analyticAt_const) h ?_
      (ih (K.cte 0))
    exact Eventually.of_forall fun n i => Eventually.of_forall fun t => by simp

/-- La variable t. -/
theorem fi_Ch.t : fi_Ch K r fun _ _ (t : ℝ) => t := by
  cases r with
  | zero => exact fi_Ch.nada (Eventually.of_forall fun _ _ => analyticAt_id)
  | succ r =>
    refine fi_Ch.sube (g := fun _ _ _ => 1) (Eventually.of_forall fun _ _ => analyticAt_id) (K.cte 0) ?_
      (fi_Ch.cte (K.cte 1))
    exact Eventually.of_forall fun n i => Eventually.of_forall fun t => by simp

theorem fi_Ch.por (hf : fi_Ch K r f) (hg : fi_Ch K r g) : fi_Ch K r fun n i t => f n i t * g n i t := by
  induction r generalizing f g with
  | zero => exact fi_Ch.nada (hf.1.por hg.1)
  | succ r ih =>
    refine fi_Ch.sube (hf.1.por hg.1) ?_ ?_
      ((ih hf.deriv (hg.baja (Nat.le_succ r))).mas (ih (hf.baja (Nat.le_succ r)) hg.deriv))
    · have := K.por (hf.2 0 (Nat.succ_pos r)) (hg.2 0 (Nat.succ_pos r))
      simpa only [dM0] using this
    · filter_upwards [hf.1,hg.1] with n a b i
      filter_upwards [(a i).eventually_analyticAt,(b i).eventually_analyticAt] with t ha hb
      exact (ha.differentiableAt.hasDerivAt.mul hb.differentiableAt.hasDerivAt).deriv

theorem fi_Ch.escala (h : fi_Ch K r f) (c : ℝ) : fi_Ch K r fun n i t => c * f n i t :=
  (fi_Ch.cte (K.cte c)).por h

theorem fi_Ch.menos (hf : fi_Ch K r f) (hg : fi_Ch K r g) : fi_Ch K r fun n i t => f n i t - g n i t :=
  (hf.mas (hg.escala (-1))).igual fun n _ i t => by ring

theorem fi_Ch.suma {α : Type} (s : Finset α) {u : α → ∀ n, ι n → ℝ → ℝ} (h : ∀ a ∈ s, fi_Ch K r (u a)) :
    fi_Ch K r fun n i t => ∑ a ∈ s, u a n i t := by
  induction s using Finset.induction_on with
  | empty => simpa using fi_Ch.cte (r := r) (K.cte 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).mas (ih fun b hb => h b (mem_insert_of_mem hb))

/-! ## 1/(1 − f) y log(1 − f) + f, con f(0) = 0 -/

theorem fi_anInversa (h : fi_An f) (h0 : ∀ᶠ n : ℕ in atTop, ∀ i, f n i 0 = 0) :
    fi_An fun n i t => 1/(1-f n i t) := by
  filter_upwards [h,h0] with n a b i
  exact analyticAt_const.fun_div (analyticAt_const.fun_sub (a i)) (by simp [b i])

theorem fi_Ch.inversa (h : fi_Ch K r f) (h0 : ∀ᶠ n : ℕ in atTop, ∀ i, f n i 0 = 0) :
    fi_Ch K r fun n i t => 1/(1-f n i t) := by
  induction r with
  | zero => exact fi_Ch.nada (fi_anInversa h.1 h0)
  | succ r ih =>
    have hi := ih (h.baja (Nat.le_succ r))
    refine fi_Ch.sube (fi_anInversa h.1 h0) (K.desde (K.cte 1) ?_) ?_ (h.deriv.por (hi.por hi))
    · filter_upwards [h0] with n b i
      simp [b i]
    · filter_upwards [h.1,h0] with n a b i
      filter_upwards [es_lejos (a i) (b i),(a i).eventually_analyticAt] with t ht ha
      have hd := (ha.differentiableAt.hasDerivAt.const_sub 1).inv ht
      simp only [one_div]
      rw [hd.deriv,neg_neg,div_eq_mul_inv,sq,mul_inv]

theorem fi_Ch.resto (h : fi_Ch K r f) (h0 : ∀ᶠ n : ℕ in atTop, ∀ i, f n i 0 = 0) :
    fi_Ch K r fun n i => restoLog (f n i) := by
  have ha : fi_An fun n i => restoLog (f n i) := by
    filter_upwards [h.1,h0] with n a b i using ReinasTasas.analiticaR (a i) (b i)
  cases r with
  | zero => exact fi_Ch.nada ha
  | succ r =>
    refine fi_Ch.sube ha (K.desde (K.cte 0) ?_) ?_
      (((h.baja (Nat.le_succ r)).por (h.deriv.por ((h.inversa h0).baja (Nat.le_succ r)))).escala (-1))
    · filter_upwards [h0] with n b i
      simp [restoLog,b i]
    · filter_upwards [h.1,h0] with n a b i
      filter_upwards [es_lejos (a i) (b i),(a i).eventually_analyticAt] with t ht ha
      have hu := ha.differentiableAt.hasDerivAt
      have hl : HasDerivAt (restoLog (f n i))
          (-_root_.deriv (f n i) t / (1-f n i t) + _root_.deriv (f n i) t) t :=
        ((hu.const_sub 1).log ht).add hu
      rw [hl.deriv]
      field_simp
      ring

end
end ReinasTercero
