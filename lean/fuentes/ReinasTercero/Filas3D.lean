import ReinasTercero.Filas3C

/-! # Sumas de palabras y familias de matrices cuyos chorros lo son

Una palabra es un producto no vacío de eslabones, cada uno precedido de la inversa X de la raíz. Su traza sólo
ve la paridad (`LeyLazos`). Las sumas finitas de palabras se cierran por suma y producto. Una familia de
matrices A(n, t) tiene r chorros así si es analítica y sus derivadas en 0 de orden menor que r son sumas de
palabras; el producto conserva la propiedad y X diag(p) cruces(Z) la tiene si p y Z tienen chorros regulares. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
open ReinasTasas (dM dMc dM0 dMs dMadd dMsub dMmul dMsum)
noncomputable section
open scoped Classical

variable {r : ℕ}

/-! ## 1. Palabras -/

/-- El producto de los eslabones de una lista, cada uno precedido de la inversa de la raíz. -/
def fi_palabra (L : List Eslabon) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  (L.map fun e => inversaT tablaRaiz n * e.matriz n).prod

/-- Suma finita de palabras no vacías con eslabones regulares, desde un tamaño. -/
def fi_Pal (A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∃ Ls : List (List Eslabon), (∀ L ∈ Ls, L ≠ [] ∧ ∀ e ∈ L, e.Bien) ∧
    ∀ᶠ n : ℕ in atTop, A n = (Ls.map fun L => fi_palabra L n).sum

section Palabras
variable {A B : ∀ n, Matrix (LinFis n) (LinFis n) ℝ}

theorem fi_Pal.desde (h : fi_Pal A) (e : ∀ᶠ n : ℕ in atTop, B n = A n) : fi_Pal B := by
  obtain ⟨Ls,hL,h⟩ := h
  exact ⟨Ls,hL,by filter_upwards [h,e] with n a b using b.trans a⟩

theorem fi_palUno {e : Eslabon} (h : e.Bien) : fi_Pal fun n => inversaT tablaRaiz n * e.matriz n :=
  ⟨[[e]],by simpa using h,Eventually.of_forall fun n => by simp [fi_palabra]⟩

theorem fi_Pal.mas (hA : fi_Pal A) (hB : fi_Pal B) : fi_Pal fun n => A n + B n := by
  obtain ⟨Ls,hL,a⟩ := hA
  obtain ⟨Ms,hM,b⟩ := hB
  refine ⟨Ls++Ms,fun L h => (List.mem_append.mp h).elim (hL L) (hM L),?_⟩
  filter_upwards [a,b] with n a b
  rw [a,b,List.map_append,List.sum_append]

theorem fi_Pal.por (hA : fi_Pal A) (hB : fi_Pal B) : fi_Pal fun n => A n * B n := by
  obtain ⟨Ls,hL,a⟩ := hA
  obtain ⟨Ms,hM,b⟩ := hB
  refine ⟨Ls.flatMap fun L => Ms.map fun M => L ++ M,fun W hW => ?_,?_⟩
  · obtain ⟨L,h,hW⟩ := List.mem_flatMap.mp hW
    obtain ⟨M,h',rfl⟩ := List.mem_map.mp hW
    refine ⟨fun e => (hL L h).1 (List.append_eq_nil_iff.mp e).1,fun e he => ?_⟩
    exact (List.mem_append.mp he).elim ((hL L h).2 e) ((hM M h').2 e)
  · filter_upwards [a,b] with n ha hb
    rw [ha,hb]
    clear a b ha hb hL
    induction Ls with
    | nil => simp
    | cons L Ls ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,← ih,List.map_cons,List.sum_cons,add_mul,
        List.map_map,← List.sum_map_mul_left]
      congr 2
      refine List.map_congr_left fun M _ => ?_
      simp only [Function.comp,fi_palabra,List.map_append,List.prod_append]

/-- La traza de una suma de palabras sólo ve la paridad. -/
theorem fi_Pal.traza (hL : LeyLazos) (h : fi_Pal A) : Pares 3 fun n => (A n).trace := by
  obtain ⟨Ls,hB,a⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp a
  have h : Pares 3 fun n => ((Ls.map fun L => fi_palabra L n).sum).trace := by
    clear a hN
    induction Ls with
    | nil => simpa using paresCte 3 0
    | cons L Ls ih =>
      simp only [List.map_cons,List.sum_cons,Matrix.trace_add]
      have b := hB L List.mem_cons_self
      exact (hL L b.1 b.2).mas (ih fun M hM => hB M (List.mem_cons_of_mem _ hM))
  exact h.desde (N := N) fun n hn => by rw [hN n hn]

end Palabras

/-! ## 2. Familias de matrices -/

/-- La derivada, entrada a entrada. -/
def fi_der {α : Type} (A : ℝ → Matrix α α ℝ) (t : ℝ) : Matrix α α ℝ :=
  Matrix.of fun a b => deriv (fun s => A s a b) t

theorem fi_derPor {α : Type} [Fintype α] {A B : ℝ → Matrix α α ℝ} {t : ℝ}
    (hA : ∀ a b, DifferentiableAt ℝ (fun s => A s a b) t)
    (hB : ∀ a b, DifferentiableAt ℝ (fun s => B s a b) t) :
    fi_der (fun s => A s * B s) t = fi_der A t * B t + A t * fi_der B t := by
  ext a b
  have h : HasDerivAt (fun s => ∑ c, A s a c * B s c b)
      (∑ c, (fi_der A t a c * B t c b + A t a c * fi_der B t c b)) t :=
    HasDerivAt.sum (A := fun c s => A s a c * B s c b) fun c _ =>
      (hA a c).hasDerivAt.mul (hB c b).hasDerivAt
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← sum_add_distrib]
  exact h.deriv

/-- Entradas analíticas en t = 0, desde un tamaño. -/
def fi_AM (A : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ a b, AnalyticAt ℝ (fun t => A n t a b) 0

/-- Los r primeros chorros son sumas de palabras. -/
def fi_Mo (r : ℕ) (A : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  fi_AM A ∧ ∀ k < r, fi_Pal fun n => Matrix.of fun a b => dM k fun t => A n t a b

variable {A B : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ}

theorem fi_AM.cerca (h : fi_AM A) : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0, ∀ a b,
    DifferentiableAt ℝ (fun s => A n s a b) t := by
  filter_upwards [h] with n h
  exact eventually_all.mpr fun a => eventually_all.mpr fun b =>
    (h a b).eventually_analyticAt.mono fun t h => h.differentiableAt

theorem fi_AM.deriv (h : fi_AM A) : fi_AM fun n => fi_der (A n) := by
  filter_upwards [h] with n h a b using (h a b).deriv

theorem fi_AM.mas (hA : fi_AM A) (hB : fi_AM B) : fi_AM fun n t => A n t + B n t := by
  filter_upwards [hA,hB] with n h g a b using (h a b).fun_add (g a b)

theorem fi_AM.por (hA : fi_AM A) (hB : fi_AM B) : fi_AM fun n t => A n t * B n t := by
  filter_upwards [hA,hB] with n h g a b
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_sum (f := fun c t => A n t a c * B n t c b) _ fun c _ => (h a c).fun_mul (g c b)

theorem fi_Mo.nada (h : fi_AM A) : fi_Mo 0 A := ⟨h,fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem fi_Mo.baja {s : ℕ} (h : fi_Mo s A) (hr : r ≤ s) : fi_Mo r A := ⟨h.1,fun k hk => h.2 k (hk.trans_le hr)⟩

theorem fi_Mo.deriv (h : fi_Mo (r+1) A) : fi_Mo r fun n => fi_der (A n) :=
  ⟨h.1.deriv,fun k hk => (h.2 (k+1) (Nat.succ_lt_succ hk)).desde (Eventually.of_forall fun n => by
    ext a b; exact (dMs k fun t => A n t a b).symm)⟩

theorem fi_Mo.cero (h : fi_Mo (r+1) A) : fi_Pal fun n => A n 0 :=
  (h.2 0 (Nat.succ_pos r)).desde (Eventually.of_forall fun n => by ext a b; exact (dM0 fun t => A n t a b).symm)

/-- Regla de integración. -/
theorem fi_Mo.sube (ha : fi_AM A) (h0 : fi_Pal fun n => A n 0)
    (e : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0, fi_der (A n) t = B n t) (h : fi_Mo r B) : fi_Mo (r+1) A := by
  refine ⟨ha,fun k hk => ?_⟩
  cases k with
  | zero => exact h0.desde (Eventually.of_forall fun n => by ext a b; exact dM0 fun t => A n t a b)
  | succ k =>
    refine (h.2 k (Nat.lt_of_succ_lt_succ hk)).desde ?_
    filter_upwards [e] with n e
    ext a b
    change dM (k+1) (fun t => A n t a b) = dM k fun t => B n t a b
    rw [dMs]
    exact dMc k (e.mono fun t h => congrFun (congrFun h a) b)

theorem fi_Mo.mas (hA : fi_Mo r A) (hB : fi_Mo r B) : fi_Mo r fun n t => A n t + B n t := by
  refine ⟨hA.1.mas hB.1,fun k hk => ((hA.2 k hk).mas (hB.2 k hk)).desde ?_⟩
  filter_upwards [hA.1,hB.1] with n a b
  ext i j
  exact dMadd k (a i j) (b i j)

theorem fi_Mo.por (hA : fi_Mo r A) (hB : fi_Mo r B) : fi_Mo r fun n t => A n t * B n t := by
  induction r generalizing A B with
  | zero => exact fi_Mo.nada (hA.1.por hB.1)
  | succ r ih =>
    refine fi_Mo.sube (hA.1.por hB.1) (hA.cero.por hB.cero) ?_
      ((ih hA.deriv (hB.baja (Nat.le_succ r))).mas (ih (hA.baja (Nat.le_succ r)) hB.deriv))
    filter_upwards [hA.1.cerca,hB.1.cerca] with n a b
    filter_upwards [a,b] with t a b using fi_derPor a b

/-! ## 3. Eslabones con parámetro -/

theorem fi_cruzAnalitica {n : ℕ} {Z : Fin n × Fin n → ℝ → ℝ} (h : ∀ e, AnalyticAt ℝ (Z e) 0) (a b : LinFis n) :
    AnalyticAt ℝ (fun t => fi_cruz n (fun e => Z e t) a b) 0 := by
  unfold fi_cruz cruceFis
  simp only [Matrix.of_apply]
  split_ifs
  · exact analyticAt_const
  · exact Finset.analyticAt_sum (f := fun e t => Z (e.1,e.2) t / n * delta a.val (lineaC n a.val.1 e) *
      delta b.val (lineaC n b.val.1 e)) _ fun e _ => (((h (e.1,e.2)).fun_mul
        (analyticAt_const (v := (n:ℝ)⁻¹))).fun_mul analyticAt_const).fun_mul analyticAt_const

/-- La inversa de la raíz por diag(p) por una matriz C(t). -/
def fi_eslabonT (p : ∀ n, LinFis n → ℝ → ℝ) (C : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ) (n : ℕ) (t : ℝ) :
    Matrix (LinFis n) (LinFis n) ℝ := inversaT tablaRaiz n * (Matrix.diagonal (fun l => p n l t) * C n t)

variable {p : ∀ n, LinFis n → ℝ → ℝ} {C : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ}

theorem fi_eslabonVale (n : ℕ) (t : ℝ) (a b : LinFis n) :
    fi_eslabonT p C n t a b = ∑ c, inversaT tablaRaiz n a c * (p n c t * C n t c b) := by
  unfold fi_eslabonT
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun c _ => by rw [Matrix.diagonal_mul]

theorem fi_eslabonAn (hp : fi_An p) (hC : fi_AM C) : fi_AM (fi_eslabonT p C) := by
  filter_upwards [hp,hC] with n a b i j
  simp only [fi_eslabonVale]
  exact Finset.analyticAt_sum (f := fun c t => inversaT tablaRaiz n i c * (p n c t * C n t c j)) _ fun c _ =>
    analyticAt_const.fun_mul ((a c).fun_mul (b c j))

theorem fi_eslabonDer {D : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ} (hp : fi_An p) (hC : fi_AM C)
    (e : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0, fi_der (C n) t = D n t) : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0,
      fi_der (fi_eslabonT p C n) t =
        fi_eslabonT (fun n l => _root_.deriv (p n l)) C n t + fi_eslabonT p D n t := by
  filter_upwards [hp,hC.cerca,e] with n a c e
  filter_upwards [eventually_all.mpr fun l => (a l).eventually_analyticAt,c,e] with t a c e
  ext i j
  rw [Matrix.add_apply,fi_eslabonVale,fi_eslabonVale,← sum_add_distrib]
  change _root_.deriv (fun s => fi_eslabonT p C n s i j) t = _
  simp only [fi_eslabonVale]
  have h : HasDerivAt (fun s => ∑ c, inversaT tablaRaiz n i c * (p n c s * C n s c j))
      (∑ c, inversaT tablaRaiz n i c * (_root_.deriv (p n c) t * C n t c j + p n c t * D n t c j)) t := by
    refine HasDerivAt.sum (A := fun c s => inversaT tablaRaiz n i c * (p n c s * C n s c j)) fun k _ => ?_
    rw [← e]
    exact ((a k).differentiableAt.hasDerivAt.mul (c k j).hasDerivAt).const_mul _
  rw [h.deriv]
  exact sum_congr rfl fun c _ => mul_add _ _ _

theorem fi_inicio {u : ∀ n, LinFis n → ℝ → ℝ} (h : fi_Ch fi_lineas (r+1) u) :
    LineaRegular fun n l => u n l 0 := by
  have := h.2 0 (Nat.succ_pos r)
  simpa only [dM0] using this

theorem fi_inicioTabla {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (h : fi_Ch fi_tablas (r+1) Z) :
    TablaRegular fun n i j => Z n (i,j) 0 := by
  have := h.2 0 (Nat.succ_pos r)
  simpa only [dM0] using this

/-- El eslabón de una tabla. -/
theorem fi_MoTabla {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (hp : fi_Ch fi_lineas r p) (hZ : fi_Ch fi_tablas r Z) :
    fi_Mo r (fi_eslabonT p fun n t => fi_cruz n fun e => Z n e t) := by
  have an {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (h : fi_An Z) : fi_AM fun n t => fi_cruz n fun e => Z n e t :=
    h.mono fun n a => fi_cruzAnalitica a
  induction r generalizing p Z with
  | zero => exact fi_Mo.nada (fi_eslabonAn hp.1 (an hZ.1))
  | succ r ih =>
    refine fi_Mo.sube (fi_eslabonAn hp.1 (an hZ.1)) ?_ (fi_eslabonDer (D := fun n t => fi_cruz n fun e =>
      _root_.deriv (Z n e) t) hp.1 (an hZ.1) ?_) ((ih hp.deriv (hZ.baja (Nat.le_succ r))).mas
        (ih (hp.baja (Nat.le_succ r)) hZ.deriv))
    · refine fi_palUno (e := ⟨fun n l => p n l 0,some fun n i j => Z n (i,j) 0⟩) ⟨fi_inicio hp,fun T hT => ?_⟩
      rw [← Option.some.inj hT]
      exact fi_inicioTabla hZ
    · filter_upwards [hZ.1] with n a
      filter_upwards [eventually_all.mpr fun e => (a e).eventually_analyticAt] with t a
      ext i j
      exact (fi_cruzDeriva (fun e => (a e).differentiableAt) i j).deriv

/-- El eslabón del proyector axial. -/
theorem fi_MoEje (hp : fi_Ch fi_lineas r p) : fi_Mo r (fi_eslabonT p fun n _ => matE n) := by
  have an : fi_AM fun n _ => matE n := Eventually.of_forall fun n a b => analyticAt_const
  induction r generalizing p with
  | zero => exact fi_Mo.nada (fi_eslabonAn hp.1 an)
  | succ r ih =>
    refine fi_Mo.sube (B := fi_eslabonT (fun n l => _root_.deriv (p n l)) fun n _ => matE n)
      (fi_eslabonAn hp.1 an) (fi_palUno (e := ⟨fun n l => p n l 0,none⟩) ⟨fi_inicio hp,fun T hT => by cases hT⟩)
      ?_ (ih hp.deriv)
    filter_upwards [fi_eslabonDer (D := fun n _ => 0) hp.1 an (Eventually.of_forall fun n =>
      Eventually.of_forall fun t => by ext i j; exact deriv_const _ _)] with n e
    filter_upwards [e] with t e
    rw [e]
    unfold fi_eslabonT
    rw [Matrix.mul_zero,Matrix.mul_zero,add_zero]

end
end ReinasTercero
