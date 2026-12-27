import ReinasFormulas.FilasMB

/-! # Sumas de palabras con eslabones muestreados

Como `ReinasTercero/Filas3D`: las sumas finitas de palabras X·e₁·X·e₂⋯ se cierran por suma y producto, y una
familia de matrices cuyos chorros lo son, también. La traza de cada palabra tiene límite con error o(1/n)
(`LeyLazosMuestra`). -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasExistencia
open ReinasConjunto (tablaRaiz)
open ReinasTasas (dM dMc dM0 dMs dMadd dMsub dMmul dMsum)
noncomputable section
open scoped Classical

variable {r : ℕ}

/-! ## 1. Palabras -/

/-- Suma finita de palabras no vacías con eslabones muestreados, desde un tamaño. -/
def fp_Pal (A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∃ Ls : List (List Eslabon), (∀ L ∈ Ls, L ≠ [] ∧ ∀ e ∈ L, EslabonMuestra e) ∧
    ∀ᶠ n : ℕ in atTop, A n = (Ls.map fun L => fi_palabra L n).sum

section Palabras
variable {A B : ∀ n, Matrix (LinFis n) (LinFis n) ℝ}

theorem fp_Pal.desde (h : fp_Pal A) (e : ∀ᶠ n : ℕ in atTop, B n = A n) : fp_Pal B := by
  obtain ⟨Ls,hL,h⟩ := h
  exact ⟨Ls,hL,by filter_upwards [h,e] with n a b using b.trans a⟩

theorem fp_palUno {e : Eslabon} (h : EslabonMuestra e) : fp_Pal fun n => inversaT tablaRaiz n * e.matriz n :=
  ⟨[[e]],by simpa using h,Eventually.of_forall fun n => by simp [fi_palabra]⟩

theorem fp_Pal.mas (hA : fp_Pal A) (hB : fp_Pal B) : fp_Pal fun n => A n + B n := by
  obtain ⟨Ls,hL,a⟩ := hA
  obtain ⟨Ms,hM,b⟩ := hB
  refine ⟨Ls++Ms,fun L h => (List.mem_append.mp h).elim (hL L) (hM L),?_⟩
  filter_upwards [a,b] with n a b
  rw [a,b,List.map_append,List.sum_append]

theorem fp_Pal.por (hA : fp_Pal A) (hB : fp_Pal B) : fp_Pal fun n => A n * B n := by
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

/-- La traza de una suma de palabras tiene límite con error o(1/n). -/
theorem fp_Pal.traza (hL : LeyLazosMuestra) (h : fp_Pal A) : ∃ t, Plano (fun n => (A n).trace) t := by
  obtain ⟨Ls,hB,a⟩ := h
  have h : ∃ t, Plano (fun n => ((Ls.map fun L => fi_palabra L n).sum).trace) t := by
    clear a
    induction Ls with
    | nil => exact ⟨0,by simpa using fc_plano_const 0⟩
    | cons L Ls ih =>
      have b := hB L List.mem_cons_self
      obtain ⟨t,ht⟩ := hL L b.1 b.2
      obtain ⟨s,hs⟩ := ih fun M hM => hB M (List.mem_cons_of_mem _ hM)
      exact ⟨t+s,fc_plano_congr (fun n _ => by
        rw [List.map_cons,List.sum_cons,Matrix.trace_add]; rfl) (fc_plano_add ht hs)⟩
  obtain ⟨t,h⟩ := h
  exact ⟨t,ReinasTasas.cambiaPlano (by filter_upwards [a] with n a; rw [a]) h⟩

end Palabras

/-! ## 2. Familias de matrices -/

/-- Los r primeros chorros son sumas de palabras. -/
def fp_Mo (r : ℕ) (A : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  fi_AM A ∧ ∀ k < r, fp_Pal fun n => Matrix.of fun a b => dM k fun t => A n t a b

variable {A B : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ}

theorem fp_Mo.nada (h : fi_AM A) : fp_Mo 0 A := ⟨h,fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem fp_Mo.baja {s : ℕ} (h : fp_Mo s A) (hr : r ≤ s) : fp_Mo r A := ⟨h.1,fun k hk => h.2 k (hk.trans_le hr)⟩

theorem fp_Mo.deriv (h : fp_Mo (r+1) A) : fp_Mo r fun n => fi_der (A n) :=
  ⟨h.1.deriv,fun k hk => (h.2 (k+1) (Nat.succ_lt_succ hk)).desde (Eventually.of_forall fun n => by
    ext a b; exact (dMs k fun t => A n t a b).symm)⟩

theorem fp_Mo.cero (h : fp_Mo (r+1) A) : fp_Pal fun n => A n 0 :=
  (h.2 0 (Nat.succ_pos r)).desde (Eventually.of_forall fun n => by ext a b; exact (dM0 fun t => A n t a b).symm)

/-- Regla de integración. -/
theorem fp_Mo.sube (ha : fi_AM A) (h0 : fp_Pal fun n => A n 0)
    (e : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0, fi_der (A n) t = B n t) (h : fp_Mo r B) : fp_Mo (r+1) A := by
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

theorem fp_Mo.mas (hA : fp_Mo r A) (hB : fp_Mo r B) : fp_Mo r fun n t => A n t + B n t := by
  refine ⟨hA.1.mas hB.1,fun k hk => ((hA.2 k hk).mas (hB.2 k hk)).desde ?_⟩
  filter_upwards [hA.1,hB.1] with n a b
  ext i j
  exact dMadd k (a i j) (b i j)

theorem fp_Mo.por (hA : fp_Mo r A) (hB : fp_Mo r B) : fp_Mo r fun n t => A n t * B n t := by
  induction r generalizing A B with
  | zero => exact fp_Mo.nada (hA.1.por hB.1)
  | succ r ih =>
    refine fp_Mo.sube (hA.1.por hB.1) (hA.cero.por hB.cero) ?_
      ((ih hA.deriv (hB.baja (Nat.le_succ r))).mas (ih (hA.baja (Nat.le_succ r)) hB.deriv))
    filter_upwards [hA.1.cerca,hB.1.cerca] with n a b
    filter_upwards [a,b] with t a b using fi_derPor a b

/-! ## 3. Eslabones con parámetro -/

variable {p : ∀ n, LinFis n → ℝ → ℝ} {C : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ}

theorem fp_inicio {u : ∀ n, LinFis n → ℝ → ℝ} (h : fi_Ch fp_lineas (r+1) u) :
    MuestraLinea fun n l => u n l 0 := by
  have := h.2 0 (Nat.succ_pos r)
  simpa only [dM0] using this

theorem fp_inicioTabla {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (h : fi_Ch fp_tablas (r+1) Z) :
    MuestraTabla fun n i j => Z n (i,j) 0 := by
  have := h.2 0 (Nat.succ_pos r)
  simpa only [dM0] using this

/-- El eslabón de una tabla. -/
theorem fp_MoTabla {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (hp : fi_Ch fp_lineas r p) (hZ : fi_Ch fp_tablas r Z) :
    fp_Mo r (fi_eslabonT p fun n t => fi_cruz n fun e => Z n e t) := by
  have an {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (h : fi_An Z) : fi_AM fun n t => fi_cruz n fun e => Z n e t :=
    h.mono fun n a => fi_cruzAnalitica a
  induction r generalizing p Z with
  | zero => exact fp_Mo.nada (fi_eslabonAn hp.1 (an hZ.1))
  | succ r ih =>
    refine fp_Mo.sube (fi_eslabonAn hp.1 (an hZ.1)) ?_ (fi_eslabonDer (D := fun n t => fi_cruz n fun e =>
      _root_.deriv (Z n e) t) hp.1 (an hZ.1) ?_) ((ih hp.deriv (hZ.baja (Nat.le_succ r))).mas
        (ih (hp.baja (Nat.le_succ r)) hZ.deriv))
    · refine fp_palUno (e := ⟨fun n l => p n l 0,some fun n i j => Z n (i,j) 0⟩) ⟨fp_inicio hp,fun T hT => ?_⟩
      rw [← Option.some.inj hT]
      exact fp_inicioTabla hZ
    · filter_upwards [hZ.1] with n a
      filter_upwards [eventually_all.mpr fun e => (a e).eventually_analyticAt] with t a
      ext i j
      exact (fi_cruzDeriva (fun e => (a e).differentiableAt) i j).deriv

/-- El eslabón del proyector axial. -/
theorem fp_MoEje (hp : fi_Ch fp_lineas r p) : fp_Mo r (fi_eslabonT p fun n _ => matE n) := by
  have an : fi_AM fun n _ => matE n := Eventually.of_forall fun n a b => analyticAt_const
  induction r generalizing p with
  | zero => exact fp_Mo.nada (fi_eslabonAn hp.1 an)
  | succ r ih =>
    refine fp_Mo.sube (B := fi_eslabonT (fun n l => _root_.deriv (p n l)) fun n _ => matE n)
      (fi_eslabonAn hp.1 an) (fp_palUno (e := ⟨fun n l => p n l 0,none⟩) ⟨fp_inicio hp,fun T hT => by cases hT⟩)
      ?_ (ih hp.deriv)
    filter_upwards [fi_eslabonDer (D := fun n _ => 0) hp.1 an (Eventually.of_forall fun n =>
      Eventually.of_forall fun t => by ext i j; exact deriv_const _ _)] with n e
    filter_upwards [e] with t e
    rw [e]
    unfold fi_eslabonT
    rw [Matrix.mul_zero,Matrix.mul_zero,add_zero]

end
end ReinasTercero
