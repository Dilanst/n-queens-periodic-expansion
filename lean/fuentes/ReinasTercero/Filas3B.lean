import ReinasTercero.Filas3A

/-! # Chorros de lecturas, de márgenes y de cruces, y la ecuación lineal con la inversa de la raíz

Si (1 + D) u + H(G) u = b cerca de t = 0, con G la tabla de la raíz y D nula en t = 0, y G, D y b tienen r
chorros regulares, también los tiene u. En t = 0 es `LeyInversaRegular`; la derivada de u cumple otra ecuación
con la misma parte izquierda. No hace falta la inversa fuera de t = 0. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
open ReinasTasas (dM dMc dM0 dMs dMadd dMsub dMmul dMsum)
noncomputable section
open scoped Classical

variable {r n : ℕ}

/-! ## 1. Leer, sumar en una línea y cruzar -/

/-- Leer un vector de líneas en la línea de la familia F de cada casilla. -/
theorem fi_Ch.lee {u : ∀ n, LinFis n → ℝ → ℝ} (h : fi_Ch fi_lineas r u) (F : Fam) :
    fi_Ch fi_tablas r fun n (e : Fin n × Fin n) => u n (ma_Lin n F e) :=
  ⟨h.1.mono fun _ a _ => a _,fun k hk =>
    LineaRegular.co_lectura (u := fun n l => dM k (u n l)) (h.2 k hk) F⟩

/-- El margen normalizado de una tabla con chorros regulares. -/
theorem fi_Ch.margen (hM : LeyMargen) {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (h : fi_Ch fi_tablas r Z) :
    fi_Ch fi_lineas r fun n l t => ma_Mar n (fun i j => Z n (i,j) t) l.val := by
  have an {n : ℕ} (a : ∀ e, AnalyticAt ℝ (Z n e) 0) (l : LinFis n) (e : Fin n × Fin n) :
      AnalyticAt ℝ (fun t => delta l.val (lineaC n l.val.1 e) * Z n e t) 0 := analyticAt_const.fun_mul (a e)
  have e (n : ℕ) (l : LinFis n) : (fun t => ma_Mar n (fun i j => Z n (i,j) t) l.val) =
      fun t => (1/(n:ℝ)) * ∑ e : Fin n × Fin n, delta l.val (lineaC n l.val.1 e) * Z n e t := by
    funext t
    unfold ma_Mar
    congr 1
    exact sum_congr rfl fun e _ => mul_comm _ _
  constructor
  · filter_upwards [h.1] with n a l
    rw [e]
    exact analyticAt_const.fun_mul (Finset.analyticAt_sum
      (f := fun e t => delta l.val (lineaC n l.val.1 e) * Z n e t) _ fun e _ => an a l e)
  · intro k hk
    refine fi_lineas.desde (hM (fun n i j => dM k (Z n (i,j))) (h.2 k hk)) ?_
    filter_upwards [h.1] with n a l
    rw [e,dMmul k _ (Finset.analyticAt_sum (f := fun e t => delta l.val (lineaC n l.val.1 e) * Z n e t) _
      fun e _ => an a l e),dMsum _ (fun e t => delta l.val (lineaC n l.val.1 e) * Z n e t) k (an a l)]
    unfold ma_Mar
    congr 1
    exact sum_congr rfl fun e _ => by rw [dMmul k _ (a e),mul_comm]

/-- La matriz de cruces de una tabla, dividida por n. -/
def fi_cruz (n : ℕ) (Z : Fin n × Fin n → ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => cruceFis n (fun i j => Z (i,j)/n) a.val b.val

theorem fi_matH (Z : Fin n × Fin n → ℝ) : (matH n fun i j => Z (i,j)/n) = fi_cruz n Z + matE n := rfl

/-- La matriz de cruces aplicada a un vector es un margen. -/
theorem fi_cruzAccion (Z : Fin n × Fin n → ℝ) (u : LinFis n → ℝ) (l : LinFis n) :
    (fi_cruz n Z).mulVec u l =
      ma_Mar n (fun i j => Z (i,j) * ∑ F, if l.val.1 = F then 0 else u (ma_Lin n F (i,j))) l.val := by
  have a (b : LinFis n) : fi_cruz n Z l b * u b =
      ∑ e : Fin n × Fin n, Z e / n * delta l.val (lineaC n l.val.1 e) *
        (delta b.val (lineaC n b.val.1 e) * if l.val.1 = b.val.1 then 0 else u b) := by
    unfold fi_cruz cruceFis
    rw [Matrix.of_apply]
    split_ifs with h
    · simp
    · rw [sum_mul]; exact sum_congr rfl fun e _ => by ring
  change ∑ b, fi_cruz n Z l b * u b = _
  unfold ma_Mar
  simp only [a]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,ma_porCasilla e fun b : LinFis n => if l.val.1 = b.val.1 then 0 else u b]
  change _ * (∑ F, if l.val.1 = F then 0 else u (ma_Lin n F e)) = _
  ring

/-- Los cruces de una tabla con chorros regulares aplicados a un vector con chorros regulares. -/
theorem fi_Ch.cruza (hM : LeyMargen) {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} {u : ∀ n, LinFis n → ℝ → ℝ}
    (hZ : fi_Ch fi_tablas r Z) (hu : fi_Ch fi_lineas r u) :
    fi_Ch fi_lineas r fun n l t => (fi_cruz n fun e => Z n e t).mulVec (fun b => u n b t) l := by
  have h (G : Fam) : fi_Ch fi_lineas r fun n l t => (if l.val.1 = G then 1 else 0) *
      ma_Mar n (fun i j => Z n (i,j) t * ∑ F, if G = F then 0 else u n (ma_Lin n F (i,j)) t) l.val := by
    refine (fi_Ch.cte (co_lineaCte fun F => if F = G then 1 else 0)).por (fi_Ch.margen hM
      (Z := fun n e t => Z n e t * ∑ F, if G = F then 0 else u n (ma_Lin n F e) t) ?_)
    refine hZ.por (fi_Ch.suma univ fun F _ => ?_)
    by_cases hF : G = F
    · simp only [if_pos hF]; exact fi_Ch.cte (fi_tablas.cte 0)
    · simp only [if_neg hF]; exact hu.lee F
  refine (fi_Ch.suma univ fun G _ => h G).igual fun n _ l t => ?_
  rw [fi_cruzAccion]
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_univ _)]

/-! ## 2. La inversa de la raíz -/

/-- Desde un tamaño, la inversa de la raíz lo es por los dos lados. -/
theorem fi_dosLados : ∀ᶠ n : ℕ in atTop,
    inversaT tablaRaiz n * (1 + matH n fun i j => tablaRaiz n i j / n) = 1 ∧
      (1 + matH n fun i j => tablaRaiz n i j / n) * inversaT tablaRaiz n = 1 := by
  obtain ⟨P,hP,_,h⟩ := co_raizCerca
  obtain ⟨L,_,_,hL⟩ := co_inversa hP
  obtain ⟨C,N,_,hC⟩ := hL 0 tablaRaiz h
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  exact ⟨(hC n hn hp).izquierda,(hC n hn hp).derecha⟩

/-- `LeyInversaRegular` en la raíz. -/
theorem fi_responde (hI : LeyInversaRegular) (hR : LeyMasasRegular) {m : ∀ n, LinFis n → ℝ}
    (hm : LineaRegular m) : LineaRegular fun n => (inversaT tablaRaiz n).mulVec (m n) := by
  obtain ⟨P,hP,_,h⟩ := co_raizCerca
  exact hI hP tablaRaiz hR h m hm

/-! ## 3. La ecuación lineal -/

/-- La derivada de la matriz de cruces, entrada a entrada. -/
theorem fi_cruzDeriva {G : Fin n × Fin n → ℝ → ℝ} {t : ℝ} (h : ∀ e, DifferentiableAt ℝ (G e) t)
    (a b : LinFis n) : HasDerivAt (fun s => fi_cruz n (fun e => G e s) a b)
      (fi_cruz n (fun e => deriv (G e) t) a b) t := by
  unfold fi_cruz cruceFis
  simp only [Matrix.of_apply]
  split_ifs with hF
  · exact hasDerivAt_const t (0:ℝ)
  · exact HasDerivAt.sum fun e _ =>
      ((((h (e.1,e.2)).hasDerivAt.div_const (n:ℝ)).mul_const _).mul_const _)

/-- La ecuación de la derivada, para n fijo. -/
theorem fi_derivaEcuacion {G : Fin n × Fin n → ℝ → ℝ} {D u b : LinFis n → ℝ → ℝ}
    (hG : ∀ e, AnalyticAt ℝ (G e) 0) (hD : ∀ l, AnalyticAt ℝ (D l) 0) (hu : ∀ l, AnalyticAt ℝ (u l) 0)
    (e : ∀ᶠ t : ℝ in 𝓝 0, ∀ l, (1 + D l t) * u l t +
      (matH n fun i j => G (i,j) t / n).mulVec (fun l => u l t) l = b l t) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ l, (1 + D l t) * deriv (u l) t +
      (matH n fun i j => G (i,j) t / n).mulVec (fun l => deriv (u l) t) l =
        deriv (b l) t - deriv (D l) t * u l t -
          (fi_cruz n fun e => deriv (G e) t).mulVec (fun l => u l t) l := by
  filter_upwards [eventually_eventually_nhds.mpr e,eventually_all.mpr fun e => (hG e).eventually_analyticAt,
    eventually_all.mpr fun l => (hD l).eventually_analyticAt,
    eventually_all.mpr fun l => (hu l).eventually_analyticAt] with t e aG aD au l
  have h1 : HasDerivAt (fun s => (matH n fun i j => G (i,j) s / n).mulVec (fun l => u l s) l)
      (∑ c, (fi_cruz n (fun e => deriv (G e) t) l c * u c t +
        (matH n fun i j => G (i,j) t / n) l c * deriv (u c) t)) t := by
    change HasDerivAt (fun s => ∑ c, (matH n fun i j => G (i,j) s / n) l c * u c s) _ t
    refine HasDerivAt.sum (A := fun c s => (matH n fun i j => G (i,j) s / n) l c * u c s) fun c _ => ?_
    refine HasDerivAt.mul ?_ (au c).differentiableAt.hasDerivAt
    change HasDerivAt (fun s => fi_cruz n (fun e => G e s) l c + matE n l c) _ t
    exact (fi_cruzDeriva (fun e => (aG e).differentiableAt) l c).add_const _
  have h2 := ((((aD l).differentiableAt.hasDerivAt.const_add 1).mul (au l).differentiableAt.hasDerivAt).add
    h1).congr_of_eventuallyEq (f₁ := b l) (e.mono fun s hs => (hs l).symm)
  rw [h2.deriv,sum_add_distrib]
  change _ = deriv (D l) t * u l t + (1 + D l t) * deriv (u l) t + ((fi_cruz n fun e => deriv (G e) t).mulVec
    (fun l => u l t) l + (matH n fun i j => G (i,j) t / n).mulVec (fun l => deriv (u l) t) l) - _ - _
  ring

/-- La solución de la ecuación lineal tiene tantos chorros regulares como los datos. -/
theorem fi_resuelve (hM : LeyMargen) (hI : LeyInversaRegular) (hR : LeyMasasRegular)
    {G : ∀ n, Fin n × Fin n → ℝ → ℝ} {D : ∀ n, LinFis n → ℝ → ℝ}
    (hG0 : ∀ᶠ n : ℕ in atTop, ∀ e, G n e 0 = tablaRaiz n e.1 e.2) (hD0 : ∀ᶠ n : ℕ in atTop, ∀ l, D n l 0 = 0)
    (r : ℕ) {u b : ∀ n, LinFis n → ℝ → ℝ} (hG : fi_Ch fi_tablas r G) (hD : fi_Ch fi_lineas r D)
    (hb : fi_Ch fi_lineas r b) (hu : fi_An u)
    (e : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0, ∀ l, (1 + D n l t) * u n l t +
      (matH n fun i j => G n (i,j) t / n).mulVec (fun l => u n l t) l = b n l t) : fi_Ch fi_lineas r u := by
  induction r generalizing u b with
  | zero => exact fi_Ch.nada hu
  | succ r ih =>
    have hG' := hG.baja (Nat.le_succ r)
    have hD' := hD.baja (Nat.le_succ r)
    have h := ih hG' hD' (hb.baja (Nat.le_succ r)) hu e
    refine fi_Ch.sube (g := fun n l => deriv (u n l)) hu ?_
      (Eventually.of_forall fun n l => Eventually.of_forall fun t => rfl) (ih hG' hD'
        ((hb.deriv.menos (hD.deriv.por h)).menos (hG.deriv.cruza hM h)) hu.deriv ?_)
    · have h0 : LineaRegular fun n l => b n l 0 := by
        have := hb.2 0 (Nat.succ_pos r)
        simpa only [dM0] using this
      refine fi_lineas.desde (fi_responde hI hR h0) ?_
      filter_upwards [e,hG0,hD0,fi_dosLados] with n e g d x l
      have k : (1 + matH n fun i j => tablaRaiz n i j / n).mulVec (fun l => u n l 0) = fun l => b n l 0 := by
        funext l
        rw [← e.self_of_nhds l,d l,add_zero,one_mul,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
        simp only [g]
      rw [← k,Matrix.mulVec_mulVec,x.1,Matrix.one_mulVec]
    · filter_upwards [e,hG.1,hD.1,hu] with n e a1 a2 a3 using fi_derivaEcuacion a1 a2 a3 e

end
end ReinasTercero
