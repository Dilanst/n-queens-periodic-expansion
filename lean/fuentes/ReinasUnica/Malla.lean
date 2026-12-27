import ReinasUnica.MallaV

namespace ReinasUnica
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
variable {n : ℕ}

abbrev MatV (n : ℕ) := Matrix (LineasD n) (LineasD n) ℝ

/-- Control por filas para productos de longitud fija. La traza cuesta
una potencia de n, una vez efectuadas las cancelaciones exactas. -/
def CambioV (X Y : ∀ n, MatV n) : Prop :=
  ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Filas (X n) A ∧ Filas (X n - Y n) (C/(n:ℝ)^2)

theorem filasSumaV {X Y : MatV n} {A B : ℝ} (hx : Filas X A) (hy : Filas Y B) :
    Filas (X+Y) (A+B) := by
  intro i
  simp only [Matrix.add_apply]
  refine (sum_le_sum fun j _ => abs_add_le (X i j) (Y i j)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (hx i) (hy i)

theorem filasRestaV {X Y : MatV n} {A B : ℝ} (hx : Filas X A) (hy : Filas Y B) :
    Filas (X-Y) (A+B) := by
  intro i
  simp only [Matrix.sub_apply]
  refine (sum_le_sum fun j _ => abs_sub (X i j) (Y i j)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (hx i) (hy i)

theorem filasPorV {X Y : MatV n} {A B : ℝ} (hb : 0 ≤ B)
    (hx : Filas X A) (hy : Filas Y B) : Filas (X*Y) (A*B) := by
  intro i
  simp only [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ k, |X i k| * B := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hx i) hb

variable {X Y U V : ∀ n, MatV n}

theorem cambioSumaV (hx : CambioV X Y) (hu : CambioV U V) :
    CambioV (fun n => X n + U n) (fun n => Y n + V n) := by
  obtain ⟨A,C,ha,hc,h⟩ := hx
  obtain ⟨B,D,hb,hd,k⟩ := hu
  refine ⟨A+B,C+D,by positivity,by positivity,?_⟩
  filter_upwards [h,k] with n hn kn
  refine ⟨filasSumaV hn.1 kn.1,?_⟩
  rw [add_sub_add_comm,add_div]
  exact filasSumaV hn.2 kn.2

theorem cambioRestaV (hx : CambioV X Y) (hu : CambioV U V) :
    CambioV (fun n => X n - U n) (fun n => Y n - V n) := by
  obtain ⟨A,C,ha,hc,h⟩ := hx
  obtain ⟨B,D,hb,hd,k⟩ := hu
  refine ⟨A+B,C+D,by positivity,by positivity,?_⟩
  filter_upwards [h,k] with n hn kn
  refine ⟨filasRestaV hn.1 kn.1,?_⟩
  rw [show X n - U n - (Y n - V n) = X n - Y n - (U n - V n) by abel,add_div]
  exact filasRestaV hn.2 kn.2

theorem cambioPorV (hx : CambioV X Y) (hu : CambioV U V) :
    CambioV (fun n => X n * U n) (fun n => Y n * V n) := by
  obtain ⟨A,C,ha,hc,h⟩ := hx
  obtain ⟨B,D,hb,hd,k⟩ := hu
  refine ⟨A*B,C*B+(A+C)*D,by positivity,by positivity,?_⟩
  filter_upwards [h,k,eventually_ge_atTop 1] with n hn kn nn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast nn
  have hy : Filas (Y n) (A+C) := by
    have h' := filasRestaV hn.1 hn.2
    rw [sub_sub_cancel] at h'
    exact fun i => (h' i).trans (add_le_add le_rfl (div_le_self hc (one_le_pow₀ hn')))
  refine ⟨filasPorV hb hn.1 kn.1,?_⟩
  rw [show X n * U n - Y n * V n = (X n - Y n) * U n + Y n * (U n - V n)
    by rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel],
    show (C*B+(A+C)*D)/(n:ℝ)^2 = C/(n:ℝ)^2*B + (A+C)*(D/(n:ℝ)^2) by ring]
  exact filasSumaV (filasPorV hb hn.2 kn.1) (filasPorV (by positivity) hy kn.2)

theorem cambioTrazaV (hx : CambioV X Y) :
    Tendsto (fun n => (X n).trace - (Y n).trace) atTop (𝓝 0) := by
  obtain ⟨A,C,_,hc,h⟩ := hx
  have h0 : Tendsto (fun n : ℕ => 6*C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [h,eventually_ge_atTop 1] with n hn nn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard : ((raiz n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)
  rw [Real.norm_eq_abs,← Matrix.trace_sub]
  change |∑ i, (X n - Y n) i i| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : LineasD n, C/(n:ℝ)^2 := by
      refine sum_le_sum fun i _ => ?_
      exact (single_le_sum (f:=fun j => |(X n-Y n) i j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans
        (hn.2 i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_right hcard (show 0 ≤ C/(n:ℝ)^2 by positivity)).trans_eq ?_
      field_simp
      ring

theorem cambioFijoV {A : ℝ} (ha : 0 ≤ A) (h : ∀ᶠ n : ℕ in atTop, Filas (X n) A) :
    CambioV X X := by
  refine ⟨A,0,ha,le_rfl,?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn,by simp [Filas]⟩

theorem baseSinRespuestaV (n : ℕ) :
    diagonalUno n = Matrix.diagonal (baseV n) := rfl

theorem cambioBaseV : CambioV diagonalUno diagonalUno := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  apply cambioFijoV hl
  filter_upwards [eventually_ge_atTop 128,hL] with n hn h
  intro i
  simpa [baseSinRespuestaV,Matrix.diagonal_apply,apply_ite abs] using cotaBaseV hn h i

theorem cambioResolventeV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    CambioV restoGram (corta J 1) := by
  obtain ⟨R,hr,hR⟩ := filasInversaFisica
  refine ⟨R+1,6*D,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 128,hR,he] with n hn h he'
  have hu : Filas (1:MatV n) 1 := fun i => by simp [Matrix.one_apply,apply_ite abs]
  refine ⟨filasRestaV h hu,?_⟩
  rw [show restoGram n - corta J 1 n = (gramCero n)⁻¹ - (1 + corta J 1 n) by
    unfold restoGram; abel]
  exact filasCambioJ hn hd he'

def matrizV (x : VectorR n) : MatV n := Matrix.of (ReinasMascara.cruce (inc n (raiz n)) univ x)

/-- Cada átomo incidente en una fila entra en a lo sumo cuatro columnas. -/
theorem filasCruceV (hn : 128 ≤ n) {A : ℝ} {x : VectorR n} (hx : RelJ x A) :
    Filas (matrizV x) (4*A) := by
  intro i
  let S := inc n (raiz n)
  let f := fun (j : LineasD n) (a : Ind n (raiz n)) =>
    if i ∈ S a ∧ j ∈ S a then |x a| else 0
  have hrow (a) : (∑ j, f j a) ≤ if i ∈ S a then 4*(A*familiaRaiz n 0 a) else 0 := by
    by_cases hi : i ∈ S a
    · simp only [f,hi,true_and,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul]
      have hcard : ((S a).card:ℝ) ≤ 4 := by
        unfold S
        rcases (soporte n (raiz n) a).2.1 with h|h <;> norm_num [h]
      exact mul_le_mul hcard (hx a) (abs_nonneg _) (by norm_num)
    · simp [f,hi]
  calc
    _ ≤ ∑ j, ∑ a, f j a := by
      refine sum_le_sum fun j _ => ?_
      unfold f S matrizV ReinasMascara.cruce
      rw [Matrix.of_apply,← sum_filter]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum fun a _ => hrow a).trans_eq ?_
      have hq : ∑ a ∈ univ.filter (fun a => i ∈ S a), familiaRaiz n 0 a = 1 :=
        (perfilOrigen hn).eq i (mem_univ _)
      rw [← sum_filter,← mul_sum,← mul_sum,hq,mul_one]

theorem cambioCruceV {x z : ∀ n, VectorR n} {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, RelJ (x n) A ∧ RelJ (x n-z n) (C/(n:ℝ)^2)) :
    CambioV (fun n => matrizV (x n)) (fun n => matrizV (z n)) := by
  refine ⟨4*A,4*C,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 128,h] with n hn hm
  refine ⟨filasCruceV hn hm.1,?_⟩
  have hd : matrizV (x n) - matrizV (z n) = matrizV (x n-z n) := by
    ext i j
    simp only [matrizV,Matrix.sub_apply,Matrix.of_apply,ReinasMascara.cruce,
      Pi.sub_apply,sum_sub_distrib]
  rw [hd,mul_div_assoc]
  exact filasCruceV hn hm.2

theorem sumaRelativaV {u v : VectorR n} {A B : ℝ} (hu : RelJ u A) (hv : RelJ v B) :
    RelJ (u+v) (A+B) := by
  intro a
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu a) (hv a))

theorem cambioCruceUnoV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    CambioV (fun n => cruceUno n (vM n)) (fun n => cruceUno n (vCorta J n)) := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  obtain ⟨R,hr,hR⟩ := filasInversaFisica
  apply cambioCruceV (x:=fun n => vM n+aporte1 n) (z:=fun n => vCorta J n+aporte1 n)
    (A:=(1+4*R)*L+L) (C:=24*D*L) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 128,hL,hR,he] with n hn hl' hr' he'
  obtain ⟨hv,_,hδ⟩ := relativasV hn hd hl hr hl' hr' he'
  have ha : aporte1 n = fuenteUno n := funext fun a =>
    (fuenteJota a).2.trans (fuenteJota a).1.symm
  rw [add_sub_add_right_eq_sub,ha]
  exact ⟨sumaRelativaV hv (relativaFuenteV hn hl'),hδ⟩

theorem abreAporteV (v : VectorR n) (a : Ind n (raiz n)) :
    aporte2 (n:=n) v a = 4*campoJota n a*v a + 8/3*(campoJota n a)^2*familiaRaiz n 0 a := by
  by_cases h : (inc n (raiz n) a).card = 4 <;>
    simp [h,aporte2,eDos,eUno,factorM,campoJota]
  ring

theorem cotasAporteV (hn : 128 ≤ n) {A C L : ℝ}
    (hl : 0 ≤ L) (hL : ∀ a, |campoJota n a| ≤ L)
    {v z : VectorR n} (hv : RelJ v A) (hδ : RelJ (v-z) C) :
    RelJ (aporte2 (n:=n) v) (4*L*A+8/3*L^2) ∧
    RelJ (aporte2 (n:=n) v - aporte2 (n:=n) z) (4*L*C) := by
  have aux {x : VectorR n} {B : ℝ} (hx : RelJ x B) (a) :
      |4*campoJota n a*x a| ≤ 4*L*B*familiaRaiz n 0 a := by
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num),mul_assoc (4*L)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hL a) (by norm_num)) (hx a)
      (abs_nonneg _) (by positivity)
  constructor
  · intro a
    rw [abreAporteV,add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add (aux hv a)
    have hq := (perfilOrigen hn).pos a
    rw [abs_of_nonneg (by positivity : 0 ≤ 8/3*(campoJota n a)^2*familiaRaiz n 0 a)]
    apply mul_le_mul_of_nonneg_right _ hq.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL a) _
  · intro a
    rw [Pi.sub_apply,abreAporteV,abreAporteV,add_sub_add_right_eq_sub,← mul_sub]
    exact aux hδ a

theorem cambioCruceDosV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    CambioV (fun n => cruceDos n (vM n) (wM n))
      (fun n => cruceDos n (vCorta J n) (wCorta J n)) := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  obtain ⟨R,hr,hR⟩ := filasInversaFisica
  obtain ⟨C,hc,hC⟩ := errorWPorAtomo hd he
  let A := (1+4*R)*L
  let W := A*(A+0+2*L)+L^2/3
  have ha : 0 ≤ A := by unfold A; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  apply cambioCruceV (x:=fun n => wM n + aporte2 (n:=n) (vM n))
    (z:=fun n => wCorta J n + aporte2 (n:=n) (vCorta J n))
    (A:=(1+4*R)*W+(4*L*A+8/3*L^2)) (C:=C+4*L*(24*D*L)) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 128,hL,hR,he,hC] with n hn hl' hr' he' hc'
  obtain ⟨hv,_,hδ⟩ := relativasV hn hd hl hr hl' hr' he'
  have hw' : RelJ (wM n) ((1+4*R)*W) :=
    cotaAplicaJ hn hr hw hr' (cotaFuenteDosJ hn ha hl' hv)
  obtain ⟨hu,hu'⟩ := cotasAporteV hn hl hl' hv hδ
  rw [add_sub_add_comm,add_div,mul_div_assoc (4*L)]
  exact ⟨sumaRelativaV hw' hu,sumaRelativaV hc' hu'⟩

/-- Al quitar la identidad quedan un cruce sin su diagonal y el producto
del resto de la inversa por el cruce completo. -/
def normalV (X : MatV n) (v : VectorR n) :=
  cruceUno n v + X * cruceUno n v - diagonalUno n

def trazaV (X : MatV n) (v w : VectorR n) :=
  ((X * cruceDos n v w).trace - 2*((X * cruceUno n v) * diagonalUno n).trace -
    (normalV X v * normalV X v).trace)/4

theorem trazaEnV (hn : 128 ≤ n) (hd : 0 < detFis n) :
    ((∑ i, pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i)) +
      pares n (restoGram n) (kDos n) - pares n (normalUno n) (normalUno n))/4 =
    trazaV (restoGram n) (vM n) (wM n) := by
  obtain ⟨hu,hv⟩ := normalizaGiros hd
  have hg : giroUno n = cruceUno n (vM n) + restoGram n * cruceUno n (vM n) := by
    rw [giroUno,restoGram,Matrix.sub_mul,Matrix.one_mul]
    abel
  have hg' : giroDos n =
      cruceDos n (vM n) (wM n) + restoGram n * cruceDos n (vM n) (wM n) := by
    rw [giroDos,restoGram,Matrix.sub_mul,Matrix.one_mul]
    abel
  have hnorm : normalUno n = normalV (restoGram n) (vM n) := by rw [hu,hg]; rfl
  have ht : (cruceDos n (vM n) (wM n)).trace = (diagonalDos n).trace :=
    sum_congr rfl fun i _ => (diagonalesCruce hn hd i).2.2
  have hc : (normalUno n * diagonalUno n).trace =
      (restoGram n * cruceUno n (vM n) * diagonalUno n).trace := by
    apply sum_congr rfl
    intro i _
    change (normalUno n * diagonalUno n) i i = (restoGram n * cruceUno n (vM n) * diagonalUno n) i i
    rw [hu,hg,diagonalUno,Matrix.mul_diagonal,Matrix.mul_diagonal,Matrix.sub_apply,
      Matrix.add_apply,(diagonalesCruce hn hd i).2.1]
    unfold diagonalUno
    ring
  have h₂ : (normalDos n).trace = (kDos n).trace + pares n (restoGram n) (kDos n) :=
    descomponeTraza n (kDos n)
  have ht' : (normalDos n).trace =
      (restoGram n * cruceDos n (vM n) (wM n)).trace -
        2*(restoGram n * cruceUno n (vM n) * diagonalUno n).trace := by
    rw [hv,hg',Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_add,ht,Matrix.trace_smul,
      smul_eq_mul,hc]
    ring
  have hp : pares n (normalUno n) (normalUno n) = (normalUno n * normalUno n).trace := rfl
  rw [← (trazasSimples hn hd).2,← h₂,ht',hp,hnorm]
  rfl

theorem limiteTrazaV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    Tendsto (fun n => trazaV (restoGram n) (vM n) (wM n) -
      trazaV (corta J 1 n) (vCorta J n) (wCorta J n)) atTop (𝓝 0) := by
  have hx := cambioResolventeV hd he
  have hu := cambioCruceUnoV hd he
  have hxu := cambioPorV hx hu
  have hy := cambioRestaV (cambioSumaV hu hxu) cambioBaseV
  have h₁ := cambioTrazaV (cambioPorV hx (cambioCruceDosV hd he))
  have h₂ := cambioTrazaV (cambioPorV hxu cambioBaseV)
  have h₃ := cambioTrazaV (cambioPorV hy hy)
  have ht := ((h₁.sub (h₂.const_mul 2)).sub h₃).div_const 4
  rw [mul_zero,sub_zero,sub_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards with n
  unfold trazaV normalV
  ring

/-- La corrección de calibre cancela la traza con G y con la diagonal
antes de introducir la aproximación. -/
theorem calibreEnV (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (∑ i, pesoCalibre n i * (-diagonalUno n i i)) =
      (restoGram n * (gramCero n * diagonalUno n)).trace := by
  rw [restoGram,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gramRegular hd))]
  apply sum_congr rfl
  intro i _
  change pesoCalibre n i * (-diagonalUno n i i) =
    ((1-gramCero n)*diagonalUno n) i i
  rw [diagonalUno,Matrix.mul_diagonal,Matrix.diagonal_apply_eq,
    Matrix.sub_apply,Matrix.one_apply_eq,(diagonalesCruce hn hd i).1]
  ring

def primeroV (J : Linea → Linea → ℝ) (n : ℕ) :=
  (n:ℝ)*mediaRespuesta n 0 0 + (dFija n 0 0).uno/4 +
    3/2*marcaV n (vCorta J n) +
    (n:ℝ)/2*(corta J 1 n * cruceUno n (vCorta J n)).trace

theorem diferenciaPrimeroV (hn : 128 ≤ n) (hd : 0 < detFis n) (J : Linea → Linea → ℝ) :
    bloqueUno n (vCorta J n) (corta J 1 n) (kCorta J n) - primeroV J n =
    (n:ℝ)/2 * pares n (restoGram n - corta J 1 n) (gramCero n * diagonalUno n) := by
  have hp (X Y : MatV n) : pares n X Y = (X*Y).trace := rfl
  unfold bloqueUno primeroV kCorta
  dsimp only
  rw [calibreEnV hn hd,hp,hp,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub]
  ring

theorem limitePrimeroV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    Tendsto (fun n => bloqueUno n (vCorta J n) (corta J 1 n) (kCorta J n) - primeroV J n)
      atTop (𝓝 0) := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  have h0 : Tendsto (fun n : ℕ => 57*D*L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 128,detFisPos,he,hL] with n hn hg h hl'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : (∑ i, ∑ j, |(gramCero n * diagonalUno n) j i|) ≤ 114*n*L := by
    calc
      _ ≤ ∑ i, ∑ j, |gramCero n j i| * L := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [diagonalUno,Matrix.mul_diagonal,abs_mul]
        exact mul_le_mul_of_nonneg_left (cotaBaseV hn hl' i) (abs_nonneg _)
      _ ≤ _ := by
        simp_rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sumaGramJ hn) hl
  rw [Real.norm_eq_abs,diferenciaPrimeroV hn hg,abs_mul,abs_of_pos (show (0:ℝ)<n/2 by positivity)]
  refine (mul_le_mul_of_nonneg_left ((cotaPares n h).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity : (0:ℝ) ≤ n/2)).trans_eq ?_
  field_simp
  ring

/-- Con el mismo núcleo se evalúan ambas respuestas y las dos trazas.
La diagonal de primer orden sólo depende de aporte1. -/
def mallaV (J : Linea → Linea → ℝ) (n : ℕ) :=
  parteV n (vCorta J n) + 5/2*marcaW n (wCorta J n) +
    trazaV (corta J 1 n) (vCorta J n) (wCorta J n) +
    primeroV J n

theorem diferenciaMallaV (hn : 128 ≤ n) (hd : 0 < detFis n) (J : Linea → Linea → ℝ) :
    comunJ J n - mallaV J n =
      (parteV n (vM n) - parteV n (vCorta J n)) +
      (trazaV (restoGram n) (vM n) (wM n) -
        trazaV (corta J 1 n) (vCorta J n) (wCorta J n)) +
      (bloqueUno n (vCorta J n) (corta J 1 n) (kCorta J n) - primeroV J n) := by
  unfold comunJ bloqueDosJ mallaV parteV
  dsimp only
  rw [trazaEnV hn hd]
  ring

/-- La sustitución simultánea de las dos respuestas en la parte local
del segundo orden conserva el precio cuadrático. -/
theorem precioLocalV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |(respuestaJ J n - comunJ J n) + (parteV n (vM n) - parteV n (vCorta J n))| ≤
        K/(n:ℝ)^2 := by
  obtain ⟨C,hc,hC⟩ := precioParteV hd he
  obtain ⟨A,ha,hA⟩ := cotaComun hd he
  refine ⟨A+C,by positivity,?_⟩
  filter_upwards [hC,hA] with n hc' ha'
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add ha' hc')

theorem errorMallaV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    Tendsto (fun n => sumaPares n - mallaV J n) atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := precioLocalV hd he
  have h0 : Tendsto (fun n : ℕ => K/(n:ℝ)^2) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono' _ ?_ (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_self_pow₀ (by exact_mod_cast hn) (by decide : 2 ≠ 0)
  have hm : Tendsto (fun n => (respuestaJ J n - comunJ J n) +
      (parteV n (vM n) - parteV n (vCorta J n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    simpa only [Real.norm_eq_abs] using hK
  have ht := (((sustituyeRespuesta hd he).1.add hm).add (limiteTrazaV hd he)).add
    (limitePrimeroV hd he)
  rw [add_zero,add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn h
  linear_combination -diferenciaMallaV hn h J

/-- Se retiene el control cúbico de entradas en el propio testigo. -/
def perfilV := inversaDeRaiz.choose
def nucleoV := inversaDeRaiz.choose_spec.choose

theorem controlNucleoV :
    nucleoFisicoJ perfilV nucleoV ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      Entradas (restoGram n - corta nucleoV.J 1 n) (D*(1/(n:ℝ))^3) := by
  obtain ⟨C,m,hp,h⟩ := inversaDeRaiz.choose_spec.choose_spec
  refine ⟨hp,|C 1|,abs_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact h n hn 1 le_rfl

def AfinV : Prop :=
  ∃ a b : ℝ, Tendsto (fun n : ℕ => mallaV nucleoV.J n - n*a) atTop (𝓝 b)

theorem limiteMallaV :
    Tendsto (fun n => sumaPares n - mallaV nucleoV.J n) atTop (𝓝 0) := by
  obtain ⟨D,hd,he⟩ := controlNucleoV.2
  exact errorMallaV hd he

/-- Las dos elecciones existenciales conservan los coeficientes.
No se requiere identificar sus núcleos por igualdad puntual. -/
theorem puenteComunV :
    Tendsto (fun n => comunJ nucleoComun.J n - mallaV nucleoV.J n) atTop (𝓝 0) := by
  have ht := limiteMallaV.sub errorComun
  rw [sub_zero] at ht
  exact ht.congr' (Eventually.of_forall (by intro n; ring))

theorem mismosCoeficientesV (a b : ℝ) :
    Tendsto (fun n : ℕ => comunJ nucleoComun.J n - n*a) atTop (𝓝 b) ↔
    Tendsto (fun n : ℕ => mallaV nucleoV.J n - n*a) atTop (𝓝 b) := by
  constructor
  · intro h
    have ht := h.sub puenteComunV
    rw [sub_zero] at ht
    exact ht.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have ht := h.add puenteComunV
    rw [add_zero] at ht
    exact ht.congr' (Eventually.of_forall (by intro n; ring))

theorem afinVIff : AfinComun ↔ AfinV :=
  exists_congr fun a => exists_congr (mismosCoeficientesV a)

/-- Se vinculan también las diagonales libres a una casilla incidente.
Las dos sumas de A y A² leen las cuatro líneas de la misma casilla. -/
def leeBaseV (n : ℕ) (a : Ind n (raiz n)) :=
  ∑ i ∈ inc n (raiz n) a, baseV n i

def leeCuadradoV (n : ℕ) (a : Ind n (raiz n)) :=
  ∑ i ∈ inc n (raiz n) a, (baseV n i)^2

theorem diagonalPrimeraV (n : ℕ) :
    (dFija n 0 0).uno = ∑ a, ((inc n (raiz n) a).card:ℝ) * aporte2 (n:=n) 0 a -
      ∑ a, leeBaseV n a * aporte1 n a := by
  have h : (∑ i, (baseV n i)^2) = ∑ a, leeBaseV n a * aporte1 n a := by
    unfold leeBaseV
    rw [← incidenciaV]
    simp only [baseV,pow_two]
  change (∑ i, ((∑ a ∈ vecinosM n i, aporte2 (n:=n) 0 a) - (baseV n i)^2)) = _
  rw [sum_sub_distrib,cuentaVecinos,h]

theorem diagonalSegundaV (v : VectorR n) :
    (dFija n v 0).dos =
      ∑ a, (((inc n (raiz n) a).card:ℝ)*aporte3 (n:=n) v 0 a -
        3*(leeBaseV n a * aporte2 (n:=n) v a) + 2*(leeCuadradoV n a * aporte1 n a)) := by
  have h : (∑ i, (baseV n i)^3) = ∑ a, leeCuadradoV n a * aporte1 n a := by
    unfold leeCuadradoV
    rw [← incidenciaV]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]; rfl
  change (∑ i, ((∑ a ∈ vecinosM n i, aporte3 (n:=n) v 0 a) -
    3*baseV n i*(∑ a ∈ vecinosM n i, aporte2 (n:=n) v a) + 2*(baseV n i)^3)) = _
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc (3:ℝ),← mul_sum]
  rw [cuentaVecinos,incidenciaV,h]
  rfl

def celdaUnoV (x y u : ℝ) := 9/2*x*y + 27/2*x^3 - 3/4*x^2*u

def celdaDosV (x y z u t : ℝ) :=
  5/2*(x*z+y^2) + 41*x^2*y + 257/4*x^4 - (3*x*y+6*x^3)*u + 1/2*x^2*t

theorem casillasUnoV (hn : 0 < n) (v : VectorR n) :
    (n:ℝ)*mediaRespuesta n 0 0 + (dFija n 0 0).uno/4 + 3/2*marcaV n v =
    (∑ a ∈ interiorT n, celdaUnoV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a) (leeBaseV n a))/(n:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold mediaRespuesta interiorT marcaV
  rw [diagonalPrimeraV,← sum_sub_distrib,sum_filter,sum_filter,sum_div,mul_sum,
    sum_div,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (inc n (raiz n) a).card = 4
  · simp only [h,if_true,polUno,Pi.zero_apply,aporte2,aporte1,eDos,eUno,factorM,
      campoJota,celdaUnoV]
    push_cast
    field_simp
    ring
  · simp [h,aporte1,aporte2,eDos,eUno,factorM,campoJota]

theorem casillasDosV (hn : 0 < n) (v w : VectorR n) :
    parteV n v + 5/2*marcaW n w =
    (∑ a ∈ interiorT n, celdaDosV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a)
      ((n:ℝ)*w a) (leeBaseV n a) (leeCuadradoV n a))/(n:ℝ)^2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold parteV mediaSegunda marcaW interiorT
  rw [diagonalSegundaV,sum_filter,sum_filter,sum_filter,sum_div,sum_div,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (inc n (raiz n) a).card = 4
  · simp only [h,if_true,polDos,Pi.zero_apply,aporte3,aporte2,aporte1,eTres,eDos,eUno,
      factorM,celdaDosV]
    push_cast
    field_simp
    ring
  · simp [h,aporte1,aporte2,aporte3,eTres,eDos,eUno,factorM]

/-- Identidad de las dos respuestas en la normalización de la malla.
El segundo argumento de respuesta w corresponde a una derivada de orden dos. -/
theorem mallaPorCasillasV (hn : 0 < n) (J : Linea → Linea → ℝ) :
    let v := vCorta J n
    let w := wCorta J n
    let X := corta J 1 n
    mallaV J n =
      (∑ a ∈ interiorT n, celdaDosV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a)
        ((n:ℝ)*w a) (leeBaseV n a) (leeCuadradoV n a))/(n:ℝ)^2 +
      trazaV X v w +
      ((∑ a ∈ interiorT n, celdaUnoV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a)
        (leeBaseV n a))/(n:ℝ) + (n:ℝ)/2*(X * cruceUno n v).trace) := by
  dsimp only [mallaV,primeroV]
  rw [casillasUnoV hn,casillasDosV hn]

/-- Fórmulas sin división por la masa de la casilla ni de la vacancia.
Se usan los mismos cruces y el mismo núcleo en ambas respuestas. -/
def coeficienteV (J : Linea → Linea → ℝ) (n : ℕ) : VectorR n := fun a =>
  campoJota n a - lecturaJ (1 + corta J 1 n) (fuenteUno n) a

def segundaFuenteV (J : Linea → Linea → ℝ) (n : ℕ) : VectorR n := fun a =>
  familiaRaiz n 0 a * ((coeficienteV J n a)^2 +
    2*campoJota n a*coeficienteV J n a + (campoJota n a)^2/3)

theorem primeraSinCocienteV (J : Linea → Linea → ℝ) (n : ℕ) :
    vCorta J n = fun a => familiaRaiz n 0 a * coeficienteV J n a := by
  funext a
  change fuenteUno n a - familiaRaiz n 0 a * lecturaJ (1 + corta J 1 n) (fuenteUno n) a = _
  rw [(fuenteJota a).1,coeficienteV,mul_sub]

theorem segundaSinCocienteV (J : Linea → Linea → ℝ) (n : ℕ) :
    wCorta J n = aplicaJ (1+corta J 1 n) (segundaFuenteV J n) := by
  have h : fuenteDos n (vCorta J n) = segundaFuenteV J n := by
    funext a
    have sq (q t : ℝ) : (q*t)^2/q = q*t^2 := by
      by_cases hq : q = 0
      · simp [hq]
      rw [show (q*t)^2 = q*t^2*q by ring,mul_div_cancel_right₀ _ hq]
    rw [primeraSinCocienteV,fuenteDos,segundaFuenteV,sq]
    by_cases hi : (inc n (raiz n) a).card = 4 <;> simp [hi,campoJota]
    ring
  rw [wCorta,h]

/-- Sólo aparecen longitudes uno, dos y tres. El último producto conserva
su orden, también cuando los índices externos coinciden. -/
theorem gradoTresV {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : ℝ) (G J : Matrix ι ι ℝ) :
    ReinasOperador.regular h G J 1 =
    -G - h • (G*J + J*G + J*J) - h • (h • (J*(G*J))) := by
  simp only [ReinasOperador.regular,ReinasOperador.serie,ReinasOperador.compone,
    ReinasOperador.encadena,mul_zero,smul_zero,add_zero,mul_neg,smul_neg,mul_add,
    mul_smul_comm,smul_add]
  abel

theorem cortaEnTresV (hn : 0 < n) (J : Linea → Linea → ℝ) :
    let h := 1/(n:ℝ)
    let G := mallaPesos hn (tablaRaiz n)
    let B := muestraInv (lineaFis (hn:=hn)) J
    corta J 1 n = (h • (-G - h • (G*B + B*G + B*B) - h • (h • (B*(G*B))))).submatrix
      (lineasHojas hn) (lineasHojas hn) := by
  simp only [ReinasExtraccion.corta,dif_pos hn,gradoTresV]

end
end ReinasUnica
