import ReinasCorrespondencia.Interior

namespace ReinasCorrespondencia
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
variable {n : ℕ}

/-- Cota relativa incluso en los átomos de vacancia. -/
def RelJ (x : VectorR n) (c : ℝ) : Prop :=
  ∀ a, |x a| ≤ c * familiaRaiz n 0 a

def lecturaJ (X : Matrix (LineasD n) (LineasD n) ℝ) (x : VectorR n) :=
  ReinasMascara.lectura (inc n (raiz n))
    (X.mulVec (ReinasMascara.margen (inc n (raiz n)) univ x))

def aplicaJ (X : Matrix (LineasD n) (LineasD n) ℝ) (x : VectorR n) : VectorR n :=
  restaMargen (inc n (raiz n)) (familiaRaiz n 0) X x

theorem cotaLecturaJ (hn : 128 ≤ n)
    {X : Matrix (LineasD n) (LineasD n) ℝ} {x : VectorR n} {R L : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hX : Filas X R) (hx : RelJ x L)
    (a : Ind n (raiz n)) :
    |lecturaJ X x a| ≤ 4*(R*L) := by
  let f := ReinasMascara.margen (inc n (raiz n)) univ x
  have hf (i : LineasD n) : |f i| ≤ L := by
    unfold f ReinasMascara.margen
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => hx a)).trans_eq ?_)
    have hq : ∑ a ∈ vecinosM n i, familiaRaiz n 0 a = 1 := (perfilOrigen hn).eq i (mem_univ _)
    unfold vecinosM at hq
    rw [← Finset.mul_sum,hq,mul_one]
  have hg (i : LineasD n) : |X.mulVec f i| ≤ R*L := by
    rw [Matrix.mulVec,dotProduct]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, |X i j| * L := by
        refine sum_le_sum (fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hX i) hl
  unfold lecturaJ ReinasMascara.lectura
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hg i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases (soporte n (raiz n) a).2.1 with h|h <;> norm_num [h]

theorem cotaAplicaJ (hn : 128 ≤ n)
    {X : Matrix (LineasD n) (LineasD n) ℝ} {x : VectorR n} {R L : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hX : Filas X R) (hx : RelJ x L) :
    RelJ (aplicaJ X x) ((1+4*R)*L) := by
  intro a
  have hq := (perfilOrigen hn).pos a
  change |x a - familiaRaiz n 0 a * lecturaJ X x a| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hq]
  exact (add_le_add (hx a) (mul_le_mul_of_nonneg_left
    (cotaLecturaJ hn hr hl hX hx a) hq.le)).trans_eq (by ring)

theorem cotaCambioJ (hn : 128 ≤ n)
    {X Y : Matrix (LineasD n) (LineasD n) ℝ} {x : VectorR n} {R L : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hXY : Filas (X-Y) R) (hx : RelJ x L) :
    RelJ (aplicaJ X x - aplicaJ Y x) (4*(R*L)) := by
  intro a
  have hq := (perfilOrigen hn).pos a
  have he : (aplicaJ X x - aplicaJ Y x) a =
      -familiaRaiz n 0 a * lecturaJ (X-Y) x a := by
    change x a - familiaRaiz n 0 a * lecturaJ X x a -
      (x a - familiaRaiz n 0 a * lecturaJ Y x a) = _
    simp only [lecturaJ,Matrix.sub_mulVec,ReinasMascara.lectura,Pi.sub_apply,Finset.sum_sub_distrib]
    ring
  rw [he,abs_mul,abs_neg,abs_of_pos hq,mul_comm]
  exact mul_le_mul_of_nonneg_right (cotaLecturaJ hn hr hl hXY hx a) hq.le

theorem filasCambioJ (hn : 128 ≤ n) {D : ℝ} (hd : 0 ≤ D)
    {J : Linea → Linea → ℝ}
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    Filas ((gramCero n)⁻¹ - (1+corta J 1 n)) (6*D/(n:ℝ)^2) := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : ((raiz n).card : ℝ) ≤ 6*n := by
    exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)
  rw [show (gramCero n)⁻¹ - (1+corta J 1 n) = restoGram n - corta J 1 n by
    unfold restoGram;abel]
  intro i
  refine (sum_le_sum (fun j _ => he i j)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D*(1/(n:ℝ))^3 by positivity)).trans_eq ?_
  field_simp;ring

/-- Diferencia exacta de la segunda fuente. Sólo aparece un cociente y
su denominador se cancela con la cota relativa de las dos respuestas. -/
theorem restaDosJ (v z : VectorR n) (a : Ind n (raiz n)) :
    (fuenteDos n v - fuenteDos n z) a =
      (v a-z a)*((v a+z a)/familiaRaiz n 0 a + 2*campoJota n a) := by
  by_cases h : (inc n (raiz n) a).card = 4 <;>
    simp only [fuenteDos,Pi.sub_apply,campoJota,h,if_true,if_false,div_eq_mul_inv] <;> ring

theorem cotaRestaDosJ (hn : 128 ≤ n) {v z : VectorR n} {A B L E : ℝ}
    (he : 0 ≤ E) (hL : ∀ a, |campoJota n a| ≤ L)
    (hv : RelJ v A) (hz : RelJ z B) (hvz : RelJ (v-z) E) :
    RelJ (fuenteDos n v - fuenteDos n z) (E*(A+B+2*L)) := by
  intro a
  have hq := (perfilOrigen hn).pos a
  have h : |(v a + z a)/familiaRaiz n 0 a + 2*campoJota n a| ≤ A+B+2*L := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_div,abs_of_pos hq,div_le_iff₀ hq,add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hv a) (hz a))
    · rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact mul_le_mul_of_nonneg_left (hL a) (by norm_num)
  rw [restaDosJ,abs_mul]
  exact (mul_le_mul (hvz a) h (abs_nonneg _) (mul_nonneg he hq.le)).trans_eq (by ring)

theorem cotaFuenteDosJ (hn : 128 ≤ n) {v : VectorR n} {A L : ℝ}
    (ha : 0 ≤ A) (hL : ∀ a, |campoJota n a| ≤ L) (hv : RelJ v A) :
    RelJ (fuenteDos n v) (A*(A+0+2*L)+L^2/3) := by
  have hzero : RelJ (0 : VectorR n) 0 := by intro a; simp
  have hv0 := cotaRestaDosJ hn ha hL hv hzero (show RelJ (v-0) A by simpa using hv)
  intro a
  have hf : fuenteDos n 0 a = (campoJota n a)^2/3 * familiaRaiz n 0 a := by
    by_cases h : (inc n (raiz n) a).card = 4 <;> simp [fuenteDos,h,campoJota]; ring
  have hb : |fuenteDos n 0 a| ≤ L^2/3 * familiaRaiz n 0 a := by
    rw [hf,abs_of_nonneg (mul_nonneg (show 0 ≤ (campoJota n a)^2/3 by positivity) ((perfilOrigen hn).pos a).le)]
    apply mul_le_mul_of_nonneg_right _ ((perfilOrigen hn).pos a).le
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL a) _
  rw [add_mul]
  have h := abs_sub_le (fuenteDos n v a) (fuenteDos n 0 a) 0
  simp only [sub_zero] at h
  exact h.trans (add_le_add (hv0 a) hb)

def wCorta (J : Linea → Linea → ℝ) (n : ℕ) : VectorR n :=
  aplicaJ (1+corta J 1 n) (fuenteDos n (vCorta J n))

/-- Se perturban las dos apariciones de la inversa, primero en la fuente
y después en su propagación. La misma constante sirve a todos los átomos. -/
theorem errorWPorAtomo {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      RelJ (wM n - wCorta J n) (C/(n:ℝ)^2) := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  obtain ⟨R,hr,hR⟩ := filasInversaFisica
  let A := (1+4*R)*L
  let E := 24*D*L
  let B := A+E
  let W := B*(B+0+2*L)+L^2/3
  have ha : 0 ≤ A := by unfold A; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  refine ⟨(1+4*R)*(E*(A+B+2*L))+4*(6*D*W),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 128,hL,hR,he] with n hn hl' hr' he'
  have hq (a) := (perfilOrigen hn).pos a
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let X := (gramCero n)⁻¹
  let Y := 1+corta J 1 n
  let v := vM n
  let z := vCorta J n
  have hf : RelJ (fuenteUno n) L := by
    intro a
    rw [(fuenteJota a).1,abs_mul,abs_of_pos (hq a),mul_comm L]
    exact mul_le_mul_of_nonneg_left (hl' a) (hq a).le
  have hv : RelJ v A := cotaAplicaJ hn hr hl hr' hf
  have hvz : RelJ (v-z) (E/(n:ℝ)^2) := by
    intro a
    rw [mul_comm]
    exact errorVPorAtomo hn hd hl hl' he' a
  have hz : RelJ z B := by
    intro a
    have h0 := abs_sub_le (z a) (v a) 0
    simp only [sub_zero] at h0
    rw [abs_sub_comm,add_comm] at h0
    have hE' : E/(n:ℝ)^2 ≤ E :=
      div_le_self hE (one_le_pow₀ h1)
    unfold B
    rw [add_mul]
    exact h0.trans (add_le_add (hv a)
      ((hvz a).trans (mul_le_mul_of_nonneg_right hE' (hq a).le)))
  have hdiff := cotaRestaDosJ hn (by positivity : 0 ≤ E/(n:ℝ)^2) hl' hv hz hvz
  have hp := cotaAplicaJ hn hr (by positivity :
    0 ≤ E/(n:ℝ)^2*(A+B+2*L)) hr' hdiff
  have hg := cotaCambioJ hn (by positivity : 0 ≤ 6*D/(n:ℝ)^2) hw
    (filasCambioJ hn hd he') (cotaFuenteDosJ hn hb hl' hz)
  have hh : wM n - wCorta J n =
      aplicaJ X (fuenteDos n v - fuenteDos n z) +
      (aplicaJ X (fuenteDos n z) - aplicaJ Y (fuenteDos n z)) := by
    change aplicaJ X (fuenteDos n v) - aplicaJ Y (fuenteDos n z) = _
    unfold aplicaJ
    rw [map_sub,sub_add_sub_cancel]
  rw [hh]
  intro a
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (hp a) (hg a)).trans_eq (by ring))

def mediaSegunda (n : ℕ) (v w : VectorR n) :=
  (∑ a ∈ interiorT n, polDos ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a) ((n:ℝ)*w a)) / (n:ℝ)^2

def marcaW (n : ℕ) (w : VectorR n) := ∑ a ∈ interiorT n, familiaRaiz n 0 a * w a

theorem extraeSegunda (hn : 0 < n) (v w : VectorR n) :
    mediaSegunda n v w - mediaSegunda n v 0 = -(7/2)*marcaW n w := by
  have h0 : (n:ℝ) ≠ 0 := by positivity
  unfold mediaSegunda marcaW
  rw [← sub_div,←Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [polDos,Pi.zero_apply]
  field_simp;ring

theorem extraeTercera (v w : VectorR n) :
    (dFija n v w).dos - (dFija n v 0).dos = 72*(n:ℝ)*marcaW n w := by
  let x : VectorR n := aporte3 (n:=n) v w - aporte3 (n:=n) v 0
  have h (i : LineasD n) :
      (datoLinea n v w i).dos - (datoLinea n v 0 i).dos = ∑ a ∈ vecinosM n i, x a := by
    simp only [datoLinea,x,Pi.sub_apply,sum_sub_distrib]
    ring
  change (∑ i, (datoLinea n v w i).dos) - (∑ i, (datoLinea n v 0 i).dos) = _
  rw [← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [cuentaVecinos,marcaW,interiorT,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases he : (inc n (raiz n) a).card = 4
  · simp only [x,Pi.sub_apply,aporte3,eTres,factorM,he,if_true,Pi.zero_apply]
    push_cast
    ring
  · simp [x,aporte3,eTres,factorM,he]

/-- Identidad de la parte local. El término de traza con kDos se conserva
aparte, por lo que esta identidad no lo cuenta dos veces. -/
theorem reunionLocal (hn : 0 < n) (v w : VectorR n) :
    mediaSegunda n v w + (dFija n v w).dos/(12*(n:ℝ)) =
      mediaSegunda n v 0 + (dFija n v 0).dos/(12*(n:ℝ)) + 5/2*marcaW n w := by
  have h0 : (n:ℝ) ≠ 0 := by positivity
  have h : (dFija n v w).dos/(12*(n:ℝ)) - (dFija n v 0).dos/(12*(n:ℝ)) =
      6*marcaW n w := by
    rw [← sub_div,extraeTercera]
    field_simp;ring
  linear_combination extraeSegunda hn v w + h

end
end ReinasCorrespondencia
