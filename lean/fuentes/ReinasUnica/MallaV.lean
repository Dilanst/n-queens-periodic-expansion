import ReinasCorrespondencia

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

/-- Parte local de segundo orden una vez separada la marca de w. -/
def parteV (n : ℕ) (v : VectorR n) :=
  mediaSegunda n v 0 + (dFija n v 0).dos / (12*(n:ℝ))

def baseV (n : ℕ) (i : LineasD n) := ∑ a ∈ vecinosM n i, aporte1 n a

theorem cotaBaseV (hn : 128 ≤ n) {L : ℝ}
    (hL : ∀ a, |campoJota n a| ≤ L) (i : LineasD n) : |baseV n i| ≤ L := by
  have ha : aporte1 n = fuenteUno n := funext fun a =>
    (fuenteJota a).2.trans (fuenteJota a).1.symm
  rw [baseV,ha]
  exact margenFuente hn hL i

/-- La suma de un producto con el margen se lee sobre las mismas incidencias. -/
theorem incidenciaV (u : LineasD n → ℝ) (x : VectorR n) :
    (∑ i, u i * ∑ a ∈ vecinosM n i, x a) =
      ∑ a, (∑ i ∈ inc n (raiz n) a, u i) * x a := by
  simp only [vecinosM,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]

theorem diferenciaDiagonalV (v z : VectorR n) :
    (dFija n v 0).dos - (dFija n z 0).dos =
    ∑ a, (((inc n (raiz n) a).card:ℝ) *
      (aporte3 (n:=n) v 0 a - aporte3 (n:=n) z 0 a) -
      3*((∑ i ∈ inc n (raiz n) a, baseV n i)*(aporte2 (n:=n) v a - aporte2 (n:=n) z a))) := by
  let x := aporte3 (n:=n) v 0 - aporte3 (n:=n) z 0
  let y := aporte2 (n:=n) v - aporte2 (n:=n) z
  have h (i : LineasD n) :
      (datoLinea n v 0 i).dos - (datoLinea n z 0 i).dos =
        (∑ a ∈ vecinosM n i, x a) - 3 * (baseV n i * ∑ a ∈ vecinosM n i, y a) := by
    simp only [datoLinea,baseV,x,y,Pi.sub_apply,sum_sub_distrib]
    ring
  change (∑ i, (datoLinea n v 0 i).dos) - (∑ i, (datoLinea n z 0 i).dos) = _
  rw [← sum_sub_distrib]
  simp_rw [h]
  rw [sum_sub_distrib,cuentaVecinos,← mul_sum,incidenciaV,mul_sum,← sum_sub_distrib]
  rfl

/-- El término lineal de la diagonal se conserva con signo junto al cuadrático. -/
def factorV (n : ℕ) (v z : VectorR n) : VectorR n := fun a =>
  5/2*(v a+z a) + familiaRaiz n 0 a *
    (41/3*campoJota n a - 3*∑ i ∈ inc n (raiz n) a, baseV n i)

theorem diferenciaParteV (hn : 0 < n) (v z : VectorR n) :
    parteV n v - parteV n z =
    ∑ a ∈ interiorT n, (v a - z a) * factorV n v z a := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [parteV,parteV,add_sub_add_comm,← sub_div,diferenciaDiagonalV]
  unfold mediaSegunda interiorT
  rw [← sub_div,← sum_sub_distrib,sum_filter,sum_div,sum_div,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (inc n (raiz n) a).card = 4
  · simp only [h,if_true,polDos,Pi.zero_apply,aporte3,aporte2,eTres,eDos,eUno,factorM,
      factorV,campoJota]
    push_cast
    field_simp
    ring
  · simp [h,aporte3,aporte2,eTres,eDos,factorM]

theorem cotaFactorV (hn : 128 ≤ n) {L A B : ℝ} (hl : 0 ≤ L)
    (hL : ∀ a, |campoJota n a| ≤ L)
    {v z : VectorR n} (hv : RelJ v A) (hz : RelJ z B) :
    RelJ (factorV n v z) (5/2*(A+B) + 77/3*L) := by
  intro a
  have hq := (perfilOrigen hn).pos a
  have hs : |∑ i ∈ inc n (raiz n) a, baseV n i| ≤ 4*L := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => cotaBaseV hn hL i)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hl
    rcases (soporte n (raiz n) a).2.1 with h|h <;> norm_num [h]
  have hu := (abs_add_le (v a) (z a)).trans (add_le_add (hv a) (hz a))
  have ht : |41/3*campoJota n a - 3*∑ i ∈ inc n (raiz n) a, baseV n i| ≤ 77/3*L := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 41/3 by norm_num),
      abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    linarith only [hs,hL a]
  unfold factorV
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 5/2 by norm_num),abs_of_pos hq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 5/2))
    (mul_le_mul_of_nonneg_left ht hq.le)).trans_eq (by ring)

theorem precioProductoV (hn : 128 ≤ n) {L C A : ℝ} (hl : 0 ≤ L)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hL : ∀ a, |campoJota n a| ≤ L)
    {x y : VectorR n} (hx : RelJ x (C/(n:ℝ)^2)) (hy : RelJ y A) :
    |∑ a ∈ interiorT n, x a * y a| ≤ A*(2*L*C)/(n:ℝ)^2 := by
  let w : VectorR n := fun a => |x a|
  have hw : RelJ (w - 0) (C/(n:ℝ)^2) := by
    intro a
    simpa only [sub_zero,w,abs_abs] using hx a
  have hm := precioMarcaW hn hl hc hL hw
  have h0 : marcaW n 0 = 0 := by simp [marcaW]
  rw [h0,sub_zero] at hm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ A*marcaW n w := by
      rw [marcaW,mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hy a) (abs_nonneg (x a))).trans_eq (by unfold w; ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) ha).trans_eq (by ring)

theorem relativaFuenteV (hn : 128 ≤ n) {L : ℝ} (hL : ∀ a, |campoJota n a| ≤ L) :
    RelJ (fuenteUno n) L := by
  intro a
  rw [(fuenteJota a).1,abs_mul,abs_of_pos ((perfilOrigen hn).pos a),mul_comm L]
  exact mul_le_mul_of_nonneg_left (hL a) ((perfilOrigen hn).pos a).le

theorem relativasV (hn : 128 ≤ n) {D L R : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hL : ∀ a, |campoJota n a| ≤ L) (hR : Filas (gramCero n)⁻¹ R)
    {J : Linea → Linea → ℝ}
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    RelJ (vM n) ((1+4*R)*L) ∧
    RelJ (vCorta J n) ((1+4*R)*L+24*D*L) ∧
    RelJ (vM n - vCorta J n) (24*D*L/(n:ℝ)^2) := by
  have hv : RelJ (vM n) ((1+4*R)*L) := cotaAplicaJ hn hr hl hR (relativaFuenteV hn hL)
  have hδ : RelJ (vM n - vCorta J n) (24*D*L/(n:ℝ)^2) := by
    intro a
    rw [mul_comm]
    exact errorVPorAtomo hn hd hl hL he a
  refine ⟨hv,?_,hδ⟩
  intro a
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : 24*D*L/(n:ℝ)^2 ≤ 24*D*L :=
    div_le_self (by positivity) (one_le_pow₀ h1)
  have ht := abs_sub_le (vCorta J n a) (vM n a) 0
  simp only [sub_zero] at ht
  rw [abs_sub_comm,add_comm] at ht
  rw [add_mul]
  exact ht.trans (add_le_add (hv a) ((hδ a).trans
    (mul_le_mul_of_nonneg_right h2 ((perfilOrigen hn).pos a).le)))

theorem precioParteV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |parteV n (vM n) - parteV n (vCorta J n)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  obtain ⟨R,hr,hR⟩ := filasInversaFisica
  let A := (1+4*R)*L
  let E := 24*D*L
  let B := A+E
  let T := 5/2*(A+B)+77/3*L
  have ht : 0 ≤ T := by unfold T B A E; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨T*(2*L*E),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 128,hL,hR,he] with n hn hl' hr' he'
  obtain ⟨hv,hz,hδ⟩ := relativasV hn hd hl hr hl' hr' he'
  rw [diferenciaParteV (by omega : 0 < n)]
  exact precioProductoV hn hl hE ht hl' hδ (cotaFactorV hn hl hl' hv hz)

end
end ReinasUnica
