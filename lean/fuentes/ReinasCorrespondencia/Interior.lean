import ReinasCorrespondencia.Respuesta

namespace ReinasCorrespondencia
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
variable {n : ℕ}

/-- El átomo de cuatro líneas tiene multiplicidad cuatro. Las vacancias
tienen multiplicidad uno, pero su factor de variación es cero. -/
theorem cuentaVecinos (x : VectorR n) :
    (∑ i, ∑ a ∈ vecinosM n i, x a) =
      ∑ a, ((inc n (raiz n) a).card:ℝ)*x a := by
  simp only [vecinosM,sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

def mediaRespuesta (n : ℕ) (v w : VectorR n) :=
  (∑ a ∈ interiorT n, polUno ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a) ((n:ℝ)*w a)) / (n:ℝ)^2

def marcaV (n : ℕ) (v : VectorR n) := ∑ a, campoJota n a * v a

theorem extraeEntropia (hn : 0 < n) (v w : VectorR n) :
    (n:ℝ) * (mediaRespuesta n v w - mediaRespuesta n 0 0) =
      -(5/2) * marcaV n v := by
  have h0 : (n:ℝ) ≠ 0 := by positivity
  unfold mediaRespuesta marcaV interiorT
  rw [← sub_div,←Finset.sum_sub_distrib,Finset.sum_filter,Finset.sum_div,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : (inc n (raiz n) a).card = 4
  · simp only [h,if_true,campoJota,polUno,Pi.zero_apply]
    field_simp; ring
  · simp [h,campoJota]

theorem extraeDiagonal (v w : VectorR n) :
    (dFija n v w).uno - (dFija n 0 0).uno = 16 * marcaV n v := by
  let x : VectorR n := aporte2 (n:=n) v - aporte2 (n:=n) 0
  have h (i : LineasD n) :
      (datoLinea n v w i).uno - (datoLinea n 0 0 i).uno = ∑ a ∈ vecinosM n i, x a := by
    simp only [datoLinea,x,Pi.sub_apply,sum_sub_distrib]
    ring
  change (∑ i, (datoLinea n v w i).uno) - (∑ i, (datoLinea n 0 0 i).uno) = _
  rw [← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [cuentaVecinos,marcaV,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases he : (inc n (raiz n) a).card = 4
  · simp only [x,Pi.sub_apply,aporte2,eDos,factorM,he,if_true,campoJota,Pi.zero_apply]
    push_cast
    ring
  · simp [x,aporte2,eDos,factorM,he,campoJota]

/-- La marca común queda con peso 3/2 y no con la suma de sus precios. -/
theorem extraeMarca (hn : 0 < n) (v w : VectorR n) :
    (n:ℝ)*mediaRespuesta n v w + (dFija n v w).uno/4 =
      (n:ℝ)*mediaRespuesta n 0 0 + (dFija n 0 0).uno/4 + 3/2*marcaV n v := by
  linear_combination extraeEntropia hn v w + (1/4)*extraeDiagonal v w

/-- Lo que se conserva intacto de segundo orden, sin el factor n. -/
def bloqueDos (n : ℕ) : ℝ :=
  let D := dFija n (vM n) (wM n)
  let b := ∑ i, pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i)
  mediaFija polDos n + D.dos/(12*(n:ℝ)) +
    (b + pares n (restoGram n) (kDos n) - pares n (normalUno n) (normalUno n))/4

/-- El primer bloque sólo requiere el producto finito corta J 1.
La base de diagonalUno es independiente de las dos respuestas. -/
def bloqueUno (n : ℕ) (v : VectorR n) (B K : Matrix (LineasD n) (LineasD n) ℝ) :=
  let a := ∑ i, pesoCalibre n i * (-diagonalUno n i i)
  (n:ℝ)*mediaRespuesta n 0 0 + (dFija n 0 0).uno/4 +
    3/2*marcaV n v + (n:ℝ)/2 * (a + pares n B K)

def respuestaJ (J : Linea → Linea → ℝ) (n : ℕ) :=
  bloqueDos n + bloqueUno n (vCorta J n) (corta J 1 n) (kCorta J n)

theorem parteFijaJ (hn : 0 < n) (J : Linea → Linea → ℝ) :
    fijaJ J n = bloqueDos n + bloqueUno n (vM n) (corta J 1 n) (kUno n) := by
  have h := extraeMarca hn (vM n) (wM n)
  have he : mediaFija polUno n = mediaRespuesta n (vM n) (wM n) := rfl
  unfold fijaJ localD bloqueDos bloqueUno
  dsimp only
  rw [he]
  linear_combination h

theorem resuelveError (hn : 0 < n) (J : Linea → Linea → ℝ) :
    fijaJ J n - respuestaJ J n = 3/2*marcaV n (errorV J n) +
      (n:ℝ)/2 * pares n (corta J 1 n) (kUno n - kCorta J n) := by
  have hM : marcaV n (errorV J n) = marcaV n (vM n) - marcaV n (vCorta J n) := by
    simp only [marcaV,errorV,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have hK : pares n (corta J 1 n) (kUno n - kCorta J n) =
      pares n (corta J 1 n) (kUno n) - pares n (corta J 1 n) (kCorta J n) := by
    simp only [pares,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [parteFijaJ hn, respuestaJ,hM,hK]
  unfold bloqueUno
  dsimp only
  ring

theorem cotaMarca (v : VectorR n) {L : ℝ} (hL : ∀ a, |campoJota n a| ≤ L) :
    |marcaV n v| ≤ L * ∑ a, |v a| := by
  rw [marcaV,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hL a) (abs_nonneg _)

theorem cotaCorta (hn : 0 < n) {D T : ℝ} (hd : 0 ≤ D)
    {J : Linea → Linea → ℝ}
    (ht : Entradas (restoGram n) (T/(n:ℝ)))
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    Entradas (corta J 1 n) ((T+D)/(n:ℝ)) := by
  intro i j
  have hx : 0 < (n:ℝ) := by positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : D*(1/(n:ℝ))^3 ≤ D/(n:ℝ) := by
    rw [div_pow,one_pow,mul_one_div]
    exact div_le_div_of_nonneg_left hd hx (le_self_pow₀ h1 (by decide : (3:ℕ) ≠ 0))
  have hh := he i j
  rw [Matrix.sub_apply] at hh
  have hh' := abs_sub (restoGram n i j) (restoGram n i j - corta J 1 n i j)
  rw [sub_sub_cancel] at hh'
  rw [add_div]
  exact hh'.trans (add_le_add (ht i j) (hh.trans h2))

theorem cotaPares (n : ℕ) {B K : Matrix (LineasD n) (LineasD n) ℝ}
    {c : ℝ} (hb : Entradas B c) :
    |pares n B K| ≤ c * ∑ i, ∑ j, |K j i| := by
  rw [pares,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _)

theorem precioRespuesta (hn : 128 ≤ n) {D L T : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L) (ht : 0 ≤ T)
    {J : Linea → Linea → ℝ} (hL : ∀ a, |campoJota n a| ≤ L)
    (hT : Entradas (restoGram n) (T/(n:ℝ)))
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    |fijaJ J n - respuestaJ J n| ≤ (3/2*L+8*(T+D))*(144*D*L)/(n:ℝ) := by
  have hp : 0 < n := by omega
  have hx : 0 < (n:ℝ) := by positivity
  let V := ∑ a, |errorV J n a|
  rw [resuelveError hp]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 3/2 by norm_num),
    abs_of_pos (show (0:ℝ) < n/2 by positivity)]
  have hk : |pares n (corta J 1 n) (kUno n - kCorta J n)| ≤
      ((T+D)/(n:ℝ))*(16*V) := by
    apply (cotaPares _ (cotaCorta hp hd hT he)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Matrix.sub_apply]
    exact errorKTotal J n
  calc
    _ ≤ 3/2*(L*V) + (n:ℝ)/2*(((T+D)/(n:ℝ))*(16*V)) :=
      add_le_add (mul_le_mul_of_nonneg_left (cotaMarca _ hL) (by norm_num))
        (mul_le_mul_of_nonneg_left hk (by positivity))
    _ = (3/2*L+8*(T+D))*V := by field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (errorVTotal hn hd hl hL he)
      (show 0 ≤ 3/2*L+8*(T+D) by positivity)).trans_eq (by ring)

/-- Vale para cualquier núcleo con el resto cúbico de entradas, lo cual
permite conservar el testigo de inversaDeRaiz en el paso siguiente. -/
theorem sustituyeRespuesta {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    Tendsto (fun n => sumaPares n - respuestaJ J n) atTop (𝓝 0) ∧
      (MallaPares ↔ ∃ a b : ℝ, Tendsto (fun n : ℕ => respuestaJ J n - n*a) atTop (𝓝 b)) := by
  obtain ⟨K,hK⟩ := cargaFisicaDeKUno
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  have hlim : Tendsto (fun n => sumaPares n - respuestaJ J n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ =>
        (D*K/2+(3/2*L+8*(T+D))*(144*D*L))/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 128,he,hK,hL,hT] with n hn hm h₁ h₂ h₃
    rw [Real.norm_eq_abs,add_div]
    exact (abs_sub_le _ (fijaJ J n) _).trans
      (add_le_add (precioJ (by omega : 0 < n) hd hm h₁)
        (precioRespuesta hn hd hl ht h₂ h₃ hm))
  refine ⟨hlim,?_⟩
  unfold MallaPares
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  constructor
  · intro h
    have ht' := h.sub hlim
    rw [sub_zero] at ht'
    exact ht'.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have ht' := h.add hlim
    rw [add_zero] at ht'
    exact ht'.congr' (Eventually.of_forall (by intro n; ring))

/-- Elimina la inversa discreta del bloque amplificado. En el segundo
bloque todavía se usa la expresión exacta de las dos respuestas. -/
theorem criterioRespuesta :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio),
      nucleoFisicoJ P N ∧
      Tendsto (fun n => sumaPares n - respuestaJ N.J n) atTop (𝓝 0) ∧
      (MallaPares ↔ ∃ a b : ℝ, Tendsto (fun n : ℕ => respuestaJ N.J n - n*a) atTop (𝓝 b)) := by
  obtain ⟨P,N,C,m,hp,he⟩ := inversaDeRaiz
  refine ⟨P,N,hp,sustituyeRespuesta (abs_nonneg (C 1)) ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hm
  exact he n hm 1 le_rfl

end
end ReinasCorrespondencia
