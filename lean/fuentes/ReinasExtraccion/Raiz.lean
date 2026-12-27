import ReinasExtraccion.Etiquetas
import ReinasEstabilidad.Fisica
import ReinasEnergia.Casillas

namespace ReinasExtraccion
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n : ℕ}

/-- Candidato finito al resto de la inversa, con el núcleo J muestreado
en ambas hojas. Sólo hay productos de matrices, sin inversión discreta. -/
def corta (J : Linea → Linea → ℝ) (p n : ℕ) : Matrix (LineasD n) (LineasD n) ℝ :=
  if hn : 0 < n then
    let h := 1/(n:ℝ)
    let A := mallaPesos hn (tablaRaiz n)
    let B := muestraInv (lineaFis (hn:=hn)) J
    (h • (ReinasOperador.regular h A B p)).submatrix (lineasHojas hn) (lineasHojas hn)
  else 0

theorem precioCorta (hn : 128 ≤ n) (J : Linea → Linea → ℝ)
    {p : ℕ} {T C a : ℝ}
    (hc : Conclusion (muestraInv (lineaFis (hn:=(by omega : 0 < n))) J)
      (mallaPesos (by omega : 0 < n) (tablaRaiz n))
      (mallaPesos (by omega : 0 < n) (tablaRaiz n)) (1/n) T C a 0 p) :
    Entradas (restoGram n - corta J p n) (costeCampo T C a 0 p * (1/(n:ℝ))^(p+2)) := by
  have hp : 0 < n := by omega
  let h := 1/(n:ℝ)
  have hh : 0 < h := by unfold h; positivity
  let A := mallaPesos hp (tablaRaiz n)
  let B := muestraInv (lineaFis (hn:=hp)) J
  obtain ⟨X,hx,_,_,hprecio⟩ := hc
  have hinv : (gramCero n)⁻¹ = X.submatrix (lineasHojas hp) (lineasHojas hp) := by
    rw [gramRaizFisica hn,Matrix.inv_submatrix_equiv,Matrix.inv_eq_left_inv hx]
  intro i j
  let u := lineasHojas hp i
  let v := lineasHojas hp j
  have hi : |((1:Matrix (Etiqueta n hp) (Etiqueta n hp) ℝ) u v - X u v) / h + ReinasOperador.regular h A B p u v| ≤
      costeCampo T C a 0 p * h^(p+1) := by
    simpa only [pasoInv,smul_zero,add_zero,ReinasOperador.campo,Matrix.sub_apply,Matrix.zero_apply,zero_sub,
      sub_neg_eq_add] using hprecio 0 u v
  have hid : (1 : Matrix (LineasD n) (LineasD n) ℝ) i j =
      (1:Matrix (Etiqueta n hp) (Etiqueta n hp) ℝ) u v := by
    simp [u,v,Matrix.one_apply]
  rw [Matrix.sub_apply,restoGram,Matrix.sub_apply,hinv,Matrix.submatrix_apply,hid,
    corta,dif_pos hp,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul]
  let y := ReinasOperador.regular h A B p u v
  change |X u v - (1:Matrix (Etiqueta n hp) (Etiqueta n hp) ℝ) u v - h * y| ≤ costeCampo T C a 0 p * h^(p+2)
  rw [show X u v - (1:Matrix (Etiqueta n hp) (Etiqueta n hp) ℝ) u v - h*y =
    -((((1:Matrix (Etiqueta n hp) (Etiqueta n hp) ℝ) u v - X u v)/h + y)*h) by field_simp;ring,
    abs_neg,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right hi hh.le).trans_eq (by rw [pow_succ h (p+1),mul_assoc])

/-- El núcleo se identifica también en su operador y su forma bilineal.
Con ellos, L es la inversa del continuo. -/
def nucleoFisicoJ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio) : Prop :=
  ∃ hp : ReinasGanancia.Fisico P, N.H = Hfis P ∧ N.c = ReinasL2.columnas P ∧
    N.q = innerₗ ReinasL2.Espacio ∧ N.K = (ReinasL2.operador hp).toLinearMap

/-- Una sola elección del núcleo y del umbral vale para todos los grados positivos.
La masa de la entrada es la física. El error r-t de inversaCasillas es cero. -/
theorem inversaDeRaiz :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio)
      (C : ℕ → ℝ) (n₀ : ℕ),
      nucleoFisicoJ P N ∧
      ∀ n ≥ n₀, ∀ p : ℕ, 1 ≤ p →
        Entradas (restoGram n - corta N.J p n) (|C p| * (1/(n:ℝ))^(p+2)) := by
  obtain ⟨P,X,a,hp,_,ha,hX⟩ := casoFisico
  obtain ⟨δ,_,_,N,M,hH,hc,hq,hK,_,hinv⟩ := inversaCasillas hp
  let T := costeHilbert δ M (3*M)
  let B := costeHJ M T
  obtain ⟨n₀,h0⟩ := hinv a 0 ha le_rfl
  refine ⟨P,N,costeCampo T B a 0,max n₀ 128,⟨hp,hH,hc,hq,hK⟩,?_⟩
  intro n hn p h1
  obtain ⟨hk,hm⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by omega
  have hc' : ∀ i j, |tablaRaiz n i j - peso P i j| ≤ a*(1/(n:ℝ))^2 := by
    obtain ⟨he,_,_,hij⟩ := hX n hm
    intro i j
    rw [tablaDeExacta hn' _ he]
    exact (hij i j).trans_eq (by rw [div_pow,one_pow,mul_one_div])
  have h := h0 n hk hn' (tablaRaiz n) (tablaRaiz n) p hc'
    (by intros; simp) (by intro h; omega)
  intro i j
  exact (precioCorta hm N.J h i j).trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (by positivity))

/-- Sustitución únicamente en el término con factor n. localD conserva,
sin aproximarlos, los productos de la segunda derivada. -/
def fijaJ (J : Linea → Linea → ℝ) (n : ℕ) : ℝ :=
  localD n + (n:ℝ)/2 * (pares n (gramCero n - 1) (kUno n) +
    pares n (corta J 1 n) (kUno n))

theorem diferenciaJ (J : Linea → Linea → ℝ) (n : ℕ) :
    sumaPares n - fijaJ J n = (n:ℝ)/2 * pares n (restoGram n - corta J 1 n) (kUno n) := by
  have h : pares n (restoGram n - corta J 1 n) (kUno n) =
      pares n (restoGram n) (kUno n) - pares n (corta J 1 n) (kUno n) := by
    simp only [pares,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [h]
  unfold fijaJ sumaPares localD
  dsimp only
  ring

theorem precioParesJ {W : Matrix (LineasD n) (LineasD n) ℝ} {D K : ℝ}
    (h : Entradas W D) (hd : 0 ≤ D) (hk : (∑ i, ∑ j, |kUno n j i|) ≤ K*n) :
    |pares n W (kUno n)| ≤ D * (K*n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hk hd)
  unfold pares
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

theorem precioJ {J : Linea → Linea → ℝ} {K D : ℝ} (hn : 0 < n) (hd : 0 ≤ D)
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3))
    (hk : (∑ i, ∑ j, |kUno n j i|) ≤ K*n) :
    |sumaPares n - fijaJ J n| ≤ (D*K/2)/(n:ℝ) := by
  have h0 : 0 < (n:ℝ) := by positivity
  rw [diferenciaJ,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)/2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (precioParesJ he (by positivity) hk)
    (show 0 ≤ (n:ℝ)/2 by positivity)).trans_eq ?_
  field_simp; ring

/-- Basta un campo fijo con el primer corrector, sin uniforme en el
exponente de una serie. La condición de carga es la de ComparacionD. -/
theorem criterioCorta {K : ℝ}
    (hk : ∀ᶠ n : ℕ in atTop, (∑ i, ∑ j, |kUno n j i|) ≤ K*n) :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio),
      nucleoFisicoJ P N ∧
      Tendsto (fun n => sumaPares n - fijaJ N.J n) atTop (𝓝 0) ∧
      (MallaPares ↔ ∃ a b : ℝ, Tendsto (fun n : ℕ => fijaJ N.J n - n*a) atTop (𝓝 b)) := by
  obtain ⟨P,N,C,m,hp,he⟩ := inversaDeRaiz
  have hlim : Tendsto (fun n => sumaPares n - fijaJ N.J n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (|C 1| * K/2)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hk,eventually_ge_atTop m,eventually_gt_atTop 0] with n hh hm hn
    rw [Real.norm_eq_abs]
    exact precioJ hn (abs_nonneg (C 1)) (he n hm 1 le_rfl) hh
  refine ⟨P,N,hp,hlim,?_⟩
  unfold MallaPares
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  constructor
  · intro h
    have ht := h.sub hlim
    rw [sub_zero] at ht
    exact ht.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have ht := h.add hlim
    rw [add_zero] at ht
    exact ht.congr' (Eventually.of_forall (by intro n; ring))

end
end ReinasExtraccion
