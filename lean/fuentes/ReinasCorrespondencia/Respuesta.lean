import ReinasExtraccion

namespace ReinasCorrespondencia
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {n : ℕ}

/-- La cota por filas es la otra conclusión de inversaCasillas, transportada
por la biyección ya establecida entre etiquetas con los dos extremos excluidos. -/
theorem filasInversaFisica : ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ n : ℕ in atTop, Filas (gramCero n)⁻¹ R := by
  obtain ⟨P,Z,a,hp,_,ha,hZ⟩ := casoFisico
  obtain ⟨δ,_,_,N,M,_,_,_,_,_,hinv⟩ := inversaCasillas hp
  let T := costeHilbert δ M (3*M)
  obtain ⟨n₀,h0⟩ := hinv a 0 ha le_rfl
  refine ⟨|2*costeD T|,abs_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 128] with n hk hm
  have hn : 0 < n := by omega
  have hc : ∀ i j, |tablaRaiz n i j - peso P i j| ≤ a*(1/(n:ℝ))^2 := by
    obtain ⟨he,_,_,hij⟩ := hZ n hm
    intro i j
    rw [tablaDeExacta hn _ he]
    exact (hij i j).trans_eq (by rw [div_pow,one_pow,mul_one_div])
  obtain ⟨X,hx,_,hf,_⟩ := h0 n hk hn (tablaRaiz n) (tablaRaiz n) 1 hc
    (by intros; simp) (by intro h; omega)
  rw [gramRaizFisica hm,Matrix.inv_submatrix_equiv,Matrix.inv_eq_left_inv hx]
  intro i
  exact (Equiv.sum_comp (lineasHojas hn) (fun j => |X (lineasHojas hn i) j|)).le.trans
    ((hf _).trans (le_abs_self _))

theorem pesosAcotados (hn : 0 < n) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i j, |tablaRaiz n i j| ≤ A) :
    Entradas (mallaPesos hn (tablaRaiz n)) (A+1) := by
  have hp (i : Fin 6) : |omegaRC i| ≤ 1 := by
    unfold omegaRC
    split <;> norm_num
    split <;> norm_num
  intro i j
  rw [mallaPesos,Matrix.of_apply]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · split
    · exact h _ _
    · rwa [abs_zero]
  · unfold proy
    rw [abs_div,abs_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul (hp _) (hp _) (abs_nonneg _) (by norm_num))
      (abs_nonneg (2:ℝ))).trans ?_
    norm_num

/-- Se controla el resto y no la identidad, cuyo tamaño no tiende a cero. -/
theorem entradasInversaFisica :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ n : ℕ in atTop, Entradas (restoGram n) (T/(n:ℝ)) := by
  obtain ⟨R,hr,hR⟩ := filasInversaFisica
  obtain ⟨a,M,u,ha,_,N,h⟩ := cotasPoisson
  refine ⟨R*(|M|+1),by positivity,?_⟩
  filter_upwards [hR,eventually_ge_atTop N,eventually_ge_atTop 128,detFisPos] with n hF hk hm hd
  have hn : 0 < n := by omega
  have he : Entradas (gramCero n - 1) ((|M|+1)/(n:ℝ)) := by
    have hb := pesosAcotados hn (abs_nonneg M) (by
      intro i j
      obtain ⟨hi,hj⟩ := (h n hk hn).2.1 i j
      rw [abs_of_pos (ha.trans_le hi)]
      exact hj.trans (le_abs_self _))
    intro i j
    rw [Matrix.sub_apply,gramRaizFisica hm,Matrix.submatrix_apply,pasoInv,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    have h1 : (1:Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ) (lineasHojas hn i)
        (lineasHojas hn j) = (1:Matrix (LineasD n) (LineasD n) ℝ) i j := by
      simp [Matrix.one_apply]
    rw [h1,add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0 ≤ 1/(n:ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left (hb _ _) (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq (by ring)
  have hi : restoGram n = -((gramCero n)⁻¹ * (gramCero n - 1)) := by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gramRegular hd)),
      Matrix.mul_one,neg_sub,restoGram]
  intro i j
  rw [hi,Matrix.neg_apply,abs_neg,Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k, |(gramCero n)⁻¹ i k| * ((|M|+1)/(n:ℝ)) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he k j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hF i)
        (show 0 ≤ (|M|+1)/(n:ℝ) by positivity)).trans_eq (by ring)

def vCorta (J : Linea → Linea → ℝ) (n : ℕ) : VectorR n :=
  restaMargen (inc n (raiz n)) (familiaRaiz n 0) (1 + corta J 1 n) (fuenteUno n)

def kCorta (J : Linea → Linea → ℝ) (n : ℕ) :=
  cruceUno n (vCorta J n) - gramCero n * diagonalUno n

def errorV (J : Linea → Linea → ℝ) (n : ℕ) : VectorR n := vM n - vCorta J n

theorem margenFuente (hn : 128 ≤ n) {L : ℝ} (hl : ∀ a, |campoJota n a| ≤ L)
    (i : LineasD n) :
    |ReinasMascara.margen (inc n (raiz n)) univ (fuenteUno n) i| ≤ L := by
  unfold ReinasMascara.margen
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ vecinosM n i, L * familiaRaiz n 0 a := by
      refine sum_le_sum (fun a _ => ?_)
      rw [(fuenteJota a).1,abs_mul,abs_of_pos ((perfilOrigen hn).pos a),mul_comm L]
      exact mul_le_mul_of_nonneg_left (hl a) ((perfilOrigen hn).pos a).le
    _ = _ := by
      have hq : ∑ a ∈ vecinosM n i, familiaRaiz n 0 a = 1 := (perfilOrigen hn).eq i (mem_univ _)
      rw [← Finset.mul_sum,hq,mul_one]

theorem formaErrorV (J : Linea → Linea → ℝ) (n : ℕ) (a : Ind n (raiz n)) :
    errorV J n a = -familiaRaiz n 0 a * ReinasMascara.lectura (inc n (raiz n))
      ((restoGram n - corta J 1 n).mulVec
        (ReinasMascara.margen (inc n (raiz n)) univ (fuenteUno n))) a := by
  let q := familiaRaiz n 0
  let x := fuenteUno n
  let L := ReinasMascara.lectura (inc n (raiz n))
  let f := ReinasMascara.margen (inc n (raiz n)) univ x
  let X := (gramCero n)⁻¹
  let Y := 1 + corta J 1 n
  have h : restoGram n - corta J 1 n = X - Y := by unfold X Y restoGram; abel
  rw [h,Matrix.sub_mulVec]
  change x a - q a * L (X.mulVec f) a - (x a - q a * L (Y.mulVec f) a) =
    -q a * L (X.mulVec f - Y.mulVec f) a
  simp only [L,ReinasMascara.lectura,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

theorem errorVPorAtomo (hn : 128 ≤ n) {D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hL : ∀ a, |campoJota n a| ≤ L)
    {J : Linea → Linea → ℝ}
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3))
    (a : Ind n (raiz n)) :
    |errorV J n a| ≤ familiaRaiz n 0 a * (24*D*L/(n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : ((raiz n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)
  let f := ReinasMascara.margen (inc n (raiz n)) univ (fuenteUno n)
  let X := restoGram n - corta J 1 n
  have hrow (i : LineasD n) : |X.mulVec f i| ≤ 6*D*L/(n:ℝ)^2 := by
    rw [Matrix.mulVec,dotProduct]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin (raiz n).card, (D*(1/(n:ℝ))^3) * L := by
        refine sum_le_sum (fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (he i j) (margenFuente hn hL j) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
        refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (D*(1/(n:ℝ))^3) * L)).trans_eq ?_
        field_simp; ring
  rw [formaErrorV,abs_mul,abs_neg,abs_of_pos ((perfilOrigen hn).pos a)]
  apply mul_le_mul_of_nonneg_left _ ((perfilOrigen hn).pos a).le
  unfold ReinasMascara.lectura
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun i _ => hrow i)).trans ?_
  have hcard : ((inc n (raiz n) a).card:ℝ) ≤ 4 := by
    rcases (soporte n (raiz n) a).2.1 with h|h <;> norm_num [h]
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (show 0 ≤ 6*D*L/(n:ℝ)^2 by positivity)).trans_eq (by ring)

theorem errorVTotal (hn : 128 ≤ n) {D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hL : ∀ a, |campoJota n a| ≤ L)
    {J : Linea → Linea → ℝ}
    (he : Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    (∑ a, |errorV J n a|) ≤ 144*D*L/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine (sum_le_sum (fun a _ => errorVPorAtomo hn hd hl hL he a)).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (sumaMasaJota hn)
    (show 0 ≤ 24*D*L/(n:ℝ)^2 by positivity)).trans_eq ?_
  field_simp; ring

theorem errorKTotal (J : Linea → Linea → ℝ) (n : ℕ) :
    (∑ i, ∑ j, |kUno n j i - kCorta J n j i|) ≤ 16 * ∑ a, |errorV J n a| := by
  have he (j i : LineasD n) : kUno n j i - kCorta J n j i =
      ReinasMascara.cruce (inc n (raiz n)) univ (errorV J n) j i := by
    rw [kUno,kCorta,Matrix.sub_apply,Matrix.sub_apply,sub_sub_sub_cancel_right]
    simp only [cruceUno,Matrix.of_apply,ReinasMascara.cruce,Pi.add_apply,errorV,Pi.sub_apply,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  simp_rw [he]
  exact sumaCruceJ _

end
end ReinasCorrespondencia
