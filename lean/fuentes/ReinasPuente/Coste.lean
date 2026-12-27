import ReinasPuente.CosteMeta
import ReinasCoste.FilasA
import ReinasCoste.Cota
import ReinasTrayecto.Corte
import ReinasTrayecto.Rama

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

variable {n t : ℕ}

/-- Las constantes se fijan antes del tablero. La tercera salida del
control de campos es la del campo completo, sin truncación de la serie. -/
theorem acotaRaizDesde (c K : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, 0 < n → ∀ P, ReinasCoste.TablaFis c K n P →
      ReinasCoste.Acotado H (ReinasCoste.tableroFis n P) := by
  obtain ⟨δ,hδ,hB⟩ := ReinasCoste.brechaFis c K
  let A := max 4 (K + 1/2)
  let D := 1/2 + A + A^2/δ
  let H := max (max 2 K) D
  have hH : 2 ≤ H := (le_max_left 2 K).trans (le_max_left _ _)
  have hK : K ≤ H := (le_max_right 2 K).trans (le_max_left _ _)
  refine ⟨H,(by linarith),?_⟩
  intro n hn P hP
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hu,hv⟩ := ReinasCoste.fa_cotasH hn hP
  have hc := (ReinasCoste.fa_campo_cotas (θ := 1/5) hn (hB n P hn hP)
    (by norm_num) le_rfl hu hv).2.2.1
  refine ⟨?_,?_,fun F => ?_, fun i j => ?_,fun l l' => ?_⟩
  · show (1:ℝ) ≤ n
    exact_mod_cast hn
  · show (n:ℝ) ≤ H * n
    exact le_mul_of_one_le_left hp.le (by linarith)
  · show ((ReinasCoste.lineasFis n F).card : ℝ) ≤ H * n
    have h : ((ReinasCoste.lineasFis n F).card : ℝ) ≤ 2 * n :=
      by exact_mod_cast ReinasCoste.fa_card_le n F
    exact h.trans (mul_le_mul_of_nonneg_right hH hp.le)
  · show |P i j / n| ≤ H / n
    rw [abs_of_nonneg (div_nonneg (hP.1.le.trans (hP.2.1 i j).1) hp.le)]
    exact div_le_div_of_nonneg_right ((hP.2.1 i j).2.trans hK) hp.le
  · exact (hc l l').trans (div_le_div_of_nonneg_right (show D ≤ H from le_max_right _ _) hp.le)

/-- C2c en todo orden, sin exigir tablas antes del umbral de TablasDesde. -/
theorem extrasLazos : LeyExtrasLazos := by
  intro c K P ht J i _ _
  obtain ⟨N,hN⟩ := ht
  obtain ⟨H,hH,h⟩ := acotaRaizDesde c K
  obtain ⟨C,hC⟩ := ReinasCoste.cotaB i H hH
  refine ⟨|C|,N,abs_nonneg _,?_⟩
  intro n hn hp
  have ha := hC _ (h n hp (P n) (hN n hn hp))
  change |bLazos P i n| ≤ C * (n:ℝ)^(-(i:ℤ)) at ha
  have he : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [pow_zero,div_one,abs_mul,abs_of_nonneg (pow_nonneg he.le i)]
  calc
    _ ≤ (n:ℝ)^i * (C * (n:ℝ)^(-(i:ℤ))) :=
      mul_le_mul_of_nonneg_left ha (pow_nonneg he.le _)
    _ = C := by
      rw [zpow_neg,zpow_natCast,mul_left_comm, mul_inv_cancel₀ (pow_ne_zero i he.ne'),mul_one]
    _ ≤ |C| := le_abs_self _

/-- No hay multiplicidad al pasar de los índices de la máscara al campo
extendido por cero. La familia distingue los cuatro intervalos de índices. -/
theorem inyectivaLineaDe (n : ℕ) : Function.Injective (lineaDe n) := by
  intro i j h
  unfold lineaDe at h
  split_ifs at h <;> simp at h <;> omega

theorem campoMascaraAcotado {L : Finset ℕ} {q : ReinasTrayecto.Peso} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i j, |matrizCampo n L q i j| ≤ x) (l l' : ReinasCoste.Fam × ℤ) :
    |campoMascara n L q l l'| ≤ x := by
  let f := fun i : Fin L.card => lineaDe n (enumera L i)
  have hf : Function.Injective f := (inyectivaLineaDe n).comp (enum_iny L)
  have hs (g : Fin L.card → ℝ) (a : ReinasCoste.Fam × ℤ) (hg : ∀ i, |g i| ≤ x) :
      |∑ i, if f i = a then g i else 0| ≤ x := by
    by_cases he : ∃ i, f i = a
    · obtain ⟨i,rfl⟩ := he
      simpa [hf.eq_iff] using hg i
    · push_neg at he
      simpa [he] using hx
  have heq : campoMascara n L q l l' =
      ∑ i, if f i = l then (∑ j, if f j = l' then matrizCampo n L q i j else 0) else 0 := by
    unfold campoMascara
    apply sum_congr rfl
    intro i _
    change (∑ j, if f i = l ∧ f j = l' then matrizCampo n L q i j else 0) = _
    by_cases he : f i = l <;> simp [he]
  rw [heq]
  exact hs _ l fun i => hs _ l' (h i)

theorem cardinalFilasLazos (π : OrdenFila n) (ht : t ≤ n) (z : Posicion n) :
    filasLibres n (vivas π t z) = n-t := by
  have he : (vivas π t z).filter (fun i => i < n) =
      (filasRuta π t)ᶜ.image (fun i : Fin n => i.val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨hv,hl⟩ := mem_filter.mp hi
      have ha := (mem_sdiff.mp hv).1
      have hh : i ∈ (libres π t z).filter (fun i => i < 2*n) :=
        mem_filter.mpr ⟨ha,by omega⟩
      rw [ejesLibres] at hh
      rcases mem_union.mp hh with h|h
      · exact h
      · obtain ⟨j,_,hj⟩ := mem_image.mp h
        omega
    · intro hi
      have hh : i ∈ (libres π t z).filter (fun i => i < 2*n) := by
        rw [ejesLibres]
        exact mem_union.mpr (Or.inl hi)
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hh).1, by
        simp only [mem_insert,mem_singleton]; omega⟩,j.isLt⟩
  have hin : Function.Injective (fun i : Fin n => i.val) := fun _ _ h => Fin.ext h
  rw [filasLibres,he,card_image_of_injective _ hin,card_compl,Fintype.card_fin,tarjetaRuta π ht]

theorem fondoAcotado {K : ℝ} (hn : 0 < n) (hK : 2 ≤ K) :
    ReinasCoste.Acotado K (torresLazos n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hk : 0 ≤ K := by linarith
  refine ⟨?_,?_,fun F => ?_,fun i j => ?_,fun l l' => ?_⟩
  · show (1:ℝ) ≤ n
    exact_mod_cast hn
  · exact le_mul_of_one_le_left hp.le (by linarith)
  · have h : ((ReinasCoste.lineasFis n F).card:ℝ) ≤ 2 * n :=
      by exact_mod_cast ReinasCoste.fa_card_le n F
    exact h.trans (mul_le_mul_of_nonneg_right hK hp.le)
  · show |(0:ℝ)| ≤ K / n
    rw [abs_zero]
    positivity
  · show |campoTorres n l l'| ≤ K / n
    unfold campoTorres
    split_ifs
    · rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hp]
      nlinarith
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)),
        ← neg_div,neg_neg,div_le_div_iff₀ (by positivity) hp]
      nlinarith
    · rw [abs_zero]; positivity

theorem acotaEnVivas {K : ℝ} (π : OrdenFila n) (ht : t < n) (z : Posicion n)
    (q : ReinasTrayecto.Peso)
    (hk : ((6:ℝ)*n) ≤ K * ((n-t:ℕ):ℝ))
    (hm : ∀ i j : Fin n, cuatro i j ⊆ vivas π t z →
      |q (cuatro i j)| ≤ K / ((n-t:ℕ):ℝ))
    (hf : ∀ i j, |matrizCampo n (vivas π t z) q i j| ≤ K / ((n-t:ℕ):ℝ)) :
    ReinasCoste.Acotado K (residualLazos n (vivas π t z) q) := by
  have hs : (1:ℝ) ≤ ((n-t:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-t by omega)
  have hp : 0 < ((n-t:ℕ):ℝ) := by linarith
  have hk' : 0 ≤ K := nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ 6*n by positivity).trans hk) hp
  refine ⟨?_,?_,fun F => ?_,fun i j => ?_,fun l l' => ?_⟩
  · change 1 ≤ (filasLibres n (vivas π t z):ℝ)
    rwa [cardinalFilasLazos π ht.le]
  · change (n:ℝ) ≤ K * (filasLibres n (vivas π t z):ℝ)
    rw [cardinalFilasLazos π ht.le]
    linarith
  · change ((lineasDe n (vivas π t z) F).card:ℝ) ≤ K * (filasLibres n (vivas π t z):ℝ)
    rw [cardinalFilasLazos π ht.le]
    refine le_trans ?_ hk
    have hh : (lineasDe n (vivas π t z) F).card ≤ 6*n :=
      card_image_le.trans ((card_filter_le _ _).trans (seis π t z))
    exact_mod_cast hh
  · change |if cuatro i j ⊆ vivas π t z then q (cuatro i j) else 0| ≤ K / (filasLibres n (vivas π t z):ℝ)
    rw [cardinalFilasLazos π ht.le]
    split
    next h => exact hm i j h
    next => rw [abs_zero]; positivity
  · change |campoMascara n (vivas π t z) q l l'| ≤ K / (filasLibres n (vivas π t z):ℝ)
    rw [cardinalFilasLazos π ht.le]
    exact campoMascaraAcotado (by positivity) hf l l'

/-- La única pérdida al restar los dos funcionales es el factor dos.
La suma finita de mayorantes hace uniforme la elección, incluso para J=0. -/
theorem cotaLazosDesdeCampo : LeyCotaLazosDesdeCampo := by
  intro hcampo J b hb hb1
  obtain ⟨K,ρ₀,hρ₀,h⟩ := hcampo b hb hb1
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb1
  let H := max (max 2 K) (6 / b)
  have hH : 2 ≤ H := (le_max_left 2 K).trans (le_max_left _ _)
  have hK : K ≤ H := (le_max_right 2 K).trans (le_max_left _ _)
  have h6 : 6 ≤ H * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  choose C hC using (fun i : Fin J => ReinasCoste.cotaB (i.val+1) H (by linarith))
  let U := ∑ i, |C i|
  have hU : 0 ≤ U := sum_nonneg fun _ _ => abs_nonneg _
  have hbound (i : Fin J) (T : ReinasCoste.Tablero) (hT : ReinasCoste.Acotado H T) :
      |ReinasCoste.B (i.val+1) T| ≤ U := by
    have he := hC i T hT
    have hp : 0 < T.s := zero_lt_one.trans_le hT.1
    rw [zpow_neg,zpow_natCast] at he
    apply he.trans
    have hs : |C i| ≤ U := single_le_sum (f:=fun k => |C k|)
      (fun k _ => abs_nonneg _) (mem_univ i)
    calc
      _ ≤ U * 1 := mul_le_mul ((le_abs_self _).trans hs)
        (inv_le_one_of_one_le₀ (one_le_pow₀ hT.1)) (by positivity) hU
      _ = _ := mul_one _
  refine ⟨U+U,ρ₀,add_nonneg hU hU,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₀,hm₀⟩ := h ρ hρ hρ'
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨N,hN⟩ := hm₀ m hm
  refine ⟨max N₀ N,?_⟩
  intro n hn hp π t ht z hz hd i
  obtain ⟨_,hs,hl⟩ := hN₀ n ((le_max_left _ _).trans hn) hp
  have ht' := ht.trans_lt hs
  have hsn : 0 < n-t := Nat.sub_pos_of_lt ht'
  have hk : (6:ℝ)*n ≤ H * ((n-t:ℕ):ℝ) := by
    calc
      _ ≤ (H*b)*n := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)
      _ = H*(b*n) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl t ht) (by linarith)
  have hc : K / ((n-t:ℕ):ℝ) ≤ H / ((n-t:ℕ):ℝ) :=
    div_le_div_of_nonneg_right hK (Nat.cast_nonneg _)
  obtain ⟨hx,hf⟩ := hN n ((le_max_right _ _).trans hn) hp π t ht z hz hd
  have ha := acotaEnVivas π ht' z (masaPoisson n (vivas π t z)) hk
    (fun r k hr => (hx r k hr).trans hc) (fun r k => (hf r k).trans hc)
  exact (abs_sub _ _).trans
    (add_le_add (hbound i _ ha) (hbound i _ (fondoAcotado hsn hH)))

end
end ReinasPuente
