import ReinasTasas.Base

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Precio del cambio de truncación sobre TODA la zona doble.
El radio se elige antes del tamaño de malla y de la máscara. -/
def Cola (p J : ℕ) (b : ℝ) : Prop :=
  ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ →
          |P J m b ρ π t z - P p m b ρ π t z| ≤ A / (n:ℝ)^(p+1)

theorem precioParcial (H : ℝ) (hH : 2 ≤ H) {p J : ℕ} (hp : p ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (T : ReinasCoste.Tablero), ReinasCoste.Acotado H T →
      |(∑ i : Fin J, ReinasCoste.B (i.val+1) T) -
       (∑ i : Fin p, ReinasCoste.B (i.val+1) T)| ≤ A / T.s^(p+1) := by
  induction J, hp using Nat.le_induction with
  | base => exact ⟨0,le_rfl,by intros; simp⟩
  | succ j hj ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨C,hC⟩ := ReinasCoste.cotaB (j+1) H (by linarith)
    refine ⟨A+|C|,by positivity,fun T hT => ?_⟩
    have hh := hC T hT
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv] at hh
    have ht : 0 < T.s := zero_lt_one.trans_le hT.1
    have hc : |ReinasCoste.B (j+1) T| ≤ |C| / T.s^(p+1) :=
      hh.trans ((div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
       (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
         (pow_le_pow_right₀ hT.1 (by omega))))
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last]
    rw [add_sub_right_comm,add_div]
    exact (abs_add_le _ _).trans (add_le_add (h T hT) hc)

/-- Mantiene la potencia s^(-(p+1)) en cotaB hasta que el corte da s ≥ bn. -/
theorem cola {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {p J : ℕ} (hp : p ≤ J) : Cola p J b := by
  obtain ⟨K,ρ₀,hρ₀,h⟩ := campoResidual b hb hb1
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb1
  let H := max (max 2 K) (6 / b)
  have hH : 2 ≤ H := (le_max_left 2 K).trans (le_max_left _ _)
  have hK : K ≤ H := (le_max_right 2 K).trans (le_max_left _ _)
  have h6 : 6 ≤ H * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  obtain ⟨A,hA,hB⟩ := precioParcial H hH hp
  refine ⟨(A+A)/b^(p+1),ρ₀,by positivity,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₀,hm₀⟩ := h ρ hρ hρ'
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨N,hN⟩ := hm₀ m hm
  refine ⟨max N₀ N,?_⟩
  intro n hn hpos π t ht z hz hd
  obtain ⟨_,hs,hl⟩ := hN₀ n ((le_max_left _ _).trans hn) hpos
  have ht' := ht.trans_lt hs
  have hsn : 0 < n-t := Nat.sub_pos_of_lt ht'
  have hk : (6:ℝ)*n ≤ H * ((n-t:ℕ):ℝ) := by
    calc
      _ ≤ (H*b)*n := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)
      _ = H*(b*n) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl t ht) (by linarith)
  have hc := div_le_div_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) (n-t))
  obtain ⟨hx,hf⟩ := hN n ((le_max_right _ _).trans hn) hpos π t ht z hz hd
  have ha := acotaEnVivas π ht' z (masaPoisson n (vivas π t z)) hk
    (fun r k hr => (hx r k hr).trans hc) (fun r k => (hf r k).trans hc)
  have hR := hB _ ha
  have hT := hB _ (fondoAcotado hsn hH)
  let T := residualLazos n (vivas π t z) (masaPoisson n (vivas π t z))
  have hr : T.s = ((n-t:ℕ):ℝ) := by
    change (filasLibres n (vivas π t z):ℝ) = _
    rw [cardinalFilasLazos π ht'.le]
  rw [hr] at hR
  have htf : (torresLazos (n-t)).s = ((n-t:ℕ):ℝ) := rfl
  rw [htf] at hT
  unfold P
  rw [fe_pot,fe_pot]
  unfold potencialMascara
  rw [add_sub_add_left_eq_sub,sum_sub_distrib,sum_sub_distrib,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  refine (add_le_add hR hT).trans ?_
  rw [← add_div,div_div,← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (hl t ht) _)

/-- La hija de cualquier elección legal sigue en el tubo doble.
No se condiciona por el éxito posterior. -/
theorem hija {n t m : ℕ} {π : OrdenFila n} {ρ : ℝ} {z : Posicion n} {c : Fin n}
    (ht : t < n) (hz : ParcialLegal π t z) (hd : totalTC (Dfis m n) π t z < ρ)
    (hn : 394/(n:ℝ) ≤ ρ) (hc : c ∈ columnas π t ht z) :
    ParcialLegal π (t+1) (coloca π t ht z c) ∧
    totalTC (Dfis m n) π (t+1) (coloca π t ht z c) < 2*ρ := by
  obtain ⟨hy,he⟩ := mem_filter.mp (colocaHijo ht hz hc)
  have hl := memPleno.mp hy
  have hu := ReinasDiscrepancia.total (Dfis m n) ht hl
  rw [he] at hu
  exact ⟨hl,by linarith⟩

theorem saltoPequeno {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → 394/(n:ℝ) ≤ ρ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (394/ρ)
  refine ⟨N,fun n hn h => (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hh := (div_lt_iff₀ hρ).mp (hN.trans_le (Nat.cast_le.mpr hn))
  linarith

end
end ReinasTasas
