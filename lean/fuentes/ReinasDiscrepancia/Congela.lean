import ReinasDiscrepancia.CongelaIIMeta
import ReinasDiscrepancia.Balance
import ReinasDiscrepancia.Ejes
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem picoLe {S : Finset ℕ} {f : ℕ → ℝ} {u : ℝ} :
    pico S f ≤ u ↔ 0 ≤ u ∧ ∀ j ∈ S, f j ≤ u := by
  unfold pico
  rw [max'_le_iff]
  simp

theorem estaViva {π : OrdenFila n} {z : Posicion n} {j : ℕ}
    (D : DatosTC n) (hv : j ∈ vivas π t z) :
    congelada D π t z j = activaTC D π t z j := by
  cases t <;> simp [congelada,hv]

theorem congela : LeyCongela := by
  intro n t D π z ht hz j
  by_cases hv : j ∈ vivas π (t+1) z
  · rw [estaViva D hv]
    by_cases hj : j < 2*n
    · obtain ⟨hp,hs⟩ := pasoEje (K:=3) (D.indice j)
        (referencia (D.F j) (fraccion n t)) (referencia (D.F j) (fraccion n (t+1)))
        ht hz hj hv (by simpa using mezcla (D.F j) ht)
      rw [estaViva D hp]
      norm_num [activaTC,hj,errorPart] at hs ⊢
      exact hs
    · obtain ⟨hp,hs⟩ := pasoLinea (D.oblicua j) ht hz (le_of_not_gt hj) hv
      rw [estaViva D hp]
      simpa only [activaTC,if_neg hj] using hs
  · rw [congelada,if_neg hv]
    exact le_add_of_nonneg_right (by positivity)

theorem total : LeyTotal := by
  intro n t D π z ht hz
  obtain ⟨_,_,hs⟩ := balance D ht hz
  have ha := (picoLe (S:=lineas n) (f:=congelada D π t (restringe π t z))).mp le_rfl
  have hp : pico (lineas n) (congelada D π (t+1) z) ≤
      pico (lineas n) (congelada D π t (restringe π t z)) + 6/n := by
    exact picoLe.mpr ⟨add_nonneg ha.1 (by positivity), fun j hj =>
      (congela D ht hz j).trans (add_le_add (ha.2 j hj) le_rfl)⟩
  unfold totalTC
  refine (add_le_add hs hp).trans ?_
  exact le_of_eq (by ring)

theorem otrasLe (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    restantes D π t z ≤ totalTC D π t z := by
  have h := (picoLe (S:=lineas n) (f:=congelada D π t z)).mp le_rfl
  exact add_le_add le_rfl (picoLe.mpr ⟨h.1,fun j hj => h.2 j (mem_filter.mp hj).1⟩)

theorem separa (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (r : ℝ) :
    totalTC D π t z ≤ r ↔ restantes D π t z ≤ r ∧
    ∀ j ∈ vivas π t z, 2*n ≤ j → comun D π t z + difLinea (D.oblicua j) π t z j ≤ r := by
  constructor
  · intro h
    refine ⟨(otrasLe D π t z).trans h,?_⟩
    intro j hv hj
    have hs : j ∈ lineas n :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩
    have hh := (picoLe (S:=lineas n) (f:=congelada D π t z)).mp le_rfl
    have hu := hh.2 j hs
    rw [estaViva D hv,activaTC,if_neg (not_lt.mpr hj)] at hu
    exact (add_le_add le_rfl hu).trans h
  · rintro ⟨h,ha⟩
    unfold restantes at h
    unfold totalTC
    rw [← le_sub_iff_add_le',picoLe] at h ⊢
    refine ⟨h.1,?_⟩
    intro j hj
    by_cases hc : j < 2*n ∨ j ∉ vivas π t z
    · exact h.2 j (mem_filter.mpr ⟨hj,hc⟩)
    obtain ⟨hn,hv⟩ := not_or.mp hc
    rw [estaViva D (not_not.mp hv),activaTC,if_neg hn]
    exact le_sub_iff_add_le'.mpr (ha j (not_not.mp hv) (le_of_not_gt hn))

theorem monitorTC : LeyMonitorTC := by
  intro n D X b hx
  refine ⟨⟨D.oblicua,comun D,restantes D,?_,?_,?_⟩⟩
  · intro π t ht z hz
    unfold comun marginal parcela errorPart
    exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  · intro π t ht z hz r
    rw [hx]
    exact separa D π t z r
  · intro π t h z hz
    have ht : t < n := lt_of_lt_of_le h (Nat.sub_le n _)
    rw [hx]
    refine ⟨(balance D ht hz).2.2.trans ?_,(otrasLe D π (t+1) z).trans (total D ht hz)⟩
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))
end
end ReinasDiscrepancia
