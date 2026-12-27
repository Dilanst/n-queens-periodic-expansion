import ReinasLeyHC2.ColaMeta

namespace ReinasLeyHC2
open ArticuloA ArticuloA.RealFinita ArticuloA.Historias ArticuloA.Trayectoria
open ArticuloA.Trayectoria.ProfileKernel ArticuloA.Trayectoria.Adjunto
open scoped NNReal BigOperators
noncomputable section
open Classical

set_option maxHeartbeats 1200000

theorem pesoEvento : LeyPesoEvento := by
  intro X l b
  rw [← Finset.sum_filter, sumar_masas_en_un_evento]
  apply le_antisymm <;> apply NNReal.coe_le_coe.mpr <;> apply avg_mono masas l
  all_goals
    intro a ha
    have mem : a.2 ∈ (l.map Prod.snd).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simp [mark, mem, masas]

theorem colaBilateral : LeyBilateral := by
  intro X P law D B θ cent jump tp small m T mT x g
  have neg (u y) : media (P u y) (fun s => -(D u y s)) = 0 := by
    have e := media_affine (P u y) (D u y) 0 (-1)
    simpa only [zero_add, neg_one_mul, mul_zero, cent u y, neg_zero] using e
  have hi := cola_superior_de_pasos P law D cent jump tp small 0 m T mT x g
  have lo := cola_superior_de_pasos P law (fun u y b => -(D u y b)) neg
    (fun u y j h => by simpa only [abs_neg] using jump u y j h) tp small 0 m T mT x g
  let H := rutas P 0 T x
  let val := fun l : List X => sumarPasos D 0 x 0 (l.take m)
  have reverse (l : List X) :
      sumarPasos (fun u y b => -(D u y b)) 0 x 0 (l.take m) = -val l := by
    simpa only [neg_zero, val] using cambiar_signo_de_la_suma D (l.take m) 0 x 0
  simp_rw [reverse] at lo
  have both : avg masas H (mark masas (fun l => g < |val l|)) ≤
      avg masas H (mark masas (fun l => g ≤ val l)) +
      avg masas H (mark masas (fun l => g ≤ -val l)) := by
    change _ ≤ masas.add _ _
    rw [← ArticuloA.Trayectoria.E2.avg_plus]
    apply avg_mono masas H
    intro j _
    change mark masas (fun l => g < |val l|) j.2 ≤
      mark masas (fun l => g ≤ val l) j.2 + mark masas (fun l => g ≤ -val l) j.2
    by_cases hit : g < |val j.2|
    · have hor : g ≤ val j.2 ∨ g ≤ -val j.2 := by
        rw [abs_eq_max_neg] at hit
        exact le_max_iff.mp hit.le
      rcases hor with h | h
      · apply le_trans _ (le_add_of_nonneg_right (zero_le _))
        simp [mark, hit, h]
      · apply le_trans _ (le_add_of_nonneg_left (zero_le _))
        simp [mark, hit, h]
    · simp only [mark, if_neg hit]
      exact zero_le _
  have bR := NNReal.coe_le_coe.mpr both
  change (avg masas H _).val ≤ (avg masas H _).val + (avg masas H _).val at bR
  exact bR.trans ((add_le_add hi lo).trans (le_of_eq (by ring)))

theorem salidaHC : LeySalidaHC := by
  intro X ι inst P x ok Y bad T B θ g L u w law jump bp tp small gp lp wp margin track
  let H := rutas P 0 T x
  let S := (H.map Prod.snd).toFinset
  let M := ruidoHC P x ok Y
  have nn : ∀ l ∈ S, 0 ≤ masaAgregada H l :=
    fun l _ => (avg masas H (mark masas (fun y => y = l))).property
  have testigo (l) (hl : l ∈ S) (hbad : bad l) : ∃ i t, t ≤ T ∧ g < |M l i t| := by
    obtain ⟨atom, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    obtain ⟨s, E, D, st, high, drift, coord⟩ := track atom hm hbad
    obtain ⟨i, t, ts, hit⟩ := ArticuloA.Seguimiento.ruido_en_primera_salida
      E D (fun i t => w * M atom.2 i t) s T st (w * g) L u (mul_nonneg wp.le gp) lp
      margin drift coord high
    rw [abs_mul, abs_of_pos wp] at hit
    exact ⟨i, t, ts.trans st, (mul_lt_mul_left wp).mp hit⟩
  have peso (event : List X → Prop) :
      (∑ l ∈ S, if event l then masaAgregada H l else 0) =
        (avg masas H (mark masas event)).val := by
    refine Eq.trans ?_ (pesoEvento H event)
    apply Finset.sum_congr
    · ext j
      simp [S]
    · intro j _
      by_cases e : event j <;> simp [e]
  have colas (i : ι) (t : ℕ) (ht : t ≤ T) :
      (∑ l ∈ S, if g < |M l i t| then masaAgregada H l else 0) ≤
        2 * Real.exp (T * (θ * B)^2 - θ * g) := by
    refine le_trans (le_of_eq (Eq.trans ?_ (peso (fun l => g < |M l i t|)))) ?_
    · apply Finset.sum_congr rfl
      intro l _
      by_cases e : g < |M l i t| <;> simp [e]
    have bound (v z) (j) (hj : j ∈ P v z) : |innovacionActiva P ok (Y i) v z j.2| ≤ B := by
      by_cases active : ok v z
      · simpa only [innovacionActiva, if_pos active] using jump i v z active j hj
      · simpa only [innovacionActiva, if_neg active, abs_zero] using bp
    have step := colaBilateral P law (innovacionActiva P ok (Y i))
      (innovacion_activa_centrada P ok (Y i) law) bound tp small t T ht x g
    apply step.trans
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_sub
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (sq_nonneg _)) le_rfl)) (by norm_num)
  have est := ArticuloA.Seguimiento.masa_de_salida S (masaAgregada H) nn bad M T g _
    testigo colas
  exact (le_of_eq (peso bad).symm).trans est

theorem colaUniforme : LeyColaUniforme := by
  intro A B α u K a0 bp ap hu kp
  obtain ⟨θ, c, tp, cp, small, ex⟩ := exponente_hasta_el_corte B α bp ap
  obtain ⟨n₀, pref⟩ := prefactor_del_corte c cp
  refine ⟨c / 2, by positivity, n₀ + 1, ?_⟩
  intro n hn T tT X ι inst P x ok Y bad card law jump track
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have alp : 0 < α * (n : ℝ) := mul_pos ap np
  have bound : (T : ℝ) * (A / n) ≤ 2 * A := by
    have hT : (T : ℝ) ≤ 2 * n := by exact_mod_cast tT
    calc
      _ ≤ (2 * n) * (A / n) := mul_le_mul_of_nonneg_right hT (div_nonneg a0 np.le)
      _ = _ := by field_simp; ring
  have margin : (1 / (α * n) * (α * n) + 1) * Real.exp (T * (A / n)) < u := by
    rw [div_mul_cancel₀ _ alp.ne', one_add_one_eq_two]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr bound) (by norm_num)).trans_lt hu
  have finite := salidaHC P x ok Y bad T law jump bp.le tp.le small alp.le
    (div_nonneg a0 np.le) (one_div_pos.mpr alp) margin track
  apply finite.trans
  calc
    _ ≤ (K * (6 + 4 * (↑(2 * n - 1) : ℝ))) * (T + 1) * (2 * Real.exp (-(c * n))) := by
      have mult := mul_le_mul_of_nonneg_right card (show 0 ≤ (T : ℝ) + 1 by positivity)
      have smallTail := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ex n T tT))
        (show 0 ≤ (2 : ℝ) by norm_num)
      exact mul_le_mul mult smallTail (by positivity) (by positivity)
    _ = K * ((6 + 4 * (↑(2 * n - 1) : ℝ)) * (T + 1) * (2 * Real.exp (-(c * n)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pref n (by omega) T tT) kp

end
end ReinasLeyHC2

#print axioms ReinasLeyHC2.pesoEvento
#print axioms ReinasLeyHC2.colaBilateral
#print axioms ReinasLeyHC2.salidaHC
#print axioms ReinasLeyHC2.colaUniforme
