import ReinasTramo.Inventario
import ReinasContinuacion.FisicoReconstruccion

namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

/-- Cada casilla recibe una vez la tarifa de la fila y tres veces la
tarifa ordinaria. Una vacante solo recibe la tarifa ordinaria. -/
theorem tarifaFisica (n : ℕ) (L : Finset ℕ) :
    ∃ v, ∀ e, ReinasMascara.lectura (inc n L) v e = 1 := by
  let w := fun l : ℕ => if l < n then (-2:ℝ) else 1
  refine ⟨fun j => w (enumera L j),?_⟩
  intro e
  rw [ReinasMascara.lectura,← sum_image (f:=w) (enum_iny L).injOn,original]
  rcases (memAtomo.mp (enum_mem (atomos n L) e)).2 with ⟨i,j,he⟩|⟨l,hl,_,he⟩
  · have h (l : ℕ) (hl : l ∈ cuatro i j) : w l = if l = i.val then -2 else 1 := by
      have eq : l < n ↔ l = i.val := by
        simp only [cuatro,mem_insert,mem_singleton] at hl
        omega
      simp only [w,eq]
    rw [he, sum_congr rfl h]
    have h' (l : ℕ) : (if l = i.val then (-2:ℝ) else 1) =
        1 - (if l = i.val then 3 else 0) := by split <;> norm_num
    simp_rw [h']
    rw [sum_sub_distrib,sum_const,cardCuatro,sum_ite_eq',if_pos (by simp [cuatro])]
    norm_num
  · rw [he,sum_singleton]
    exact if_neg (by omega)

/-- Un átomo elegido toca solo a sí mismo. En un átomo ausente, su
número de contactos es el de líneas, porque cada línea se cubre y un
átomo distinto no puede ocupar dos de ellas. -/
theorem choqueReal {n : ℕ} {L : Finset ℕ} (X : Finset (Ind n L))
    (hc : ∀ j, (X.filter (fun e => j ∈ inc n L e)).card = 1) (e : Ind n L) :
    (X.filter (fun a => ¬ Disjoint (inc n L a) (inc n L e))).card =
      if (inc n L e).card = 1 ∨ e ∈ X then 1 else 4 := by
  have hh := (soporte n L e).2.1
  by_cases he : e ∈ X
  · rw [if_pos (Or.inr he)]
    refine card_eq_one.mpr ⟨e,?_⟩
    ext a
    rw [mem_filter,mem_singleton,Finset.not_disjoint_iff]
    constructor
    · rintro ⟨ha,j,hj,hj'⟩
      exact card_le_one_iff.mp (hc j).le (mem_filter.mpr ⟨ha,hj⟩) (mem_filter.mpr ⟨he,hj'⟩)
    · rintro rfl
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (inc n L a).card by omega)
      exact ⟨he,j,hj,hj⟩
  have hi (a : Ind n L) (ha : a ∈ X) :
      (if ¬ Disjoint (inc n L a) (inc n L e) then 1 else 0) =
        ∑ j ∈ inc n L e, if j ∈ inc n L a then (1:ℕ) else 0 := by
    have hle := fq_unica n L a e (fun h => he (h ▸ ha))
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,mul_one]
    by_cases h : Disjoint (inc n L a) (inc n L e)
    · simp [h,disjoint_iff_inter_eq_empty.mp h]
    · obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h
      have hp := card_pos.mpr (show ((inc n L a) ∩ (inc n L e)).Nonempty from
        ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩)
      rw [if_pos h]
      omega
  have hv (j : Fin L.card) :
      (∑ a ∈ X, if j ∈ inc n L a then (1:ℕ) else 0) = 1 := by
    rw [← sum_filter,sum_const,hc,one_smul]
  calc
    _ = ∑ a ∈ X, if ¬ Disjoint (inc n L a) (inc n L e) then (1:ℕ) else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = (inc n L e).card := by
      rw [sum_congr rfl hi,sum_comm]
      simp_rw [hv]
      simp
    _ = _ := by rcases hh with hh|hh <;> simp [hh,he]

end
end ReinasTramo

