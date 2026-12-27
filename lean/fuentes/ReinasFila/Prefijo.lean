import ReinasFila.PrefijoMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem filasIguales : LeyFilasIguales := by
  intro n t π σ hp
  have incl (τ ν : OrdenFila n) (h : ∀ j : Fin n, j.val < t → τ j = ν j) :
      filasRuta τ t ⊆ filasRuta ν t := by
    intro i hi
    have ht : (τ.symm i).val < t := (mem_filter.mp hi).2
    have he : ν.symm i = τ.symm i := by
      apply ν.injective
      rw [ν.apply_symm_apply, ← h _ ht, τ.apply_symm_apply]
    exact mem_filter.mpr ⟨mem_univ _, by rw [he]; exact ht⟩
  exact Subset.antisymm (incl π σ hp) (incl σ π (fun i hi => (hp i hi).symm))

theorem tramoIgual : LeyTramoIgual := by
  intro n t X D π σ b ρ hd a ha hp
  have pf (j : ℕ) (hj : j ≤ a.1) (i : Fin n) (hi : i.val < j) : π i = σ i :=
    hp i (hi.trans_le (hj.trans ha))
  have fr (j : ℕ) (hj : j ≤ a.1) : filasRuta π j = filasRuta σ j :=
    filasIguales (pf j hj)
  have restrict (j : ℕ) (hj : j ≤ a.1) : restringe π j a.2 = restringe σ j a.2 := by
    funext i
    simp only [restringe, fr j hj]
  have legal : ParcialLegal π a.1 a.2 ↔ ParcialLegal σ a.1 a.2 := by
    simp only [ParcialLegal, restrict _ le_rfl, fr _ le_rfl]
  have stop (j : ℕ) (hj : j ≤ a.1) (z : Posicion n) :
      (para X b ρ).F π j z ↔ (para X b ρ).F σ j z := by
    change (ρ ≤ X.desvio π j z) ↔ (ρ ≤ X.desvio σ j z)
    rw [hd, prefijoTC D z (pf j hj)]
  have safe : sinSalida π ((para X b ρ).F π) a.1 a.2 ↔
      sinSalida σ ((para X b ρ).F σ) a.1 a.2 := by
    unfold sinSalida
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    simp only [stop j hj.le, restrict j hj.le]
  simp only [tramoReal, mem_filter, legal, safe, stop a.1 le_rfl]

theorem probIgual : LeyProbIgual := by
  intro n t X π σ hx ht a ha hp
  have same (j : ℕ) (hj : j ≤ t) (y : Posicion n) : restringe π j y = restringe σ j y := by
    have eq : filasRuta π j = filasRuta σ j :=
      filasIguales (fun i hi => hp i (hi.trans_le hj))
    funext i
    simp only [restringe, eq]
  unfold probRuta
  refine prod_congr rfl ?_
  intro j hj
  have jt : j < t := (mem_range.mp hj).trans_le ha
  have jn := jt.trans_le ht
  have rp : π ⟨j, jn⟩ = σ ⟨j, jn⟩ := hp _ jt
  simp only [camino, rutaPeso, leePeso, elige, dif_pos jn,
    same (j+1) jt, same j jt.le, rp]
  exact hx j jn π σ (fun i hi => hp i (hi.trans jt)) _ _ _

theorem origenIgual : LeyOrigenIgual := by
  intro n t X D π σ b ρ hd hx ht v hv hp
  have same : vista π v.1 = vista σ v.1 := by
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i.val < t
    · simp only [vista, hv, if_pos hi, hp i hi]
    · simp only [vista, hv, if_neg hi]
  have tr : v.1 ∈ tramoReal π ((para X b ρ).F π) t ↔
      v.1 ∈ tramoReal σ ((para X b ρ).F σ) t :=
    tramoIgual hd v.1 hv.le hp
  have pr := probIgual hx ht.le v.1 hv.le hp
  simp only [origenFila, tr, same, tablero, pr]

theorem filaIgual : LeyFilaIgual := by
  intro n t X π σ hx ht z f hp r
  have cols : columnasDe π t z r = columnasDe σ t z r := by
    simp only [columnasDe, filasIguales hp]
  unfold fila
  refine sum_congr cols ?_
  intro k _
  have obs : inserta π t z r k = inserta σ t z r k := by
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i.val < t
    · simp only [inserta, if_pos hi, hp i hi]
    · simp only [inserta, if_neg hi]
  rw [hx t ht π σ hp z r k, obs]

end
end ReinasFila

#print axioms ReinasFila.filasIguales
#print axioms ReinasFila.tramoIgual
#print axioms ReinasFila.probIgual
#print axioms ReinasFila.origenIgual
#print axioms ReinasFila.filaIgual
