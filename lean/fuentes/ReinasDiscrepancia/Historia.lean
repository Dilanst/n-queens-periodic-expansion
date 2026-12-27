import ReinasDiscrepancia.HistoriaMeta

namespace ReinasDiscrepancia
open ReinasTrayecto ReinasEstabilidad ReinasMascara Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000

theorem historiaTC : LeyHistoriaTC := by
  intro n t D π π' z z' hp hz
  have incl (σ τ : OrdenFila n) (h : ∀ s : Fin n, s.val < t → σ s = τ s)
      (u : ℕ) (hu : u ≤ t) : filasRuta σ u ⊆ filasRuta τ u := by
    intro i hi
    have hs : (σ.symm i).val < u := (mem_filter.mp hi).2
    have he : τ.symm i = σ.symm i := by
      apply τ.injective
      rw [τ.apply_symm_apply,←h (σ.symm i) (hs.trans_le hu),σ.apply_symm_apply]
    exact mem_filter.mpr ⟨mem_univ _,by rw [he]; exact hs⟩
  have hf (u : ℕ) (hu : u ≤ t) : filasRuta π u = filasRuta π' u :=
    Subset.antisymm (incl π π' hp u hu) (incl π' π (fun i hi => (hp i hi).symm) u hu)
  have hv (u : ℕ) (hu : u ≤ t) (x y : Posicion n)
      (hx : ∀ i ∈ filasRuta π u, x i = y i) : vivas π u x = vivas π' u y := by
    have hb : (filasRuta π u).biUnion (fun i => cuatro i (x i)) =
        (filasRuta π u).biUnion (fun i => cuatro i (y i)) := by
      refine biUnion_congr rfl ?_
      intro i hi
      rw [hx i hi]
    unfold vivas libres
    rw [←hf u hu,hb]
  -- La comparación debe conservar todos los instantes en que se congeló una línea.
  have hc (u : ℕ) : u ≤ t → ∀ x y : Posicion n, (∀ i ∈ filasRuta π u, x i = y i) →
      congelada D π u x = congelada D π' u y := by
    induction u with
    | zero =>
      intro hu x y hx
      funext j
      simp only [congelada,activaTC,difLinea,tramoD,hv 0 hu x y hx]
    | succ u ih =>
      intro hu x y hx
      have hu' := Nat.le_of_succ_le hu
      have hr : congelada D π u (restringe π u x) =
          congelada D π' u (restringe π' u y) := by
        apply ih hu'
        intro i hi
        have hi' : i ∈ filasRuta π' u := by rw [←hf u hu']; exact hi
        simp only [restringe,if_pos hi,if_pos hi']
        exact hx i (filasIncluidas π (Nat.le_succ u) hi)
      funext j
      simp only [congelada,activaTC,difLinea,tramoD,hv (u+1) hu x y hx,hr]
  simp only [totalTC,comun,marginal,parcela,hv t le_rfl z z' hz,hc t le_rfl z z' hz]

theorem prefijoTC : LeyPrefijoTC := by
  intro n t D π π' z hp
  exact historiaTC D hp (fun _ _ => rfl)

theorem inicioTC {n : ℕ} (D : DatosTC n) (π π' : OrdenFila n) (z z' : Posicion n) :
    totalTC D π 0 z = totalTC D π' 0 z' := by
  refine historiaTC D ?_ ?_
  · intro i hi
    exact (Nat.not_lt_zero _ hi).elim
  · intro i hi
    exact (Nat.not_lt_zero _ (mem_filter.mp hi).2).elim

end
end ReinasDiscrepancia
