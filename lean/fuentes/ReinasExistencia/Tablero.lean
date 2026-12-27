import ReinasExistencia.EnunciadosTablero

namespace ReinasExistencia

theorem particion {n : ℕ} {ι : Type} (s : Finset ι) (π : Equiv.Perm (Fin n) → ι)
    (hc : ∀ x, Legal x → π x ∈ s) : Q n = ∑ i ∈ s, masa π i := by
  classical
  have cubre : (soluciones n).toSet.MapsTo π s := by
    intro x hx
    exact hc x (Finset.mem_filter.mp hx).2
  unfold Q masa terminaciones
  rw [Finset.card_eq_sum_card_fiberwise cubre, Nat.cast_sum]

theorem masa_no_neg {n : ℕ} {ι : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι) :
    0 ≤ masa π i :=
  Nat.cast_nonneg _

theorem masa_cero_iff : MasaCeroIff := by
  intro n ι π i
  simp [masa, terminaciones, Finset.filter_eq_empty_iff, soluciones, ne_eq]

theorem masa_hijos : MasaHijos := by
  classical
  intro n ι κ π i σ t hp
  have cubre : (terminaciones π i).toSet.MapsTo σ t := by
    intro x hx
    obtain ⟨hx', hi⟩ := Finset.mem_filter.mp hx
    exact (hp x (Finset.mem_filter.mp hx').2).mpr hi
  unfold masa
  rw [Finset.card_eq_sum_card_fiberwise cubre, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have fibra : (terminaciones π i).filter (fun x => σ x = j) = terminaciones σ j := by
    ext x
    simp only [terminaciones, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hj'⟩
      exact ⟨hx, hj'⟩
    · rintro ⟨hx, hj'⟩
      exact ⟨⟨hx, (hp x (Finset.mem_filter.mp hx).2).mp (hj'.symm ▸ hj)⟩, hj'⟩
  rw [fibra]

theorem particion_prefijos : ParticionPrefijos := by
  intro n k hk
  exact particion Finset.univ (prefijo hk) fun _ _ => Finset.mem_univ _

theorem division_fila : DivisionFila := by
  classical
  intro n k hk h
  let agregar : Fin n → Fin (k+1) → Fin n := fun c => Fin.snoc h c
  let σ := prefijo (Nat.succ_le_of_lt hk)
  let hijos := Finset.univ.image agregar
  have hp (x : Equiv.Perm (Fin n)) (_hx : Legal x) :
      σ x ∈ hijos ↔ prefijo hk.le x = h := by
    have inicio : Fin.init (σ x) = prefijo hk.le x := rfl
    rw [← inicio, Finset.mem_image]
    constructor
    · rintro ⟨c, _, hc⟩
      rw [← hc]
      exact Fin.init_snoc (α := fun _ : Fin (k+1) => Fin n) c h
    · intro he
      refine ⟨σ x (Fin.last k), Finset.mem_univ _, ?_⟩
      unfold agregar
      rw [← he, Fin.snoc_init_self]
  have inj : Function.Injective agregar :=
    Fin.snoc_right_injective (α := fun _ : Fin (k+1) => Fin n) h
  rw [masa_hijos (prefijo hk.le) h σ hijos hp, Finset.sum_image inj.injOn]

-- Comprobación de las dos firmas con argumentos explícitos.
#check (@particion : Particion)
#check (@masa_no_neg : MasaNoNeg)

end ReinasExistencia
