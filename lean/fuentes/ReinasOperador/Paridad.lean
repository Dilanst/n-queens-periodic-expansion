import ReinasOperador.EnunciadosParidad

namespace ReinasOperador

theorem presentesIff : LeyPresentes := by
  intro n hn j i
  have he : i = ⟨0,hn⟩ ↔ i.val = 0 := Fin.ext_iff
  simp only [presentes, ausentes, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, huecoD, huecoA, Prod.mk.injEq, he, desfase]
  split <;> simp only [zero_ne_one] <;> tauto

theorem desfaseParidad : LeyDesfase := by
  intro n j hj
  have ht : (3 : Fin 6).val = 3 := rfl
  have hc : (4 : Fin 6).val = 4 := rfl
  fin_cases j <;> by_cases hp : n % 2 = 0 <;>
    norm_num [desfase, hojaD, traslado, hp, Fin.ext_iff, ht, hc] at hj ⊢ <;> omega

theorem formulaNodos : LeyFormulaNodos := by
  intro n hn i
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (3 : Fin 6).val = 3 := rfl
  have hc : (4 : Fin 6).val = 4 := rfl
  unfold nodoFis izFis deFis bordeCelda
  generalize hojaFis i = j
  fin_cases j <;> by_cases hp : n % 2 = 0 <;>
    norm_num [desfase, hojaD, traslado, numeroOblicuo, origenHoja, anchoHoja,
      hp, Fin.ext_iff, ht, hc] <;> field_simp <;> ring

/-- La parametrización por celdas presentes es inyectiva. Su imagen es
exactamente el conjunto de rectas discretas de las seis hojas. -/
theorem lineasExactas : LeyLineasExactas := by
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro i k hik
    have hs : hojaFis i = hojaFis k := congrArg (fun y : Linea => y.1) hik
    have hz : nodoFis i = nodoFis k := congrArg Prod.snd hik
    refine Subtype.ext (Prod.ext hs (Fin.ext ?_))
    change indiceFis i = indiceFis k
    rw [formulaNodos, formulaNodos, hs] at hz
    split at hz
    · have hl := add_right_cancel ((div_left_inj' hn'.ne').mp hz)
      exact_mod_cast hl
    · have hl : numeroOblicuo n (hojaFis k) (indiceFis i) =
          numeroOblicuo n (hojaFis k) (indiceFis k) := by
        exact_mod_cast ((div_left_inj' hn'.ne').mp hz)
      unfold numeroOblicuo at hl
      omega
  · rintro ⟨j,z⟩
    constructor
    · rintro ⟨i,hi⟩
      have hs : hojaFis i = j := congrArg (fun y : Linea => y.1) hi
      have hz : nodoFis i = z := congrArg Prod.snd hi
      rw [formulaNodos, hs] at hz
      simp only [LineaDiscreta]
      split
      next h =>
        rw [if_pos h] at hz
        exact ⟨i.val.2, hz.symm⟩
      next h =>
        rw [if_neg h] at hz
        obtain ⟨ha, hb, hc⟩ := desfaseParidad n j (by omega)
        have hm : indiceFis i ≠ 0 ∨ desfase n j = 1 := by
          rw [← hs]
          exact (presentesIff n hn _ _).mp i.property
        have hi' : indiceFis i < n := i.val.2.isLt
        refine ⟨numeroOblicuo n j (indiceFis i), ?_, ?_, hz.symm⟩
        · unfold numeroOblicuo traslado
          split <;> omega
        · unfold numeroOblicuo
          omega
    · simp only [LineaDiscreta]
      split
      next h =>
        rintro ⟨k,hk⟩
        have ho : desfase n j = 1 := by
          have ht : (3 : Fin 6).val = 3 := rfl
          have hc : (4 : Fin 6).val = 4 := rfl
          unfold desfase hojaD
          split_ifs <;> simp only [Fin.ext_iff, show (2 : Fin 6).val = 2 from rfl, ht, hc] at * <;> omega
        let i : Etiqueta n hn := ⟨(j,k), (presentesIff n hn j k).mpr (Or.inr ho)⟩
        refine ⟨i, Prod.ext rfl ?_⟩
        change nodoFis i = z
        rw [formulaNodos, if_pos (show (hojaFis i).val < 2 from h)]
        exact hk.symm
      next h =>
        rintro ⟨k,hk,hpar,hz⟩
        obtain ⟨ha,hb,hc⟩ := desfaseParidad n j (by omega)
        have hlim : 0 < k + traslado n j ∧ k + traslado n j < 2*n := by
          unfold traslado
          split at hk <;> split <;> omega
        let m := (k + traslado n j).toNat / 2
        have hm : m < n := by unfold m; omega
        have heq : numeroOblicuo n j m = k := by unfold numeroOblicuo m; omega
        have hp : m ≠ 0 ∨ desfase n j = 1 := by unfold numeroOblicuo at heq; omega
        let i : Etiqueta n hn := ⟨(j,⟨m,hm⟩), (presentesIff n hn j _).mpr hp⟩
        refine ⟨i, Prod.ext rfl ?_⟩
        change nodoFis i = z
        rw [formulaNodos, if_neg (show ¬ (hojaFis i).val < 2 from h)]
        change (numeroOblicuo n j m : ℝ) / n = z
        rw [heq, hz]

end ReinasOperador
