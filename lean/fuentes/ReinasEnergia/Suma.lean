import ReinasEnergia.Objetivo
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical


variable {n : ℕ}

abbrev Rot (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin (2*n) ⊕ Fin (2*n)

def rotulo : Rot n → Linea
  | .inl i => (0, medio i)
  | .inr (.inl i) => (1, medio i)
  | .inr (.inr (.inl k)) => linD n k
  | .inr (.inr (.inr k)) => linA n k

def usado : Rot n → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl k)) => k.val ≠ 0
  | .inr (.inr (.inr k)) => k.val ≠ 0

theorem rotuloIny (hn : 0 < n) : Function.Injective (rotulo (n:=n)) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rintro (i|i|i|i) (j|j|j|j) e
  all_goals
    simp only [rotulo,linD,linA,Prod.mk.injEq,medio] at e
    first
    | solve
      | simp only [Sum.inl.injEq,Sum.inr.injEq, Fin.ext_iff]
        have he := e.2
        try rw [sub_left_inj] at he
        have eq := (div_left_inj' h).mp he
        try rw [add_left_inj] at eq
        exact_mod_cast eq
    | have he := e.1
      first | contradiction | split_ifs at he <;> contradiction

theorem rotuloValido (hn : 0 < n) (i : Rot n) (hi : usado i) :
    LineaDiscreta n (rotulo i) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rcases i with i|i|k|k
  · exact ⟨i,rfl⟩
  · exact ⟨i,rfl⟩
  · change k.val ≠ 0 at hi
    have hz : (k.val:ℝ) / n - 1 = (((k.val:ℤ) - n : ℤ):ℝ) / n := by
      push_cast; field_simp
    simp only [LineaDiscreta,rotulo,linD]
    split_ifs with h₀
    all_goals
      norm_num
      first
      | exact ⟨(k.val:ℤ) - n, by omega, by omega, hz⟩
      | omega
  · change k.val ≠ 0 at hi
    simp only [LineaDiscreta,rotulo,linA]
    split_ifs with h₀
    all_goals
      norm_num
      first
      | exact ⟨(k.val:ℤ), by omega, by omega, by norm_num⟩
      | omega

theorem rotuloCubre (hn : 0 < n) (x : Linea) (hx : LineaDiscreta n x) :
    ∃ i : Rot n, usado i ∧ rotulo i = x := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rcases x with ⟨j,z⟩
  simp only [LineaDiscreta] at hx
  split at hx
  next hj =>
    obtain ⟨i,hi⟩ := hx
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨.inl i,trivial,Prod.ext rfl hi.symm⟩
    · exact ⟨.inr (.inl i),trivial,Prod.ext rfl hi.symm⟩
  next hj =>
    obtain ⟨l,hb,hp,hz⟩ := hx
    split at hb
    next h₄ =>
      let k : Fin (2*n) := ⟨(l+n).toNat,by omega⟩
      have hk : (k.val:ℤ) = l+n := by dsimp [k]; omega
      refine ⟨.inr (.inr (.inl k)),show k.val ≠ 0 by omega,Prod.ext ?_ ?_⟩
      · change (if ((k.val:ℤ)-n)%2 = 0 then (2:Fin 6) else 3) = j
        split <;> omega
      · change (k.val:ℝ)/n - 1 = z
        have hh : (k.val:ℝ) = (l:ℝ)+n := by exact_mod_cast hk
        rw [hz,hh];field_simp
    next h₄ =>
      let k : Fin (2*n) := ⟨l.toNat,by omega⟩
      have hk : (k.val:ℤ) = l := by dsimp [k]; omega
      refine ⟨.inr (.inr (.inr k)),show k.val ≠ 0 by omega,Prod.ext ?_ ?_⟩
      · change (if k.val%2 = 0 then (4:Fin 6) else 5) = j
        split <;> omega
      · change (k.val:ℝ)/n = z
        rw [hz,← hk]; norm_num

theorem sumaEtiquetas (hn : 0 < n) (F : Linea → ℝ) :
    (∑ i : Etiqueta n hn, F (lineaFis i)) =
    (∑ i : Fin n, F (0,medio i)) + ((∑ i : Fin n, F (1,medio i)) +
    ((∑ k : Fin (2*n), if k.val ≠ 0 then F (linD n k) else 0) +
    (∑ k : Fin (2*n), if k.val ≠ 0 then F (linA n k) else 0))) := by
  have eq : Finset.univ.image (lineaFis (hn:=hn)) =
      (Finset.univ.filter (usado (n:=n))).image rotulo := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,Finset.mem_filter,true_and]
    rw [(lineasExactas n hn).2]
    exact ⟨rotuloCubre hn x,fun ⟨i,hi,he⟩ => he ▸ rotuloValido hn i hi⟩
  calc
    _ = ∑ x ∈ Finset.univ.image (lineaFis (hn:=hn)), F x :=
      (sum_image (f:=F) (lineasExactas n hn).1.injOn).symm
    _ = _ := by
      rw [eq,sum_image (rotuloIny hn).injOn, sum_filter]
      simp only [Fintype.sum_sum_type, usado,rotulo,if_true]

theorem masaExacta : LeyMasaM := by
  intro n hn f
  unfold masaM mediaLinea vf vc vd va
  rw [sumaEtiquetas hn (fun x => f x ^ 2)]
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
  ring

theorem proyExacta (hn : 0 < n) (f : Linea → ℝ) :
    (∑ i : Etiqueta n hn, omegaRC (hojaFis i) * f (lineaFis i)) =
    (∑ i : Fin n, vf f i) - ∑ i : Fin n, vc f i := by
  have zd (k : Fin (2*n)) : omegaRC (linD n k).1 = 0 := by
    unfold linD; split <;> rfl
  have za (k : Fin (2*n)) : omegaRC (linA n k).1 = 0 := by
    unfold linA; split <;> rfl
  refine (sumaEtiquetas hn (fun x => omegaRC x.1 * f x)).trans ?_
  simp [zd,za,show omegaRC 0 = 1 from rfl,show omegaRC 1 = -1 from rfl, vf,vc,sub_eq_add_neg]

end
end ReinasEnergia
