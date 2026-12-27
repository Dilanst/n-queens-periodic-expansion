import ReinasEquilibrio.IntPresupuesto
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {x : Tabla n}

/-- En la cara axial inferior cada peso de la línea es a lo sumo uno. -/
theorem intTope {v : ℝ} {w : Fin n → ℝ}
    (hk : Kkt (-4000) 4000 v (∑ j, w j) n)
    (hw : ∀ j, w j ≤ Real.exp (v+4000)) : (∑ j, w j) ≤ n := by
  by_cases hv : -4000 < v
  · exact hk.1 hv
  · have hh : (∑ j, w j) ≤ ∑ _ : Fin n, (1:ℝ) :=
      sum_le_sum (fun j _ => (hw j).trans (by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith only [hv])))
    simpa using hh

theorem intTopes (hx : Minimo x) :
    (∀ i, (∑ j, p x i j) ≤ n) ∧ (∀ j, (∑ i, p x i j) ≤ n) := by
  constructor
  · intro i
    apply intTope (hx.r i)
    intro j
    apply Real.exp_le_exp.mpr
    unfold z
    linarith only [(hx.caja.2.1 j).2,(hx.caja.2.2.1 (idD i j)).2,(hx.caja.2.2.2 (idA i j)).2]
  · intro j
    apply intTope (hx.c j)
    intro i
    apply Real.exp_le_exp.mpr
    unfold z
    linarith only [(hx.caja.1 i).2,(hx.caja.2.2.1 (idD i j)).2,(hx.caja.2.2.2 (idA i j)).2]

/-- Basta que la otra familia tenga media al menos -3. En tal caso se
excluye la cara superior, pues la propia línea acumularía masa mayor que n. -/
theorem intFuerza (hn : 0 < (n:ℝ)) (hx : Minimo x)
    (hd : -1500*(n:ℝ) ≤ ∑ k, x.d k) (ha : -1500*(n:ℝ) ≤ ∑ k, x.a k)
    {d a : Fin n → Fin (2*n)} (hD : Function.Injective d) (hA : Function.Injective a)
    {v : ℝ} {w b : Fin n → ℝ} (hk : Kkt (-4000) 4000 v (∑ j, w j) n)
    (hm : -3*(n:ℝ) ≤ ∑ j, b j)
    (hw : ∀ j, v + b j + x.d (d j) + x.a (a j) + 1 ≤ w j)
    (ht : (∑ j, w j) ≤ n) : (∑ j, w j) = n := by
  refine le_antisymm ht (hk.2 ?_)
  have hℓ := hd.trans (intLinea (fun k => (hx.caja.2.2.1 k).2) hD)
  have hℓ' := ha.trans (intLinea (fun k => (hx.caja.2.2.2 k).2) hA)
  have hsum := (sum_le_sum (s := univ) (fun j _ => hw j)).trans ht
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  by_contra! h
  linarith only [hℓ,hℓ',hsum,hn,hm,mul_le_mul_of_nonneg_left h hn.le]

theorem intSatura {w : Fin n → ℝ} (ht : ∀ i, w i ≤ n)
    (hs : (n:ℝ)^2 ≤ ∑ i, w i) : ∀ i, w i = n := by
  intro i
  refine (ht i).eq_or_lt.resolve_right ?_
  intro h
  have hh : (∑ j, w j) < ∑ _ : Fin n, (n:ℝ) :=
    sum_lt_sum (fun j _ => ht j) ⟨i,mem_univ i,h⟩
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sq] at hh
  exact (not_lt_of_ge hs) hh

theorem interior : LeyHueco → LeyInterior := by
  intro geo n hn x hx
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h,hD,hA⟩ := intPresupuesto geo hn hx
  obtain ⟨hr,hc⟩ := intTopes hx
  obtain ⟨hd,ha⟩ := intDa hx
  suffices hs : (n:ℝ)^2 ≤ ∑ i, ∑ j, p x i j by
    have ht : (n:ℝ)^2 ≤ ∑ j, ∑ i, p x i j := by rw [sum_comm]; exact hs
    exact ⟨hx.caja,intSatura hr hs,intSatura hc ht,hd,ha⟩
  have hor : -3*(n:ℝ) ≤ (∑ j, x.c j) ∨ -3*(n:ℝ) ≤ ∑ i, x.r i := by
    -- Las dos medias no pueden ser simultáneamente menores.
    by_contra! h'
    linarith only [h,hn0,h'.1,h'.2]
  rcases hor with hcol | hfila
  · have he : ∀ i, ∑ j, p x i j = n := by
      intro i
      apply intFuerza hn0 hx hD hA (intInyD i) (intInyA i) (hx.r i) hcol _ (hr i)
      intro j
      exact Real.add_one_le_exp (z x i j)
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,le_refl]
  · have he : ∀ j, ∑ i, p x i j = n := by
      intro j
      apply intFuerza hn0 hx hD hA (intInyDc j) (intInyAc j) (hx.c j) hfila _ (hc j)
      intro i
      rw [add_comm (x.c j) (x.r i)]
      exact Real.add_one_le_exp (z x i j)
    rw [sum_comm]
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,le_refl]

end
end ReinasEquilibrio

