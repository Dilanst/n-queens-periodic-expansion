import ReinasNewton.ProductoMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section
set_option maxHeartbeats 900000

/-- Todos los iterados quedan a distancia de orden n⁻² del inicial, porque
cada pulso está dominado por el de índice cero. -/
theorem controlIterados {F : ReinasTaylor.Perfil} (hf : Fisico F) (hg : Normal F) :
    ∃ (N : ℕ) (D B : ℝ), 0 ≤ D ∧ 0 ≤ B ∧
      ∀ n ≥ N, 0 < n → ∀ Y, Trayecto F n Y → ∀ k,
      (∀ i, |Y k i - Y 0 i| ≤ D/(n:ℝ)^2) ∧ ∀ i j, |aprox Y k i j| ≤ B := by
  obtain ⟨A,C,N,hA,hC,hN,h⟩ := pulsoUnico hf hg
  obtain ⟨M,hM⟩ := exists_nat_gt (C*A)
  refine ⟨max N M,2*A,alto*Real.exp 1,by positivity,
    mul_nonneg altoPos.le (Real.exp_pos _).le,?_⟩
  intro n hn hp Y hy
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨x,⟨hx,he⟩,_⟩ := unaTabla n (hN.trans hn₁)
  have ha := h n hn₁ Y hy x hx he
  have h0 : (0:ℝ) < n := by exact_mod_cast hp
  have h1 : C*A/(n:ℝ) ≤ 1 := (div_le_one h0).mpr (hM.le.trans (by exact_mod_cast hn₂))
  have cerca (k : ℕ) (i : Indice n) : |Y k i - levanta x i| ≤ A/(n:ℝ)^2 := by
    refine ((ha k).2.1 i).trans ?_
    calc
      pulso A C n k ≤ (C*A/(n:ℝ))^1/(C*(n:ℝ)) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) h1 (Nat.one_le_pow k 2 (by decide)))
          (by positivity)
      _ = _ := by rw [pow_one]; field_simp; ring
  intro k
  constructor
  · intro i
    have hi := cerca 0 i
    rw [abs_sub_comm] at hi
    exact (abs_sub_le _ (levanta x i) _).trans
      ((add_le_add (cerca k i) hi).trans_eq (by ring))
  · intro i j
    let u : Indice n := .inl (i,j)
    have hstep := ((ha k).2.1 u).trans ((ha k).1.trans
      (pow_le_one₀ (by norm_num) (by norm_num)))
    change |Real.exp (Y k u)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    have htop : Y k u ≤ levanta x u + 1 := by linarith only [(abs_le.mp hstep).2]
    refine (Real.exp_le_exp.mpr htop).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (bandaLevanta hx u).2 (Real.exp_pos _).le

variable {ι : ℕ → Type} {β : Type}

/-- La identidad también comprende las lecturas repetidas y el producto vacío. -/
theorem productoPorIncremento (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (n : ℕ) (i : ι n) :
    productoRed s e Y K n i =
    productoRed s e Y 0 n i * Real.exp (incrementoRed s e Y K n i) := by
  let f (k : ℕ) (b : β) := Y n k (.inl (e n i b))
  change (∏ b ∈ s, Real.exp (f (K n) b)) =
    (∏ b ∈ s, Real.exp (f 0 b)) * Real.exp (∑ b ∈ s, (f (K n) b - f 0 b))
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add,sum_sub_distrib,add_sub_cancel]

theorem productoLocal : LeyProductoLocal := by
  intro F hf hg β s
  obtain ⟨N,D,B,hD,hB,h⟩ := controlIterados hf hg
  let R := (s.card:ℝ)*D
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt R
  refine ⟨max N M,R,B^s.card,hR,by positivity,?_⟩
  intro r
  let T := ((r+1).succ:ℝ) / (((r+1).factorial:ℝ)*((r+1:ℕ):ℝ))
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨B^s.card*(R^(r+1)*T),by positivity,?_⟩
  intro ι e Y K n hn hp hy i
  have ha := h n (le_of_max_le_left hn) hp (Y n) hy
  have hb (J : ℕ → ℕ) : |productoRed s e Y J n i| ≤ B^s.card :=
    prodCota s _ hB (fun b _ => (ha (J n)).2 (e n i b).1 (e n i b).2)
  have hd : |incrementoRed s e Y K n i| ≤ R/(n:ℝ)^2 := by
    unfold incrementoRed
    refine (abs_sum_le_sum_abs _ _).trans (le_trans
      (sum_le_sum (fun b _ => (ha (K n)).1 (.inl (e n i b)))) ?_)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  refine ⟨hd,hb K,?_⟩
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hsmall : R/(n:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (hM.le.trans ((show (M:ℝ) ≤ n by exact_mod_cast le_of_max_le_right hn).trans
      (by nlinarith only [h1])))
  let x := incrementoRed s e Y K n i
  have htail : |Real.exp x - taylorExp r x| ≤ |x|^(r+1)*T :=
    Real.exp_bound (hd.trans hsmall) (Nat.succ_pos r)
  rw [productoPorIncremento,productoTaylor,← mul_sub,abs_mul]
  refine (mul_le_mul (hb 0) (htail.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg x) hd (r+1)) hT)) (abs_nonneg _) (by positivity)).trans ?_
  rw [div_pow,← pow_mul,div_mul_eq_mul_div,← mul_div_assoc]

end
end ReinasNewton
