import ReinasEstabilidad.Base

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- Una etiqueta diagonal figura en a lo sumo n casillas, incluso si está vacía. -/
theorem energiaOblicua (F : Fin n → Fin n → Fin (2*n)) (hF : F = idD ∨ F = idA)
    (v : Fin (2*n) → ℝ) :
    (∑ i, ∑ j, (v (F i j))^2) ≤ (n:ℝ) * ∑ k, (v k)^2 := by
  rw [costeFibras F (fun k => (v k)^2), mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (cardSitio F hF k).trans (Nat.sub_le n _)

/-- El término cruzado en el calibre simétrico da dos veces un cuadrado. -/
theorem energiaEjes (u : Fin n → ℝ) :
    2 * (n:ℝ) * (∑ i, (u i)^2) ≤ ∑ i, ∑ j, (u i + u j)^2 := by
  simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  linarith only [sq_nonneg (∑ i, u i)]

theorem energiaTres (x y z : ℝ) :
    x^2 ≤ 3 * ((x + y + z)^2 + y^2 + z^2) := by
  linarith only [sq_nonneg (x + y + z + y), sq_nonneg (x + y + z + z), sq_nonneg (y-z)]

theorem energiaFamilia {m : ℕ} (v : Fin m → ℝ) :
    (∑ i, |v i|)^2 ≤ (m:ℝ) * ∑ i, (v i)^2 := by
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) (fun i => |v i|)

theorem energiaCuatro (r c d a : ℝ) :
    (r + c + d + a)^2 ≤ 4 * (r^2 + c^2 + d^2 + a^2) := by
  linarith only [sq_nonneg (r-c), sq_nonneg (d-a), sq_nonneg (r+c-(d+a))]

/-- La energía controla ambos ejes gracias a la igualdad de los potenciales. -/
theorem energiaCalibre (t : Tabla n) (hs : t.r = t.c) :
    (n:ℝ) * (∑ i, (t.r i)^2) + (n:ℝ) * (∑ j, (t.c j)^2) ≤ 3 * carga t := by
  calc
    _ ≤ ∑ i, ∑ j, (t.r i + t.c j)^2 := by
      rw [hs]
      linarith only [energiaEjes t.c]
    _ ≤ ∑ i, ∑ j, 3 * ((z t i j)^2 + (t.d (idD i j))^2 + (t.a (idA i j))^2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact energiaTres (t.r i + t.c j) (t.d (idD i j)) (t.a (idA i j))
    _ ≤ 3 * carga t := by
      simp only [← mul_sum, sum_add_distrib]
      unfold carga
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (energiaOblicua idD (.inl rfl) t.d))
          (energiaOblicua idA (.inr rfl) t.a)) (by norm_num)

/-- Se cuentan las 2n etiquetas de cada familia oblicua, sin excepción. -/
theorem energiaNorma (t : Tabla n) (hs : t.r = t.c) :
    (norma t)^2 ≤ 20 * carga t := by
  have hd := energiaFamilia t.d
  have ha := energiaFamilia t.a
  push_cast at hd ha
  have hc := energiaCalibre t hs
  have hz : 0 ≤ ∑ i, ∑ j, (z t i j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold norma
  refine (energiaCuatro _ _ _ _).trans ?_
  unfold carga at hc ⊢
  linarith only [energiaFamilia t.r, energiaFamilia t.c, hd, ha, hc, hz]

theorem energia : LeyL1 := by
  intro n t ε _ hε hs hc
  have h : 0 ≤ (n:ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  rcases le_or_gt (norma t) 0 with ht | ht
  · exact ht.trans (by positivity)
  have hu : norma t ≤ 20 * (n:ℝ) * ε := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [energiaNorma t hs, hc]
  linarith only [hu, h]

end
end ReinasEstabilidad
