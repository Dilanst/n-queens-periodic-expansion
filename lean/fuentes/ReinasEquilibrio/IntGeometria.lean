import ReinasEquilibrio.Traslado
import ReinasEquilibrio.Secante
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {x : Tabla n} {F : Eti n} {f g : Sitios n → Ob n}

/-- Un par de diagonales fija una única casilla del solapamiento. -/
theorem intCruce (s t : Sitios n) (hd : bajaD s = bajaD t) (ha : bajaA s = bajaA t) :
    s = t := by
  have eq := congrArg Fin.val hd
  have eq' := congrArg Fin.val ha
  simp only [bajaD,bajaA] at eq eq'
  apply Prod.ext <;> exact Fin.ext (by omega)

theorem intValor {k : Ob n} {t : Sitios n} (h : t ∈ parte f k) : f t = k :=
  (mem_filter.mp h).2

theorem intCard (hf : Desplaza F f) (k : Ob n) : (parte f k).card ≤ n := by
  have hi : Set.InjOn (fun t : Sitios n => t.1) ↑(parte f k) := by
    rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
    change i = i' at e
    subst i'
    have he := (intValor h).trans (intValor h').symm
    have hh := (hf.iz (i,j)).trans ((congrArg antes he).trans (hf.iz (i,j')).symm)
    have hj : j = j' := hf.inj (antes i) hh
    simp only [hj]
  have hc := card_image_of_injOn hi
  rw [← hc]
  exact le_trans (card_le_univ _) (by simp)

theorem intEnLinea (h : ∀ s t, f s = f t → g s = g t → s = t)
    (k : Ob n) (v : Fin (2*n) → ℝ) :
    (∑ t ∈ parte f k, |salto v (g t)|) ≤ vt v := by
  have hi : Set.InjOn g ↑(parte f k) := by
    intro s hs t ht
    exact h s t ((intValor hs).trans (intValor ht).symm)
  have hh : (∑ l ∈ (parte f k).image g, |salto v l|) ≤ vt v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [sum_image hi] at hh
  exact hh

theorem intEnFila (hn : 0 < n) (hf : Desplaza F f)
    {C : ℝ} (hC : 0 ≤ C) {v : Fin n → ℝ} (hv : Saltos v (C/n)) (k : Ob n) :
    (∑ t ∈ parte f k, |salto v t.1|) ≤ C := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (∑ t ∈ parte f k, |salto v t.1|) ≤ ∑ _ ∈ parte f k, C/(n:ℝ) :=
    sum_le_sum (fun t _ => hv (antes t.1) (despues t.1) rfl)
  rw [sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  have hh' : ((parte f k).card:ℝ) ≤ n := by exact_mod_cast intCard hf k
  exact le_trans (mul_le_mul_of_nonneg_right hh' (by positivity))
    (by rw [mul_div_cancel₀ _ hpos.ne'])

theorem intFuga (hn : 0 < n) (hf : Desplaza F f)
    (h : ∀ s t, f s = f t → g s = g t → s = t)
    {C : ℝ} (hC : 0 ≤ C) {v : Fin n → ℝ} (hv : Saltos v (C/n))
    {w : Fin (2*n) → ℝ} (hw : vt w ≤ reserva) (k : Ob n)
    {b : Sitios n → ℝ} (hb : ∀ t, 0 ≤ b t ∧ b t ≤ alto) (ha : 0 ≤ alto) :
    |∑ t ∈ parte f k, b t * (salto v t.1 + salto w (g t))| ≤ alto*(C+reserva) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ parte f k, alto * (|salto v t.1| + |salto w (g t)|) := by
      refine sum_le_sum (fun t _ => ?_)
      rw [abs_mul, abs_of_nonneg (hb t).1]
      exact mul_le_mul (hb t).2 (abs_add_le _ _) (abs_nonneg _) ha
    _ ≤ alto*(C+reserva) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (intEnFila hn hf hC hv k) ((intEnLinea h k w).trans hw)) ha

theorem intSalto {m : ℕ} {v : Fin m → ℝ} {C : ℝ}
    (h : ∀ i, |salto v i| ≤ C) : Saltos v C := by
  intro i j hij
  let t : Fin (m-1) := ⟨i.val,by omega⟩
  have h₀ : antes t = i := rfl
  have h₁ : despues t = j := Fin.ext hij
  simpa only [salto,h₀,h₁] using h t

/-- Todo lo que lleva la diferencia de la propia familia conserva signo.
La vacante aporta por sí sola el piso n·bajo en cada diagonal. -/
theorem intObSalto (hn : 0 < n) (hx : Exacta x) (hf : Desplaza F f)
    (h : ∀ s t, f s = f t → g s = g t → s = t)
    {C : ℝ} (hC : 0 ≤ C) (hr : Saltos x.r (C/n))
    {v w : Fin (2*n) → ℝ} (hw : vt w ≤ reserva)
    (hv : ∀ k, fibra x F k + (n:ℝ)*Real.exp (v k) = n)
    (hbox : ∀ k, v k ∈ Set.Icc (-9000:ℝ) 0)
    {b : Sitios n → ℝ} (hb : ∀ t, 0 ≤ b t ∧ b t ≤ alto)
    (ht : ∀ t, troca x t = b t*(salto x.r t.1 + salto v (f t) + salto w (g t))) :
    Saltos v (((2*alto + alto*(C+reserva))/bajo)/n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc (k) : v k ∈ Set.Icc (-26000:ℝ) 26000 := by
    obtain ⟨h₀,h₁⟩ := hbox k
    constructor <;> linarith
  apply intSalto
  intro k
  obtain ⟨a,ha,_,he⟩ := teoremaSecante (hc (antes k)) (hc (despues k))
  change _ = a * salto v k at he
  let B := (∑ t ∈ parte f k, b t) + (n:ℝ)*a
  have hl : (n:ℝ)*bajo ≤ B := by
    apply (mul_le_mul_of_nonneg_left ha hn'.le).trans
    exact le_add_of_nonneg_left (sum_nonneg (fun t _ => (hb t).1))
  have hB : 0 ≤ B := (mul_nonneg hn'.le bajoPos.le).trans hl
  let E := ∑ t ∈ parte f k, b t * (salto x.r t.1 + salto w (g t))
  have e₀ : (∑ t ∈ parte f k, troca x t) =
      (∑ t ∈ parte f k, b t)*salto v k + E := by
    unfold E
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl (fun t hm => ?_)
    rw [ht,intValor hm]
    ring
  have e₁ : |B * salto v k + E| ≤ 2*alto := by
    have h' := saltoFibra hf hx hn v hv k
    rw [e₀,he] at h'
    unfold B
    rw [add_mul, mul_assoc (n:ℝ),add_right_comm]
    exact h'
  have e₂ : |E| ≤ alto*(C+reserva) := intFuga hn hf h hC hr hw k hb altoPos.le
  have hh : (n:ℝ)*bajo*|salto v k| ≤ 2*alto + alto*(C+reserva) := calc
    _ ≤ B*|salto v k| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ = |(B*salto v k + E) - E| := by rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hB]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add e₁ e₂)
  rw [le_div_iff₀ hn',le_div_iff₀ bajoPos]
  linarith only [hh]

end
end ReinasEquilibrio

