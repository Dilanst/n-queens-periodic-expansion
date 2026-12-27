import ReinasEquilibrio.EnergiaPaso
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- Cada contacto se suma sólo una vez aun en las oblicuas extremas. -/
theorem porFibra (x : Tabla n) (f : Sitios n → Ob n) (w : Ob n → ℝ) :
    ∑ t, troca x t * w (f t) =
      ∑ k, (∑ t ∈ parte f k, troca x t) * w k := by
  simp only [parte,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=univ (α:=Ob n))]
  simp

theorem pagoUno {F : Eti n} {f : Sitios n → Ob n} (hf : Desplaza F f)
    {x : Tabla n} (hx : Exacta x) (hn : 0 < n) (v : Fin (2*n) → ℝ)
    (hc : ∀ k, v k ∈ Set.Icc (-9000:ℝ) 0)
    (hv : ∀ k, fibra x F k + (n:ℝ)*Real.exp (v k) = n) (k : Ob n) :
    (∑ t ∈ parte f k, troca x t) * salto v k + (n:ℝ)*bajo*(salto v k)^2 ≤
      2*alto*|salto v k| := by
  have h1 := saltoFibra hf hx hn v hv k
  have b (m) : v m ∈ Set.Icc (-26000:ℝ) 26000 := by
    constructor <;> linarith only [(hc m).1,(hc m).2]
  obtain ⟨c,lo,_,he⟩ := teoremaSecante (b (antes k)) (b (despues k))
  rw [he] at h1
  have hh := mul_le_mul_of_nonneg_right h1 (abs_nonneg (salto v k))
  rw [← abs_mul] at hh
  apply le_trans _ ((le_abs_self _).trans hh)
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) n)) (sq_nonneg (salto v k))
  unfold salto at *
  linarith only [hc']

theorem pago {F : Eti n} {f : Sitios n → Ob n} (hf : Desplaza F f)
    {x : Tabla n} (hx : Exacta x) (hn : 0 < n) (v : Fin (2*n) → ℝ)
    (hc : ∀ k, v k ∈ Set.Icc (-9000:ℝ) 0)
    (hv : ∀ k, fibra x F k + (n:ℝ)*Real.exp (v k) = n) :
    (∑ t, troca x t * salto v (f t)) + (n:ℝ)*bajo*cu v ≤ 2*alto*vt v := by
  rw [porFibra,cu,vt,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun k _ => pagoUno hf hx hn v hc hv k

theorem disipa {x : Tabla n} (hx : Exacta x) (hn : 0 < n) :
    (n:ℝ)*bajo*(cu x.d+cu x.a) ≤ 2*alto*(vt x.d+vt x.a) := by
  have hp := monotonia hx
  simp only [mul_add,sum_add_distrib,fijoColumna hx,zero_add] at hp
  have hd := pago mueveD hx hn x.d hx.caja.2.2.1 hx.d
  have ha := pago mueveA hx hn x.a hx.caja.2.2.2 hx.a
  linarith only [hp,hd,ha]

theorem joven (v : Fin (2*n) → ℝ) (t : ℝ) :
    2*t*(n:ℝ)*vt v ≤ (n:ℝ)^2*cu v + 2*(n:ℝ)*t^2 := by
  have h : 2*t*(n:ℝ)*vt v ≤ (n:ℝ)^2*cu v + ∑ _ : Ob n, t^2 := by
    rw [vt,cu,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := sq_nonneg ((n:ℝ)*|salto v i|-t)
    nlinarith only [h,show ((n:ℝ)*|salto v i|)^2 = (n:ℝ)^2*(salto v i)^2 by
      rw [mul_pow,sq_abs]]
  refine h.trans (add_le_add (le_refl _) ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [Ob,card_univ,Fintype.card_fin]
  exact_mod_cast Nat.sub_le (2*n) 1

theorem total : LeyTotal := by
  intro n hn x hx
  have hn' : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn'
  let t := 2*alto/bajo
  have h := bajoPos
  have a := altoPos
  have ht : 0 < t := by unfold t; positivity
  have h1 : (n:ℝ)*(cu x.d+cu x.a) ≤ t*(vt x.d+vt x.a) := by
    unfold t
    rw [div_mul_eq_mul_div, le_div_iff₀ h]
    linarith only [disipa hx hn']
  have h2 : vt x.d+vt x.a ≤ 4*t := by
    apply le_of_mul_le_mul_left _ (mul_pos pn ht)
    linarith only [mul_le_mul_of_nonneg_left h1 pn.le,joven x.d t,joven x.a t]
  have he : 4*t = reserva := by unfold reserva t;ring
  exact h2.trans he.le
end
end ReinasEquilibrio
