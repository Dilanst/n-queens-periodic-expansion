import ReinasTasas.Base

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- El permiso de no abrir paquetes es útil sólo DESPUÉS de probar O(n⁻⁴).
Se mantiene todo el error en η. -/
theorem sinPaquetes {n J : ℕ} {f η x : ℝ} (h : |x-1| ≤ η) :
    RecorteHasta n J f 0 η x := by
  refine ⟨0,0,max 1 ((n:ℝ)^f),fun _ => 0,le_rfl,le_rfl,le_max_right _ _,?_,?_,?_⟩
  · simpa using (le_max_left (1:ℝ) ((n:ℝ)^f))
  · refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ h => by omega,?_,fun _ h => by omega⟩
    intro i _
    rw [sum_range_zero]
    unfold mayorante
    positivity
  · simpa using h.trans (le_abs_self _)

theorem aRecorte {J : ℕ} {fuera : ℝ}
    (h : FilaCuarta J) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (Lc : ℝ) (η : ℕ → ℝ), 0 ≤ Lc ∧ ErrorO 4 η ∧
      PasoFisico Λlazos J m b ρ fuera Lc η := by
  obtain ⟨r,hr,h⟩ := h b hb hb1
  refine ⟨r,hr,fun ρ hρ hρ' => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ hρ'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨C,hC,N,hN⟩ := ha m hm
  refine ⟨0,fun n => C/(n:ℝ)^4,le_rfl,⟨C,0,hC,?_⟩,N,?_⟩
  · intro n _ _
    exact le_of_eq (abs_of_nonneg (by positivity))
  intro n hn hn0 π t ht htb z hz hs hd
  exact sinPaquetes (hN n hn hn0 π t ht htb z hz hs hd)

theorem expLineal {y B : ℝ} (h : |y| ≤ B) :
    |Real.exp y - 1| ≤ Real.exp B * |y| := by
  have he : 1 ≤ Real.exp B := Real.one_le_exp (le_trans (abs_nonneg _) h)
  obtain ⟨hl,hu⟩ := ReinasPaso.tangentes y
  apply abs_le.mpr
  constructor
  · linarith only [hl,neg_le_abs y,le_mul_of_one_le_left (abs_nonneg y) he]
  · exact hu.trans (mul_le_mul_of_nonneg_left (le_abs_self y) (Real.exp_pos _).le |>.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans (le_abs_self y) h)) (abs_nonneg y)))

theorem deRecorte {J : ℕ} {lam cara fuera σ : ℝ}
    (hf : LeyPasoFis Λlazos lam cara fuera σ)
    (hj : Suficiente 2 J lam cara fuera σ) : FilaCuarta J := by
  intro b hb hb1
  obtain ⟨r,hr,h⟩ := hf J hj b hb hb1
  refine ⟨r,hr,fun ρ hρ hρ' => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ hρ'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨Lc,η,hL,hη,N,hN⟩ := ha m hm
  obtain ⟨D,N',hD,hN'⟩ := recorteCuatro hj hL hη
  refine ⟨Real.exp D * D,by positivity,max N N',?_⟩
  intro n hn h0 π t ht htb z hz hs hd
  obtain ⟨hx,hx'⟩ := hN' n (by omega) h0 (fila J m b ρ π t ht z)
    (hN n (by omega) h0 π t ht htb z hz hs hd)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h0
  have he := expLineal (hx'.trans (div_le_self hD (one_le_pow₀ hn1)))
  rw [Real.exp_log hx] at he
  rw [mul_div_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hx' (Real.exp_pos D).le)

/-- La última componente del coste es exactamente n⁻³, independientemente de las tasas. -/
theorem pisoCoste {n J : ℕ} (hn : 0 < n) (lam cara σ d : ℝ) :
    1/(n:ℝ)^3 ≤ costeLlegada 2 J n lam cara σ d := by
  have h : (0:ℝ) < n := by positivity
  have he : (n:ℝ)^2 * (n:ℝ)^(-(((2:ℕ):ℝ)+3)) = 1/(n:ℝ)^3 := by
    rw [show (((2:ℕ):ℝ)+3) = ((5:ℕ):ℝ) by norm_num,Real.rpow_neg h.le,Real.rpow_natCast]
    field_simp
    ring
  unfold costeLlegada
  rw [he]
  exact le_add_of_nonneg_left (by positivity)

/-- Comparación de ventanas, en ambas direcciones y sin dividir por la masa. -/
theorem ampliar {p q δ ε X : ℝ}
    (h : Real.exp (p-δ) ≤ X ∧ X ≤ Real.exp (p+δ)) (he : |p-q| + δ ≤ ε) :
    Real.exp (q-ε) ≤ X ∧ X ≤ Real.exp (q+ε) := by
  exact ⟨(Real.exp_le_exp.mpr (by linarith only [he,neg_le_abs (p-q)] : q-ε ≤ p-δ)).trans h.1,
    h.2.trans (Real.exp_le_exp.mpr (by linarith only [he,le_abs_self (p-q)]))⟩

theorem deCoste {J : ℕ} {lam cara fuera σ : ℝ}
    (hf : LeyLlegadaFis Λlazos lam cara fuera σ)
    (hj : Suficiente 2 J lam cara fuera σ) : LlegaTres J := by
  intro M hM
  obtain ⟨a,ha,h⟩ := hf M hM
  refine ⟨a,ha,fun α hα hα' b hb hb' => ?_⟩
  obtain ⟨r,hr,h'⟩ := h α hα hα' J hj b hb hb'
  refine ⟨r,hr,fun ρ hρ hρ' hsmall => ?_⟩
  obtain ⟨a',ha'⟩ := h' ρ hρ hρ' hsmall
  refine ⟨a',fun m hm => ?_⟩
  obtain ⟨C,d,hC,hd,N,hN⟩ := ha' m hm
  obtain ⟨L,N',hL,hN'⟩ := cotaCosteLlegada hj hd
  refine ⟨C*L,mul_nonneg hC (zero_le_one.trans hL),max N N',?_⟩
  intro n hn h0 π z hz hρz hco hba
  refine ampliar (hN n (by omega) h0 π z hz hρz hco hba) ?_
  rw [sub_self,abs_zero,zero_add]
  dsimp only
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hN' n (by omega) h0) hC

/-- La perturbación común de todos los hijos no paga un factor por columna. -/
theorem perturba {ι : Type} (S : Finset ι) (x y : ι → ℝ) {a d : ℝ}
    (_ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : |(∑ i ∈ S, Real.exp (x i)) - 1| ≤ a)
    (hxy : ∀ i ∈ S, |y i - x i| ≤ d) :
    |(∑ i ∈ S, Real.exp (y i)) - 1| ≤ Real.exp d * d * (1+a) + a := by
  rw [←sub_add_sub_cancel (∑ i ∈ S, Real.exp (y i)) (∑ i ∈ S, Real.exp (x i)) 1]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hx
  have hu : (∑ i ∈ S, Real.exp (x i)) ≤ 1+a := by linarith [(abs_le.mp hx).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hi' := hxy i hi
  have he := (expLineal hi').trans (mul_le_mul_of_nonneg_left hi' (Real.exp_pos d).le)
  rw [show Real.exp (y i) - Real.exp (x i) = (Real.exp (y i - x i) - 1)*Real.exp (x i)
      by rw [sub_mul,← Real.exp_add,sub_add_cancel,one_mul], abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

end
end ReinasTasas
