import ReinasMalla.MallaR8Meta
import ReinasOperador.Pares
import ReinasOperador.Medida
import ReinasOperador.HilbertIntegral
import ReinasGanancia.Avance

/-! # Las dos reducciones analíticas pequeñas. Demostradas.

`potencias`: de la ganancia de un orden y del paso de débil a fuerte, a las potencias del operador como curvas
globales C^S en cada tramo. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 MeasureTheory
noncomputable section
open scoped Classical

variable {P : Perfil}

theorem domZ {i : Fin 6} {s : ℝ} (h1 : (iniZ i:ℝ) ≤ s) (h2 : s ≤ finZ i) : Dom i s := by
  unfold Dom
  fin_cases i <;> simp [iniZ,finZ] at h1 h2 ⊢ <;> exact ⟨h1,h2⟩

/-- Con un representante acotado, la imagen es lipschitziana en cada hoja. -/
theorem imagenLip (hp : Fisico P) {M C : ℝ} (hM : ControlH P M) {f : Linea → ℝ} {v : Espacio}
    (hf : Representa f v) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (i : Fin 6) {s t : ℝ}
    (hs : Dom i s) (ht : Dom i t) :
    |imagen P v (i,t) - imagen P v (i,s)| ≤ 390*M*|t-s| * C := by
  haveI : IsFiniteMeasure tab := finita
  obtain ⟨h1,e1⟩ := parL2 hp (i,t) f v hf
  obtain ⟨h2,e2⟩ := parL2 hp (i,s) f v hf
  have hi := (integrableL2 hp (i,t)).sub (integrableL2 hp (i,s))
  unfold imagen
  rw [e1,e2,← integral_sub h1 h2]
  calc _ ≤ ∫ y, |Hfis P y (i,t) - Hfis P y (i,s)| * C ∂tab := by
        refine (abs_integral_le_integral_abs).trans
          (integral_mono (h1.sub h2).abs (hi.abs.mul_const C) fun y => ?_)
        change |Hfis P y (i,t) * f y - Hfis P y (i,s) * f y| ≤ _
        rw [← sub_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
    _ = (∫ y, |Hfis P y (i,t) - Hfis P y (i,s)| ∂tab) * C := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (saltoIntegralCon saltoH tab (integrableL2 hp) hM masaTab.2 i s t hs ht) hC

theorem potenciaSuma (hp : Fisico P) (q : ℕ) (v : Espacio) :
    ((operador hp)^(q+1)) v = operador hp (((operador hp)^q) v) := by rw [pow_succ']; rfl

theorem representaPotencia (hp : Fisico P) (q : ℕ) (v : Espacio) :
    Representa (imagen P (((operador hp)^q) v)) (((operador hp)^(q+1)) v) := by
  rw [potenciaSuma,(coincide hp).1]
  exact accionL2 hp _

/-- La imagen de la potencia q + 1 tiene q órdenes en la malla 1/12^q. -/
theorem campoPotencia (hG : LeyGana) (hp : Fisico P) (v : Espacio) (q : ℕ) :
    ∀ i, Campo (12^q) q (iniZ i) (finZ i) fun s => imagen P (((operador hp)^(q+1)) v) (i,s) := by
  induction q with
  | zero =>
    intro i a b ha hab hb _
    obtain ⟨M,hM⟩ := controlH hp
    have hb0 (w : Espacio) (x : Linea) : |imagen P w x| ≤ 6*M*‖w‖ + 1 := by
      have h := cotaPuntual hp hM w x
      have hq : (0:ℝ) ≤ 6*M*‖w‖ := by have := hM.1; positivity
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith [sq_nonneg (M*‖w‖)]
    have hc : (0:ℝ) ≤ 6*M*‖((operador hp)^0) v‖ + 1 := by have := hM.1; positivity
    have hd : (0:ℝ) ≤ 6*M*‖((operador hp)^(0+1)) v‖ + 1 := by have := hM.1; positivity
    have he : (0:ℝ) ≤ 390*M*(6*M*‖((operador hp)^0) v‖ + 1) := by have := hM.1; positivity
    refine ⟨(6*M*‖((operador hp)^(0+1)) v‖+1) + 390*M*(6*M*‖((operador hp)^0) v‖+1),add_nonneg hd he,
      fun x _ => (hb0 _ _).trans (le_add_of_nonneg_right he),fun x hx y hy => ?_⟩
    have h := imagenLip hp hM (representaPotencia hp 0 v) hc (hb0 _) i
      (domZ (ha.trans hx.1) (hx.2.trans hb)) (domZ (ha.trans hy.1) (hy.2.trans hb))
    refine h.trans ?_
    calc _ = 390*M*(6*M*‖((operador hp)^0) v‖+1)*|y-x| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd) (abs_nonneg _)
  | succ q ih => exact hG hp q _ _ (representaPotencia hp (q+1) v) ih

theorem adjuntaPotencia (hp : Fisico P) (q : ℕ) (u v : Espacio) :
    innerₗ Espacio (((operador hp)^q) u) v = innerₗ Espacio u (((operador hp)^q) v) := by
  induction q generalizing u v with
  | zero => rfl
  | succ q ih =>
    have h (a b : Espacio) : innerₗ Espacio (operador hp a) b = innerₗ Espacio a (operador hp b) := by
      rw [(coincide hp).1,(coincide hp).1]; exact adjunto hp a b
    rw [potenciaSuma,h,ih,← ContinuousLinearMap.mul_apply,← pow_succ]

theorem limpioTramo (m : ℕ) (hm : 0 < m) (k : ℤ) : Limpio m ((k:ℝ)/m) (((k:ℝ)+1)/m) := by
  intro z
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hm',mul_div_cancel₀ _ hm']
  rcases le_or_lt z k with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

theorem potencias : ReduccionPotencias := by
  intro hD hG P hp S i k h1 h2
  have hm : (0:ℝ) < ((12^S:ℕ):ℝ) := by positivity
  have h1' : (iniZ i:ℝ) ≤ (k:ℝ)/((12^S:ℕ):ℝ) := by rw [le_div_iff₀ hm]; exact_mod_cast h1
  have h2' : ((k:ℝ)+1)/((12^S:ℕ):ℝ) ≤ finZ i := by rw [div_le_iff₀ hm]; exact_mod_cast h2
  have hab : (k:ℝ)/((12^S:ℕ):ℝ) < ((k:ℝ)+1)/((12^S:ℕ):ℝ) := div_lt_div_of_pos_right (by linarith) hm
  obtain ⟨g,hg,he⟩ := hD (f := fun s => ((operador hp)^(S+1)) (columnas P (i,s))) hab fun u => by
    have h := campoPotencia hG hp u S i _ _ h1' hab.le h2' (limpioTramo (12^S) (by positivity) k)
    simp only [adjuntaPotencia]
    exact h
  refine ⟨g,hg,fun s a b => he s ⟨?_,?_⟩⟩
  · rw [div_le_iff₀ hm]; push_cast; linarith
  · rw [le_div_iff₀ hm]; push_cast; linarith

end
end ReinasMalla
#print axioms ReinasMalla.potencias
