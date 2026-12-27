import ReinasEmpareja.Bosque
import ReinasEmpareja.Vecinos
import ReinasEmpareja.Local

namespace ReinasEmpareja.Polimeros
open Finset ReinasInserta ReinasExtraccion
open Local (Sitio Cotas)
open ReinasDiscos.Ancla (Clase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s : ℕ} {C K α ρ : ℝ} {A U : Finset (Sitio s)}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ}

/-- La actividad de referencia conserva el producto independiente sólo aquí.
El retorno a las probabilidades exactas se trata aparte. -/
def peso (D : Sitio s → Sitio s → Prop) (M : Fin s → Fin s → ℝ) (B : ℝ)
    (T : Finset (Sitio s)) : ℝ :=
  (2 * Real.exp B)^T.card * |diferenciaActiva (Oblicuas.legal D) T| *
  ∏ j ∈ T, M j.1 j.2

def escala (C B : ℝ) := 4*Real.exp B*C

theorem mayorante (D : Sitio s → Sitio s → Prop) (B : ℝ)
    (h : Clase M C ρ) (T : Finset (Sitio s)) :
    0 ≤ peso D M B T ∧ peso D M B T ≤ (escala C B/s)^T.card := by
  have h₁ : 0 ≤ ∏ j ∈ T, M j.1 j.2 := prod_nonneg fun j _ => (h.entrada _ _).1
  have h₂ : (∏ j ∈ T, M j.1 j.2) ≤ (C/s)^T.card := by
    simpa only [prod_const] using (prod_le_prod (s:=T) (f:=fun j => M j.1 j.2)
      (g:=fun _ => C/s) (fun _ _ => (h.entrada _ _).1) (fun _ _ => Prescribe.entrada h _ _))
  unfold peso
  refine ⟨by positivity,?_⟩
  have hc := h.uno
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Oblicuas.cota D T) (by positivity))
    h₂ h₁ (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow]
  apply le_of_eq
  congr 1
  unfold escala
  ring

theorem porRaiz (h : Cotas A D M P C K α) (hc : Clase M C ρ)
    {B : ℝ} (he : Real.exp (4*α*escala C B) ≤ 2) {j : Sitio s} (hj : j ∈ A) :
    (∑ U ∈ (Bosque.piezas D A).filter (fun U => j ∈ U), peso D M B U) ≤
      8*α*(escala C B)^2/s := by
  have hp := Prescribe.tam hc
  have hv : 0 ≤ C := zero_le_one.trans hc.uno
  let t := escala C B
  have ht : 0 ≤ t := by unfold t escala; positivity
  have hb (a : Sitio s) (ha : a ∈ A) :
      Real.exp (((Oblicuas.toca D a A).card:ℝ)*(2*(t/s))) ≤ 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans he
    refine (mul_le_mul_of_nonneg_right (h.grado a ha) (by positivity : 0 ≤ 2*(t/s))).trans ?_
    change 2*α*s*(2*(t/s)) ≤ 4*α*t
    apply le_of_eq
    field_simp <;> ring
  refine le_trans ?_ ((Bosque.raiz (by positivity : 0 ≤ t/s) hb hj).trans ?_)
  · have hmaj : (∑ U ∈ (Bosque.piezas D A).filter (fun U => j ∈ U), peso D M B U) ≤
        ∑ U ∈ (Bosque.piezas D A).filter (fun U => j ∈ U), (t/s)^U.card :=
      sum_le_sum (fun U _ => (mayorante D B hc U).2)
    refine hmaj.trans ?_
    apply le_of_eq
    refine sum_congr ?_ (fun _ _ => rfl)
    ext U
    simp only [mem_filter]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.grado j hj)
    (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)).trans ?_
  change 4*(2*α*s)*(t/s)^2 ≤ 8*α*t^2/s
  apply le_of_eq
  field_simp <;> ring

theorem incompatibles (h : Cotas A D M P C K α) (hc : Clase M C ρ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) {B : ℝ} (he : Real.exp (4*α*escala C B) ≤ 2)
    (hu : U ⊆ A) :
    (∑ T ∈ Bosque.piezas D A with ∃ j ∈ Vecinos.vecinos D A U, j ∈ T, peso D M B T) ≤
      32*α*(escala C B)^2*U.card := by
  have hp := Prescribe.tam hc
  have hx : 0 ≤ 8*α*(escala C B)^2/s := by positivity
  refine (Vecinos.precio ha' h.grado hu hx
    (Γ:=Bosque.piezas D A) (w:=peso D M B)
    (fun T _ => (mayorante D B hc T).1) (fun _ hj => porRaiz h hc he hj)).trans ?_
  apply le_of_eq
  field_simp <;> ring

theorem total (h : Cotas A D M P C K α) (hc : Clase M C ρ)
    (ha : 0 ≤ α) {B : ℝ} (he : Real.exp (4*α*escala C B) ≤ 2) :
    (∑ T ∈ Bosque.piezas D A, peso D M B T) ≤ 8*α*(escala C B)^2*s := by
  have hp := Prescribe.tam hc
  calc
    _ ≤ ∑ T ∈ Bosque.piezas D A, ∑ j ∈ A, if j ∈ T then peso D M B T else 0 := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht,hsize,_⟩ := mem_filter.mp hT
      obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < T.card)
      have hz := (mayorante D B hc T).1
      simpa only [if_pos hj] using single_le_sum
        (f:=fun a => if a ∈ T then peso D M B T else 0)
        (fun a _ => by dsimp only;split <;> simp [hz]) (mem_powerset.mp ht hj)
    _ ≤ ∑ _j ∈ A, 8*α*(escala C B)^2/s := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => by rw [← sum_filter]; exact porRaiz h hc he hj
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right
        (show (A.card:ℝ) ≤ (s:ℝ)^2 by exact_mod_cast h.tam)
        (by positivity : 0 ≤ 8*α*(escala C B)^2/s)).trans ?_
      apply le_of_eq
      field_simp <;> ring

end
end ReinasEmpareja.Polimeros
