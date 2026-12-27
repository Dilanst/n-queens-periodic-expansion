import ReinasMarca

/-! Caminos abiertos de k sitios cuadráticos. El par de bocas de índice
cero representa los dos terminales distinguibles. No hay paso interno
por cero ni se hace hipótesis de que los extremos sean de sitios distintos. -/
namespace ReinasUnica
noncomputable section
open Finset ReinasMarca
open scoped Classical
set_option maxHeartbeats 540000

def inicio (k : ℕ) : PuertoDoble k := (0,false)
def terminal (k : ℕ) : PuertoDoble k := (0,true)

theorem dosExtremos (k : ℕ) : inicio k ≠ terminal k := by
  simp [inicio,terminal]

def accesible {k : ℕ} (M : PuertoDoble k → PuertoDoble k) : Prop :=
  ∀ A : PuertoDoble k → Prop, A (inicio k) →
    (∀ x, x.1 ≠ 0 → A x → A (opuesto x)) →
    (∀ x, A x → A (M x)) → ∀ x, A x

abbrev Abierto (k : ℕ) :=
  {M : PuertoDoble k → PuertoDoble k //
    Function.Involutive M ∧ (∀ x, M x ≠ x) ∧ accesible M}

section
variable {k : ℕ}

theorem vuelveACero (C : CicloPuro k) (i : Fin (k+1)) :
    (lectura C (inicio k)).1 i = 0 ↔ i = 0 := by
  have he : (lectura C (inicio k)).1 0 = 0 := rfl
  exact ⟨fun h => (lectura C (inicio k)).1.injective (h.trans he.symm),
    fun h => by rw [h,he]⟩

theorem abreCiclo (C : CicloPuro k) : accesible C.val := by
  intro A ha ho hm
  let U := lectura C (inicio k)
  have h1 : ∀ i : Fin (k+1), A (sale U i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ha
    | succ i ih =>
      have hn : i.succ ≠ 0 := Fin.succ_ne_zero _
      have he : i.castSucc + 1 = i.succ := by
        rw [← natFin i.castSucc, ← Nat.cast_succ]
        exact natFin i.succ
      have hh : opuesto (C.val (sale U i.castSucc)) = sale U i.succ :=
        (avanzaLectura C (inicio k) i.castSucc).trans (congrArg (sale U) he)
      have hf : (C.val (sale U i.castSucc)).1 ≠ 0 := by
        change (opuesto (C.val (sale U i.castSucc))).1 ≠ 0
        rw [hh]
        exact fun h => hn ((vuelveACero C i.succ).mp h)
      rw [← hh]
      exact ho _ hf (hm _ ih)
  intro x
  obtain ⟨i,rfl|rfl⟩ := dosBocas U x
  · exact h1 i
  · have he := avanzaLectura C (inicio k) (i-1)
    rw [sub_add_cancel] at he
    rw [show sale U i = paso C.val (sale U (i-1)) from he.symm, paso, dosOpuestos]
    exact hm _ (h1 _)

theorem cierraCamino (C : Abierto k) : conexo C.val := by
  intro A h0 ho hm
  apply C.property.2.2 A
  · by_contra he
    have hne : ∀ x, ¬ A x := by
      apply C.property.2.2 (fun x => ¬A x) he
      · intro x _ h h'
        apply h
        simpa only [dosOpuestos] using ho _ h'
      · intro x h h'
        apply h
        simpa only [C.property.1 x] using hm _ h'
    obtain ⟨x,hx⟩ := h0
    exact hne x hx
  · exact fun x _ => ho x
  · exact hm

end

def cierra (k : ℕ) : Abierto k ≃ CicloPuro k where
  toFun C := ⟨C.val,C.property.1,C.property.2.1,cierraCamino C⟩
  invFun C := ⟨C.val,C.property.1,C.property.2.1,abreCiclo C⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cuentaAbiertos (k : ℕ) :
    Fintype.card (Abierto k) = 2^k * k.factorial := by
  rw [Fintype.card_congr (cierra k)]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*(k+1) by omega)
  rw [cuentaPuros, Nat.factorial_succ, pow_succ]
  ring

theorem unicaDirecta : Fintype.card (Abierto 0) = 1 := by
  rw [cuentaAbiertos]
  rfl

theorem dosOrientaciones : Fintype.card (Abierto 1) = 2 := by
  rw [cuentaAbiertos]
  rfl

section
variable {ι : Type}

def cadenaInterior {k : ℕ} (M P : Matrix ι ι ℂ) (x : Fin (k+1) → ι) (b : ι) :=
  (∏ i : Fin k, M (x i.castSucc) (x i.succ)) * P (x (Fin.last k)) b

theorem separaSitio {k : ℕ} (M P : Matrix ι ι ℂ) (y : Fin (k+1) → ι) (a b : ι) :
    cadenaInterior M P (Fin.cons a y) b = M a (y 0) * cadenaInterior M P y b := by
  unfold cadenaInterior
  rw [Fin.prod_univ_succ, mul_assoc]
  have he (i : Fin k) : i.succ.castSucc = i.castSucc.succ := rfl
  have hz : (0 : Fin (k+1)).castSucc = 0 := rfl
  have hl : Fin.last (k+1) = (Fin.last k).succ := rfl
  simp only [hz,he,hl,Fin.cons_zero,Fin.cons_succ]

variable [Fintype ι] [DecidableEq ι]

theorem potenciaAbierta (M P : Matrix ι ι ℂ) (k : ℕ) (a b : ι) :
    (M^k * P) a b = ∑ u : Fin k → ι, cadenaInterior M P (Fin.cons a u) b := by
  induction k generalizing a with
  | zero =>
    have hl : Fin.last 0 = 0 := rfl
    simp [cadenaInterior,hl]
  | succ k ih =>
    rw [pow_succ', mul_assoc, Matrix.mul_apply, separaPrimero]
    apply sum_congr rfl
    intro i _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [separaSitio, Fin.cons_zero]

end

end
end ReinasUnica
