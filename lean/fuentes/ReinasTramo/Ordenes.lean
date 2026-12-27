import ReinasTramo.Entropia
import ReinasTramo.Disponible

namespace ReinasTramo
open Finset ReinasTrayecto ReinasExistencia ReinasFila ReinasPuente
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

/-- Un testigo finito. x recorre terminaciones con un orden, e recorre
átomos (casillas o vacantes). Un prefijo visto con i+1 lugares libres
se prolonga por el átomo de índice i. -/
structure Ordenes (M s : ℕ) (q A C : ℝ) where
  α : Type
  β : Type
  γ : Type
  T : Finset α
  E : Finset β
  p : β → ℝ
  S : β → Prop
  R : α → β → Prop
  a : ℕ → α → β
  g : ℕ → α → γ
  d : α → ℕ → ℝ
  libre : ℕ → α → β → Prop
  P : ℕ → α → β → ℝ
  nonempty : T.Nonempty
  pos : ∀ e ∈ E, 0 < p e
  total : ∑ e ∈ E, p e = (M:ℝ)
  nuevo : ∀ i < M, ∀ x ∈ T, a i x ∈ E
  peso : ∀ x ∈ T, (∑ i ∈ range M, Real.log (p (a i x))) = -A - 3*(s:ℝ)
  diagonal : ∀ x ∈ T, (∑ e ∈ E, if R x e then p e else 0) ≤ C
  frecuencia : ∀ i < M, (∑ x ∈ T, if S (a i x) then (1:ℝ) else 0) = T.card * (((M:ℝ)-s)/M)
  final : ∀ x ∈ T, d x 0 = 1
  inicio : ∀ x ∈ T, d x M = q * (M.factorial:ℝ)
  antes : ∀ i < M, ∀ x ∈ T, d x (i+1) = ((T.filter (fun y => g i y = g i x)).card:ℝ)
  tras : ∀ i < M, ∀ x ∈ T, d x i =
    ((T.filter (fun y => g i y = g i x ∧ a i y = a i x)).card:ℝ)
  sigue : ∀ i < M, ∀ x ∈ T, ∀ y ∈ T, g i y = g i x → libre i x (a i y)
  cuenta : ∀ i < M, ∀ e ∈ E, (∑ x ∈ T, if libre i x e then (1:ℝ) else 0) = ∑ x ∈ T, P i x e
  simple : ∀ i < M, ∀ x ∈ T, ∀ e ∈ E, S e ∨ R x e → P i x e ≤ ((i+1:ℕ):ℝ)/M
  cuatro : ∀ i < M, ∀ x ∈ T, ∀ e ∈ E, ¬ S e → ¬ R x e →
    P i x e ≤ (((i+1:ℕ).descFactorial 4:ℕ):ℝ) / M.descFactorial 4

variable {M s : ℕ} {q A C : ℝ} (o : Ordenes M s q A C)

def inclina (i : ℕ) (e : o.β) : ℝ :=
  o.p e * (if o.S e then (((i+1:ℕ):ℝ)/M)^3 else 1)

theorem precioDisponible (hM : 0 < M) (i : ℕ) (hi : i < M) :
    (∑ x ∈ o.T, ∑ e ∈ o.E, inclina o i e * (if o.libre i x e then 1 else 0)) ≤
    o.T.card * (((i:ℝ)+1)*((((i:ℝ)+1)/M)^3+C/M)) := by
  have aux (x) (hx : x ∈ o.T) : (∑ e ∈ o.E, inclina o i e * o.P i x e) ≤
      ((i:ℝ)+1)*((((i:ℝ)+1)/M)^3+C/M) := by
    have hu := disponible (k:=i+1) o.E o.p (o.P i x) o.S (o.R x) hM
      (fun e he => (o.pos e he).le) o.total (o.diagonal x hx) (o.simple i hi x hx)
      (fun e he hs hr => (o.cuatro i hi x hx e he hs hr).trans (cuatroDisponibles hi))
    push_cast at hu
    apply le_trans _ hu
    apply le_of_eq
    apply sum_congr rfl
    intro e he
    unfold inclina
    push_cast
    ring
  have heq : (∑ x ∈ o.T, ∑ e ∈ o.E, inclina o i e * (if o.libre i x e then 1 else 0)) =
      ∑ x ∈ o.T, ∑ e ∈ o.E, inclina o i e * o.P i x e := by
    rw [sum_comm, sum_comm (s:=o.T) (t:=o.E)]
    apply sum_congr rfl
    intro e he
    rw [← mul_sum, ← mul_sum, o.cuenta i hi e he]
  rw [heq]
  exact (sum_le_sum aux).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem inclinaPos (hM : 0 < M) (i : ℕ) (e : o.β) (he : e ∈ o.E) : 0 < inclina o i e := by
  unfold inclina
  exact mul_pos (o.pos e he) (by split <;> positivity)

theorem pesoInclinado (hM : 0 < M) (x) (hx : x ∈ o.T) :
    (∑ i ∈ range M, Real.log (inclina o i (o.a i x))) =
    -A - 3*(s:ℝ) + ∑ i ∈ range M, (if o.S (o.a i x) then (1:ℝ) else 0) * carga M i := by
  rw [← o.peso x hx, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hp := o.pos _ (o.nuevo i (mem_range.mp hi) x hx)
  unfold inclina carga
  split
  · rw [Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_div (by positivity) (by positivity)]
    push_cast
    ring
  · rw [mul_one, zero_mul,add_zero]

end
end ReinasTramo
