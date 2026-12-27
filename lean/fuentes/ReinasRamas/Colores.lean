import ReinasFibras.Permutaciones
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace ReinasRamas.Color
open Finset ReinasFibras.Hoja
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {j r : ℕ} {σ τ : Orden j}

abbrev Tinta (j r : ℕ) := Fin j → Fin (r+1)

/-- Cada transposición admite un color. Los ciclos de longitud mayor
    quedan forzados al color cero. -/
def Admite (σ : Orden j) (x : Tinta j r) : Prop :=
  (∀ i, x (σ i) = x i) ∧ (∀ i, σ (σ i) ≠ i → x i = 0)

def comunes (r : ℕ) (σ τ : Orden j) : Finset (Tinta j r) :=
  univ.filter fun x => Admite σ x ∧ Admite τ x

def colores (r : ℕ) (σ τ : Orden j) : ℝ := ((comunes r σ τ).card : ℝ)

theorem enComunes {x : Tinta j r} : x ∈ comunes r σ τ ↔ Admite σ x ∧ Admite τ x := by
  simp only [comunes,mem_filter,mem_univ,true_and]

theorem positivo (r : ℕ) (σ τ : Orden j) : 1 ≤ colores r σ τ := by
  have h : (comunes r σ τ).Nonempty :=
    ⟨fun _ => 0,enComunes.mpr (by simp [Admite])⟩
  unfold colores
  exact_mod_cast (show 1 ≤ (comunes r σ τ).card from card_pos.mpr h)

abbrev Perfil (j r : ℕ) := Fin (r+1) → Fin (j+1)

def cuenta (x : Tinta j r) (c : Fin (r+1)) : ℕ :=
  ∑ i, if x i = c then 1 else 0

theorem cuentaLe (x : Tinta j r) (c : Fin (r+1)) : cuenta x c ≤ j := by
  rw [cuenta,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun i => x i = c))

def perfil (x : Tinta j r) : Perfil j r :=
  fun c => ⟨cuenta x c,Nat.lt_succ_of_le (cuentaLe x c)⟩

def clase (p : Perfil j r) := univ.filter (fun x : Tinta j r => perfil x = p)

def aptas (σ : Orden j) (p : Perfil j r) := (clase p).filter (Admite σ)

theorem enClase {x : Tinta j r} {p : Perfil j r} : x ∈ clase p ↔ perfil x = p := by
  simp only [clase,mem_filter,mem_univ,true_and]

theorem enAptas {x : Tinta j r} {p : Perfil j r} :
    x ∈ aptas σ p ↔ perfil x = p ∧ Admite σ x := by
  rw [aptas,mem_filter,enClase]

def mezclaPar (σ : Orden j) (x y : Tinta j r) : Tinta j r :=
  fun i => if i < σ i then x i else y i

variable {x y : Tinta j r}

/-- En una transposición se usan ambos extremos. En un ciclo más largo
    las dos coloraciones coinciden porque están obligadas a valer cero. -/
theorem otroExtremo (hσ : ∀ i, σ i ≠ i) (hx : Admite σ x) (hy : Admite σ y)
    (i : Fin j) : mezclaPar σ x y (σ i) = if i < σ i then y i else x i := by
  unfold mezclaPar
  rw [hx.1,hy.1]
  by_cases h : σ (σ i) = i
  · rw [h]
    rcases lt_or_gt_of_ne (hσ i) with hl|hg
    · rw [if_pos hl,if_neg (not_lt.mpr hl.le)]
    · rw [if_neg (not_lt.mpr hg.le),if_pos hg]
  · simp [hx.2 i h,hy.2 i h]

theorem conservaCuenta (hσ : ∀ i, σ i ≠ i) (hx : Admite σ x) (hy : Admite σ y)
    (c : Fin (r+1)) :
    cuenta (mezclaPar σ x y) c + cuenta (mezclaPar σ x y) c = cuenta x c + cuenta y c := by
  let f (i : Fin j) := if mezclaPar σ x y i = c then (1:ℕ) else 0
  change (∑ i, f i) + (∑ i, f i) = _
  calc
    _ = (∑ i, f i) + ∑ i, f (σ i) := congrArg ((∑ i, f i) + ·) (Equiv.sum_comp σ f).symm
    _ = _ := by
      rw [← sum_add_distrib,cuenta,cuenta,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f
      rw [otroExtremo hσ hx hy,mezclaPar]
      by_cases hi : i < σ i <;> simp [hi,add_comm]

theorem mismoPerfil (hσ : ∀ i, σ i ≠ i) {p : Perfil j r}
    (hx : x ∈ aptas σ p) (hy : y ∈ aptas σ p) : perfil (mezclaPar σ x y) = p := by
  obtain ⟨ex,hx'⟩ := enAptas.mp hx
  obtain ⟨ey,hy'⟩ := enAptas.mp hy
  funext c
  apply Fin.ext
  have h1 : cuenta x c = (p c).val := congrArg Fin.val (congrFun ex c)
  have h2 : cuenta y c = (p c).val := congrArg Fin.val (congrFun ey c)
  change cuenta (mezclaPar σ x y) c = _
  have he := conservaCuenta hσ hx' hy' c
  omega

/-- Dos coloraciones admisibles del mismo perfil se codifican con una
    sola coloración de ese perfil sin restricciones. -/
theorem cuadrado (hσ : ∀ i, σ i ≠ i) (p : Perfil j r) :
    (aptas σ p).card ^ 2 ≤ (clase p).card := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun z => mezclaPar σ z.1 z.2) ?_ ?_
  · intro z hz
    exact enClase.mpr (mismoPerfil hσ (mem_product.mp hz).1 (mem_product.mp hz).2)
  · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hz' he
    obtain ⟨ax,ay⟩ := mem_product.mp hz
    obtain ⟨bx,by'⟩ := mem_product.mp hz'
    change mezclaPar σ x y = mezclaPar σ x' y' at he
    have hi (i : Fin j) : x i = x' i ∧ y i = y' i := by
      have e1 := congrFun he i
      have e2 := congrFun he (σ i)
      rw [otroExtremo hσ (enAptas.mp ax).2 (enAptas.mp ay).2,
        otroExtremo hσ (enAptas.mp bx).2 (enAptas.mp by').2] at e2
      by_cases h : i < σ i
      · exact ⟨by simpa [mezclaPar,h] using e1,by simpa [h] using e2⟩
      · exact ⟨by simpa [h] using e2,by simpa [mezclaPar,h] using e1⟩
    exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)

end
end ReinasRamas.Color
