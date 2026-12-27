import ReinasTercero.DoceValorF
import ReinasTercero.DoceValorG

/-! # La parte principal de las doce parejas, octava parte: las integrales de las esquinas

Por las simetrías del cuadrado el perfil sólo depende de la distancia de la coordenada larga a su lado más
cercano. Con eso, las dos esquinas de cada figura axial dan J_R, y las de cada oblicua, J_D. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}
variable {P : Perfil}

/-- Las simetrías que se usan: traspuesto y reflexión. -/
def dv_Sim (P : Perfil) : Prop := ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
  pP P c r = pP P r c ∧ pP P (1-r) c = pP P r c

/-- El perfil en la coordenada larga a/3: en el lado si a es 0 o 3, y a un tercio de él si es 1 o 2. -/
def dv_m (P : Perfil) (a : ℤ) (t : ℝ) : ℝ := if a = 0 ∨ a = 3 then pP P 0 t else pP P (1/3) t

theorem dv_mVale (hS : dv_Sim P) (τ : Bool) {a : ℤ} (h0 : 0 ≤ a) (h3 : a ≤ 3) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : dv_pP P τ ((a:ℝ)/3) t = dv_m P a t := by
  have k0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k1 : (1/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have ka : (a:ℝ)/3 ∈ Set.Icc (0:ℝ) 1 := by
    have r0 : (0:ℝ) ≤ a := by exact_mod_cast h0
    have r3 : (a:ℝ) ≤ 3 := by exact_mod_cast h3
    exact ⟨by positivity,by linarith⟩
  have e : dv_pP P τ ((a:ℝ)/3) t = pP P ((a:ℝ)/3) t := by
    cases τ
    · rfl
    · exact (hS _ ka _ ht).1
  rw [e]
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · norm_num [dv_m]
  · norm_num [dv_m]
  · have := (hS _ k1 _ ht).2
    norm_num [dv_m] at this ⊢
    exact this
  · have := (hS _ k0 _ ht).2
    norm_num [dv_m] at this ⊢
    exact this

/-- La reflexión en la coordenada corta. -/
theorem dv_mVuelve (hS : dv_Sim P) (a : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dv_m P a (1-t) = dv_m P a t := by
  have ht' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have k {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : pP P r (1-t) = pP P r t := by
    rw [← (hS _ hr _ ht').1,(hS _ ht _ hr).2,(hS _ hr _ ht).1]
  unfold dv_m
  split_ifs
  · exact k (by norm_num)
  · exact k (by norm_num)

theorem dv_JDe (hS : dv_Sim P) (h : dv_Llena w a b) :
    dv_J P w τ a b = ∫ y in (0:ℝ)..(1-(w:ℝ)/3), ∏ k, dv_m P (a k) (y+(b k:ℝ)/3) := by
  have hw : (w:ℝ) ≤ 3 := by rcases h.ancho with rfl | rfl <;> norm_num
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le (by linarith)] at hy
  refine prod_congr rfl fun k _ => dv_mVale hS τ (h.a0 k) (h.a3 k) ⟨?_,?_⟩
  · have : (0:ℝ) ≤ b k := by exact_mod_cast h.b0 k
    have := hy.1
    positivity
  · have : (b k:ℝ) ≤ w := by exact_mod_cast h.bw k
    linarith [hy.2]

/-! ## 1. Las dos integrales con la notación corta -/

def dv_IR (P : Perfil) (y : ℝ) : ℝ := dv_m P 1 y * dv_m P 1 (y+2/3) * (dv_m P 0 y * dv_m P 0 (y+1/3))
def dv_IV (P : Perfil) (y : ℝ) : ℝ := dv_m P 1 y * dv_m P 1 (y+2/3) * (dv_m P 0 (y+2/3) * dv_m P 0 (y+1/3))
def dv_ID (P : Perfil) (y : ℝ) : ℝ := dv_m P 1 y * dv_m P 1 (y+1/3) * (dv_m P 0 y * dv_m P 0 (y+1/3))

theorem dv_mDos (hS : dv_Sim P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : pP P (2/3) t = dv_m P 1 t ∧
    pP P 1 t = dv_m P 0 t := by
  have k0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k1 : (1/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have h1 := (hS _ k1 _ ht).2
  have h2 := (hS _ k0 _ ht).2
  norm_num [dv_m] at h1 h2 ⊢
  exact ⟨h1,h2⟩

theorem dv_JR (hS : dv_Sim P) : ∫ y in (0:ℝ)..(1/3), dv_IR P y = JR P := by
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hy
  have h0 : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have h1 : y+1/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h2 : y+2/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have e : dv_m P 0 y = pP P 0 y := by simp [dv_m]
  dsimp only [dv_IR]
  rw [(dv_mDos hS h0).1,(dv_mDos hS h2).1,(dv_mDos hS h1).2,e]
  ring

theorem dv_JV (hS : dv_Sim P) : ∫ y in (0:ℝ)..(1/3), dv_IV P y = JR P := by
  have k := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/3) (dv_IR P) (1/3)
  rw [sub_self,sub_zero,dv_JR hS] at k
  rw [← k]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hy
  have h0 : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have h1 : y+1/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h2 : y+2/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  dsimp only [dv_IR,dv_IV]
  rw [← dv_mVuelve hS 1 h0,← dv_mVuelve hS 1 h2,← dv_mVuelve hS 0 h2,← dv_mVuelve hS 0 h1,
    show 1-(y+2/3) = 1/3-y by ring,show 1/3-y+2/3 = 1-y by ring,show 1-(y+1/3) = 1/3-y+1/3 by ring]
  ring

theorem dv_JD (hS : dv_Sim P) : ∫ y in (0:ℝ)..(2/3), dv_ID P y = JD P := by
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hy
  have h0 : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have h1 : y+1/3 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have k0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k1 : (1/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k2 : (2/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k3 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have e0 : dv_m P 0 (y+1/3) = pP P 0 (y+1/3) := by simp [dv_m]
  have e1 : dv_m P 1 y = pP P (1/3) y := by simp [dv_m]
  dsimp only [dv_ID]
  rw [e0,e1,← (dv_mDos hS h0).2,← (dv_mDos hS h1).1,(hS _ h0 _ k1).1,(hS _ h1 _ k2).1,(hS _ h0 _ k3).1,
    (hS _ h1 _ k0).1]
  ring

/-! ## 2. Las veinticuatro esquinas -/

theorem dv_axial (hS : dv_Sim P) (h : dv_Llena 2 a b)
    (e : (∀ y : ℝ, ∏ k, dv_m P (a k) (y+(b k:ℝ)/3) = dv_IR P y) ∨
      ∀ y : ℝ, ∏ k, dv_m P (a k) (y+(b k:ℝ)/3) = dv_IV P y) : dv_J P 2 τ a b = JR P := by
  rw [dv_JDe hS h,show 1-((2:ℤ):ℝ)/3 = 1/3 by norm_num]
  rcases e with e | e
  · simp only [e]; exact dv_JR hS
  · simp only [e]; exact dv_JV hS

theorem dv_oblicua (hS : dv_Sim P) (h : dv_Llena 1 a b)
    (e : ∀ y : ℝ, ∏ k, dv_m P (a k) (y+(b k:ℝ)/3) = dv_ID P y) : dv_J P 1 τ a b = JD P := by
  rw [dv_JDe hS h,show 1-((1:ℤ):ℝ)/3 = 2/3 by norm_num]
  simp only [e]
  exact dv_JD hS

/-- Las dos esquinas de cada figura dan la misma integral, la de su aporte. -/
theorem dv_JVale (hS : dv_Sim P) (i : Fin 12) :
    dv_J P (dv_w i) (dv_t i) (dv_a i) (dv_b i)/3 = aporte P i ∧
      dv_J P (dv_w i) (dv_t i) (fun k => 3 - dv_a i k) (fun k => dv_w i - dv_b i k)/3 = aporte P i := by
  have h1 := dv_llena i
  have h2 := h1.vuelta
  have u : (2:ℝ) - 1 = 1 := by norm_num
  revert h1 h2
  fin_cases i <;> intro h1 h2
  all_goals refine ⟨?_,?_⟩ <;> unfold aporte
  all_goals first
    | rw [if_pos (by decide)]
      refine congrArg (·/3) (dv_axial hS (by assumption) (Or.inl fun y => ?_))
      simp [-mul_eq_mul_left_iff,-mul_eq_mul_right_iff,u,dv_a,dv_b,dv_w,dv_m,dv_IR,Fin.prod_univ_four]
      ring1
    | rw [if_pos (by decide)]
      refine congrArg (·/3) (dv_axial hS (by assumption) (Or.inr fun y => ?_))
      simp [-mul_eq_mul_left_iff,-mul_eq_mul_right_iff,u,dv_a,dv_b,dv_w,dv_m,dv_IV,Fin.prod_univ_four]
      ring1
    | rw [if_neg (by decide)]
      refine congrArg (·/3) (dv_oblicua hS (by assumption) fun y => ?_)
      simp [-mul_eq_mul_left_iff,-mul_eq_mul_right_iff,u,dv_a,dv_b,dv_w,dv_m,dv_ID,Fin.prod_univ_four]
      ring1

end
end ReinasTercero
#print axioms ReinasTercero.dv_JVale
