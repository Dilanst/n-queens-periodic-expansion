import ReinasTercero.DoceValorD

/-! # La parte principal de las doce parejas, quinta parte: la esquina de contenido tres

Junto a la esquina el paso queda fijo, a O(1) de n/3, y sólo queda libre la coordenada corta. El producto de las
cuatro masas suma, normalizado, la integral de los cuatro perfiles salvo O(1/n), y c (3 s/n)² suma c por el
largo. Con el c que los iguala la diferencia es chica en la esquina. Si el paso no sale entero, la suma es
vacía. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia
open ReinasEnergia (peso medio)
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}
variable {P : Perfil}

/-- La integral de los cuatro perfiles en la esquina, en la coordenada corta. -/
def dv_J (P : Perfil) (w : ℤ) (τ : Bool) (a b : Fin 4 → ℤ) : ℝ :=
  ∫ y in (0:ℝ)..(1-(w:ℝ)/3), ∏ k, dv_pP P τ ((a k:ℝ)/3) (y+(b k:ℝ)/3)

/-- La tabla está a O(1/n²) del perfil. -/
def dv_Cerca (T : ∀ n, Fin n → Fin n → ℝ) (P : Perfil) : Prop := ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧
  ∀ n ≥ N, 0 < n → ∀ i j, |T n i j - peso P i j| ≤ A/(n:ℝ)^2

theorem dv_cercaZ {A : ℝ} {n : ℕ} (h : ∀ i j, |T n i j - peso P i j| ≤ A/(n:ℝ)^2) {z y : ℤ}
    (hz : 0 ≤ z ∧ z < n) (hy : 0 ≤ y ∧ y < n) :
    |tablaZ T n (dv_ve τ z y) - dv_pP P τ (((z:ℝ)+1/2)/n) (((y:ℝ)+1/2)/n)| ≤ A/(n:ℝ)^2 := by
  have k (i j : ℤ) (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n) :
      |tablaZ T n (dv_pto (i,j)) - pP P (((i:ℝ)+1/2)/n) (((j:ℝ)+1/2)/n)| ≤ A/(n:ℝ)^2 := by
    have e1 : ((i.toNat:ℕ):ℤ) = i := Int.toNat_of_nonneg hi.1
    have e2 : ((j.toNat:ℕ):ℤ) = j := Int.toNat_of_nonneg hj.1
    have := h ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩
    rw [← dv_tablaVale (T := T) ((⟨i.toNat,by omega⟩ : Fin n),(⟨j.toNat,by omega⟩ : Fin n))] at this
    simp only [e1,e2] at this
    have r1 : ((i.toNat:ℕ):ℝ) = (i:ℝ) := by exact_mod_cast e1
    have r2 : ((j.toNat:ℕ):ℝ) = (j:ℝ) := by exact_mod_cast e2
    simpa only [peso,medio,pP,r1,r2] using this
  cases τ
  · have e : dv_ve false z y = dv_pto (z,y) := by funext q; cases q <;> rfl
    rw [e]; exact k z y hz hy
  · have e : dv_ve true z y = dv_pto (y,z) := by funext q; cases q <;> rfl
    rw [e]; exact k y z hy hz

/-! ## 1. Los datos de la esquina -/

/-- En la esquina F = u, G = v, los números de interés, todo salvo O(1/n). -/
theorem dv_datos (h : dv_Llena w a b) {M n u v : ℕ} (hn : 0 < n) (hu : u ≤ M) (hv : v ≤ M) {s : ℤ}
    (hs : 3*s = n-1-u-v) (h0 : 0 ≤ s) : (((n:ℤ)-w*s).toNat ≤ n) ∧ ((((n:ℤ)-w*s).toNat:ℕ):ℝ) = n-w*s ∧
      |((n:ℝ)-w*s)/n - (1-(w:ℝ)/3)| ≤ (2*M+1)/n ∧ 0 ≤ 3*(s:ℝ)/n ∧ 3*(s:ℝ)/n ≤ 1 ∧
      1-3*(s:ℝ)/n ≤ (2*M+1)/n ∧ (∀ k, |((u:ℝ)+a k*s+1/2)/n - (a k:ℝ)/3| ≤ (3*M+2)/n) ∧
      ∀ k, |(b k:ℝ)*s/n - (b k:ℝ)/3| ≤ (2*M+1)/n := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hw : 1 ≤ w ∧ w ≤ 2 := by rcases h.ancho with e | e <;> omega
  have w1 : (1:ℝ) ≤ w := by exact_mod_cast hw.1
  have w2 : (w:ℝ) ≤ 2 := by exact_mod_cast hw.2
  have p1 : 0 ≤ w*s := mul_nonneg (by omega) h0
  have p2 : w*s ≤ 2*s := mul_le_mul_of_nonneg_right hw.2 h0
  have t : (((n:ℤ)-w*s).toNat:ℤ) = n-w*s := Int.toNat_of_nonneg (by omega)
  have hs' : 3*(s:ℝ) = n-1-u-v := by exact_mod_cast hs
  have hu' : (u:ℝ) ≤ M := by exact_mod_cast hu
  have hv' : (v:ℝ) ≤ M := by exact_mod_cast hv
  have u0 : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have v0 : (0:ℝ) ≤ v := Nat.cast_nonneg _
  have s0 : (0:ℝ) ≤ s := by exact_mod_cast h0
  have cota {r p q : ℝ} (e : r = p/n) (hp : |p| ≤ q) : |r| ≤ q/n := by
    rw [e,abs_div,abs_of_pos hx]; exact div_le_div_of_nonneg_right hp hx.le
  refine ⟨by omega,by exact_mod_cast t,cota (p := w*(1+u+v)/3) ?_ ?_,by positivity,?_,?_,fun k => ?_,
    fun k => ?_⟩
  · rw [eq_div_iff hx.ne',sub_mul,div_mul_cancel₀ _ hx.ne']
    linear_combination (-(w:ℝ)/3)*hs'
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [div_le_one hx]; linarith
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hx]; linarith
  · have a0 : (0:ℝ) ≤ a k := by exact_mod_cast h.a0 k
    have a3 : (a k:ℝ) ≤ 3 := by exact_mod_cast h.a3 k
    refine cota (p := u+1/2-a k*(1+u+v)/3) ?_ ?_
    · rw [eq_div_iff hx.ne',sub_mul,div_mul_cancel₀ _ hx.ne']
      linear_combination ((a k:ℝ)/3)*hs'
    · have q1 : 0 ≤ (a k:ℝ)*(1+u+v) := by positivity
      have q2 : (a k:ℝ)*(1+u+v) ≤ 3*(1+u+v) := mul_le_mul_of_nonneg_right a3 (by positivity)
      rw [abs_le]; constructor <;> linarith
  · have b0 : (0:ℝ) ≤ b k := by exact_mod_cast h.b0 k
    have b2 : (b k:ℝ) ≤ 2 := by exact_mod_cast (h.bw k).trans hw.2
    refine cota (p := -(b k*(1+u+v)/3)) ?_ ?_
    · rw [eq_div_iff hx.ne',sub_mul,div_mul_cancel₀ _ hx.ne']
      linear_combination ((b k:ℝ)/3)*hs'
    · have q1 : 0 ≤ (b k:ℝ)*(1+u+v) := by positivity
      have q2 : (b k:ℝ)*(1+u+v) ≤ 2*(1+u+v) := mul_le_mul_of_nonneg_right b2 (by positivity)
      rw [abs_neg,abs_of_nonneg (by positivity)]; linarith

end
end ReinasTercero
