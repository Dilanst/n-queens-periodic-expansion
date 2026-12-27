import ReinasRamas.Colores

namespace ReinasRamas.Color
open Finset ReinasFibras.Hoja
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {j r : ℕ} {σ τ : Orden j} {x y : Tinta j r} {t : ℝ}

def desorden (j : ℕ) : Finset (Orden j) := univ.filter (fun σ => ∀ i, σ i ≠ i)

theorem sinPuntos : σ ∈ desorden j ↔ ∀ i, σ i ≠ i := by
  simp [desorden]

def H (t : ℝ) (j : ℕ) := ∑ σ ∈ desorden j, t^σ.cycleType.card

def compatible (t : ℝ) (x : Tinta j r) (σ : Orden j) : ℝ :=
  if Admite σ x then t^σ.cycleType.card else 0

def F (t : ℝ) (x : Tinta j r) := ∑ σ ∈ desorden j, compatible t x σ

theorem cantidad (x : Tinta j r) (c : Fin (r+1)) :
    Fintype.card {i // x i = c} = (perfil x c).val := by
  change _ = cuenta x c
  rw [Fintype.card_subtype,cuenta,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

/-- Las fibras de cada color pueden transportarse de manera independiente. -/
theorem transporte (h : perfil x = perfil y) : ∃ e : Orden j, ∀ i, y (e i) = x i := by
  have hc (c : Fin (r+1)) : Fintype.card {i // x i = c} = Fintype.card {i // y i = c} := by
    rw [cantidad,cantidad,h]
  let E (c : Fin (r+1)) := Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv (f:=x) (g:=y) E,Equiv.ofFiberEquiv_map E⟩

theorem conjuga (e σ : Orden j) (i : Fin j) : (e * σ * e⁻¹) (e i) = e (σ i) := by
  simp

theorem cambiaDesorden (e σ : Orden j) : σ ∈ desorden j ↔ e * σ * e⁻¹ ∈ desorden j := by
  rw [sinPuntos,sinPuntos]
  constructor
  · intro h i
    obtain ⟨k,rfl⟩ := e.surjective i
    rw [conjuga]
    exact fun he => h k (e.injective he)
  · intro h i he
    exact h (e i) (by rw [conjuga,he])

theorem cambiaColor {e : Orden j} (he : ∀ i, y (e i) = x i) (σ : Orden j) :
    Admite σ x ↔ Admite (e * σ * e⁻¹) y := by
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨k,rfl⟩ := e.surjective i
      rw [conjuga,he,he,h.1]
    · intro i hi
      obtain ⟨k,rfl⟩ := e.surjective i
      rw [conjuga,conjuga] at hi
      rw [he]
      exact h.2 k (fun ha => hi (congrArg e ha))
  · intro h
    constructor
    · intro i
      have hv := h.1 (e i)
      rwa [conjuga,he,he] at hv
    · intro i hi
      rw [← he]
      apply h.2
      rw [conjuga,conjuga]
      exact fun ha => hi (e.injective ha)

theorem fija (t : ℝ) (h : perfil x = perfil y) : F t x = F t y := by
  obtain ⟨e,he⟩ := transporte h
  unfold F
  refine sum_equiv (MulAut.conj e).toEquiv (fun σ => cambiaDesorden e σ) ?_
  intro σ _
  change compatible t x σ = compatible t y (e * σ * e⁻¹)
  rw [compatible,compatible,Equiv.Perm.cycleType_conj,cambiaColor he]

theorem mediaClase (ht : 0 ≤ t) (p : Perfil j r) :
    (∑ x ∈ clase p, F t x) ≤ Real.sqrt (clase p).card * H t j := by
  unfold F H
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun σ hσ => ?_
  have hc : ((aptas σ p).card:ℝ) ≤ Real.sqrt (clase p).card :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast cuadrado (sinPuntos.mp hσ) p)
  unfold compatible
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg ht _)

/-- Por cada perfil se paga una sola copia del cuadrado de la masa
    total. Los factores de la raíz de su cardinal se cancelan. -/
theorem energiaClase (ht : 0 ≤ t) (p : Perfil j r) :
    (∑ x ∈ clase p, F t x ^ 2) ≤ H t j ^ 2 := by
  rcases (clase p).eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    exact sq_nonneg _
  obtain ⟨x,hx⟩ := h
  have hc : 0 < ((clase p).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (clase p).Nonempty from ⟨x,hx⟩)
  have hx' (y) (hy : y ∈ clase p) : F t y = F t x :=
    fija t ((enClase.mp hy).trans (enClase.mp hx).symm)
  have hn : 0 ≤ F t x := by
    unfold F compatible
    exact sum_nonneg fun _ _ => by split <;> positivity
  have he := mediaClase ht p
  rw [sum_congr rfl hx',sum_const,nsmul_eq_mul] at he
  have hv := pow_le_pow_left₀ (mul_nonneg hc.le hn) he 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hc.le] at hv
  rw [sum_congr rfl (fun y hy => congrArg (fun z : ℝ => z^2) (hx' y hy)),sum_const,nsmul_eq_mul]
  apply (mul_le_mul_iff_of_pos_left hc).mp
  exact (le_of_eq (by ring)).trans hv

theorem energiaPerfiles (ht : 0 ≤ t) (j r : ℕ) :
    (∑ x : Tinta j r, F t x ^ 2) ≤ ((j:ℝ)+1)^(r+1) * H t j ^ 2 := by
  have he : Fintype.card (Perfil j r) = (j+1)^(r+1) := by simp [Perfil]
  rw [← Finset.sum_fiberwise univ perfil (fun x : Tinta j r => F t x ^ 2)]
  calc
    _ ≤ ∑ _p : Perfil j r, H t j ^ 2 := sum_le_sum fun p _ => energiaClase ht p
    _ = _ := by rw [sum_const,card_univ,he,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

theorem dosOrdenes (t : ℝ) (j r : ℕ) :
    (∑ x : Tinta j r, F t x ^ 2) =
      ∑ σ ∈ desorden j, ∑ τ ∈ desorden j, colores r σ τ * (t^σ.cycleType.card * t^τ.cycleType.card) := by
  simp only [F,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  calc
    _ = ∑ _x ∈ comunes r σ τ, t^σ.cycleType.card * t^τ.cycleType.card := by
      rw [comunes,sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hs : Admite σ x <;> by_cases ht : Admite τ x <;> simp [compatible,hs,ht]
    _ = _ := by rw [sum_const,nsmul_eq_mul,colores]

theorem promedio (ht : 0 ≤ t) (j r : ℕ) :
    (∑ σ ∈ desorden j, ∑ τ ∈ desorden j, colores r σ τ *
      (t^σ.cycleType.card * t^τ.cycleType.card)) ≤ ((j:ℝ)+1)^(r+1) * H t j ^ 2 := by
  rw [← dosOrdenes]
  exact energiaPerfiles ht j r

end
end ReinasRamas.Color
