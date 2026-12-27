import ReinasUnion.Norma

/-! Precio del residuo relativo y lectura escalar de la llegada. -/
namespace ReinasUnion.Llegada
open Finset ReinasUnion.Norma
open ReinasRealiza.Empalme (largo reserva)
open ReinasRealiza.Puente (extremo)
open ReinasInserta (pesoOrden)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {s n J : ℕ} {κ : Type} {A : Finset κ} {r : κ → Fin s}
  {θ B V : ℝ} {Z p f T : Finset κ → ℝ}

theorem uno {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    Real.log (1+x) - Real.log (1+y) ≤ 2*|x-y| := by
  have h₁ : 0 < 1+x := by linarith [(abs_le.mp hx).1]
  have h₂ : 0 < 1+y := by linarith [(abs_le.mp hy).1]
  rw [← Real.log_div h₁.ne' h₂.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ h₂]
  linarith only [le_abs_self (x-y),
    mul_le_mul_of_nonneg_right (abs_le.mp hy).1 (abs_nonneg (x-y))]

theorem dos {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |Real.log (1+x) - Real.log (1+y)| ≤ 2*|x-y| := by
  have he := uno hy hx
  rw [abs_sub_comm y x] at he
  exact abs_le.mpr ⟨by linarith only [he],uno hx hy⟩

theorem conserva {d : ℕ} (hf : precio A r d f ≤ 1/2) :
    2^d * |Real.log (1+f A) - Real.log (1+extremo A f d)| ≤ 1 := by
  have h₁ := (evalua A r d f (Subset.refl A)).trans hf
  have h₂ := (corta A r d f).trans hf
  have h₃ := (resto A r d f).trans hf
  refine (mul_le_mul_of_nonneg_left (dos h₁ h₂) (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  linarith only [h₃]

theorem pasa (hn : 0 < n) (hB : 0 ≤ B) {x : ℝ}
    (h : 2^largo n J θ * |x| ≤ B*(n:ℝ)^2) : |x| ≤ B*pesoOrden n J θ := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^largo n J θ)
  exact h.trans ((mul_le_mul_of_nonneg_left (reserva hn J θ) hB).trans_eq (by ring))

/-- Se calcula un solo logaritmo de la suma corta de masas relativas.
T es la partición positiva del gas de incompatibilidades. -/
theorem cierra (hn : 0 < n) (hB : 0 ≤ B)
    (hT : ∀ Y ⊆ A, 0 < T Y)
    (ht : precio A r (largo n J θ) (fun Y => Real.log (T Y)) ≤ n)
    (he : ∀ Y ⊆ A, Z Y = Real.exp (p Y) * T Y * (1+f Y))
    (hp : precio A r (largo n J θ) p ≤ B*(n:ℝ)^2)
    (hf : precio A r (largo n J θ) f ≤ 1/2)
    (hv : |V - (p A + Real.log (T A) + Real.log (1+extremo A f (largo n J θ)))| ≤
      B*pesoOrden n J θ) :
    (∀ Y ⊆ A, 0 < Z Y) ∧
    |V - extremo A (fun Y => Real.log (Z Y)) (largo n J θ)| ≤ (2*B+3)*pesoOrden n J θ ∧
    precio A r (largo n J θ) (fun Y => Real.log (Z Y)) ≤ (2*B+3)*(n:ℝ)^2 := by
  let d := largo n J θ
  let g := fun Y => Real.log (Z Y)
  let l := fun Y => Real.log (T Y)
  let q := fun Y => p Y + 1*l Y
  have hq (Y) (hy : Y ⊆ A) : Z Y = Real.exp (q Y) * (1+f Y) := by
    dsimp only [q]
    rw [one_mul,Real.exp_add,show Real.exp (l Y) = T Y from Real.exp_log (hT Y hy),he Y hy]
  obtain ⟨hz,hl,hg⟩ := factoriza Z q hq hf
  have hq' : precio A r d q ≤ B*(n:ℝ)^2 + n := by
    have ht' := triangular A r d p l 1
    rw [abs_one,one_mul] at ht'
    exact ht'.trans (add_le_add hp ht)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hlog : precio A r d g ≤ (B+2)*(n:ℝ)^2 := by
    refine hg.trans ?_
    change precio A r d f ≤ 1/2 at hf
    linarith only [hq',hn',hn₂,hf]
  refine ⟨hz,?_,hlog.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  have hlim := pasa hn (show 0 ≤ B+2 by positivity) ((resto A r d g).trans hlog)
  have ht' : |Real.log (1+f A) - Real.log (1+extremo A f d)| ≤ 1*pesoOrden n J θ :=
    pasa hn zero_le_one ((conserva hf).trans (by rw [one_mul];exact hn'.trans hn₂))
  let y := p A + Real.log (T A) + Real.log (1+extremo A f d)
  have hdiff : |y - g A| ≤ 1*pesoOrden n J θ := by
    dsimp only [y,g]
    rw [hl A (Subset.refl A)]
    dsimp only [q,l]
    rw [one_mul,add_sub_add_left_eq_sub,abs_sub_comm]
    exact ht'
  exact (abs_sub_le _ (g A) _).trans ((add_le_add
    ((abs_sub_le V y (g A)).trans (add_le_add hv hdiff)) hlim).trans_eq (by ring))

end
end ReinasUnion.Llegada
