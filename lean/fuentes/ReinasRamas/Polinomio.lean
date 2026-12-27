import ReinasFibras.Circulos
import ReinasFibras.Mayorante
import Mathlib.Analysis.SpecificLimits.Normed

namespace ReinasRamas.Polinomio
open Finset Filter Topology ReinasFibras.Hoja ReinasFibras.Ramas
open ReinasDoble.Borde (coste)
open scoped Classical
noncomputable section

def tasa (r : ℕ) (q : ℝ) (j : ℕ) := ((j:ℝ)+1)^r * q^j
def precio (r : ℕ) (q : ℝ) := (∑' j, tasa r q j)^2

theorem suma (r : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (tasa r q) := by
  have g := summable_pow_mul_geometric_of_norm_lt_one r
    (show ‖q‖ < 1 by simpa [Real.norm_eq_abs,abs_of_pos hq] using hq')
  have g' := ((summable_nat_add_iff 1).mpr g).div_const q
  refine g'.congr fun j => ?_
  simp only [tasa,Nat.cast_add,Nat.cast_one,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hq.ne']

theorem uniforme {C ρ X Y a q U : ℝ} (hC : 0 ≤ C) (hx : 0 < X) (hy : X < Y)
    (hg : Y*ρ < 1) (ha : 1 < a) (hU : 0 < U) (hq : 0 < q)
    (hp : a*q < 1) (r : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : Fin s → Fin s → ℝ) (H : ℕ → ℝ),
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      Sucesion ((s:ℝ)/U^3) H →
      (∀ j, j ≤ s → bajo s C ρ Y X j →
        gasto D X j ≤ ((j:ℝ)+1)^r * majorada q ((s:ℝ)/U^3) H j) →
      prefijo D C ρ Y X ≤ precio r (a*q) := by
  filter_upwards [ventana ha hU ((coste C ρ Y + 1)/Real.log (Y/X)),eventually_gt_atTop 0]
    with s hs hs₀
  intro D H hf hc h hG
  have ht : 0 < (s:ℝ)/U^3 := by positivity
  have hq₀ := mul_pos (one_pos.trans ha) hq
  refine prefijoDeGrafos hs₀ hf hc ?_
  let S := (range (s+1)).filter (bajo s C ρ Y X)
  refine (sum_le_sum (s:=S) (g:=tasa r (a*q)) ?_).trans
    ((suma r hq₀ hp).sum_le_tsum S (fun i _ => by unfold tasa; positivity))
  intro j hj
  obtain ⟨hj',hb⟩ := mem_filter.mp hj
  have hj'' := Nat.le_of_lt_succ (mem_range.mp hj')
  have hd := (Nat.cast_le.mpr (gradoIncluye hx hy hj'' hb) : (j:ℝ) ≤ _).trans
    (gradoMenor s hC hx hy hg)
  exact (hG j hj'' hb).trans (mul_le_mul_of_nonneg_left
    (geometrica h ha ht hq.le (hs j hd)) (by positivity))

end
end ReinasRamas.Polinomio
