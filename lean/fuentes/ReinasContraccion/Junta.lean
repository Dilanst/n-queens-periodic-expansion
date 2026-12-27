import ReinasContraccion.Centro
import ReinasContraccion.Id
import ReinasContraccion.Soportes
import ReinasContraccion.Numeracion
import ReinasContraccion.Reindexa

/-! Reunión de todos los emparejamientos. Cada margen se usa únicamente
para la desaparición de la traslación lineal. -/
namespace ReinasContraccion.Junta
open Finset ReinasTransferencias ReinasCatalogo ReinasCatalogo.Masa
open Centro Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

theorem anterior (n : ℕ) : ((n:ℂ)+1) * a (n+1) + a n = previo n := by
  cases n with
  | zero => simp [a,previo]
  | succ n =>
    rw [show ((n+1:ℕ):ℂ)+1 = (n:ℂ)+2 by push_cast;ring, recur]
    simp [previo]

theorem sig (n : ℕ) : g (n+1) = a n + a (n+1) := by simp [g,previo]

theorem relacion (n : ℕ) : ((n:ℂ)+3)*g (n+3) + ((n:ℂ)+2)*g (n+2) = g n := by
  have h2 : ((n:ℂ)+3) * a (n+3) + a (n+2) = a (n+1) := by
    have h := recur (n+1)
    rw [show ((n+1:ℕ):ℂ)+2 = (n:ℂ)+3 by push_cast;ring] at h
    exact h
  rw [sig (n+2),sig (n+1)]
  calc
    _ = (((n:ℂ)+3)*a (n+3)+a (n+2)-a (n+1)) +
        2 * (((n:ℂ)+2)*a (n+2)+a (n+1)-a n) +
        (((n:ℂ)+1)*a (n+1)+a n) + a n := by ring
    _ = _ := by rw [h2,recur,anterior,g]; ring

theorem coeficiente (n : ℕ) : Piernas.coef n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Piernas.coef,g,previo,a]
    | 1 => norm_num [Piernas.coef,g,previo,a]
    | 2 => norm_num [Piernas.coef,g,previo,a]
    | m+3 =>
      have h := Piernas.ecuacion m
      rw [ih m (by omega),ih (m+2) (by omega),← relacion m] at h
      exact mul_left_cancel₀
        (by exact_mod_cast (show m+3 ≠ 0 by omega) : (m:ℂ)+3 ≠ 0) (add_right_cancel h)

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

theorem capa (j p : ℕ) :
    Reindexa.todas Y j p =
    ∑ u ∈ Centro.nivel (Lado k) (2*p), (∏ i, g (u.count i)) * Soportes.campo Y j u := by
  have h := Numeracion.ordenada p (Soportes.campo Y j)
  simp_rw [coeficiente] at h
  unfold Numeracion.nivel at h
  unfold Centro.nivel
  rw [← h]
  unfold Reindexa.todas Reindexa.aporte
  refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
  have hc : (univ : Finset (Fin (2*p))).card = 2*p := by simp
  rw [Id.completa Y j _ p _ hc]
  unfold Id.H Soportes.campo Inversa.H
  rw [Multiset.card_map,← Finset.card_def,hc,Nat.mul_div_cancel_left p (by omega : 0 < 2)]

theorem identidad (hf : ∀ i, ∑ t, Y i t = 1) (hc : ∀ t, ∑ i, Y i t = 1)
    (j : ℕ) : Wick.finito Y (Wick.escalar Y) j = Wick.desnudo Y j := by
  rw [Reindexa.uniforme,Soportes.reconstruye,← Global.conjunto j _ (Soportes.lineal Y hf hc j)
    (Soportes.grande Y j) (Soportes.impar Y j)]
  exact sum_congr rfl fun p _ => capa Y j p

theorem algebraica : Wick.Algebraica := by
  intro k Y hf hc j _
  exact identidad Y hf hc j

theorem desdeCuatro : ReinasNudos.Matriz.DesdeCuatro :=
  Wick.transferencia.mpr algebraica

open Filter

/-- La comparación algebraica ya no forma parte de las hipótesis sobre la máscara. -/
theorem gamma {C σ : ℝ} (hC : 1 ≤ C) (hs : σ < 1) :
    ∃ t B d : ℝ, 0 < t ∧ 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Fin s × Fin s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ) (ζ : ℝ), ζ ≤ t → ReinasNexos.Escala.Equilibrio T C σ M u v →
          ReinasFisica.Enlace.Fisica T M C σ ζ B d ∧ ReinasRetorno.Menores.HayCarta T M ζ B d := by
  obtain ⟨t,B,d,ht,hB,hd,h⟩ := ReinasTransferencias.Union.transferencia hC hs
  refine ⟨t,B,d,ht,hB,hd,?_⟩
  filter_upwards [h] with s h
  exact fun T M u v ζ hz he => h T M u v ζ hz he desdeCuatro

/-- El mismo umbral y los mismos coeficientes sirven para todos los
subconjuntos de cada cara admisible de la máscara física. -/
theorem menores {C σ : ℝ} (hC : 1 ≤ C) (hs : σ < 1) :
    ∃ ζ B d : ℝ, 0 < ζ ∧ 0 < B ∧ 0 < d ∧ 2*d*ζ ≤ 1 ∧
      ∀ᶠ s : ℕ in atTop, ∀ (A : Finset (Fin s × Fin s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ), ReinasNexos.Escala.Equilibrio A C σ M u v →
        ∀ T ⊆ A, ReinasExtraccion.ejesLibres T → (T.card:ℝ) < ζ*s → 3 ≤ T.card →
          ReinasTerna.Borrado.Aproxima T
            (fun R => Real.log (ReinasRetorno.Menores.normal M R)) B d s := by
  obtain ⟨t,B,d,ht,hB,hd,h⟩ := gamma hC hs
  let ζ := min t (1/(2*d))
  have hζ : 0 < ζ := lt_min ht (by positivity)
  have hz : 2*d*ζ ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < 2*d)).mp (min_le_right t _)
  refine ⟨ζ,2*(4*B),d,hζ,by positivity,hd,hz,?_⟩
  filter_upwards [h, ReinasRetorno.Menores.umbral B hd] with s hm htam
  intro A M u v he T ha hlib hc hn
  have hcarta := (hm A M u v ζ (min_le_left _ _) he).2
  exact ReinasRetorno.Menores.aprox he hcarta htam hB.le hd hz ha hlib hc hn

end
end ReinasContraccion.Junta

