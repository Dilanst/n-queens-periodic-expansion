import ReinasInserta

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Una dirección por coeficiente completo, incluso si el coeficiente se anula. -/
def orienta (z : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun w := (w/z).re * ‖z‖
  map_add' := by intro x y; simp [add_div, add_mul]
  map_smul' := by intro r x; simp [Complex.real_smul, mul_div_assoc, mul_assoc]

theorem orienta_self (z : ℂ) : orienta z z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · change (z/z).re * ‖z‖ = _
    rw [div_self hz, Complex.one_re, one_mul]

theorem orienta_le (z w : ℂ) : |orienta z w| ≤ ‖w‖ := by
  change |(w/z).re * ‖z‖| ≤ _
  rw [abs_mul, abs_norm]
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg z)).trans ?_
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- Generación de sumas de productos de inserciones, con sus signos y fases. -/
inductive PaqueteC (N : ℕ) : ℝ → (ℝ → ℂ) → (ℕ → ℂ) → Prop where
  | constante (z : ℂ) : PaqueteC N ‖z‖ (fun _ => z) (fun k => if k = 0 then z else 0)
  | inserta {B F c} (h : ℕ) (hh : h ≤ N) (q : PaqueteC N B F c) :
      PaqueteC N (2^h*B) (fun u => insercion h u • F u)
        (fun k => ∑ i ∈ range (k+1), coefIns h i • c (k-i))
  | suma {B D F G c d} (h : PaqueteC N B F c) (h' : PaqueteC N D G d) :
      PaqueteC N (B+D) (fun u => F u + G u) (fun k => c k + d k)
  | mayor {B D F c} (h : PaqueteC N B F c) (h' : B ≤ D) : PaqueteC N D F c

theorem proyecta {N : ℕ} {B : ℝ} {F : ℝ → ℂ} {c : ℕ → ℂ}
    (p : PaqueteC N B F c) (z : ℂ) :
    Paquete N B (fun u => orienta z (F u)) (fun i => orienta z (c i)) := by
  induction p with
  | constante w =>
    simpa [apply_ite (orienta z)] using
      (Paquete.constante (N := N) (orienta z w)).mayor (orienta_le z w)
  | inserta h hh q ih => simpa only [map_smul, map_sum, smul_eq_mul, mul_comm] using adjuntaIns ih hh
  | suma h h' ih ih' => simpa only [map_add] using ih.suma ih'
  | mayor h h' ih => exact ih.mayor h'

theorem paqueteSuma {ι : Type} {N : ℕ} {B : ι → ℝ} {F : ι → ℝ → ℂ} {c : ι → ℕ → ℂ}
    (t : Finset ι) (ht : ∀ i ∈ t, PaqueteC N (B i) (F i) (c i)) :
    PaqueteC N (∑ i ∈ t, B i) (fun u => ∑ i ∈ t, F i u) (fun k => ∑ i ∈ t, c i k) := by
  induction t using Finset.induction_on with
  | empty => simpa using PaqueteC.constante (N := N) 0
  | @insert i t hi ih =>
    simpa only [sum_insert hi] using
      (ht i (mem_insert_self _ _)).suma (ih fun j hj => ht j (mem_insert_of_mem hj))

def IdentidadRectangulo (N J : ℕ) (r s : ℝ) (c : ℕ → ℂ) (F : ℕ → ℝ → ℂ)
    (g R : ℕ → ℕ → ℂ) : Prop :=
  ∀ a < N, ((2*r)^(a+1)) • c a =
    (F a (1/s) - ∑ k ∈ range (gradoAux N J+1), ((1/s)^k) • g a k) +
      ∑ i ∈ range (costeMax N J-J), R i a

theorem recorteFirmado {N J : ℕ} {r s A : ℝ} {c : ℕ → ℂ} {F : ℕ → ℝ → ℂ}
    {g R : ℕ → ℕ → ℂ}
    (hp : ∀ a < N, PaqueteC N ((s/2)^(a+1)) (F a) (g a))
    (hr : ∀ i < costeMax N J-J, (∑ a ∈ range N, ‖R i a‖) ≤ mayorante A s (J+1+i))
    (he : IdentidadRectangulo N J r s c F g R) :
    Recorte N J A s (fun a => ‖c a‖ * (2*r)^(a+1)) := by
  refine ⟨fun a u => orienta (c a) (F a u), fun a k => orienta (c a) (g a k),
    fun i a => orienta (c a) (R i a), fun a ha => proyecta (hp a ha) _, ?_, ?_⟩
  · intro i hi
    exact le_trans (sum_le_sum fun a _ => orienta_le (c a) (R i a)) (hr i hi)
  · intro a ha
    simpa only [map_add, map_sub, map_sum, map_smul, smul_eq_mul, orienta_self, residuo,
      mul_comm] using congrArg (orienta (c a)) (he a ha)

end
end ReinasRecorte
