import ReinasCierreDos
import Mathlib.Analysis.SpecificLimits.Basic

/-! Un único punto fijo simultáneo en el cubo de activaciones.
El precio sólo distingue los valores en caras de A. Se toma el límite
precisamente en esas caras, sin exigir control de una extensión arbitraria. -/
namespace ReinasC2Paso.Punto
open Finset Filter Topology ReinasInserta
open ReinasUnion.Norma
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s : ℕ} {κ τ : Type} [Fintype τ]
variable {A : Finset κ} {r : κ → Fin s} {d : ℕ}

abbrev Campo (τ κ : Type) := τ → Finset κ → ℝ

def Bola (A : Finset κ) (r : κ → Fin s) (d : ℕ) (x : Campo τ κ) : Prop :=
  ∀ a, precio A r d (x a) ≤ 1

def Cerca (A : Finset κ) (r : κ → Fin s) (d : ℕ) (x y : Campo τ κ) (c : ℝ) : Prop :=
  ∀ a, precio A r d (fun Y => y a Y - x a Y) ≤ c

def fijoEn (A : Finset κ) (F : Campo τ κ → Campo τ κ) (x : Campo τ κ) : Prop :=
  ∀ a, ∀ Y ⊆ A, F x a Y = x a Y

theorem limite {f : ℕ → Finset κ → ℝ} {g : Finset κ → ℝ}
    (h : ∀ Y ⊆ A, Tendsto (fun k => f k Y) atTop (𝓝 (g Y))) :
    Tendsto (fun k => precio A r d (f k)) atTop (𝓝 (precio A r d g)) := by
  have hu (U : Finset κ) (hU : U ∈ A.powerset) :
      Tendsto (fun k => diferenciaActiva (f k) U) atTop (𝓝 (diferenciaActiva g U)) := by
    unfold diferenciaActiva
    exact tendsto_finset_sum _ fun Y hY =>
      (h Y ((mem_powerset.mp hY).trans (mem_powerset.mp hU))).const_mul _
  unfold precio
  exact tendsto_finset_sum _ fun U hU => (hu U hU).abs.const_mul _

def paso (F : Campo τ κ → Campo τ κ) : ℕ → Campo τ κ
  | 0 => fun _ _ => 0
  | k+1 => F (paso F k)

variable (F : Campo τ κ → Campo τ κ)
  (cierra : ∀ x, Bola A r d x → Bola A r d (F x))
  (contrae : ∀ x y, Bola A r d x → Bola A r d y →
    ∀ δ, 0 ≤ δ → Cerca A r d x y δ → Cerca A r d (F x) (F y) (δ/2))

include cierra in
theorem dentro (k : ℕ) : Bola A r d (paso F k) := by
  induction k with
  | zero => intro a; simp [paso,precio,diferenciaActiva]
  | succ k hk => exact cierra _ hk

include cierra contrae in
theorem reduccion (k : ℕ) : Cerca A r d (paso F k) (paso F (k+1)) ((1/2:ℝ)^k) := by
  induction k with
  | zero =>
    intro a
    simpa [paso] using dentro F cierra 1 a
  | succ k hk =>
    rw [pow_succ,← div_eq_mul_one_div]
    exact contrae _ _ (dentro F cierra k) (dentro F cierra (k+1)) _ (by positivity) hk

include cierra contrae in
theorem limiteCaras :
    ∃ x : Campo τ κ, ∀ a, ∀ Y ⊆ A,
      Tendsto (fun k => paso F k a Y) atTop (𝓝 (x a Y)) := by
  have hp (a : τ) (Y : Finset κ) :
      ∃ z : ℝ, Y ⊆ A → Tendsto (fun k => paso F k a Y) atTop (𝓝 z) := by
    by_cases hy : Y ⊆ A
    · have hc : CauchySeq (fun k => paso F k a Y) := by
        apply cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
        intro k
        rw [dist_comm,Real.dist_eq,one_mul]
        exact (evalua A r d (fun Z => paso F (k+1) a Z - paso F k a Z) hy).trans (reduccion F cierra contrae k a)
      obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose x hx using hp
  exact ⟨x,hx⟩

include cierra contrae in
theorem existe : ∃ x, Bola A r d x ∧ fijoEn A F x := by
  obtain ⟨x,hx⟩ := limiteCaras F cierra contrae
  have hbola : Bola A r d x := by
    intro a
    apply le_of_tendsto (limite (f:=fun k => paso F k a) (hx a))
    exact Eventually.of_forall fun k => dentro F cierra k a
  refine ⟨x,hbola,?_⟩
  let e (k : ℕ) (a : τ) := precio A r d (fun Y => x a Y - paso F k a Y)
  let b (k : ℕ) := ∑ a, e k a
  have hn (k a) : 0 ≤ e k a := pago _ _ _ _
  have h0 : Tendsto b atTop (𝓝 0) := by
    have hi (a : τ) : Tendsto (fun k => e k a) atTop (𝓝 0) := by
      have h := limite (A:=A) (r:=r) (d:=d)
        (f:=fun k Y => x a Y - paso F k a Y) (g:=fun Y => x a Y - x a Y)
        (fun Y hy => tendsto_const_nhds.sub (hx a Y hy))
      simpa [e,precio,diferenciaActiva] using h
    simpa only [sum_const_zero] using
      (tendsto_finset_sum (univ : Finset τ) (fun a _ => hi a))
  have hg (k : ℕ) : Cerca A r d (paso F k) x (b k) :=
    fun a => single_le_sum (fun j _ => hn k j) (mem_univ a)
  intro a Y hY
  have hh : Tendsto (fun k => F x a Y - paso F (k+1) a Y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun k => b k / 2) atTop (𝓝 0) := by simpa using h0.div_const 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
    · rw [Real.norm_eq_abs]
      exact (evalua A r d (fun Z => F x a Z - F (paso F k) a Z) hY).trans
        (contrae _ _ (dentro F cierra k) hbola (b k)
          (sum_nonneg fun j _ => hn k j) (hg k) a)

  have hc : Tendsto (fun k => F x a Y - paso F (k+1) a Y) atTop (𝓝 (F x a Y - x a Y)) :=
    tendsto_const_nhds.sub ((hx a Y hY).comp (tendsto_add_atTop_nat 1))
  exact sub_eq_zero.mp (tendsto_nhds_unique hc hh)

end
end ReinasC2Paso.Punto
