import ReinasEtiquetas.Comun
import Mathlib.Combinatorics.Enumerative.Composition

/-! Suma con patas numeradas del lema gamma, artículo 6.
La recursión distingue la pata menor. El segundo extremo puede pertenecer
al mismo bloque. El factor de supervivencia entra una vez por bloque. -/
namespace ReinasCatalogo.Piernas
open Finset ReinasEtiquetas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2500

/-- Coeficientes de (1+t) exp(-t + t²/2), por (1+t)g' = t²g. -/
def coef : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n+3 => (coef n - ((n:ℂ)+2)*coef (n+2)) / ((n:ℂ)+3)

theorem ecuacion (n : ℕ) :
    ((n:ℂ)+3) * coef (n+3) + ((n:ℂ)+2) * coef (n+2) = coef n := by
  have h : ((n:ℂ)+3) ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  rw [coef, mul_div_cancel₀ _ h]
  ring

theorem coef_le (n : ℕ) : ‖coef n‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [coef]
    | j+3 =>
      have h2 : ‖(j:ℂ)+2‖ = (j:ℝ)+2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : ‖(j:ℂ)+3‖ = (j:ℝ)+3 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [coef, norm_div, h3, div_le_iff₀ (by positivity)]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,h2]
      nlinarith [ih j (by omega),ih (j+2) (by omega)]

variable {R ι : Type} [CommRing R] [Algebra ℂ R] [Fintype ι] {d : ℕ}

/-- Suma de Wick. Cada enlace consume dos patas distintas. -/
def wick (F : Fin d → Fin d → R) : ℕ → Finset (Fin d) → R
  | 0, _ => 1
  | p+1, u => if h : u.Nonempty then
      let i := u.min' h
      ∑ j ∈ u.erase i, F i j * wick F p ((u.erase i).erase j)
    else 0

theorem cotaWick (F : Fin d → Fin d → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖F i j‖ ≤ B) (p : ℕ) (u : Finset (Fin d)) :
    ‖wick F p u‖ ≤ ((d:ℝ)*B)^p := by
  induction p generalizing u with
  | zero => simp [wick]
  | succ p ih =>
    rw [wick]
    split
    · rename_i hu
      let i := u.min' hu
      have hc : ((u.erase i).card : ℝ) ≤ d := by
        exact_mod_cast (card_le_univ _).trans (by simp)
      calc
        _ ≤ ∑ _j ∈ u.erase i, B * ((d:ℝ)*B)^p :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul (h i j) (ih _) (norm_nonneg _) hB)
        _ = ((u.erase i).card:ℝ) * (B * ((d:ℝ)*B)^p) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (d:ℝ) * (B * ((d:ℝ)*B)^p) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    · rw [norm_zero]; positivity

def grados (p v : ℕ) : Finset (Composition (2*p)) :=
  univ.filter (fun c => c.length = v ∧ ∀ i, 3 ≤ c.blocksFun i)

def etiquetas (ι : Type) [Fintype ι] (v : ℕ) : Finset (Fin v → ι) :=
  univ.filter Function.Injective

def vertice (w : ι → R) (c : Composition d) (f : Fin c.length → ι) :=
  ∏ i, w (f i) * algebraMap ℂ R (coef (c.blocksFun i))

def junta (w : ι → R) (K : ι → ι → R) (p : ℕ) (c : Composition (2*p)) :=
  ∑ f ∈ etiquetas ι c.length, vertice w c f *
    wick (fun i j => K (f (c.index i)) (f (c.index j))) p univ

def V (w : ι → R) (K : ι → ι → R) (l v : ℕ) :=
  algebraMap ℂ R ((v.factorial : ℂ)⁻¹) *
    ∑ c ∈ grados (v+l) v, junta w K (v+l) c

def S (w : ι → R) (K : ι → ι → R) (d₀ : R) (q : ℕ) :=
  d₀ * (1 + ∑ i ∈ range q, ∑ j ∈ range (2*(i+1)), V w K (i+1) (j+1))

theorem longitud {p v : ℕ} {c : Composition (2*p)} (h : c ∈ grados p v) :
    3*v ≤ 2*p := by
  obtain ⟨hv,hi⟩ := (mem_filter.mp h).2
  have hh := sum_le_sum (s:=univ) fun i _ => hi i
  simpa [c.sum_blocksFun,hv,Nat.mul_comm] using hh

theorem cantidad (p v : ℕ) : ((grados p v).card : ℝ) ≤ 4^p := by
  have h : (grados p v).card ≤ 4^p := by
    apply (card_le_univ _).trans
    rw [composition_card,show 4 = 2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact_mod_cast h

theorem etiquetas_le (w : ι → ℂ) (v : ℕ) :
    (∑ f ∈ etiquetas ι v, ∏ i, ‖w (f i)‖) ≤ (∑ i, ‖w i‖)^v := by
  rw [sum_pow']
  apply sum_le_sum_of_subset_of_nonneg
  · intro x _
    simp
  · intro x _ _
    exact prod_nonneg fun _ _ => norm_nonneg _

omit [Fintype ι] in
theorem vertice_le (w : ι → ℂ) (c : Composition d) (f : Fin c.length → ι) :
    ‖vertice w c f‖ ≤ ∏ i, ‖w (f i)‖ := by
  unfold vertice
  rw [norm_prod]
  apply prod_le_prod (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_mul,Algebra.id.map_eq_id]
  exact mul_le_of_le_one_right (norm_nonneg _) (coef_le _)

theorem junta_le (w : ι → ℂ) (K : ι → ι → ℂ) (p : ℕ) (c : Composition (2*p))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖K i j‖ ≤ B) :
    ‖junta w K p c‖ ≤ (∑ i, ‖w i‖)^c.length * ((2*p:ℕ)*B)^p := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (etiquetas_le w _) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro f _
  rw [norm_mul]
  exact mul_le_mul (vertice_le _ _ _)
    (cotaWick _ hB (fun _ _ => h _ _) _ _) (norm_nonneg _)
    (prod_nonneg fun _ _ => norm_nonneg _)

theorem grupo_le (w : ι → ℂ) (K : ι → ι → ℂ) (l v m : ℕ)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hw : ∑ i, ‖w i‖ ≤ B*m)
    (h : ∀ i j, ‖K i j‖ ≤ C/m) :
    ‖V w K l v‖ ≤ Exceso.grupo (8*B*C) m l v := by
  let p := v+l
  have hB' : 0 ≤ B := le_trans zero_le_one hB
  have h₁ : ‖∑ c ∈ grados p v, junta w K p c‖ ≤
      (4:ℝ)^p * ((B*m)^v * ((2*p:ℕ)*(C/m))^p) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (cantidad p v) (by positivity))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro c hc
    apply (junta_le w K p c (by positivity : 0 ≤ C/m) h).trans
    rw [(mem_filter.mp hc).2.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hw _) (by positivity)
  unfold V
  rw [norm_mul,Algebra.id.map_eq_id,RingHom.id_apply,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((v.factorial:ℝ))⁻¹)).trans
  unfold Exceso.grupo
  have h₂ : B^v ≤ B^p := pow_le_pow_right₀ hB (Nat.le_add_right _ _)
  rw [mul_pow B]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (m:ℝ)^v))
        (by positivity : 0 ≤ ((2*p:ℕ)*(C/m))^p))
      (by positivity : 0 ≤ (4:ℝ)^p))
    (by positivity : 0 ≤ ((v.factorial:ℝ))⁻¹)).trans
  change _ ≤ (m:ℝ)^v / v.factorial * (8*B*C*(p:ℝ)/m)^p
  push_cast
  rw [show (8:ℝ) = 4*2 by norm_num]
  simp only [div_eq_mul_inv,mul_pow]
  exact le_of_eq (by ring)

theorem acopla (w : ι → ℂ) (K : ι → ι → ℂ) (d₀ : ℂ) (q m : ℕ)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hw : ∑ i, ‖w i‖ ≤ B*m)
    (h : ∀ i j, ‖K i j‖ ≤ C/m) :
    Exceso.acopla m q (8*B*C) d₀ (S w K d₀ q) :=
  ⟨V w K, rfl, fun l _ _ v _ _ => grupo_le w K l v m hB hC hw h⟩

end
end ReinasCatalogo.Piernas
