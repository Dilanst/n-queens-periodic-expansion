import ReinasCierreDos
import ReinasC2Paso.Punto

/-! Controles del polinomio por familia. La aproximación del menor por Ψ
alcanza únicamente las familias para las que se proporciona esa aproximación.
Para evaluar el polinomio en el resto no hace falta definir Ψ. -/
namespace ReinasC2Paso.Cola
open Finset Filter Topology ReinasUnion.Norma
open ReinasCierreDos
open ReinasCierreDos.Centrado (desvio media)
open ReinasCierreDos.Media (polinomio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2700

variable {s : ℕ} {κ ι τ : Type} [Fintype τ]
  (A : Finset κ) (r : κ → Fin s) (d : ℕ)
  (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι) (T : ι → τ → ℝ)
  (H : Finset ι)

def volumen := ∑ j, precio A r d (desvio D W L T H j)

theorem volumen_le :
    volumen A r d D W L T H ≤
      (∑ j, precio A r d (media D W L T j)) + ∑ i ∈ H, ∑ j, |T i j| := by
  rw [add_comm,sum_comm (s:=H),← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have ht := triangular A r d (fun _ => ∑ i ∈ H, T i j) (media D W L T j) (-1)
  rw [Centrado.cte,abs_neg,abs_one,one_mul] at ht
  simp only [neg_one_mul,← sub_eq_add_neg] at ht
  exact ht.trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)

def Mayor (a : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ) (x : ℕ → ℝ) (R B : ℝ) : Prop :=
  (∀ l, 2 ≤ l → 0 ≤ x l ∧ ∀ i, precio A r d (a l i) ≤ x l) ∧
    ∀ n, (∑ l ∈ Icc 2 n, x l * R^l) ≤ B

def termino (a : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ) (l : ℕ) (Y : Finset κ) :=
  ∑ i, a l i Y * ∏ j, desvio D W L T H (i j) Y

theorem noNeg : 0 ≤ volumen A r d D W L T H :=
  sum_nonneg fun _ _ => pago _ _ _ _

/-- Al sumar sobre las palabras se obtiene una potencia de la suma de
precios de las coordenadas. La constante no depende de la dimensión. -/
theorem palabras (l : ℕ) :
    (∑ i : Fin l → τ, precio A r d (fun Y => ∏ j, desvio D W L T H (i j) Y)) ≤
      volumen A r d D W L T H ^ l := by
  calc
    _ ≤ ∑ i : Fin l → τ, ∏ j, precio A r d (desvio D W L T H (i j)) :=
      sum_le_sum fun i _ => Media.acumulado A r d (fun j => desvio D W L T H (i j)) univ
    _ = _ := by
      have he := Fintype.prod_sum (κ:=fun _ : Fin l => τ)
        (fun _ j => precio A r d (desvio D W L T H j))
      simpa only [prod_const,card_univ,Fintype.card_fin,volumen] using he.symm

variable {A r d D W L T H}
  {a : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ} {x : ℕ → ℝ} {Ψ : Finset κ → ℝ}
  {l n p : ℕ} {R B C m : ℝ}

theorem grado (hx : 0 ≤ x l) (ha : ∀ i, precio A r d (a l i) ≤ x l) :
    precio A r d (termino D W L T H a l) ≤ x l * volumen A r d D W L T H ^ l := by
  exact (Taylor.pareja A r d univ (a l)
    (fun i Y => ∏ j, desvio D W L T H (i j) Y) (fun i _ => ha i)).trans
      (mul_le_mul_of_nonneg_left (palabras A r d D W L T H l) hx)

theorem parcial (hR : 0 ≤ R) (hm : Mayor A r d a x R B)
    (hc : volumen A r d D W L T H ≤ R/2) (hp : p ≤ n) :
    precio A r d (fun Y => polinomio D W L T n a H Y - polinomio D W L T p a H Y) ≤
      (1/2:ℝ)^(p+1) * B := by
  let I := Icc 2 n \ Icc 2 p
  have hs : Icc 2 p ⊆ Icc 2 n := fun i hi =>
    mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hp⟩
  have he : (fun Y => polinomio D W L T n a H Y - polinomio D W L T p a H Y) =
      fun Y => ∑ l ∈ I, termino D W L T H a l Y := by
    funext Y
    unfold polinomio
    rw [add_sub_add_left_eq_sub]
    exact (eq_sub_iff_add_eq.mpr (sum_sdiff hs)).symm
  rw [he]
  have hI : (∑ l ∈ I, x l * R^l) ≤ B := by
    refine le_trans ?_ (hm.2 n)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun l hl _ =>
      mul_nonneg (hm.1 l (mem_Icc.mp hl).1).1 (pow_nonneg hR _))
  refine (Taylor.suma A r d I (termino D W L T H a)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hI (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨hln,hlp⟩ := mem_sdiff.mp hl
  have hl₂ := (mem_Icc.mp hln).1
  have hlt : p+1 ≤ l := Nat.lt_of_not_ge (fun h => hlp (mem_Icc.mpr ⟨hl₂,h⟩))
  obtain ⟨hx,ha⟩ := hm.1 l hl₂
  refine (grado hx ha).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (noNeg A r d D W L T H) hc l) hx).trans ?_
  rw [show R/2 = (1/2:ℝ)*R by ring,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt) (mul_nonneg hx (pow_nonneg hR l))

/-- Se aplica sólo en familias con radio suficiente y convergencia en
las caras del cubo. No presupone una cota para el error del menor. -/
theorem corta (p : ℕ) (hR : 0 ≤ R) (hm : Mayor A r d a x R B)
    (hc : volumen A r d D W L T H ≤ R/2)
    (hlim : ∀ Y ⊆ A, Tendsto (fun n => polinomio D W L T n a H Y) atTop (𝓝 (Ψ Y))) :
    precio A r d (fun Y => Ψ Y - polinomio D W L T p a H Y) ≤ (1/2:ℝ)^(p+1) * B := by
  have ht := Punto.limite (A:=A) (r:=r) (d:=d)
    (f:=fun n Y => polinomio D W L T n a H Y - polinomio D W L T p a H Y)
    (g:=fun Y => Ψ Y - polinomio D W L T p a H Y)
    (fun Y hy => (hlim Y hy).sub tendsto_const_nhds)
  exact le_of_tendsto ht ((eventually_ge_atTop p).mono fun _ hn => parcial hR hm hc hn)

theorem larga (p : ℕ)
    (ha : ∀ l ∈ Icc 2 p, 0 ≤ x l ∧ (l.factorial:ℝ) * x l ≤ 1 ∧
      ∀ i, precio A r d (a l i) ≤ x l) :
    precio A r d (polinomio D W L T p a H) ≤ Real.exp (volumen A r d D W L T H) := by
  let V := volumen A r d D W L T H
  have hv : 0 ≤ V := noNeg _ _ _ _ _ _ _ _
  have hg : precio A r d (fun Y => ∑ l ∈ Icc 2 p, termino D W L T H a l Y) ≤
      ∑ l ∈ Icc 2 p, V^l / l.factorial := by
    refine (Taylor.suma A r d _ (termino D W L T H a)).trans ?_
    refine sum_le_sum fun l hl => ?_
    obtain ⟨hx,hf,hi⟩ := ha l hl
    refine (grado hx hi).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    change x l * V^l * (l.factorial:ℝ) ≤ V^l
    rw [mul_comm _ (l.factorial:ℝ),← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hv _) hf
  have hsub : insert 0 (Icc 2 p) ⊆ range (p+1) := by
    intro l hl
    rcases mem_insert.mp hl with e|hl
    · subst l; simp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hl).2)
  have hb := (sum_le_sum_of_subset_of_nonneg (f:=fun l => V^l / l.factorial) hsub
    (fun _ _ _ => by positivity)).trans (Real.sum_le_exp_of_nonneg hv _)
  rw [sum_insert (by simp : 0 ∉ Icc 2 p),pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at hb
  refine (Centrado.pega A r d (fun _ => 1)
    (fun Y => ∑ l ∈ Icc 2 p, termino D W L T H a l Y)).trans ?_
  rw [Centrado.cte,abs_one]
  exact (add_le_add le_rfl hg).trans hb

/-- El mismo corte que permite la contracción de los momentos basta
para la cota factorial de los coeficientes retenidos. -/
theorem factorial (hl : 0 < l) (hlp : l ≤ p) (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m)
    (hx : x l * Real.sqrt (m*l)^l ≤ Real.exp (C*l)) :
    (l.factorial:ℝ) * x l ≤ 1 := by
  have hf : (l.factorial:ℝ) ≤ (l:ℝ)^l := by exact_mod_cast Nat.factorial_le_pow l
  have h₁ : (Real.exp C)^2 * l ≤ m := by
    have he : Real.exp C ^ 2 ≤ 4 * Real.exp (C+1)^2 := by
      refine (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (show C ≤ C+1 by linarith)) 2).trans ?_
      exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    have hl' : (l:ℝ) ≤ B+p :=
      (Nat.cast_le.mpr hlp).trans (le_add_of_nonneg_left hB)
    exact (mul_le_mul he hl' (Nat.cast_nonneg _) (by positivity)).trans hp
  have h₂ : (l:ℝ) * Real.exp C ≤ Real.sqrt (m*l) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    exact le_trans (le_of_eq (by ring :
      (l:ℝ)^2 * Real.exp C^2 = (Real.exp C^2 * l) * l))
      (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt (m*l)^l)
  rw [one_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [mul_comm C,Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h₂ _)

theorem largaTaylor (p : ℕ) (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m)
    (ha : ∀ l ∈ Icc 2 p, 0 ≤ x l ∧ x l * Real.sqrt (m*l)^l ≤ Real.exp (C*l) ∧
      ∀ i, precio A r d (a l i) ≤ x l) :
    precio A r d (polinomio D W L T p a H) ≤ Real.exp (volumen A r d D W L T H) := by
  refine larga (x:=x) p ?_
  intro l hl
  obtain ⟨hx,hc,hi⟩ := ha l hl
  exact ⟨hx,factorial (by have := (mem_Icc.mp hl).1; omega) (mem_Icc.mp hl).2 hm hB hp hc,hi⟩

/-- En el radio exp(-c)√(ml), basta el mayorante de la serie.
La reducción del radio se absorbe en la constante del exponente. -/
theorem coeficientes (p : ℕ) (hm : 0 ≤ m) {c : ℝ}
    (h : ∀ l ∈ Icc 2 p, Mayor A r d a x
      (Real.exp (-c) * Real.sqrt (m*l)) (Real.exp (C*l))) :
    ∀ l ∈ Icc 2 p, 0 ≤ x l ∧ x l * Real.sqrt (m*l)^l ≤ Real.exp ((C+c)*l) ∧
      ∀ i, precio A r d (a l i) ≤ x l := by
  intro l hl
  obtain ⟨hx,ha⟩ := (h l hl).1 l (mem_Icc.mp hl).1
  refine ⟨hx,?_,ha⟩
  have hs : 0 ≤ Real.sqrt (m*l) := by
    rw [Real.sqrt_mul hm]
    positivity
  have hh : x l * (Real.exp (-c) * Real.sqrt (m*l))^l ≤ Real.exp (C*l) := by
    refine le_trans ?_ ((h l hl).2 p)
    exact single_le_sum (fun j hj => mul_nonneg ((h l hl).1 j (mem_Icc.mp hj).1).1
      (pow_nonneg (mul_nonneg (Real.exp_pos _).le hs) j)) hl
  apply le_of_mul_le_mul_left _ (pow_pos (Real.exp_pos (-c)) l)
  rw [mul_pow,mul_left_comm] at hh
  refine hh.trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

end
end ReinasC2Paso.Cola

