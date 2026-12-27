import Elemental
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Lo que hace falta del enunciado elemental, sin el proyecto: el punto estacionario interior es el único
maximizador, y det(S+E) es el producto de los valores propios no nulos. -/
namespace Elemental
open Finset Matrix
noncomputable section

def phi (x : ℝ) : ℝ := -x * Real.log x + 3 * (1 - x) * Real.log (1 - x)

theorem derivaPhi {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt phi (-Real.log x - 3 * Real.log (1 - x) - 4) x := by
  have a := (hasDerivAt_id x).neg.mul (Real.hasDerivAt_log h0.ne')
  have b : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have c := (b.const_mul 3).mul (b.log (by linarith : (1:ℝ) - x ≠ 0))
  refine (a.add c).congr_deriv ?_
  have h2 : (1:ℝ) - x ≠ 0 := by linarith
  simp only [id]
  field_simp
  ring

theorem phiConcava : StrictConcaveOn ℝ (Set.Icc 0 (1/4)) phi := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) ?_ ?_
  · unfold phi
    refine ContinuousOn.add ?_ ?_
    · have : (fun x : ℝ => -x * Real.log x) = Real.negMulLog := rfl
      rw [this]; exact Real.continuous_negMulLog.continuousOn
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) ?_)
      intro x hx; have := hx.2; intro h; linarith
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(derivaPhi hx.1 (by linarith [hx.2])).deriv,(derivaPhi hy.1 (by linarith [hy.2])).deriv]
    have hx0 := hx.1; have hy4 := hy.2
    have h : x * (1-x)^3 < y * (1-y)^3 := by
      have hd : y*(1-y)^3 - x*(1-x)^3 = (y-x)*(1 - 3*(x+y) + 3*(x^2+x*y+y^2) - (x^3+x^2*y+x*y^2+y^3)) := by ring
      have hp : 0 < 1 - 3*(x+y) + 3*(x^2+x*y+y^2) - (x^3+x^2*y+x*y^2+y^3) := by
        nlinarith [mul_pos hx0 (hx0.trans hxy),mul_pos hx0 hx0,mul_pos (hx0.trans hxy) (hx0.trans hxy),
          mul_pos (sub_pos.mpr hy4) (sub_pos.mpr (hxy.trans hy4)),sq_nonneg (1/4-x),sq_nonneg (1/4-y),
          mul_pos (mul_pos hx0 (hx0.trans hxy)) (sub_pos.mpr hy4),
          mul_pos (mul_pos hx0 hx0) (sub_pos.mpr hy4),mul_pos (mul_pos hx0 hx0) (sub_pos.mpr (hxy.trans hy4)),
          mul_pos (mul_pos (hx0.trans hxy) (hx0.trans hxy)) (sub_pos.mpr hy4)]
      have := mul_pos (sub_pos.mpr hxy) hp
      linarith
    have l := Real.log_lt_log (by have : 0 < 1-x := by linarith
                                  positivity) h
    rw [Real.log_mul hx0.ne' (by have : 0 < 1-x := by linarith
                                 positivity),
      Real.log_mul (hx0.trans hxy).ne' (by have : 0 < 1-y := by linarith
                                           positivity),Real.log_pow,Real.log_pow] at l
    push_cast at l
    linarith

/-- La tangente queda por encima, con igualdad sólo en el punto. -/
theorem tangentePhi {a x : ℝ} (ha : 0 < a) (ha' : a < 1/4) (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    phi x ≤ phi a + (-Real.log a - 3*Real.log (1-a) - 4)*(x-a) ∧
    (phi x = phi a + (-Real.log a - 3*Real.log (1-a) - 4)*(x-a) → x = a) := by
  have hd := derivaPhi ha (by linarith)
  have ma : a ∈ Set.Icc (0:ℝ) (1/4) := ⟨ha.le,ha'.le⟩
  have mx : x ∈ Set.Icc (0:ℝ) (1/4) := ⟨hx,hx'⟩
  rcases lt_trichotomy x a with h | h | h
  · have := phiConcava.lt_slope_of_hasDerivAt mx ma h hd
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr h)] at this
    exact ⟨by nlinarith,fun e => by nlinarith⟩
  · subst h; simp
  · have := phiConcava.slope_lt_of_hasDerivAt ma mx h hd
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr h)] at this
    exact ⟨by nlinarith,fun e => by nlinarith⟩

theorem tangentePsi {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    -(y * Real.log y) ≤ -(b * Real.log b) + (-Real.log b - 1)*(y-b) := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp; nlinarith
  have := Real.log_le_sub_one_of_pos (div_pos hb h)
  rw [Real.log_div hb.ne' h.ne'] at this
  have h2 := mul_le_mul_of_nonneg_left this hy
  have h3 : y * (b/y - 1) = b - y := by field_simp
  rw [h3] at h2
  nlinarith

variable {n : ℕ}

open Classical in
def lee (x : Linea n → ℝ) (i j : Fin n) : ℝ := ∑ f, if toca f i j then x f else 0

theorem abreLee (x : Linea n → ℝ) (i j : Fin n) : lee x i j =
    x (.inl (.inl i)) + x (.inl (.inr j)) + x (.inr (.inl ⟨(i:ℤ)-j,by rw [mem_Ioo]; omega⟩)) +
      x (.inr (.inr ⟨(i:ℤ)+j,by rw [mem_Ico]; omega⟩)) := by
  classical
  unfold lee
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have h1 : (∑ r : Fin n, if toca (.inl (.inl r)) i j then x (.inl (.inl r)) else 0) = x (.inl (.inl i)) := by
    rw [sum_eq_single i]
    · exact if_pos rfl
    · intro r _ h; exact if_neg h
    · intro h; exact (h (mem_univ _)).elim
  have h2 : (∑ r : Fin n, if toca (.inl (.inr r)) i j then x (.inl (.inr r)) else 0) = x (.inl (.inr j)) := by
    rw [sum_eq_single j]
    · exact if_pos rfl
    · intro r _ h; exact if_neg h
    · intro h; exact (h (mem_univ _)).elim
  have h3 : (∑ d : {d : ℤ // d ∈ Ioo (-(n:ℤ)) n}, if toca (.inr (.inl d)) i j then x (.inr (.inl d)) else 0) =
      x (.inr (.inl ⟨(i:ℤ)-j,by rw [mem_Ioo]; omega⟩)) := by
    rw [sum_eq_single ⟨(i:ℤ)-j,by rw [mem_Ioo]; omega⟩]
    · exact if_pos rfl
    · intro r _ h; exact if_neg fun e => h (Subtype.ext e.symm)
    · intro h; exact (h (mem_univ _)).elim
  have h4 : (∑ d : {a : ℤ // a ∈ Ico (0:ℤ) (2*n-1)}, if toca (.inr (.inr d)) i j then
      x (.inr (.inr d)) else 0) =
      x (.inr (.inr ⟨(i:ℤ)+j,by rw [mem_Ico]; omega⟩)) := by
    rw [sum_eq_single ⟨(i:ℤ)+j,by rw [mem_Ico]; omega⟩]
    · exact if_pos rfl
    · intro r _ h; exact if_neg fun e => h (Subtype.ext e.symm)
    · intro h; exact (h (mem_univ _)).elim
  rw [h1,h2,h3,h4]
  ring

/-- Pasa de líneas a casillas. -/
theorem trueque (p : Fin n → Fin n → ℝ) (x : Linea n → ℝ) :
    ∑ f, x f * masa p f = ∑ i, ∑ j, p i j * lee x i j := by
  classical
  simp only [masa,lee,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun f _ => ?_
  split_ifs <;> ring

/-- Un punto interior y estacionario es maximizador, y es el único. -/
theorem maximoUnico {p : Fin n → Fin n → ℝ} (h : Admisible p) (hp : ∀ i j, 0 < p i j ∧ p i j < 1/4)
    (hv : ∀ o, 0 < vac p o) (w : Linea n → ℝ)
    (he : ∀ i j, Real.log (p i j) + 3*Real.log (1-p i j) = lee w i j)
    (ho : ∀ o, Real.log (vac p o) = w (.inr o)) :
    Maximo p ∧ ∀ q : Fin n → Fin n → ℝ, Maximo q → q = p := by
  have clave (q : Fin n → Fin n → ℝ) (hq : Admisible q) :
      H q = H p - ∑ i, ∑ j, (phi (p i j) + (-Real.log (p i j) - 3*Real.log (1-p i j) - 4)*(q i j-p i j)
          - phi (q i j)) - ∑ o, (-(vac p o * Real.log (vac p o)) +
            (-Real.log (vac p o) - 1)*(vac q o-vac p o) - -(vac q o * Real.log (vac q o))) := by
    have t (x : Linea n → ℝ) : ∑ o, x (.inr o) * (vac q o - vac p o) =
        -∑ i, ∑ j, (q i j - p i j) * lee x i j := by
      have a := trueque q x
      have b := trueque p x
      rw [Fintype.sum_sum_type] at a b
      simp only [hq.ejes,h.ejes] at a b
      have c : ∑ o, x (.inr o) * (vac q o - vac p o) =
          ∑ o, x (.inr o) * masa p (.inr o) - ∑ o, x (.inr o) * masa q (.inr o) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun o _ => by unfold vac; ring
      simp only [sub_mul,sum_sub_distrib]
      linarith
    have t1 := t w
    have t2 := t fun _ => 1
    have l1 (i j : Fin n) : lee (fun _ => 1) i j = 4 := by rw [abreLee]; norm_num
    simp only [l1,one_mul] at t2
    have c1 : ∑ i, ∑ j, (-Real.log (p i j) - 3*Real.log (1-p i j) - 4)*(q i j-p i j) =
        -∑ i, ∑ j, (q i j - p i j) * lee w i j - ∑ i, ∑ j, (q i j - p i j)*4 := by
      rw [← sum_neg_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← he]; ring
    have c2 : ∑ o, (-Real.log (vac p o) - 1)*(vac q o-vac p o) =
        -∑ o, w (.inr o)*(vac q o - vac p o) - ∑ o, (vac q o - vac p o) := by
      rw [← sum_neg_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun o _ => ?_
      rw [ho]; ring
    have hH (r : Fin n → Fin n → ℝ) : H r = ∑ i, ∑ j, phi (r i j) - ∑ o, vac r o * Real.log (vac r o) := rfl
    simp only [hH,sum_sub_distrib,sum_add_distrib,sum_neg_distrib]
    rw [c1,c2]
    linarith
  have no1 (q : Fin n → Fin n → ℝ) (hq : Admisible q) (i j : Fin n) :
      0 ≤ phi (p i j) + (-Real.log (p i j) - 3*Real.log (1-p i j) - 4)*(q i j-p i j) - phi (q i j) :=
    sub_nonneg.mpr (tangentePhi (hp i j).1 (hp i j).2 (hq.caja i j).1 (hq.caja i j).2).1
  have no2 (q : Fin n → Fin n → ℝ) (hq : Admisible q) (o) : 0 ≤ (-(vac p o * Real.log (vac p o)) +
      (-Real.log (vac p o) - 1)*(vac q o-vac p o) - -(vac q o * Real.log (vac q o))) :=
    sub_nonneg.mpr (tangentePsi (hv o) (hq.oblicuas o))
  have mayor : Maximo p := ⟨h,fun q hq => by
    have := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun j (_ : j ∈ univ) => no1 q hq i j
    have := sum_nonneg fun o (_ : o ∈ univ) => no2 q hq o
    linarith [clave q hq]⟩
  refine ⟨mayor,fun q hq => ?_⟩
  have a1 := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun j (_ : j ∈ univ) => no1 q hq.1 i j
  have a2 := sum_nonneg fun o (_ : o ∈ univ) => no2 q hq.1 o
  have a3 := hq.2 p h
  have z : ∑ i, ∑ j, (phi (p i j) + (-Real.log (p i j) - 3*Real.log (1-p i j) - 4)*(q i j-p i j)
          - phi (q i j)) = 0 := by linarith [clave q hq.1]
  funext i j
  have z1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => no1 q hq.1 i j).mp z i (mem_univ _)
  have z2 := (sum_eq_zero_iff_of_nonneg fun j _ => no1 q hq.1 i j).mp z1 j (mem_univ _)
  exact (tangentePhi (hp i j).1 (hp i j).2 (hq.1.caja i j).1 (hq.1.caja i j).2).2 (by linarith)

end
end Elemental
