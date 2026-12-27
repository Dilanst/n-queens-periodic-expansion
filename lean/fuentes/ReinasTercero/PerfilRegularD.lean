import ReinasTercero.PerfilRegularA
import ReinasTercero.Regular
import ReinasTercero.ControlTercero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Diferencias altas de una función de una variable en nodos que se mueven con el tablero. Demostrado.

Son las dos piezas sin etiquetas. `pr_tercera`: la tercera diferencia en los nodos r/(n + 2 i) de una función
con desarrollo de orden dos y resto cúbico es O(1/n³). `pr_cuatro`: en cuatro puntos que casi forman un
paralelogramo la segunda diferencia es O(|b−a| |c−a|) más lo que falta para cerrarlo; no se pide que el cuarto
vértice caiga dentro del intervalo. -/
namespace ReinasTercero
open Set ReinasCoste ReinasOperador ReinasMalla
noncomputable section
set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Desarrollo hasta orden dos de una función C³, con cotas en un tramo -/

/-- De la cota de la derivada, a la de la función. -/
theorem pr_media {f f' : ℝ → E} {x y c : ℝ} {k : ℕ} (hc : 0 ≤ c) (hd : ∀ z, HasDerivAt f (f' z) z)
    (hb : ∀ z ∈ uIcc x y, ‖f' z‖ ≤ c * |z-x|^k) (h0 : f x = 0) : ‖f y‖ ≤ c * |y-x|^(k+1) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := uIcc x y)
    (C := c * |y-x|^k) (x := x) (y := y) (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => (hb z hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_left_of_mem_uIcc hz) k) hc))
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [h0,sub_zero,Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- f tiene en [a, b] un desarrollo de orden dos con resto cúbico y coeficientes acotados. -/
def pr_Tres (a b C : ℝ) (f : ℝ → E) : Prop :=
  0 ≤ C ∧ ∀ x ∈ Icc a b, ∃ g₁ g₂ : E, ‖g₁‖ ≤ C ∧ ‖g₂‖ ≤ C ∧
    ∀ y ∈ Icc a b, ‖f y - f x - (y-x) • g₁ - (y-x)^2 • g₂‖ ≤ C * |y-x|^3

theorem pr_taylor {g : ℝ → E} (hg : ContDiff ℝ 3 g) (a b : ℝ) : ∃ C, pr_Tres a b C g := by
  have h1 : ContDiff ℝ 2 (deriv g) := by
    have : ContDiff ℝ (2+1) g := by norm_num; exact hg
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv g)) := by
    have : ContDiff ℝ (1+1) (deriv g) := by norm_num; exact h1
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have d0 (z : ℝ) : HasDerivAt g (deriv g z) z :=
    (hg.differentiable (by norm_num) z).hasDerivAt
  have d1 (z : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) z) z :=
    (h1.differentiable (by norm_num) z).hasDerivAt
  have d2 (z : ℝ) : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
    (h2.differentiable (by norm_num) z).hasDerivAt
  obtain ⟨C₁,k1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) h1.continuous.continuousOn
  obtain ⟨C₂,k2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) h2.continuous.continuousOn
  obtain ⟨C₃,k3⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (h2.continuous_deriv le_rfl).continuousOn
  let C := |C₁|+|C₂|+|C₃|
  have hC : 0 ≤ C := by positivity
  have c1 : C₁ ≤ C := (le_abs_self _).trans (by simp only [C]; linarith [abs_nonneg C₂,abs_nonneg C₃])
  have c2 : C₂ ≤ C := (le_abs_self _).trans (by simp only [C]; linarith [abs_nonneg C₁,abs_nonneg C₃])
  have c3 : C₃ ≤ C := (le_abs_self _).trans (by simp only [C]; linarith [abs_nonneg C₁,abs_nonneg C₂])
  refine ⟨C,hC,fun x hx => ⟨deriv g x,(1/2:ℝ) • deriv (deriv g) x,(k1 x hx).trans c1,?_,fun y hy => ?_⟩⟩
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((k2 x hx).trans c2)
  have dentro {y : ℝ} (hy : y ∈ Icc a b) {z : ℝ} (hz : z ∈ uIcc x y) : z ∈ Icc a b := uIcc_subset_Icc hx hy hz
  have l (z : ℝ) : HasDerivAt (fun y => y-x) 1 z := (hasDerivAt_id z).sub_const x
  have p2 (y : ℝ) (hy : y ∈ Icc a b) : ‖deriv (deriv g) y - deriv (deriv g) x‖ ≤ C * |y-x|^1 :=
    pr_media (k := 0) (f := fun y => deriv (deriv g) y - deriv (deriv g) x) hC (fun z => (d2 z).sub_const _)
      (fun z hz => by rw [pow_zero,mul_one]; exact (k3 z (dentro hy hz)).trans c3) (sub_self _)
  have p1 (y : ℝ) (hy : y ∈ Icc a b) :
      ‖deriv g y - deriv g x - (y-x) • deriv (deriv g) x‖ ≤ C * |y-x|^2 := by
    refine pr_media (k := 1) (f := fun y => deriv g y - deriv g x - (y-x) • deriv (deriv g) x)
      (f' := fun z => deriv (deriv g) z - (1:ℝ) • deriv (deriv g) x) hC (fun z =>
        ((d1 z).sub_const _).sub ((l z).smul_const _)) (fun z hz => ?_) (by simp)
    rw [one_smul]; exact p2 z (dentro hy hz)
  refine pr_media (k := 2) (f := fun y => g y - g x - (y-x) • deriv g x - (y-x)^2 • (1/2:ℝ) • deriv (deriv g) x)
    (f' := fun z => deriv g z - (1:ℝ) • deriv g x - (((2:ℕ):ℝ)*(z-x)^(2-1)*1) • (1/2:ℝ) • deriv (deriv g) x) hC
    (fun z => (((d0 z).sub_const _).sub ((l z).smul_const _)).sub (((l z).pow 2).smul_const _))
    (fun z hz => ?_) (by simp)
  have e : deriv g z - (1:ℝ) • deriv g x - (((2:ℕ):ℝ)*(z-x)^(2-1)*1) • (1/2:ℝ) • deriv (deriv g) x =
      deriv g z - deriv g x - (z-x) • deriv (deriv g) x := by
    rw [one_smul,smul_smul]; congr 2; push_cast; ring
  exact (congrArg norm e).trans_le (p1 z (dentro hy hz))

/-! ## 2. La tercera diferencia en cuatro tableros -/

theorem pr_abre (a : ℕ → E) : dif1^[3] a 0 = a 3 - a 2 - (a 2 - a 1) - (a 2 - a 1 - (a 1 - a 0)) := rfl

/-- Tercera diferencia de un desarrollo de orden dos en los nodos r/(n + 2 i). -/
theorem pr_tercera {f : ℝ → E} {a b C : ℝ} (h : pr_Tres a b C f) {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : |r| ≤ 2*n) (hm : ∀ i ≤ 3, r/((n+2*i:ℕ):ℝ) ∈ Icc a b) :
    ‖dif1^[3] (fun i => f (r/((n+2*i:ℕ):ℝ))) 0‖ ≤ 30000*C/(n:ℝ)^3 := by
  obtain ⟨hC,h⟩ := h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨g₁,g₂,b1,b2,hR⟩ := h _ (hm 0 (by norm_num))
  let z (i : ℕ) : ℝ := r/((n+2*i:ℕ):ℝ)
  let R (i : ℕ) : E := f (z i) - f (z 0) - (z i - z 0) • g₁ - (z i - z 0)^2 • g₂
  have ez (i : ℕ) : z i - z 0 = -(2*i*r)/(n*(n+2*i)) := by
    simp only [z]; push_cast; field_simp; ring
  -- Cada nodo se aparta O(1/n) del primero.
  have dz (i : ℕ) (hi : i ≤ 3) : |z i - z 0| ≤ 12/n := by
    rw [ez,abs_div,abs_neg,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*i),
      abs_of_pos (by positivity : (0:ℝ) < n*(n+2*i)),div_le_div_iff₀ (by positivity) hp]
    have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast hi
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    calc 2*(i:ℝ)*|r| * n ≤ 2*3*(2*n)*n := by gcongr
      _ = 12*(n*n) := by ring
      _ ≤ 12*(n*(n+2*i)) := by gcongr; linarith
  have rR (i : ℕ) (hi : i ≤ 3) : ‖R i‖ ≤ 1728*C/(n:ℝ)^3 := by
    refine (hR (z i) (hm i hi)).trans ?_
    calc C * |z i - z 0|^3 ≤ C*(12/n)^3 := by gcongr; exact dz i hi
      _ = _ := by field_simp; ring
  have e : dif1^[3] (fun i => f (r/((n+2*i:ℕ):ℝ))) 0 =
      ((z 3 - z 0) - 3*(z 2 - z 0) + 3*(z 1 - z 0)) • g₁ +
      ((z 3 - z 0)^2 - 3*(z 2 - z 0)^2 + 3*(z 1 - z 0)^2) • g₂ + (R 3 - (3:ℝ) • R 2 + (3:ℝ) • R 1 - R 0) := by
    rw [pr_abre]
    simp only [R,z]
    module
  -- Las dos combinaciones de nodos son O(1/n³).
  have s1 : |(z 3 - z 0) - 3*(z 2 - z 0) + 3*(z 1 - z 0)| ≤ 96/(n:ℝ)^3 := by
    have : (z 3 - z 0) - 3*(z 2 - z 0) + 3*(z 1 - z 0) = -(48*r)/(n*((n+2)*(n+4)*(n+6))) := by
      simp only [ez]; push_cast; field_simp; ring
    rw [this,abs_div,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 48),
      abs_of_pos (by positivity : (0:ℝ) < n*((n+2)*(n+4)*(n+6))),
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 48*|r| * (n:ℝ)^3 ≤ 48*(2*n)*(n:ℝ)^3 := by gcongr
      _ = 96*((n:ℝ)*(n*n*n)) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have s2 : |(z 3 - z 0)^2 - 3*(z 2 - z 0)^2 + 3*(z 1 - z 0)^2| ≤ 11904/(n:ℝ)^3 := by
    have e2 : (z 3 - z 0)^2 - 3*(z 2 - z 0)^2 + 3*(z 1 - z 0)^2 =
        (4*r^2)*(-24*(n:ℝ)^3-144*(n:ℝ)^2+576)/((n:ℝ)^2*((n+2)^2*(n+4)^2*(n+6)^2)) := by
      simp only [ez]; push_cast; field_simp; ring
    have k1 : |-24*(n:ℝ)^3-144*(n:ℝ)^2+576| ≤ 744*(n:ℝ)^3 := by
      have q1 : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ hu (by norm_num)
      have q2 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hu
      rw [abs_le]; constructor <;> linarith [sq_nonneg (n:ℝ)]
    have k2 : 4*r^2 ≤ 16*(n:ℝ)^2 := by
      have := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rw [sq_abs] at this; linarith
    rw [e2,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*r^2),
      abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2*((n+2)^2*(n+4)^2*(n+6)^2)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 16*(n:ℝ)^2*(744*(n:ℝ)^3)*(n:ℝ)^3 := by gcongr
      _ = 11904*((n:ℝ)^2*((n:ℝ)^2*(n:ℝ)^2*(n:ℝ)^2)) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have t1 : ‖((z 3 - z 0) - 3*(z 2 - z 0) + 3*(z 1 - z 0)) • g₁‖ ≤ 96/(n:ℝ)^3*C := by
    rw [norm_smul]; exact mul_le_mul s1 b1 (norm_nonneg _) (by positivity)
  have t2 : ‖((z 3 - z 0)^2 - 3*(z 2 - z 0)^2 + 3*(z 1 - z 0)^2) • g₂‖ ≤ 11904/(n:ℝ)^3*C := by
    rw [norm_smul]; exact mul_le_mul s2 b2 (norm_nonneg _) (by positivity)
  have t3 : ‖R 3 - (3:ℝ) • R 2 + (3:ℝ) • R 1 - R 0‖ ≤ 8*(1728*C/(n:ℝ)^3) := by
    have m (i : ℕ) (hi : i ≤ 3) : ‖(3:ℝ) • R i‖ ≤ 3*(1728*C/(n:ℝ)^3) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left (rR i hi) (by norm_num)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (rR 3 le_rfl) (m 2 (by norm_num)))) (m 1 (by norm_num)))) (rR 0 (by norm_num))).trans ?_)
    linarith
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  have k : 0 ≤ C/(n:ℝ)^3 := by positivity
  calc _ = 25824*(C/(n:ℝ)^3) := by ring
    _ ≤ 30000*(C/(n:ℝ)^3) := by linarith
    _ = _ := by ring

/-! ## 3. Cuatro puntos que casi forman un paralelogramo -/

theorem pr_cuatro {φ : ℝ → E} {l r C : ℝ} (h : pr_Dos l r C φ) {a b c d : ℝ} (ha : a ∈ Icc l r)
    (hb : b ∈ Icc l r) (hc : c ∈ Icc l r) (hd : d ∈ Icc l r) :
    ‖φ d - φ c - (φ b - φ a)‖ ≤ C*(|b-a| * |c-a|) + C * |d-(b+c-a)| := by
  have hC := h.pos
  -- Se mueve el vértice a hasta a' para que el cuarto vértice e no se salga.
  have base (a' e : ℝ) (ha' : a' ∈ Icc l r) (he : e ∈ Icc l r) (h1 : e = b+c-a') (h2 : |b-a'| ≤ |b-a|)
      (h3 : |c-a'| ≤ |c-a|) (h4 : |d-e| + |a'-a| ≤ |d-(b+c-a)|) :
      ‖φ d - φ c - (φ b - φ a)‖ ≤ C*(|b-a| * |c-a|) + C * |d-(b+c-a)| := by
    have k := h.dos a' (c-a') (b-a') ha' (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
      (by rwa [show a'+(c-a')+(b-a') = e by rw [h1]; ring])
    rw [show a'+(c-a')+(b-a') = e by rw [h1]; ring,add_sub_cancel,add_sub_cancel] at k
    have k1 := h.lip e he d hd
    have k2 := h.lip a ha a' ha'
    rw [show φ d - φ c - (φ b - φ a) = (φ e - φ c - (φ b - φ a')) + ((φ d - φ e) - (φ a' - φ a)) by abel]
    refine (norm_add_le _ _).trans (add_le_add (k.trans (mul_le_mul_of_nonneg_left ?_ hC))
      ((norm_sub_le _ _).trans ((add_le_add k1 k2).trans ?_)))
    · rw [mul_comm]; exact mul_le_mul h2 h3 (abs_nonneg _) (abs_nonneg _)
    · rw [← mul_add]; exact mul_le_mul_of_nonneg_left h4 hC
  rcases lt_or_ge r (b+c-a) with h1 | h1
  · refine base (b+c-r) r ⟨by linarith [ha.1],by linarith [hc.2,hb.2]⟩ ⟨ha.1.trans ha.2,le_rfl⟩
      (by ring) ?_ ?_ ?_
    · rw [show b-(b+c-r) = r-c by ring,abs_of_nonneg (by linarith [hc.2])]
      exact (by linarith : r-c ≤ b-a).trans (le_abs_self _)
    · rw [show c-(b+c-r) = r-b by ring,abs_of_nonneg (by linarith [hb.2])]
      exact (by linarith : r-b ≤ c-a).trans (le_abs_self _)
    · rw [abs_of_nonpos (by linarith [hd.2]),abs_of_nonneg (by linarith),abs_of_nonpos (by linarith [hd.2])]
      linarith
  rcases lt_or_ge (b+c-a) l with h2 | h2
  · refine base (b+c-l) l ⟨by linarith [hc.1,hb.1],by linarith [ha.2]⟩ ⟨le_rfl,ha.1.trans ha.2⟩
      (by ring) ?_ ?_ ?_
    · rw [show b-(b+c-l) = l-c by ring,abs_of_nonpos (by linarith [hc.1])]
      exact (by linarith : -(l-c) ≤ -(b-a)).trans (neg_le_abs _)
    · rw [show c-(b+c-l) = l-b by ring,abs_of_nonpos (by linarith [hb.1])]
      exact (by linarith : -(l-b) ≤ -(c-a)).trans (neg_le_abs _)
    · rw [abs_of_nonneg (by linarith [hd.1]),abs_of_nonpos (by linarith),abs_of_nonneg (by linarith [hd.1])]
      linarith
  · exact base a (b+c-a) ha ⟨h2,h1⟩ rfl le_rfl le_rfl (by rw [sub_self,abs_zero,add_zero])

end
end ReinasTercero
