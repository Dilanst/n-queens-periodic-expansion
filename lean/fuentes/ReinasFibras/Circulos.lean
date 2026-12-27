import ReinasFibras.Permutaciones
import Mathlib.Algebra.BigOperators.Intervals

namespace ReinasFibras.Hoja
open Finset
open ReinasDoble.Borde (coste)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {u : ℕ → ℝ} {q a : ℝ} {N : ℕ}

/-- El corte de los grados nunca supera la dimensión de la matriz. -/
def gradoCorte (s : ℕ) (C ρ Y X : ℝ) :=
  min s ⌊((coste C ρ Y + 1)/Real.log (Y/X)) * Real.sqrt s⌋₊

theorem gradoIncluye {s j : ℕ} {C ρ Y X : ℝ} (hx : 0 < X) (hy : X < Y)
    (hj : j ≤ s) (hb : bajo s C ρ Y X j) : j ≤ gradoCorte s C ρ Y X := by
  refine le_min hj (Nat.le_floor ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (radioInterior hx hy).1]
  exact hb

theorem gradoMenor (s : ℕ) {C ρ Y X : ℝ} (hC : 0 ≤ C) (hx : 0 < X) (hy : X < Y)
    (hg : Y*ρ < 1) : (gradoCorte s C ρ Y X : ℝ) ≤
      ((coste C ρ Y + 1)/Real.log (Y/X)) * Real.sqrt s := by
  have hY := hx.trans hy
  have hd := sub_pos.mpr hg
  have hl := (radioInterior hx hy).1
  have hk : 0 ≤ coste C ρ Y := by unfold coste; positivity
  unfold gradoCorte
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

/-- El índice n cuenta pares de aristas. La recurrencia se necesita
    únicamente hasta el grado elegido en la hoja. -/
def retardo (u : ℕ → ℝ) (q : ℝ) (n : ℕ) :=
  ∑ k ∈ Icc 1 n, q^(2*k)*u (n-k)

def Recurre (u : ℕ → ℝ) (a q : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ N → (n:ℝ)*u n ≤ a*retardo u q n

theorem retardoRango (u : ℕ → ℝ) (q : ℝ) (n : ℕ) :
    retardo u q n = ∑ i ∈ range n, q^(2*(1+i))*u (n-(1+i)) := by
  rw [retardo,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]

theorem retardoCero (u : ℕ → ℝ) (q : ℝ) : retardo u q 0 = 0 := by
  rw [retardoRango,range_zero,sum_empty]

theorem avanza (u : ℕ → ℝ) (q : ℝ) (n : ℕ) :
    retardo u q (n+1) = q^2 * (retardo u q n + u n) := by
  rw [retardoRango,retardoRango,sum_range_succ',mul_add (q^2),mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
  · rw [show n+1-(1+(i+1)) = n-(1+i) by omega,
      show 2*(1+(i+1)) = 2 + 2*(1+i) by omega,pow_add,mul_assoc]
  · simp

theorem retardoNN (hu : ∀ i, 0 ≤ u i) (q : ℝ) (n : ℕ) : 0 ≤ retardo u q n := by
  unfold retardo
  refine sum_nonneg fun k _ => mul_nonneg ?_ (hu _)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

/-- Identidad finita que incluye la última contribución geométrica. -/
theorem telescopio (u : ℕ → ℝ) (q : ℝ) (n : ℕ) :
    (1-q^2)*(∑ i ∈ range n, retardo u q i) + retardo u q n =
      q^2 * ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp [retardoCero]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,avanza]
    linarith only [ih]

theorem retardoLe (hu : ∀ i, 0 ≤ u i) (hq : q^2 ≤ 1) (n : ℕ) :
    retardo u q n ≤ ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp [retardoCero]
  | succ n ih =>
    rw [avanza,sum_range_succ]
    exact (mul_le_of_le_one_left (add_nonneg (retardoNN hu q n) (hu n)) hq).trans
      (add_le_add ih le_rfl)

theorem primeros (hu : ∀ i, 0 ≤ u i) (h0 : u 0 ≤ 1) (ha : 0 ≤ a) (hq : q^2 ≤ 1)
    (hr : Recurre u a q N) (n : ℕ) (hn : n ≤ N) :
    (∑ i ∈ range (n+1), u i) ≤ (1+a)^n := by
  induction n with
  | zero => simpa only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero] using h0
  | succ n ih =>
    have h1 : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n+1)
    have he := (le_mul_of_one_le_left (hu (n+1)) h1).trans
      ((hr (n+1) (by omega) hn).trans (mul_le_mul_of_nonneg_left (retardoLe hu hq _) ha))
    rw [sum_range_succ,pow_succ']
    calc
      _ ≤ (1+a)*(∑ i ∈ range (n+1), u i) := by
        rw [one_add_mul]
        exact add_le_add le_rfl he
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)

theorem primerMomento (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a) (hq : q^2 < 1)
    (hr : Recurre u a q N) :
    (∑ i ∈ range (N+1), (i:ℝ)*u i) ≤ a*q^2/(1-q^2) * ∑ i ∈ range (N+1), u i := by
  calc
    _ ≤ a * ∑ i ∈ range (N+1), retardo u q i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with h|h
      · simp [h,retardoCero]
      exact hr i h (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hq)]
      have he : a * ((1-q^2)*(∑ i ∈ range (N+1), retardo u q i) + retardo u q (N+1)) =
          a * (q^2 * ∑ i ∈ range (N+1), u i) :=
        congrArg (fun x : ℝ => a*x) (telescopio u q (N+1))
      linarith only [he,mul_nonneg ha (retardoNN hu q (N+1))]

theorem separaUmbral (hu : ∀ i, 0 ≤ u i) (M n : ℕ) :
    (M:ℝ) * (∑ i ∈ range n, u i) ≤
      (∑ i ∈ range n, (i:ℝ)*u i) + (M:ℝ)*(∑ i ∈ range M, u i) := by
  have hsub : (range n).filter (fun i => i < M) ⊆ range M :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have hle := sum_le_sum_of_subset_of_nonneg (f:=u) hsub (fun i _ _ => hu i)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg M)))
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i < M
  · rw [if_pos h]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hu _))
  · rw [if_neg h,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt h) (hu _)

/-- El umbral se fija con a y q, independientemente del último grado N. -/
theorem circulosUmbral (hu : ∀ i, 0 ≤ u i) (h0 : u 0 ≤ 1) (ha : 0 ≤ a) (hq : q^2 < 1)
    (hr : Recurre u a q N) {K : ℕ} (hk : 2*(a*q^2/(1-q^2)) ≤ (K:ℝ)) :
    (∑ i ∈ range (N+1), u i) ≤ 2*(1+a)^K := by
  rcases le_total N K with h|h
  · have hs := (primeros hu h0 ha hq.le hr N le_rfl).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+a) h)
    exact hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hM : 0 < ((K+1:ℕ):ℝ) := by positivity
  have hs : 0 ≤ ∑ i ∈ range (N+1), u i := sum_nonneg fun _ _ => hu _
  have ht : 2*(a*q^2/(1-q^2)) ≤ ((K+1:ℕ):ℝ) :=
    hk.trans (by exact_mod_cast Nat.le_succ K)
  apply (mul_le_mul_iff_of_pos_left hM).mp
  linarith only [separaUmbral hu (K+1) (N+1),primerMomento hu ha hq hr,
    mul_le_mul_of_nonneg_right ht hs,
    mul_le_mul_of_nonneg_left (primeros hu h0 ha hq.le hr K h) hM.le]

def cotaCirculos (a q : ℝ) := 2*(1+a)^⌈2*(a*q^2/(1-q^2))⌉₊

theorem circulos (hu : ∀ i, 0 ≤ u i) (h0 : u 0 ≤ 1) (ha : 0 ≤ a) (hq : q^2 < 1)
    (hr : Recurre u a q N) :
    (∑ i ∈ range (N+1), u i) ≤ cotaCirculos a q :=
  circulosUmbral hu h0 ha hq hr (Nat.le_ceil _)

/-- Hay 2i etiquetas en los ciclos y j−2i en el resto. -/
def mezcla (u v : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (j/2+1), u i * v (j-2*i)

theorem sumaMezcla {v : ℕ → ℝ} {d : ℕ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (S : Finset ℕ) (hd : ∀ j ∈ S, j ≤ d) :
    (∑ j ∈ S, mezcla u v j) ≤ (∑ i ∈ range (d/2+1), u i) * (∑ i ∈ range (d+1), v i) := by
  let A := S.sigma (α:=fun _ => ℕ) (fun j => range (j/2+1))
  let f : (Σ _j : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2,p.1-2*p.2)
  have hi : Set.InjOn f (↑A : Set (Σ _j : ℕ, ℕ)) := by
    rintro ⟨j,i⟩ hp ⟨k,l⟩ hr he
    have hij : i < j/2+1 := mem_range.mp (mem_sigma.mp hp).2
    have hlk : l < k/2+1 := mem_range.mp (mem_sigma.mp hr).2
    change (i,j-2*i) = (l,k-2*l) at he
    obtain ⟨hil,hjk⟩ := Prod.mk.inj he
    have h : j = k := by omega
    subst l k
    rfl
  have hs : A.image f ⊆ range (d/2+1) ×ˢ range (d+1) := by
    intro x hx
    obtain ⟨⟨j,i⟩,hp,rfl⟩ := mem_image.mp hx
    have hj : j ≤ d := hd _ (mem_sigma.mp hp).1
    have hij : i < j/2+1 := mem_range.mp (mem_sigma.mp hp).2
    change (i,j-2*i) ∈ range (d/2+1) ×ˢ range (d+1)
    exact mem_product.mpr ⟨mem_range.mpr (show i < d/2+1 by omega),
      mem_range.mpr (show j-2*i < d+1 by omega)⟩
  calc
    _ = ∑ x ∈ A.image f, u x.1 * v x.2 := by
      rw [sum_image hi]
      exact sum_sigma' (σ:=fun _ => ℕ) S (fun j => range (j/2+1)) (fun j i => u i * v (j-2*i))
    _ ≤ ∑ x ∈ range (d/2+1) ×ˢ range (d+1), u x.1 * v x.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => mul_nonneg (hu _) (hv _))
    _ = _ := by
      rw [sum_product,sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum (range (d+1)) v (u i)).symm

/-- El reparto de los grafos y la recurrencia son hipótesis.
    No se necesita estimar los grados superiores a d en ninguna familia. -/
theorem prefijoConvolucion {s d : ℕ} {D : Fin s → Fin s → ℝ} {C ρ Y X B : ℝ}
    {v : ℕ → ℝ} (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hd : ∀ j, j ≤ s → bajo s C ρ Y X j → j ≤ d)
    (hu : ∀ i, 0 ≤ u i) (h0 : u 0 ≤ 1) (ha : 0 ≤ a) (hq : q^2 < 1)
    (hr : Recurre u a q (d/2)) (hv : ∀ i, 0 ≤ v i)
    (hB : (∑ i ∈ range (d+1), v i) ≤ B)
    (hg : ∀ j, j ≤ s → bajo s C ρ Y X j → gasto D X j ≤ mezcla u v j) :
    prefijo D C ρ Y X ≤ (cotaCirculos a q * B)^2 := by
  apply prefijoDeGrafos hs hf hc
  let S := (range (s+1)).filter (bajo s C ρ Y X)
  have hS (j) (hj : j ∈ S) : j ≤ s ∧ bajo s C ρ Y X j :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1),(mem_filter.mp hj).2⟩
  refine (sum_le_sum (s:=S) fun j hj => hg j (hS j hj).1 (hS j hj).2).trans ?_
  refine (sumaMezcla hu hv S (fun j hj => hd j (hS j hj).1 (hS j hj).2)).trans ?_
  exact mul_le_mul (circulos hu h0 ha hq hr) hB (sum_nonneg fun i _ => hv i)
    (by unfold cotaCirculos; positivity)

end
end ReinasFibras.Hoja
