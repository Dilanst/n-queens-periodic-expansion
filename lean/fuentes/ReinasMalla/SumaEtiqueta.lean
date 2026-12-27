import ReinasMalla.SumaEtiquetaC

/-!
# Suma de una etiqueta, 4: la ley central

`leySuma : LeySuma`. Cada pieza se suma por clases de residuo con `se_region`, y el error de la definición se
suma sobre 2 K n + 1 términos con factor 1/n.
-/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] {S : ℕ}

omit [Fintype V] in
/-- Un módulo común para toda la región. -/
theorem se_modulo (R : List (Atomo V)) : ∃ m : ℕ, ∀ A ∈ R, se_divide ((m:ℤ)+1) A := by
  induction R with
  | nil => exact ⟨0,by simp⟩
  | cons A R ih =>
    obtain ⟨m,hm⟩ := ih
    cases A with
    | positivo c a b => exact ⟨m,by simpa [se_divide] using hm⟩
    | divide r c a b =>
      have e : (((m+1)*(r+1)-1 : ℕ):ℤ)+1 = ((m:ℤ)+1)*((r:ℤ)+1) := by
        have : 1 ≤ (m+1)*(r+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        push_cast [Nat.cast_sub this]; ring
      refine ⟨(m+1)*(r+1)-1,fun B hB => ?_⟩
      rw [e]
      rcases List.mem_cons.mp hB with rfl | hB
      · exact dvd_mul_left _ _
      · have := hm B hB
        cases B with
        | positivo => trivial
        | divide => exact dvd_mul_of_dvd_left this _

/-- Los residuos 0, …, m reparten los enteros. -/
theorem se_residuos (m : ℕ) (u : ℤ) (g : ℝ) :
    ∑ ρ ∈ range (m+1), (if ((m:ℤ)+1) ∣ u - (ρ:ℤ) then g else 0) = g := by
  have hq : (0:ℤ) < (m:ℤ)+1 := by positivity
  have r0 := Int.emod_nonneg u hq.ne'
  have r1 := Int.emod_lt_of_pos u hq
  have r3 : (((u % ((m:ℤ)+1)).toNat : ℕ) : ℤ) = u % ((m:ℤ)+1) := Int.toNat_of_nonneg r0
  rw [sum_eq_single (u % ((m:ℤ)+1)).toNat]
  · exact if_pos ⟨u / ((m:ℤ)+1),by rw [r3]; linarith [Int.emod_add_ediv u ((m:ℤ)+1)]⟩
  · intro σ hσ hne
    rw [if_neg]
    intro H
    have h2 : (σ:ℤ) % ((m:ℤ)+1) = u % ((m:ℤ)+1) := Int.modEq_iff_dvd.mpr H
    have h3 : (σ:ℤ) < (m:ℤ)+1 := by exact_mod_cast mem_range.mp hσ
    rw [Int.emod_eq_of_lt (by positivity) h3] at h2
    exact hne (by omega)
  · intro H
    exact absurd (mem_range.mpr (by omega)) H

/-- La ley para una pieza. -/
theorem se_pieza (π : Pieza (Option V)) (h : π.Lisa S) (K : ℕ) :
    MansaS S (sumaCaja K fun n y => π.valor n y) := by
  obtain ⟨m,hm⟩ := se_modulo π.region
  let s : Cambio (Bool ⊕ V) V := ⟨fun w v => w.elim (fun _ => 0) fun w => if v = w then 1 else 0,
    Sum.elim (fun b => if b then (K:ℤ) else -K) fun _ => 0,Sum.elim (fun b => if b then 1 else 0) fun _ => 0⟩
  have hs (n : ℕ) (x : V → ℤ) : s.forma n x = Sum.elim (fun b => if b then (K:ℤ)*n+1 else -((K:ℤ)*n)) x := by
    funext w
    rcases w with b | w
    · cases b <;> simp [s,Cambio.forma,afin]
    · simp [s,Cambio.forma,afin]
  refine (MansaS.suma (range (m+1)) fun ρ _ =>
    (se_region (S := S) m ρ π.grado π.peso π.region hm h).afina s).igual fun n _ x => ?_
  simp only [hs,se_suma,sumaCaja,Sum.elim_inl,Sum.elim_inr,if_true,Bool.false_eq_true,if_false]
  rw [← mul_sum,sum_comm]
  refine congrArg _ (sum_congr ?_ fun u _ => ?_)
  · ext u; simp only [mem_Icc,mem_Ico,Int.lt_add_one_iff]
  · exact (se_residuos m u _).symm

theorem se_lista (L : List (Pieza (Option V))) (h : ∀ π ∈ L, π.Lisa S) (K : ℕ) :
    MansaS S (sumaCaja K fun n y => (L.map fun π => π.valor n y).sum) := by
  induction L with
  | nil => exact (mansaCte 0).igual fun n _ x => by simp [sumaCaja]
  | cons π L ih =>
    refine ((se_pieza π (h π List.mem_cons_self) K).mas
      (ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ))).igual fun n _ x => ?_
    simp only [sumaCaja,List.map_cons,List.sum_cons,sum_add_distrib,mul_add]

/-- Basta aproximar en cada caja por una función mansa, que puede depender de la caja. -/
theorem se_local {g : ℕ → (V → ℤ) → ℝ} (h : ∀ K, ∃ f, MansaS S f ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n ≥ N, 0 < n → ∀ x, EnCaja K n x → |g n x - f n x| ≤ C/(n:ℝ)^S) : MansaS S g := by
  intro K
  obtain ⟨f,hf,D,M,hD,hM⟩ := h K
  obtain ⟨L,C,N,hL,hC,hN⟩ := hf K
  refine ⟨L,D+C,max M N,hL,add_nonneg hD hC,fun n hn hp x hx => ?_⟩
  rw [add_div]
  exact (abs_sub_le _ (f n x) _).trans (add_le_add (hM n (le_of_max_le_left hn) hp x hx)
    (hN n (le_of_max_le_right hn) hp x hx))

/-- LEY CENTRAL. Sumar una etiqueta en una caja, con el factor 1/n, no saca de la clase ni gasta nivel. -/
theorem leySuma : LeySuma := by
  intro V _ S f hf K
  refine se_local fun K' => ?_
  obtain ⟨L,C,N,hL,hC,h⟩ := hf (max K K')
  refine ⟨_,se_lista L hL K,(2*K+1)*C,N,by positivity,fun n hn hp x hx => ?_⟩
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have e (v : ℤ) (hv : v ∈ Icc (-((K:ℤ)*n)) ((K:ℤ)*n)) :
      |f n (pon v x) - (L.map fun π => π.valor n (pon v x)).sum| ≤ C/(n:ℝ)^S := by
    refine h n hn hp _ fun w => ?_
    have a (J : ℕ) (hJ : J ≤ max K K') {t : ℤ} (ht : |t| ≤ (J:ℤ)*n) : |t| ≤ ((max K K' : ℕ):ℤ)*n :=
      ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity))
    cases w with
    | none => exact a K (le_max_left _ _) (abs_le.mpr (mem_Icc.mp hv))
    | some w => exact a K' (le_max_right _ _) (hx w)
  unfold sumaCaja
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
  have hc : ((Icc (-((K:ℤ)*n)) ((K:ℤ)*n)).card : ℝ) = 2*K*n+1 := by
    have : ((Icc (-((K:ℤ)*n)) ((K:ℤ)*n)).card : ℤ) = 2*K*n+1 := by
      have : 0 ≤ (K:ℤ)*n := by positivity
      rw [Int.card_Icc,Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ e)
  rw [nsmul_eq_mul,hc] at hs
  have hq : (0:ℝ) ≤ C/(n:ℝ)^S := by positivity
  calc _ ≤ 1/(n:ℝ) * ((2*K*n+1) * (C/(n:ℝ)^S)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 1/(n:ℝ) * (((2*K+1)*n) * (C/(n:ℝ)^S)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hq) (by positivity)
      linarith
    _ = _ := by field_simp; ring

end
end ReinasMalla
#print axioms ReinasMalla.leySuma
