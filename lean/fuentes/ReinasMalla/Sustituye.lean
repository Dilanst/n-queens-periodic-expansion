import ReinasMalla.Clase
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Sustitución afín racional en la clase. Demostrada. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {S : ℕ}

/-- Las formas de una sustitución: una por etiqueta de salida. -/
structure Cambio (W V : Type) where
  c : W → V → ℤ
  a : W → ℤ
  b : W → ℤ

def Cambio.forma (s : Cambio W V) (n : ℕ) (y : V → ℤ) (w : W) : ℤ := afin (s.c w) (s.a w) (s.b w) n y

def Cambio.atomo (s : Cambio W V) (m : ℕ) : Atomo W → Atomo V
  | .positivo c a b => .positivo (fun v => ∑ w, c w * s.c w v) (∑ w, c w * s.a w + (m+1)*a)
      (∑ w, c w * s.b w + (m+1)*b)
  | .divide r c a b => .divide ((m+1)*(r+1)-1) (fun v => ∑ w, c w * s.c w v) (∑ w, c w * s.a w + (m+1)*a)
      (∑ w, c w * s.b w + (m+1)*b)

theorem Cambio.compone (s : Cambio W V) (m : ℕ) (c : W → ℤ) (a b : ℤ) {n : ℕ} {y : V → ℤ} {x : W → ℤ}
    (h : ∀ w, s.forma n y w = (m+1) * x w) :
    afin (fun v => ∑ w, c w * s.c w v) (∑ w, c w * s.a w + (m+1)*a) (∑ w, c w * s.b w + (m+1)*b) n y =
      (m+1) * afin c a b n x := by
  have e : ∑ w, c w * s.forma n y w = ∑ w, c w * ((m+1) * x w) := sum_congr rfl fun w _ => by rw [h w]
  have e1 : ∑ w, c w * s.forma n y w =
      ∑ v, (∑ w, c w * s.c w v) * y v + (∑ w, c w * s.a w) * n + ∑ w, c w * s.b w := by
    simp only [Cambio.forma,afin,mul_add,sum_add_distrib,mul_sum,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  have e2 : ∑ w, c w * ((m+1) * x w) = (m+1) * ∑ w, c w * x w := by
    rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
  unfold afin
  linear_combination e2 + e - e1

theorem Cambio.vale (s : Cambio W V) (m : ℕ) (A : Atomo W) {n : ℕ} {y : V → ℤ} {x : W → ℤ}
    (h : ∀ w, s.forma n y w = (m+1) * x w) : (s.atomo m A).vale n y ↔ A.vale n x := by
  have hq : (0:ℤ) < (m:ℤ)+1 := by positivity
  cases A with
  | positivo c a b =>
    simp only [Cambio.atomo,Atomo.vale,s.compone m c a b h]
    exact mul_nonneg_iff_of_pos_left hq
  | divide r c a b =>
    have e : (((m+1)*(r+1)-1 : ℕ):ℤ)+1 = ((m:ℤ)+1)*((r:ℤ)+1) := by
      have : 1 ≤ (m+1)*(r+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      push_cast [Nat.cast_sub this]; ring
    simp only [Cambio.atomo,Atomo.vale,s.compone m c a b h,e]
    exact mul_dvd_mul_iff_left hq.ne'

/-- El peso compuesto. -/
def Cambio.peso (s : Cambio W V) (m : ℕ) (G : ℝ × (W → ℝ) → ℝ) (z : ℝ × (V → ℝ)) : ℝ :=
  G (z.1, fun w => (∑ v, (s.c w v:ℝ) * z.2 v + s.a w + s.b w * z.1)/((m:ℝ)+1))

theorem Cambio.peso_liso (s : Cambio W V) (m : ℕ) {k : ℕ∞} {G : ℝ × (W → ℝ) → ℝ} (h : ContDiff ℝ k G) :
    ContDiff ℝ k (s.peso m G) := by
  refine h.comp (contDiff_fst.prodMk (contDiff_pi.mpr fun w => ?_))
  refine ContDiff.div_const ?_ _
  refine ((ContDiff.sum fun v _ => ?_).add contDiff_const).add (contDiff_const.mul contDiff_fst)
  exact contDiff_const.mul ((contDiff_apply ℝ ℝ v).comp contDiff_snd)

omit [Fintype W] in
theorem Cambio.peso_punto (s : Cambio W V) (m : ℕ) (G : ℝ × (W → ℝ) → ℝ) {n : ℕ} (hn : 0 < n)
    {y : V → ℤ} {x : W → ℤ} (h : ∀ w, s.forma n y w = (m+1) * x w) :
    s.peso m G (punto n y) = G (punto n x) := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : ((m:ℝ)+1) ≠ 0 := by positivity
  unfold Cambio.peso punto
  congr 2
  funext w
  have e : (∑ v, (s.c w v:ℝ) * y v + s.a w * n + s.b w) = (m+1) * x w := by
    have := h w
    unfold Cambio.forma afin at this
    exact_mod_cast this
  dsimp only
  rw [div_eq_div_iff hq hp]
  have e2 : (∑ v, (s.c w v:ℝ) * ((y v:ℝ)/n)) * n = ∑ v, (s.c w v:ℝ) * y v := by
    rw [sum_mul]; exact sum_congr rfl fun v _ => by field_simp
  calc _ = (∑ v, (s.c w v:ℝ) * ((y v:ℝ)/n)) * n + s.a w * n + s.b w * (1/n*n) := by ring
    _ = _ := by rw [e2,one_div,inv_mul_cancel₀ hp,mul_one,e]; ring

def Cambio.pieza (s : Cambio W V) (m : ℕ) (π : Pieza W) : Pieza V :=
  ⟨((univ : Finset W).toList.map fun w => .divide m (s.c w) (s.a w) (s.b w)) ++ π.region.map (s.atomo m),
    π.grado,s.peso m π.peso⟩

def Cambio.radio (s : Cambio W V) (K : ℕ) : ℕ :=
  ∑ w, ((∑ v, (s.c w v).natAbs) * K + (s.a w).natAbs + (s.b w).natAbs)

theorem Cambio.caja (s : Cambio W V) (m K : ℕ) {n : ℕ} (hn : 0 < n) {y : V → ℤ} {x : W → ℤ}
    (hy : EnCaja K n y) (h : ∀ w, s.forma n y w = (m+1) * x w) : EnCaja (s.radio K) n x := by
  intro w
  have h1 : (1:ℤ) ≤ n := by exact_mod_cast hn
  have a1 : |x w| ≤ |s.forma n y w| := by
    rw [h w,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_nonneg (by positivity)]; omega)
  have a2 : |∑ v, s.c w v * y v| ≤ (∑ v, |s.c w v|) * (K*n) := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy v) (abs_nonneg _)
  have a3 : |s.forma n y w| ≤ ((∑ v, |s.c w v|) * K + |s.a w| + |s.b w|) * n := by
    unfold Cambio.forma afin
    have b1 : |s.a w * (n:ℤ)| ≤ |s.a w| * n := by rw [abs_mul,Nat.abs_cast]
    have b2 : |s.b w| ≤ |s.b w| * n := le_mul_of_one_le_right (abs_nonneg _) h1
    calc _ ≤ |∑ v, s.c w v * y v| + |s.a w * (n:ℤ)| + |s.b w| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (∑ v, |s.c w v|) * (K*n) + |s.a w| * n + |s.b w| * n := add_le_add (add_le_add a2 b1) b2
      _ = _ := by ring
  have a4 : ((∑ v, |s.c w v|) * K + |s.a w| + |s.b w|) ≤ (s.radio K : ℤ) := by
    have : ((∑ v, (s.c w v).natAbs) * K + (s.a w).natAbs + (s.b w).natAbs) ≤ s.radio K :=
      single_le_sum (f := fun w => (∑ v, (s.c w v).natAbs) * K + (s.a w).natAbs + (s.b w).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ w)
    have := Int.ofNat_le.mpr this
    push_cast [Int.natCast_natAbs] at this
    simpa using this
  exact a1.trans (a3.trans (mul_le_mul_of_nonneg_right a4 (by positivity)))

/-- Se lee f en las etiquetas (c y + a n + b)/(m+1), y cero si alguna no es entera. -/
def Cambio.lee (s : Cambio W V) (m : ℕ) (f : ℕ → (W → ℤ) → ℝ) (n : ℕ) (y : V → ℤ) : ℝ :=
  if ∀ w, ((m:ℤ)+1) ∣ s.forma n y w then f n (fun w => s.forma n y w / (m+1)) else 0

theorem Cambio.pieza_valor (s : Cambio W V) (m : ℕ) (π : Pieza W) {n : ℕ} (hn : 0 < n) (y : V → ℤ) :
    (s.pieza m π).valor n y = s.lee m (fun n x => π.valor n x) n y := by
  unfold Cambio.lee
  by_cases h : ∀ w, ((m:ℤ)+1) ∣ s.forma n y w
  · rw [if_pos h]
    have hx (w : W) : s.forma n y w = (m+1) * (s.forma n y w / (m+1)) := (Int.mul_ediv_cancel' (h w)).symm
    have e : (∀ a ∈ (s.pieza m π).region, a.vale n y) ↔
        ∀ a ∈ π.region, a.vale n (fun w => s.forma n y w / (m+1)) := by
      simp only [Cambio.pieza,List.mem_append,List.mem_map,mem_toList,mem_univ,true_and]
      constructor
      · exact fun H a ha => (s.vale m a hx).mp (H _ (Or.inr ⟨a,ha,rfl⟩))
      · rintro H _ (⟨w,rfl⟩|⟨a,ha,rfl⟩)
        · exact h w
        · exact (s.vale m a hx).mpr (H a ha)
    unfold Pieza.valor
    simp only [e]
    split_ifs
    · exact congrArg _ (s.peso_punto m π.peso hn hx)
    · rfl
  · rw [if_neg h,Pieza.valor,if_neg]
    intro H
    refine h fun w => H (.divide m (s.c w) (s.a w) (s.b w)) ?_
    exact List.mem_append_left _ (List.mem_map.mpr ⟨w,mem_toList.mpr (mem_univ w),rfl⟩)

theorem MansaS.lee {f : ℕ → (W → ℤ) → ℝ} (h : MansaS S f) (s : Cambio W V) (m : ℕ) :
    MansaS S (s.lee m f) := by
  intro K
  obtain ⟨L,C,N,hL,hC,hf⟩ := h (s.radio K)
  refine ⟨L.map (s.pieza m),C,N,?_,hC,fun n hn hp y hy => ?_⟩
  · intro π hπ
    obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hπ
    exact s.peso_liso m (hL σ hσ)
  have e : (((L.map (s.pieza m)).map fun π => π.valor n y).sum) =
      s.lee m (fun n x => (L.map fun π => π.valor n x).sum) n y := by
    rw [List.map_map]
    unfold Cambio.lee
    split_ifs with hd
    · exact congrArg List.sum (List.map_congr_left fun π _ => by
        rw [Function.comp_apply,s.pieza_valor m π hp,Cambio.lee,if_pos hd])
    · have : L.map ((fun π => π.valor n y) ∘ s.pieza m) = L.map fun _ => (0:ℝ) :=
        List.map_congr_left fun π _ => by rw [Function.comp_apply,s.pieza_valor m π hp,Cambio.lee,if_neg hd]
      rw [this]; simp
  rw [e]
  unfold Cambio.lee
  split_ifs with hd
  · refine hf n hn hp _ (s.caja m K hp hy fun w => (Int.mul_ediv_cancel' (hd w)).symm)
  · simpa using div_nonneg hC (by positivity : (0:ℝ) ≤ (n:ℝ)^S)

/-- El caso entero, sin denominadores. -/
theorem MansaS.afina {f : ℕ → (W → ℤ) → ℝ} (h : MansaS S f) (s : Cambio W V) :
    MansaS S (fun n (y : V → ℤ) => f n (s.forma n y)) :=
  (h.lee s 0).igual fun n _ y => by simp [Cambio.lee]

/-- Renombrar etiquetas. -/
theorem MansaS.renombra {f : ℕ → (W → ℤ) → ℝ} (h : MansaS S f) (r : W → V) :
    MansaS S (fun n (y : V → ℤ) => f n fun w => y (r w)) :=
  (h.afina ⟨fun w v => if v = r w then 1 else 0,0,0⟩).igual fun n _ y => by
    congr 1; funext w; simp [Cambio.forma,afin]

end
end ReinasMalla
