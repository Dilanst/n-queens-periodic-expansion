import ReinasMalla.Sustituye
import ReinasMalla.SumaEtiquetaA
import Mathlib.Data.Fintype.Option

/-!
# Suma de una etiqueta, 2: primitiva discreta, sustitución por una parte entera y tramo sin condiciones

`se_primitiva`: cada peso tiene una primitiva discreta mansa de paso m + 1, con error O(h^(S+1)).
`se_piso`: en una función mansa se puede poner ⌊ℓ/(m+1)⌋ en una etiqueta, con ℓ afín entera.
`se_base`: la suma de un peso en p ≤ u < q, u ≡ ρ, es mansa en (p, q, x).
-/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {S : ℕ}

/-! ## Primitiva discreta -/

omit [Fintype V] in
theorem se_punto (n : ℕ) (u M : ℤ) (x : V → ℤ) : punto n (pon (u+M) x) =
    punto n (pon u x) + ((M:ℝ) * (punto n (pon u x)).1) • ((0,Pi.single none 1) : ℝ × (Option V → ℝ)) := by
  refine Prod.ext (by simp [punto]) (funext fun v => ?_)
  cases v with
  | none => simp [punto,pon]; ring
  | some v => simp [punto,pon]

/-- Para cada peso de clase C^(S-i) hay una función mansa cuya diferencia de paso M es h^(i+1) G. -/
theorem se_primitiva {M : ℤ} (hM : M ≠ 0) : ∀ (r i : ℕ) (G : ℝ × (Option V → ℝ) → ℝ), S - i = r →
    ContDiff ℝ (r : ℕ∞) G → ∃ D : ℕ → (Option V → ℤ) → ℝ, MansaS S D ∧ ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, 0 < n → ∀ (u : ℤ) (x : V → ℤ), EnCaja K n (pon u x) →
        |D n (pon (u+M) x) - D n (pon u x) - (1/(n:ℝ))^(i+1) * G (punto n (pon u x))| ≤
          C * (1/(n:ℝ))^(S+1) := by
  intro r
  induction r with
  | zero =>
    intro i G hi hG
    refine ⟨fun _ _ => 0,mansaCte 0,fun K => ?_⟩
    obtain ⟨C,hC,hb⟩ := cotaPeso K hG.continuous
    refine ⟨C,hC,fun n hn u x hx => ?_⟩
    obtain ⟨h0,h1⟩ := uno_sobre hn
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg h0 _),mul_comm]
    exact mul_le_mul (hb _ (puntoCaja hn hx)) (pow_le_pow_of_le_one h0 h1 (by omega)) (pow_nonneg h0 _) hC
  | succ r ih =>
    intro i G hi hG
    obtain ⟨P,Q,hP,hQ,e⟩ := se_resto hG ((0,Pi.single none 1) : ℝ × (Option V → ℝ))
      ((ContinuousLinearMap.proj none).comp (ContinuousLinearMap.snd ℝ ℝ (Option V → ℝ)))
      (ContinuousLinearMap.fst ℝ ℝ (Option V → ℝ)) (by simp) (M := (M:ℝ)) (by exact_mod_cast hM)
    obtain ⟨D,hD,hb⟩ := ih (i+1) Q (by omega) hQ
    have hp : MansaS S fun n y => (1/(n:ℝ))^i * P (punto n y) :=
      (mansaPieza ⟨[],i,P⟩ (by simpa [Pieza.Lisa,hi] using hP)).igual fun n _ x => by simp [Pieza.valor]
    refine ⟨_,hp.menos hD,fun K => (hb K).imp fun C hC => ⟨hC.1,fun n hn u x hx => ?_⟩⟩
    refine le_of_eq_of_le ?_ (hC.2 n hn u x hx)
    have e1 := e (punto n (pon u x))
    simp only [ContinuousLinearMap.coe_fst'] at e1
    rw [← se_punto] at e1
    have e2 : (punto n (pon u x)).1 = 1/(n:ℝ) := rfl
    rw [e2] at e1
    rw [← abs_neg]
    congr 1
    linear_combination -(1/(n:ℝ))^i * e1

/-! ## Elegir y sustituir por una parte entera -/

theorem MansaS.se_elige {f g : ℕ → (W → ℤ) → ℝ} (hf : MansaS S f) (hg : MansaS S g) (A : Atomo W) :
    MansaS S fun n y => if A.vale n y then f n y else g n y := by
  have hA := mansaRegion (S := S) [A]
  refine ((hA.por hf).mas (((mansaCte 1).menos hA).por hg)).igual fun n _ y => ?_
  by_cases h : A.vale n y <;> simp [h]

/-- En una función mansa se puede poner la parte entera de una forma afín racional. -/
theorem MansaS.se_piso {f : ℕ → (W → ℤ) → ℝ} (h : MansaS S f) (w₀ : W) (c : W → ℤ) (a b : ℤ) (m : ℕ) :
    MansaS S fun n y => f n (Function.update y w₀ (afin c a b n y / ((m:ℤ)+1))) := by
  let s : ℕ → Cambio W W := fun σ => ⟨fun w v => if w = w₀ then c v else if v = w then (m:ℤ)+1 else 0,
    fun w => if w = w₀ then a else 0,fun w => if w = w₀ then b - σ else 0⟩
  have e0 (σ n : ℕ) (y : W → ℤ) (w : W) :
      (s σ).forma n y w = if w = w₀ then afin c a b n y - σ else ((m:ℤ)+1) * y w := by
    by_cases hw : w = w₀
    · simp [Cambio.forma,afin,s,hw]; ring
    · simp [Cambio.forma,afin,s,hw]
  have hq : (0:ℤ) < (m:ℤ)+1 := by positivity
  refine (MansaS.suma (range (m+1)) fun σ _ => h.lee (s σ) m).igual fun n _ y => ?_
  set ℓ := afin c a b n y
  have r0 := Int.emod_nonneg ℓ hq.ne'
  have r1 := Int.emod_lt_of_pos ℓ hq
  have r2 := Int.emod_add_ediv ℓ ((m:ℤ)+1)
  have r3 : (((ℓ % ((m:ℤ)+1)).toNat : ℕ) : ℤ) = ℓ % ((m:ℤ)+1) := Int.toNat_of_nonneg r0
  rw [sum_eq_single (ℓ % ((m:ℤ)+1)).toNat]
  · have hd : ℓ - (ℓ % ((m:ℤ)+1)).toNat = ((m:ℤ)+1) * (ℓ / ((m:ℤ)+1)) := by rw [r3]; linarith
    rw [Cambio.lee,if_pos]
    · congr 1
      funext w
      rw [e0]
      by_cases hw : w = w₀
      · rw [if_pos hw,hw,Function.update_self,hd,Int.mul_ediv_cancel_left _ hq.ne']
      · rw [if_neg hw,Function.update_of_ne hw,Int.mul_ediv_cancel_left _ hq.ne']
    · intro w
      rw [e0]
      split_ifs
      · exact ⟨_,hd⟩
      · exact ⟨_,rfl⟩
  · intro σ hσ hne
    rw [Cambio.lee,if_neg]
    intro H
    have h1 := H w₀
    rw [e0,if_pos rfl] at h1
    have h2 : (σ:ℤ) % ((m:ℤ)+1) = ℓ % ((m:ℤ)+1) := Int.modEq_iff_dvd.mpr h1
    have h3 : (σ:ℤ) < (m:ℤ)+1 := by exact_mod_cast mem_range.mp hσ
    rw [Int.emod_eq_of_lt (by positivity) h3] at h2
    exact hne (by omega)
  · intro H
    exact absurd (mem_range.mpr (by omega)) H

/-! ## Telescopio -/

/-- El menor w con p ≤ ρ + (m+1) w. -/
def se_techo (m : ℕ) (ρ p : ℤ) : ℤ := (p - ρ + m) / ((m:ℤ)+1)

theorem se_telescopio (F : ℤ → ℝ) (m : ℕ) (ρ : ℤ) {p q : ℤ} (hpq : p ≤ q) :
    ∑ u ∈ Ico p q, (if ((m:ℤ)+1) ∣ u - ρ then F (u+((m:ℤ)+1)) - F u else 0) =
      F (ρ + ((m:ℤ)+1) * se_techo m ρ q) - F (ρ + ((m:ℤ)+1) * se_techo m ρ p) := by
  have hq : (0:ℤ) < (m:ℤ)+1 := by positivity
  refine Int.le_induction (P := fun q => ∑ u ∈ Ico p q, (if ((m:ℤ)+1) ∣ u - ρ then
    F (u+((m:ℤ)+1)) - F u else 0) = F (ρ + ((m:ℤ)+1) * se_techo m ρ q) - F (ρ + ((m:ℤ)+1) * se_techo m ρ p))
    (by simp) (fun q hpq ih => ?_) q hpq
  beta_reduce at ih ⊢
  have e : Ico p (q+1) = insert q (Ico p q) := by ext; simp; omega
  rw [e,sum_insert (by simp),ih]
  unfold se_techo
  by_cases hd : ((m:ℤ)+1) ∣ q - ρ
  · obtain ⟨w,hw⟩ := hd
    have e1 : (q - ρ + m) / ((m:ℤ)+1) = w := by
      rw [hw,add_comm,Int.add_mul_ediv_left _ _ hq.ne',Int.ediv_eq_zero_of_lt (by positivity) (by omega),
        zero_add]
    have e2 : (q + 1 - ρ + m) / ((m:ℤ)+1) = w+1 := by
      rw [show q + 1 - ρ + m = ((m:ℤ)+1) * (w+1) by linarith,Int.mul_ediv_cancel_left _ hq.ne']
    rw [if_pos ⟨w,hw⟩,e1,e2,← hw,show ρ + (q-ρ) = q by ring,
      show ρ + ((m:ℤ)+1)*(w+1) = q + ((m:ℤ)+1) by linarith]
    ring
  · have e1 : (q + 1 - ρ + m) / ((m:ℤ)+1) = (q - ρ + m) / ((m:ℤ)+1) := by
      have a0 := Int.emod_nonneg (q-ρ+m) hq.ne'
      have a1 := Int.emod_lt_of_pos (q-ρ+m) hq
      have a2 := Int.emod_add_ediv (q-ρ+m) ((m:ℤ)+1)
      have a3 : (q-ρ+m) % ((m:ℤ)+1) ≠ m := fun h => hd ⟨(q-ρ+m) / ((m:ℤ)+1),by linarith⟩
      rw [Int.ediv_eq_iff_of_pos hq]
      constructor
      · nlinarith
      · have : (q-ρ+m) % ((m:ℤ)+1) < m := by omega
        nlinarith
    rw [if_neg hd,e1,zero_add]

/-! ## La suma en un tramo, como función de sus extremos -/

/-- Suma normalizada en p ≤ u < q con u ≡ ρ (mod m+1). Las etiquetas son p, q y las de x. -/
def se_suma (m : ℕ) (ρ : ℤ) (π : Pieza (Option V)) (n : ℕ) (y : Bool ⊕ V → ℤ) : ℝ :=
  (1/(n:ℝ)) * ∑ u ∈ Ico (y (.inl false)) (y (.inl true)),
    if ((m:ℤ)+1) ∣ u - ρ then π.valor n (pon u fun v => y (.inr v)) else 0

/-- Leer una función de (v, x) en v = ρ + (m+1)⌈(p-ρ)/(m+1)⌉, con p una de las etiquetas nuevas. -/
theorem MansaS.se_salto {D : ℕ → (Option V → ℤ) → ℝ} (h : MansaS S D) (m : ℕ) (ρ : ℤ) (b : Bool) :
    MansaS S fun n (y : Bool ⊕ V → ℤ) =>
      D n (pon (ρ + ((m:ℤ)+1) * se_techo m ρ (y (.inl b))) fun v => y (.inr v)) := by
  let s : Cambio (Option V) (Bool ⊕ V) := ⟨fun w v => w.elim (if v = .inl b then (m:ℤ)+1 else 0)
    fun w => if v = .inr w then 1 else 0,0,fun w => w.elim ρ fun _ => 0⟩
  refine ((h.afina s).se_piso (.inl b) (fun v => if v = .inl b then 1 else 0) 0 (-ρ+m) m).igual
    fun n _ y => ?_
  congr 1
  funext w
  cases w with
  | none => simp [pon,s,Cambio.forma,afin,se_techo]; ring_nf
  | some w => simp [pon,s,Cambio.forma,afin]

end
end ReinasMalla
