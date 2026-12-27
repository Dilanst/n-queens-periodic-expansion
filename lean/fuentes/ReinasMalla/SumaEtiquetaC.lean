import ReinasMalla.SumaEtiquetaB

/-!
# Suma de una etiqueta, 3: tramo con condiciones

`se_base`: la suma de un peso sin condiciones en p ≤ u < q, u ≡ ρ, es mansa en (p, q, x).
`se_region`: lo mismo con una región cualquiera cuyos módulos dividan a m + 1, por inducción en la lista.
-/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] {S : ℕ}

/-- Tramo sin condiciones. -/
theorem se_base (m : ℕ) (ρ : ℤ) (i : ℕ) (G : ℝ × (Option V → ℝ) → ℝ)
    (h : (⟨[],i,G⟩ : Pieza (Option V)).Lisa S) : MansaS S (se_suma m ρ ⟨[],i,G⟩) := by
  have hq : ((m:ℤ)+1) ≠ 0 := by positivity
  obtain ⟨D,hD,hb⟩ := se_primitiva (S := S) hq (S-i) i G rfl h
  let A : Atomo (Bool ⊕ V) := .positivo (Sum.elim (fun b => if b then 1 else -1) fun _ => 0) 0 0
  have hA (n : ℕ) (y : Bool ⊕ V → ℤ) : A.vale n y ↔ y (.inl false) ≤ y (.inl true) := by
    simp [A,Atomo.vale,afin,Fintype.sum_sum_type]
  refine (((hD.se_salto m ρ true).menos (hD.se_salto m ρ false)).se_elige (mansaCte 0) A).aprox fun K => ?_
  obtain ⟨C,hC,hb⟩ := hb K
  refine ⟨2*K*C,0,by positivity,fun n _ hn y hy => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  set p := y (.inl false)
  set q := y (.inl true)
  set x : V → ℤ := fun v => y (.inr v)
  simp only [hA]
  by_cases hpq : p ≤ q
  · rw [if_pos hpq,← se_telescopio (fun u => D n (pon u x)) m ρ hpq]
    unfold se_suma
    rw [mul_sum,← sum_sub_distrib]
    have hk : ∀ u ∈ Ico p q, |1/(n:ℝ) * (if ((m:ℤ)+1) ∣ u - ρ then
        (⟨[],i,G⟩ : Pieza (Option V)).valor n (pon u x) else 0) -
        (if ((m:ℤ)+1) ∣ u - ρ then D n (pon (u+((m:ℤ)+1)) x) - D n (pon u x) else 0)| ≤
          C * (1/(n:ℝ))^(S+1) := by
      intro u hu
      have hu := mem_Ico.mp hu
      by_cases hd : ((m:ℤ)+1) ∣ u - ρ
      · rw [if_pos hd,if_pos hd]
        have hx : EnCaja K n (pon u x) := by
          intro v
          cases v with
          | none =>
            have h1 := abs_le.mp (hy (.inl false))
            have h2 := abs_le.mp (hy (.inl true))
            exact abs_le.mpr ⟨h1.1.trans hu.1,hu.2.le.trans h2.2⟩
          | some v => exact hy (.inr v)
        refine le_of_eq_of_le ?_ (hb n hn u x hx)
        rw [← abs_neg]
        congr 1
        simp [Pieza.valor]; ring
      · rw [if_neg hd,if_neg hd]
        simpa using (by positivity : 0 ≤ C * (1/(n:ℝ))^(S+1))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hk).trans ?_)
    have hc : ((Ico p q).card : ℝ) ≤ 2*K*n := by
      have h1 := abs_le.mp (hy (.inl false))
      have h2 := abs_le.mp (hy (.inl true))
      have : ((Ico p q).card : ℤ) ≤ 2*K*n := by
        rw [Int.card_Ico,Int.toNat_of_nonneg (by linarith)]
        show q - p ≤ _
        linarith [h1.1,h2.2]
      exact_mod_cast this
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ,one_div,inv_pow]
    field_simp
    ring
  · rw [if_neg hpq,se_suma,Ico_eq_empty (fun h => hpq h.le)]
    simpa using (by positivity : 0 ≤ 2*(K:ℝ)*C/(n:ℝ)^S)

/-! ## Cortes de un tramo -/

theorem se_corta_ini (g : ℤ → ℝ) {P : ℤ → Prop} (p q : ℤ) {p' : ℤ} (h : ∀ u, P u ↔ p' ≤ u) :
    ∑ u ∈ Ico p q, (if P u then g u else 0) = if P p then ∑ u ∈ Ico p q, g u else ∑ u ∈ Ico p' q, g u := by
  rw [← sum_filter]
  split_ifs with hp
  · refine sum_congr (filter_true_of_mem fun u hu => ?_) fun _ _ => rfl
    exact (h u).mpr (((h p).mp hp).trans (mem_Ico.mp hu).1)
  · refine sum_congr ?_ fun _ _ => rfl
    have := (h p).not.mp hp
    ext u; simp only [mem_filter,mem_Ico,h]; omega

theorem se_corta_fin (g : ℤ → ℝ) {P : ℤ → Prop} (p q : ℤ) {q' : ℤ} (h : ∀ u, P u ↔ u < q') :
    ∑ u ∈ Ico p q, (if P u then g u else 0) =
      if P (q-1) then ∑ u ∈ Ico p q, g u else ∑ u ∈ Ico p q', g u := by
  rw [← sum_filter]
  split_ifs with hp
  · refine sum_congr (filter_true_of_mem fun u hu => ?_) fun _ _ => rfl
    have := (h _).mp hp
    have := mem_Ico.mp hu
    exact (h u).mpr (by omega)
  · refine sum_congr ?_ fun _ _ => rfl
    have := (h _).not.mp hp
    ext u; simp only [mem_filter,mem_Ico,h]; omega

/-- Quitar la primera condición de la región. -/
theorem se_primera (m : ℕ) (ρ : ℤ) (A : Atomo (Option V)) (R : List (Atomo (Option V))) (i : ℕ)
    (G : ℝ × (Option V → ℝ) → ℝ) (n : ℕ) (y : Bool ⊕ V → ℤ) :
    se_suma m ρ ⟨A::R,i,G⟩ n y = (1/(n:ℝ)) * ∑ u ∈ Ico (y (.inl false)) (y (.inl true)),
      if A.vale n (pon u fun v => y (.inr v)) then
        (if ((m:ℤ)+1) ∣ u - ρ then (⟨R,i,G⟩ : Pieza (Option V)).valor n (pon u fun v => y (.inr v)) else 0)
      else 0 := by
  unfold se_suma
  refine congrArg _ (sum_congr rfl fun u _ => ?_)
  by_cases h1 : A.vale n (pon u fun v => y (.inr v)) <;> by_cases h2 : ((m:ℤ)+1) ∣ u - ρ <;>
    simp [h1,h2,Pieza.valor]

/-- Condición que no depende de u dentro de la clase de ρ: sale de la suma. -/
theorem se_fija {m : ℕ} {ρ : ℤ} {A : Atomo (Option V)} {R : List (Atomo (Option V))} {i : ℕ}
    {G : ℝ × (Option V → ℝ) → ℝ} (h : MansaS S (se_suma m ρ ⟨R,i,G⟩))
    (hA : ∀ n u (x : V → ℤ), ((m:ℤ)+1) ∣ u - ρ → (A.vale n (pon u x) ↔ A.vale n (pon ρ x))) :
    MansaS S (se_suma m ρ ⟨A::R,i,G⟩) := by
  let s : Cambio (Option V) (Bool ⊕ V) := ⟨fun w v => w.elim 0 fun w => if v = .inr w then 1 else 0,0,
    fun w => w.elim ρ fun _ => 0⟩
  have hs (n : ℕ) (y : Bool ⊕ V → ℤ) : s.forma n y = pon ρ fun v => y (.inr v) := by
    funext w
    cases w <;> simp [s,Cambio.forma,afin,pon]
  refine (((mansaRegion [A]).afina s).por h).igual fun n _ y => ?_
  rw [se_primera,hs]
  by_cases hv : A.vale n (pon ρ fun v => y (.inr v))
  · simp only [List.mem_singleton,forall_eq,hv,if_true,one_mul,se_suma]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    by_cases h2 : ((m:ℤ)+1) ∣ u - ρ
    · rw [if_pos ((hA n u _ h2).mpr hv)]
    · simp [h2]
  · simp only [List.mem_singleton,forall_eq,hv,if_false,zero_mul]
    rw [sum_eq_zero fun u _ => ?_,mul_zero]
    by_cases h2 : ((m:ℤ)+1) ∣ u - ρ
    · rw [if_neg ((hA n u _ h2).not.mpr hv)]
    · simp [h2]

/-! ## Desigualdades -/

/-- Coeficientes de la forma c·(v, x) cuando v es una de las dos etiquetas nuevas, p o q. -/
def se_forma (c : Option V → ℤ) (b₀ : Bool) : Bool ⊕ V → ℤ :=
  Sum.elim (fun b => if b = b₀ then c none else 0) fun v => c (some v)

theorem se_forma_vale (c : Option V → ℤ) (b₀ : Bool) (a b d : ℤ) (n : ℕ) (y : Bool ⊕ V → ℤ) :
    afin (se_forma c b₀) a (b + c none * d) n y = afin c a b n (pon (y (.inl b₀) + d) fun v => y (.inr v)) := by
  simp only [afin,se_forma,Fintype.sum_sum_type,Fintype.sum_option,Sum.elim_inl,Sum.elim_inr,pon,ite_mul,
    zero_mul,sum_ite_eq',mem_univ,if_true]
  ring

theorem se_afin_pon (c : Option V → ℤ) (a b : ℤ) (n : ℕ) (u : ℤ) (x : V → ℤ) :
    afin c a b n (pon u x) = c none * u + afin (fun v => c (some v)) a b n x := by
  simp only [afin,Fintype.sum_option,pon]; ring

/-- La parte de la forma sin la etiqueta sumada, leída en las etiquetas nuevas. -/
theorem se_afin_inr (c : V → ℤ) (e a b : ℤ) (n : ℕ) (y : Bool ⊕ V → ℤ) :
    afin (Sum.elim (fun _ => 0) fun v => e * c v) (e*a) b n y = e * (afin c a 0 n fun v => y (.inr v)) + b := by
  simp only [afin,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,zero_add,mul_add,
    mul_sum,mul_assoc,add_zero]

/-- Cota inferior. -/
theorem se_inferior {m : ℕ} {ρ : ℤ} {R : List (Atomo (Option V))} {i : ℕ} {G : ℝ × (Option V → ℝ) → ℝ}
    (h : MansaS S (se_suma m ρ ⟨R,i,G⟩)) (c : Option V → ℤ) (a b : ℤ) (k : ℕ) (hk : c none = (k:ℤ)+1) :
    MansaS S (se_suma m ρ ⟨.positivo c a b::R,i,G⟩) := by
  have hq : (0:ℤ) < (k:ℤ)+1 := by positivity
  refine (h.se_elige (h.se_piso (.inl false) (Sum.elim (fun _ => 0) fun v => -1 * c (some v)) (-1*a) (-b+k) k)
    (.positivo (se_forma c false) a (b + c none * 0))).igual fun n _ y => ?_
  rw [se_primera,se_corta_ini _ (P := fun u => (Atomo.positivo c a b).vale n (pon u fun v => y (.inr v)))
    (p' := (afin (Sum.elim (fun _ => 0) fun v => -1 * c (some v)) (-1*a) (-b+k) n y / ((k:ℤ)+1)))]
  · simp only [Atomo.vale,se_forma_vale,add_zero]
    split_ifs
    · rfl
    · simp [se_suma]
  · intro u
    simp only [Atomo.vale]
    rw [se_afin_pon,hk,se_afin_inr,← Int.lt_add_one_iff (b := u),Int.ediv_lt_iff_lt_mul hq]
    have : afin (fun v => c (some v)) a b n (fun v => y (.inr v)) =
      afin (fun v => c (some v)) a 0 n (fun v => y (.inr v)) + b := by unfold afin; ring
    rw [this]
    constructor <;> intro H <;> linarith

/-- Cota superior. -/
theorem se_superior {m : ℕ} {ρ : ℤ} {R : List (Atomo (Option V))} {i : ℕ} {G : ℝ × (Option V → ℝ) → ℝ}
    (h : MansaS S (se_suma m ρ ⟨R,i,G⟩)) (c : Option V → ℤ) (a b : ℤ) (k : ℕ) (hk : c none = -((k:ℤ)+1)) :
    MansaS S (se_suma m ρ ⟨.positivo c a b::R,i,G⟩) := by
  have hq : (0:ℤ) < (k:ℤ)+1 := by positivity
  refine (h.se_elige (h.se_piso (.inl true) (Sum.elim (fun _ => 0) fun v => 1 * c (some v)) (1*a)
    (b+(k+1)) k) (.positivo (se_forma c true) a (b + c none * (-1)))).igual fun n _ y => ?_
  rw [se_primera,se_corta_fin _ (P := fun u => (Atomo.positivo c a b).vale n (pon u fun v => y (.inr v)))
    (q' := (afin (Sum.elim (fun _ => 0) fun v => 1 * c (some v)) (1*a) (b+(k+1)) n y / ((k:ℤ)+1)))]
  · simp only [Atomo.vale,se_forma_vale,← sub_eq_add_neg]
    split_ifs
    · rfl
    · simp [se_suma]
  · intro u
    simp only [Atomo.vale]
    rw [se_afin_pon,hk,se_afin_inr,← Int.add_one_le_iff,Int.le_ediv_iff_mul_le hq]
    have : afin (fun v => c (some v)) a b n (fun v => y (.inr v)) =
      afin (fun v => c (some v)) a 0 n (fun v => y (.inr v)) + b := by unfold afin; ring
    rw [this]
    constructor <;> intro H <;> linarith

/-! ## Región cualquiera -/

/-- Los módulos de la condición dividen a M. -/
def se_divide (M : ℤ) : Atomo V → Prop
  | .positivo _ _ _ => True
  | .divide r _ _ _ => ((r:ℤ)+1) ∣ M

theorem se_region (m : ℕ) (ρ : ℤ) (i : ℕ) (G : ℝ × (Option V → ℝ) → ℝ) : ∀ R : List (Atomo (Option V)),
    (∀ A ∈ R, se_divide ((m:ℤ)+1) A) → (⟨R,i,G⟩ : Pieza (Option V)).Lisa S →
    MansaS S (se_suma m ρ ⟨R,i,G⟩) := by
  intro R
  induction R with
  | nil => exact fun _ h => se_base m ρ i G h
  | cons A R ih =>
    intro hR h
    have h0 := ih (fun B hB => hR B (List.mem_cons_of_mem _ hB)) h
    have hA := hR A List.mem_cons_self
    cases A with
    | divide r c a b =>
      refine se_fija h0 fun n u x hu => ?_
      simp only [Atomo.vale,se_afin_pon]
      have h1 : ((r:ℤ)+1) ∣ c none * (u - ρ) := (dvd_trans hA hu).mul_left _
      have e : c none * u + afin (fun v => c (some v)) a b n x =
        c none * (u-ρ) + (c none * ρ + afin (fun v => c (some v)) a b n x) := by ring
      rw [e]
      exact Int.dvd_add_right h1
    | positivo c a b =>
      rcases lt_trichotomy (c none) 0 with hc | hc | hc
      · exact se_superior h0 c a b (-(c none) - 1).toNat (by omega)
      · refine se_fija h0 fun n u x _ => ?_
        simp only [Atomo.vale,se_afin_pon,hc,zero_mul]
      · exact se_inferior h0 c a b (c none - 1).toNat (by omega)

end
end ReinasMalla
