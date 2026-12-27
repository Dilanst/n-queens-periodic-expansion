import ReinasEmpareja

/-! Un hueco marcado sobre una matriz de torres. Se integra con peso
sin normalizar, incluso si la prescripción previa tiene masa cero. -/
namespace ReinasNexos.Libre
open Finset ReinasExtraccion ReinasRecorte ReinasEmpareja.Prescribe
open ReinasDiscos.Ancla (Clase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2600

variable {s q : ℕ} {D : Fin s → Fin s → ℝ} {C ρ B : ℝ}
    {T : Finset (Fin s × Fin s)} {i j : Fin s}

def I (i j : Fin s) (σ : Perm s) : ℝ := if σ j = i then 1 else 0

def Z (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s)) (j : Fin s) :=
  ∑ σ, peso D T j σ

theorem Zpos (h : Clase D C ρ) (T : Finset (Fin s × Fin s)) (j : Fin s) :
    0 ≤ Z D T j := sum_nonneg fun σ _ => noNeg h T j σ

theorem Ip (i j : Fin s) (σ : Perm s) : 0 ≤ I i j σ := by
  unfold I
  split <;> simp

theorem entradaI (h : Clase D C ρ) (σ : Perm s) (i j : Fin s) :
    (∑ c, D (σ j) c * I i c σ) ≤ C/s := by
  simp only [I,Equiv.apply_eq_iff_eq_symm_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true]
  exact entrada h _ _

theorem omitir (h : Clase D C ρ) (ht : T.card ≤ q) (u : Fin s) :
    ∑ c ∈ T.image Prod.snd, D u c ≤ (q:ℝ)*(C/s) := by
  have hc : 0 ≤ C/s := (h.entrada u u).1.trans (entrada h _ _)
  have hq : ((T.image Prod.snd).card:ℝ) ≤ q := by exact_mod_cast card_image_le.trans ht
  exact (sum_le_card_nsmul _ _ _ (fun c _ => entrada h u c)).trans (by
    rw [nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hq hc)

theorem conserva (D : Fin s → Fin s → ℝ) (hf : ∀ i, ∑ j, D i j = 1)
    (hj : j ∉ T.image Prod.snd) (f : Perm s → ℝ) :
    (∑ σ, peso D T j σ * f σ) =
      ∑ σ, peso D T j σ * (paso D T j f σ + (∑ c ∈ T.image Prod.snd, D (σ j) c)*f σ) := by
  have had := adjunto D hj (fun _ => 1) f
  simp only [mul_one] at had
  simp only [mul_add,sum_add_distrib]
  rw [had,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hq : paso D T j (fun _ => 1) σ + (∑ c ∈ T.image Prod.snd, D (σ j) c) = 1 := by
    unfold paso
    simp only [mul_one]
    rw [add_comm,sum_add_sum_compl,hf]
  linear_combination -peso D T j σ * f σ * hq

theorem entradaExacta (D : Fin s → Fin s → ℝ) (hi : i ∉ T.image Prod.fst)
    (j : Fin s) (σ : Perm s) :
    peso D T j σ * paso D T j (I i j) σ = peso D T j σ * D (σ j) (σ.symm i) := by
  by_cases h : ∀ e ∈ T, σ e.2 = e.1
  · have he : σ.symm i ∈ (T.image Prod.snd)ᶜ := by
      apply mem_compl.mpr
      intro he
      obtain ⟨e,he,heq⟩ := mem_image.mp he
      apply hi
      exact mem_image.mpr ⟨e,he,by rw [← h e he,heq,Equiv.apply_symm_apply]⟩
    have hx (c : Fin s) : mueve j c σ j = σ c := by simp [mueve]
    simp only [paso,I,hx,Equiv.apply_eq_iff_eq_symm_apply,mul_ite,mul_one,mul_zero,
      sum_ite_eq',he,if_true]
  · simp only [peso,if_neg h,zero_mul]

theorem inserta (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s)) (i j : Fin s) :
    masaPrescrita D (insert (i,j) T) = D i j * (∑ σ, peso D T j σ * I i j σ) := by
  rw [← cierraMarca,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases e : σ j = i <;> simp [ReinasEmpareja.Prescribe.marca,I,e,mul_comm]

theorem saldo (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (ht : T.card ≤ q) (hi : i ∉ T.image Prod.fst) (hj : j ∉ T.image Prod.snd) :
    |(∑ σ, peso D T j σ * I i j σ) - ∑ σ, peso D T j σ * D (σ j) (σ.symm i)| ≤
      (q:ℝ)*(C/s)*(∑ σ, peso D T j σ * I i j σ) := by
  have hh := conserva D hf hj (I i j)
  simp only [mul_add,sum_add_distrib,entradaExacta D hi] at hh
  rw [hh,add_sub_cancel_left,← hh,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun σ _ => ?_
  have hw := noNeg h T j σ
  have hu := Ip i j σ
  have hp : 0 ≤ ∑ c ∈ T.image Prod.snd, D (σ j) c := sum_nonneg fun c _ => (h.entrada _ _).1
  rw [abs_of_nonneg (mul_nonneg hw (mul_nonneg hp hu)),mul_left_comm]
  exact mul_le_mul_of_nonneg_right (omitir h ht _) (mul_nonneg hw hu)

theorem visita (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (ht : T.card ≤ q) (hi : i ∉ T.image Prod.fst) (hj : j ∉ T.image Prod.snd)
    (hs : 2*(q:ℝ)*C ≤ s) :
    (∑ σ, peso D T j σ * I i j σ) ≤ 2*(C/s)*Z D T j := by
  have hu : 0 ≤ ∑ σ, peso D T j σ * I i j σ :=
    sum_nonneg fun σ _ => mul_nonneg (noNeg h T j σ) (Ip _ _ _)
  have hs' : (q:ℝ)*(C/s) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (tam h)]; linarith
  have ha : (∑ σ, peso D T j σ * D (σ j) (σ.symm i)) ≤ C/s * Z D T j := by
    unfold Z
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [mul_comm (C/s)]
    exact mul_le_mul_of_nonneg_left (entrada h _ _) (noNeg h T j σ)
  linarith only [(abs_le.mp (saldo h hf ht hi hj)).2,ha,mul_le_mul_of_nonneg_right hs' hu]

end
end ReinasNexos.Libre


namespace ReinasNexos.Realimenta
open Finset ReinasExtraccion ReinasRecorte ReinasEmpareja.Prescribe ReinasNexos.Libre
open ReinasDiscos.Ancla (Clase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2500

variable {s q : ℕ} {D : Fin s → Fin s → ℝ} {C ρ B : ℝ}
    {T : Finset (Fin s × Fin s)} {i j : Fin s}
    {G : Perm s → Fin s → Fin s → ℝ} {l : Perm s → Fin s}

/-- La columna de destino puede estar fija o seguir una fila marcada. -/
def estable (l : Perm s → Fin s) (i j : Fin s) : Prop :=
  ∀ (σ : Perm s) (c : Fin s), σ j ≠ i → σ c ≠ i → l (mueve j c σ) = l σ

theorem marcaEstable (i j : Fin s) : estable (fun σ => σ.symm i) i j := by
  intro σ c hj hc
  apply ((mueve j c σ).symm_apply_eq).mpr
  have hj' : σ.symm i ≠ j := fun e => hj (((σ.symm_apply_eq).mp e).symm)
  have hc' : σ.symm i ≠ c := fun e => hc (((σ.symm_apply_eq).mp e).symm)
  simp [mueve,Equiv.swap_apply_of_ne_of_ne hj' hc']

def gira (G : Perm s → Fin s → Fin s → ℝ) (l : Perm s → Fin s) (j : Fin s)
    (T : Finset (Fin s × Fin s)) (σ : Perm s) (c : Fin s) :=
  if c ∈ T.image Prod.snd then G σ (σ j) (l σ)
  else G (mueve j c σ) (σ c) (l (mueve j c σ))

theorem giraMedia (D : Fin s → Fin s → ℝ) (hf : ∀ i, ∑ j, D i j = 1)
    (hj : j ∉ T.image Prod.snd) (G : Perm s → Fin s → Fin s → ℝ) (l : Perm s → Fin s) :
    (∑ σ, peso D T j σ * G σ (σ j) (l σ)) =
    ∑ σ, peso D T j σ * ∑ c, D (σ j) c * gira G l j T σ c := by
  rw [conserva D hf hj (fun σ => G σ (σ j) (l σ))]
  refine sum_congr rfl fun σ _ => congrArg (fun z => peso D T j σ * z) ?_
  rw [← sum_add_sum_compl (T.image Prod.snd) (fun c => D (σ j) c * gira G l j T σ c),add_comm, sum_mul]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun c hc => ?_
    rw [gira,if_pos hc]
  · refine sum_congr rfl fun c hc => ?_
    simp only [gira,if_neg (mem_compl.mp hc),show mueve j c σ j = σ c by simp [mueve]]

theorem errorColumna (hl : estable l i j)
    (hg : ∀ σ i j, |G σ i j| ≤ B/s)
    (ha : ∀ (σ : Perm s) (a b u v : Fin s),
      |G σ u v - G (mueve a b σ) u v| ≤ 4*(B/s)^2)
    (T : Finset (Fin s × Fin s)) (σ : Perm s) (c : Fin s) :
    |gira G l j T σ c - G σ (σ c) (l σ)| ≤ 4*(B/s)^2 +
      2*(B/s)*(I i j σ + I i c σ + if c ∈ T.image Prod.snd then 1 else 0) := by
  have hb : 0 ≤ B/s := (abs_nonneg _).trans (hg σ i j)
  by_cases hh : c ∉ T.image Prod.snd ∧ σ j ≠ i ∧ σ c ≠ i
  · rw [gira,if_neg hh.1,hl σ c hh.2.1 hh.2.2,abs_sub_comm]
    simpa [I,hh.1,hh.2.1,hh.2.2] using ha σ j c (σ c) (l σ)
  have he : (1:ℝ) ≤ I i j σ + I i c σ + if c ∈ T.image Prod.snd then 1 else 0 := by
    unfold I
    split_ifs <;> norm_num
    tauto
  have hx : |gira G l j T σ c| ≤ B/s := by unfold gira; split <;> exact hg _ _ _
  refine (abs_sub _ _).trans ((add_le_add hx (hg _ _ _)).trans ?_)
  linarith only [sq_nonneg (B/s),mul_le_mul_of_nonneg_left he hb]


theorem cotaInterior (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (ht : T.card ≤ q) (hl : estable l i j)
    (hg : ∀ σ i j, |G σ i j| ≤ B/s)
    (ha : ∀ (σ : Perm s) (a b u v : Fin s),
      |G σ u v - G (mueve a b σ) u v| ≤ 4*(B/s)^2)
    (σ : Perm s) :
    |∑ c, D (σ j) c * (gira G l j T σ c - G σ (σ c) (l σ))| ≤
      (4*(B/s)^2+2*(1+(q:ℝ))*(B/s)*(C/s)) + 2*(B/s)*I i j σ := by
  have hb : 0 ≤ B/s := (abs_nonneg _).trans (hg σ i j)
  calc
    _ ≤ ∑ c, D (σ j) c * (4*(B/s)^2 + 2*(B/s)*
          (I i j σ + I i c σ + if c ∈ T.image Prod.snd then 1 else 0)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
      rw [abs_mul,abs_of_nonneg (h.entrada _ _).1]
      exact mul_le_mul_of_nonneg_left (errorColumna hl hg ha T σ c) (h.entrada _ _).1
    _ = 4*(B/s)^2 + 2*(B/s) * (I i j σ + (∑ c, D (σ j) c * I i c σ) +
        ∑ c ∈ T.image Prod.snd, D (σ j) c) := by
      simp_rw [mul_add, mul_left_comm (D (σ j) _) (2*(B/s)) _,sum_add_distrib]
      simp only [← mul_sum,← sum_mul,hf,one_mul,mul_ite,mul_one,mul_zero,← sum_filter,
        filter_mem_eq_inter,univ_inter]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (entradaI h σ i j) hb,
        mul_le_mul_of_nonneg_left (omitir h ht (σ j)) hb]


def coste (B C : ℝ) (q : ℕ) := 4*B^2 + 2*(3+(q:ℝ))*B*C

theorem promedio (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (ht : T.card ≤ q) (hi : i ∉ T.image Prod.fst) (hj : j ∉ T.image Prod.snd)
    (hs : 2*(q:ℝ)*C ≤ s) (hl : estable l i j)
    (he : ∀ σ i j, G σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G σ (σ c) j)
    (hg : ∀ σ i j, |G σ i j| ≤ B/s)
    (ha : ∀ (σ : Perm s) (a b u v : Fin s),
      |G σ u v - G (mueve a b σ) u v| ≤ 4*(B/s)^2) :
    |(∑ σ, peso D T j σ * D (σ j) (l σ)) - (s:ℝ)⁻¹ * Z D T j| ≤
      coste B C q/s^2 * Z D T j := by
  have hb : 0 ≤ B/s := (abs_nonneg _).trans (hg (Equiv.refl _) i j)
  have hr : (∑ σ, peso D T j σ * D (σ j) (l σ)) - (s:ℝ)⁻¹ * Z D T j =
      ∑ σ, peso D T j σ * ∑ c, D (σ j) c * (gira G l j T σ c - G σ (σ c) (l σ)) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [← giraMedia D hf hj G l]
    unfold Z
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [he σ (σ j) (l σ)]
    ring
  rw [hr]
  calc
    _ ≤ ∑ σ, peso D T j σ * ((4*(B/s)^2+2*(1+(q:ℝ))*(B/s)*(C/s)) + 2*(B/s)*I i j σ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
      rw [abs_mul,abs_of_nonneg (noNeg h T j σ)]
      exact mul_le_mul_of_nonneg_left (cotaInterior h hf ht hl hg ha σ) (noNeg h _ _ _)
    _ = Z D T j * (4*(B/s)^2+2*(1+(q:ℝ))*(B/s)*(C/s)) +
          2*(B/s)*(∑ σ, peso D T j σ * I i j σ) := by
      unfold Z
      rw [sum_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ Z D T j * (4*(B/s)^2+2*(1+(q:ℝ))*(B/s)*(C/s)) + 2*(B/s)*(2*(C/s)*Z D T j) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (visita h hf ht hi hj hs) (by positivity))
    _ = _ := by unfold coste; ring

theorem pasoRelativo {x y z S a : ℝ} (hs : 0 < S) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (ht : 2*a ≤ S) (hx : |x-S⁻¹*z| ≤ a/S^2*z) (hy : |y-S⁻¹*z| ≤ a/S^2*z) :
    |x-y| ≤ 4*a/S * y := by
  have h : a/S^2*z ≤ S⁻¹*z/2 := by
    calc
      _ ≤ (S/2)/S^2*z := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [ht]) (by positivity)) hz
      _ = _ := by field_simp <;> ring
  have hb : S⁻¹*z/2 ≤ y := by linarith only [h,(abs_le.mp hy).1]
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*a/S by positivity)
  have he : 4*a/S * (S⁻¹*z/2) = 2*(a/S^2*z) := by ring
  rw [he] at hc
  exact (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hy).1,(abs_le.mp hy).2] : - (2*(a/S^2*z)) ≤ x-y ∧ x-y ≤ 2*(a/S^2*z))).trans hc

def constante (B C : ℝ) (q : ℕ) := coste B C q + 2*(q:ℝ)*C^2

theorem pasoFisico (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (ht : T.card ≤ q) (hi : i ∉ T.image Prod.fst) (hj : j ∉ T.image Prod.snd)
    (hs : 2*(q:ℝ)*C ≤ s) (hs' : 2*constante B C q ≤ s) (hc : 0 < C) (hb : 0 < B)
    (he : ∀ σ i j, G σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G σ (σ c) j)
    (hg : ∀ σ i j, |G σ i j| ≤ B/s)
    (ha : ∀ (σ : Perm s) (a b u v : Fin s),
      |G σ u v - G (mueve a b σ) u v| ≤ 4*(B/s)^2) :
    |pIncluye D (insert (i,j) T) - D i j * pIncluye D T| ≤
      4*constante B C q/s * (D i j * pIncluye D T) := by
  have hz := Zpos h T j
  have hy := promedio h hf ht hi hj hs (l:=fun _ => j) (by intro; intros; rfl) he hg ha
  rw [cierra] at hy
  have hx := promedio h hf ht hi hj hs (marcaEstable i j) he hg ha
  have hd := (saldo h hf ht hi hj).trans (mul_le_mul_of_nonneg_left
    (visita h hf ht hi hj hs) (by positivity))
  have hc' : 0 ≤ constante B C q := by unfold constante coste; positivity
  have hm : |(∑ σ, peso D T j σ * I i j σ) - masaPrescrita D T| ≤
      4*constante B C q/s * masaPrescrita D T := by
    apply pasoRelativo (tam h) hz hc' hs'
    · refine (abs_sub_le _ _ _).trans ((add_le_add hd hx).trans_eq ?_)
      unfold constante
      ring
    refine hy.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hz)
    exact le_add_of_nonneg_right (by positivity)
  unfold pIncluye
  rw [inserta,← mul_div_assoc,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_nonneg (h.entrada i j).1,abs_of_nonneg (perPos h)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (h.entrada i j).1)
    (perPos h)).trans_eq ?_
  ring

/-- Se toma a priori una sola constante, incluso cuando crece el número
de casillas prescritas. -/
def escala (B C : ℝ) := 2*C + 4*(4*B^2+6*B*C+2*C^2)

theorem corta (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hi : i ∉ T.image Prod.fst) (hj : j ∉ T.image Prod.snd)
    (hs : escala B C*((T.card:ℝ)+1) ≤ s) (hc : 0 < C) (hb : 0 < B)
    (he : ∀ σ i j, G σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G σ (σ c) j)
    (hg : ∀ σ i j, |G σ i j| ≤ B/s)
    (ha : ∀ (σ : Perm s) (a b u v : Fin s),
      |G σ u v - G (mueve a b σ) u v| ≤ 4*(B/s)^2) :
    |pIncluye D (insert (i,j) T) - D i j * pIncluye D T| ≤
      (escala B C*((T.card:ℝ)+1)/s) * (D i j * pIncluye D T) := by
  have h₁ : 2*(T.card:ℝ)*C ≤ (s:ℝ) := by
    refine le_trans ?_ hs
    unfold escala
    have hh : 0 ≤ 2*C + 4*(4*B^2+6*B*C+2*C^2)*((T.card:ℝ)+1) := by positivity
    linarith only [hh]
  have h₂ : 4*constante B C T.card ≤ escala B C*((T.card:ℝ)+1) := by
    unfold escala constante coste
    have hh : 0 ≤ 2*C*((T.card:ℝ)+1)+4*(4*B^2*(T.card:ℝ)+4*B*C*T.card+2*C^2) := by positivity
    linarith only [hh]
  have h₃ : 2*constante B C T.card ≤ (s:ℝ) := by
    have hx := h₂.trans hs
    linarith only [hx,tam h]
  have hp : 0 ≤ pIncluye D T := div_nonneg (masaPos h T) (perPos h)
  exact (pasoFisico h hf le_rfl hi hj h₁ h₃ hc hb he hg ha).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ (tam h).le)
      (mul_nonneg (h.entrada i j).1 hp))

end
end ReinasNexos.Realimenta
