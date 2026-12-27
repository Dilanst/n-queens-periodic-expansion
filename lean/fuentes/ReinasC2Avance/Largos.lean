import ReinasC2Paso.Empalme

/-! Tramo largo del menor. En la estimación de una prescripción se conserva
el valor de cada entrada prescrita. Esto permite pasar al menor después de
dividir por el producto exacto, aunque las entradas sean muy desiguales. -/
namespace ReinasC2Avance.Largos
open Finset Filter ReinasExtraccion
open ReinasRecorte (perHoja)
open ReinasEmpareja ReinasCierreDos ReinasC2Paso ReinasUnion
open ReinasDiscos.Ancla (Clase)
open ReinasNexos.Escala (Equilibrio)
open ReinasNexos.Factores (unionDe)
open ReinasEmpareja.Local (Sitio)
open ReinasEmpareja.Bosque (piezas)
open ReinasUnion.Actividad (choque)
open ReinasUnion.Norma (precio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

variable {s k : ℕ} {C σ : ℝ} {M : Fin s → Fin s → ℝ}
  {A U : Finset (Sitio s)} {j : Fin s} {u₁ v₁ : Fin s → ℝ}

open ReinasEmpareja.Prescribe

/-- En el paso adjunto sólo sobrevive la columna que tiene la fila i.
Al segundo factor se le conserva su peso en vez de cobrarle C/s. -/
theorem marcaFina (hM : Clase M C σ) (U : Finset (Sitio s)) (i j : Fin s) (π : Perm s) :
    paso M U j (marca M i j) π ≤ C/s * M i j := by
  have ha (c : Fin s) : mueve j c π j = π c := by simp [mueve]
  calc
    _ ≤ ∑ c : Fin s, M (π j) c * marca M i j (mueve j c π) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
        mul_nonneg (hM.entrada _ _).1 ?_
      unfold marca
      split
      · exact (hM.entrada _ _).1
      · exact le_rfl
    _ = M (π j) (π.symm i) * M i j := by
      simp only [marca,ha,Equiv.apply_eq_iff_eq_symm_apply,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,if_true,Equiv.apply_symm_apply]
    _ ≤ _ := mul_le_mul_of_nonneg_right (entrada hM _ _) (hM.entrada _ _).1

theorem agregaFino (hM : Clase M C σ) (hf : ∀ i, ∑ j, M i j = 1)
    (hc : ∀ j, ∑ i, M i j = 1) (m : Margen C σ k)
    (ht : 4*(k:ℝ)*(k+(U.card:ℝ))*C^2 ≤ s) (hj : j ∉ U.image Prod.snd) (i : Fin s) :
    masaPrescrita M (insert (i,j) U) ≤ 2*C*M i j * masaPrescrita M U := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m.largo.ne'
  have hs := tam hM
  have hc₀ := zero_lt_one.trans_le hM.uno
  let f := activo M U j n
  calc
    _ = ∑ π, peso M U j π * marca M i j π := (cierraMarca M U i j).symm
    _ ≤ (∑ π, peso M U j π * marca M i j π * paso M U j f π) * (2*s) := by
      rw [sum_mul]
      refine sum_le_sum fun π _ => ?_
      rw [mul_assoc (peso M U j π * _),mul_comm (paso _ _ _ _ _)]
      refine le_mul_of_one_le_right (mul_nonneg (noNeg hM _ _ _) ?_)
        (uniformeActivo hM hf hc m ht j π)
      unfold marca
      split
      · exact (hM.entrada _ _).1
      · exact le_rfl
    _ ≤ ((∑ π, peso M U j π * f π) * (C/s * M i j)) * (2*s) := by
      rw [adjunto M hj]
      conv_rhs => rw [sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum fun π _ =>
        mul_le_mul_of_nonneg_left (marcaFina hM U i j π)
          (mul_nonneg (noNeg hM _ _ _) (actPos hM _ _ _ _))) (by positivity)
    _ ≤ (masaPrescrita M U * (C/s * M i j)) * (2*s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (actLe hM hf hj n)
        (mul_nonneg (by positivity) (hM.entrada _ _).1)) (by positivity)
    _ = _ := by field_simp; ring

theorem productoFino (hM : Clase M C σ) (hf : ∀ i, ∑ j, M i j = 1)
    (hc : ∀ j, ∑ i, M i j = 1) (m : Margen C σ k)
    (ht : 4*(k:ℝ)*(k+(U.card:ℝ))*C^2 ≤ s) (he : ejesLibres U) :
    masaPrescrita M U ≤ (∏ e ∈ U, M e.1 e.2) * ((2*C)^U.card * perHoja M) := by
  induction U using Finset.induction_on with
  | empty => simp [masaPrescrita,enPerm,perHoja]
  | @insert e U hn ih =>
    obtain ⟨i,j⟩ := e
    rw [card_insert_of_not_mem hn] at ht ⊢
    have hh : 4*(k:ℝ)*(k+(U.card:ℝ))*C^2 ≤ s := by
      refine le_trans ?_ ht
      gcongr
      exact Nat.le_succ _
    have hu : ejesLibres U :=
      ⟨he.1.mono (show (↑U : Set (Sitio s)) ⊆ ↑(insert (i,j) U) from
        fun _ h => mem_insert_of_mem h),he.2.mono (fun _ h => mem_insert_of_mem h)⟩
    have hj : j ∉ U.image Prod.snd := by
      intro h
      obtain ⟨e,he',heq⟩ := mem_image.mp h
      have eq : e = (i,j) := he.2 (mem_insert_of_mem he') (mem_insert_self _ _) heq
      exact hn (eq ▸ he')
    have hc₀ := zero_lt_one.trans_le hM.uno
    refine (agregaFino hM hf hc m hh hj i).trans
      ((mul_le_mul_of_nonneg_left (ih hh hu) (mul_nonneg (by positivity)
        (hM.entrada i j).1)).trans_eq ?_)
    rw [prod_insert hn,pow_succ]
    dsimp only
    ring

theorem enMascara (he : Equilibrio A C σ M u₁ v₁) (hu : U ⊆ A) :
    0 < ∏ e ∈ U, M e.1 e.2 := by
  refine prod_pos fun e he' => lt_of_le_of_ne (he.1.entrada _ _).1 ?_
  intro hz
  have hv := he.2.2.2.1 e.1 e.2
  rw [if_pos (show (e.1,e.2) ∈ A from hu he'),← hz,mul_zero] at hv
  exact one_ne_zero hv

/-- El tamaño exigido y el exponente se escogen antes de conocer la
máscara. El régimen corto utiliza la mezcla del camino de intercambios.
En el resto, s queda controlado por la cardinalidad de la prescripción. -/
theorem uniforme (C : ℝ) {σ : ℝ} (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ᶠ s : ℕ in atTop,
      ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      Equilibrio A C σ M u v → ∀ U ⊆ A,
        |UnionFisica.factor M U| ≤ Real.exp (c₀ * U.card) := by
  obtain ⟨k,m⟩ := existeMargen C hσ
  let K := 8*(k:ℝ)*C^2*(C+3)
  let c₀ := max (2*C) K
  have h₁ : 2*C ≤ c₀ := le_max_left _ _
  have h₀ := zero_lt_one.trans_le hC
  refine ⟨c₀,le_trans (by linarith : 1 ≤ 2*C) h₁,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (8*(k:ℝ)*k*C^2)] with s hs
  intro A M u v he U hu
  have hM := he.1
  have hf := he.2.1
  have hc := he.2.2.1
  have hk : 4*(k:ℝ)*k*C^2 ≤ s := by
    linarith only [hs,mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg C)]
  have hfloor := piso hM hf hc m hk
  have hp := (Real.exp_pos _).trans_le hfloor
  by_cases ha : ejesLibres U
  · have hm := menorLe hM (Nat.sub_le s (U.image Prod.fst).card)
      (menor (U.image Prod.fst) (prolonga ha) M)
      (fun _ _ => (hM.entrada _ _).1) (fun _ _ => entrada hM _ _)
    rw [UnionFisica.factor,dif_pos ha,abs_of_nonneg (div_nonneg hm.1 hp.le),div_le_iff₀ hp]
    by_cases ht : 4*(k:ℝ)*(k+(U.card:ℝ))*C^2 ≤ s
    · have hq := productoFino hM hf hc m ht ha
      rw [masaConMenor M ha] at hq
      refine (le_of_mul_le_mul_left hq (enMascara he hu)).trans ?_
      rw [mul_comm c₀,Real.exp_nat_mul]
      have h₂ : 2*C ≤ Real.exp c₀ :=
        h₁.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ _) hp.le
    have hx : (s:ℝ) ≤ 8*k*C^2*U.card := by linarith only [hs,not_le.mp ht]
    have hy : (s:ℝ)*C ≤ c₀*U.card + -3*(s:ℝ) := by
      have ha' := mul_le_mul_of_nonneg_right (show K ≤ c₀ from le_max_right _ _)
        (Nat.cast_nonneg U.card)
      dsimp only [K] at ha'
      linarith only [ha',mul_le_mul_of_nonneg_right hx (show 0 ≤ C+3 by positivity)]
    refine hm.2.trans ?_
    calc
      _ ≤ (Real.exp C)^s := pow_le_pow_left₀ h₀.le (by linarith only [Real.add_one_le_exp C]) _
      _ ≤ Real.exp (c₀*U.card) * Real.exp (-3*s) := by
        rw [← Real.exp_nat_mul,← Real.exp_add]
        exact Real.exp_le_exp.mpr hy
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (Real.exp_pos _).le
  rw [UnionFisica.factor,dif_neg ha,abs_zero]
  exact (Real.exp_pos _).le

variable {D : Sitio s → Sitio s → Prop} {H : Finset (Finset (Sitio s))}
  {B c₀ v u : ℝ} {d : ℕ} {x : Campo.Vector s} {P : Campo.Escalar s}

def h (H : Finset (Finset (Sitio s))) : ℝ := ∑ U ∈ H, (U.card:ℝ)

theorem hPos (H : Finset (Finset (Sitio s))) : 0 ≤ h H :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem familia (hc₀ : 1 ≤ c₀)
    (hU : ∀ U ⊆ A, |UnionFisica.factor M U| ≤ Real.exp (c₀ * U.card))
    (hH : H ∈ Centrado.familias (choque D) (piezas D A)) :
    |UnionFisica.factor M (unionDe H)| ≤ Real.exp (c₀ * h H) := by
  have hg : H ∈ UnionFisica.grupos D A := by
    have he : UnionFisica.grupos D A = Centrado.familias (choque D) (piezas D A) := by
      ext J
      simp only [UnionFisica.grupos,Oblicuas.vale,Centrado.familias,mem_filter]
    rwa [he]
  refine (hU _ (UnionFisica.cubre hg)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc₀)))
  rw [UnionFisica.abre,h,← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

/-- El desplazamiento cuenta las piezas con multiplicidad.
Su estimación sirve también para verificar el radio del tramo corto. -/
theorem volumen (H : Finset (Finset (Sitio s)))
    (hμ : Campo.volumen A d (Campo.gas D A M x) ≤ 2*B) :
    Cola.volumen A Prod.fst d (choque D) (Fisica.actividad D M (Campo.evalua x))
        (piezas D A) Campo.t H ≤ 2*B + h H := by
  refine (Cola.volumen_le A Prod.fst d (choque D)
    (Fisica.actividad D M (Campo.evalua x)) (piezas D A) Campo.t H).trans ?_
  exact add_le_add hμ (le_of_eq (sum_congr rfl fun U _ => Campo.tam U))

theorem inclinacion (H : Finset (Finset (Sitio s)))
    (hx : Punto.Bola A Prod.fst d x) (hP : precio A Prod.fst d P ≤ 4*B) :
    precio A Prod.fst d (fun Y => -(P Y + ∑ U ∈ H, Campo.evalua x U Y)) ≤ 4*B + h H := by
  let g := fun Y => P Y + ∑ U ∈ H, Campo.evalua x U Y
  have hg : precio A Prod.fst d g ≤ 4*B + h H :=
    (Centrado.pega A Prod.fst d P (fun Y => ∑ U ∈ H, Campo.evalua x U Y)).trans
      (add_le_add hP ((Taylor.suma A Prod.fst d H (Campo.evalua x)).trans
        (sum_le_sum fun U _ => Campo.evaluaPrecio x hx U)))
  have hn := Derivada.homogenea A Prod.fst d (-1) g
  simp only [neg_one_mul,abs_neg,abs_one,one_mul] at hn
  exact hn.trans_le hg

theorem exponencial (H : Finset (Finset (Sitio s)))
    (hx : Punto.Bola A Prod.fst d x) (hP : precio A Prod.fst d P ≤ 4*B) :
    precio A Prod.fst d (fun Y => Real.exp (-(P Y + ∑ U ∈ H, Campo.evalua x U Y))) ≤
      Real.exp (4*B + h H) :=
  (Inclina.exponencial A Prod.fst d _).trans (Real.exp_le_exp.mpr (inclinacion H hx hP))

theorem correccion (H : Finset (Finset (Sitio s)))
    (hx : Punto.Bola A Prod.fst d x) (hP : precio A Prod.fst d P ≤ 4*B)
    (hf : |UnionFisica.factor M (unionDe H)| ≤ Real.exp (c₀*h H)) :
    precio A Prod.fst d (Fisica.correccion M (Campo.evalua x) P H) ≤
      Real.exp (4*B + (1+c₀)*h H) := by
  have he := exponencial H hx hP
  unfold Fisica.correccion
  rw [Derivada.homogenea]
  refine (mul_le_mul hf he (Norma.pago _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- No se evalúa la serie analítica en esta familia. P puede ser
la prima del campo ya construido y a puede ser cualquier serie. -/
theorem largo (H : Finset (Finset (Sitio s))) (c₀ : ℝ) (hc₀ : 1 ≤ c₀)
    (hx : Punto.Bola A Prod.fst d x)
    (hμ : Campo.volumen A d (Campo.gas D A M x) ≤ 2*B)
    (hP : precio A Prod.fst d P ≤ 4*B)
    (hf : |UnionFisica.factor M (unionDe H)| ≤ Real.exp (c₀*h H))
    (hz : 4*B + (1+c₀)*h H + 1 ≤ v + u*h H)
    (p : ℕ) (a : (l : ℕ) → (Fin l → Sitio s) → Campo.Escalar s) (w : ℕ → ℝ) :
    Tramos.Condicion A Prod.fst d (choque D) (Fisica.actividad D M (Campo.evalua x))
      (piezas D A) Campo.t H p a w (Fisica.correccion M (Campo.evalua x) P H)
      (v + ∑ U ∈ H, u*U.card) := by
  rw [← mul_sum]
  have he : 4*B + (1+c₀)*h H ≤ v + u*h H - 1 := le_sub_iff_add_le.mpr hz
  refine Or.inr ⟨(volumen H hμ).trans (le_trans ?_ he),
    (correccion H hx hP hf).trans (Real.exp_le_exp.mpr he)⟩
  have hB : 0 ≤ 4*B := (Norma.pago _ _ _ _).trans hP
  exact add_le_add (by linarith only [hB])
    (le_mul_of_one_le_left (hPos H) (by linarith only [hc₀]))

/-- Versión con el término escalar de la ecuación de campo. -/
theorem prima (H : Finset (Finset (Sitio s))) (c₀ : ℝ) (hc₀ : 1 ≤ c₀)
    {K : ℝ} {L : Campo.Vector s → Campo.Escalar s} {G : Campo.Vector s → Campo.Vector s}
    (hL : Campo.Regular A d B K L G) (hk : K*(1+2*B) ≤ 1)
    (hx : Punto.Bola A Prod.fst d x)
    (hμ : Campo.volumen A d (Campo.gas D A M x) ≤ 2*B)
    (hf : |UnionFisica.factor M (unionDe H)| ≤ Real.exp (c₀*h H))
    (hz : 4*B + (1+c₀)*h H + 1 ≤ v + u*h H)
    (p : ℕ) (a : (l : ℕ) → (Fin l → Sitio s) → Campo.Escalar s) (w : ℕ → ℝ) :
    Tramos.Condicion A Prod.fst d (choque D) (Fisica.actividad D M (Campo.evalua x))
      (piezas D A) Campo.t H p a w
      (Fisica.correccion M (Campo.evalua x) (Campo.prima L x (Campo.gas D A M x)) H)
      (v + ∑ U ∈ H, u*U.card) :=
  largo H c₀ hc₀ hx hμ (Campo.primera hL hk _ _ hx hμ) hf hz p a w

end
end ReinasC2Avance.Largos

