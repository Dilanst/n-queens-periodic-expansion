import ReinasCierreDos

/-! Respuesta del gas a un cambio de campo. Primero se diferencia en cada
cara del cubo. Después se eligen los signos de la diferencia entre los dos
extremos y se usa un único punto intermedio para todas las direcciones. -/
namespace ReinasC2Paso.Derivada
open Finset ReinasUnion ReinasUnion.Norma ReinasUnion.Gas
open ReinasCierreDos
open ReinasCierreDos.Centrado (familias momento masa)
open ReinasRealiza.Sitios (mixto)
open ReinasInserta (diferenciaActiva)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2600

variable {s : ℕ} {κ ι τ : Type} [Fintype τ]
  {A : Finset κ} {r : κ → Fin s} {d : ℕ}
  {D : ι → ι → Prop} {W : ι → Finset κ → ℝ} {L : Finset ι}
  {b : ι → ℝ} {ξ η : τ → Finset κ → ℝ} {δ : ℝ}

def inclina (W : ι → Finset κ → ℝ) (T : ι → τ → ℝ)
    (ξ : τ → Finset κ → ℝ) (i : ι) (Y : Finset κ) :=
  W i Y * Real.exp (∑ a, ξ a Y * T i a)

def media (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι)
    (T : ι → τ → ℝ) (ξ : τ → Finset κ → ℝ) :=
  Centrado.media D (inclina W T ξ) L T

def recta (ξ η : τ → Finset κ → ℝ) (t : ℝ) (a : τ) (Y : Finset κ) :=
  (1-t)*ξ a Y + t*η a Y

theorem homogenea (A : Finset κ) (r : κ → Fin s) (d : ℕ) (c : ℝ)
    (f : Finset κ → ℝ) :
    precio A r d (fun Y => c * f Y) = |c| * precio A r d f := by
  have he (U : Finset κ) : diferenciaActiva (fun Y => c * f Y) U = c * diferenciaActiva f U := by
    rw [diferenciaActiva,diferenciaActiva,mul_sum]
    exact sum_congr rfl fun V _ => mul_left_comm _ _ _
  rw [precio,precio,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [he,abs_mul,mul_left_comm]

omit [Fintype τ] in
theorem segmento (hξ : ∀ a, precio A r d (ξ a) ≤ 1) (hη : ∀ a, precio A r d (η a) ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a : τ) : precio A r d (recta ξ η t a) ≤ 1 := by
  refine (triangular A r d (fun Y => (1-t)*ξ a Y) (η a) t).trans ?_
  rw [homogenea,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left (hξ a) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hη a) ht.1]

theorem exponente (T : ι → τ → ℝ) (hξ : ∀ a, precio A r d (ξ a) ≤ 1) (i : ι) :
    precio A r d (fun Y => ∑ a, ξ a Y * T i a) ≤ ∑ a, |T i a| := by
  refine (Centrado.lineal A r d univ (fun a Y => ξ a Y * T i a)).trans ?_
  refine sum_le_sum fun a _ => ?_
  refine (producto A r d (ξ a) (fun _ => T i a)).trans ?_
  rw [Centrado.cte]
  exact mul_le_of_le_one_left (abs_nonneg _) (hξ a)

theorem reserva (T : ι → τ → ℝ)
    (h : Cociente.Reserva A r d D (fun i Y => Real.exp (4 * ∑ a, |T i a|) * W i Y) L b)
    (hξ : ∀ a, precio A r d (ξ a) ≤ 1) :
    Cociente.Reserva A r d D (fun i Y => Real.exp (3 * ∑ a, |T i a|) * inclina W T ξ i Y) L b := by
  intro i hi
  obtain ⟨h₀,h₁,h₂⟩ := h i hi
  refine ⟨h₀,h₁,le_trans ?_ h₂⟩
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [homogenea,homogenea,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  let g := fun Y => ∑ a, ξ a Y * T i a
  have hm := (producto A r d (W i) (fun Y => Real.exp (g Y))).trans
    (mul_le_mul_of_nonneg_left ((Inclina.exponencial A r d g).trans
      (Real.exp_le_exp.mpr (exponente T hξ i))) (pago _ _ _ _))
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm (precio A r d (W i)),← mul_assoc,← Real.exp_add]
  ring_nf

theorem cotaMedia (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : Cociente.Reserva A r d D (fun i Y => Real.exp (4 * ∑ a, |T i a|) * W i Y) L b)
    (hξ : ∀ a, precio A r d (ξ a) ≤ 1) :
    (∑ a, precio A r d (media D W L T ξ a)) ≤ 2 * ∑ i ∈ L, b i :=
  Centrado.cotaMedia T hd (reserva T h hξ)

theorem noNula (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : Cociente.Reserva A r d D (fun i Y => Real.exp (3 * ∑ a, |T i a|) * W i Y) L b)
    {Y : Finset κ} (hy : Y ⊆ A) : Z D W L Y ≠ 0 := by
  have hr : Cociente.Reserva A r d D W L b := by
    intro i hi
    obtain ⟨h₀,h₁,h₂⟩ := h i hi
    refine ⟨h₀,h₁,le_trans ?_ h₂⟩
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [homogenea,abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (pago _ _ _ _) (Real.one_le_exp (by positivity))
  exact ((Cociente.suprime hd hr L (Subset.refl _)).1 Y hy).ne'

/-- Identidad para una familia finita de pesos de cualquier signo. -/
theorem covarianza (I : Finset ι) (p : ι → ℝ) (X : ι → τ → ℝ) (v : τ → ℝ)
    (a : τ) (hz : (∑ i ∈ I, p i) ≠ 0) :
    let z := ∑ i ∈ I, p i
    let m := fun c => (∑ i ∈ I, p i * X i c) / z
    let w := fun i => ∑ c, v c * X i c
    ((∑ i ∈ I, p i * w i * X i a) * z -
      (∑ i ∈ I, p i * X i a) * (∑ i ∈ I, p i * w i)) / z^2 =
    ∑ c, v c * ((∑ i ∈ I, p i * ((X i a - m a) * (X i c - m c))) / z) := by
  intro z m w
  have hz' : z ≠ 0 := hz
  let q := fun i => p i * (X i a - m a)
  have hq : (∑ i ∈ I, q i) = 0 := by
    simp only [q,mul_sub,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hz).symm
  have hu (c : τ) : (∑ i ∈ I, q i * X i c) =
      ∑ i ∈ I, p i * ((X i a - m a) * (X i c - m c)) := by
    calc
      _ = ∑ i ∈ I, q i * (X i c - m c) := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,hq,zero_mul,sub_zero]
      _ = _ := sum_congr rfl fun i _ => mul_assoc _ _ _
  have he : (∑ i ∈ I, q i * w i) =
      (∑ i ∈ I, p i * w i * X i a) - m a * ∑ i ∈ I, p i * w i := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp only [q]; ring
  calc
    _ = (∑ i ∈ I, q i * w i) / z := by
      rw [he]
      dsimp only [m]
      field_simp
      ring_nf
      simp
    _ = (∑ c, v c * ∑ i ∈ I, q i * X i c) / z := by
      congr 1
      simp only [w,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_div]
      exact sum_congr rfl fun c _ => by rw [hu,mul_div_assoc]

def par (a c : τ) : Fin 2 → τ := fun j => if j = 0 then a else c

def respuesta (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι)
    (T : ι → τ → ℝ) (v : τ → Finset κ → ℝ) (a : τ) (Y : Finset κ) :=
  ∑ c, v c Y * momento D W L T 2 (par a c) Y

theorem derivaPeso (W : ι → Finset κ → ℝ) (T : ι → τ → ℝ)
    (ξ η : τ → Finset κ → ℝ) (U : Finset ι) (Y : Finset κ) (t : ℝ) :
    HasDerivAt (fun z => ∏ i ∈ U, inclina W T (recta ξ η z) i Y)
      ((∏ i ∈ U, inclina W T (recta ξ η t) i Y) *
        ∑ a, (η a Y - ξ a Y) * ∑ i ∈ U, T i a) t := by
  let X := fun a => ∑ i ∈ U, T i a
  let g := fun z => ∑ a, recta ξ η z a Y * X a
  have he (z : ℝ) : (∏ i ∈ U, inclina W T (recta ξ η z) i Y) =
      (∏ i ∈ U, W i Y) * Real.exp (g z) := by
    unfold inclina g X
    rw [prod_mul_distrib,← Real.exp_sum,sum_comm]
    simp only [mul_sum]
  have hd (a : τ) : HasDerivAt (fun z => recta ξ η z a Y) (η a Y - ξ a Y) t := by
    have e := (((hasDerivAt_id' t).const_sub 1).mul_const (ξ a Y)).add
      ((hasDerivAt_id' t).mul_const (η a Y))
    simpa only [recta,neg_one_mul,one_mul,sub_eq_add_neg,add_comm] using e
  have hg : HasDerivAt g (∑ a, (η a Y - ξ a Y) * X a) t :=
    HasDerivAt.sum (u:=univ) (A:=fun a z => recta ξ η z a Y * X a)
      (A':=fun a => (η a Y - ξ a Y) * X a) (fun a _ => (hd a).mul_const _)
  simp only [he,mul_assoc]
  exact hg.exp.const_mul _

theorem derivada (T : ι → τ → ℝ) (ξ η : τ → Finset κ → ℝ) (a : τ)
    (Y : Finset κ) (t : ℝ) (hz : Z D (inclina W T (recta ξ η t)) L Y ≠ 0) :
    HasDerivAt (fun z => media D W L T (recta ξ η z) a Y)
      (respuesta D (inclina W T (recta ξ η t)) L T (η-ξ) a Y) t := by
  let I := familias D L
  let p := fun U z => ∏ i ∈ U, inclina W T (recta ξ η z) i Y
  let X := fun U a => ∑ i ∈ U, T i a
  let v := fun c => η c Y - ξ c Y
  let q := fun U => p U t * ∑ c, v c * X U c
  have h (U) : HasDerivAt (p U) (q U) t := derivaPeso W T ξ η U Y t
  have h₁ := HasDerivAt.sum (u:=I) (A:=p) (A':=q) (fun U _ => h U)
  have h₂ := HasDerivAt.sum (u:=I) (A:=fun U z => p U z * X U a)
    (A':=fun U => q U * X U a) (fun U _ => (h U).mul_const _)
  have hc := covarianza I (fun U => p U t) X v a hz
  have hv := h₂.div h₁ hz
  dsimp only at hc
  rw [hc] at hv
  simp only [respuesta,momento,Fin.prod_univ_two]
  exact hv

/-- La suma simultánea de los pares no introduce un factor de dimensión. -/
theorem pares (A : Finset κ) (r : κ → Fin s) (d : ℕ) (D : ι → ι → Prop)
    (W : ι → Finset κ → ℝ) (L : Finset ι) (T : ι → τ → ℝ) :
    (∑ a, ∑ c, precio A r d (momento D W L T 2 (par a c))) ≤ masa A r d D W L T 2 := by
  let f : τ × τ → Fin 2 → τ := fun p => par p.1 p.2
  have hi : Function.Injective f := by
    intro p q h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  let g := fun x => precio A r d (momento D W L T 2 x)
  calc
    _ = ∑ x ∈ univ.image f, g x := by
      rw [sum_image hi.injOn,Fintype.sum_prod_type]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pago _ _ _ _)

theorem gradoDos (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : Cociente.Reserva A r d D (fun i Y => Real.exp (3 * ∑ a, |T i a|) * W i Y) L b) :
    masa A r d D W L T 2 ≤ 2 * Real.exp 1 * (1 + 4 * Real.exp 2 * ∑ i ∈ L, b i) := by
  let B := 4 * Real.exp 2 * ∑ i ∈ L, b i
  have hb : 0 ≤ B := mul_nonneg (by positivity) (sum_nonneg fun i hi => (h i hi).1)
  let q := Real.sqrt (1/(1+B))
  have hp : 0 < 1 + B := by positivity
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hp).mpr (by linarith))
  have he : q^2 = 1/(1+B) := Real.sq_sqrt (by positivity)
  have hq₂ : B*q^2 ≤ 1 := by
    rw [he,← mul_div_assoc,div_le_iff₀ hp]
    linarith
  refine (Centrado.momentos T hd h (l:=2) (by decide) hq hq').trans ?_
  change (Nat.factorial 2:ℝ) * q⁻¹^2 * Real.exp (B*q^2) ≤ 2 * Real.exp 1 * (1+B)
  have hq₃ : q⁻¹^2 = 1 + B := by rw [inv_pow,he,one_div,inv_inv]
  rw [hq₃,mul_right_comm]
  norm_num [Nat.factorial]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq₂) (by norm_num)) hp.le

theorem acota (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : Cociente.Reserva A r d D (fun i Y => Real.exp (3 * ∑ a, |T i a|) * W i Y) L b)
    {v : τ → Finset κ → ℝ} (hδ : 0 ≤ δ) (hv : ∀ a, precio A r d (v a) ≤ δ) :
    (∑ a, precio A r d (respuesta D W L T v a)) ≤
      2 * Real.exp 1 * (1 + 4 * Real.exp 2 * ∑ i ∈ L, b i) * δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((pares A r d D W L T).trans (gradoDos T hd h)) hδ)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  refine (Centrado.lineal A r d univ (fun c Y => v c Y * momento D W L T 2 (par a c) Y)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [mul_comm _ δ]
  exact (producto A r d _ _).trans (mul_le_mul_of_nonneg_right (hv c) (pago _ _ _ _))

theorem lee {f : ℝ → Finset κ → ℝ} {g : Finset κ → ℝ} {t : ℝ}
    (r : κ → Fin s) (d : ℕ) (σ : Finset κ → ℝ)
    (h : ∀ Y ⊆ A, HasDerivAt (fun z => f z Y) (g Y) t) :
    HasDerivAt (fun z => lectura A r d σ (f z)) (lectura A r d σ g) t := by
  have hu (U : Finset κ) (hu : U ∈ A.powerset) :
      HasDerivAt (fun z => diferenciaActiva (f z) U) (diferenciaActiva g U) t := by
    exact HasDerivAt.sum (u:=U.powerset)
      (A:=fun Y z => (-1:ℝ)^(U.card-Y.card) * f z Y)
      (A':=fun Y => (-1:ℝ)^(U.card-Y.card) * g Y)
      (fun Y hy => (h Y ((mem_powerset.mp hy).trans (mem_powerset.mp hu))).const_mul _)
  exact HasDerivAt.sum (u:=A.powerset)
    (A:=fun U z => mixto r d U * (σ U * diferenciaActiva (f z) U))
    (A':=fun U => mixto r d U * (σ U * diferenciaActiva g U))
    (fun U hU => ((hu U hU).const_mul _).const_mul _)

theorem valorMedio (A : Finset κ) (r : κ → Fin s) (d : ℕ)
    (F G : ℝ → τ → Finset κ → ℝ) (B : ℝ)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ a, ∀ Y ⊆ A,
      HasDerivAt (fun z => F z a Y) (G t a Y) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ a, precio A r d (G t a)) ≤ B) :
    (∑ a, precio A r d (fun Y => F 1 a Y - F 0 a Y)) ≤ B := by
  let Δ := fun a Y => F 1 a Y - F 0 a Y
  let σ := fun a => signo (Δ a)
  let f := fun z => ∑ a, lectura A r d (σ a) (F z a)
  let g := fun z => ∑ a, lectura A r d (σ a) (G z a)
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    HasDerivAt.sum (u:=univ) (A:=fun a z => lectura A r d (σ a) (F z a))
      (A':=fun a => lectura A r d (σ a) (G t a))
      (fun a _ => lee (f:=fun z => F z a) (g:=G t a) r d (σ a) (hd t ht a))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => h z (Set.Ioo_subset_Icc_self hz))
  have hg : g t ≤ B := (sum_le_sum fun a _ => dominaLectura A r d (Δ a) (G t a)).trans
    (hb t (Set.Ioo_subset_Icc_self ht))
  rw [he,sub_zero,div_one] at hg
  refine le_trans (le_of_eq ?_) hg
  dsimp only [f]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  refine (alcanza A r d (Δ a)).symm.trans ?_
  simp only [lectura,σ,Δ,diferenciaActiva,mul_sub,sum_sub_distrib]

/-- El coste de la variación se mide en el máximo sobre las coordenadas
del campo y en la suma sobre las coordenadas de la media. -/
theorem lipschitz (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : Cociente.Reserva A r d D (fun i Y => Real.exp (4 * ∑ a, |T i a|) * W i Y) L b)
    (hξ : ∀ a, precio A r d (ξ a) ≤ 1) (hη : ∀ a, precio A r d (η a) ≤ 1)
    (hδ : 0 ≤ δ) (hξη : ∀ a, precio A r d (fun Y => η a Y - ξ a Y) ≤ δ) :
    (∑ a, precio A r d (fun Y => media D W L T η a Y - media D W L T ξ a Y)) ≤
      2 * Real.exp 1 * (1 + 4 * Real.exp 2 * ∑ i ∈ L, b i) * δ := by
  let F := fun z => media D W L T (recta ξ η z)
  let G := fun z => respuesta D (inclina W T (recta ξ η z)) L T (η-ξ)
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := reserva T h (segmento hξ hη ht)
  have hd' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (a : τ) (Y) (hy : Y ⊆ A) :
      HasDerivAt (fun z => F z a Y) (G t a Y) t :=
    derivada T ξ η a Y t (noNula T hd (hr t ht) hy)
  have hf₀ : recta ξ η 0 = ξ := by funext a Y; simp [recta]
  have hf₁ : recta ξ η 1 = η := by funext a Y; simp [recta]
  have he := valorMedio A r d F G _ hd'
    (fun t ht => acota T hd (hr t ht) (v:=η-ξ) hδ hξη)
  simpa only [F,hf₀,hf₁] using he

end
end ReinasC2Paso.Derivada

