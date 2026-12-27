import ReinasRamas

/-! Cotas para prescripciones de torres mediante intercambios de dos columnas.
La permutación interna σ asigna a cada columna su fila. No se divide por
un peso de arista ni por el peso de una prescripción. -/
namespace ReinasEmpareja.Prescribe
open Finset Filter ReinasExtraccion ReinasRecorte ReinasRamas.Camino
open ReinasDiscos.Ancla (Clase)
open ReinasComponentes.Llegada (centrada)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2400

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {C ρ δ U : ℝ}
  {T : Finset (Fin s × Fin s)} {j : Fin s}

abbrev Perm (s : ℕ) := Equiv.Perm (Fin s)

theorem tam (h : Clase D C ρ) : (0:ℝ) < s := by exact_mod_cast h.tam

theorem entrada (h : Clase D C ρ) (i k : Fin s) : D i k ≤ C/s :=
  (le_div_iff₀ (tam h)).mpr (by rw [mul_comm]; exact (h.entrada i k).2)

def mueve (j c : Fin s) (σ : Perm s) : Perm s := (Equiv.swap j c).trans σ

@[simp] theorem vuelve (j c : Fin s) (σ : Perm s) : mueve j c (mueve j c σ) = σ := by
  ext i
  simp [mueve]

def giro (j c : Fin s) : Equiv.Perm (Perm s) :=
  ⟨mueve j c,mueve j c,vuelve j c,vuelve j c⟩

def peso (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s))
    (j : Fin s) (σ : Perm s) :=
  if ∀ e ∈ T, σ e.2 = e.1 then ∏ c ∈ univ.erase j, D (σ c) c else 0

theorem noNeg (h : Clase D C ρ) (T : Finset (Fin s × Fin s))
    (j : Fin s) (σ : Perm s) : 0 ≤ peso D T j σ := by
  unfold peso
  split
  · exact prod_nonneg fun c _ => (h.entrada _ c).1
  · exact le_rfl

theorem cierra (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s)) (j : Fin s) :
    (∑ σ : Perm s, peso D T j σ * D (σ j) j) = masaPrescrita D T := by
  unfold masaPrescrita
  refine Fintype.sum_equiv (Equiv.inv (Perm s)) _ _ fun σ => ?_
  change _ = if enPerm T σ⁻¹ then ∏ i, D i (σ⁻¹ i) else 0
  have he : enPerm T σ⁻¹ ↔ ∀ e ∈ T, σ e.2 = e.1 := by
    exact ⟨fun h e he => ((σ.symm_apply_eq).mp (h e he)).symm,
      fun h e he => (σ.symm_apply_eq).mpr (h e he).symm⟩
  rw [peso,ite_mul,zero_mul,he]
  congr 1
  rw [prod_erase_mul _ _ (mem_univ j)]
  refine Fintype.prod_equiv σ _ _ fun c => ?_
  simp

/-- Con la columna j vacía, el peso de atravesar la arista de c es igual en
ambos sentidos. Se admiten ceros tanto en la partida como en la llegada. -/
theorem balance (D : Fin s → Fin s → ℝ) (hj : j ∉ T.image Prod.snd)
    {c : Fin s} (hc : c ∉ T.image Prod.snd) (σ : Perm s) :
    peso D T j σ * D (σ j) c =
      peso D T j (mueve j c σ) * D (mueve j c σ j) c := by
  have he : (∀ e ∈ T, mueve j c σ e.2 = e.1) ↔ ∀ e ∈ T, σ e.2 = e.1 := by
    have hh (e : Fin s × Fin s) (h : e ∈ T) : mueve j c σ e.2 = σ e.2 := by
      have hm := mem_image_of_mem Prod.snd h
      have h₁ : e.2 ≠ j := by intro h'; exact hj (h' ▸ hm)
      have h₂ : e.2 ≠ c := by intro h'; exact hc (h' ▸ hm)
      simp [mueve,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    exact ⟨fun h e h' => (hh e h').symm.trans (h e h'),
      fun h e h' => (hh e h').trans (h e h')⟩
  simp only [peso,he]
  split
  · by_cases h : c = j
    · subst c
      simp [mueve]
    have hm : c ∈ univ.erase j := mem_erase.mpr ⟨h,mem_univ c⟩
    have hp : (∏ d ∈ (univ.erase j).erase c, D (mueve j c σ d) d) =
        ∏ d ∈ (univ.erase j).erase c, D (σ d) d := by
      refine prod_congr rfl fun d hd => ?_
      simp [mueve,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hd).2).1
        (mem_erase.mp hd).1]
    rw [← prod_erase_mul _ (fun d => D (σ d) d) hm,
        ← prod_erase_mul _ (fun d => D (mueve j c σ d) d) hm,hp]
    simp only [mueve,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  · simp

def paso (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s)) (j : Fin s)
    (f : Perm s → ℝ) (σ : Perm s) :=
  ∑ c ∈ (T.image Prod.snd)ᶜ, D (σ j) c * f (mueve j c σ)

theorem adjunto (D : Fin s → Fin s → ℝ) (hj : j ∉ T.image Prod.snd)
    (f g : Perm s → ℝ) :
    (∑ σ, peso D T j σ * f σ * paso D T j g σ) =
      ∑ σ, peso D T j σ * g σ * paso D T j f σ := by
  unfold paso
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c hc => Fintype.sum_equiv (giro j c) _ _ fun σ => ?_
  change _ = peso D T j (mueve j c σ) * g (mueve j c σ) *
    (D (mueve j c σ j) c * f (mueve j c (mueve j c σ)))
  rw [vuelve]
  linear_combination f σ * g (mueve j c σ) * balance D hj (mem_compl.mp hc) σ

theorem cotaSuma (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hj : j ∉ T.image Prod.snd) (f : Perm s → ℝ) (h₀ : ∀ σ, 0 ≤ f σ) :
    (∑ σ, peso D T j σ * paso D T j f σ) ≤ ∑ σ, peso D T j σ * f σ := by
  have he := adjunto D hj (fun _ => 1) f
  simp only [mul_one] at he
  rw [he]
  refine sum_le_sum fun σ _ => mul_le_of_le_one_right
    (mul_nonneg (noNeg h T j σ) (h₀ σ)) ?_
  simp only [paso,mul_one]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => (h.entrada _ c).1)).trans_eq
    (hf _)

/-- Matriz de transición con una asignación congelada de columnas a filas. -/
def camino (D : Fin s → Fin s → ℝ) (σ : Perm s) : ℕ → Fin s → Fin s → ℝ
  | 0 => D
  | n+1 => fun i j => ∑ c, D i c * camino D σ n (σ c) j

theorem cotas (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1) (σ : Perm s)
    (n : ℕ) (i j : Fin s) : 0 ≤ camino D σ n i j ∧ camino D σ n i j ≤ C/s := by
  induction n generalizing i with
  | zero => exact ⟨(h.entrada i j).1,entrada h i j⟩
  | succ n ih =>
    rw [camino]
    refine ⟨sum_nonneg fun c _ => mul_nonneg (h.entrada i c).1 (ih _).1,?_⟩
    refine (sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (ih (σ c)).2 (h.entrada i c).1).trans_eq ?_
    rw [← sum_mul,hf,one_mul]

/-- Renombrar las columnas conserva Regular. -/
theorem renombra {A : Mat s} (ha : Regular A U) (σ : Perm s) :
    Regular (Matrix.of fun i c => A i (σ c)) U := by
  let B : Mat s := Matrix.of fun i c => A i (σ c)
  refine ⟨?_,?_,?_,fun j => ha.col (σ j),fun i c => ha.par i (σ c)⟩
  · intro v
    have he : B.mulVec v = A.mulVec (fun c => v (σ.symm c)) := by
      funext i
      exact Fintype.sum_equiv σ (fun c => A i (σ c) * v c)
        (fun c => A i c * v (σ.symm c)) (fun c => by simp)
    change (∑ i, (B.mulVec v) i ^ 2) ≤ _
    rw [he]
    exact (ha.op _).trans_eq (Equiv.sum_comp σ.symm (fun c => v c ^ 2))
  · intro v
    exact (Equiv.sum_comp σ (fun i => (A.transpose.mulVec v) i ^ 2)).trans_le (ha.rev v)
  · intro i
    exact (Equiv.sum_comp σ (fun c => A i c ^ 2)).trans_le (ha.fila i)

theorem mezcla (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hd : 0 < δ)
    (ha : Regular (base D δ) U) (σ : Perm s) (n : ℕ) :
    ∃ A : Mat s, Regular A U ∧ ∀ i j,
      camino D σ n i j = (s:ℝ)⁻¹ + δ^(n+1) * A i j := by
  induction n with
  | zero =>
    refine ⟨_,ha,fun i j => ?_⟩
    simp only [camino,base,Matrix.of_apply,centrada,pow_one]
    field_simp
  | succ n ih =>
    obtain ⟨A,hA,he⟩ := ih
    have hp : Regular (Matrix.of fun c j => A (σ c) j) U :=
      gira (renombra (gira hA) σ)
    refine ⟨_,concatena ha hp,fun i j => ?_⟩
    have hs := tam h
    have hz : ∀ k, ∑ i, camino D σ k i j = 1 := by
      intro k
      induction k with
      | zero => exact hc j
      | succ k ih =>
        simp only [camino]
        rw [sum_comm]
        simp_rw [← sum_mul,hc,one_mul]
        exact (Equiv.sum_comp σ (fun i => camino D σ k i j)).trans ih
    have hz' : ∑ c, (camino D σ n (σ c) j - (s:ℝ)⁻¹) = 0 := by
      rw [sum_sub_distrib,Equiv.sum_comp σ (fun i => camino D σ n i j),hz,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hs.ne',sub_self]
    rw [camino,Matrix.mul_apply]
    calc
      _ = ∑ c, (D i c * (s:ℝ)⁻¹ + (s:ℝ)⁻¹ * (camino D σ n (σ c) j - (s:ℝ)⁻¹) +
          δ^(n+1+1) * (base D δ i c * A (σ c) j)) := by
        refine sum_congr rfl fun c _ => ?_
        rw [he,base,Matrix.of_apply,centrada,pow_succ _ (n+1)]
        field_simp
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← sum_mul,hf,← mul_sum,hz',mul_zero,
          add_zero,one_mul,← mul_sum]
        rfl

theorem perturbacion (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (σ : Perm s) (a b : Fin s) (n : ℕ) (i j : Fin s) :
    camino D σ n i j ≤ camino D (mueve a b σ) n i j + 2*n*(C/s)^2 := by
  induction n generalizing i with
  | zero => simp [camino]
  | succ n ih =>
    rw [camino,camino]
    calc
      _ ≤ ∑ c, (D i c * camino D (mueve a b σ) n (mueve a b σ c) j +
          D i c * (2*n*(C/s)^2) + (if c = a then (C/s)^2 else 0) +
          (if c = b then (C/s)^2 else 0)) := by
        refine sum_le_sum fun c _ => ?_
        have hp := mul_nonneg (h.entrada i c).1 (cotas h hf (mueve a b σ) n (mueve a b σ c) j).1
        have hq := mul_nonneg (h.entrada i c).1 (show 0 ≤ 2*(n:ℝ)*(C/s)^2 by positivity)
        have hu : D i c * camino D σ n (σ c) j ≤ (C/s)^2 := by
          rw [sq]
          exact mul_le_mul (entrada h i c) (cotas h hf σ n (σ c) j).2
            (cotas h hf σ n (σ c) j).1 ((h.entrada i c).1.trans (entrada h i c))
        split_ifs with ha hb hb
        · linarith [sq_nonneg (C/s)]
        · linarith
        · linarith
        · rw [show mueve a b σ c = σ c by simp [mueve,Equiv.swap_apply_of_ne_of_ne ha hb],
            add_zero,add_zero,← mul_add]
          exact mul_le_mul_of_nonneg_left (ih _) (h.entrada i c).1
      _ = _ := by
        simp only [sum_add_distrib,← sum_mul,hf,one_mul,sum_ite_eq',mem_univ,if_true,
          Nat.cast_add,Nat.cast_one]
        ring

def activo (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s)) (j : Fin s) :
    ℕ → Perm s → ℝ
  | 0 => fun σ => D (σ j) j
  | n+1 => paso D T j (activo D T j n)

theorem actPos (h : Clase D C ρ) (T : Finset (Fin s × Fin s))
    (j : Fin s) (n : ℕ) (σ : Perm s) : 0 ≤ activo D T j n σ := by
  induction n generalizing σ with
  | zero => exact (h.entrada _ _).1
  | succ n ih =>
    rw [activo,paso]
    exact sum_nonneg fun c _ => mul_nonneg (h.entrada _ c).1 (ih _)

theorem actLe (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hj : j ∉ T.image Prod.snd) (n : ℕ) :
    (∑ σ, peso D T j σ * activo D T j n σ) ≤ masaPrescrita D T := by
  induction n with
  | zero => exact (cierra D T j).le
  | succ n ih =>
    rw [activo]
    exact (cotaSuma h hf hj _ (actPos h T j n)).trans ih

/-- En cada paso, la exclusión de las columnas de T cuesta como máximo
|T| (C/s)². Un intercambio cambia dos columnas de los caminos restantes. -/
theorem coste (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (T : Finset (Fin s × Fin s)) (j : Fin s) (n : ℕ) (σ : Perm s) :
    camino D σ n (σ j) j ≤ activo D T j n σ + n*(n+(T.card:ℝ))*(C/s)^2 := by
  induction n generalizing σ with
  | zero => simp [camino,activo]
  | succ n ih =>
    let E := (2*(n:ℝ) + n*(n+(T.card:ℝ)))*(C/s)^2
    have hE : 0 ≤ E := by unfold E; positivity
    let P := T.image Prod.snd
    simp only [camino,activo,paso]
    rw [← sum_add_sum_compl P]
    have hp : (∑ c ∈ P, D (σ j) c * camino D σ n (σ c) j) ≤ T.card * (C/s)^2 := by
      calc
        _ ≤ ∑ _c ∈ P, (C/s)^2 := by
          refine sum_le_sum fun c _ => ?_
          rw [sq]
          exact mul_le_mul (entrada h _ _) (cotas h hf _ _ _ _).2 (cotas h hf _ _ _ _).1
            ((h.entrada (σ j) c).1.trans (entrada h _ _))
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (sq_nonneg _)
    have hq : (∑ c ∈ Pᶜ, D (σ j) c * camino D σ n (σ c) j) ≤
        (∑ c ∈ Pᶜ, D (σ j) c * activo D T j n (mueve j c σ)) + E := by
      calc
        _ ≤ ∑ c ∈ Pᶜ, D (σ j) c * (activo D T j n (mueve j c σ) + E) := by
          refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (h.entrada _ _).1
          have hx := ih (mueve j c σ)
          rw [show mueve j c σ j = σ c by simp [mueve]] at hx
          unfold E
          linarith only [perturbacion h hf σ j c n (σ c) j,hx]
        _ ≤ _ := by
          simp only [mul_add,sum_add_distrib,← sum_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left hE
            ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
              (h.entrada (σ j) c).1).trans_eq (hf _)))
    refine (add_le_add hp hq).trans ?_
    unfold E P
    push_cast
    linarith only [sq_nonneg (C/s)]

/-- Presupuesto para una longitud de mezcla común a todas las máscaras. -/
structure Margen (C ρ : ℝ) (L : ℕ) : Prop where
  largo : 0 < L
  mezcla : ∃ δ U : ℝ, 0 < δ ∧ ρ ≤ δ ∧ 1 ≤ U ∧ (C/δ)^2 ≤ U ∧ δ^(L+1)*U ≤ 1/4

variable {L : ℕ}

theorem uniformeActivo (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s) (j : Fin s) (σ : Perm s) :
    1 ≤ 2*(s:ℝ)*activo D T j L σ := by
  obtain ⟨δ,U,hd,hr,hu,hc',hp⟩ := m.mezcla
  obtain ⟨A,hA,he⟩ := mezcla h hf hc hd (caminoBase h hd hr hu hc') σ L
  have hs := tam h
  have hx := coste h hf T j L σ
  rw [he] at hx
  have ha := (abs_le.mp (hA.par (σ j) j)).1
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ δ^(L+1) by positivity)
  have hh : (L:ℝ)*(L+(T.card:ℝ))*(C/s)^2 ≤ 1/(4*s) := by
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (pow_pos hs 2)
      (show (0:ℝ) < 4*s by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht hs.le]
  have hy := div_le_div_of_nonneg_right hp hs.le
  have he' : 1/(2*s:ℝ) ≤ activo D T j L σ := by
    simp only [div_eq_mul_inv, mul_inv_rev] at hx hb hh hy ⊢
    linarith only [hx,hb,hh,hy]
  rwa [div_le_iff₀ (by positivity : (0:ℝ) < 2*s),mul_comm] at he'

def marca (D : Fin s → Fin s → ℝ) (i j : Fin s) (σ : Perm s) :=
  if σ j = i then D (σ j) j else 0

theorem marcaLe (h : Clase D C ρ) (T : Finset (Fin s × Fin s)) (i j : Fin s) (σ : Perm s) :
    paso D T j (marca D i j) σ ≤ (C/s)^2 := by
  have ha (c : Fin s) : mueve j c σ j = σ c := by simp [mueve]
  calc
    _ ≤ ∑ c : Fin s, D (σ j) c * marca D i j (mueve j c σ) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
        mul_nonneg (h.entrada _ _).1 ?_
      unfold marca
      split
      · exact (h.entrada _ _).1
      · exact le_rfl
    _ = D (σ j) (σ.symm i) * D i j := by
      simp only [marca,ha,Equiv.apply_eq_iff_eq_symm_apply,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,if_true,Equiv.apply_symm_apply]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul (entrada h _ _) (entrada h _ _) (h.entrada i j).1
        ((h.entrada (σ j) (σ.symm i)).1.trans (entrada h _ _))

theorem cierraMarca (D : Fin s → Fin s → ℝ) (T : Finset (Fin s × Fin s))
    (i j : Fin s) :
    (∑ σ, peso D T j σ * marca D i j σ) = masaPrescrita D (insert (i,j) T) := by
  rw [← cierra _ _ j]
  refine sum_congr rfl fun σ _ => ?_
  by_cases he : σ j = i <;> simp [peso,marca,he]

/-- Al pasar un paso al lado de la marca, la suma se reduce a la única
columna que tiene asignada la fila i. Así se recupera el factor 1/s. -/
theorem agrega (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s) (hj : j ∉ T.image Prod.snd) (i : Fin s) :
    masaPrescrita D (insert (i,j) T) ≤ 2*C^2/s * masaPrescrita D T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m.largo.ne'
  have hs := tam h
  let f := activo D T j n
  calc
    _ = ∑ σ, peso D T j σ * marca D i j σ := (cierraMarca D T i j).symm
    _ ≤ (∑ σ, peso D T j σ * marca D i j σ * paso D T j f σ) * (2*s) := by
      rw [sum_mul]
      refine sum_le_sum fun σ _ => ?_
      rw [mul_assoc (peso D T j σ * _),mul_comm (paso _ _ _ _ _)]
      refine le_mul_of_one_le_right (mul_nonneg (noNeg h _ _ _) ?_) (uniformeActivo h hf hc m ht j σ)
      unfold marca
      split
      · exact (h.entrada _ _).1
      · exact le_rfl
    _ ≤ ((∑ σ, peso D T j σ * f σ) * (C/s)^2) * (2*s) := by
      rw [adjunto D hj]
      conv_rhs => rw [sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (marcaLe h T i j σ)
          (mul_nonneg (noNeg h _ _ _) (actPos h _ _ _ _))) (by positivity)
    _ ≤ (masaPrescrita D T * (C/s)^2) * (2*s) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (actLe h hf hj n) (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp; ring

theorem existeMargen (C : ℝ) (hρ : ρ < 1) : ∃ L, Margen C ρ L := by
  obtain ⟨δ,hd,hd'⟩ := exists_between (max_lt zero_lt_one hρ)
  obtain ⟨h0,hr⟩ := max_lt_iff.mp hd
  let U := max 1 ((C/δ)^2)
  have hu : 1 ≤ U := le_max_left _ _
  have hp := zero_lt_one.trans_le hu
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < (1/4:ℝ)/U by positivity) hd'
  refine ⟨n+1,Nat.succ_pos _,δ,U,h0,hr.le,hu,le_max_right _ _,?_⟩
  exact (le_div_iff₀ hp).mp ((pow_le_pow_of_le_one h0.le hd'.le (by omega : n ≤ n+1+1)).trans hn.le)

theorem masaPos (h : Clase D C ρ) (T : Finset (Fin s × Fin s)) : 0 ≤ masaPrescrita D T := by
  unfold masaPrescrita
  refine sum_nonneg fun σ _ => ?_
  split
  · exact prod_nonneg fun i _ => (h.entrada _ _).1
  · exact le_rfl

theorem perPos (h : Clase D C ρ) : 0 ≤ perHoja D :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (h.entrada _ _).1

theorem cortaMasa (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s) :
    masaPrescrita D T ≤ (2*C^2/s)^T.card * perHoja D := by
  induction T using Finset.induction_on with
  | empty => simp [masaPrescrita,enPerm,perHoja]
  | @insert e T he ih =>
    rcases e with ⟨i,j⟩
    rw [card_insert_of_not_mem he] at ht ⊢
    have hh : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s := by
      refine le_trans ?_ ht
      gcongr
      exact Nat.le_succ _
    by_cases hj : j ∈ T.image Prod.snd
    · have hz : ¬ejesLibres (insert (i,j) T) := by
        intro hz
        obtain ⟨e,he',heq⟩ := mem_image.mp hj
        have he'' : e = (i,j) := hz.2 (mem_insert_of_mem he') (mem_insert_self _ _) heq
        exact he (he'' ▸ he')
      rw [imposiblePerm D hz]
      exact mul_nonneg (by positivity) (perPos h)
    · refine (agrega h hf hc m hh hj i).trans ?_
      rw [pow_succ' _ T.card,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hh) (by positivity)

/-- El umbral lineal sólo depende de la difusión y la brecha. -/
theorem corta (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s) :
    |pIncluye D T| ≤ (2*C^2/s)^T.card := by
  rw [pIncluye,abs_of_nonneg (div_nonneg (masaPos h T) (perPos h))]
  rcases (perPos h).eq_or_lt with hz|hp
  · rw [← hz,div_zero]
    positivity
  exact (div_le_iff₀ hp).mpr (cortaMasa h hf hc m ht)

/-- Para sumar los costes de pares basta la constante del régimen corto. -/
theorem dos (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (hs : 4*(L:ℝ)*(L+2)*C^2 ≤ s) :
    ∀ T : Finset (Fin s × Fin s), T.card = 2 → |pIncluye D T| ≤ (2*C^2/s)^2 := by
  intro T ht
  have hv : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s := by simpa [ht] using hs
  simpa only [ht] using corta h hf hc m hv

/-- Suma de los menores al vaciar una columna, sin hipótesis de positividad. -/
theorem vacia (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*L*C^2 ≤ s) (j : Fin s) :
    (∑ σ, peso D ∅ j σ) ≤ 2*s * perHoja D := by
  have hh : 4*(L:ℝ)*(L+((∅ : Finset (Fin s × Fin s)).card:ℝ))*C^2 ≤ s := by simpa using ht
  have ha := actLe h hf (T:=∅) (j:=j) (by simp) L
  rw [show masaPrescrita D ∅ = perHoja D by simp [masaPrescrita,enPerm,perHoja]] at ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 2*s))
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (noNeg h _ _ _) (uniformeActivo h hf hc m hh j σ)

def linea (D : Fin s → Fin s → ℝ) (t : ℝ) (i j : Fin s) :=
  (s:ℝ)⁻¹ + t * (D i j - (s:ℝ)⁻¹)

open scoped Matrix Matrix.L2OpNorm

theorem segmento (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Clase (linea D t) C ρ ∧ (∀ i, ∑ j, linea D t i j = 1) ∧
      (∀ j, ∑ i, linea D t i j = 1) := by
  have hs := tam h
  refine ⟨⟨h.tam,h.uno,?_,?_⟩,?_,?_⟩
  · intro i j
    have he : (s:ℝ)*linea D t i j = 1-t + t*(s*D i j) := by
      unfold linea
      field_simp
      ring
    have hh : 0 ≤ linea D t i j := by
      apply nonneg_of_mul_nonneg_right _ hs
      rw [he]
      exact add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1
        (mul_nonneg hs.le (h.entrada i j).1))
    rw [he]
    exact ⟨hh,by nlinarith only [mul_le_mul_of_nonneg_left (h.entrada i j).2 ht.1,
      mul_le_mul_of_nonneg_left h.uno (sub_nonneg.mpr ht.2)]⟩
  · have he : ReinasDiscos.Ancla.axial (linea D t) =
        (t:ℂ) • ReinasDiscos.Ancla.axial D := by
      ext i j : 1
      simp [ReinasDiscos.Ancla.axial,centrada,linea]
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h.operador
  · intro i
    simp only [linea,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ hs.ne',← mul_sum,sum_sub_distrib,hf,sub_self,mul_zero,add_zero]
  · intro j
    simp only [linea,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ hs.ne',← mul_sum,sum_sub_distrib,hc,sub_self,mul_zero,add_zero]

def deriva (D : Fin s → Fin s → ℝ) (t : ℝ) :=
  ∑ σ : Perm s, ∑ j, peso (linea D t) ∅ j σ * (D (σ j) j - (s:ℝ)⁻¹)

theorem derivada (D : Fin s → Fin s → ℝ) (t : ℝ) :
    HasDerivAt (fun x => perHoja (linea D x)) (deriva D t) t := by
  have he (A : Fin s → Fin s → ℝ) :
      perHoja A = ∑ σ : Perm s, ∏ j, A (σ j) j := by
    symm
    refine Fintype.sum_equiv (Equiv.inv (Perm s)) _ _ fun σ => ?_
    change _ = ∏ i, A i (σ⁻¹ i)
    exact Fintype.prod_equiv σ _ _ (fun _ => by simp)
  simp_rw [he]
  unfold deriva
  refine HasDerivAt.sum fun σ _ => ?_
  have hd (j : Fin s) : HasDerivAt (fun x => linea D x (σ j) j)
      (D (σ j) j - (s:ℝ)⁻¹) t := by
    simpa [linea] using (((hasDerivAt_id' t).mul_const (D (σ j) j - (s:ℝ)⁻¹)).const_add ((s:ℝ)⁻¹))
  simpa [peso,smul_eq_mul] using HasDerivAt.finset_prod
    (u:=univ) (f:=fun j x => linea D x (σ j) j) (fun j _ => hd j)

theorem tasa (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*L*C^2 ≤ s) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    -(2*(s:ℝ)) * perHoja (linea D x) ≤ deriva D x := by
  obtain ⟨ha,hb,hd⟩ := segmento h hf hc hx
  have hs := tam h
  rw [deriva,sum_comm]
  calc
    _ = ∑ _j : Fin s, -(2:ℝ) * perHoja (linea D x) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      calc
        _ = 2*s * perHoja (linea D x) * (-(s:ℝ)⁻¹) := by
          rw [mul_neg,← div_eq_mul_inv,neg_mul]
          congr 1
          apply (eq_div_iff hs.ne').mpr
          ring
        _ ≤ (∑ σ, peso (linea D x) ∅ j σ) * (-(s:ℝ)⁻¹) :=
          mul_le_mul_of_nonpos_right (vacia ha hb hd m ht j) (neg_nonpos.mpr (by positivity))
        _ ≤ _ := by
          rw [sum_mul]
          exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
            (by linarith only [(h.entrada (σ j) j).1]) (noNeg ha _ _ _)

/-- A lo largo del segmento, exp(2st) por la permanente es creciente.
En el extremo uniforme basta s^s / s! ≤ exp(s). -/
theorem piso (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (m : Margen C ρ L)
    (ht : 4*(L:ℝ)*L*C^2 ≤ s) :
    Real.exp (-3*s) ≤ perHoja D := by
  have hs := tam h
  let f (t : ℝ) := perHoja (linea D t) * Real.exp (2*s*t)
  let g (t : ℝ) := deriva D t * Real.exp (2*s*t) +
    perHoja (linea D t) * (Real.exp (2*s*t) * (2*s))
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hd' : HasDerivAt (fun x : ℝ => 2*s*x) (2*s) t := by
      simpa using (hasDerivAt_id' t).const_mul (2*(s:ℝ))
    exact (derivada D t).mul hd'.exp
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t h'
    have ht' := tasa h hf hc m ht (interior_subset h')
    unfold g
    linarith only [mul_le_mul_of_nonneg_right ht' (Real.exp_pos (2*s*t)).le]
  have hv := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hl : linea D 1 = D := by funext i j; simp only [linea,one_mul]; ring
  have hz : linea D 0 = fun _ _ => (s:ℝ)⁻¹ := by funext i j; simp [linea]
  simp only [f,hl,hz,mul_zero,Real.exp_zero,mul_one] at hv
  have hp : Real.exp (-(s:ℝ)) ≤ perHoja (fun _ _ : Fin s => (s:ℝ)⁻¹) := by
    have ha : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
    simp only [perHoja,prod_const,card_univ,Fintype.card_fin,sum_const,Fintype.card_perm,
      nsmul_eq_mul,inv_pow,← div_eq_mul_inv,Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (div_pos ha (pow_pos hs s)),inv_div]
    exact Real.pow_div_factorial_le_exp _ hs.le s
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (2*s))
  rw [← Real.exp_add,show -3*(s:ℝ) + 2*s = -s by ring]
  exact hp.trans hv

theorem menorLe {u : ℕ} (h : Clase D C ρ) (hu : u ≤ s)
    (M : Fin u → Fin u → ℝ) (ha : ∀ i j, 0 ≤ M i j) (hb : ∀ i j, M i j ≤ C/s) :
    0 ≤ perHoja M ∧ perHoja M ≤ C^s := by
  have hs := tam h
  have hC := zero_lt_one.trans_le h.uno
  unfold perHoja
  refine ⟨sum_nonneg fun σ _ => prod_nonneg fun i _ => ha i (σ i),?_⟩
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin u), ∏ _i : Fin u, C/s :=
      sum_le_sum fun σ _ => prod_le_prod (fun i _ => ha i (σ i)) fun i _ => hb i (σ i)
    _ = u.factorial * (C/s)^u := by
      simp only [prod_const,card_univ,Fintype.card_fin,sum_const,Fintype.card_perm,nsmul_eq_mul]
    _ ≤ (s:ℝ)^u * (C/s)^u := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Nat.factorial_le_pow u).trans (Nat.pow_le_pow_left hu _)
    _ = C^u := by rw [← mul_pow,mul_div_cancel₀ _ hs.ne']
    _ ≤ _ := pow_le_pow_right₀ h.uno hu

theorem grandeMasa (h : Clase D C ρ) (T : Finset (Fin s × Fin s)) :
    masaPrescrita D T ≤ (C/s)^T.card * C^s := by
  have hC := zero_lt_one.trans_le h.uno
  by_cases ht : ejesLibres T
  · rw [masaConMenor D ht]
    have hp := menorLe h (Nat.sub_le s (T.image Prod.fst).card)
      (menor (T.image Prod.fst) (prolonga ht) D)
      (fun _ _ => (h.entrada _ _).1) (fun _ _ => entrada h _ _)
    refine mul_le_mul ?_ hp.2 hp.1 (by positivity)
    calc
      _ ≤ ∏ _e ∈ T, C/s := prod_le_prod (fun e _ => (h.entrada e.1 e.2).1)
        (fun e _ => entrada h e.1 e.2)
      _ = _ := prod_const _
  · rw [imposiblePerm D ht]
    positivity

/-- Una constante para todas las prescripciones a partir del umbral
8 L² C². Sólo intervienen la difusión, los dos márgenes y la brecha. -/
theorem uniforme (hC : 1 ≤ C) (hρ : ρ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ, Clase D C ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      ∀ T, |pIncluye D T| ≤ (K/s)^T.card := by
  obtain ⟨L,m⟩ := existeMargen C hρ
  let B := 8*(L:ℝ)*C^2*(C+3)
  have h₀ := zero_lt_one.trans_le hC
  refine ⟨max (2*C^2) (C*Real.exp B),lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (8*(L:ℝ)*L*C^2)] with s hs
  intro D h hf hc T
  have hs' := tam h
  by_cases ht : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s
  · exact (corta h hf hc m ht).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_left _ _) hs'.le) _)
  have hl : 4*(L:ℝ)*L*C^2 ≤ s := by
    linarith only [hs,mul_nonneg (sq_nonneg (L:ℝ)) (sq_nonneg C)]
  have hx : (s:ℝ) ≤ 8*L*C^2*T.card := by linarith only [hs,not_le.mp ht]
  have hp := piso h hf hc m hl
  have hp' := (Real.exp_pos _).trans_le hp
  have hg : C^s ≤ (Real.exp B)^T.card * perHoja D := by
    calc
      _ ≤ (Real.exp C)^s := pow_le_pow_left₀ h₀.le (by linarith only [Real.add_one_le_exp C]) _
      _ ≤ (Real.exp B)^T.card * Real.exp (-3*s) := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
        unfold B
        linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ C+3 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  rw [pIncluye,abs_of_nonneg (div_nonneg (masaPos h T) hp'.le),div_le_iff₀ hp']
  calc
    _ ≤ (C/s)^T.card * C^s := grandeMasa h T
    _ ≤ (C/s)^T.card * ((Real.exp B)^T.card * perHoja D) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (C*Real.exp B/s)^T.card * perHoja D := by
      rw [← mul_assoc,← mul_pow,div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (le_max_right _ _) hs'.le) _) hp'.le

end
end ReinasEmpareja.Prescribe
