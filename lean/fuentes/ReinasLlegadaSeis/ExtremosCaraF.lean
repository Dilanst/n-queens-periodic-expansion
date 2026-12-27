import ReinasLlegadaSeis.ExtremosCaraC

/-!
# Extremos de la cara, parte F: la hoja de torres

* `ecBrecha`, `ecDetHoja`: la matriz W de una hoja biestocástica con brecha es invertible.
* `ecSumaHoja`: las sumas por átomos de la hoja son sumas por casillas de su matriz.
* `ecPlanoTorres`: el plano de torres de una hoja de la cara, con las filas en filas y las columnas en columnas.
* `ecEquilibra`: su matriz equilibrada, con factores positivos.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Fisica ReinasC2Fisica.Cara
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open ReinasDiscos.Ancla (Clase axial)
open ReinasComponentes.Llegada (centrada)
open ReinasMascara (cuatro segunda)
open ReinasTrayecto (filasOriginales colOriginal)
open ReinasRefina (ejesF ejesC)
open ReinasC2Restos.Plano (prescritos)
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2600

/-! ## La matriz de la hoja -/

section Hoja
variable {m : ℕ} {D : Fin m → Fin m → ℝ} {C ρ : ℝ}

/-- La norma de la matriz centrada da la segunda brecha. -/
theorem ecBrecha (h : Clase D C ρ) {y : Fin m → ℝ} (hy : ∑ j, y j = 0) :
    ∑ i, (∑ j, D i j * y j)^2 ≤ ρ^2 * ∑ j, (y j)^2 := by
  have ht := h.operador
  let z := (EuclideanSpace.equiv (Fin m) ℂ).symm (fun j => (y j:ℂ))
  rw [Matrix.l2_opNorm_def] at ht
  have hz := ContinuousLinearMap.le_of_opNorm_le _ ht z
  change ‖(EuclideanSpace.equiv (Fin m) ℂ).symm (Matrix.mulVec (axial D) z)‖ ≤ ρ*‖z‖ at hz
  have hq := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at hq
  change (∑ i, ‖(Matrix.mulVec (axial D) z) i‖^2) ≤ ρ^2 * ∑ i, ‖(y i:ℂ)‖^2 at hq
  have hv (i) : (Matrix.mulVec (axial D) z) i = ((∑ j, D i j * y j : ℝ):ℂ) := by
    change (∑ j, (centrada D (i,j):ℂ) * (y j:ℂ)) = _
    rw [← show ((∑ j, centrada D (i,j)* y j : ℝ):ℂ) = ((∑ j, D i j*y j : ℝ):ℂ) by
      simp only [centrada,sub_mul,sum_sub_distrib,← mul_sum,hy,mul_zero,sub_zero]]
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
  simpa only [hv,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hq

/-- Una suma ponderada por las masas de la hoja es una suma por casillas. -/
theorem ecSumaHoja (D : Fin m → Fin m → ℝ) (φ : Finset ℕ → ℝ) :
    ∑ a ∈ fibrasFila (catalogo m (ReinasC2Pesos.Torres.lineas m)) (ReinasC2Pesos.Torres.lineas m),
      masasHoja D a * φ a = ∑ e : Fin m × Fin m, D e.1 e.2 * φ (ReinasSaldo.Torres.par m e) := by
  have hi := ReinasSaldo.Torres.inyectiva (s:=m) (le_refl m)
  have hf : fibrasFila (catalogo m (ReinasC2Pesos.Torres.lineas m)) (ReinasC2Pesos.Torres.lineas m) =
      (univ : Finset (Fin m × Fin m)).image (ReinasSaldo.Torres.par m) := by
    rw [catalogoHoja]
    ext a
    refine mem_filter.trans (and_iff_left_of_imp fun h => ?_)
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ReinasSaldo.Torres.situado x
  rw [hf,sum_image fun _ _ _ _ h => hi h]
  exact sum_congr rfl fun e _ => by rw [masasHoja,hi.extend_apply]

theorem ecSumaLineasHoja (f : ℕ → ℝ) : ∑ k ∈ ReinasC2Pesos.Torres.lineas m, f k =
    ∑ i : Fin m, f i.val + ∑ j : Fin m, f (m+j.val) := by
  rw [ReinasC2Pesos.Torres.lineas,ReinasSaldo.Torres.lineas,sum_union,sum_image,sum_image]
  · exact fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel h)
  · exact fun _ _ _ _ h => Fin.ext h
  · refine disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    obtain ⟨j,_,h⟩ := mem_image.mp hk'
    have := i.isLt
    omega

/-- Con brecha, la matriz W de la hoja no tiene núcleo. -/
theorem ecDetHoja (h : Clase D C ρ) (hρ : ρ < 1) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (ht : talla m (ReinasC2Pesos.Torres.lineas m) = m) :
    (ecMat m (catalogo m (ReinasC2Pesos.Torres.lineas m)) (ReinasC2Pesos.Torres.lineas m)
      (masasHoja D)).det ≠ 0 := by
  let L := ReinasC2Pesos.Torres.lineas m
  intro h0
  obtain ⟨v,hv,hW⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine hv ?_
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast h.tam.ne'
  let w : ℕ → ℝ := fun k => if hk : k ∈ L then v ⟨k,hk⟩ else 0
  have hw (k : L) : w k = v k := dif_pos k.2
  let x : Fin m → ℝ := fun i => w i.val
  let y : Fin m → ℝ := fun j => w (m+j.val)
  obtain ⟨S,hSd⟩ : ∃ S, S = ∑ i, x i - ∑ j, y j := ⟨_,rfl⟩
  have hsg : ∑ k ∈ L, ecSig m k * w k = S := by
    rw [ecSumaLineasHoja]
    have h1 (i : Fin m) : ecSig m i.val = 1 := if_pos i.isLt
    have h2 (j : Fin m) : ecSig m (m+j.val) = -1 := by
      have := j.isLt
      rw [ecSig,if_neg (by omega),if_pos (by omega)]
    simp only [h1,h2,one_mul,neg_mul,sum_neg_distrib]
    exact (sub_eq_add_neg _ _).symm.trans hSd.symm
  have hpar (e : Fin m × Fin m) : ∑ k ∈ ReinasSaldo.Torres.par m e, w k = x e.1 + y e.2 := by
    have := e.1.isLt
    exact sum_pair (by omega)
  have hrow (k : ℕ) (hk : k ∈ L) : ∑ e : Fin m × Fin m,
      D e.1 e.2 * (if k ∈ ReinasSaldo.Torres.par m e then x e.1 + y e.2 else 0) +
        ecSig m k * S / (2*m) = 0 := by
    have h1 : ∑ l : L, ecMat m (catalogo m L) L (masasHoja D) ⟨k,hk⟩ l * v l = 0 := congrFun hW ⟨k,hk⟩
    let F : ℕ → ℝ := fun l => (∑ a ∈ fibrasFila (catalogo m L) L, masasHoja D a *
      (if k ∈ a ∧ l ∈ a then w l else 0)) + ecSig m k * (ecSig m l * w l) / (2*m)
    have h2 (l : L) : ecMat m (catalogo m L) L (masasHoja D) ⟨k,hk⟩ l * v l = F l := by
      simp only [F,ecMat,add_mul,sum_mul,hw,show talla m L = m from ht]
      congr 1
      · refine sum_congr rfl fun a _ => ?_
        rw [mul_assoc]
        congr 1
        split_ifs <;> simp
      · ring
    have h3 : ∑ l ∈ L, F l = 0 :=
      (ReinasDoble.Equilibrio.sumaL L F).trans ((sum_congr rfl fun l _ => (h2 l).symm).trans h1)
    have h4 : ∑ l ∈ L, F l = ∑ a ∈ fibrasFila (catalogo m L) L, masasHoja D a *
        (∑ l ∈ L, if k ∈ a ∧ l ∈ a then w l else 0) + ecSig m k * S / (2*m) := by
      simp only [F]
      rw [sum_add_distrib,sum_comm,← hsg]
      congr 1
      · exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
      · rw [mul_sum,sum_div]
    refine Eq.trans ?_ (h4.symm.trans h3)
    congr 1
    rw [ecSumaHoja D fun a => ∑ l ∈ L, if k ∈ a ∧ l ∈ a then w l else 0]
    refine sum_congr rfl fun e _ => ?_
    congr 1
    by_cases hke : k ∈ ReinasSaldo.Torres.par m e
    · simp only [hke,true_and,if_true]
      rw [← hpar,← sum_filter,filter_mem_eq_inter,
        show L ∩ _ = _ from inter_eq_right.mpr (ReinasSaldo.Torres.situado e)]
    · simp [hke]
  have hfila (i : Fin m) : x i + ∑ j, D i j * y j + S/(2*m) = 0 := by
    have h1 := hrow i.val ((ReinasSaldo.Torres.ejes m m _).mpr (.inl ⟨i,rfl⟩))
    have h2 (e : Fin m × Fin m) : i.val ∈ ReinasSaldo.Torres.par m e ↔ e.1 = i := by
      have := i.isLt
      simp only [ReinasSaldo.Torres.par,mem_insert,mem_singleton,show i.val ≠ m+e.2.val by omega,or_false]
      exact ⟨fun h => (Fin.ext h).symm,fun h => by rw [h]⟩
    have h3 : ecSig m i.val = 1 := if_pos i.isLt
    simp only [h2,h3,one_mul,Fintype.sum_prod_type,mul_ite,mul_zero] at h1
    rw [sum_eq_single_of_mem i (mem_univ i) fun k _ hk => by simp [hk]] at h1
    simp only [if_true,mul_add,sum_add_distrib,← sum_mul,hf,one_mul] at h1
    exact h1
  have hcol (j : Fin m) : y j + ∑ i, D i j * x i - S/(2*m) = 0 := by
    have h1 := hrow (m+j.val) ((ReinasSaldo.Torres.ejes m m _).mpr (.inr ⟨j,rfl⟩))
    have h2 (e : Fin m × Fin m) : m+j.val ∈ ReinasSaldo.Torres.par m e ↔ e.2 = j := by
      have := e.1.isLt
      simp only [ReinasSaldo.Torres.par,mem_insert,mem_singleton,show m+j.val ≠ e.1.val by omega,false_or]
      exact ⟨fun h => (Fin.ext (Nat.add_left_cancel h)).symm,fun h => by rw [h]⟩
    have h3 : ecSig m (m+j.val) = -1 := by
      have := j.isLt
      rw [ecSig,if_neg (by omega),if_pos (by omega)]
    simp only [h2,h3,Fintype.sum_prod_type_right,mul_ite,mul_zero] at h1
    rw [sum_eq_single_of_mem j (mem_univ j) fun k _ hk => by simp [hk]] at h1
    simp only [if_true,mul_add,sum_add_distrib,← sum_mul,hc,one_mul] at h1
    linear_combination h1
  have hDy : ∑ i, ∑ j, D i j * y j = ∑ j, y j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul,hc,one_mul]
  have hDx : ∑ j, ∑ i, D i j * x i = ∑ i, x i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,hf,one_mul]
  have hcte (c : ℝ) : ∑ _i : Fin m, c/(2*m) = c/2 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have h1 : ∑ i, x i + ∑ j, y j + S/2 = 0 := by
    have := sum_eq_zero fun i (_ : i ∈ univ) => hfila i
    rwa [sum_add_distrib,sum_add_distrib,hDy,hcte] at this
  have h2 : ∑ j, y j + ∑ i, x i - S/2 = 0 := by
    have := sum_eq_zero fun j (_ : j ∈ univ) => hcol j
    rwa [sum_sub_distrib,sum_add_distrib,hDx,hcte] at this
  have hS : S = 0 := by linarith
  have hy0 : ∑ j, y j = 0 := by
    have : ∑ i, x i - ∑ j, y j = 0 := hSd ▸ hS
    linarith
  simp only [hS,zero_div,add_zero,sub_zero] at hfila hcol
  have hx2 (i) : ∑ j, D i j * y j = -x i := by linarith [hfila i]
  have hy2 (j) : ∑ i, D i j * x i = -y j := by linarith [hcol j]
  have hxy : ∑ i, (x i)^2 = ∑ j, (y j)^2 := by
    have ha : ∑ i, (x i)^2 = -∑ i, ∑ j, D i j * y j * x i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [← sum_mul,hx2]; ring
    have hb : ∑ j, (y j)^2 = -∑ j, ∑ i, D i j * y j * x i := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := congrArg (· * y j) (hy2 j)
      simp only [sum_mul] at this
      rw [sum_congr rfl fun i _ => show D i j * y j * x i = D i j * x i * y j by ring,this]
      ring
    rw [ha,hb,sum_comm]
  have hg := ecBrecha h hy0
  simp only [hx2,neg_sq] at hg
  rw [hxy] at hg
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans h.operador
  have hyz : ∑ j, (y j)^2 = 0 := by
    have hn : 0 ≤ ∑ j, (y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hp : 0 < 1-ρ^2 := by nlinarith
    refine le_antisymm (le_of_mul_le_mul_left ?_ hp) hn
    linarith
  have hy3 (j) : y j = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hyz j (mem_univ j))
  have hx3 (i) : x i = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (hxy.trans hyz) i (mem_univ i))
  funext k
  rw [← hw k]
  rcases (ReinasSaldo.Torres.ejes m m k.1).mp k.2 with ⟨i,hi⟩|⟨j,hj⟩
  · exact (congrArg w hi).trans (hx3 i)
  · exact (congrArg w hj).trans (hy3 j)

end Hoja

/-! ## El plano de torres de una hoja, con su orientación -/

variable {n s : ℕ} {R G : Fin s → Fin n} {Y : Finset (Fin s)} {A : Finset (Sit s)} {L : Finset ℕ}

/-- El plano de `ReinasC2Restos.Plano.plano`, con las líneas de sus filas y columnas a la vista. -/
theorem ecPlanoTorres (hR : Function.Injective R) (hG : Function.Injective G)
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) L ∅) :
    ∃ U ⊆ A, U.image Prod.fst = Y ∧ ∃ hu : ejesLibres U,
    ∃ H : PlanoTorres (s-(U.image Prod.fst).card) (atomos R G A Y) L (fun _ => 1),
      (∀ i, H.fila i = (R (izq U i)).val) ∧ (∀ j, H.col j = n+(G (der hu j)).val) ∧
      ∀ i j, H.entrada i j = if (izq U i,der hu j) ∈ A then (1:ℝ) else 0 := by
  obtain ⟨U,hA,hu,hY,hf,hc⟩ := prescritos hR hG ht
  have hh := tipos R G A Y
  have hL := conservaFilas hh ht
  have hy : U.image Prod.fst = Y := by
    refine Subset.antisymm hY fun i hi => ?_
    by_contra hout
    have hm := (hL.2.2 (R i) (mem_image_of_mem R hi)).mpr ((hf i).mpr hout)
    simp at hm
  have hf' (i) : (R i).val ∈ L ↔ i ∈ Set.range (izq U) := (hf i).trans (ReinasCatalogo.Bloque.fila i).symm
  have hc' (j) : n+(G j).val ∈ L ↔ j ∈ Set.range (der hu) :=
    (hc j).trans (ReinasCatalogo.Bloque.columna hu j).symm
  have hi : Function.Injective (izq U) := fun _ _ he => (libres (U.image Prod.fst)).injective (Subtype.ext he)
  have hj : Function.Injective (der hu) := (prolonga hu).injective.comp hi
  have hr (k) (hk : k < n) : k ∈ L ↔ ∃ i, k = (R (izq U i)).val := by
    constructor
    · intro h
      rcases (ejes _).mp (hL.1 h) with ⟨i,rfl⟩|⟨j,rfl⟩|hv
      · obtain ⟨x,rfl⟩ := (hf' i).mp h
        exact ⟨x,rfl⟩
      · omega
      have := (mem_Ico.mp hv).1
      omega
    rintro ⟨i,rfl⟩
    exact (hf' _).mpr ⟨i,rfl⟩
  have hg (k) (hl : n ≤ k) (hk : k < 2*n) : k ∈ L ↔ ∃ j, k = n+(G (der hu j)).val := by
    constructor
    · intro h
      rcases (ejes _).mp (hL.1 h) with ⟨i,rfl⟩|⟨j,rfl⟩|hv
      · omega
      · obtain ⟨x,rfl⟩ := (hc' j).mp h
        exact ⟨x,rfl⟩
      have := (mem_Ico.mp hv).1
      omega
    rintro ⟨j,rfl⟩
    exact (hc' _).mpr ⟨j,rfl⟩
  have hv (v) (h : v ∈ L) (hv : 2*n ≤ v) : {v} ∈ fibrasFila (atomos R G A Y) L := by
    refine mem_filter.mpr ⟨(enAtomo _).mpr (.inr ⟨v,?_,rfl⟩),singleton_subset_iff.mpr h⟩
    rcases (ejes _).mp (hL.1 h) with ⟨i,rfl⟩|⟨j,rfl⟩|h'
    · omega
    · omega
    exact h'
  refine ⟨U,hA,hy,hu,planoAlcanzado hh ht (vaciaDeTorres hh ht) (R ∘ izq U) (G ∘ der hu)
    (hR.comp hi) (hG.comp hj) hr hg hv,fun _ => rfl,fun _ => rfl,fun i j => ?_⟩
  have hiY : izq U i ∉ Y := by
    rw [← hy]
    exact (hf _).mp ((hf' _).mpr ⟨i,rfl⟩)
  have he : ({(R (izq U i)).val,n+(G (der hu j)).val} : Finset ℕ) = celda R G Y (izq U i) (der hu j) :=
    (if_neg hiY).symm
  refine if_congr ?_ rfl rfl
  change ({(R (izq U i)).val,n+(G (der hu j)).val} : Finset ℕ) ∈ _ ↔ _
  rw [he]
  constructor
  · intro h
    rcases (enAtomo _).mp (mem_filter.mp h).1 with ⟨a,b,hab,heq⟩|⟨v,hv,heq⟩
    · have h₁ : izq U i = a := (fila hR _ _ _).mp (heq.symm ▸ (fila hR _ _ _).mpr rfl)
      have h₂ : der hu j = b := (columna hG _ _ _).mp (heq.symm ▸ (columna hG _ _ _).mpr rfl)
      rwa [h₁,h₂]
    have hmem : (R (izq U i)).val ∈ ({v} : Finset ℕ) := by
      rw [heq]
      exact (fila hR _ _ _).mpr rfl
    have := (mem_Ico.mp hv).1
    rw [mem_singleton] at hmem
    omega
  intro h
  refine mem_filter.mpr ⟨(enAtomo _).mpr (.inl ⟨_,_,h,rfl⟩),?_⟩
  rw [celda,if_neg hiY]
  exact insert_subset ((hf' _).mpr ⟨i,rfl⟩) (singleton_subset_iff.mpr ((hc' _).mpr ⟨j,rfl⟩))

variable {C σ c δ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}

/-- La carta de `ReinasC2Restos.Plano.equilibra` con su orientación y sus factores positivos. -/
theorem ecEquilibra (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hr : Radios C (1-σ) c δ) (hy : (Y.card:ℝ) < c*s)
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) L ∅) :
    ∃ (H : PlanoTorres (s-Y.card) (atomos R G A Y) L (fun _ => 1))
      (D : Fin (s-Y.card) → Fin (s-Y.card) → ℝ) (f g : Fin (s-Y.card) → ℝ),
      (∀ i, H.fila i < n) ∧ (∀ j, n ≤ H.col j ∧ H.col j < 2*n) ∧
      Clase D (2*C) (1-(1-σ)/2) ∧ (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1) ∧
      (∀ i j, H.entrada i j = f i * g j * D i j) ∧ (∀ i, 0 < f i) ∧ ∀ j, 0 < g j := by
  obtain ⟨U,hA,hY,hu,H,hhf,hhc,hh⟩ := ecPlanoTorres hR hG ht
  subst Y
  rw [card_image_of_injOn hu.1] at hy
  have hM := deClase he hσ
  obtain ⟨a,b,hab⟩ := construccion hM hr
  have hd := Brecha.escala hM hr hab hu hy
  obtain ⟨hf,hg⟩ := hab.balance U hu hy
  have hs := (Vivos.corto hr.c1 le_rfl hy).1
  have hs' : 0 < (s:ℝ) := by exact_mod_cast he.1.tam
  have hk : 0 < ((s-(U.image Prod.fst).card:ℕ):ℝ) := by
    exact_mod_cast (show 0 < s-(U.image Prod.fst).card by rw [vivos hu]; omega)
  have hu' := prod_ne_zero_iff.mp (left_ne_zero_of_mul he.2.2.2.2.ne')
  have hv' := prod_ne_zero_iff.mp (right_ne_zero_of_mul he.2.2.2.2.ne')
  refine ⟨H,Vivos.matriz M a b hu,
    fun i => |u (izq U i)| * (((s-(U.image Prod.fst).card:ℕ):ℝ)/s * Real.exp (Vivos.ejeA a U i)),
    fun j => |v (der hu j)| * Real.exp (Vivos.ejeB b hu j),
    fun i => by rw [hhf]; exact (R _).isLt,
    fun j => by rw [hhc]; have := (G (der hu j)).isLt; omega,hd,hf,hg,?_,?_,?_⟩
  · intro i j
    rw [hh]
    have h0 := he.2.2.2.1 (izq U i) (der hu j)
    have h1 := congrArg abs h0
    rw [abs_mul,abs_mul,abs_of_nonneg (he.1.entrada _ _).1] at h1
    have hp : 0 ≤ (if (izq U i,der hu j) ∈ A then (1:ℝ) else 0) := by split <;> simp
    rw [abs_of_nonneg hp] at h1
    have ht := Vivos.escala M a b hu hs i j
    change M (izq U i) (der hu j) = _ at ht
    rw [h1,ht]
    ring
  · exact fun i => mul_pos (abs_pos.mpr (hu' _ (mem_univ _))) (mul_pos (div_pos hk hs') (Real.exp_pos _))
  · exact fun j => mul_pos (abs_pos.mpr (hv' _ (mem_univ _))) (Real.exp_pos _)

end
end ReinasLlegadaSeis
