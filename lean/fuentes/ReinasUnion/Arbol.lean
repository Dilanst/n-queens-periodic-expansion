import ReinasRealiza

/-! B6. Exploración de la frontera con actividades de casilla variables.
La carga en una diagonal se mide antes de mayorar las entradas por C/s.
La norma mixta de activación sólo interviene al valorar cada polímero. -/
namespace ReinasUnion.Arbol
open Finset ReinasInserta ReinasEmpareja
open ReinasEmpareja.Bosque (borde llega piezas)
open ReinasEmpareja.Oblicuas (toca legal)
open ReinasEmpareja.Local (Sitio)
open ReinasDiscos.Ancla (Clase)
open ReinasNexos.Escala (Equilibrio)
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto)
open ReinasRealiza
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2400

section Frontera

variable {κ : Type} {D : κ → κ → Prop} {A I S : Finset κ} {i : κ} {w : κ → ℝ}

def rama (D : κ → κ → Prop) (w : κ → ℝ) (I S : Finset κ) :=
  if llega D I S then ∏ j ∈ S, w j else 0

def suma (D : κ → κ → Prop) (w : κ → ℝ) (I A : Finset κ) :=
  ∑ S ∈ A.powerset, rama D w I S

theorem corta (hw : ∀ j, 0 ≤ w j) (hi : i ∉ A) :
    suma D w I (insert i A) ≤ suma D w I A + w i * suma D w (insert i I) A := by
  rw [suma,sum_powerset_insert hi,suma,suma,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun S ht => ?_)
  have hn : i ∉ S := fun h => hi (mem_powerset.mp ht h)
  by_cases h : llega D I (insert i S)
  · rw [rama,rama,if_pos h,if_pos (Bosque.paso h),prod_insert hn]
  rw [rama,if_neg h]
  apply mul_nonneg (hw i)
  unfold rama
  split
  · exact prod_nonneg fun j _ => hw j
  exact le_rfl

theorem cerrado (he : borde D I A = ∅) (w : κ → ℝ) : suma D w I A = 1 := by
  rw [suma,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [rama,llega]
  intro S hS hs
  apply if_neg
  intro h
  obtain ⟨a,ha,b,hb,hd⟩ := h S (Subset.refl _) (nonempty_iff_ne_empty.mpr hs)
  have ha' : a ∈ I := by simpa using ha
  have h' : b ∈ borde D I A := mem_filter.mpr ⟨mem_powerset.mp hS hb,a,ha',hd⟩
  exact not_mem_empty b (he ▸ h')

theorem sub (hw : ∀ j, 0 ≤ w j) {E F : Finset κ} (h : E ⊆ F) :
    ∑ j ∈ E, w j ≤ ∑ j ∈ F, w j :=
  sum_le_sum_of_subset_of_nonneg h (fun j _ _ => hw j)

theorem union [DecidableEq κ] (hw : ∀ j, 0 ≤ w j) {E F G : Finset κ} (h : E ⊆ F ∪ G) :
    ∑ j ∈ E, w j ≤ ∑ j ∈ F, w j + ∑ j ∈ G, w j := by
  refine (sub hw h).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun j _ => hw j))

theorem explora {L : ℝ} (hL : 0 ≤ L) (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ i ∈ A, Real.exp (L*∑ j ∈ toca D i A, w j) ≤ L) (I : Finset κ) :
    suma D w I A ≤ Real.exp (L*∑ j ∈ borde D I A, w j) := by
  induction' A using Finset.strongInductionOn with A ih generalizing I
  rcases (borde D I A).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [cerrado he,he,sum_empty,mul_zero,Real.exp_zero]
  let B := A.erase i
  obtain ⟨hiA,hv⟩ := mem_filter.mp hi
  have hb : B ⊆ A := erase_subset i A
  have hiB : i ∉ B := not_mem_erase _ _
  have hcap (j) (hj : j ∈ A) : Real.exp (L*∑ a ∈ toca D j B, w a) ≤ L := by
    have h : toca D j B ⊆ toca D j A := fun _ ht =>
      mem_filter.mpr ⟨hb (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub hw h) hL)).trans (hc j hj)
  have h0 (W : Finset κ) : suma D w W B ≤ Real.exp (L*∑ j ∈ borde D W B, w j) := by
    apply ih B (erase_ssubset hiA)
    exact fun j hj => hcap j (hb hj)
  have hs : insert i B = A := insert_erase hiA
  have hs' : borde D I (insert i B) = insert i (borde D I B) := by
    simp [borde,filter_insert,hv]
  have hin : i ∉ borde D I B := fun h => hiB (mem_filter.mp h).1
  let x := Real.exp (L*∑ j ∈ borde D I B, w j)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have he : suma D w (insert i I) B ≤ x*L := by
    refine ((h0 (insert i I)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (union hw (Bosque.fronteras D B I i)) hL))).trans ?_
    rw [mul_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hcap i hiA) hx
  rw [← hs,hs',sum_insert hin,mul_add,Real.exp_add]
  refine ((corta hw hiB).trans (add_le_add (h0 I) (mul_le_mul_of_nonneg_left he (hw i)))).trans ?_
  change x + w i * (x*L) ≤ Real.exp (L*w i) * x
  exact (show x+w i*(x*L) = (L*w i+1)*x by ring).trans_le
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx)

theorem incremento {x : ℝ} (hx : 0 ≤ x) (he : Real.exp (2*x) ≤ 2) :
    Real.exp (2*x) - 1 ≤ 4*x := by
  have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*x))) (Real.exp_pos (2*x)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left he hx]

/-- Suma de *todas* las piezas no triviales incidentes en una raíz.
Se retira la raíz antes de explorar y se descuenta el conjunto vacío. -/
theorem raizExp {L : ℝ} (hL : 0 ≤ L) (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ i ∈ A, Real.exp (L*∑ j ∈ toca D i A, w j) ≤ L) (_hi : i ∈ A) :
    (∑ U ∈ piezas D A with i ∈ U, ∏ j ∈ U, w j) ≤ w i * (Real.exp (L*∑ j ∈ toca D i A, w j) - 1) := by
  let B := A.erase i
  have hb : B ⊆ A := erase_subset _ _
  have c (j) (hj : j ∈ B) : Real.exp (L*∑ a ∈ toca D j B, w a) ≤ L := by
    have he : toca D j B ⊆ toca D j A := fun _ ht =>
      mem_filter.mpr ⟨hb (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub hw he) hL)).trans
      (hc j (hb hj))
  have he : borde D {i} B ⊆ toca D i A := by
    intro j hj
    obtain ⟨ht,a,ha,hd⟩ := mem_filter.mp hj
    rw [mem_singleton] at ha
    exact mem_filter.mpr ⟨hb ht,ha ▸ hd⟩
  have hh := (explora hL hw c {i}).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub hw he) hL))
  let F := (piezas D A).filter (fun U => i ∈ U)
  have hm : F.image (fun U => U.erase i) ⊆ B.powerset.erase ∅ := by
    intro T ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hiU⟩ := mem_filter.mp hu
    obtain ⟨ha,hb',_⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_,mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp ha))⟩
    intro hv
    have eh := card_erase_of_mem hiU
    rw [hv,card_empty] at eh
    omega
  have hi' : Set.InjOn (fun U => U.erase i) (↑F : Set (Finset κ)) := by
    intro U hu V hv h
    have h' := congrArg (insert i) h
    dsimp only at h'
    rwa [insert_erase (mem_filter.mp (show U ∈ F from hu)).2,
      insert_erase (mem_filter.mp (show V ∈ F from hv)).2] at h'
  calc
    _ = w i * ∑ T ∈ F.image (fun U => U.erase i), rama D w {i} T := by
      rw [sum_image hi',mul_sum]
      refine sum_congr rfl fun U hu => ?_
      obtain ⟨hx,hiU⟩ := mem_filter.mp hu
      have hy : Bosque.conexa D (insert i (U.erase i)) := by
        rw [insert_erase hiU];exact (mem_filter.mp hx).2.2
      rw [rama,if_pos (Bosque.desdeRaiz (not_mem_erase _ _) hy),mul_prod_erase _ _ hiU]
    _ ≤ w i * ∑ T ∈ B.powerset.erase ∅, rama D w {i} T :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hm (by
        intro a _ _
        unfold rama
        split
        · exact prod_nonneg fun j _ => hw j
        exact le_rfl)) (hw i)
    _ = w i * (suma D w {i} B - 1) := by
      rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset B)),suma]
      simp [rama,llega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) (hw i)

theorem raiz (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ i ∈ A, Real.exp (2*∑ j ∈ toca D i A, w j) ≤ 2) (hi : i ∈ A) :
    (∑ U ∈ piezas D A with i ∈ U, ∏ j ∈ U, w j) ≤ w i * (4*∑ j ∈ toca D i A, w j) :=
  (raizExp (by norm_num : (0:ℝ) ≤ 2) hw hc hi).trans (mul_le_mul_of_nonneg_left
    (incremento (sum_nonneg fun j _ => hw j) (hc i hi)) (hw i))

end Frontera

variable {s d : ℕ} {C σ α ε B : ℝ} {A U : Finset (Sitio s)}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {u v : Fin s → ℝ}

def factor (B : ℝ) := 8*Real.exp B
def escala (B : ℝ) := 8*Real.exp (B+1)

def Carga (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (ε : ℝ) : Prop :=
  ∀ i ∈ A, (∑ j ∈ toca D i A, M j.1 j.2) ≤ 2*ε

def peso (D : Sitio s → Sitio s → Prop) (M : Fin s → Fin s → ℝ)
    (B : ℝ) (d : ℕ) (T : Finset (Sitio s)) : ℝ :=
  Sitios.mixto Prod.fst d T * Real.exp B ^ T.card * |diferenciaActiva (legal D) T| *
    ∏ j ∈ T, M j.1 j.2

theorem factorPos (B : ℝ) : 0 < factor B := by unfold factor; positivity

theorem doble (B : ℝ) : 2*factor B ≤ escala B := by
  rw [factor,escala,Real.exp_add]
  have h : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  exact (show 2*(8*Real.exp B) = 8*Real.exp B*2 by ring).trans_le
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*Real.exp B)).trans_eq (by ring))

theorem mayorante (D : Sitio s → Sitio s → Prop) (B : ℝ) (d : ℕ)
    (h : ∀ i j, 0 ≤ M i j) (T : Finset (Sitio s)) :
    0 ≤ peso D M B d T ∧
      peso D M B d T ≤ (factor B)^T.card * ∏ j ∈ T, M j.1 j.2 := by
  have hp : 0 ≤ ∏ j ∈ T, M j.1 j.2 := prod_nonneg (fun j _ => h _ _)
  have hw : 0 ≤ Sitios.mixto Prod.fst d T := (by positivity : (0:ℝ) ≤ 2^T.card).trans
    (Sitios.domina _ _ _)
  unfold peso
  refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ hp⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (Sitios.mayorante Prod.fst d T)
    (by positivity : 0 ≤ Real.exp B ^ T.card)) (Oblicuas.cota D T) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1
  unfold factor
  ring

theorem mitad {x : ℝ} (hx : x ≤ 1/2) : Real.exp x ≤ 2 := by
  have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ha
  linarith only [ha,mul_le_mul_of_nonneg_right hx (Real.exp_pos x).le]

theorem porRaiz (h : ∀ i j, 0 ≤ M i j) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (he : 2*escala B*ε ≤ 1/2) (d : ℕ) {i : Sitio s} (hi : i ∈ A) :
    (∑ T ∈ piezas D A with i ∈ T, peso D M B d T) ≤ 4*(escala B)^2*M i.1 i.2*ε := by
  let w (j : Sitio s) := factor B*M j.1 j.2
  have ht := (factorPos B).le
  have hw (j) : 0 ≤ w j := mul_nonneg ht (h _ _)
  have hcap (j) (hj : j ∈ A) : (∑ a ∈ toca D j A, w a) ≤ factor B*(2*ε) := by
    unfold w
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc j hj) ht
  have hb (j) (hj : j ∈ A) : Real.exp (2*∑ a ∈ toca D j A, w a) ≤ 2 := by
    apply mitad
    linarith only [he,hcap j hj,mul_le_mul_of_nonneg_right (doble B) hε]
  calc
    _ ≤ ∑ T ∈ piezas D A with i ∈ T, ∏ j ∈ T, w j := by
      refine sum_le_sum fun T _ => (mayorante D B d h T).2.trans_eq ?_
      rw [show (∏ j ∈ T, w j) = (factor B)^T.card * ∏ j ∈ T, M j.1 j.2 by
        unfold w; rw [prod_mul_distrib,prod_const]]
    _ ≤ w i * (4*∑ j ∈ toca D i A, w j) := by
      refine le_trans ?_ (raiz hw hb hi)
      apply le_of_eq
      refine sum_congr ?_ (fun _ _ => rfl)
      ext T
      simp only [mem_filter]
    _ ≤ w i * (4*(factor B*(2*ε))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hcap i hi) (by norm_num)) (hw i)
    _ = 8*(factor B)^2*M i.1 i.2*ε := by unfold w; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (h _ _)) hε
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*factor B) (doble B) 2
      linarith only [hs,sq_nonneg (factor B)]

theorem cargaGrado (hc : Clase M C σ)
    (h : ∀ i ∈ A, ((A.filter (fun j => D i j)).card:ℝ) ≤ 2*α*s) :
    Carga D A M (α*C) := by
  have hs := Prescribe.tam hc
  have hC := zero_le_one.trans hc.uno
  intro i hi
  calc
    _ ≤ ∑ _ ∈ toca D i A, C/s := sum_le_sum (fun _ _ => Prescribe.entrada hc _ _)
    _ ≤ 2*α*s*(C/s) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h i hi) (by positivity)
    _ = 2*(α*C) := by field_simp; ring

theorem cubre (h : ∀ i j, 0 ≤ M i j) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (he : 2*escala B*ε ≤ 1/2) (d : ℕ) {V : Finset (Sitio s)} (hv : V ⊆ A) :
    (∑ T ∈ piezas D A with ∃ j ∈ V, j ∈ T, peso D M B d T) ≤
      4*(escala B)^2*(∑ i ∈ V, M i.1 i.2)*ε := by
  calc
    _ ≤ ∑ T ∈ piezas D A, ∑ j ∈ V, if j ∈ T then peso D M B d T else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun T _ => ?_
      have h0 (j) (_ : j ∈ V) : 0 ≤ (if j ∈ T then peso D M B d T else 0) := by
        split
        · exact (mayorante D B d h T).1
        exact le_rfl
      split
      · rename_i hx
        obtain ⟨j,hj,ht⟩ := hx
        simpa only [if_pos ht] using single_le_sum
          (f:=fun j => if j ∈ T then peso D M B d T else 0) h0 hj
      exact sum_nonneg h0
    _ ≤ ∑ j ∈ V, 4*(escala B)^2*M j.1 j.2*ε := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter]
      exact porRaiz h hε hc he d (hv hj)
    _ = _ := by rw [mul_sum,sum_mul]

theorem total (h : ∀ i j, 0 ≤ M i j) (hf : ∀ i, ∑ j, M i j = 1) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (he : 2*escala B*ε ≤ 1/2) (d : ℕ) :
    (∑ T ∈ piezas D A, peso D M B d T) ≤ 4*(escala B)^2*s*ε := by
  have hx := cubre h hε hc he d (Subset.refl A)
  have ha : (piezas D A).filter (fun T => ∃ j ∈ A, j ∈ T) = piezas D A := by
    refine filter_true_of_mem fun T ht => ?_
    obtain ⟨ht,hsize,_⟩ := mem_filter.mp ht
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < T.card)
    exact ⟨j,mem_powerset.mp ht hj,hj⟩
  rw [ha] at hx
  refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hε)
  have hu : A ⊆ (univ : Finset (Fin s)) ×ˢ (univ : Finset (Fin s)) := by simp
  refine (sub (w:=fun j => M j.1 j.2) (fun j => h _ _) hu).trans_eq ?_
  rw [sum_product]
  simp [hf]

theorem vecino (h : ∀ i j, 0 ≤ M i j) (hf : ∀ i, ∑ j, M i j = 1)
    (hg : ∀ j, ∑ i, M i j = 1) (hc : Carga D A M ε) {i : Sitio s} (hi : i ∈ A) :
    (∑ j ∈ A.filter (Vecinos.incompatible D i), M j.1 j.2) ≤ 2+2*ε := by
  let X := ({i.1} : Finset (Fin s)) ×ˢ (univ : Finset (Fin s))
  let Y := (univ : Finset (Fin s)) ×ˢ ({i.2} : Finset (Fin s))
  let w (j : Sitio s) := M j.1 j.2
  have hw (j) : 0 ≤ w j := h _ _
  have hs : A.filter (Vecinos.incompatible D i) ⊆ X ∪ Y ∪ toca D i A := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    rcases he with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr
        ⟨mem_singleton.mpr h.symm,mem_univ _⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_univ _,mem_singleton.mpr h.symm⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
  refine (union hw hs).trans (add_le_add ?_ (hc i hi))
  refine (union hw (Subset.refl (X ∪ Y))).trans_eq ?_
  simp [X,Y,w,sum_product,hf,hg,one_add_one_eq_two]

theorem incompatibles (h : ∀ i j, 0 ≤ M i j) (hf : ∀ i, ∑ j, M i j = 1)
    (hg : ∀ j, ∑ i, M i j = 1) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (he : 2*escala B*ε ≤ 1/2) (d : ℕ) (hu : U ⊆ A) :
    (∑ T ∈ piezas D A with ∃ j ∈ Vecinos.vecinos D A U, j ∈ T, peso D M B d T) ≤
      4*(escala B)^2*(2+2*ε)*U.card*ε := by
  let V := Vecinos.vecinos D A U
  have hv : V ⊆ A := filter_subset _ _
  have hm : (∑ j ∈ V, M j.1 j.2) ≤ (2+2*ε)*U.card := by
    calc
      _ ≤ ∑ j ∈ A, ∑ i ∈ U, if Vecinos.incompatible D i j then M j.1 j.2 else 0 := by
        unfold V Vecinos.vecinos
        rw [sum_filter]
        refine sum_le_sum fun j _ => ?_
        have h0 (i) (_ : i ∈ U) : 0 ≤ (if Vecinos.incompatible D i j then M j.1 j.2 else 0) := by
          split
          · exact h _ _
          exact le_rfl
        split
        · rename_i hx
          obtain ⟨i,hi,hi'⟩ := hx
          simpa only [if_pos hi'] using single_le_sum
            (f:=fun i => if Vecinos.incompatible D i j then M j.1 j.2 else 0) h0 hi
        exact sum_nonneg h0
      _ ≤ ∑ _i ∈ U, (2+2*ε) := by
        rw [sum_comm]
        refine sum_le_sum fun i hi => ?_
        rw [← sum_filter]
        exact vecino h hf hg hc (hu hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  refine (cubre h hε hc he d hv).trans ?_
  rw [mul_assoc (4*(escala B)^2) (2+2*ε)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hε

def Cotas (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (ε B : ℝ) : Prop :=
  ∀ d : ℕ, (∀ i ∈ A, (∑ T ∈ piezas D A with i ∈ T, peso D M B d T) ≤
    4*(escala B)^2*M i.1 i.2*ε) ∧
  (∀ U ⊆ A, (∑ T ∈ piezas D A with ∃ j ∈ Vecinos.vecinos D A U, j ∈ T, peso D M B d T) ≤
    4*(escala B)^2*(2+2*ε)*U.card*ε) ∧
  (∑ T ∈ piezas D A, peso D M B d T) ≤ 4*(escala B)^2*s*ε

theorem resumen (h : Equilibrio A C σ M u v) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (he : 2*escala B*ε ≤ 1/2) : Cotas D A M ε B := by
  have hm (i j) : 0 ≤ M i j := (h.1.entrada i j).1
  exact fun d => ⟨fun _ hi => porRaiz hm hε hc he d hi,
    fun _ hu => incompatibles hm h.2.1 h.2.2.1 hε hc he d hu,total hm h.2.1 hε hc he d⟩

theorem fisica {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
    {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ}
    (hα : 0 ≤ α) (hc : Corto π t z α) (hr : numerados π t z R G)
    (h : Equilibrio (Precios.mascara π t z R G) C σ M u v) (he : 2*escala B*(α*C) ≤ 1/2) :
    Cotas (Precios.original R G) (Precios.mascara π t z R G) M (α*C) B :=
  resumen h (mul_nonneg hα (zero_le_one.trans h.1.uno))
    (cargaGrado h.1 (fun _ hi => Precios.dosTramos hc hr.1 hr.2.1 Precios.disponibleMascara hi)) he

/-- Evaluación general sobre un monomio de la base booleana. -/
def zeta {κ : Type} (T : Finset κ) (c : ℝ) (Y : Finset κ) := if T ⊆ Y then c else 0

theorem precioZeta {κ : Type} {X T : Finset κ} (r : κ → Fin s) (d : ℕ)
    (ht : T ⊆ X) (c : ℝ) :
    (∑ V ∈ X.powerset, Sitios.mixto r d V * |diferenciaActiva (zeta T c) V|) =
      Sitios.mixto r d T * |c| := by
  rw [sum_eq_single_of_mem T (mem_powerset.mpr ht)]
  · unfold zeta
    rw [ReinasRecorte.diferenciaZeta,if_pos rfl]
  intro V _ hn
  unfold zeta
  rw [ReinasRecorte.diferenciaZeta,if_neg (Ne.symm hn),abs_zero,mul_zero]

/-- El signo del coeficiente se conserva en el monomio. Se toma valor
absoluto después de la transformación de Möbius. -/
def monomio (D : Sitio s → Sitio s → Prop) (M : Fin s → Fin s → ℝ)
    (B : ℝ) (T : Finset (Sitio s)) :=
  zeta T (Real.exp B ^ T.card * diferenciaActiva (legal D) T * ∏ j ∈ T, M j.1 j.2)

theorem precio (D : Sitio s → Sitio s → Prop) (B : ℝ) (d : ℕ)
    (h : ∀ i j, 0 ≤ M i j) (hu : U ⊆ A) :
    (∑ T ∈ A.powerset, Sitios.mixto Prod.fst d T *
      |diferenciaActiva (monomio D M B U) T|) = peso D M B d U := by
  have hp : 0 ≤ ∏ j ∈ U, M j.1 j.2 := prod_nonneg (fun _ _ => h _ _)
  rw [monomio,precioZeta Prod.fst d hu,abs_mul,abs_of_nonneg hp,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp B ^ U.card),peso]
  ring

theorem umbralCosto (B : ℝ) (hC : 1 ≤ C) {β : ℝ} (hβ : 0 < β) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 ≤ α → α ≤ a →
      2*escala B*(α*C) ≤ 1/2 ∧ 4*(escala B)^2*(2+2*(α*C))*(α*C) ≤ β := by
  have hc := zero_lt_one.trans_le hC
  have ht : 0 < escala B := by unfold escala; positivity
  refine ⟨min (1/C) (min (1/(4*escala B*C)) (β/(16*(escala B)^2*C))),by positivity,?_⟩
  intro α hα ha
  obtain ⟨ha,hb⟩ := le_min_iff.mp ha
  obtain ⟨hb,hd⟩ := le_min_iff.mp hb
  have hx := (le_div_iff₀ hc).mp ha
  have hy := (le_div_iff₀ (by positivity : 0 < 4*escala B*C)).mp hb
  have hz := (le_div_iff₀ (by positivity : 0 < 16*(escala B)^2*C)).mp hd
  refine ⟨by linarith only [hy],?_⟩
  calc
    _ ≤ 4*(escala B)^2*4*(α*C) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)) (by positivity)
    _ = α*(16*(escala B)^2*C) := by ring
    _ ≤ β := hz

theorem umbral (B : ℝ) (hC : 1 ≤ C) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 ≤ α → α ≤ a →
      2*escala B*(α*C) ≤ 1/2 ∧ 4*(escala B)^2*(2+2*(α*C))*(α*C) ≤ 1 :=
  umbralCosto B hC zero_lt_one

theorem costo {β : ℝ} (h : Cotas D A M ε B)
    (hb : 4*(escala B)^2*(2+2*ε)*ε ≤ β) (d : ℕ) (hu : U ⊆ A) :
    (∑ T ∈ piezas D A with ∃ j ∈ Vecinos.vecinos D A U, j ∈ T, peso D M B d T) ≤
      β*U.card := by
  refine ((h d).2.1 U hu).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

/-- Un único cambio de escala para extraer tanto un tamaño fijo como
toda la cola. La barrera de la exploración toma ahora el valor exp 1. -/
theorem franja (h : ∀ i j, 0 ≤ M i j) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (d : ℕ) {i : Sitio s} (hi : i ∈ A)
    {Γ : Finset (Finset (Sitio s))} {m : ℕ} (hΓ : Γ ⊆ piezas D A)
    (hf : ∀ T ∈ Γ, i ∈ T ∧ (2*escala B*ε)^T.card ≤ (2*escala B*ε)^(m+1)) :
    (∑ T ∈ Γ, peso D M B d T) ≤ M i.1 i.2*escala B*(2*escala B*ε)^m := by
  have he : 0 < escala B := by unfold escala; positivity
  have hm := h i.1 i.2
  rcases hε.eq_or_lt with h0|hpos
  · subst ε
    have hz := porRaiz h le_rfl hc (B:=B) (by norm_num) d hi
    rw [mul_zero] at hz
    refine le_trans ?_ (hz.trans (by positivity))
    exact sum_le_sum_of_subset_of_nonneg
      (fun T ht => mem_filter.mpr ⟨hΓ ht,(hf T ht).1⟩)
      (fun T _ _ => (mayorante D B d h T).1)
  let e := Real.exp 1
  let t := 2*e*ε
  let w (j : Sitio s) := M j.1 j.2/t
  let q := 2*escala B*ε
  have he' : 0 < e := Real.exp_pos _
  have ht : 0 < t := by unfold t; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hw (j : Sitio s) : 0 ≤ w j := div_nonneg (h _ _) ht.le
  have hb (j) (hj : j ∈ A) : Real.exp (e*∑ a ∈ toca D j A, w a) ≤ e := by
    apply Real.exp_le_exp.mpr
    unfold w
    rw [← sum_div,← mul_div_assoc,div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left (hc j hj) he'.le).trans_eq (by unfold t; ring)
  have hsum : (∑ T ∈ Γ, ∏ a ∈ T, w a) ≤ w i*e := by
    refine le_trans ?_ ((raizExp he'.le hw hb hi).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ zero_le_one).trans (hb i hi)) (hw i)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => prod_nonneg (fun j _ => hw j))
    intro T ht'
    simp only [mem_filter]
    exact ⟨hΓ ht',(hf T ht').1⟩
  have heq : q = factor B*t := by
    unfold q escala factor t e
    rw [Real.exp_add]
    ring
  calc
    _ ≤ q^(m+1) * ∑ T ∈ Γ, ∏ a ∈ T, w a := by
      rw [mul_sum]
      refine sum_le_sum fun T hT => (mayorante D B d h T).2.trans ?_
      have heq' : (factor B)^T.card * (∏ j ∈ T, M j.1 j.2) =
          q^T.card * (∏ j ∈ T, w j) := by
        unfold w
        rw [prod_div_distrib,prod_const,heq,mul_pow]
        have hn : t^T.card ≠ 0 := pow_ne_zero _ ht.ne'
        rw [mul_assoc (factor B ^ T.card),mul_div_cancel₀ _ hn]
      exact heq'.trans_le (mul_le_mul_of_nonneg_right (hf T hT).2
        (prod_nonneg (fun j _ => hw j)))
    _ ≤ q^(m+1) * (w i * e) := mul_le_mul_of_nonneg_left hsum (pow_nonneg hq _)
    _ = _ := by
      change q^(m+1)*(M i.1 i.2/t*e) = M i.1 i.2*escala B*q^m
      have ht' : q*e = escala B*t := by unfold q t; ring
      calc
        _ = q^m*((q*e)*(M i.1 i.2/t)) := by rw [pow_succ]; ring
        _ = _ := by rw [ht',mul_assoc (escala B),mul_div_cancel₀ _ ht.ne']; ring

theorem tamano (h : ∀ i j, 0 ≤ M i j) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (d : ℕ) {i : Sitio s} (hi : i ∈ A) (m : ℕ) :
    (∑ T ∈ piezas D A with i ∈ T ∧ T.card = m+1, peso D M B d T) ≤
      M i.1 i.2*escala B*(2*escala B*ε)^m := by
  refine franja h hε hc d hi (filter_subset _ _) ?_
  intro T ht
  obtain ⟨_,hiT,hT⟩ := mem_filter.mp ht
  exact ⟨hiT,le_of_eq (congrArg (fun k : ℕ => (2*escala B*ε)^k) hT)⟩

theorem cola (h : ∀ i j, 0 ≤ M i j) (hε : 0 ≤ ε)
    (hc : Carga D A M ε) (he : 2*escala B*ε ≤ 1) (d : ℕ)
    {i : Sitio s} (hi : i ∈ A) (m : ℕ) :
    (∑ T ∈ piezas D A with i ∈ T ∧ m+1 ≤ T.card, peso D M B d T) ≤
      M i.1 i.2*escala B*(2*escala B*ε)^m := by
  refine franja h hε hc d hi (filter_subset _ _) ?_
  intro T ht
  obtain ⟨_,hiT,hT⟩ := mem_filter.mp ht
  exact ⟨hiT,pow_le_pow_of_le_one (by unfold escala; positivity) he hT⟩

end
end ReinasUnion.Arbol
