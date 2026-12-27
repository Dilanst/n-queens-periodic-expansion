import ReinasNudos

/-! Contracción de Wick del producto multilineal. Cada subconjunto de
etiquetas determina las filas y columnas que deben cubrirse exactamente. -/

namespace ReinasTransferencias.Wick
open Finset ReinasComponentes.Llegada ReinasCatalogo
open ReinasExtraccion (ejesLibres)
open ReinasCatalogo.Masa ReinasNudos ReinasNudos.Marcada
open ReinasCatalogo.Segundo (Sit)
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 2100000
set_option maxRecDepth 2600

variable {k d p : ℕ} {U : Finset (Sit k)} {a b c : Lado k} {S : Finset (Lado k)}

def soporte (U : Finset (Sit k)) : Finset (Lado k) :=
  (U.image Prod.fst).disjSum (U.image Prod.snd)

theorem ancho (h : U ∈ nivel k p) : (soporte U).card = 2*p := by
  obtain ⟨he,hc⟩ := miembro.mp h
  rw [soporte,card_disjSum,card_image_of_injOn he.1,card_image_of_injOn he.2,hc,two_mul]

def enlace (U : Finset (Sit k)) : Lado k → Lado k → Prop
  | .inl i, .inr j => (i,j) ∈ U
  | .inr j, .inl i => (i,j) ∈ U
  | _, _ => False

theorem existe (ha : a ∈ soporte U) :
    ∃ b ∈ (soporte U).erase a, enlace U a b := by
  cases a with
  | inl i =>
    obtain ⟨⟨r,j⟩,hu,he⟩ := mem_image.mp (inl_mem_disjSum.mp ha)
    change r = i at he
    subst r
    exact ⟨.inr j,mem_erase.mpr ⟨by simp,inr_mem_disjSum.mpr (mem_image_of_mem _ hu)⟩,hu⟩
  | inr j =>
    obtain ⟨⟨i,r⟩,hu,he⟩ := mem_image.mp (inr_mem_disjSum.mp ha)
    change r = j at he
    subst r
    exact ⟨.inl i,mem_erase.mpr ⟨by simp,inl_mem_disjSum.mpr (mem_image_of_mem _ hu)⟩,hu⟩

theorem unico (h : ejesLibres U) (hb : enlace U a b) (hc : enlace U a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp only [enlace] at hb hc <;> try contradiction
  · exact congrArg Sum.inr (congrArg Prod.snd (h.1 hb hc rfl))
  · exact congrArg Sum.inl (congrArg Prod.fst (h.2 hb hc rfl))

variable (Y : Fin k → Fin k → ℝ)

def peso (S : Finset (Lado k)) (U : Finset (Sit k)) : ℝ :=
  if soporte U = S then ∏ u ∈ U, centrada Y u else 0

def menor (p : ℕ) (S : Finset (Lado k)) : ℝ :=
  ∑ U ∈ nivel k p, peso Y S U

def marcado (p : ℕ) (S : Finset (Lado k)) (a b : Lado k) : ℝ :=
  ∑ U ∈ nivel k (p+1) with enlace U a b, peso Y S U

/-- La pareja de la etiqueta distinguida es única en cada menor parcial. -/
theorem separa (p : ℕ) (ha : a ∈ S) :
    menor Y (p+1) S = ∑ b ∈ S.erase a, marcado Y p S a b := by
  simp only [menor,marcado,sum_filter]
  rw [sum_comm (s := S.erase a)]
  refine sum_congr rfl fun V hV => ?_
  by_cases hv : soporte V = S
  · subst S
    obtain ⟨b,hb,h⟩ := existe ha
    rw [sum_eq_single_of_mem b hb,if_pos h]
    intro c _ hc
    exact if_neg (fun he => hc (unico (miembro.mp hV).1 he h))
  · simp [peso,hv]

theorem cruzado (p : ℕ) {i j : Fin k} (hi : Sum.inl i ∈ S) (hj : Sum.inr j ∈ S) :
    (∑ U ∈ nivel k (p+1) with (i,j) ∈ U, peso Y S U) =
      centrada Y (i,j) * menor Y p ((S.erase (.inl i)).erase (.inr j)) := by
  rw [agregar,menor,mul_sum,sum_filter]
  refine sum_congr rfl fun V _ => ?_
  have hl : (i,j) ∈ libre V ↔ Sum.inl i ∉ soporte V ∧ Sum.inr j ∉ soporte V := by
    simp [Marcada.libre,soporte]
  by_cases hx : (i,j) ∈ libre V
  · obtain ⟨ha,hb⟩ := hl.mp hx
    have hn : (i,j) ∉ V := fun h => ha (inl_mem_disjSum.mpr (mem_image_of_mem _ h))
    have hs : soporte (insert (i,j) V) = insert (.inl i) (insert (.inr j) (soporte V)) := by
      ext z
      cases z <;> simp [soporte]
    have he : soporte (insert (i,j) V) = S ↔
        soporte V = (S.erase (.inl i)).erase (.inr j) := by
      rw [hs]
      constructor
      · intro h
        rw [← h,erase_insert (by simp [ha]),erase_insert hb]
      · intro h
        rw [h,insert_erase (mem_erase.mpr ⟨by simp,hj⟩),insert_erase hi]
    simp only [if_pos hx,peso,he,prod_insert hn]
    split <;> simp
  · have he : soporte V ≠ (S.erase (.inl i)).erase (.inr j) := by
      intro h
      apply hx
      rw [hl,h]
      simp
    simp [hx,peso,he]

theorem pareja (p : ℕ) (ha : a ∈ S) (hb : b ∈ S) :
    (marcado Y p S a b : ℂ) =
      Canonico.axial Y a b * (menor Y p ((S.erase a).erase b) : ℂ) := by
  cases a with
  | inl i =>
    cases b with
    | inl r => simp [marcado,enlace,Canonico.axial]
    | inr j =>
      have hm : marcado Y p S (.inl i) (.inr j) =
          ∑ U ∈ nivel k (p+1) with (i,j) ∈ U, peso Y S U := by
        unfold marcado
        exact sum_congr (by ext V; simp [enlace]) fun _ _ => rfl
      rw [hm,cruzado Y p ha hb,Complex.ofReal_mul]
      rfl
  | inr j =>
    cases b with
    | inl i =>
      have hm : marcado Y p S (.inr j) (.inl i) =
          ∑ U ∈ nivel k (p+1) with (i,j) ∈ U, peso Y S U := by
        unfold marcado
        exact sum_congr (by ext V; simp [enlace]) fun _ _ => rfl
      rw [hm,cruzado Y p hb ha,Complex.ofReal_mul,erase_right_comm]
      rfl
    | inr r => simp [marcado,enlace,Canonico.axial]

theorem vacio : menor Y 0 ∅ = 1 := by
  have h : nivel k 0 = {∅} := by
    ext V
    rw [miembro,card_eq_zero,mem_singleton]
    exact ⟨fun hv => hv.2, fun hv => by subst V; simp [ejesLibres]⟩
  simp [menor,h,peso,soporte]

/-- Para cualquier numeración inyectiva de las patas, la contracción
es el menor con exactamente esas etiquetas, incluso si se anula. -/
theorem contraccion {f : Fin d → Lado k} (hf : Function.Injective f)
    (p : ℕ) (s : Finset (Fin d)) (hs : s.card = 2*p) :
    Piernas.wick (fun i j => Canonico.axial Y (f i) (f j)) p s =
      (menor Y p (s.image f) : ℂ) := by
  induction p generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by simpa using hs)
    simp [he,Piernas.wick,vacio]
  | succ p ih =>
    have hn : s.Nonempty := card_pos.mp (by omega)
    let i := s.min' hn
    have hi : i ∈ s := min'_mem _ _
    have ha : f i ∈ s.image f := mem_image_of_mem _ hi
    rw [separa Y p ha,Complex.ofReal_sum,← image_erase hf,sum_image hf.injOn]
    simp only [Piernas.wick,dif_pos hn]
    refine sum_congr rfl fun j hj => ?_
    have hb : f j ∈ s.image f := mem_image_of_mem _ (mem_of_mem_erase hj)
    have hc : ((s.erase i).erase j).card = 2*p := by
      rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
      omega
    rw [pareja Y p ha hb,ih _ hc,image_erase hf,image_erase hf]

theorem numeracion {α : Type} [Fintype α] {f : Fin d → α} :
    f ∈ Piernas.etiquetas α d ↔ Function.Injective f := by
  simp [Piernas.etiquetas]

/-- Cada subconjunto de tamaño d tiene exactamente d! numeraciones. -/
theorem multiplicidad {α : Type} [Fintype α] [DecidableEq α]
    {T : Finset α} (ht : T.card = d) :
    ((Piernas.etiquetas α d).filter (fun f => univ.image f = T)).card = d.factorial := by
  calc
    _ = (univ : Finset (Fin d ≃ T)).card := by
      symm
      refine card_bij (fun e _ i => (e i).val) ?_ ?_ ?_
      · intro e _
        refine mem_filter.mpr ⟨numeracion.mpr ?_,?_⟩
        · exact fun _ _ h => e.injective (Subtype.ext h)
        · ext x
          constructor
          · intro hx
            obtain ⟨i,_,rfl⟩ := mem_image.mp hx
            exact (e i).property
          · intro hx
            exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp⟩
      · intro e _ g _ he
        exact Equiv.ext (fun i => Subtype.ext (congrFun he i))
      · intro f hf
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hf
        have hi := numeracion.mp h₁
        let g : Fin d → T := fun i => ⟨f i, h₂ ▸ mem_image_of_mem f (mem_univ i)⟩
        have hg : Function.Bijective g := by
          refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
          intro x
          have hx : x.val ∈ univ.image f := by rw [h₂]; exact x.property
          obtain ⟨i,_,he⟩ := mem_image.mp hx
          exact ⟨i,Subtype.ext he⟩
        exact ⟨Equiv.ofBijective g hg,mem_univ _,rfl⟩
    _ = _ := by rw [card_univ,Fintype.card_equiv (equivFinOfCardEq ht).symm,Fintype.card_fin]

def suma (A : Finset (Lado k) → ℂ) (p : ℕ) :=
  ((2*p).factorial : ℂ)⁻¹ * ∑ f ∈ Piernas.etiquetas (Lado k) (2*p),
    A (univ.image f) * Piernas.wick (fun i j => Canonico.axial Y (f i) (f j)) p univ

/-- Identidad multilineal con peso arbitrario del conjunto de etiquetas. -/
theorem ponderado (A : Finset (Lado k) → ℂ) (p : ℕ) :
    suma Y A p =
      ∑ U ∈ nivel k p, A (soporte U) * ((∏ u ∈ U, centrada Y u : ℝ) : ℂ) := by
  have h (f : Fin (2*p) → Lado k) (hf : f ∈ Piernas.etiquetas (Lado k) (2*p)) :
      A (univ.image f) * Piernas.wick (fun i j => Canonico.axial Y (f i) (f j)) p univ =
        ∑ U ∈ nivel k p, if univ.image f = soporte U then
          A (soporte U) * ((∏ u ∈ U, centrada Y u : ℝ) : ℂ) else 0 := by
    rw [contraccion Y (numeracion.mp hf) p univ (by simp)]
    simp only [menor,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun V _ => ?_
    by_cases he : univ.image f = soporte V
    · simp [he,peso]
    · simp [he,Ne.symm he,peso]
  rw [suma,sum_congr rfl h,sum_comm,mul_sum]
  refine sum_congr rfl fun V hV => ?_
  rw [← sum_filter,sum_const,multiplicidad (ancho hV),nsmul_eq_mul,inv_mul_cancel_left₀]
  exact_mod_cast (Nat.factorial_pos (2*p)).ne'

def desnudo (j : ℕ) := suma Y (fun _ => 1) j

theorem universal (j : ℕ) :
    desnudo Y j =
      ∑ U ∈ parciales k with U.card = j, ((∏ u ∈ U, centrada Y u : ℝ) : ℂ) := by
  simp only [desnudo,ponderado,nivel,one_mul]

theorem lectura (j : ℕ) : desnudo Y j = Lectura.lee j (parcialesZ Y) := by
  rw [Lectura.precio,universal]

def Vestido : Prop :=
  ∀ k : ℕ, ∀ Y : Fin k → Fin k → ℝ, (∀ i, ∑ j, Y i j = 1) →
    (∀ j, ∑ i, Y i j = 1) → ∀ j, 4 ≤ j → Matriz.precio Y j = desnudo Y j

theorem equivalencia : Matriz.DesdeCuatro ↔ Vestido := by
  simp only [Matriz.DesdeCuatro,Vestido,universal]


theorem nulo (hp : k < p) : desnudo Y p = 0 := by
  rw [universal]
  refine sum_eq_zero fun U hu => ?_
  obtain ⟨hv,hc⟩ := mem_filter.mp hu
  have h := cabeParcial hv
  omega

/-- Contracción de los factores lineales con un marcador por etiqueta.
El grado se cuenta por pares, es decir una potencia de z por enlace. -/
theorem generador (A : Finset (Lado k) → ℂ) (z : ℂ) :
    ∑ p ∈ range (k+1), z^p * suma Y A p =
      ∑ U ∈ parciales k,
        z^U.card * (A (soporte U) * ((∏ u ∈ U, centrada Y u : ℝ) : ℂ)) := by
  simp only [ponderado,nivel,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [sum_eq_single_of_mem U.card (mem_range.mpr (Nat.lt_succ_of_le (cabeParcial hu))),if_pos rfl]
  intro j _ hj
  rw [if_neg (Ne.symm hj),mul_zero]

theorem polinomio (z : ℂ) :
    ∑ p ∈ range (k+1), z^p * desnudo Y p = parcialesZ Y z := by
  simpa only [desnudo,one_mul,parcialesZ] using generador Y (fun _ => 1) z

/-- Una contracción con la pata inicial especificada. -/
def abre (K : Fin d → Fin d → ℂ) (p : ℕ) (s : Finset (Fin d)) (a : Fin d) :=
  ∑ b ∈ s.erase a, K a b * Piernas.wick K p ((s.erase a).erase b)

theorem doble {K : Fin d → Fin d → ℂ} {p : ℕ}
    (ih : ∀ s : Finset (Fin d), s.card = 2*(p+1) → ∀ a ∈ s, Piernas.wick K (p+1) s = abre K p s a)
    {s : Finset (Fin d)} {i j : Fin d} (hs : s.card = 2*(p+2)) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    abre K (p+1) s i =
      K i j * Piernas.wick K (p+1) ((s.erase i).erase j) +
      ∑ a ∈ (s.erase i).erase j, ∑ b ∈ (s.erase i).erase j, if b ≠ a then
        K i a * (K j b * Piernas.wick K p ((((s.erase i).erase j).erase a).erase b))
        else 0 := by
  rw [abre,← add_sum_erase _ _ hj]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have h : j ∈ (s.erase i).erase a := mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hj⟩
  have hc : ((s.erase i).erase a).card = 2*(p+1) := by
    rw [card_erase_of_mem (mem_of_mem_erase ha),card_erase_of_mem hi,hs]
    omega
  rw [ih _ hc _ h,abre,erase_right_comm (s := s.erase i) (a := a) (b := j),
    ← sum_filter,filter_ne',mul_sum]

/-- La recursión puede iniciarse por cualquier pata, aun con etiquetas repetidas. -/
theorem apertura {K : Fin d → Fin d → ℂ} (hk : ∀ i j, K i j = K j i) (p : ℕ) :
    ∀ s : Finset (Fin d), s.card = 2*(p+1) → ∀ i ∈ s, Piernas.wick K (p+1) s = abre K p s i := by
  induction p with
  | zero =>
    intro s hs i hi
    have hn : s.Nonempty := ⟨i,hi⟩
    let j := s.min' hn
    have hj : j ∈ s := min'_mem _ _
    rw [Piernas.wick,dif_pos hn]
    change abre K 0 s j = abre K 0 s i
    by_cases he : i = j
    · rw [he]
    have hij := mem_erase.mpr ⟨he,hi⟩
    have hji := mem_erase.mpr ⟨Ne.symm he,hj⟩
    rw [abre,abre,← add_sum_erase _ _ hij,← add_sum_erase _ _ hji]
    have ht : (s.erase i).erase j = ∅ := card_eq_zero.mp (by
      rw [card_erase_of_mem hji,card_erase_of_mem hi,hs])
    rw [hk j i,erase_right_comm (s := s) (a := j) (b := i),ht,sum_empty,sum_empty]
  | succ p ih =>
    intro s hs i hi
    have hn : s.Nonempty := ⟨i,hi⟩
    let j := s.min' hn
    have hj : j ∈ s := min'_mem _ _
    rw [Piernas.wick,dif_pos hn]
    change abre K (p+1) s j = abre K (p+1) s i
    by_cases he : i = j
    · rw [he]
    have hij := mem_erase.mpr ⟨he,hi⟩
    have hji := mem_erase.mpr ⟨Ne.symm he,hj⟩
    rw [doble ih hs hj hij,doble ih hs hi hji,hk j i,erase_right_comm (s := s) (a := j) (b := i)]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    rw [if_pos hab,if_pos (Ne.symm hab),erase_right_comm (a := b) (b := a),mul_left_comm]

/-- El valor no depende del orden de la numeración de las patas. -/
theorem renumera {m : ℕ} {K : Fin m → Fin m → ℂ} (hk : ∀ i j, K i j = K j i)
    {e : Fin d → Fin m} (he : Function.Injective e) (p : ℕ) (s : Finset (Fin d))
    (hs : s.card = 2*p) :
    Piernas.wick (fun i j => K (e i) (e j)) p s = Piernas.wick K p (s.image e) := by
  induction p generalizing s with
  | zero => simp only [Piernas.wick]
  | succ p ih =>
    have hn : s.Nonempty := card_pos.mp (by omega)
    let i := s.min' hn
    have hi : i ∈ s := min'_mem _ _
    have hc : (s.image e).card = 2*(p+1) := (card_image_of_injective _ he).trans hs
    rw [apertura hk p _ hc _ (mem_image_of_mem _ hi),abre,← image_erase he,sum_image he.injOn]
    simp only [Piernas.wick,dif_pos hn]
    refine sum_congr rfl fun j hj => ?_
    have ht : ((s.erase i).erase j).card = 2*p := by
      rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
      omega
    rw [ih _ ht,image_erase he,image_erase he]

theorem restringe (K H : Fin d → Fin d → ℂ) (p : ℕ) (s : Finset (Fin d))
    (h : ∀ i ∈ s, ∀ j ∈ s, K i j = H i j) :
    Piernas.wick K p s = Piernas.wick H p s := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    by_cases hs : s.Nonempty
    · let i := s.min' hs
      have hi : i ∈ s := min'_mem _ _
      simp only [Piernas.wick,dif_pos hs]
      refine sum_congr rfl fun j hj => ?_
      rw [h i hi j (mem_of_mem_erase hj)]
      exact congrArg (fun z => H i j * z) (ih _ fun _ ha _ hb =>
        h _ (mem_of_mem_erase (mem_of_mem_erase ha)) _ (mem_of_mem_erase (mem_of_mem_erase hb)))
    · simp [Piernas.wick,hs]

/-- El factor lineal sumado sobre todas las etiquetas se anula aun
cuando las otras patas se repiten. -/
theorem lineal {ι : Type} [Fintype ι] {K : ι → ι → ℂ} (hk : ∀ i j, K i j = K j i)
    (h0 : ∀ j, ∑ i, K i j = 0) (f : Fin d → ι) (p : ℕ)
    (s : Finset (Fin d)) (hs : s.card = 2*(p+1)) (i : Fin d) (hi : i ∈ s) :
    ∑ x : ι, Piernas.wick (fun a b => K (Function.update f i x a) (Function.update f i x b))
        (p+1) s = 0 := by
  let H (x : ι) (a b : Fin d) := K (Function.update f i x a) (Function.update f i x b)
  have h (x : ι) : Piernas.wick (H x) (p+1) s =
      ∑ j ∈ s.erase i, K x (f j) * Piernas.wick (fun a b => K (f a) (f b)) p ((s.erase i).erase j) := by
    rw [apertura (K := H x) (fun _ _ => hk _ _) p _ hs _ hi,abre]
    refine sum_congr rfl fun j hj => ?_
    have hh : H x i j = K x (f j) := by simp [H,(mem_erase.mp hj).1]
    rw [hh]
    refine congrArg (fun z => K x (f j) * z) (restringe _ _ _ _ ?_)
    intro a ha b hb
    simp [H,(mem_erase.mp (mem_of_mem_erase ha)).1,(mem_erase.mp (mem_of_mem_erase hb)).1]
  change ∑ x, Piernas.wick (H x) (p+1) s = 0
  simp_rw [h]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_mul,h0,zero_mul]

theorem centrado (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1)
    (a : Lado k) : ∑ b, Canonico.axial Y b a = 0 := by
  rw [Fintype.sum_sum_type]
  cases a with
  | inl i =>
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    have h : ∑ j, centrada Y (i,j) = 0 := by simp [centrada,sum_sub_distrib,hf,hk]
    change (∑ _ : Fin k, (0:ℂ)) + ∑ j, (centrada Y (i,j) : ℂ) = 0
    rw [sum_const_zero,zero_add,← Complex.ofReal_sum,h,Complex.ofReal_zero]
  | inr j =>
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    have h : ∑ i, centrada Y (i,j) = 0 := by simp [centrada,sum_sub_distrib,hc,hk]
    change (∑ i, (centrada Y (i,j) : ℂ)) + (∑ _ : Fin k, (0:ℂ)) = 0
    rw [sum_const_zero,add_zero,← Complex.ofReal_sum,h,Complex.ofReal_zero]

theorem cancela (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1)
    (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)) (hs : s.card = 2*(p+1))
    (i : Fin d) (hi : i ∈ s) :
    ∑ x : Lado k, Piernas.wick (fun a b =>
        Canonico.axial Y (Function.update f i x a) (Function.update f i x b)) (p+1) s = 0 :=
  lineal (by intro u v; cases u <;> cases v <;> rfl) (centrado Y hf hc) f p s hs i hi

open Filter ReinasCatalogo.Lectura
open ReinasDiscos.Ancla (raiz)
open scoped Topology

def propagador (z : ℂ) := Canonico.libre (Canonico.axial Y) z

theorem invertible : ∀ᶠ z : ℂ in 𝓝 0, (1 + z • Canonico.axial Y).det ≠ 0 := by
  have hm : Continuous (fun z : ℂ => (1 : Matrix (Lado k) (Lado k) ℂ) +
      z • Canonico.axial Y) := continuous_const.add (continuous_id.smul continuous_const)
  exact hm.matrix_det.continuousAt.eventually_ne (by simp :
    (1 + (0:ℂ) • Canonico.axial Y).det ≠ 0)

theorem resuelve {z : ℂ} (hz : (1 + z • Canonico.axial Y).det ≠ 0)
    (a b : Lado k) :
    propagador Y z a b = z * (Canonico.axial Y a b -
      ∑ t, Canonico.axial Y a t * propagador Y z t b) := by
  have h : (1 + z • Canonico.axial Y) * propagador Y z = z • Canonico.axial Y := by
    unfold propagador Canonico.libre
    rw [← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz),one_mul]
  rw [add_mul,one_mul,smul_mul_assoc] at h
  have he := congrArg (fun M : Matrix (Lado k) (Lado k) ℂ => M a b) h
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply] at he
  linear_combination he

theorem simetrico {z : ℂ} (hz : (1 + z • Canonico.axial Y).det ≠ 0)
    (a b : Lado k) : propagador Y z a b = propagador Y z b a := by
  have ht : (Canonico.axial Y).transpose = Canonico.axial Y := by
    ext i j
    cases i <;> cases j <;> rfl
  have he : propagador Y z = 1 - (1 + z • Canonico.axial Y)⁻¹ := by
    unfold propagador Canonico.libre
    let B := 1 + z • Canonico.axial Y
    calc
      _ = B⁻¹ * (B - 1) := by simp [B]
      _ = _ := by rw [mul_sub,Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hz),mul_one]
  have h : (propagador Y z).transpose = propagador Y z := by
    rw [he,Matrix.transpose_sub,Matrix.transpose_nonsing_inv,Matrix.transpose_add,
      Matrix.transpose_one,Matrix.transpose_smul,ht]
  exact (congrArg (fun M : Matrix (Lado k) (Lado k) ℂ => M a b) h).symm

def momento (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)) (z : ℂ) :=
  raiz Y z * Piernas.wick (fun i j => propagador Y z (f i) (f j)) p s

theorem regular (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)) :
    AnalyticAt ℂ (momento Y f p s) 0 := by
  have hg (z : ℂ) (u v : Lado k) : propagador Y z u v = z * Matriz.R Y z u v := by
    unfold propagador Canonico.libre Matriz.R Matriz.O
    rw [mul_smul_comm]
    rfl
  unfold momento
  apply AnalyticAt.fun_mul (Matriz.raizRegular Y)
  apply Piernas.regularWick
  intro a b
  simp_rw [hg]
  exact analyticAt_id.fun_mul (Matriz.regular Y _ _)

theorem aperturaVestida {z : ℂ} (hz : (1 + z • Canonico.axial Y).det ≠ 0)
    (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)) (hs : s.card = 2*(p+1))
    (i : Fin d) (hi : i ∈ s) :
    momento Y f (p+1) s z = ∑ j ∈ s.erase i,
      propagador Y z (f i) (f j) * momento Y f p ((s.erase i).erase j) z := by
  unfold momento
  rw [apertura (K := fun a b => propagador Y z (f a) (f b))
    (fun _ _ => simetrico Y hz _ _) p s hs i hi,abre,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cambia (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)) (i j : Fin d)
    (t : Lado k) (z : ℂ) :
    momento Y (Function.update f i t) p ((s.erase i).erase j) z =
      momento Y f p ((s.erase i).erase j) z := by
  unfold momento
  refine congrArg (fun w => raiz Y z * w) (restringe _ _ _ _ ?_)
  intro a ha b hb
  simp [(mem_erase.mp (mem_of_mem_erase ha)).1,(mem_erase.mp (mem_of_mem_erase hb)).1]

/-- Ecuación de integración por partes de los momentos vestidos. Cada
rama consume un grado del parámetro, sin restricciones sobre las etiquetas. -/
theorem aperturaOrigen (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d))
    (hs : s.card = 2*(p+1)) (i : Fin d) (hi : i ∈ s) :
    momento Y f (p+1) s =ᶠ[𝓝 0] fun z => z * (
      (∑ j ∈ s.erase i, Canonico.axial Y (f i) (f j) * momento Y f p ((s.erase i).erase j) z) -
      ∑ t, Canonico.axial Y (f i) t * momento Y (Function.update f i t) (p+1) s z) := by
  filter_upwards [invertible Y] with z hz
  have he (t : Lado k) : momento Y (Function.update f i t) (p+1) s z =
      ∑ j ∈ s.erase i, propagador Y z t (f j) * momento Y f p ((s.erase i).erase j) z := by
    rw [aperturaVestida Y hz _ p s hs i hi]
    refine sum_congr rfl fun j hj => ?_
    rw [cambia,Function.update_self,Function.update_of_ne (mem_erase.mp hj).1]
  rw [aperturaVestida Y hz f p s hs i hi]
  simp_rw [he,mul_sum]
  rw [sum_comm (s := univ),← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul,← sub_mul,← mul_assoc,resuelve Y hz (f i) (f j)]

theorem leeConst (j : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    lee j (fun z => c * f z) = c * lee j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    have he : dslope (fun z => c * f z) 0 = fun z => c * dslope f 0 z := by
      funext z
      by_cases hz : z = 0
      · subst z
        rw [dslope_same,dslope_same,deriv_const_mul_field]
      apply mul_left_cancel₀ hz
      rw [diferencia,mul_left_comm z c,diferencia,mul_sub]
    rw [lee,he,ih,lee]

theorem leeResta (j : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    lee j (fun z => f z - g z) = lee j f - lee j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    have he : dslope (fun z => f z - g z) 0 = fun z => dslope f 0 z - dslope g 0 z := by
      funext z
      by_cases hz : z = 0
      · subst z
        rw [dslope_same,dslope_same,dslope_same,deriv_sub hf.differentiableAt hg.differentiableAt]
      apply mul_left_cancel₀ hz
      rw [diferencia,mul_sub,diferencia,diferencia]
      ring
    rw [lee,he,ih (pendiente hf) (pendiente hg)]
    rfl

theorem desplaza (j : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    lee (j+1) (fun z => z * f z) = lee j f := by
  have he : dslope (fun z => z * f z) 0 = f := by
    funext z
    by_cases hz : z = 0
    · subst z
      rw [dslope_same]
      simpa using ((hasDerivAt_id' (0:ℂ)).mul hf.differentiableAt.hasDerivAt).deriv
    apply mul_left_cancel₀ hz
    rw [diferencia,zero_mul,sub_zero]
  rw [lee,he]

theorem leePaso {α β : Type} (s : Finset α) (t : Finset β) (u : α → ℂ) (v : β → ℂ)
    (F : α → ℂ → ℂ) (G : β → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (F a) 0) (hg : ∀ b ∈ t, AnalyticAt ℂ (G b) 0) (m : ℕ) :
    lee (m+1) (fun z => z * ((∑ a ∈ s, u a * F a z) - ∑ b ∈ t, v b * G b z)) =
      (∑ a ∈ s, u a * lee m (F a)) - ∑ b ∈ t, v b * lee m (G b) := by
  have ha (a) (h : a ∈ s) : AnalyticAt ℂ (fun z => u a * F a z) 0 :=
    analyticAt_const.fun_mul (hf a h)
  have hb (b) (h : b ∈ t) : AnalyticAt ℂ (fun z => v b * G b z) 0 :=
    analyticAt_const.fun_mul (hg b h)
  have h₁ : AnalyticAt ℂ (fun z => ∑ a ∈ s, u a * F a z) 0 := by
    apply Finset.analyticAt_sum
    exact ha
  have h₂ : AnalyticAt ℂ (fun z => ∑ b ∈ t, v b * G b z) 0 := by
    apply Finset.analyticAt_sum
    exact hb
  rw [desplaza m (h₁.fun_sub h₂),leeResta m h₁ h₂,
    leeSuma s (fun a z => u a * F a z) ha,leeSuma t (fun b z => v b * G b z) hb]
  simp only [leeConst]

/-- Recurrencia finita de los coeficientes de cualquier momento vestido.
Para el segundo sumando se sustituye la etiqueta de la pata abierta. -/
theorem recurrencia (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d))
    (hs : s.card = 2*(p+1)) (i : Fin d) (hi : i ∈ s) (m : ℕ) :
    lee (m+1) (momento Y f (p+1) s) =
      (∑ j ∈ s.erase i, Canonico.axial Y (f i) (f j) *
        lee m (momento Y f p ((s.erase i).erase j))) -
      ∑ t, Canonico.axial Y (f i) t * lee m (momento Y (Function.update f i t) (p+1) s) := by
  rw [Canonico.lectura (aperturaOrigen Y f p s hs i hi)]
  exact leePaso (s.erase i) univ (fun j => Canonico.axial Y (f i) (f j))
    (Canonico.axial Y (f i)) (fun j => momento Y f p ((s.erase i).erase j))
    (fun t => momento Y (Function.update f i t) (p+1) s)
    (fun _ _ => regular Y _ _ _) (fun _ _ => regular Y _ _ _) m


/-- Por debajo del número de pares no aparece ningún coeficiente.
En el propio grado de arranque queda exactamente Wick sin vestir. -/
theorem arranque (m p : ℕ) (h : m ≤ p) (f : Fin d → Lado k) (s : Finset (Fin d))
    (hs : s.card = 2*p) :
    lee m (momento Y f p s) = if p = m then
      Piernas.wick (fun a b => Canonico.axial Y (f a) (f b)) p s else 0 := by
  induction m generalizing p f s with
  | zero =>
    cases p with
    | zero => simp [lee,momento,Piernas.wick,ReinasDiscos.Ancla.raizInicio]
    | succ p =>
      have hn : s.Nonempty := card_pos.mp (by omega)
      simp [lee,momento,Piernas.wick,hn,propagador,Canonico.libre]
  | succ m ih =>
    cases p with
    | zero => omega
    | succ p =>
      have hn : s.Nonempty := card_pos.mp (by omega)
      let i := s.min' hn
      have hi : i ∈ s := min'_mem _ _
      rw [recurrencia Y f p s hs i hi m]
      have hc (t : Lado k) : lee m (momento Y (Function.update f i t) (p+1) s) = 0 := by
        rw [ih (p+1) (by omega) _ _ hs,if_neg (by omega)]
      simp only [hc,mul_zero,sum_const_zero,sub_zero]
      by_cases he : p = m
      · rw [if_pos (by omega),Piernas.wick,dif_pos hn]
        refine sum_congr rfl fun j hj => ?_
        have ht : ((s.erase i).erase j).card = 2*p := by
          rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
          omega
        rw [ih p (by omega) _ _ ht,if_pos he]
      · rw [if_neg (by omega)]
        refine sum_eq_zero fun j hj => ?_
        have ht : ((s.erase i).erase j).card = 2*p := by
          rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
          omega
        rw [ih p (by omega) _ _ ht,if_neg he,mul_zero]

open ReinasCatalogo.Piernas

def pondera (v p : ℕ) (c : Composition (2*p)) (f : Fin c.length → Lado k) : ℂ :=
  ((v.factorial : ℂ)⁻¹) * vertice (fun _ : Lado k => (1:ℂ)) c f

def capa (l v : ℕ) (z : ℂ) :=
  ∑ c ∈ grados (v+l) v, ∑ f ∈ etiquetas (Lado k) c.length,
    pondera v (v+l) c f * momento Y (fun i => f (c.index i)) (v+l) univ z

theorem termino (l v : ℕ) (z : ℂ) :
    raiz Y z * V (fun _ : Lado k => (1:ℂ)) (propagador Y z) l v = capa Y l v z := by
  simp only [V,Piernas.junta,Algebra.id.map_eq_id,RingHom.id_apply,capa,mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
  unfold pondera momento
  ring

theorem capaRegular (l v : ℕ) : AnalyticAt ℂ (capa Y l v) 0 := by
  unfold capa
  apply Finset.analyticAt_sum
  intro c _
  apply Finset.analyticAt_sum
  intro f _
  exact analyticAt_const.fun_mul (regular Y _ _ _)

theorem leeCapa (l v j : ℕ) :
    lee j (capa Y l v) =
      ∑ c ∈ grados (v+l) v, ∑ f ∈ etiquetas (Lado k) c.length,
        pondera v (v+l) c f * lee j (momento Y (fun i => f (c.index i)) (v+l) univ) := by
  unfold capa
  rw [leeSuma]
  · refine sum_congr rfl fun c _ => ?_
    rw [leeSuma]
    · exact sum_congr rfl fun f _ => leeConst j _ _
    · exact fun _ _ => analyticAt_const.fun_mul (regular Y _ _ _)
  intro c _
  apply Finset.analyticAt_sum
  exact fun _ _ => analyticAt_const.fun_mul (regular Y _ _ _)

theorem leeMas (j : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    lee j (fun z => f z + g z) = lee j f + lee j g := by
  have h := leeResta j (hf.fun_add hg) hg
  simp only [add_sub_cancel_right] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

/-- Expresión del precio de Matriz en los momentos que siguen la recurrencia. -/
theorem precio (j : ℕ) :
    Matriz.precio Y j = lee j (raiz Y) +
      ∑ a ∈ range (j-2), ∑ b ∈ range (2*(a+1)), lee j (capa Y (a+1) (b+1)) := by
  have h (z : ℂ) : Piernas.S (fun _ : Lado k => (1:ℂ))
      (Canonico.libre (Canonico.axial Y) z) (raiz Y z) (j-2) =
        raiz Y z + ∑ a ∈ range (j-2), ∑ b ∈ range (2*(a+1)), capa Y (a+1) (b+1) z := by
    change Piernas.S _ (propagador Y z) _ _ = _
    simp only [Piernas.S,mul_add,mul_one,mul_sum,termino]
  have hg : AnalyticAt ℂ (fun z =>
      ∑ a ∈ range (j-2), ∑ b ∈ range (2*(a+1)), capa Y (a+1) (b+1) z) 0 := by
    apply Finset.analyticAt_sum
    intro a _
    apply Finset.analyticAt_sum
    exact fun _ _ => capaRegular Y _ _
  unfold Matriz.precio
  simp_rw [h]
  rw [leeMas j (Matriz.raizRegular Y) hg,leeSuma]
  · congr 1
    refine sum_congr rfl fun _ _ => ?_
    rw [leeSuma]
    exact fun _ _ => capaRegular Y _ _
  intro a _
  apply Finset.analyticAt_sum
  exact fun _ _ => capaRegular Y _ _

/-- La recurrencia de Wick una vez fijados los coeficientes del vacío. -/
def cuenta (D : ℕ → ℂ) : ℕ → (Fin d → Lado k) → ℕ → Finset (Fin d) → ℂ
  | 0, _, 0, _ => D 0
  | 0, _, _+1, _ => 0
  | m+1, _, 0, _ => D (m+1)
  | m+1, f, p+1, s =>
    if hn : s.Nonempty then
      let i := s.min' hn
      (∑ j ∈ s.erase i, Canonico.axial Y (f i) (f j) *
        cuenta D m f p ((s.erase i).erase j)) -
      ∑ t, Canonico.axial Y (f i) t * cuenta D m (Function.update f i t) (p+1) s
    else 0

def vacua (m : ℕ) := lee m (raiz Y)

theorem algoritmo (m : ℕ) (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d))
    (hs : s.card = 2*p) :
    lee m (momento Y f p s) = cuenta Y (vacua Y) m f p s := by
  induction m generalizing p s f with
  | zero =>
    cases p with
    | zero =>
      have he : momento Y f 0 s = raiz Y := by funext z; simp [momento,wick]
      rw [he,cuenta,vacua]
    | succ p =>
      rw [arranque Y 0 _ (by omega) _ _ hs,if_neg (by omega),cuenta]
  | succ m ih =>
    cases p with
    | zero =>
      have he : momento Y f 0 s = raiz Y := by funext z; simp [momento,wick]
      rw [he,cuenta,vacua]
    | succ p =>
      have hn : s.Nonempty := card_pos.mp (by omega)
      let i := s.min' hn
      have hi : i ∈ s := min'_mem _ _
      rw [recurrencia Y f p s hs i hi m,cuenta,dif_pos hn]
      refine congrArg₂ (· - ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun t _ => ?_)
      · have ht : ((s.erase i).erase j).card = 2*p := by
          rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
          omega
        rw [ih _ p _ ht]
      · rw [ih _ _ _ hs]

def finito (D : ℕ → ℂ) (j : ℕ) : ℂ :=
  D j + ∑ a ∈ range (j-2), ∑ b ∈ range (2*(a+1)),
    ∑ c ∈ grados (b+1+(a+1)) (b+1), ∑ f ∈ etiquetas (Lado k) c.length,
      pondera (b+1) (b+1+(a+1)) c f *
        cuenta Y D j (fun i => f (c.index i)) (b+1+(a+1)) univ

theorem precioFinito (j : ℕ) : Matriz.precio Y j = finito Y (vacua Y) j := by
  rw [precio,finito]
  simp_rw [leeCapa]
  refine congrArg (fun w => vacua Y j + w) (sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_)
  rw [algoritmo Y j (fun i => f (c.index i)) (b+1+(a+1)) univ (by simp)]

/-- Únicamente el vacío conserva una lectura analítica. -/
def Finita : Prop :=
  ∀ k : ℕ, ∀ Y : Fin k → Fin k → ℝ, (∀ i, ∑ j, Y i j = 1) →
    (∀ j, ∑ i, Y i j = 1) → ∀ j, 4 ≤ j → finito Y (vacua Y) j = desnudo Y j

theorem reduccion : Matriz.DesdeCuatro ↔ Finita := by
  simp only [equivalencia,Vestido,Finita,precioFinito]

/-- Lectura de una derivada por división sucesiva, en cualquier grado. -/
theorem leeDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    lee m (deriv f) = ((m:ℂ)+1) * lee (m+1) f := by
  induction m generalizing f with
  | zero => simp [Lectura.lee,dslope_same]
  | succ m ih =>
    let g := dslope f 0
    have hg : AnalyticAt ℂ g 0 := pendiente hf
    have he : f = fun z => f 0 + z * g z := by
      funext z
      rw [show z * g z = f z - f 0 from diferencia f z]
      ring
    have h : deriv f =ᶠ[𝓝 0] fun z => g z + z * deriv g z := by
      filter_upwards [hg.eventually_analyticAt] with z hz
      have hh := ((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).const_add (f 0)
      rw [← he] at hh
      simpa using hh.deriv
    have hx : AnalyticAt ℂ (fun z => z * deriv g z) 0 := analyticAt_id.fun_mul hg.deriv
    rw [Canonico.lectura h,leeMas _ hg hx,desplaza m hg.deriv,ih hg]
    change lee (m+1) g + ((m:ℂ)+1) * lee (m+1) g =
      (((m+1:ℕ):ℂ)+1) * lee (m+1) g
    push_cast
    ring

open ReinasDiscos.Ancla (modo logRaiz raizInicio)

def cociente (i : Fin k) (z : ℂ) := raiz Y z / (1 - z^2 * (modo Y i : ℂ))
def auxiliar (i : Fin k) (z : ℂ) := z * cociente Y i z

theorem regularCociente (i : Fin k) : AnalyticAt ℂ (cociente Y i) 0 := by
  apply AnalyticAt.fun_div (Matriz.raizRegular Y)
  · exact analyticAt_const.fun_sub ((analyticAt_id.fun_pow 2).fun_mul analyticAt_const)
  · simp

theorem regularAuxiliar (i : Fin k) : AnalyticAt ℂ (auxiliar Y i) 0 :=
  analyticAt_id.fun_mul (regularCociente Y i)

theorem ejeLog (i : Fin k) :
    ∀ᶠ z : ℂ in 𝓝 0, 1 - z^2 * (modo Y i : ℂ) ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun z : ℂ => 1 - z^2 * (modo Y i : ℂ)) 0 :=
    continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)
  exact h.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp))

theorem derivadaRaiz :
    deriv (raiz Y) =ᶠ[𝓝 0] fun z => ∑ i, (modo Y i : ℂ) * auxiliar Y i z := by
  filter_upwards [eventually_all.mpr (ejeLog Y)] with z hz
  have h (i : Fin k) : HasDerivAt (fun t : ℂ => Complex.log (1 - t^2 * (modo Y i:ℂ)))
      ((-2*z*(modo Y i:ℂ))/(1-z^2*(modo Y i:ℂ))) z := by
    have h₁ : HasDerivAt (fun t : ℂ => 1 - t^2 * (modo Y i:ℂ)) (-2*z*(modo Y i:ℂ)) z := by
      convert ((((hasDerivAt_id' z).pow 2).mul_const (modo Y i:ℂ)).const_sub 1) using 1
      norm_num
    exact h₁.clog (hz i)
  have hd := (((HasDerivAt.sum (u:=univ) (fun i _ => h i)).neg).div_const 2).cexp
  have hx : deriv (raiz Y) z = raiz Y z *
      ((-(∑ i, (-2*z*(modo Y i:ℂ))/(1-z^2*(modo Y i:ℂ)))) / 2) := hd.deriv
  rw [hx,← sum_neg_distrib,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold auxiliar cociente
  ring

theorem actualiza (m : ℕ) : vacua Y (m+1) =
    (∑ i, (modo Y i : ℂ) * lee m (auxiliar Y i)) / ((m:ℂ)+1) := by
  apply (eq_div_iff (by exact_mod_cast (show m+1 ≠ 0 by omega) : (m:ℂ)+1 ≠ 0)).mpr
  rw [mul_comm,vacua,← leeDeriv (Matriz.raizRegular Y),Canonico.lectura (derivadaRaiz Y)]
  rw [Lectura.leeSuma]
  · exact sum_congr rfl (fun i _ => leeConst _ _ _)
  · exact fun _ _ => analyticAt_const.fun_mul (regularAuxiliar Y _)

theorem cocientePaso (i : Fin k) (m : ℕ) :
    lee (m+1) (cociente Y i) = vacua Y (m+1) + (modo Y i : ℂ) * lee m (auxiliar Y i) := by
  have h : cociente Y i =ᶠ[𝓝 0] fun z =>
      raiz Y z + z * ((modo Y i:ℂ) * auxiliar Y i z) := by
    filter_upwards [ejeLog Y i] with z hz
    have hn := (Complex.mem_slitPlane_iff_arg.mp hz).2
    unfold auxiliar cociente
    field_simp
    ring
  have ha : AnalyticAt ℂ (fun z => (modo Y i:ℂ) * auxiliar Y i z) 0 :=
    analyticAt_const.fun_mul (regularAuxiliar Y i)
  have hb : AnalyticAt ℂ (fun z => z * ((modo Y i:ℂ) * auxiliar Y i z)) 0 :=
    analyticAt_id.fun_mul ha
  rw [Canonico.lectura h,leeMas _ (Matriz.raizRegular Y) hb,desplaza m ha,leeConst,vacua]

/-- Estado algebraico del determinante. La primera componente da el
coeficiente buscado y las dos siguientes guardan las fracciones por modo. -/
abbrev Estado (k : ℕ) := ℂ × (Fin k → ℂ) × (Fin k → ℂ)

def avanza (m : ℕ) (r : Estado k) : Estado k :=
  let v := (∑ i, (modo Y i : ℂ) * r.2.2 i) / ((m:ℂ)+1)
  (v,fun i => v + (modo Y i : ℂ) * r.2.2 i,r.2.1)

def tabla : ℕ → Estado k
  | 0 => (1, fun _ => 1, fun _ => 0)
  | m+1 => avanza Y m (tabla m)

theorem tablaCorrecta (m : ℕ) :
    tabla Y m = (vacua Y m,fun i => lee m (cociente Y i),fun i => lee m (auxiliar Y i)) := by
  induction m with
  | zero => simp [tabla,vacua,Lectura.lee,auxiliar,cociente,raizInicio]
  | succ m ih =>
    rw [tabla,ih,avanza]
    dsimp only
    refine Prod.ext (actualiza Y m).symm (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · dsimp only
      rw [cocientePaso,actualiza]
    · exact (desplaza m (regularCociente Y i)).symm

def escalar (m : ℕ) := (tabla Y m).1

theorem identidad : vacua Y = escalar Y := by
  funext m
  rw [escalar,tablaCorrecta]

theorem algebraico (j : ℕ) : Matriz.precio Y j = finito Y (escalar Y) j := by
  rw [precioFinito,identidad]

/-- En ambos miembros intervienen sólo datos de la matriz, sus modos
y operaciones finitas. Los grados pueden ser mayores que la dimensión. -/
def Algebraica : Prop :=
  ∀ k : ℕ, ∀ Y : Fin k → Fin k → ℝ, (∀ i, ∑ j, Y i j = 1) →
    (∀ j, ∑ i, Y i j = 1) → ∀ j, 4 ≤ j → finito Y (escalar Y) j = desnudo Y j

theorem transferencia : Matriz.DesdeCuatro ↔ Algebraica := by
  simp only [equivalencia,Vestido,Algebraica,algebraico]

end Trabajo
end
end ReinasTransferencias.Wick
