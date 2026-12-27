import ReinasNexos.Doble

/-! Tres componentes conexas. La fibra del coeficiente tiene cinco
particiones legales. Cada una se cuenta como un conjunto de bloques. -/
namespace ReinasTerna.Triple
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion ReinasNexos
open ReinasNexos.Factores
open Oblicuas (legal vale)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2000

section Abstracta
variable {κ : Type} {U V W A : Finset κ} {T : Finset (Finset κ)}
    {D : κ → κ → Prop} {v f : Finset κ → ℝ}

/-- Cada bloque de una cobertura legal es exactamente la unión de las
componentes que contiene. Las igualdades entre sus tres bloques testigo
determinan todas las posibilidades. -/
theorem particion (hr : Reflexive D)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hnw : W.Nonempty)
    (hcu : Bosque.conexa D U) (hcv : Bosque.conexa D V) (hcw : Bosque.conexa D W)
    (ht : T ⊆ lista A) (he : unionDe T = U ∪ V ∪ W) (hl : vale (choque D) T) :
    T = {U ∪ V ∪ W} ∨ T = {U ∪ V,W} ∨ T = {U ∪ W,V} ∨ T = {V ∪ W,U} ∨ T = {U,V,W} := by
  have hs := cubre.mp (show unionDe T ⊆ U ∪ V ∪ W from he.le)
  obtain ⟨X,hX,hux⟩ := Doble.entera (U:=U) (T:=T)
    (by rw [he]; exact subset_union_left.trans subset_union_left) hnu hcu hl
  obtain ⟨Y,hY,hvy⟩ := Doble.entera (U:=V) (T:=T)
    (by rw [he]; exact subset_union_right.trans subset_union_left) hnv hcv hl
  obtain ⟨Z,hZ,hwz⟩ := Doble.entera (U:=W) (T:=T)
    (by rw [he]; exact subset_union_right) hnw hcw hl
  have unico {B C : Finset κ} {i : κ} (hb : B ∈ T) (hc : C ∈ T)
      (hi : i ∈ B) (hj : i ∈ C) : B = C :=
    Classical.byContradiction fun ne => hl B hb C hc ne ⟨i,hi,i,hj,hr i⟩
  have bloque (B) (hb : B ∈ T) (i : κ) :
      i ∈ B ↔ (i ∈ U ∧ B = X) ∨ (i ∈ V ∧ B = Y) ∨ (i ∈ W ∧ B = Z) := by
    constructor
    · intro hi
      rcases mem_union.mp (hs B hb hi) with huv | hw
      · rcases mem_union.mp huv with hu | hv
        · exact Or.inl ⟨hu,unico hb hX hi (hux hu)⟩
        · exact Or.inr (Or.inl ⟨hv,unico hb hY hi (hvy hv)⟩)
      exact Or.inr (Or.inr ⟨hw,unico hb hZ hi (hwz hw)⟩)
    rintro (⟨hu,rfl⟩ | ⟨hv,rfl⟩ | ⟨hw,rfl⟩)
    · exact hux hu
    · exact hvy hv
    · exact hwz hw
  have eqT : T = {X,Y,Z} := by
    refine Subset.antisymm ?_ (insert_subset hX (insert_subset hY (singleton_subset_iff.mpr hZ)))
    intro B hB
    obtain ⟨i,hi⟩ := (pertenece.mp (ht hB)).1
    rw [mem_insert,mem_insert,mem_singleton]
    rcases (bloque B hB i).mp hi with h | h | h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr h.2)
  by_cases hxy : X = Y
  · subst Y
    by_cases hxz : X = Z
    · subst Z
      have hx : X = U ∪ V ∪ W := by ext i; simp [bloque X hX i,or_assoc]
      exact Or.inl (by simp [eqT,hx])
    have hx : X = U ∪ V := by ext i; simp [bloque X hX i,hxz]
    have hz : Z = W := by ext i; simp [bloque Z hZ i,Ne.symm hxz]
    exact Or.inr (Or.inl (by simp [eqT,hx,hz]))
  by_cases hxz : X = Z
  · subst Z
    have hx : X = U ∪ W := by ext i; simp [bloque X hX i,hxy]
    have hy : Y = V := by ext i; simp [bloque Y hY i,Ne.symm hxy]
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [eqT,hx,hy,insert_eq_of_mem (show U ∪ W ∈ ({V,U ∪ W} : Finset (Finset κ)) by simp),
      Finset.pair_comm V (U ∪ W)]
  by_cases hyz : Y = Z
  · subst Z
    have hx : X = U := by ext i; simp [bloque X hX i,hxy]
    have hy : Y = V ∪ W := by ext i; simp [bloque Y hY i,Ne.symm hxy]
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    rw [eqT,hx,hy,Finset.pair_eq_singleton,Finset.pair_comm U (V ∪ W)]
  have hx : X = U := by ext i; simp [bloque X hX i,hxy,hxz]
  have hy : Y = V := by ext i; simp [bloque Y hY i,Ne.symm hxy,hyz]
  have hz : Z = W := by ext i; simp [bloque Z hZ i,Ne.symm hxz,Ne.symm hyz]
  exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [eqT,hx,hy,hz]))))

theorem junta (hu : ¬ choque D U W) (hv : ¬ choque D V W) : ¬ choque D (U ∪ V) W := by
  rintro ⟨i,hi,j,hj,h⟩
  exact (mem_union.mp hi).elim (fun h' => hu ⟨i,h',j,hj,h⟩) (fun h' => hv ⟨i,h',j,hj,h⟩)

theorem distinto (hr : Reflexive D) (hx : ¬ choque D U V) (hn : V.Nonempty) (h : V ⊆ W) :
    U ≠ W := by
  obtain ⟨i,hi⟩ := hn
  rintro rfl
  exact hx ⟨i,h hi,i,hi,hr i⟩

theorem anade (hs : Symmetric D) (hx : ∀ V ∈ T, ¬ choque D U V) :
    legal (choque D) (insert U T) = legal (choque D) T := by
  have he : vale (choque D) (insert U T) ↔ vale (choque D) T := by
    constructor
    · exact fun h B hb C hc => h B (mem_insert_of_mem hb) C (mem_insert_of_mem hc)
    intro h B hb C hc hbc
    rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
    · exact (hbc rfl).elim
    · exact hx C hc'
    · exact fun hh => hx B hb' (Factores.simetria hs hh)
    · exact h B hb' C hc' hbc
  simp [legal,he]

theorem pesoDos (hs : Symmetric D) (hr : Reflexive D)
    (hn : V.Nonempty) (hx : ¬ choque D U V) (v : Finset κ → ℝ) :
    prodPeso D v {U,V} = v U * v V := by
  have he : ∀ B ∈ ({V} : Finset (Finset κ)), ¬ choque D U B := by simpa using hx
  rw [prodPeso,anade hs he,Oblicuas.sola,one_mul,prod_pair (distinto hr hx hn (Subset.refl _))]

theorem pesoTres (hs : Symmetric D) (hr : Reflexive D)
    (hnv : V.Nonempty) (hnw : W.Nonempty)
    (huv : ¬ choque D U V) (huw : ¬ choque D U W) (hvw : ¬ choque D V W)
    (v : Finset κ → ℝ) : prodPeso D v {U,V,W} = v U * (v V * v W) := by
  have he : ∀ B ∈ ({V,W} : Finset (Finset κ)), ¬ choque D U B := by
    simp [forall_mem_insert,huv,huw]
  have hn : U ∉ ({V,W} : Finset (Finset κ)) := by
    simp [distinto hr huv hnv (Subset.refl _),distinto hr huw hnw (Subset.refl _)]
  rw [prodPeso,anade hs he,prod_insert hn,mul_left_comm _ (v U)]
  exact congrArg (v U * ·) (pesoDos hs hr hnw hvw v)

/-- La pertenencia de un bloque distingue las particiones necesarias
para desarrollar la suma sin repeticiones. -/
theorem separa {B : Finset κ} {X Y : Finset (Finset κ)} (hx : B ∉ X) (hy : B ∈ Y) :
    X ≠ Y := by
  rintro rfl
  exact hx hy

theorem sumaCinco (hr : Reflexive D)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hnw : W.Nonempty)
    (huv : ¬ choque D U V) (huw : ¬ choque D U W) (hvw : ¬ choque D V W)
    (hvu : ¬ choque D V U) (hwu : ¬ choque D W U)
    (F : Finset (Finset κ) → ℝ) :
    ∑ T ∈ ({ {U ∪ V ∪ W}, {U ∪ V,W}, {U ∪ W,V}, {V ∪ W,U}, {U,V,W} } :
      Finset (Finset (Finset κ))), F T =
      F {U ∪ V ∪ W} + (F {U ∪ V,W} + (F {U ∪ W,V} + (F {V ∪ W,U} + F {U,V,W}))) := by
  have hu : U ∉ ({U ∪ V ∪ W} : Finset (Finset κ)) := by
    rw [mem_singleton]
    exact distinto hr huw hnw subset_union_right
  have hv : V ∉ ({U ∪ V ∪ W} : Finset (Finset κ)) := by
    rw [mem_singleton]
    exact distinto hr hvw hnw subset_union_right
  have hw : W ∉ ({U ∪ V ∪ W} : Finset (Finset κ)) := by
    rw [mem_singleton]
    exact distinto hr hwu hnu (subset_union_left.trans subset_union_left)
  have huv' : U ∉ ({U ∪ V,W} : Finset (Finset κ)) := by
    simp [distinto hr huv hnv (show V ⊆ U ∪ V from subset_union_right),
      distinto hr huw hnw (Subset.refl _)]
  have hvu' : V ∉ ({U ∪ V,W} : Finset (Finset κ)) := by
    simp [distinto hr hvu hnu (show U ⊆ U ∪ V from subset_union_left),
      distinto hr hvw hnw (Subset.refl _)]
  have huw' : U ∉ ({U ∪ W,V} : Finset (Finset κ)) := by
    simp [distinto hr huw hnw (show W ⊆ U ∪ W from subset_union_right),
      distinto hr huv hnv (Subset.refl _)]
  have hvw' : V ∉ ({V ∪ W,U} : Finset (Finset κ)) := by
    simp [distinto hr hvw hnw (show W ⊆ V ∪ W from subset_union_right),
      distinto hr hvu hnu (Subset.refl _)]
  have n₁ : ({U ∪ V ∪ W} : Finset (Finset κ)) ∉
      ({{U ∪ V,W},{U ∪ W,V},{V ∪ W,U},{U,V,W}} : Finset (Finset (Finset κ))) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨separa hw (by simp),separa hv (by simp),separa hu (by simp),separa hu (by simp)⟩
  have n₂ : ({U ∪ V,W} : Finset (Finset κ)) ∉
      ({{U ∪ W,V},{V ∪ W,U},{U,V,W}} : Finset (Finset (Finset κ))) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨separa hvu' (by simp),separa huv' (by simp),separa huv' (by simp)⟩
  have n₃ : ({U ∪ W,V} : Finset (Finset κ)) ∉
      ({{V ∪ W,U},{U,V,W}} : Finset (Finset (Finset κ))) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨separa huw' (by simp),separa huw' (by simp)⟩
  have n₄ : ({V ∪ W,U} : Finset (Finset κ)) ∉
      ({{U,V,W}} : Finset (Finset (Finset κ))) := by
    rw [mem_singleton]
    exact separa hvw' (by simp)
  rw [sum_insert n₁,sum_insert n₂,sum_insert n₃,sum_insert n₄,sum_singleton]

/-- En la fibra de tres componentes no hay otros pesos no nulos. -/
theorem momento (hs : Symmetric D) (hr : Reflexive D)
    (hf : ∀ S ⊆ A, valor D v (lista A) S = f S)
    (hu : U ⊆ A) (hv : V ⊆ A) (hw : W ⊆ A)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hnw : W.Nonempty)
    (hcu : Bosque.conexa D U) (hcv : Bosque.conexa D V) (hcw : Bosque.conexa D W)
    (huv : ¬ choque D U V) (huw : ¬ choque D U W) (hvw : ¬ choque D V W) :
    diferenciaActiva f (U ∪ V ∪ W) = v (U ∪ V ∪ W) +
      (v (U ∪ V) * v W + (v (U ∪ W) * v V + (v (V ∪ W) * v U + v U * (v V * v W)))) := by
  have hvu : ¬ choque D V U := fun h => huv (Factores.simetria hs h)
  have hwu : ¬ choque D W U := fun h => huw (Factores.simetria hs h)
  have hwv : ¬ choque D W V := fun h => hvw (Factores.simetria hs h)
  have h : diferenciaActiva f (U ∪ V ∪ W) =
      diferenciaActiva (valor D v (lista A)) (U ∪ V ∪ W) := by
    refine sum_congr rfl fun S hS => ?_
    rw [hf S ((mem_powerset.mp hS).trans (union_subset (union_subset hu hv) hw))]
  let G : Finset (Finset (Finset κ)) :=
    {{U ∪ V ∪ W},{U ∪ V,W},{U ∪ W,V},{V ∪ W,U},{U,V,W}}
  have hG : G ⊆ (lista A).powerset := by
    intro T hT
    apply mem_powerset.mpr
    have mu := pertenece.mpr (show U.Nonempty ∧ U ⊆ A from ⟨hnu,hu⟩)
    have mv := pertenece.mpr (show V.Nonempty ∧ V ⊆ A from ⟨hnv,hv⟩)
    have mw := pertenece.mpr (show W.Nonempty ∧ W ⊆ A from ⟨hnw,hw⟩)
    simp only [G,mem_insert,mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact singleton_subset_iff.mpr (pertenece.mpr
        ⟨hnw.mono subset_union_right,union_subset (union_subset hu hv) hw⟩)
    · exact insert_subset (pertenece.mpr ⟨hnu.mono subset_union_left,union_subset hu hv⟩)
        (singleton_subset_iff.mpr mw)
    · exact insert_subset (pertenece.mpr ⟨hnu.mono subset_union_left,union_subset hu hw⟩)
        (singleton_subset_iff.mpr mv)
    · exact insert_subset (pertenece.mpr ⟨hnv.mono subset_union_left,union_subset hv hw⟩)
        (singleton_subset_iff.mpr mu)
    · exact insert_subset mu (insert_subset mv (singleton_subset_iff.mpr mw))
  let F := fun T : Finset (Finset κ) => if unionDe T = U ∪ V ∪ W then prodPeso D v T else 0
  have fueraG (T) (ht : T ∈ (lista A).powerset) (ht' : T ∉ G) : F T = 0 := by
    by_cases he : unionDe T = U ∪ V ∪ W
    · have hh : ¬ vale (choque D) T := by
        intro hl
        apply ht'
        simp only [G,mem_insert,mem_singleton]
        exact particion hr hnu hnv hnw hcu hcv hcw (mem_powerset.mp ht) he hl
      simp [F,prodPeso,legal,hh]
    exact if_neg he
  rw [h,coef]
  change ∑ T ∈ (lista A).powerset, F T = _
  rw [← sum_subset hG fueraG]
  unfold G
  rw [sumaCinco hr hnu hnv hnw huv huw hvw hvu hwu F]
  have h₁ : F {U ∪ V ∪ W} = v (U ∪ V ∪ W) := by simp [F,unionDe,prodPeso,Oblicuas.sola]
  have h₂ : F {U ∪ V,W} = v (U ∪ V) * v W := by
    have he : unionDe {U ∪ V,W} = U ∪ V ∪ W := by simp [unionDe]
    unfold F
    rw [if_pos he,pesoDos hs hr hnw (junta huw hvw) v]
  have h₃ : F {U ∪ W,V} = v (U ∪ W) * v V := by
    have he : unionDe {U ∪ W,V} = U ∪ V ∪ W := by
      simp [unionDe,union_assoc,union_comm,union_left_comm]
    unfold F
    rw [if_pos he,pesoDos hs hr hnv (junta huv hwv) v]
  have h₄ : F {V ∪ W,U} = v (V ∪ W) * v U := by
    have he : unionDe {V ∪ W,U} = U ∪ V ∪ W := by
      simp [unionDe,union_assoc,union_comm,union_left_comm]
    unfold F
    rw [if_pos he,pesoDos hs hr hnu (junta hvu hwu) v]
  have h₅ : F {U,V,W} = v U * (v V * v W) := by
    have he : unionDe {U,V,W} = U ∪ V ∪ W := by simp [unionDe,union_assoc]
    unfold F
    rw [if_pos he,pesoTres hs hr hnv hnw huv huw hvw v]
  rw [h₁,h₂,h₃,h₄,h₅]

/-- Sustitución de las tres inversiones de dos bloques. La partición
discreta se resta una vez y vuelve a entrar tres veces. -/
theorem actividad (hs : Symmetric D) (hr : Reflexive D)
    (hf : ∀ S ⊆ A, valor D v (lista A) S = f S)
    (hu : U ⊆ A) (hv : V ⊆ A) (hw : W ⊆ A)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hnw : W.Nonempty)
    (hcu : Bosque.conexa D U) (hcv : Bosque.conexa D V) (hcw : Bosque.conexa D W)
    (huv : ¬ choque D U V) (huw : ¬ choque D U W) (hvw : ¬ choque D V W) :
    v (U ∪ V ∪ W) = diferenciaActiva f (U ∪ V ∪ W) -
      diferenciaActiva f (U ∪ V) * diferenciaActiva f W -
      diferenciaActiva f (U ∪ W) * diferenciaActiva f V -
      diferenciaActiva f (V ∪ W) * diferenciaActiva f U +
      2 * diferenciaActiva f U * diferenciaActiva f V * diferenciaActiva f W := by
  rw [momento hs hr hf hu hv hw hnu hnv hnw hcu hcv hcw huv huw hvw,
    Doble.actividad hs hr hf hu hv hnu hnv hcu hcv huv,
    Doble.actividad hs hr hf hu hw hnu hnw hcu hcw huw,
    Doble.actividad hs hr hf hv hw hnv hnw hcv hcw hvw,
    Factores.conexa hf hu hnu hcu,Factores.conexa hf hv hnv hcv,Factores.conexa hf hw hnw hcw]
  ring

variable {R : κ → κ → Prop} {P : Finset κ → ℝ}

theorem cumulante (hs : Symmetric D) (hsr : Symmetric R) (hr : Reflexive R)
    (hd : ∀ i j, D i j → R i j)
    (hf : ∀ S ⊆ A, valor R v (lista A) S = f S)
    (hp : ∀ S, diferenciaActiva f S = diferenciaActiva (legal D) S * P S)
    (hu : U ⊆ A) (hv : V ⊆ A) (hw : W ⊆ A)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hnw : W.Nonempty)
    (hcu : Bosque.conexa R U) (hcv : Bosque.conexa R V) (hcw : Bosque.conexa R W)
    (huv : ¬ choque R U V) (huw : ¬ choque R U W) (hvw : ¬ choque R V W) :
    v (U ∪ V ∪ W) = diferenciaActiva (legal D) U * diferenciaActiva (legal D) V *
      diferenciaActiva (legal D) W *
        (P (U ∪ V ∪ W) - P (U ∪ V) * P W - P (U ∪ W) * P V - P (V ∪ W) * P U +
          2 * P U * P V * P W) := by
  have sep {X Y : Finset κ} (hx : ¬ choque R X Y) :
      diferenciaActiva (legal D) (X ∪ Y) =
        diferenciaActiva (legal D) X * diferenciaActiva (legal D) Y := by
    refine Doble.separaLegal hs (Doble.separados hr hx) ?_
    rintro ⟨i,hi,j,hj,h⟩
    exact hx ⟨i,hi,j,hj,hd i j h⟩
  rw [actividad hsr hr hf hu hv hw hnu hnv hnw hcu hcv hcw huv huw hvw]
  simp only [hp,sep (junta huw hvw),sep huv,sep huw,sep hvw]
  ring

end Abstracta

section Fisica
open Local (Sitio Cotas)
open Vecinos (incompatible)
variable {s : ℕ} {C K α : ℝ} {A U V W : Finset (Sitio s)}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P v : Finset (Sitio s) → ℝ}

/-- Para tres componentes físicas separadas, la inversión es el producto
de los coeficientes oblicuos por el cumulante de sus prescripciones.
Esta identidad también vale cuando alguna masa se anula. -/
theorem fisica (h : Cotas A D M P C K α) (hs : Symmetric D)
    (hf : ∀ S ⊆ A, valor (incompatible D) v (lista A) S = activaMenor M (legal D) S)
    (hu : U ⊆ A) (hv : V ⊆ A) (hw : W ⊆ A)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hnw : W.Nonempty)
    (hcu : Bosque.conexa (incompatible D) U) (hcv : Bosque.conexa (incompatible D) V)
    (hcw : Bosque.conexa (incompatible D) W)
    (huv : ¬ choque (incompatible D) U V) (huw : ¬ choque (incompatible D) U W)
    (hvw : ¬ choque (incompatible D) V W) :
    v (U ∪ V ∪ W) = diferenciaActiva (legal D) U * diferenciaActiva (legal D) V *
      diferenciaActiva (legal D) W *
        (P (U ∪ V ∪ W) - P (U ∪ V) * P W - P (U ∪ W) * P V - P (V ∪ W) * P U +
          2 * P U * P V * P W) := by
  have hd (a b : Sitio s) (hab : D a b) : incompatible D a b := Or.inr (Or.inr hab)
  have hh := cumulante hs (Vecinos.simetria hs) (fun _ => Or.inl rfl) hd hf
    (h.activacion _ (Oblicuas.vacio D)).2 hu hv hw hnu hnv hnw hcu hcv hcw huv huw hvw
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at hh
  exact hh

end Fisica
end
end ReinasTerna.Triple
