import ReinasNexos.Factores

/-! Dos componentes sin contactos mutuos. El término que queda tras
restar las actividades separadas es la covarianza de prescripciones
multiplicada por los dos coeficientes de legalidad. -/
namespace ReinasNexos.Doble
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open ReinasRamas.Perdidas (diferenciaInserta)
open Factores
open Oblicuas (legal vale)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1900

section
variable {κ : Type} {U V A : Finset κ} {T : Finset (Finset κ)}
    {D : κ → κ → Prop} {v f : Finset κ → ℝ}

/-- Una pieza conexa cubierta por grupos compatibles no se puede
repartir entre varios grupos. -/
theorem entera (hu : U ⊆ unionDe T) (hn : U.Nonempty) (hc : Bosque.conexa D U)
    (ht : vale (choque D) T) : ∃ X ∈ T, U ⊆ X := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp (hu hi)
  refine ⟨X,hX,?_⟩
  by_contra he
  have hne : U ∩ X ≠ U := by
    intro e
    apply he
    intro x h
    exact (mem_inter.mp (show x ∈ U ∩ X by rw [e]; exact h)).2
  obtain ⟨a,ha,b,hb,hd⟩ := hc (U ∩ X) inter_subset_left ⟨i,mem_inter.mpr ⟨hi,hx⟩⟩ hne
  obtain ⟨ha',hno⟩ := mem_sdiff.mp ha
  obtain ⟨Y,hY,hy⟩ := mem_biUnion.mp (hu ha')
  have hyx : Y ≠ X := by
    intro e
    subst Y
    exact hno (mem_inter.mpr ⟨ha',hy⟩)
  exact ht Y hY X hX hyx ⟨a,hy,b,(mem_inter.mp hb).2,hd⟩

theorem particion (hr : Reflexive D) (hnu : U.Nonempty) (hnv : V.Nonempty)
    (hcu : Bosque.conexa D U) (hcv : Bosque.conexa D V)
    (ht : T ⊆ lista A) (he : unionDe T = U ∪ V) (hl : vale (choque D) T) :
    T = {U ∪ V} ∨ T = {U,V} := by
  have hs := cubre.mp (show unionDe T ⊆ U ∪ V from he.le)
  obtain ⟨X,hX,hux⟩ := entera (U:=U) (T:=T) (by rw [he]; exact subset_union_left) hnu hcu hl
  obtain ⟨Y,hY,hvy⟩ := entera (U:=V) (T:=T) (by rw [he]; exact subset_union_right) hnv hcv hl
  have eq : T = {X,Y} := by
    refine Subset.antisymm ?_ (insert_subset hX (singleton_subset_iff.mpr hY))
    intro Z hZ
    obtain ⟨z,hz⟩ := (pertenece.mp (ht hZ)).1
    rw [mem_insert,mem_singleton]
    rcases mem_union.mp (hs Z hZ hz) with hu | hv
    · exact Or.inl (Classical.byContradiction fun ne => hl Z hZ X hX ne ⟨z,hz,z,hux hu,hr z⟩)
    · exact Or.inr (Classical.byContradiction fun ne => hl Z hZ Y hY ne ⟨z,hz,z,hvy hv,hr z⟩)
  by_cases hn : X = Y
  · subst Y
    have hX' : X = U ∪ V := Subset.antisymm (hs X hX) (union_subset hux hvy)
    exact Or.inl (by rw [eq,hX',insert_eq_of_mem (mem_singleton_self _)])
  have hxu : X ⊆ U := by
    intro x hx
    rcases mem_union.mp (hs X hX hx) with h | h
    · exact h
    · exact (hl X hX Y hY hn ⟨x,hx,x,hvy h,hr x⟩).elim
  have hyv : Y ⊆ V := by
    intro y hy
    rcases mem_union.mp (hs Y hY hy) with h | h
    · exact (hl X hX Y hY hn ⟨y,hux h,y,hy,hr y⟩).elim
    · exact h
  exact Or.inr (by rw [eq,Subset.antisymm hxu hux,Subset.antisymm hyv hvy])

theorem separados (hr : Reflexive D) (hx : ¬ choque D U V) : Disjoint U V :=
  Finset.disjoint_left.mpr fun i hi hj => hx ⟨i,hi,i,hj,hr i⟩

/-- Inversión exacta en el soporte de dos componentes conexas sin
aristas entre ellas. La reflexividad ya impide su intersección. -/
theorem actividad (hs : Symmetric D) (hr : Reflexive D)
    (hf : ∀ S ⊆ A, valor D v (lista A) S = f S) (hu : U ⊆ A) (hv : V ⊆ A)
    (hnu : U.Nonempty) (hnv : V.Nonempty) (hcu : Bosque.conexa D U)
    (hcv : Bosque.conexa D V) (hx : ¬ choque D U V) :
    v (U ∪ V) = diferenciaActiva f (U ∪ V) - diferenciaActiva f U * diferenciaActiva f V := by
  have h : diferenciaActiva f (U ∪ V) = diferenciaActiva (valor D v (lista A)) (U ∪ V) := by
    refine sum_congr rfl fun S hS => ?_
    rw [hf S ((mem_powerset.mp hS).trans (union_subset hu hv))]
  have hne : U ≠ V := by
    obtain ⟨i,hi⟩ := hnu
    exact fun e => hx ⟨i,hi,i,e ▸ hi,hr i⟩
  have h₁ : {U ∪ V} ∈ (lista A).powerset :=
    mem_powerset.mpr (singleton_subset_iff.mpr
      (pertenece.mpr ⟨hnu.mono subset_union_left,union_subset hu hv⟩))
  have h₂ : {U,V} ∈ (lista A).powerset :=
    mem_powerset.mpr (insert_subset (pertenece.mpr ⟨hnu,hu⟩)
      (singleton_subset_iff.mpr (pertenece.mpr ⟨hnv,hv⟩)))
  have h₃ : ({U,V} : Finset (Finset κ)) ≠ {U ∪ V} := by
    intro e
    have he := congrArg Finset.card e
    rw [card_insert_of_not_mem (by simpa using hne),card_singleton,card_singleton] at he
    omega
  have h₄ : legal (choque D) {U,V} = 1 := by
    unfold legal
    apply if_pos
    intro B hB C hC hbc
    rcases mem_insert.mp hB with rfl | hb <;> rcases mem_insert.mp hC with rfl | hc
    · exact (hbc rfl).elim
    · rwa [mem_singleton.mp hc]
    · rw [mem_singleton.mp hb]
      exact fun he => hx (Factores.simetria hs he)
    · exact (hbc ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm)).elim
  rw [← Factores.conexa hf hu hnu hcu,← Factores.conexa hf hv hnv hcv,h,coef,
    ← add_sum_erase _ _ h₁,sum_eq_single_of_mem {U,V} (mem_erase.mpr ⟨h₃,h₂⟩)]
  · simp [unionDe,prodPeso,Oblicuas.sola,h₄,hne,prod_pair (f:=v) hne]
  intro T hT htv
  obtain ⟨htu,ht⟩ := mem_erase.mp hT
  by_cases he : unionDe T = U ∪ V
  · have hh : ¬ vale (choque D) T := fun hl =>
      (particion hr hnu hnv hcu hcv (mem_powerset.mp ht) he hl).elim htu htv
    simp [prodPeso,legal,hh]
  exact if_neg he

/-- La diferencia mixta de dos factores sobre soportes disjuntos
se separa sin alterar las caras propias de ninguno. -/
theorem distribuye {g h : Finset κ → ℝ} (hd : Disjoint U V)
    (hf : ∀ X ⊆ U, ∀ Y ⊆ V, f (X ∪ Y) = g X * h Y) :
    diferenciaActiva f (U ∪ V) = diferenciaActiva g U * diferenciaActiva h V := by
  induction U using Finset.induction_on generalizing f g with
  | empty =>
    rw [empty_union,show diferenciaActiva g ∅ = g ∅ by simp [diferenciaActiva],
      diferenciaActiva,diferenciaActiva,mul_sum]
    refine sum_congr rfl fun Y hY => ?_
    have he := hf ∅ (empty_subset _) Y (mem_powerset.mp hY)
    rw [empty_union] at he
    rw [he]
    ring
  | @insert i S hi ih =>
    have hi' : i ∉ S ∪ V := fun h => (mem_union.mp h).elim hi
      (Finset.disjoint_left.mp hd (mem_insert_self _ _))
    rw [insert_union,diferenciaInserta hi',diferenciaInserta hi]
    refine ih (f:=fun Z => f (insert i Z) - f Z) (g:=fun Z => g (insert i Z) - g Z)
      (Finset.disjoint_of_subset_left (subset_insert _ _) hd) ?_
    intro X hX Y hY
    have he := hf (insert i X) (insert_subset (mem_insert_self _ _)
      (hX.trans (subset_insert _ _))) Y hY
    rw [insert_union] at he
    change f (insert i (X ∪ Y)) - f (X ∪ Y) = (g (insert i X) - g X) * h Y
    rw [he,hf X (hX.trans (subset_insert _ _)) Y hY,sub_mul]

theorem indicadores (hs : Symmetric D) (hx : ¬ choque D U V) :
    legal D (U ∪ V) = legal D U * legal D V := by
  have he : vale D (U ∪ V) ↔ vale D U ∧ vale D V := by
    constructor
    · intro h
      exact ⟨fun i hi j hj => h i (mem_union_left _ hi) j (mem_union_left _ hj),
        fun i hi j hj => h i (mem_union_right _ hi) j (mem_union_right _ hj)⟩
    rintro ⟨hu,hv⟩ i hi j hj hn
    rcases mem_union.mp hi with h₁ | h₁ <;> rcases mem_union.mp hj with h₂ | h₂
    · exact hu i h₁ j h₂ hn
    · exact fun hij => hx ⟨i,h₁,j,h₂,hij⟩
    · exact fun hij => hx ⟨j,h₂,i,h₁,hs hij⟩
    · exact hv i h₁ j h₂ hn
  by_cases hu : vale D U <;> by_cases hv : vale D V <;> simp [legal,he,hu,hv]

theorem separaLegal (hs : Symmetric D) (hd : Disjoint U V) (hx : ¬ choque D U V) :
    diferenciaActiva (legal D) (U ∪ V) =
      diferenciaActiva (legal D) U * diferenciaActiva (legal D) V := by
  refine distribuye hd fun X hX Y hY => indicadores hs ?_
  rintro ⟨i,hi,j,hj,h⟩
  exact hx ⟨i,hX hi,j,hY hj,h⟩

variable {R : κ → κ → Prop} {P : Finset κ → ℝ}

/-- R representa las exclusiones de las piezas y D los ataques del
indicador. La separación es exacta para toda pareja de componentes. -/
theorem covarianza (hs : Symmetric D) (hsr : Symmetric R) (hr : Reflexive R)
    (hd : ∀ i j, D i j → R i j)
    (hf : ∀ S ⊆ A, valor R v (lista A) S = f S)
    (hp : ∀ S, diferenciaActiva f S = diferenciaActiva (legal D) S * P S)
    (hu : U ⊆ A) (hv : V ⊆ A) (hnu : U.Nonempty) (hnv : V.Nonempty)
    (hcu : Bosque.conexa R U) (hcv : Bosque.conexa R V) (hx : ¬ choque R U V) :
    v (U ∪ V) = diferenciaActiva (legal D) U * diferenciaActiva (legal D) V *
      (P (U ∪ V) - P U * P V) := by
  have he : ¬ choque D U V := by
    rintro ⟨i,hi,j,hj,h⟩
    exact hx ⟨i,hi,j,hj,hd i j h⟩
  rw [actividad hsr hr hf hu hv hnu hnv hcu hcv hx,hp,hp,hp,
    separaLegal hs (separados hr hx) he]
  ring

private theorem arista {i j : κ} (hs : Symmetric R) (hij : R i j) :
    Bosque.conexa R {i,j} := by
  intro S hS hne hn
  obtain ⟨a,ha,hna⟩ := not_subset.mp (show ¬ ({i,j} : Finset κ) ⊆ S from
    fun h => hn (Subset.antisymm hS h))
  obtain ⟨b,hb⟩ := hne
  refine ⟨a,mem_sdiff.mpr ⟨ha,hna⟩,b,hb,?_⟩
  have hab : a ≠ b := fun e => hna (e.symm ▸ hb)
  have hb' := hS hb
  simp only [mem_insert,mem_singleton] at ha hb'
  rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
  · contradiction
  · exact hij
  · exact hs hij
  · contradiction

theorem dosPares (hs : Symmetric D) (hsr : Symmetric R) (hr : Reflexive R)
    (hd : ∀ i j, D i j → R i j)
    (hf : ∀ S ⊆ A, valor R v (lista A) S = f S)
    (hp : ∀ S, diferenciaActiva f S = diferenciaActiva (legal D) S * P S)
    {i j k l : κ} (hij : i ≠ j) (hkl : k ≠ l) (hx : D i j) (hy : D k l)
    (hu : ({i,j} : Finset κ) ⊆ A) (hv : ({k,l} : Finset κ) ⊆ A)
    (he : ¬ choque R {i,j} {k,l}) :
    v ({i,j} ∪ {k,l}) = P ({i,j} ∪ {k,l}) - P {i,j} * P {k,l} := by
  rw [covarianza hs hsr hr hd hf hp hu hv (insert_nonempty _ _) (insert_nonempty _ _)
    (arista hsr (hd _ _ hx)) (arista hsr (hd _ _ hy)) he,
    Oblicuas.par D hij hx,Oblicuas.par D hkl hy]
  ring

end

section
open Local (Sitio Cotas)
open Vecinos (incompatible)
variable {s : ℕ} {C K α : ℝ} {A U V : Finset (Sitio s)}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P v : Finset (Sitio s) → ℝ}

/-- Las componentes se toman en las cuatro familias, pero el coeficiente
de legalidad sólo depende de las oblicuas. -/
theorem fisica (h : Cotas A D M P C K α) (hs : Symmetric D)
    (hf : ∀ S ⊆ A, valor (incompatible D) v (lista A) S = activaMenor M (legal D) S)
    (hu : U ⊆ A) (hv : V ⊆ A) (hnu : U.Nonempty) (hnv : V.Nonempty)
    (hcu : Bosque.conexa (incompatible D) U) (hcv : Bosque.conexa (incompatible D) V)
    (hx : ¬ choque (incompatible D) U V) :
    v (U ∪ V) = diferenciaActiva (legal D) U * diferenciaActiva (legal D) V *
      (P (U ∪ V) - P U * P V) := by
  have hd (a b : Sitio s) (hab : D a b) : incompatible D a b := Or.inr (Or.inr hab)
  have hh := covarianza hs (Vecinos.simetria hs) (fun _ => Or.inl rfl) hd hf
    (h.activacion _ (Oblicuas.vacio D)).2 hu hv hnu hnv hcu hcv hx
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at hh
  exact hh

/-- En una máscara física, los dos pares de ataques sin contactos de
fila, columna ni diagonal entre sí pagan la covarianza de prescribirlos. -/
theorem pares (h : Cotas A D M P C K α) (hs : Symmetric D)
    (hf : ∀ S ⊆ A, valor (incompatible D) v (lista A) S = activaMenor M (legal D) S)
    {i j k l : Sitio s} (hij : i ≠ j) (hkl : k ≠ l) (hx : D i j) (hy : D k l)
    (hu : ({i,j} : Finset (Sitio s)) ⊆ A) (hv : ({k,l} : Finset (Sitio s)) ⊆ A)
    (he : ¬ choque (incompatible D) {i,j} {k,l}) :
    v ({i,j} ∪ {k,l}) = P ({i,j} ∪ {k,l}) - P {i,j} * P {k,l} := by
  have hd (a b : Sitio s) (hab : D a b) : incompatible D a b := Or.inr (Or.inr hab)
  have hh := dosPares hs (Vecinos.simetria hs) (fun _ => Or.inl rfl) hd hf
    (h.activacion _ (Oblicuas.vacio D)).2 hij hkl hx hy
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at hh
  exact hh hu hv he

end
end
end ReinasNexos.Doble
