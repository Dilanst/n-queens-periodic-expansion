import ReinasCorrespondencia.Hijas

namespace ReinasCorrespondencia
open Finset ReinasInserta ReinasExtraccion ReinasTrayecto
  ReinasMascara ReinasPaso ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {A U : Atomos} {L : Finset ℕ}

def filas (n : ℕ) (L : Finset ℕ) := (ejeF n L).image Fin.val
def columnas (n : ℕ) (L : Finset ℕ) := (ejeC n L).image (fun i => n+i.val)

/-- El catálogo físico exterior extendido por las torres ficticias. Un par
de ejes entra aunque no haya una reina disponible en su cruce. -/
def catalogo (n : ℕ) (L : Finset ℕ) : Atomos :=
  atomos n L ∪ ((filas n L) ×ˢ (columnas n L)).image
    (fun p => ({p.1,p.2} : Finset ℕ))

theorem enFilas {k : ℕ} : k ∈ filas n L ↔ k ∈ L ∧ k < n := by
  rw [filas,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(mem_filter.mp ha).2,a.isLt⟩
  · rintro ⟨ha,hk⟩
    exact ⟨⟨k,hk⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem enColumnas {k : ℕ} : k ∈ columnas n L ↔ k ∈ L ∧ n ≤ k ∧ k < 2*n := by
  rw [columnas,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(mem_filter.mp ha).2,by omega,by omega⟩
  · rintro ⟨ha,hk,hk'⟩
    let a : Fin n := ⟨k-n,by omega⟩
    have he : n+a.val = k := by dsimp [a]; omega
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact ha⟩,he⟩

theorem separacion (n : ℕ) (L : Finset ℕ) : Disjoint (filas n L) (columnas n L) := by
  apply disjoint_left.mpr
  intro k hk hk'
  exact (not_lt_of_ge (enColumnas.mp hk').2.1) (enFilas.mp hk).2

theorem enCatalogo {e : Finset ℕ} :
    e ∈ catalogo n L ↔ e ∈ atomos n L ∨ parOrigen (filas n L) (columnas n L) e := by
  rw [catalogo,mem_union,mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨⟨a,b⟩,ha,rfl⟩
    exact ⟨a,(mem_product.mp ha).1,b,(mem_product.mp ha).2,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem noVacioCatalogo (n : ℕ) (L : Finset ℕ) :
    ∀ e ∈ catalogo n L, e.Nonempty := by
  intro e he
  rcases enCatalogo.mp he with h|⟨a,_,b,_,rfl⟩
  · rcases (memAtomo.mp h).2 with ⟨i,j,rfl⟩|⟨k,_,_,rfl⟩
    · exact ⟨_,(filasOriginales i j i).mpr rfl⟩
    · exact ⟨_,mem_singleton_self _⟩
  · exact ⟨_,mem_insert_self _ _⟩

theorem cortesCuatro {i j : Fin n} (he : cuatro i j ⊆ L) :
    cuatro i j ∩ filas n L = {i.val} ∧ cuatro i j ∩ columnas n L = {n+j.val} := by
  constructor
  · ext k
    rw [mem_inter,enFilas,mem_singleton]
    constructor
    · intro h
      have h' := h.2.2
      have hh := h.1
      simp only [cuatro,mem_insert,mem_singleton] at hh
      omega
    · rintro rfl
      have h := (filasOriginales i j i).mpr rfl
      exact ⟨h,he h,i.isLt⟩
  · ext k
    rw [mem_inter,enColumnas,mem_singleton]
    constructor
    · intro h
      have h' := h.2.2
      have hh := h.1
      simp only [cuatro,mem_insert,mem_singleton] at hh
      omega
    · rintro rfl
      have h := (colOriginal i j j).mpr rfl
      exact ⟨h,he h,by omega,by omega⟩

theorem ejesCatalogo {e : Finset ℕ} (he : e ∈ catalogo n L) :
    (e ∩ filas n L).card = (e ∩ columnas n L).card ∧ (e ∩ filas n L).card ≤ 1 := by
  rcases enCatalogo.mp he with h|⟨a,ha,b,hb,rfl⟩
  · obtain ⟨hs,h⟩ := memAtomo.mp h
    rcases h with ⟨i,j,rfl⟩|⟨k,hk,_,rfl⟩
    · obtain ⟨hr,hc⟩ := cortesCuatro hs
      simp [hr,hc]
    · have hr : k ∉ filas n L := fun h => by have := (enFilas.mp h).2; omega
      have hc : k ∉ columnas n L := fun h => by have := (enColumnas.mp h).2.2; omega
      simp [singleton_inter_of_not_mem hr,singleton_inter_of_not_mem hc]
  · have hr : b ∉ filas n L := fun h => disjoint_left.mp (separacion n L) h hb
    have hc : a ∉ columnas n L := fun h => disjoint_left.mp (separacion n L) ha h
    rw [insert_inter_of_mem ha,singleton_inter_of_not_mem hr,insert_inter_of_not_mem hc,
      singleton_inter_of_mem hb]
    simp

/-- Incluye las vacantes de las oblicuas sin casillas disponibles.
Los dos índices de relleno ya están retirados en vivas. -/
theorem fondoExterior (ht : t ≤ n) (hz : ParcialLegal π t z) :
    FondoAxial (catalogo n (vivas π t z)) (vivas π t z)
      (filas n (vivas π t z)) (columnas n (vivas π t z)) (n-t) := by
  obtain ⟨hf,hc⟩ := ejesDeVivas ht hz
  refine ⟨fun _ h => (enFilas.mp h).1,fun _ h => (enColumnas.mp h).1,separacion _ _,
    ?_,?_,fun a ha b hb => enCatalogo.mpr (Or.inr ⟨a,ha,b,hb,rfl⟩),
    ?_,fun _ he => ejesCatalogo (mem_filter.mp he).1⟩
  · rw [filas,card_image_of_injective _ Fin.val_injective,hf]
  · have hi : Function.Injective (fun i : Fin n => n+i.val) :=
      fun _ _ h => Fin.ext (Nat.add_left_cancel h)
    rw [columnas,card_image_of_injective _ hi,hc]
  · intro v hv hvf hvc
    have h₁ : n ≤ v := le_of_not_gt (fun h => hvf (enFilas.mpr ⟨hv,h⟩))
    have h₂ : 2*n ≤ v := le_of_not_gt (fun h => hvc (enColumnas.mpr ⟨hv,h₁,h⟩))
    exact enCatalogo.mpr (Or.inl (vacantesDeAtomos hv h₂))

/-- Interpolación afín de ins_equilibrio. Las torres se combinan con
las masas físicas cuando la incidencia coincide. -/
def recorrido (A : Atomos) (R C : Finset ℕ) (s : ℕ) (p : Finset ℕ → ℝ)
    (e : Finset ℕ) (x : ℂ) : ℂ :=
  (1-x) * (precioOrigen R C s e : ℂ) + x * (if e ∈ A then (p e : ℂ) else 0)

theorem origenRecorrido (A U : Atomos) (L R C : Finset ℕ) (s : ℕ) (p : Finset ℕ → ℝ) :
    OrigenPlano U L R C s (recorrido A R C s p) := by
  intro e _
  simp [recorrido]

theorem analiticoRecorrido (A : Atomos) (R C : Finset ℕ) (s : ℕ)
    (p : Finset ℕ → ℝ) (e : Finset ℕ) (x : ℂ) :
    AnalyticAt ℂ (recorrido A R C s p e) x :=
  ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
    (analyticAt_id.mul analyticAt_const)

/-- Al final no queda ninguna contribución de átomos ajenos a A.
Se admite cualquier restricción D, también la de una hija. -/
theorem finalRecorrido (hu : A ⊆ U) (D R C : Finset ℕ) (s : ℕ) (p : Finset ℕ → ℝ) :
    particionMascara U (recorrido A R C s p) D 1 =
      Zfila A D (fun e => (p e : ℂ)) := by
  have hx : familiaFila A D ⊆ familiaFila U D := by
    intro X h
    obtain ⟨hs,hi⟩ := enFamilia.mp h
    refine enFamilia.mpr ⟨?_,hi⟩
    intro e he
    exact mem_filter.mpr ⟨hu (mem_filter.mp (hs he)).1,(mem_filter.mp (hs he)).2⟩
  unfold particionMascara Zfila
  symm
  refine Eq.trans ?_ (sum_subset hx ?_)
  · apply sum_congr rfl
    intro X hX
    apply prod_congr rfl
    intro e he
    have ha := (mem_filter.mp ((enFamilia.mp hX).1 he)).1
    simp [recorrido,ha]
  · intro X hX hn
    obtain ⟨hs,hi⟩ := enFamilia.mp hX
    have he : ¬ X ⊆ A := by
      intro h
      exact hn (enFamilia.mpr ⟨fun _ h' => mem_filter.mpr
        ⟨h h',(mem_filter.mp (hs h')).2⟩,hi⟩)
    obtain ⟨e,he,ha⟩ := not_subset.mp he
    exact prod_eq_zero he (by simp [recorrido,ha])

end
end ReinasCorrespondencia
