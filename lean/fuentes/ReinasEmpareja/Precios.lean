import ReinasRamas

/-! B6. El término de primer grado se cobra sólo en los vecinos de cada
sitio. Las diagonales conservan los nombres del tablero original al pasar
a la matriz de las filas y columnas supervivientes. -/
namespace ReinasEmpareja.Precios
open Finset ReinasRecorte ReinasExtraccion ReinasRamas.Perdidas
open ReinasInserta (diferenciaActiva)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

section
variable {κ : Type}

def lineal (D : κ → κ → Prop) (i : κ) (p : κ → ℝ) (T : Finset κ) : ℝ :=
  ∑ j ∈ T.filter (fun j => D i j), p j

/-- La resta de caras elimina todos los soportes salvo los unitarios. -/
theorem coef (D : κ → κ → Prop) (i : κ) (p : κ → ℝ) (U : Finset κ) :
    diferenciaActiva (lineal D i p) U =
      ∑ j ∈ U.filter (fun j => D i j), if ({j} : Finset κ) = U then p j else 0 := by
  have eval (T : Finset κ) (ht : T ⊆ U) :
      lineal D i p T = ∑ j ∈ U.filter (fun j => D i j),
        if ({j} : Finset κ) ⊆ T then p j else 0 := by
    rw [lineal,← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [mem_filter,singleton_subset_iff]
    exact ⟨fun h => ⟨⟨ht h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ T ∈ U.powerset, ∑ j ∈ U.filter (fun j => D i j),
        (-1:ℝ)^(U.card-T.card) * (if ({j} : Finset κ) ⊆ T then p j else 0) := by
      refine sum_congr rfl fun T ht => ?_
      rw [eval T (mem_powerset.mp ht),mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => diferenciaZeta (W:=U) (T:={j}) (p j)

/-- No hay pérdida al tomar el valor absoluto de los coeficientes
porque dos vecinos distintos tienen soportes unitarios distintos. -/
theorem norma (D : κ → κ → Prop) (i : κ) (p : κ → ℝ) (A : Finset κ) :
    normaSitios A (lineal D i p) = 2 * ∑ j ∈ A.filter (fun j => D i j), |p j| := by
  let f := fun j : κ => ({j} : Finset κ)
  let S := A.filter fun j => D i j
  have hinj : Function.Injective f := by
    intro j k he
    simpa [f] using he
  have hsub : S.image f ⊆ A.powerset := by
    intro U hU
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
    exact mem_powerset.mpr (singleton_subset_iff.mpr (mem_filter.mp hj).1)
  unfold normaSitios
  rw [← sum_subset hsub, sum_image hinj.injOn,mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    have he := (mem_filter.mp hj).2
    rw [coef]
    simp [f,he,filter_singleton]
  · intro U hu hn
    rw [coef]
    have hz : (∑ j ∈ U.filter (fun j => D i j),
        if ({j} : Finset κ) = U then p j else 0) = 0 := by
      refine sum_eq_zero fun j hj => if_neg ?_
      intro he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      exact hn (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_powerset.mp hu h₁,h₂⟩,he⟩)
    rw [hz,abs_zero,mul_zero]

theorem porGrado (D : κ → κ → Prop) (i : κ) (p : κ → ℝ) (A : Finset κ) {c : ℝ}
    (h : ∀ j ∈ A, D i j → |p j| ≤ c) :
    normaSitios A (lineal D i p) ≤ 2 * ((A.filter (fun j => D i j)).card : ℝ) * c := by
  rw [norma,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ ∑ _ ∈ A.filter (fun j => D i j), c :=
      sum_le_sum fun j hj => h j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end

variable {s : ℕ}

theorem pares (M : Fin s → Fin s → ℝ) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (i : Fin s × Fin s) (A : Finset (Fin s × Fin s)) {K : ℝ} (hi : i ∉ A)
    (hp : ∀ T : Finset (Fin s × Fin s), T.card = 2 → |pIncluye M T| ≤ (K/s)^2) :
    normaSitios A (lineal D i (fun j => pIncluye M {i,j})) ≤
      2 * ((A.filter (fun j => D i j)).card : ℝ) * (K/s)^2 := by
  apply porGrado
  intro j hj _
  exact hp {i,j} (card_pair (fun e => hi (e.symm ▸ hj)))

/-- Se escriben ambas igualdades con sumas, sin truncar una resta natural.
R y C son los índices originales, que pueden tener huecos. -/
def atacan (R C : Fin s → ℕ) (i j : Fin s × Fin s) :=
  i ≠ j ∧ (R i.1 + C j.2 = R j.1 + C i.2 ∨ R i.1 + C i.2 = R j.1 + C j.2)

theorem simetria (R C : Fin s → ℕ) : Symmetric (atacan R C) := by
  rintro i j ⟨h,he⟩
  exact ⟨h.symm,he.imp Eq.symm Eq.symm⟩

section Fisica
open ReinasTrayecto (numerados vivas atomos celda cuatroIgual clasifica enum_ex dosEjes Corto tramoD)
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasMascara (cuatro cardCuatro)
open ReinasEnergia (idD idA)
open ReinasExistencia (distancia)

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {α K : ℝ}
    {R C : Fin (n-t) → Fin n} {A : Finset (Fin (n-t) × Fin (n-t))}

def original (R C : Fin s → Fin n) := atacan (fun u => (R u).val) (fun v => (C v).val)

theorem porDistancia (R C : Fin s → Fin n) (i j : Fin s × Fin s) :
    original R C i j ↔ i ≠ j ∧
      distancia (R i.1).val (R j.1).val = distancia (C i.2).val (C j.2).val := by
  simp only [original,atacan,distancia]
  exact and_congr_right fun _ => by omega

/-- La máscara residual de las filas libres usa exactamente las mismas
casillas que el catálogo de cuatro líneas vivas. -/
theorem vivaIff (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (i : ReinasPaso.FilaLibre (ReinasEstabilidad.filasRuta π t))
    (c : ReinasPaso.ColumnaLibre (ReinasEstabilidad.filasRuta π t) z) :
    cuatro i.val c.val ⊆ vivas π t z ↔
      ReinasPaso.mascara (ReinasEstabilidad.filasRuta π t) z i c := by
  have diagonal (u v : Fin n) :
      distancia i.val.val u.val = distancia c.val.val v.val ↔
        (idD i.val c.val).val = (idD u v).val ∨ (idA i.val c.val).val = (idA u v).val := by
    simp only [distancia,idD,idA]
    omega
  constructor
  · intro h j hj he
    have separa (k : ℕ) (hk : k ∈ cuatro i.val c.val) (hk' : k ∈ cuatro j (z j)) :
        False := (mem_sdiff.mp (mem_sdiff.mp (h hk)).1).2 (mem_biUnion.mpr ⟨j,hj,hk'⟩)
    rcases (diagonal j (z j)).mp he with hd | ha
    · exact separa (2*n + (idD i.val c.val).val) (by simp [cuatro]) (by rw [hd]; simp [cuatro])
    · exact separa (4*n + (idA i.val c.val).val) (by simp [cuatro]) (by rw [ha]; simp [cuatro])
  · intro h k hk
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr ?_,?_⟩,ReinasTrayecto.restaCero _ _ hk⟩
    · simp only [cuatro,mem_insert,mem_singleton] at hk
      omega
    intro hc
    obtain ⟨j,hj,hk'⟩ := mem_biUnion.mp hc
    rcases ReinasMascara.tipoComun (mem_inter.mpr ⟨hk,hk'⟩) with
      ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
    · exact (mem_compl.mp i.property) ((Fin.ext he).symm ▸ hj)
    · exact (mem_compl.mp c.property) (mem_image.mpr ⟨j,hj,Fin.ext he.symm⟩)
    · exact h j hj ((diagonal j (z j)).mpr (Or.inl he))
    · exact h j hj ((diagonal j (z j)).mpr (Or.inr he))

/-- Las condiciones de la máscara se aplican a las cuatro líneas reales. -/
def disponible (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (R C : Fin (n-t) → Fin n) (A : Finset (Fin (n-t) × Fin (n-t))) :=
  ∀ i ∈ A, cuatro (R i.1) (C i.2) ⊆ vivas π t z

def mascara (π : OrdenFila n) (t : ℕ) (z : Posicion n) (R C : Fin (n-t) → Fin n) :
    Finset (Fin (n-t) × Fin (n-t)) :=
  univ.filter fun i => cuatro (R i.1) (C i.2) ⊆ vivas π t z

theorem disponibleMascara : disponible π t z R C (mascara π t z R C) :=
  fun _ hi => (mem_filter.mp hi).2

/-- La imagen física del soporte consta de todos los átomos de cuatro líneas. -/
theorem imagen (h : numerados π t z R C) :
    (mascara π t z R C).image (fun i => cuatro (R i.1) (C i.2)) =
      (atomos n (vivas π t z)).filter (fun S => S.card = 4) := by
  ext S
  constructor
  · intro hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨(celda _ _).mpr (mem_filter.mp hi).2,cardCuatro _ _⟩
  · intro hs
    obtain ⟨hS,h4⟩ := mem_filter.mp hs
    obtain ⟨u,hu⟩ := enum_ex hS
    rcases clasifica h u with ⟨a,b,he⟩ | ⟨k,_,he⟩
    · have heq : cuatro (R a) (C b) = S := he.symm.trans hu
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,heq⟩
      exact (celda _ _).mp (heq.symm ▸ hS)
    · rw [← hu,he,card_singleton] at h4
      contradiction

theorem geometria (ht : t ≤ n) (hz : ParcialLegal π t z) :
    ∃ R C, numerados π t z R C ∧ disponible π t z R C (mascara π t z R C) ∧
      Symmetric (original R C) := by
  obtain ⟨r,c,h⟩ := dosEjes ht hz
  exact ⟨r,c,h,disponibleMascara,simetria (fun u => (r u).val) (fun v => (c v).val)⟩

/-- Se inyecta cada vecino en la unión de los dos tramos de la trayectoria.
La comparación usa Corto incluso en subconjuntos del soporte. -/
theorem dosTramos (hc : Corto π t z α) (hr : Function.Injective R)
    (hk : Function.Injective C) (ha : disponible π t z R C A)
    {i : Fin (n-t) × Fin (n-t)} (hi : i ∈ A) :
    ((A.filter (fun j => original R C i j)).card : ℝ) ≤ 2*α*((n-t:ℕ):ℝ) := by
  let d := 2*n + (idD (R i.1) (C i.2)).val
  let a := 4*n + (idA (R i.1) (C i.2)).val
  let f := fun j : Fin (n-t) × Fin (n-t) => cuatro (R j.1) (C j.2)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨hx,hy⟩ := cuatroIgual he
    exact Prod.ext (hr hx) (hk hy)
  have hsub : (A.filter (fun j => original R C i j)).image f ⊆
      tramoD π t z d ∪ tramoD π t z a := by
    intro S hS
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hS
    obtain ⟨hj,_,ho⟩ := mem_filter.mp hj
    have hm : f j ∈ atomos n (vivas π t z) := (celda _ _).mpr (ha j hj)
    have h4 : (f j).card = 4 := cardCuatro _ _
    rcases ho with h | h
    · refine mem_union_left _ (mem_filter.mpr ⟨hm,h4,?_⟩)
      change (R i.1).val + (C j.2).val = (R j.1).val + (C i.2).val at h
      simp only [d,f,cuatro,idD,mem_insert,mem_singleton]
      right
      right
      left
      omega
    · refine mem_union_right _ (mem_filter.mpr ⟨hm,h4,?_⟩)
      change (R i.1).val + (C i.2).val = (R j.1).val + (C j.2).val at h
      simp only [a,f,cuatro,idA,mem_insert,mem_singleton]
      right
      right
      right
      omega
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ hf] at hcard
  have hp : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.1.isLt
  have hd := (div_le_iff₀ hp).mp (hc d (ha i hi (by simp [cuatro,d])) (by unfold d; omega))
  have hu := (div_le_iff₀ hp).mp (hc a (ha i hi (by simp [cuatro,a])) (by unfold a; omega))
  have hreal := (Nat.cast_le (α:=ℝ)).mpr hcard
  rw [Nat.cast_add] at hreal
  exact (hreal.trans (add_le_add hd hu)).trans_eq (by ring)

/-- La pérdida local de primer grado es a lo sumo 4 α K² / s.
La cota de dos sitios es la única entrada sobre las probabilidades. -/
theorem porSitio (hc : Corto π t z α) (hr : Function.Injective R)
    (hk : Function.Injective C) (ha : disponible π t z R C A)
    (M : Fin (n-t) → Fin (n-t) → ℝ)
    (hp : ∀ T : Finset (Fin (n-t) × Fin (n-t)), T.card = 2 →
      |pIncluye M T| ≤ (K/((n-t:ℕ):ℝ))^2)
    (r : (Fin (n-t) × Fin (n-t)) → ℕ) {i : Fin (n-t) × Fin (n-t)} (hi : i ∈ A) :
    normaSitios (anteriores A r i) (lineal (original R C) i (fun j => pIncluye M {i,j})) ≤
      4*α*K^2 / ((n-t:ℕ):ℝ) := by
  have hn : i ∉ anteriores A r i := fun h => lt_irrefl _ (mem_filter.mp h).2
  have hs : (anteriores A r i).filter (fun j => original R C i j) ⊆
      A.filter (fun j => original R C i j) := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  have hd := ((Nat.cast_le (α:=ℝ)).mpr (card_le_card hs)).trans (dosTramos hc hr hk ha hi)
  have hpos : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.1.isLt
  refine (pares M (original R C) i _ hn hp).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem suma (hc : Corto π t z α) (hr : Function.Injective R)
    (hk : Function.Injective C) (ha : disponible π t z R C A)
    (M : Fin (n-t) → Fin (n-t) → ℝ)
    (hp : ∀ T : Finset (Fin (n-t) × Fin (n-t)), T.card = 2 →
      |pIncluye M T| ≤ (K/((n-t:ℕ):ℝ))^2)
    (r : (Fin (n-t) × Fin (n-t)) → ℕ) (hα : 0 ≤ α) :
    (∑ i ∈ A, normaSitios (anteriores A r i)
      (lineal (original R C) i (fun j => pIncluye M {i,j}))) ≤ 4*α*K^2*((n-t:ℕ):ℝ) := by
  have hcard : (A.card:ℝ) ≤ ((n-t:ℕ):ℝ)^2 := by
    have h := card_le_card (subset_univ A)
    rw [card_univ,Fintype.card_prod,Fintype.card_fin] at h
    rw [sq]
    exact_mod_cast h
  refine (sum_le_sum (fun i hi => porSitio hc hr hk ha M hp r hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ 4*α*K^2 / ((n-t:ℕ):ℝ))).trans_eq ?_
  by_cases h : n-t = 0
  · simp [h]
  have hpos : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  field_simp
  ring

end Fisica
end
end ReinasEmpareja.Precios
