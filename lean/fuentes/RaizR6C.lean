import RaizR6B

/-! Raíz, paso y orden, tercera parte: la separación de la componente de la raíz, `LeyRaiz`. -/
namespace FilasR6.Raiz
open Finset ReinasUnica.Puertos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-! ## Subpalabras -/

section Palabras
variable {α R : Type} [CommRing R] (Q : α → α → R) (hQ : ∀ a b, Q a b = Q b a)
variable {m k : ℕ}

/-- Los puertos de una subpalabra, dentro de la palabra completa. -/
def mueve (x : Fin m → Vertice α R) (g : Fin k → Fin m) (p : Pie (x ∘ g)) : Pie x := ⟨g p.1,p.2⟩

omit [CommRing R] in
theorem mueveIny (x : Fin m → Vertice α R) {g : Fin k → Fin m} (hg : Function.Injective g) :
    Function.Injective (mueve x g) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  obtain rfl := hg (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)

omit [CommRing R] in
theorem mueveEn (x : Fin m → Vertice α R) (g : Fin k → Fin m) (p : Pie x) (i : Fin k)
    (h : g i = p.1) : ∃ q : Pie (x ∘ g), q.1 = i ∧ mueve x g q = p := by
  obtain ⟨j,t⟩ := p
  subst h
  exact ⟨⟨i,t⟩,rfl,rfl⟩

omit [CommRing R] in
theorem zonaImagen (x : Fin m → Vertice α R) (g : Fin k → Fin m) :
    (univ : Finset (Pie (x ∘ g))).image (mueve x g) = zona Sigma.fst (univ.image g) := by
  ext p
  simp only [zona,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1,rfl⟩
  · rintro ⟨i,h⟩
    obtain ⟨q,_,e⟩ := mueveEn x g p i h
    exact ⟨q,e⟩

theorem trasladaResto (x : Fin m → Vertice α R) {g : Fin k → Fin m} (hg : Function.Injective g) :
    suma (entre Q x) (entreSim Q hQ x) (zona Sigma.fst (univ.image g)) =
      suma (entre Q (x ∘ g)) (entreSim Q hQ _) univ := by
  rw [← zonaImagen,trasladaTodo (mueveIny x hg)]
  rfl

omit [CommRing R] in
/-- Una subpalabra es conexa cuando es toda la componente de su raíz. -/
theorem criterio (x : Fin (m+1) → Vertice α R) {g : Fin (k+1) → Fin (m+1)}
    (hg : Function.Injective g) (h₀ : g 0 = 0) (τ : Pie (x ∘ g) → Pie (x ∘ g))
    (hτ : τ ∈ pareos (univ : Finset (Pie (x ∘ g)))) :
    alcance Sigma.fst (viste (extiende (mueve x g) τ)) 0 = univ.image g ↔ une τ := by
  have hj := mueveIny x hg
  have hv (q : Pie (x ∘ g)) : (extiende (mueve x g) τ (mueve x g q)).1 = g (τ q).1 := by
    rw [extiendeEn hj]
    rfl
  have cerrada (T : Finset (Fin (k+1))) (hT : ∀ p : Pie (x ∘ g), p.1 ∈ T → (τ p).1 ∈ T) :
      Estable Sigma.fst (viste (extiende (mueve x g) τ)) (T.image g) := by
    intro p hp
    obtain ⟨i,hi,e⟩ := mem_image.mp hp
    obtain ⟨q,rfl,rfl⟩ := mueveEn x g p i e
    change (extiende (mueve x g) τ (mueve x g q)).1 ∈ T.image g
    rw [hv]
    exact mem_image_of_mem g (hT q hi)
  constructor
  · intro h
    have toda (T : Finset (Fin (k+1))) (hr : 0 ∈ T)
        (hT : ∀ p : Pie (x ∘ g), p.1 ∈ T → (τ p).1 ∈ T) : T = univ := by
      refine eq_univ_of_forall fun i => ?_
      have := alcanceMinimo (r:=(0 : Fin (m+1))) (h₀ ▸ mem_image_of_mem g hr) (cerrada T hT)
      rw [h] at this
      exact hg.mem_finset_image.mp (this (mem_image_of_mem g (mem_univ i)))
    intro T hn hT
    by_cases hr : 0 ∈ T
    · exact toda T hr hT
    · have := toda Tᶜ (mem_compl.mpr hr) (fun p hp => mem_compl.mpr fun hq => by
        have := hT _ hq
        rw [(test.mp hτ p).1] at this
        exact mem_compl.mp hp this)
      obtain ⟨i,hi⟩ := hn
      exact (mem_compl.mp (this ▸ mem_univ i) hi).elim
  · intro h
    refine Subset.antisymm (alcanceMinimo (h₀ ▸ mem_image_of_mem g (mem_univ 0))
      (cerrada univ fun _ _ => mem_univ _)) ?_
    let A := alcance Sigma.fst (viste (extiende (mueve x g) τ)) 0
    have hA := alcanceEstable Sigma.fst (viste (extiende (mueve x g) τ)) (0 : Fin (m+1))
    have := h (univ.filter fun i => g i ∈ A)
      ⟨0,mem_filter.mpr ⟨mem_univ _,h₀.symm ▸ raizAlcance _ _ _⟩⟩ (fun p hp => by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [← hv]
        exact hA (mueve x g p) (mem_filter.mp hp).2)
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have hm : i ∈ univ.filter (fun i => g i ∈ A) := by rw [this]; exact mem_univ i
    exact (mem_filter.mp hm).2

theorem trasladaUnida (x : Fin (m+1) → Vertice α R) {g : Fin (k+1) → Fin (m+1)}
    (hg : Function.Injective g) (h₀ : g 0 = 0) :
    ∑ σ ∈ (pareos (zona Sigma.fst (univ.image g))).filter
        (fun σ => alcance Sigma.fst (viste σ) 0 = univ.image g),
      peso (entre Q x) (entreSim Q hQ x) (zona Sigma.fst (univ.image g)) σ = unida Q (x ∘ g) := by
  rw [leeUnida Q hQ,← zonaImagen,traslada (mueveIny x hg) univ (entre Q x) (entreSim Q hQ x) _ une
    (fun τ hτ => criterio x hg h₀ τ hτ)]
  rfl

theorem sumaCambia {x y : Fin m → Vertice α R} (h : x = y) :
    suma (entre Q x) (entreSim Q hQ x) univ = suma (entre Q y) (entreSim Q hQ y) univ := by
  subst h
  rfl

end Palabras

/-! ## Suma sobre las palabras y reparto de los vértices -/

section Reparto
variable {α R ι : Type} [CommRing R] (Q : α → α → R) (hQ : ∀ a b, Q a b = Q b a)
  (I : Finset ι) (v : ι → Vertice α R) (r : Vertice α R)

def palabras (I : Finset ι) (n : ℕ) : Finset (Fin n → ι) := Fintype.piFinset (fun _ : Fin n => I)

/-- La palabra con la raíz delante. -/
def conRaiz {n : ℕ} (w : Fin n → ι) : Fin (n+1) → Vertice α R := Fin.cons r (fun i => v (w i))

theorem potencia (n : ℕ) : gauss Q (familia I v ^ n) =
    ∑ w ∈ palabras I n, (∏ i, (v (w i)).peso) *
      suma (entre Q (fun i => v (w i))) (entreSim Q hQ _) univ := by
  rw [familia,sum_pow',gaussSuma]
  exact sum_congr rfl fun w _ => esperanza Q hQ (fun i => v (w i))

theorem potenciaRaiz (n : ℕ) : gauss Q (r.mono * familia I v ^ n) =
    ∑ w ∈ palabras I n, (r.peso * ∏ i, (v (w i)).peso) *
      suma (entre Q (conRaiz v r w)) (entreSim Q hQ _) univ := by
  rw [familia,sum_pow',mul_sum,gaussSuma]
  refine sum_congr rfl fun w _ => ?_
  have h := esperanza Q hQ (conRaiz v r w)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ] at h
  simpa only [conRaiz,Fin.cons_zero,Fin.cons_succ] using h

/-- Una palabra se reparte entre dos trozos de sus posiciones. -/
theorem parte {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (G : (Fin n → ι) → R) :
    ∑ w ∈ palabras I n, G w = ∑ w₁ ∈ palabras I a, ∑ w₂ ∈ palabras I b, G (Sum.elim w₁ w₂ ∘ e.symm) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun z => Sum.elim z.1 z.2 ∘ e.symm)
    (fun w => (fun i => w (e (.inl i)),fun i => w (e (.inr i)))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    refine Fintype.mem_piFinset.mpr fun i => ?_
    change Sum.elim z.1 z.2 (e.symm i) ∈ I
    cases e.symm i with
    | inl j => exact Fintype.mem_piFinset.mp h₁ j
    | inr j => exact Fintype.mem_piFinset.mp h₂ j
  · intro w hw
    have h := Fintype.mem_piFinset.mp hw
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => h _,Fintype.mem_piFinset.mpr fun _ => h _⟩
  · intro z _
    simp
  · intro w _
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp

/-- Vértices de la componente de la raíz: la raíz y las posiciones de U. -/
def conCero {n : ℕ} (U : Finset (Fin n)) : Finset (Fin (n+1)) := insert 0 (U.image Fin.succ)

theorem conCeroIny (n : ℕ) : Function.Injective (conCero (n:=n)) := by
  intro U W h
  ext i
  have := congrArg (Fin.succ i ∈ ·) h
  simpa [conCero,Fin.succ_ne_zero] using this

/-- Contribución de un conjunto fijo de posiciones a la componente de la raíz. -/
theorem porCorte {n : ℕ} (U : Finset (Fin n)) :
    ∑ w ∈ palabras I n, (r.peso * ∏ i, (v (w i)).peso) *
      ((∑ σ ∈ (pareos (zona Sigma.fst (conCero U))).filter
          (fun σ => alcance Sigma.fst (viste σ) 0 = conCero U),
          peso (entre Q (conRaiz v r w)) (entreSim Q hQ _) (zona Sigma.fst (conCero U)) σ) *
        suma (entre Q (conRaiz v r w)) (entreSim Q hQ _) (zona Sigma.fst (conCero U)ᶜ)) =
    conexa Q I v r U.card * gauss Q (familia I v ^ (n-U.card)) := by
  let e : Fin U.card ⊕ Fin (n-U.card) ≃ Fin n := finSumEquivOfFinset (s:=U) rfl
    (by rw [card_compl,Fintype.card_fin])
  have he₁ (i) : e (.inl i) ∈ U := by simp [e]
  have he₂ (i) : e (.inr i) ∉ U := by
    have : e (.inr i) ∈ Uᶜ := by simp only [e,finSumEquivOfFinset_inr]; exact orderEmbOfFin_mem _ _ _
    exact mem_compl.mp this
  let g₁ : Fin (U.card+1) → Fin (n+1) := Fin.cons 0 (fun i => (e (.inl i)).succ)
  let g₂ : Fin (n-U.card) → Fin (n+1) := fun i => (e (.inr i)).succ
  have hg₁ : Function.Injective g₁ := Fin.cons_injective_iff.mpr
    ⟨by rintro ⟨i,h⟩; exact Fin.succ_ne_zero _ h,
      fun i j h => Sum.inl_injective (e.injective (Fin.succ_injective _ h))⟩
  have hg₂ : Function.Injective g₂ :=
    fun i j h => Sum.inr_injective (e.injective (Fin.succ_injective _ h))
  have cubre (j : Fin n) : (j ∈ U ∧ ∃ i, e (.inl i) = j) ∨ (j ∉ U ∧ ∃ i, e (.inr i) = j) := by
    obtain ⟨t,rfl⟩ := e.surjective j
    cases t with
    | inl i => exact .inl ⟨he₁ i,i,rfl⟩
    | inr i => exact .inr ⟨he₂ i,i,rfl⟩
  have hi₁ : univ.image g₁ = conCero U := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact iff_of_true (mem_image.mpr ⟨0,mem_univ _,rfl⟩) (mem_insert_self _ _)
    · have hh : j.succ ∈ conCero U ↔ j ∈ U := by simp [conCero,Fin.succ_ne_zero]
      rw [hh,mem_image]
      constructor
      · rintro ⟨i,_,h⟩
        revert h
        refine Fin.cases (fun h => (Fin.succ_ne_zero _ h.symm).elim) (fun i h => ?_) i
        exact Fin.succ_injective _ h ▸ he₁ i
      · intro hj
        rcases cubre j with ⟨_,i,h⟩ | ⟨h,_⟩
        · exact ⟨i.succ,mem_univ _,congrArg Fin.succ h⟩
        · exact (h hj).elim
  have hi₂ : univ.image g₂ = (conCero U)ᶜ := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine iff_of_false (fun h => ?_) (fun h => mem_compl.mp h (mem_insert_self _ _))
      obtain ⟨i,_,h⟩ := mem_image.mp h
      exact Fin.succ_ne_zero _ h
    · have hh : j.succ ∈ (conCero U)ᶜ ↔ j ∉ U := by simp [conCero,Fin.succ_ne_zero]
      rw [hh,mem_image]
      constructor
      · rintro ⟨i,_,h⟩
        exact Fin.succ_injective _ h ▸ he₂ i
      · intro hj
        rcases cubre j with ⟨h,_⟩ | ⟨_,i,h⟩
        · exact (hj h).elim
        · exact ⟨i,mem_univ _,congrArg Fin.succ h⟩
  rw [parte I e,potencia Q hQ,conexa,sum_mul_sum]
  refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
  let w : Fin n → ι := Sum.elim w₁ w₂ ∘ e.symm
  have hx₁ : conRaiz v r w ∘ g₁ = Fin.cons r (fun i => v (w₁ i)) := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    change v (Sum.elim w₁ w₂ (e.symm (e (.inl i)))) = v (w₁ i)
    rw [e.symm_apply_apply]
    rfl
  have hx₂ : conRaiz v r w ∘ g₂ = fun i => v (w₂ i) := by
    funext i
    change v (Sum.elim w₁ w₂ (e.symm (e (.inr i)))) = v (w₂ i)
    rw [e.symm_apply_apply]
    rfl
  have hp : (∏ i, (v (w i)).peso) = (∏ i, (v (w₁ i)).peso) * ∏ i, (v (w₂ i)).peso := by
    rw [← e.prod_comp,Fintype.prod_sum_type]
    simp [w]
  have h₁ := trasladaUnida Q hQ (conRaiz v r w) hg₁ rfl
  have h₂ := trasladaResto Q hQ (conRaiz v r w) hg₂
  rw [hi₁] at h₁
  rw [hi₂] at h₂
  change (r.peso * ∏ i, (v (w i)).peso) * (_ * _) = _
  rw [h₁,h₂,hp,hx₁,sumaCambia Q hQ hx₂]
  change _ = _ * unida Q (Fin.cons r (fun i => v (w₁ i))) * _
  ring

end Reparto

/-- Separación de la componente de la raíz. -/
theorem leyRaiz : LeyRaiz := by
  intro α R ι _ Q hQ I v r n
  rw [potenciaRaiz Q hQ]
  have hs (w : Fin n → ι) := separa (Sigma.fst : Pie (conRaiz v r w) → Fin (n+1)) 0
    (entre Q (conRaiz v r w)) (entreSim Q hQ _)
  simp_rw [hs,mul_sum]
  rw [sum_comm,← sum_of_injOn (s:=(univ : Finset (Fin n)).powerset) conCero
    (conCeroIny n).injOn (fun _ _ => mem_univ _) ?_ (fun U _ => (porCorte Q hQ I v r U).symm),
    sum_powerset_apply_card (fun k => conexa Q I v r k * gauss Q (familia I v ^ (n-k))),
    card_univ,Fintype.card_fin]
  · exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul,mul_assoc]
  · intro S _ hS
    have h0 : (0 : Fin (n+1)) ∉ S := by
      intro h
      refine hS ⟨univ.filter (fun i => Fin.succ i ∈ S),mem_powerset.mpr (subset_univ _),?_⟩
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [conCero,h]
      · simp [conCero,Fin.succ_ne_zero]
    refine sum_eq_zero fun w _ => ?_
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_left (sum_eq_zero fun σ h => ?_) _)
    refine (h0 ?_).elim
    rw [← (mem_filter.mp h).2]
    exact raizAlcance _ _ _

end
end FilasR6.Raiz

#print axioms FilasR6.Raiz.leyRaiz
