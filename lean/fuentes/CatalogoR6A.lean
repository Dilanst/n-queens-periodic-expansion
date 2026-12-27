import FilasR6Meta

/-! Catálogo, primera parte: sumas conexas de palabras sobre cualquier tipo de vértices.
Ni la enumeración de los puertos ni la orientación de los pares cambian el valor. -/
namespace FilasR6.Cat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

section Abstracta
variable {α R : Type} [CommRing R]

/-- O contiene exactamente un puerto de cada par. -/
def Corta {P : Type} (σ : P → P) (O : Finset P) : Prop := ∀ p, p ∈ O ↔ σ p ∉ O

theorem cambiaCorte {P : Type} {σ : P → P} (hs : esPareo σ) {O U : Finset P}
    (hO : Corta σ O) (hU : Corta σ U) (f : P → R) (hf : ∀ p, f (σ p) = f p) :
    ∏ p ∈ O, f p = ∏ p ∈ U, f p := by
  have aux : ∀ {O U : Finset P}, Corta σ O → Corta σ U → ∀ p ∈ O,
      (if p ∈ U then p else σ p) ∈ U ∧
      (if (if p ∈ U then p else σ p) ∈ O then (if p ∈ U then p else σ p)
        else σ (if p ∈ U then p else σ p)) = p := by
    intro O U hO hU p hp
    by_cases h : p ∈ U
    · simp [h,hp]
    · have h1 : σ p ∈ U := by
        by_contra hn
        exact h ((hU p).mpr hn)
      have h2 : σ p ∉ O := (hO p).mp hp
      simp [h,h1,h2,(hs p).1]
  refine prod_bij' (fun p _ => if p ∈ U then p else σ p) (fun p _ => if p ∈ O then p else σ p)
    (fun p hp => (aux hO hU p hp).1) (fun p hp => (aux hU hO p hp).1)
    (fun p hp => (aux hO hU p hp).2) (fun p hp => (aux hU hO p hp).2) ?_
  intro p _
  dsimp only
  split
  · rfl
  · exact (hf p).symm

/-- Relación que orienta cada par de puertos distintos en un solo sentido. -/
def Orienta {P : Type} (r : P → P → Prop) : Prop := ∀ p q, p ≠ q → (r p q ↔ ¬ r q p)

theorem Orienta.corta {P : Type} [Fintype P] {r : P → P → Prop} (h : Orienta r) {σ : P → P}
    (hs : esPareo σ) : Corta σ (univ.filter fun p => r p (σ p)) := by
  intro p
  simp only [mem_filter,mem_univ,true_and,(hs p).1]
  exact h _ _ (Ne.symm (hs p).2)

theorem orientaBuena {P : Type} : Orienta (WellOrderingRel : P → P → Prop) := by
  intro p q hne
  constructor
  · intro h h'
    exact asymm h h'
  · intro h
    rcases trichotomous_of (WellOrderingRel : P → P → Prop) p q with h1|h1|h1
    · exact h1
    · exact (hne h1).elim
    · exact (h h1).elim

/-- Todo conjunto no vacío de vértices cerrado por σ los contiene a todos. -/
def junta {P V : Type} (ν : P → V) (σ : P → P) : Prop :=
  ∀ T : Finset V, T.Nonempty → (∀ p, ν p ∈ T → ν (σ p) ∈ T) → ∀ v, v ∈ T

variable (Q : α → α → R)

def sumaPar {P V : Type} [Fintype P] (ν : P → V) (lab : P → α) (r : P → P → Prop) : R :=
  ∑ σ ∈ (univ : Finset (P → P)).filter (fun σ => esPareo σ ∧ junta ν σ),
    ∏ p ∈ univ.filter (fun p => r p (σ p)), Q (lab p) (lab (σ p))

theorem transporta (hQ : ∀ a b, Q a b = Q b a) {P P' V V' : Type} [Fintype P] [Fintype P']
    (e : P ≃ P') (w : V ≃ V') {ν : P → V} {ν' : P' → V'} (hν : ∀ p, ν' (e p) = w (ν p))
    {lab : P → α} {lab' : P' → α} (hl : ∀ p, lab' (e p) = lab p)
    {r : P → P → Prop} {r' : P' → P' → Prop} (hr : Orienta r) (hr' : Orienta r') :
    sumaPar Q ν lab r = sumaPar Q ν' lab' r' := by
  have ida : ∀ {P P' V V' : Type} (e : P ≃ P') (w : V ≃ V') {ν : P → V} {ν' : P' → V'}
      (_ : ∀ p, ν' (e p) = w (ν p)) (σ : P → P), esPareo σ ∧ junta ν σ →
      esPareo (fun q => e (σ (e.symm q))) ∧ junta ν' (fun q => e (σ (e.symm q))) := by
    intro P P' V V' e w ν ν' hν σ ⟨h1,h2⟩
    refine ⟨fun q => ⟨by simp [(h1 (e.symm q)).1],fun h => (h1 (e.symm q)).2 ?_⟩,?_⟩
    · exact e.injective (h.trans (e.apply_symm_apply q).symm)
    · intro T hT hc v
      have h3 := h2 (T.map w.symm.toEmbedding) (hT.map) (fun p hp => ?_) (w.symm v)
      · simpa using h3
      · simp only [mem_map_equiv,Equiv.symm_symm] at hp ⊢
        rw [← hν] at hp ⊢
        have := hc _ hp
        simpa using this
  unfold sumaPar
  refine sum_equiv (e.arrowCongr e) ?_ ?_
  · intro σ
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact ida e w hν σ
    · intro h
      have := ida e.symm w.symm (ν:=ν') (ν':=ν) (fun p => by
        rw [Equiv.eq_symm_apply,← hν,Equiv.apply_symm_apply]) _ h
      have eq : (fun q => e.symm ((e.arrowCongr e) σ (e.symm.symm q))) = σ := by
        funext q
        simp [Equiv.arrowCongr]
      rwa [eq] at this
  · intro σ hσ
    have hs := (mem_filter.mp hσ).2.1
    have hs' : esPareo ((e.arrowCongr e) σ) := (ida e w hν σ (mem_filter.mp hσ).2).1
    let O := univ.filter (fun p => r p (σ p))
    have hO : Corta ((e.arrowCongr e) σ) (O.map e.toEmbedding) := by
      intro q
      have h := hr.corta hs (e.symm q)
      simpa [O,mem_map_equiv,Equiv.arrowCongr] using h
    rw [cambiaCorte hs' (hr'.corta hs') hO _ (fun p => by rw [(hs' p).1,hQ])]
    rw [prod_map]
    refine prod_congr rfl fun p _ => ?_
    simp [Equiv.arrowCongr,hl]

/-- Peso de una palabra de vértices: sus pesos por la suma de emparejamientos conexos. -/
def rama {V : Type} [Fintype V] (x : V → Vertice α R) : R :=
  (∏ v, (x v).peso) * sumaPar Q (fun p : Σ v, Fin (x v).puertos.length => p.1)
    (fun p => (x p.1).puertos.get p.2) WellOrderingRel

variable {Q} (hQ : ∀ a b, Q a b = Q b a)
include hQ

theorem ramaEquiv {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W) (x : W → Vertice α R) :
    rama Q (fun v => x (e v)) = rama Q x := by
  unfold rama
  rw [e.prod_comp (fun w => (x w).peso)]
  refine congrArg _ (transporta Q hQ
    (Equiv.sigmaCongrLeft (β:=fun w => Fin (x w).puertos.length) e) e ?_ ?_ orientaBuena orientaBuena)
  · intro p
    rfl
  · intro p
    rfl

omit [CommRing R] hQ in
theorem orientaAntes {k : ℕ} (x : Fin k → Vertice α R) : Orienta (antes (x:=x)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ hne
  unfold antes
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_lt,h.ne,h.ne']
  · subst h
    have hst : s.val ≠ t.val := fun h => hne (by rw [Fin.ext h])
    simp
    omega
  · simp [h,h.not_lt,h.ne,h.ne']

theorem conexaRama {ι : Type} (I : Finset ι) (v : ι → Vertice α R) (r : Vertice α R) (n : ℕ) :
    conexa Q I v r n = ∑ w ∈ Fintype.piFinset (fun _ : Fin n => I),
      rama Q (Fin.cons r (fun i => v (w i)) : Fin (n+1) → Vertice α R) := by
  unfold conexa rama
  refine sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (·*·) rfl ?_
  let x : Fin (n+1) → Vertice α R := Fin.cons r (fun i => v (w i))
  refine Eq.trans ?_ (transporta Q hQ (Equiv.refl (Pie x)) (Equiv.refl _) (ν:=fun p => p.1)
    (lab:=etiqueta x) (fun _ => rfl) (fun _ => rfl) (orientaAntes x) orientaBuena)
  unfold sumaPar
  refine sum_congr ?_ fun σ _ => rfl
  ext σ
  simp only [mem_filter,mem_univ,true_and,junta,une,eq_univ_iff_forall]
  exact Iff.rfl

/-- La raíz se separa como un vértice de otro tipo con un solo elemento. -/
theorem ramaRaiz {U : Type} [Fintype U] [Unique U] {n : ℕ} (r : Vertice α R) (x : Fin n → Vertice α R) :
    rama Q (Fin.cons r x : Fin (n+1) → Vertice α R) =
      rama Q (Sum.elim x (fun _ => r) : Fin n ⊕ U → Vertice α R) := by
  let e : Fin (n+1) ≃ Fin n ⊕ U := (finSuccEquiv n).trans
    ((Equiv.optionEquivSumPUnit.{0,0} (Fin n)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{1} U)))
  rw [← ramaEquiv hQ e]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]

theorem ramaVacia {U : Type} [Fintype U] [IsEmpty U] {V : Type} [Fintype V] (f : U → Vertice α R)
    (x : V → Vertice α R) : rama Q x = rama Q (Sum.elim x f : V ⊕ U → Vertice α R) := by
  rw [← ramaEquiv hQ (Equiv.sumEmpty V U).symm]
  rfl
end Abstracta

/-! ## Intercalaciones -/

section Mezcla
variable {R α β : Type} [CommRing R]

/-- Un conjunto de posiciones se numera primero y su complemento después. -/
theorem numera {N : ℕ} (s : Finset (Fin N)) :
    ∃ e : Fin N ≃ Fin s.card ⊕ Fin (N-s.card), ∀ i, i ∈ s ↔ ∃ j, e i = Sum.inl j := by
  have h1 : Fintype.card {i // i ∈ s} = s.card := Fintype.card_coe s
  have h2 : Fintype.card {i // i ∉ s} = N - s.card := by
    rw [Fintype.card_subtype_compl,h1,Fintype.card_fin]
  refine ⟨(Equiv.sumCompl (· ∈ s)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq h1) (Fintype.equivFinOfCardEq h2)),fun i => ?_⟩
  by_cases h : i ∈ s
  · simp [h,Equiv.sumCompl_apply_symm_of_pos (· ∈ s) i h]
  · simp [h,Equiv.sumCompl_apply_symm_of_neg (· ∈ s) i h]

/-- Una suma simétrica sobre palabras de dos clases de letras: C(N,q) palabras por cada reparto. -/
theorem intercala (I : Finset α) (J : Finset β) (N : ℕ)
    (G : (V : Type) → [Fintype V] → (V → α ⊕ β) → R)
    (hG : ∀ (V W : Type) [Fintype V] [Fintype W] (e : V ≃ W) (x : W → α ⊕ β),
      G V (fun v => x (e v)) = G W x) :
    ∑ ω ∈ Fintype.piFinset (fun _ : Fin N => I.disjSum J), G (Fin N) ω =
      ∑ q ∈ range (N+1), (N.choose q : R) * ∑ z ∈ Fintype.piFinset (fun _ : Fin q => I),
        ∑ k ∈ Fintype.piFinset (fun _ : Fin (N-q) => J),
          G (Fin q ⊕ Fin (N-q)) (Sum.elim (fun i => Sum.inl (z i)) (fun i => Sum.inr (k i))) := by
  let izq : (Fin N → α ⊕ β) → Finset (Fin N) := fun ω => univ.filter fun i => (ω i).isLeft
  let g : ℕ → R := fun q => ∑ z ∈ Fintype.piFinset (fun _ : Fin q => I),
        ∑ k ∈ Fintype.piFinset (fun _ : Fin (N-q) => J),
          G (Fin q ⊕ Fin (N-q)) (Sum.elim (fun i => Sum.inl (z i)) (fun i => Sum.inr (k i)))
  have hs := Finset.sum_powerset_apply_card (x:=(univ : Finset (Fin N))) g
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [← sum_fiberwise_of_maps_to (g:=izq) (t:=(univ : Finset (Fin N)).powerset)
    (fun _ _ => mem_powerset.mpr (subset_univ _)),← hs]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨e,he⟩ := numera s
  have hr (i) (h : i ∉ s) : ∃ j, e i = Sum.inr j := by
    rcases hh : e i with j|j
    · exact (h ((he i).mpr ⟨j,hh⟩)).elim
    · exact ⟨j,rfl⟩
  dsimp only [g]
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => fun i => (Sum.elim (fun i => Sum.inl (p.1 i))
    (fun i => Sum.inr (p.2 i)) : _ → α ⊕ β) (e i)) ?_ ?_ ?_ ?_
  · rintro ⟨z,k⟩ hp
    obtain ⟨hz,hk⟩ := mem_product.mp hp
    rw [Fintype.mem_piFinset] at hz hk
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,?_⟩
    · dsimp only
      rcases e i with j|j
      · exact inl_mem_disjSum.mpr (hz j)
      · exact inr_mem_disjSum.mpr (hk j)
    · ext i
      simp only [izq,mem_filter,mem_univ,true_and]
      by_cases h : i ∈ s
      · obtain ⟨j,hj⟩ := (he i).mp h
        simp [hj,h]
      · obtain ⟨j,hj⟩ := hr i h
        simp [hj,h]
  · rintro ⟨z,k⟩ _ ⟨z',k'⟩ _ h
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simpa using congrFun h (e.symm (Sum.inl j))
    · simpa using congrFun h (e.symm (Sum.inr j))
  · intro ω hω
    obtain ⟨h1,h2⟩ := mem_filter.mp hω
    rw [Fintype.mem_piFinset] at h1
    have hiz (i) : (ω i).isLeft = true ↔ i ∈ s := by rw [← h2]; simp [izq]
    have hl (j) : ∃ a ∈ I, ω (e.symm (Sum.inl j)) = Sum.inl a := by
      have hm : e.symm (Sum.inl j) ∈ s := (he _).mpr ⟨j,by simp⟩
      have hk := h1 (e.symm (Sum.inl j))
      obtain ⟨a,ha⟩ := Sum.isLeft_iff.mp ((hiz _).mpr hm)
      rw [ha] at hk
      exact ⟨a,inl_mem_disjSum.mp hk,ha⟩
    have hd (j) : ∃ a ∈ J, ω (e.symm (Sum.inr j)) = Sum.inr a := by
      have hm : e.symm (Sum.inr j) ∉ s := fun h => by
        obtain ⟨l,hl⟩ := (he _).mp h
        simp at hl
      have hk := h1 (e.symm (Sum.inr j))
      rcases ha : ω (e.symm (Sum.inr j)) with a|a
      · exact (hm ((hiz _).mp (by rw [ha]; rfl))).elim
      · rw [ha] at hk
        exact ⟨a,inr_mem_disjSum.mp hk,rfl⟩
    choose z hz hz' using hl
    choose k hk hk' using hd
    refine ⟨(z,k),mem_product.mpr ⟨Fintype.mem_piFinset.mpr hz,Fintype.mem_piFinset.mpr hk⟩,?_⟩
    funext i
    obtain ⟨p,rfl⟩ := e.symm.surjective i
    rcases p with j|j
    · simp [hz']
    · simp [hk']
  · rintro ⟨z,k⟩ _
    exact (hG _ _ e _).symm
end Mezcla

end
end FilasR6.Cat
