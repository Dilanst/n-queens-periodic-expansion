import RaizR6A
import ReinasUnica.Particion

/-! Raíz, paso y orden, segunda parte: valor del funcional en un producto de vértices, traslado de
emparejamientos entre índices y separación de la componente de la raíz. -/
namespace FilasR6.Raiz
open Finset ReinasUnica.Puertos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-! ## Productos de vértices -/

section Valor
variable {α R : Type} [CommRing R] (Q : α → α → R) (hQ : ∀ a b, Q a b = Q b a)

/-- La entrada de dos puertos de una palabra. -/
def entre {k : ℕ} (x : Fin k → Vertice α R) (p q : Pie x) : R := Q (etiqueta x p) (etiqueta x q)

include hQ in
theorem entreSim {k : ℕ} (x : Fin k → Vertice α R) (p q : Pie x) : entre Q x p q = entre Q x q p :=
  hQ _ _

include hQ in
theorem gaussLista (l : List α) : gauss Q ((l.map MvPolynomial.X).prod) = haf Q l := by
  have h : ∀ l : List α, ((l.map MvPolynomial.X).prod : MvPolynomial α R) =
      MvPolynomial.monomial (Multiset.toFinsupp (l : Multiset α)) 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,ih,MvPolynomial.X,MvPolynomial.monomial_mul,one_mul,
        ← Multiset.cons_coe,← Multiset.singleton_add,map_add,Multiset.toFinsupp_singleton]
  rw [h,gaussMono Q hQ _ _ l (by simp),one_mul]

/-- El funcional en un producto de vértices es la suma de todos sus emparejamientos. -/
theorem esperanza {k : ℕ} (x : Fin k → Vertice α R) :
    gauss Q (∏ i, (x i).mono) = (∏ i, (x i).peso) * suma (entre Q x) (entreSim Q hQ x) univ := by
  have h : (∏ i, (x i).mono) = MvPolynomial.C (∏ i, (x i).peso) *
      (((univ : Finset (Pie x)).toList.map (etiqueta x)).map MvPolynomial.X).prod := by
    rw [List.map_map,Finset.prod_map_toList,Fintype.prod_sigma,map_prod,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Vertice.mono,← Fin.prod_univ_fun_getElem]
    rfl
  rw [h,gaussEscala,gaussLista Q hQ,lista Q hQ (etiqueta x) _ _ rfl (nodup_toList _),
    Finset.toList_toFinset]
  rfl

theorem antesTotal {k : ℕ} {x : Fin k → Vertice α R} (p q : Pie x) (h : p ≠ q) :
    antes p q ∨ antes q p := by
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := q
  rcases lt_trichotomy i j with a | a | a
  · exact .inl (.inl a)
  · subst a
    rcases lt_trichotomy s.val t.val with b | b | b
    · exact .inl (.inr ⟨rfl,b⟩)
    · exact absurd (by rw [Fin.ext b]) h
    · exact .inr (.inr ⟨rfl,b⟩)
  · exact .inr (.inl a)

theorem antesAsim {k : ℕ} {x : Fin k → Vertice α R} {p q : Pie x} (h : antes p q)
    (h' : antes q p) : False := by
  rcases h with a | ⟨a,b⟩ <;> rcases h' with c | ⟨c,d⟩ <;> omega

/-- El producto ordenado de `pesoPareo` coincide con el producto por pares no ordenados. -/
theorem pesoIgual {k : ℕ} (x : Fin k → Vertice α R) (σ : Pie x → Pie x) (hσ : esPareo σ) :
    pesoPareo Q x σ = peso (entre Q x) (entreSim Q hQ x) univ σ := by
  have hi : (univ : Finset (Pie x)).image (fun p => s(p,σ p)) =
      (univ.filter fun p => antes p (σ p)).image (fun p => s(p,σ p)) := by
    refine Subset.antisymm (fun e he => ?_) (image_subset_image (filter_subset _ _))
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    rcases antesTotal p (σ p) (Ne.symm (hσ p).2) with h | h
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · refine mem_image.mpr ⟨σ p,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [(hσ p).1]; exact h
      · rw [(hσ p).1,Sym2.eq_swap]
  rw [peso,hi,prod_image]
  · rfl
  · intro p hp q hq h
    rcases Sym2.eq_iff.mp h with ⟨a,_⟩ | ⟨a,b⟩
    · exact a
    · have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hq).2
      rw [b] at h₁
      rw [← a] at h₂
      exact (antesAsim h₁ h₂).elim

theorem todosPareos {k : ℕ} (x : Fin k → Vertice α R) (σ : Pie x → Pie x) :
    σ ∈ pareos (univ : Finset (Pie x)) ↔ esPareo σ := by simp [test,esPareo]

/-- Suma conexa de una palabra concreta. -/
def unida {k : ℕ} (x : Fin k → Vertice α R) : R :=
  ∑ σ ∈ (univ : Finset (Pie x → Pie x)).filter (fun σ => esPareo σ ∧ une σ), pesoPareo Q x σ

theorem leeUnida {k : ℕ} (x : Fin k → Vertice α R) : unida Q x =
    ∑ σ ∈ (pareos (univ : Finset (Pie x))).filter une, peso (entre Q x) (entreSim Q hQ x) univ σ := by
  unfold unida
  refine sum_congr ?_ fun σ h => pesoIgual Q hQ x σ
    ((todosPareos x σ).mp (mem_filter.mp h).1)
  ext σ
  rw [mem_filter,mem_filter,todosPareos]
  simp

end Valor

/-! ## Traslado por una inyección de puertos -/

section Traslado
variable {P P' R : Type} [Fintype P] [Fintype P'] [DecidableEq P] [DecidableEq P'] [CommRing R]

def extiende (j : P' → P) (τ : P' → P') : P → P := Function.extend j (j ∘ τ) id

theorem extiendeEn {j : P' → P} (hj : Function.Injective j) (τ : P' → P') (p : P') :
    extiende j τ (j p) = j (τ p) := hj.extend_apply _ _ _

theorem extiendeFuera {j : P' → P} (τ : P' → P') (p : P) (h : ¬ ∃ q, j q = p) :
    extiende j τ p = p := Function.extend_apply' _ _ _ h

theorem extiendeBien {j : P' → P} (hj : Function.Injective j) {S : Finset P'} {τ : P' → P'}
    (h : τ ∈ pareos S) : extiende j τ ∈ pareos (S.image j) := by
  have t := test.mp h
  refine test.mpr fun p => ?_
  by_cases hp : ∃ q, j q = p
  · obtain ⟨q,rfl⟩ := hp
    rw [extiendeEn hj,extiendeEn hj,(t q).1,hj.mem_finset_image,← (t q).2]
    exact ⟨rfl,hj.ne_iff⟩
  · rw [extiendeFuera τ p hp,extiendeFuera τ p hp]
    refine ⟨rfl,by simp,fun hh => ?_⟩
    obtain ⟨q,_,e⟩ := mem_image.mp hh
    exact (hp ⟨q,e⟩).elim

theorem traslada {j : P' → P} (hj : Function.Injective j) (S : Finset P')
    (K : P → P → R) (hK : ∀ a b, K a b = K b a) (C : (P → P) → Prop) (C' : (P' → P') → Prop)
    [DecidablePred C] [DecidablePred C']
    (hC : ∀ τ ∈ pareos S, C (extiende j τ) ↔ C' τ) :
    ∑ σ ∈ (pareos (S.image j)).filter C, peso K hK (S.image j) σ =
      ∑ τ ∈ (pareos S).filter C', peso (fun a b => K (j a) (j b)) (fun _ _ => hK _ _) S τ := by
  symm
  refine sum_bij (fun τ _ => extiende j τ) ?_ ?_ ?_ ?_
  · intro τ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨extiendeBien hj h₁,(hC τ h₁).mpr h₂⟩
  · intro τ _ ρ _ h
    change extiende j τ = extiende j ρ at h
    funext p
    apply hj
    rw [← extiendeEn hj,← extiendeEn hj,h]
  · intro σ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have t := test.mp h₁
    have hr (p : P') : ∃ q, j q = σ (j p) := by
      by_cases hp : p ∈ S
      · obtain ⟨q,_,e⟩ := mem_image.mp
          (mem_erase.mp (companero h₁ (mem_image_of_mem j hp))).2
        exact ⟨q,e⟩
      · refine ⟨p,?_⟩
        refine by_contradiction fun hn => ?_
        exact hp (hj.mem_finset_image.mp ((t (j p)).2.mp (Ne.symm hn)))
    choose τ hτ using hr
    have he : extiende j τ = σ := by
      funext p
      by_cases hp : ∃ q, j q = p
      · obtain ⟨q,rfl⟩ := hp
        rw [extiendeEn hj,hτ]
      · rw [extiendeFuera τ p hp]
        refine by_contradiction fun hn => ?_
        obtain ⟨q,_,e⟩ := mem_image.mp ((t p).2.mp (Ne.symm hn))
        exact hp ⟨q,e⟩
    have hm : τ ∈ pareos S := by
      refine test.mpr fun p => ?_
      have u := t (j p)
      rw [← hτ,← hτ,hj.mem_finset_image,hj.ne_iff] at u
      exact ⟨hj u.1,u.2⟩
    exact ⟨τ,mem_filter.mpr ⟨hm,(hC τ hm).mp (he.symm ▸ h₂)⟩,he⟩
  · intro τ _
    have hi : (S.image j).image (fun p => s(p,extiende j τ p)) =
        (S.image (fun p => s(p,τ p))).image (Sym2.map j) := by
      rw [image_image,image_image]
      exact image_congr fun p _ => by simp [extiendeEn hj]
    rw [peso,peso,hi,prod_image (fun _ _ _ _ h => Sym2.map.injective hj h)]
    refine prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b => rfl

theorem trasladaTodo {j : P' → P} (hj : Function.Injective j) (S : Finset P')
    (K : P → P → R) (hK : ∀ a b, K a b = K b a) :
    suma K hK (S.image j) = suma (fun a b => K (j a) (j b)) (fun _ _ => hK _ _) S := by
  have h := traslada hj S K hK (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  rwa [filter_True,filter_True] at h

end Traslado

/-! ## La componente de la raíz -/

section Componente
variable {V P R : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [CommRing R]

def zona (v : P → V) (S : Finset V) : Finset P := univ.filter fun p => v p ∈ S

/-- Los emparejamientos de la biblioteca, con un solo color y sin restricción. -/
abbrev Libre (v : P → V) (S : Finset V) := Pareo (χ:=Unit) v (fun _ _ _ => True) S

def nucleo {v : P → V} {S : Finset V} (m : Libre v S) (p : P) : P := (m.val p).1
def viste (σ : P → P) (p : P) : P × Unit := (σ p,())

theorem nucleoBien {v : P → V} {S : Finset V} (m : Libre v S) : nucleo m ∈ pareos (zona v S) := by
  refine test.mpr fun p => ?_
  by_cases hp : v p ∈ S
  · obtain ⟨_,h₁,_,h₂⟩ := m.property.1 p hp
    exact ⟨congrArg Prod.fst h₂,by simp [zona,hp,nucleo,h₁]⟩
  · have h : nucleo m p = p := congrArg Prod.fst (m.property.2 p hp)
    rw [h,h]
    simp [zona,hp]

theorem cuentaLibre (v : P → V) (S : Finset V) (C : (P → P) → Prop) [DecidablePred C] (f : (P → P) → R) :
    ∑ m ∈ (univ : Finset (Libre v S)).filter (fun m => C (nucleo m)), f (nucleo m) =
      ∑ σ ∈ (pareos (zona v S)).filter C, f σ := by
  refine sum_bij (fun m _ => nucleo m)
    (fun m h => mem_filter.mpr ⟨nucleoBien m,(mem_filter.mp h).2⟩) ?_ ?_ (fun _ _ => rfl)
  · intro m _ n _ h
    exact Subtype.ext (funext fun p => Prod.ext (congrFun h p) rfl)
  · intro σ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have t := test.mp h₁
    have z (p : P) : p ∈ zona v S ↔ v p ∈ S := by simp [zona]
    let m : Libre v S := ⟨viste σ,fun p hp => ⟨(z _).mp (mem_erase.mp (companero h₁ ((z p).mpr hp))).2,
      (t p).2.mpr ((z p).mpr hp),trivial,Prod.ext (t p).1 rfl⟩,fun p hp => Prod.ext (by
        refine by_contradiction fun hn => ?_
        exact hp ((z p).mp ((t p).2.mp hn))) rfl⟩
    exact ⟨m,mem_filter.mpr ⟨mem_univ _,h₂⟩,rfl⟩

instance finitaPar (v : P → V) (r : V) (S : Finset V) :
    Fintype (Pieza (χ:=Unit) v (fun _ _ _ => True) r S × Libre v Sᶜ) := inferInstance
instance finitaPartes (v : P → V) (r : V) : Fintype (Partes (χ:=Unit) v (fun _ _ _ => True) r) :=
  Sigma.instFintype

/-- Cada emparejamiento se corta por la componente de la raíz. -/
theorem separa (v : P → V) (r : V) (K : P → P → R) (hK : ∀ a b, K a b = K b a) :
    suma K hK univ = ∑ S : Finset V,
      (∑ σ ∈ (pareos (zona v S)).filter (fun σ => alcance v (viste σ) r = S), peso K hK (zona v S) σ) *
        suma K hK (zona v Sᶜ) := by
  have hz : zona v (univ : Finset V) = univ := by simp [zona]
  have h₀ := cuentaLibre v univ (fun _ => True) (peso K hK univ)
  rw [filter_True,filter_True,hz] at h₀
  rw [suma,← h₀,← Equiv.sum_comp (recompone (χ:=Unit) v (fun _ _ _ => True) r),Fintype.sum_sigma]
  refine sum_congr rfl fun S _ => ?_
  have h₁ := cuentaLibre v Sᶜ (fun _ => True) (peso K hK (zona v Sᶜ))
  rw [filter_True,filter_True] at h₁
  rw [Fintype.sum_prod_type,suma,← h₁,← cuentaLibre v S (fun σ => alcance v (viste σ) r = S),
    sum_subtype (p:=fun A : Libre v S => alcance v A.val r = S) _
      (fun A => by rw [mem_filter]; exact and_iff_right (mem_univ _)),sum_mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  have hu : (univ : Finset P) = zona v S ∪ zona v Sᶜ := by
    ext p
    simp [zona,em]
  have hA : (zona v S).image (fun p => s(p,nucleo (recompone v _ r ⟨S,A,B⟩) p)) =
      (zona v S).image (fun p => s(p,nucleo A.val p)) := image_congr fun p hp => by
    have := dentro A B p (mem_filter.mp hp).2
    exact congrArg (fun q : P × Unit => s(p,q.1)) this
  have hB : (zona v Sᶜ).image (fun p => s(p,nucleo (recompone v _ r ⟨S,A,B⟩) p)) =
      (zona v Sᶜ).image (fun p => s(p,nucleo B p)) := image_congr fun p hp => by
    have := fuera A B p (mem_compl.mp (mem_filter.mp hp).2)
    exact congrArg (fun q : P × Unit => s(p,q.1)) this
  rw [peso,hu,image_union,hA,hB,prod_union]
  · rfl
  · refine disjoint_left.mpr fun e h₁ h₂ => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
    obtain ⟨q,hq,e⟩ := mem_image.mp h₂
    have a := (mem_filter.mp hp).2
    have b := (A.val.property.1 p a).1
    have c := mem_compl.mp (mem_filter.mp hq).2
    rcases Sym2.eq_iff.mp e with ⟨d,_⟩ | ⟨d,_⟩
    · exact c (d ▸ a)
    · exact c (d ▸ b)

end Componente

end
end FilasR6.Raiz
