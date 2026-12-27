import EnsamblaFilas

/-! Raíz, paso y orden, primera parte: el recuento por listas `haf` es la suma sobre las involuciones
sin puntos fijos del producto por pares. De ahí salen la invariancia por permutación y `LeyPaso`. -/
namespace FilasR6.Raiz
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-! ## Involuciones con soporte S y su peso por pares no ordenados -/

section Pareos
variable {P R : Type} [Fintype P] [DecidableEq P] [CommRing R]

/-- Involuciones que mueven exactamente los puertos de S. -/
def pareos (S : Finset P) : Finset (P → P) :=
  univ.filter fun σ => ∀ x, σ (σ x) = x ∧ (σ x ≠ x ↔ x ∈ S)

/-- Valor de un par no ordenado. -/
def par (K : P → P → R) (hK : ∀ a b, K a b = K b a) (e : Sym2 P) : R := Sym2.lift ⟨K,hK⟩ e

/-- Producto por pares: cada par entra una sola vez, sin elegir un orden de los puertos. -/
def peso (K : P → P → R) (hK : ∀ a b, K a b = K b a) (S : Finset P) (σ : P → P) : R :=
  ∏ e ∈ S.image (fun p => s(p,σ p)), par K hK e

def suma (K : P → P → R) (hK : ∀ a b, K a b = K b a) (S : Finset P) : R :=
  ∑ σ ∈ pareos S, peso K hK S σ

def pon (a b : P) (σ : P → P) (x : P) : P := if x = a then b else if x = b then a else σ x
def borra (a b : P) (σ : P → P) (x : P) : P := if x = a then a else if x = b then b else σ x

variable {S : Finset P} {σ : P → P} {a b : P}

theorem test : σ ∈ pareos S ↔ ∀ x, σ (σ x) = x ∧ (σ x ≠ x ↔ x ∈ S) := by simp [pareos]

theorem companero (hσ : σ ∈ pareos S) (ha : a ∈ S) : σ a ∈ S.erase a := by
  have h := test.mp hσ
  have hne := (h a).2.mpr ha
  exact mem_erase.mpr ⟨hne,(h (σ a)).2.mp (by rw [(h a).1]; exact hne.symm)⟩

theorem borraBien (hσ : σ ∈ pareos S) (he : σ a = b) : borra a b σ ∈ pareos ((S.erase a).erase b) := by
  have h := test.mp hσ
  have hb : σ b = a := he ▸ (h a).1
  refine test.mpr fun x => ?_
  by_cases hx : x = a
  · subst x; simp [borra]
  by_cases hy : x = b
  · subst x; simp [borra,hx]
  have h₁ : σ x ≠ a := fun t => hy ((h x).1.symm.trans (by rw [t,he]))
  have h₂ : σ x ≠ b := fun t => hx ((h x).1.symm.trans (by rw [t,hb]))
  simp only [borra,if_neg hx,if_neg hy,if_neg h₁,if_neg h₂,(h x).1,mem_erase]
  exact ⟨trivial,by simpa [hx,hy] using (h x).2⟩

theorem quietos (hσ : σ ∈ pareos ((S.erase a).erase b)) : σ a = a ∧ σ b = b := by
  have h := test.mp hσ
  constructor
  · by_contra t
    exact (not_mem_erase a S) (mem_erase.mp ((h a).2.mp t)).2
  · by_contra t
    exact (not_mem_erase b _) ((h b).2.mp t)

theorem ponBien (hσ : σ ∈ pareos ((S.erase a).erase b)) (ha : a ∈ S) (hb : b ∈ S.erase a) :
    pon a b σ ∈ pareos S := by
  have h := test.mp hσ
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  obtain ⟨h₀,h₁⟩ := quietos hσ
  refine test.mpr fun x => ?_
  by_cases hx : x = a
  · subst x; simp [pon,hba,ha]
  by_cases hy : x = b
  · subst x; simp [pon,hba,hba.symm,hb']
  have h₂ : σ x ≠ a := fun t => hx ((h x).1.symm.trans (by rw [t,h₀]))
  have h₃ : σ x ≠ b := fun t => hy ((h x).1.symm.trans (by rw [t,h₁]))
  have hm : σ x ≠ x ↔ x ∈ S := by simpa [hx,hy] using (h x).2
  simp only [pon,if_neg hx,if_neg hy,if_neg h₂,if_neg h₃,(h x).1]
  exact ⟨trivial,hm⟩

theorem pago (K : P → P → R) (hK : ∀ a b, K a b = K b a) (ha : a ∈ S) (hσ : σ ∈ pareos S)
    (he : σ a = b) : peso K hK S σ = K a b * peso K hK ((S.erase a).erase b) (borra a b σ) := by
  have hb : b ∈ S.erase a := he ▸ companero hσ ha
  have hba : σ b = a := he ▸ (test.mp hσ a).1
  have hc : ((S.erase a).erase b).image (fun p => s(p,borra a b σ p)) =
      ((S.erase a).erase b).image (fun p => s(p,σ p)) := image_congr fun x hx => by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hx
    simp [borra,h₁,(mem_erase.mp h₂).1]
  have hi : S.image (fun p => s(p,σ p)) =
      insert s(a,b) (((S.erase a).erase b).image (fun p => s(p,σ p))) := by
    conv_lhs => rw [← insert_erase ha,← insert_erase hb]
    rw [image_insert,image_insert,he,hba,Sym2.eq_swap (a:=b),insert_idem]
  have hn : s(a,b) ∉ ((S.erase a).erase b).image (fun p => s(p,σ p)) := by
    intro t
    obtain ⟨x,hx,h⟩ := mem_image.mp t
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hx
    have hm : x ∈ s(a,b) := h ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hm with r | r
    · exact (mem_erase.mp h₂).1 r
    · exact h₁ r
  rw [peso,peso,hc,hi,prod_insert hn]
  rfl

/-- El puerto a se empareja con cada uno de los otros. -/
theorem abre (K : P → P → R) (hK : ∀ a b, K a b = K b a) (ha : a ∈ S) :
    suma K hK S = ∑ b ∈ S.erase a, K a b * suma K hK ((S.erase a).erase b) := by
  unfold suma
  rw [← sum_fiberwise_of_maps_to (s:=pareos S) (g:=fun σ : P → P => σ a) (fun _ h => companero h ha)]
  refine sum_congr rfl fun b hb => ?_
  have hba := (mem_erase.mp hb).1
  rw [mul_sum]
  refine sum_bij' (fun σ _ => borra a b σ) (fun τ _ => pon a b τ)
    (fun σ h => borraBien (mem_filter.mp h).1 (mem_filter.mp h).2)
    (fun τ h => mem_filter.mpr ⟨ponBien h ha hb,by simp [pon]⟩) ?_ ?_
    (fun σ h => pago K hK ha (mem_filter.mp h).1 (mem_filter.mp h).2)
  · intro σ h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    have hb' : σ b = a := he ▸ (test.mp hs a).1
    funext x
    by_cases h₁ : x = a
    · simp [pon,h₁,he]
    by_cases h₂ : x = b
    · simp [pon,h₂,hb',hba]
    simp [pon,borra,h₁,h₂]
  · intro τ ht
    obtain ⟨ha',hb'⟩ := quietos ht
    funext x
    by_cases h₁ : x = a
    · simp [borra,h₁,ha']
    by_cases h₂ : x = b
    · simp [borra,h₂,hb',hba]
    simp [borra,pon,h₁,h₂]

theorem vacia (K : P → P → R) (hK : ∀ a b, K a b = K b a) : suma K hK ∅ = 1 := by
  have h : pareos (∅ : Finset P) = {id} := by
    ext σ
    rw [test,mem_singleton]
    constructor
    · intro he
      funext i
      by_contra hn
      exact (not_mem_empty i) ((he i).2.mp hn)
    · rintro rfl
      simp
  rw [suma,h,sum_singleton,peso,image_empty,prod_empty]

end Pareos

/-! ## El recuento por listas -/

section Listas
variable {α R : Type} [CommRing R] (Q : α → α → R) (hQ : ∀ a b, Q a b = Q b a)
include hQ

theorem lista {P : Type} [Fintype P] [DecidableEq P] (f : P → α) : ∀ (k : ℕ) (L : List P),
    L.length = k → L.Nodup →
      haf Q (L.map f) = suma (fun a b => Q (f a) (f b)) (fun _ _ => hQ _ _) L.toFinset := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro L hk hL
  cases L with
  | nil => rw [List.toFinset_nil,vacia,List.map_nil,haf]
  | cons a L =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hL
    have he : (a :: L).toFinset.erase a = L.toFinset := by
      rw [List.toFinset_cons,erase_insert (by simpa using ha)]
    rw [abre _ _ (a:=a) (by simp),he,List.sum_toFinset _ hn,← Fin.sum_univ_fun_getElem,List.map_cons,haf]
    refine Fintype.sum_equiv (finCongr (List.length_map (as:=L) f)) _ _ fun i => ?_
    have hi : i.val < L.length := by simpa using i.isLt
    have e₁ : (L.map f).get i = f L[i.val] := by simp
    have e₂ : (L.map f).eraseIdx i = (L.eraseIdx i.val).map f := List.eraseIdx_map f L i.val
    have e₃ : (L.eraseIdx i.val).toFinset = L.toFinset.erase L[i.val] := by
      rw [← List.toFinset_eq_of_perm _ _ (List.erase_getElem hi)]
      ext x
      simp [hn.mem_erase_iff]
    rw [e₁,e₂,ih (L.eraseIdx i.val).length (by
      rw [List.length_eraseIdx_of_lt hi,← hk,List.length_cons]; omega) _ rfl
        (hn.sublist (List.eraseIdx_sublist _ _)),e₃]
    rfl

end Listas

theorem subePerm {P α : Type} (f : P → α) {l l' : List α} (h : l.Perm l') :
    ∀ L : List P, L.map f = l → ∃ L' : List P, L.Perm L' ∧ L'.map f = l' := by
  induction h with
  | nil => exact fun L h => ⟨L,.refl _,h⟩
  | cons x _ ih =>
    intro L h
    obtain ⟨a,M,rfl,rfl,hM⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨N,h₁,h₂⟩ := ih M hM
    exact ⟨a :: N,h₁.cons a,by rw [List.map_cons,h₂]⟩
  | swap x y l =>
    intro L h
    obtain ⟨a,M,rfl,rfl,hM⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨b,N,rfl,rfl,hN⟩ := List.map_eq_cons_iff.mp hM
    exact ⟨b :: a :: N,.swap _ _ _,by simp [hN]⟩
  | trans _ _ ih₁ ih₂ =>
    intro L h
    obtain ⟨M,h₁,h₂⟩ := ih₁ L h
    obtain ⟨N,h₃,h₄⟩ := ih₂ M h₂
    exact ⟨N,h₁.trans h₃,h₄⟩

section Paso
variable {α R : Type} [CommRing R] (Q : α → α → R) (hQ : ∀ a b, Q a b = Q b a)
include hQ

/-- El recuento no depende del orden de la lista de puertos. -/
theorem hafPerm {l l' : List α} (h : l.Perm l') : haf Q l = haf Q l' := by
  have h₀ : (List.finRange l.length).map l.get = l := by simp
  obtain ⟨L,h₁,h₂⟩ := subePerm l.get h (List.finRange l.length) h₀
  have hn := List.nodup_finRange l.length
  conv_lhs => rw [← h₀]
  rw [← h₂,lista Q hQ l.get _ _ rfl hn,lista Q hQ l.get _ _ rfl (h₁.nodup_iff.mp hn),
    List.toFinset_eq_of_perm _ _ h₁]

/-- El mismo recuento, ya sobre multiconjuntos. -/
theorem hafLista (m : Multiset α) (l : List α) (h : (l : Multiset α) = m) :
    haf Q m.toList = haf Q l :=
  hafPerm Q hQ (Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList,h]))

theorem gaussMono (m : α →₀ ℕ) (c : R) (l : List α) (h : (l : Multiset α) = Finsupp.toMultiset m) :
    gauss Q (MvPolynomial.monomial m c) = c * haf Q l := by
  rw [gauss]
  exact (Finsupp.sum_single_index (zero_mul _)).trans (by rw [hafLista Q hQ _ l h])

/-- El primer puerto, agrupado por el valor de su compañero. -/
theorem porValor (p : α) (l : List α) :
    haf Q (p :: l) = ∑ q ∈ l.toFinset, l.count q • (Q p q * haf Q (l.erase q)) := by
  rw [← sum_list_map_count,← Fin.sum_univ_fun_getElem,haf]
  refine sum_congr rfl fun i _ => ?_
  rw [hafPerm Q hQ (List.erase_getElem i.isLt).symm]
  rfl

theorem pasoMono (p : α) (m : α →₀ ℕ) (c : R) (V : Finset α) (hV : m.support ⊆ V) :
    gauss Q (MvPolynomial.X p * MvPolynomial.monomial m c) =
      ∑ q ∈ V, Q p q * gauss Q (MvPolynomial.pderiv q (MvPolynomial.monomial m c)) := by
  let l := (Finsupp.toMultiset m).toList
  have hl : (l : Multiset α) = Finsupp.toMultiset m := Multiset.coe_toList _
  have hc (q : α) : l.count q = m q := by
    rw [← Multiset.coe_count,hl,Finsupp.count_toMultiset]
  have hs : l.toFinset = m.support := by
    ext q
    rw [List.mem_toFinset,← List.count_pos_iff,hc,Finsupp.mem_support_iff,Nat.pos_iff_ne_zero]
  have h₁ : gauss Q (MvPolynomial.X p * MvPolynomial.monomial m c) = c * haf Q (p :: l) := by
    rw [MvPolynomial.X,MvPolynomial.monomial_mul,one_mul]
    refine gaussMono Q hQ _ _ _ ?_
    rw [map_add,Finsupp.toMultiset_single,one_nsmul,← hl]
    rfl
  rw [h₁,porValor Q hQ,hs,mul_sum]
  refine (sum_congr rfl fun q hq => ?_).trans (sum_subset hV fun q _ hq => ?_)
  · rw [MvPolynomial.pderiv_monomial,gaussMono Q hQ _ _ (l.erase q),hc,nsmul_eq_mul]
    · ring
    · rw [← Multiset.coe_erase,hl]
      ext x
      rw [Finsupp.count_toMultiset,Finsupp.tsub_apply]
      by_cases hx : x = q
      · subst x
        rw [Multiset.count_erase_self,Finsupp.count_toMultiset,Finsupp.single_eq_same]
      · rw [Multiset.count_erase_of_ne hx,Finsupp.count_toMultiset,Finsupp.single_eq_of_ne (Ne.symm hx),
          Nat.sub_zero]
  · rw [MvPolynomial.pderiv_monomial,Finsupp.not_mem_support_iff.mp hq,Nat.cast_zero,mul_zero,
      map_zero,gaussCero,mul_zero]

end Paso

/-- Integración por partes del funcional. -/
theorem leyPaso : LeyPaso := by
  intro α R _ Q hQ p F
  have hF := MvPolynomial.support_sum_monomial_coeff F
  have hv : ∀ m ∈ F.support, m.support ⊆ F.vars := fun m hm q hq =>
    MvPolynomial.mem_vars q |>.mpr ⟨m,hm,hq⟩
  generalize F.vars = V at hv ⊢
  rw [← hF,mul_sum,gaussSuma]
  simp_rw [map_sum,gaussSuma,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m hm => pasoMono Q hQ p m _ V (hv m hm)

end
end FilasR6.Raiz

#print axioms FilasR6.Raiz.leyPaso
