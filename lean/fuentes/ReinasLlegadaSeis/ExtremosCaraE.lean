import ReinasLlegadaSeis.ExtremosCaraC
import ReinasLlegadaSeis.ExtremosCaraD
import ReinasLlegadaSeis.PotencialComun

/-!
# Extremos de la cara, parte E: con todas las filas activas

* `ecRecorta`: quitar de una máscara las oblicuas cuyo único átomo con masa es su vacante es un encaje.
* `ecCaraCompleta`: las masas de la cara completa, con su determinante no nulo.
* `ecVivasEnCara`: las líneas y los átomos vivos dentro de los de la cara.
-/

namespace ReinasLlegadaSeis
open Finset Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Cierre ReinasFisica ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasTrayecto (numerados Corto vivas atomos memAtomo filasOriginales colOriginal dosFamilias)
open ReinasMascara (cuatro cardCuatro)
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n t s J : ℕ} {C σ α : ℝ} {U₁ U₂ : Atomos} {L₁ L₂ : Finset ℕ} {q' : Finset ℕ → ℝ}

/-- Las masas de la máscara mayor leídas en los átomos de la menor. -/
def ecRecorte (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) (a : Finset ℕ) : ℝ :=
  if a ∈ fibrasFila U L then q a else 0

/-- Si las líneas que sobran son oblicuas y sólo su vacante lleva masa, esa masa es uno y la restricción es un
encaje que conserva los márgenes. -/
theorem ecRecorta (hL : L₁ ⊆ L₂) (hU : fibrasFila U₁ L₁ ⊆ fibrasFila U₂ L₂)
    (hm : ∀ i ∈ L₂, ∑ a ∈ ramaFila U₂ L₂ i, q' a = 1)
    (hq : ∀ a ∈ fibrasFila U₂ L₂, q' a ≠ 0 → a ∈ fibrasFila U₁ L₁ ∨ ∃ v ∈ L₂ \ L₁, a = {v})
    (ho : ∀ v ∈ L₂ \ L₁, 2*n ≤ v ∧ {v} ∈ fibrasFila U₂ L₂) :
    (∀ v ∈ L₂ \ L₁, q' {v} = 1) ∧ (∀ i ∈ L₁, ∑ a ∈ ramaFila U₁ L₁ i, ecRecorte U₁ L₁ q' a = 1) ∧
      EcEncaje n U₁ L₁ (ecRecorte U₁ L₁ q') n U₂ L₂ q' id := by
  have hun : ∀ v ∈ L₂ \ L₁, q' {v} = 1 := by
    intro v hv
    have hvL := mem_sdiff.mp hv
    refine Eq.trans (Eq.symm ?_) (hm v hvL.1)
    refine sum_eq_single_of_mem (f:=q') ({v} : Finset ℕ)
      (mem_filter.mpr ⟨(ho v hv).2,mem_singleton_self v⟩) fun a ha hne => ?_
    obtain ⟨ha,hva⟩ := mem_filter.mp ha
    refine not_not.mp fun h0 => ?_
    rcases hq a ha h0 with h|⟨w,_,rfl⟩
    · exact hvL.2 ((mem_filter.mp h).2 hva)
    · exact hne (by rw [mem_singleton.mp hva])
  have hnot {v : ℕ} (hv : v ∈ L₂ \ L₁) : {v} ∉ fibrasFila U₁ L₁ := fun h =>
    (mem_sdiff.mp hv).2 ((mem_filter.mp h).2 (mem_singleton_self v))
  refine ⟨hun,fun i hi => ?_,?_⟩
  · rw [← hm i (hL hi)]
    refine Eq.trans (sum_congr rfl fun a ha => if_pos (mem_filter.mp ha).1)
      (sum_subset (filter_subset_filter _ hU) ?_)
    intro a ha hn
    obtain ⟨ha,hia⟩ := mem_filter.mp ha
    refine not_not.mp fun h0 => ?_
    rcases hq a ha h0 with h|⟨w,hw,rfl⟩
    · exact hn (mem_filter.mpr ⟨h,hia⟩)
    · exact (mem_sdiff.mp hw).2 (mem_singleton.mp hia ▸ hi)
  · refine ⟨fun _ _ _ _ h => h,fun i hi => hL hi,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,?_,fun φ => ?_⟩
    · intro v hv h
      rw [image_id] at h
      exact (ho v (mem_sdiff.mpr ⟨hv,h⟩)).1
    · rw [image_id]
      let S := (L₂ \ L₁).image fun v => ({v} : Finset ℕ)
      have hdis : Disjoint (fibrasFila U₁ L₁) S := by
        refine disjoint_left.mpr fun a ha hS => ?_
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hS
        exact hnot hv ha
      have hsub : fibrasFila U₁ L₁ ∪ S ⊆ fibrasFila U₂ L₂ := by
        refine union_subset hU fun a ha => ?_
        obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
        exact (ho v hv).2
      rw [← sum_subset hsub (fun a ha hn => by
        refine not_not.mp fun h0 => ?_
        rcases hq a ha (left_ne_zero_of_mul h0) with h|⟨v,hv,rfl⟩
        · exact hn (mem_union_left _ h)
        · exact hn (mem_union_right _ (mem_image_of_mem _ hv))),sum_union hdis]
      congr 1
      · refine sum_congr rfl fun a ha => ?_
        rw [ecRecorte,if_pos ha,image_id]
      · rw [sum_image fun _ _ _ _ h => singleton_injective h]
        exact sum_congr rfl fun v hv => by rw [hun v hv,one_mul]

variable {π : OrdenFila n} {q : Posicion n} {R G : Fin (n-t) → Fin n}
  {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ}

/-- Con todas las filas activas la cara tiene masas equilibradas y su matriz W es invertible. -/
theorem ecCaraCompleta (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ Mascaras.umbral C σ) (hc : Corto π t q α)
    (h : numerados π t q R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v) :
    ∃ (q' : Finset ℕ → ℝ) (l : ℕ → ℝ),
      Masas (catalogoCara R G) (pesoCara R G (Precios.mascara π t q R G) univ) (Cara.lineas R G) q' ∧
      (∀ a ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G), q' a =
        pesoCara R G (Precios.mascara π t q R G) univ a * Real.exp (∑ i ∈ a, l i)) ∧
      (ecMat n (catalogoCara R G) (Cara.lineas R G) q').det ≠ 0 := by
  have hm := Fisico.deClase he hσ
  have hk : 1 ≤ Mascaras.K C σ := (Mascaras.escala he.1.uno hσ).1
  have H0 := fondoCara h.1 h.2.1
  have hfuera := pcCeroFuera he
  obtain ⟨w,_,hw⟩ := Mascaras.equilibrio hσ hα ht hc h he
  let y : Fin (n-t) → ℂ := bandera univ
  have hb1 : rayo univ ((1:ℝ):ℂ) = y := by simp [rayo,y]
  have hy : y ∈ ball (0:Fin (n-t) → ℂ) 8 := by
    have hv := (rayo (univ : Finset (Fin (n-t)))).le_of_opNorm_le (normaRayo univ) ((1:ℝ):ℂ)
    rw [hb1,one_mul,Complex.norm_real,norm_one] at hv
    exact mem_ball_zero_iff.mpr (hv.trans_lt (by norm_num))
  obtain ⟨_,hexp⟩ := Mascaras.segmento hσ hα ht hc h he univ (b:=1) ⟨zero_le_one,le_rfl⟩ (x:=w y)
    (hw _ hy).1.le (by rw [hb1]; exact (hw _ hy).2.1)
  obtain ⟨q',l,hq,hMas,hdual,_⟩ := pcBandera (Y:=univ) h.1 h.2.1 he hexp
    (pcMargen h.1 h.2.1 hfuera hm (hw _ hy).2.1)
  refine ⟨q',l,hMas,hdual,?_⟩
  have hdet := (pcRespuesta (z:=y) (x:=w y) h.1 h.2.1 hfuera hm
    (Mascaras.inversoFinal hσ hα ht hc h he hy (hw y hy).1.le) (by linarith : 0 ≤ 4*Mascaras.K C σ)).1
  have hfun : (fun a (_ : ℂ) => pcMasa M R G y (w y) a) = fun a _ => (q' a : ℂ) := by
    funext a _
    exact (hq a).symm
  rw [hfun,← ReinasFibras.Tubo.detSoporte n H0] at hdet
  have htal : talla n (Cara.lineas R G) = n-t := H0.nr
  intro h0
  refine hdet ?_
  have h1 := ecDet (n:=n) (U:=catalogoCara R G) (L:=Cara.lineas R G) q'
  rw [h0,Complex.ofReal_zero,gramMasas,htal] at h1
  exact h1

/-- Las líneas vivas están en la cara, y las que faltan son oblicuas. -/
theorem ecLineasVivas (h : numerados π t q R G) : vivas π t q ⊆ Cara.lineas R G ∧
    ∀ k ∈ Cara.lineas R G \ vivas π t q, k ∈ Cara.oblicuas n := by
  constructor
  · intro k hk
    refine (Cara.ejes k).mpr ?_
    by_cases hn : k < 2*n
    · rcases (dosFamilias h k).mp ⟨hk,hn⟩ with h|h
      · exact .inl h
      · exact .inr (.inl h)
    · have h6 : k < 6*n := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp hk).1).1
      exact .inr (.inr (mem_Ico.mpr ⟨by omega,h6⟩))
  · intro k hk
    obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
    rcases (Cara.ejes k).mp hk with h'|h'|h'
    · exact (hn ((dosFamilias h k).mpr (.inl h')).1).elim
    · exact (hn ((dosFamilias h k).mpr (.inr h')).1).elim
    · exact h'

/-- Dentro de la máscara viva, los átomos de la cara completa son los físicos. -/
theorem ecPesoVivo (h : numerados π t q R G) {a : Finset ℕ} (ha : a ⊆ vivas π t q) :
    pesoCara R G (Precios.mascara π t q R G) univ a = ecPesoFisico n (vivas π t q) a := by
  unfold pesoCara ecPesoFisico
  refine if_congr ?_ rfl rfl
  rw [Cara.enAtomo,memAtomo]
  constructor
  · rintro (⟨i,j,_,rfl⟩|⟨k,hk,rfl⟩)
    · exact ⟨ha,.inl ⟨R i,G j,if_pos (mem_univ i)⟩⟩
    · exact ⟨ha,.inr ⟨k,(mem_Ico.mp hk).1,(mem_Ico.mp hk).2,rfl⟩⟩
  · rintro ⟨_,⟨r,g,rfl⟩|⟨k,hk,hk',rfl⟩⟩
    · left
      have h1 := (dosFamilias h r.val).mp ⟨ha ((filasOriginales _ _ _).mpr rfl),by omega⟩
      have h2 := (dosFamilias h (n+g.val)).mp ⟨ha ((colOriginal _ _ _).mpr rfl),by omega⟩
      rcases h1 with ⟨i,hi⟩|⟨i,hi⟩
      swap
      · omega
      rcases h2 with ⟨j,hj⟩|⟨j,hj⟩
      · omega
      obtain rfl : R i = r := Fin.ext hi
      obtain rfl : G j = g := Fin.ext (Nat.add_left_cancel hj)
      exact ⟨i,j,mem_filter.mpr ⟨mem_univ _,ha⟩,if_pos (mem_univ i)⟩
    · exact .inr ⟨k,mem_Ico.mpr ⟨hk,hk'⟩,rfl⟩

/-- Con todas las filas activas, el potencial de la cara es el del proceso físico. -/
theorem ecExtremoEn (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ Mascaras.umbral C σ) (hz : ParcialLegal π t q)
    (hc : Corto π t q α) (h : numerados π t q R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v) :
    ReinasFila.Fisico.potencialMascara ReinasConjunto.Λlazos J n (vivas π t q) (n-t) =
      potCara J R G (Precios.mascara π t q R G) univ (Cara.lineas R G) := by
  obtain ⟨q',l,hMas,hdual,hdet⟩ := ecCaraCompleta hσ hα ht hc h he
  have hs : 0 < n-t := he.1.tam
  have H₂ := fondoCara h.1 h.2.1
  have H₁ := fondoExterior (by omega : t ≤ n) hz
  have ht₂ : talla n (Cara.lineas R G) = n-t := H₂.nr
  have ht₁ : talla n (vivas π t q) = n-t := H₁.nr
  obtain ⟨hL,hobl⟩ := ecLineasVivas h
  have hU : fibrasFila (catalogo n (vivas π t q)) (vivas π t q) ⊆
      fibrasFila (catalogoCara R G) (Cara.lineas R G) := by
    intro a ha
    obtain ⟨ha,haL⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨enCatalogo.mpr ?_,haL.trans hL⟩
    rcases enCatalogo.mp ha with h'|⟨i,hi,j,hj,rfl⟩
    · exact .inl (memAtomo.mpr ⟨haL.trans hL,(memAtomo.mp h').2⟩)
    · obtain ⟨h1,h2⟩ := enFilas.mp hi
      obtain ⟨h3,h4⟩ := enColumnas.mp hj
      exact .inr ⟨i,enFilas.mpr ⟨hL h1,h2⟩,j,enColumnas.mpr ⟨hL h3,h4⟩,rfl⟩
  have hq : ∀ a ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G), q' a ≠ 0 →
      a ∈ fibrasFila (catalogo n (vivas π t q)) (vivas π t q) ∨
        ∃ w ∈ Cara.lineas R G \ vivas π t q, a = {w} := by
    intro a ha h0
    rw [hdual a ha] at h0
    rcases (Cara.enAtomo a).mp (noCero.mp (left_ne_zero_of_mul h0)) with ⟨i,j,hA,rfl⟩|⟨k,hk,rfl⟩
    · left
      have hsub : cuatro (R i) (G j) ⊆ vivas π t q := (mem_filter.mp hA).2
      rw [Cara.celda,if_pos (mem_univ i)]
      exact ecAdmite (memAtomo.mpr ⟨hsub,.inl ⟨_,_,rfl⟩⟩)
    · by_cases hv : k ∈ vivas π t q
      · left
        have hk' := mem_Ico.mp hk
        exact ecAdmite (memAtomo.mpr ⟨singleton_subset_iff.mpr hv,.inr ⟨k,hk'.1,hk'.2,rfl⟩⟩)
      · exact .inr ⟨k,mem_sdiff.mpr ⟨(mem_filter.mp ha).2 (mem_singleton_self k),hv⟩,rfl⟩
  have ho : ∀ w ∈ Cara.lineas R G \ vivas π t q,
      2*n ≤ w ∧ {w} ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G) := by
    intro w hw
    have h1 := hobl w hw
    exact ⟨(mem_Ico.mp h1).1,mem_filter.mpr ⟨incluye (A:=∅) (Y:=∅)
      ((Cara.enAtomo _).mpr (.inr ⟨w,h1,rfl⟩)),singleton_subset_iff.mpr (mem_sdiff.mp hw).1⟩⟩
  obtain ⟨hun,hmar,E⟩ := ecRecorta hL hU hMas.eq hq ho
  let q₁ := ecRecorte (catalogo n (vivas π t q)) (vivas π t q) q'
  have hdual₁ : ∀ a ∈ fibrasFila (catalogo n (vivas π t q)) (vivas π t q),
      q₁ a = ecPesoFisico n (vivas π t q) a * Real.exp (∑ i ∈ a, l i) := by
    intro a ha
    simp only [q₁,ecRecorte,if_pos ha]
    rw [hdual a (hU ha),ecPesoVivo h (mem_filter.mp ha).2]
  have hMas₁ : Masas (catalogo n (vivas π t q)) (ecPesoFisico n (vivas π t q)) (vivas π t q) q₁ :=
    ⟨fun a ha => if_neg ha,⟨l,hdual₁⟩,hmar⟩
  have hdet₁ : (ecMat n (catalogo n (vivas π t q)) (vivas π t q) q₁).det ≠ 0 := by
    rw [← ecDetIgual E]
    exact hdet
  have H₁' : FondoAxial (catalogo n (vivas π t q)) (vivas π t q) (ejesF n (vivas π t q))
      (ejesC n (vivas π t q)) (talla n (vivas π t q)) := by rw [ht₁]; exact H₁
  have H₂' : FondoAxial (catalogoCara R G) (Cara.lineas R G) (ejesF n (Cara.lineas R G))
      (ejesC n (Cara.lineas R G)) (talla n (Cara.lineas R G)) := by rw [ht₂]; exact H₂
  have hpos : 0 < talla n (vivas π t q) := by rw [ht₁]; exact hs
  have hbal : potBalance J n (catalogoCara R G) (Cara.lineas R G) q' =
      potBalance J n (catalogo n (vivas π t q)) (vivas π t q) q₁ := by
    refine ecQuitaMuertas E H₁' H₂' hpos hdet₁ fun i j => ?_
    by_cases h1 : cuatro i j ∈ fibrasFila (catalogo n (vivas π t q)) (vivas π t q)
    · rw [if_pos (hU h1),if_pos h1]
      exact (if_pos h1).symm
    · rw [if_neg h1]
      split
      next h2 =>
        by_contra h0
        rcases hq _ h2 h0 with h3|⟨w,_,h3⟩
        · exact h1 h3
        · have := cardCuatro i j
          rw [h3,card_singleton] at this
          omega
      next => rfl
  have hl : ∑ i ∈ vivas π t q, l i = ∑ i ∈ Cara.lineas R G, l i := by
    refine sum_subset hL fun w hw hn => ?_
    have hw' := mem_sdiff.mpr ⟨hw,hn⟩
    have h1 := hun w hw'
    rw [hdual _ (ho w hw').2,pesoUno ((Cara.enAtomo _).mpr (.inr ⟨w,hobl w hw',rfl⟩)),one_mul,
      sum_singleton] at h1
    exact Real.exp_eq_one_iff _ |>.mp h1
  have hF := ecFisico (J:=J) hMas₁ hdual₁ H₁' hpos hdet₁
  rw [ht₁] at hF
  rw [hF,potDeMasas (fun a => by unfold ecPesoFisico; split <;> norm_num) hMas₁ hdual₁,potCara,
    potDeMasas pesoNoNeg hMas hdual,hbal,hl]

end
end ReinasLlegadaSeis
