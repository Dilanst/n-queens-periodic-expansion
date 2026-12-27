import ReinasMarca.Contacto

namespace ReinasMarca
open Finset

section Familias

variable {ι A : Type*} [DecidableEq ι] [CommRing A]
  {S R C I : Finset ι} {q : ι → A} {k : ι → ℕ} {h : ℕ}
  {pR pC qR qC d centro : A}

/-- S contiene todas las líneas, I contiene las que pueden recibir el
    contacto. x = 1+X₀ es la marca libre incluida la unidad y m = u/2.
    La marca sustituye exactamente un factor en cada sumando. -/
def evaluaSitios (S I : Finset ι) (k : ι → ℕ) (q : ι → A) (x m : A) : A :=
  x * (∏ i ∈ S, baseLocal (q i) (k i)) +
    m * ∑ i ∈ I, marcaLocal (q i) (k i) *
      ∏ j ∈ S.erase i, baseLocal (q j) (k j)

theorem factorComun (hI : I ⊆ S) (k : ι → ℕ) (q : ι → A) (x m : A) :
    evaluaSitios S I k q x m =
      (x - m * ∑ i ∈ I, (k i:A)*q i) * ∏ i ∈ S, baseLocal (q i) (k i) := by
  unfold evaluaSitios
  have hs : (∑ i ∈ I, marcaLocal (q i) (k i) *
      ∏ j ∈ S.erase i, baseLocal (q j) (k j)) =
      -((∑ i ∈ I, (k i:A)*q i) * ∏ i ∈ S, baseLocal (q i) (k i)) := by
    rw [sum_mul,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [marcaPorBase,mul_assoc,mul_prod_erase S (fun j => baseLocal (q j) (k j)) (hI hi),neg_mul]
  rw [hs]
  ring

/-- Una repetición en una oblicua también anula los términos de contacto
    que se evalúan en otra línea. -/
theorem mataRepeticion (hI : I ⊆ S) (q : ι → A) (x m : A) {i : ι}
    (hi : i ∈ S) (hr : 1 < k i) : evaluaSitios S I k q x m = 0 := by
  rw [factorComun hI,prod_eq_zero hi,mul_zero]
  rw [evaluaBase,if_neg (by omega),if_neg (by omega)]

omit [DecidableEq ι] in
theorem sumaEnEje (hq : ∀ i ∈ R, q i = qR) (hk : ∑ i ∈ R, k i = h) :
    (∑ i ∈ R, (k i:A)*q i) = (h:A)*qR := by
  rw [← hk,Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun i hi => by rw [hq i hi]

omit [DecidableEq ι] in
theorem productoEnEje (hq : ∀ i ∈ R, q i = qR) (hk : ∑ i ∈ R, k i = h) :
    (∏ i ∈ R, (q i)^(k i)) = qR^h := by
  rw [← hk,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i hi => by rw [hq i hi]

theorem basePorFamilia (hI : R ∪ C ⊆ S) (hd : Disjoint R C)
    (hr : ∀ i ∈ R, q i = qR) (hc : ∀ i ∈ C, q i = qC)
    (ho : ∀ i ∈ S, i ∉ R ∪ C → q i = 1)
    (hR : ∑ i ∈ R, k i = h) (hC : ∑ i ∈ C, k i = h)
    (hs : ∀ i ∈ S, k i ≤ 1) :
    (∏ i ∈ S, baseLocal (q i) (k i)) = (qR*qC)^h := by
  have hb : (∏ i ∈ S, baseLocal (q i) (k i)) = ∏ i ∈ S, (q i)^(k i) := by
    apply prod_congr rfl
    intro i hi
    have ht := hs i hi
    rcases show k i = 0 ∨ k i = 1 by omega with h₀|h₁
    · simp [h₀,evaluaBase]
    · simp [h₁,evaluaBase]
  have hsub := prod_subset (f:=fun i => (q i)^(k i)) hI
    (fun i hi hn => by simp [ho i hi hn])
  rw [hb,← hsub,prod_union hd,productoEnEje hr hR,productoEnEje hc hC,mul_pow]

theorem libreAxial (hpR : pR*qR = 1) (hpC : pC*qC = 1)
    (h2 : 2*d = 1) (ha : pR+pC = 2*centro) :
    d*(qR+qC) = centro*(qR*qC) := by
  have hi : (pR+pC)*(qR*qC) = qR+qC := by
    calc
      _ = (pR*qR)*qC + (pC*qC)*qR := by ring
      _ = _ := by rw [hpR,hpC,one_mul,one_mul,add_comm]
  rw [← hi,ha,← mul_assoc d (2*centro),← mul_assoc d 2,mul_comm d 2,h2,one_mul]

/-- Antes de integrar y sin eliminar ninguna derivada de la suma.
    d es la mitad en A y qR*qC es Δ⁻¹. -/
theorem marcaPorFamilia (hI : R ∪ C ⊆ S) (hd : Disjoint R C)
    (hr : ∀ i ∈ R, q i = qR) (hc : ∀ i ∈ C, q i = qC)
    (ho : ∀ i ∈ S, i ∉ R ∪ C → q i = 1)
    (hR : ∑ i ∈ R, k i = h) (hC : ∑ i ∈ C, k i = h)
    (hpR : pR*qR = 1) (hpC : pC*qC = 1) (h2 : 2*d = 1)
    (ha : pR+pC = 2*centro) (u : A) :
    evaluaSitios S (R ∪ C) k q (d*(qR+qC)) (u*d) =
      if ∀ i ∈ S, k i ≤ 1 then (1-(h:A)*u)*centro*(qR*qC)^(h+1) else 0 := by
  split
  · rename_i hs
    rw [factorComun hI,basePorFamilia hI hd hr hc ho hR hC hs,sum_union hd,
      sumaEnEje hr hR,sumaEnEje hc hC,← mul_add,pow_succ]
    have hlib := libreAxial hpR hpC h2 ha
    calc
      _ = (1-(h:A)*u) * (d*(qR+qC)) * (qR*qC)^h := by ring
      _ = _ := by rw [hlib]; ring
  · rename_i hs
    push_neg at hs
    obtain ⟨i,hi,hr'⟩ := hs
    exact mataRepeticion hI q _ _ hi hr'

end Familias

section Incidencias

variable {ι β : Type*} [DecidableEq ι] {S : Finset ι} {Y : Finset β} {a : β → Finset ι}

/-- Las ocurrencias, no los conjuntos de líneas distintos, son las etiquetas.
    Dos etiquetas con la misma incidencia no vacía ya dan repetición. -/
def usos (Y : Finset β) (a : β → Finset ι) (i : ι) :=
  (Y.filter (fun t => i ∈ a t)).card

theorem totalUsos (Y : Finset β) (a : β → Finset ι) (R : Finset ι) :
    ∑ i ∈ R, usos Y a i = ∑ t ∈ Y, (a t ∩ R).card := by
  have hi (i : ι) : usos Y a i = ∑ t ∈ Y, if i ∈ a t then 1 else 0 := by simp [usos]
  simp_rw [hi]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp [inter_comm]

theorem sinRepeticion (ha : ∀ t ∈ Y, a t ⊆ S) :
    (∀ i ∈ S, usos Y a i ≤ 1) ↔ (Y : Set β).PairwiseDisjoint a := by
  constructor
  · intro hs t ht v hv htv
    apply Finset.disjoint_left.mpr
    intro i hit hiv
    exact htv (card_le_one.mp (hs i (ha t ht hit)) t (mem_filter.mpr ⟨ht,hit⟩)
      v (mem_filter.mpr ⟨hv,hiv⟩))
  · intro hd i _
    apply card_le_one.mpr
    intro t ht v hv
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    obtain ⟨hv,hj⟩ := mem_filter.mp hv
    by_contra htv
    exact Finset.disjoint_left.mp (hd ht hv htv) hi hj

end Incidencias

section Mascara

open ReinasCorrespondencia ReinasInserta ReinasExtraccion
open scoped Classical

variable {A : Type*} [CommRing A] {U Y : Atomos} {L R C : Finset ℕ} {s : ℕ}
  {q : ℕ → A} {pR pC qR qC d centro : A}

theorem usosFisicos (H : FondoAxial U L R C s) (hy : Y ⊆ fibrasFila U L) :
    (∀ i ∈ L, usos Y id i ≤ 1) ↔ cabe U L Y := by
  rw [sinRepeticion (a:=id) (Y:=Y) (S:=L) (fun _ he => (mem_filter.mp (hy he)).2),cabeIff H]
  exact ⟨fun h => ⟨hy,h⟩,fun h => h.2⟩

theorem marcaDelExterior (H : FondoAxial U L R C s) (hy : Y ⊆ fibrasFila U L)
    (hr : ∀ i ∈ R, q i = qR) (hc : ∀ i ∈ C, q i = qC)
    (ho : ∀ i ∈ L, i ∉ R ∪ C → q i = 1)
    (hpR : pR*qR = 1) (hpC : pC*qC = 1) (h2 : 2*d = 1)
    (ha : pR+pC = 2*centro) (u : A) :
    evaluaSitios L (R ∪ C) (usos Y id) q (d*(qR+qC)) (u*d) =
      if cabe U L Y then
        (1-(cuentaFila R Y:A)*u)*centro*(qR*qC)^(cuentaFila R Y+1) else 0 := by
  have hR : ∑ i ∈ R, usos Y id i = cuentaFila R Y := totalUsos Y id R
  have hC : ∑ i ∈ C, usos Y id i = cuentaFila R Y := by
    rw [totalUsos]
    exact sum_congr rfl fun e he => (H.ejes e (hy he)).1.symm
  rw [marcaPorFamilia (union_subset H.filas H.cols) H.separa hr hc ho hR hC hpR hpC h2 ha]
  simp only [usosFisicos H hy]

end Mascara

end ReinasMarca
