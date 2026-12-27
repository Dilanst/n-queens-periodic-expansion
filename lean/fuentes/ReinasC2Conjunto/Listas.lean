import ReinasC2Comparacion

/-! Proyección de potencias por la unión real de los soportes.
La lista conserva el orden y permite repeticiones. -/
namespace ReinasC2Conjunto.Listas

open Finset ReinasInserta ReinasRecorte
open ReinasEmpareja.Local (Sitio)
open ReinasC2Soportes ReinasNexos.Aisladas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {ι : Type} [di : DecidableEq ι] {A W Y : Finset ι} {r : ℕ}

def palabras (A : Finset ι) (r : ℕ) :=
  Fintype.piFinset (fun _ : Fin r => A.powerset.erase ∅)

def soporte (p : Fin r → Finset ι) := univ.biUnion p

def masa (w : Finset ι → ℝ) (p : Fin r → Finset ι) :=
  ∏ i, w (p i)

def suma (w : Finset ι → ℝ) (Y : Finset ι) := ∑ U ∈ Y.powerset.erase ∅, w U

theorem sub {p : Fin r → Finset ι} :
    soporte p ⊆ Y ↔ ∀ i, p i ⊆ Y := by
  simp [soporte,biUnion_subset_iff_forall_subset]

theorem recorta (hy : Y ⊆ A) (r : ℕ) :
    palabras Y r = (palabras A r).filter (fun p => soporte p ⊆ Y) := by
  ext p
  simp only [palabras,Fintype.mem_piFinset,mem_erase,mem_powerset,mem_filter,sub]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1,(h i).2.trans hy⟩,fun i => (h i).2⟩,
    fun h i => ⟨(h.1 i).1,h.2 i⟩⟩

theorem potencia (hy : Y ⊆ A) (w : Finset ι → ℝ) (r : ℕ) :
    suma w Y ^ r =
      ∑ p ∈ palabras A r, if soporte p ⊆ Y then masa w p else 0 := by
  rw [← sum_filter,← recorta hy,suma,Finset.sum_pow']
  rfl

theorem extrae (hW : W ⊆ A) (w : Finset ι → ℝ) (r : ℕ) :
    diferenciaActiva (fun Y => suma w Y ^ r) W =
      ∑ p ∈ palabras A r, if soporte p = W then masa w p else 0 := by
  calc
    _ = ∑ Y ∈ W.powerset, ∑ p ∈ palabras A r,
        (-1 : ℝ) ^ (W.card-Y.card) * (if soporte p ⊆ Y then masa w p else 0) := by
      unfold diferenciaActiva
      refine sum_congr rfl fun Y hy => ?_
      dsimp only
      rw [potencia ((mem_powerset.mp hy).trans hW),mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      have h := diferenciaZeta (W:=W) (T:=soporte p) (masa w p)
      have hd : di = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
      subst di
      exact h

def precio (i : ℕ) : ℝ := (-1:ℝ)^i/((i:ℝ)+1)

def serie (w : Finset ι → ℝ) (k : ℕ) (Y : Finset ι) :=
  ∑ i ∈ range k, (-1:ℝ)^i * (suma w Y)^(i+1) / ((i:ℝ)+1)

theorem porUnion (hW : W ⊆ A) (w : Finset ι → ℝ) (k : ℕ) :
    diferenciaActiva (serie w k) W =
      ∑ i ∈ range k, precio i * ∑ p ∈ palabras A (i+1),
        if soporte p = W then masa w p else 0 := by
  simp_rw [← extrae hW w]
  unfold diferenciaActiva serie
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun Y _ => ?_
  unfold precio
  ring

def proyecta (A : Finset ι) (w : Finset ι → ℝ) (k : ℕ) (P : Finset ι → Prop) [DecidablePred P] :=
  ∑ i ∈ range k, precio i * ∑ p ∈ palabras A (i+1),
    if P (soporte p) then masa w p else 0

theorem proyeccion (A : Finset ι) (w : Finset ι → ℝ) (k : ℕ) (P : Finset ι → Prop) [DecidablePred P] :
    (∑ U ∈ A.powerset.filter P, diferenciaActiva (serie w k) U) =
      proyecta A w k P := by
  let E := A.powerset.filter P
  calc
    _ = ∑ U ∈ E, ∑ i ∈ range k, precio i * ∑ p ∈ palabras A (i+1),
        if soporte p = U then masa w p else 0 :=
      sum_congr rfl fun _ h => porUnion (mem_powerset.mp (mem_filter.mp h).1) w k
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      have hs : soporte p ⊆ A := sub.mpr fun j =>
        mem_powerset.mp (mem_erase.mp (Fintype.mem_piFinset.mp hp j)).2
      simp [E,hs,mem_powerset]

end
end ReinasC2Conjunto.Listas

/-! El filtro por unión puede sustituirse por condiciones internas de cada pieza.
No se exige que distintas piezas de la misma palabra tengan ejes disjuntos. -/
namespace ReinasC2Conjunto.Listas
open Finset ReinasInserta ReinasRecorte
open ReinasEmpareja.Local (Sitio)
open ReinasC2Soportes ReinasNexos.Aisladas
open ReinasExtraccion (ejesLibres)
open ReinasC2Comparacion
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3400

variable {s r : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {D : Sitio s → Sitio s → Prop} {f : ReinasC2Paso.Campo.Escalar s}

def vale (D : Sitio s → Sitio s → Prop) (U : Finset (Sitio s)) :=
  2 ≤ U.card ∧ ejesLibres U ∧ cubierta D U

theorem necesaria (hs : Symmetric D) {U : Finset (Sitio s)} (hne : U ≠ ∅)
    (hz : Coef.pieza M D f U ≠ 0) : vale D U := by
  have hc : cubierta D U := by
    by_contra hh
    unfold cubierta at hh
    push_neg at hh
    obtain ⟨i,hi,ha⟩ := hh
    exact hz (Aislada.cero hs hi ha)
  have he : ejesLibres U := by
    by_contra hh
    exact hz (by simp [Coef.pieza,hh])
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨j,hj,hji,_⟩ := hc i hi
  have hsub : ({j,i} : Finset (Sitio s)) ⊆ U := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hj
    · exact hi
  have hcard := card_le_card hsub
  rw [card_insert_of_not_mem (by simpa using hji : j ∉ ({i} : Finset (Sitio s))),
      card_singleton] at hcard
  exact ⟨hcard,he,hc⟩

theorem interna {p : Fin r → Finset (Sitio s)} (h : ∀ i, vale D (p i)) :
    cubierta D (soporte p) := by
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,hn,hd⟩ := (h i).2.2 x hxi
  exact ⟨y,mem_biUnion.mpr ⟨i,hi,hy⟩,hn,hd⟩

def peso (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (D : Sitio s → Sitio s → Prop) (f : ReinasC2Paso.Campo.Escalar s) (d : ℕ) :=
  ∑ i ∈ range (3*d), precio i *
    ∑ p ∈ (palabras A (i+1)).filter (fun p => (soporte p).card ≤ d ∧ ∀ j, vale D (p j)),
      masa (Coef.pieza M D f) p

theorem equivalencia (hs : Symmetric D) (d : ℕ) :
    Conteo.corte A D (serie (Coef.pieza M D f) (3*d)) d = peso A M D f d := by
  change (∑ U ∈ A.powerset.filter (fun U => U.card ≤ d ∧ cubierta D U),
      diferenciaActiva (serie (Coef.pieza M D f) (3*d)) U) = _
  rw [proyeccion A (Coef.pieza M D f) (3*d) (fun U => U.card ≤ d ∧ cubierta D U),proyecta,peso]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  apply congrArg (fun z : ℝ => precio i * z)
  refine sum_congr rfl fun p hp => ?_
  by_cases hz : masa (Coef.pieza M D f) p = 0
  · simp [hz]
  have h : ∀ j, vale D (p j) := by
    intro j
    apply necesaria (M:=M) (f:=f) hs (mem_erase.mp (Fintype.mem_piFinset.mp hp j)).1
    intro h0
    exact hz (prod_eq_zero (mem_univ j) h0)
  exact if_congr (show ((soporte p).card ≤ d ∧ cubierta D (soporte p)) ↔ (soporte p).card ≤ d ∧ ∀ j, vale D (p j) from ⟨fun q => ⟨q.1,h⟩,fun q => ⟨q.1,interna h⟩⟩) rfl rfl

end
end ReinasC2Conjunto.Listas
