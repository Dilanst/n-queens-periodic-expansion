import ReinasC2Respuesta.Choques

/-! Clasificación geométrica del exceso de líneas comunes. -/
namespace ReinasC2Respuesta.Local
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open ReinasC2Conjunto.Pares
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


open ReinasMascara (cuatro)
open ReinasTrayecto (memAtomo)

def ejesDe (n : ℕ) (z : At) := z.filter (· < 2*n)

theorem dosEjes (i j : Fin n) : ejesDe n (cuatro i j) = {i.val,n+j.val} := by
  ext x
  simp only [ejesDe,mem_filter,cuatro,mem_insert,mem_singleton]
  omega

theorem forma {e : At} (h : e ∈ activos n D L) :
    e.card = 1 ∨ (e.card = 2 ∧ ejesDe n e = e) ∨ ∃ i j : Fin n, e = cuatro i j := by
  rcases enCatalogo.mp (mem_filter.mp h).1 with hx|⟨x,hx,y,hy,rfl⟩
  · rcases (memAtomo.mp hx).2 with ⟨i,j,rfl⟩|⟨k,_,_,rfl⟩
    · exact Or.inr (Or.inr ⟨i,j,rfl⟩)
    · exact Or.inl (card_singleton _)
  have ha := (ReinasCorrespondencia.enFilas.mp hx).2
  have hb := (ReinasCorrespondencia.enColumnas.mp hy).2
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · rw [card_insert_of_not_mem (by rw [mem_singleton]; omega),card_singleton]
  · ext u
    simp only [ejesDe,mem_filter,mem_insert,mem_singleton]
    omega

theorem ejesCard {e : At} (h : e ∈ activos n D L) (hc : e.card = 4) :
    (ejesDe n e).card = 2 := by
  rcases forma h with h1|h2|⟨i,j,rfl⟩
  · omega
  · have := h2.1; omega
  rw [dosEjes,card_insert_of_not_mem (by rw [mem_singleton]; omega),card_singleton]

theorem otro {e z : At} (he : e ∈ activos n D L) (hz : z ∈ activos n D L)
    (hd : e ≠ z) (hh : 2 ≤ (e ∩ z).card) :
    (z.card = 4 ∧ e = ejesDe n z) ∨ (e.card = 4 ∧ z = ejesDe n e) := by
  have uno {x y : At} (hy : y ∈ activos n D L)
      (hxy : x ≠ y) (ht : 2 ≤ (x ∩ y).card) (h2 : x.card = 2 ∧ ejesDe n x = x) :
      y.card = 4 ∧ x = ejesDe n y := by
    have hle : x ⊆ y :=
      inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (h2.1.le.trans ht))
    have ht' : y.card = 4 := by
      rcases forma hy with h1|h3|⟨i,j,rfl⟩
      · have h4 := card_le_card hle; have := h2.1; omega
      · exact (hxy (eq_of_subset_of_card_le hle (h3.1.le.trans h2.1.ge))).elim
      · exact ReinasMascara.cardCuatro i j
    refine ⟨ht',eq_of_subset_of_card_le ?_ ((ejesCard hy ht').le.trans h2.1.ge)⟩
    intro j hj
    have hmem : j ∈ ejesDe n x := by rwa [h2.2]
    exact mem_filter.mpr ⟨hle hj,(mem_filter.mp hmem).2⟩
  rcases forma he with h1|h2|⟨i,j,rfl⟩
  · have : (e ∩ z).card ≤ e.card := card_le_card inter_subset_left
    omega
  · exact Or.inl (uno hz hd hh h2)
  rcases forma hz with h1|h2|⟨k,l,rfl⟩
  · have : (cuatro i j ∩ z).card ≤ z.card := card_le_card inter_subset_right
    omega
  · exact Or.inr (uno he (Ne.symm hd) (by rwa [inter_comm]) h2)
  have heq : (i,j) ≠ (k,l) := by
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact hd rfl
  have := ReinasMascara.encuentro i j k l heq
  omega

def cruza (n : ℕ) (e z : At) : ℂ := if e.card = 4 ∧ z = ejesDe n e then 1 else 0

theorem elemento {e z : At} (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    (((e ∩ z).card - 1 : ℕ) : ℂ) =
      (if z = e then ((e.card-1:ℕ):ℂ) else 0) + cruza n e z + cruza n z e := by
  have size {x y : At} (hx : x ∈ activos n D L)
      (ht : x.card = 4 ∧ y = ejesDe n x) : (x ∩ y).card = 2 ∧ y.card = 2 := by
    rw [ht.2,inter_eq_right.mpr (show ejesDe n x ⊆ x from filter_subset _ _)]
    exact ⟨ejesCard hx ht.1,ejesCard hx ht.1⟩
  by_cases h : z = e
  · subst z
    have ne : ¬(e.card = 4 ∧ e = ejesDe n e) :=
      fun ha => by have ht := (size he ha).2; omega
    simp [inter_self,cruza,ne]
  rw [if_neg h]
  by_cases ha : e.card = 4 ∧ z = ejesDe n e
  · have hu := size he ha
    rw [hu.1]
    unfold cruza
    rw [if_pos ha]
    simp [hu.2]
  by_cases hb : z.card = 4 ∧ e = ejesDe n z
  · have hu := size hz hb
    rw [inter_comm e z,hu.1]
    unfold cruza
    rw [if_neg ha,if_pos hb]
    simp
  have hs : (e ∩ z).card < 2 := by
    by_contra! hc
    exact (otro he hz (Ne.symm h) hc).elim hb ha
  simp [cruza,ha,hb,show (e ∩ z).card - 1 = 0 by omega]

def lateral (k i : ℕ) :=
  ∑ e ∈ activos n D L,
    if e.card = 4 ∧ ejesDe n e ∈ activos n D L then
      amplitud Y k e * amplitud Y i (ejesDe n e) else 0

def propio (k i : ℕ) := ∑ e ∈ activos n D L,
  amplitud Y k e * (amplitud Y i e * ((e.card-1:ℕ):ℂ))

theorem parDoble (k i : ℕ) :
    Red.proyecta Y k i (cruza n) = lateral Y k i := by
  unfold Red.proyecta lateral
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.card = 4 <;> simp [cruza,he,mul_ite]

theorem localiza (k i : ℕ) :
    Choques.sobra Y k i = propio Y k i + lateral Y k i + lateral Y i k := by
  have hd : propio Y k i =
      Red.proyecta Y k i (fun e z => if z = e then ((e.card-1:ℕ):ℂ) else 0) := by
    unfold propio Red.proyecta
    refine sum_congr rfl fun e he => ?_
    simp [mul_ite,he]
  have ht : lateral Y i k = Red.proyecta Y k i (fun e z => cruza n z e) := by
    rw [← parDoble]
    unfold Red.proyecta
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
    rw [mul_left_comm]
  rw [ht,hd,← parDoble]
  simp only [Choques.sobra,Red.proyecta,← sum_add_distrib]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  rw [elemento he hz]
  simp only [mul_add]

end
end ReinasC2Respuesta.Local
