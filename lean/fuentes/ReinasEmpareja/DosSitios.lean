import ReinasEmpareja.Vacio

namespace ReinasEmpareja.DosSitios
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes ReinasDiscos
open ReinasCoste (Diagrama Tablero Puerto Tipo sumasFinitas)
open ReinasFibras.Insercion ReinasUnica.Bloques ReinasRamas
open ReinasMetas.Exterior ReinasRefina
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1900

variable {D : Diagrama} {T : Tablero} {X : Campos T} {E : Etiquetas X}

/-- Se cuenta el número de sitios físicos, sin el orden de Taylor
que pueda portar cada uno. -/
def reales (A : Ficha D) := D.q + longitudTotal A

theorem uno (A : Ficha D) (hv : D.Valido) (hc : D.Conexo)
    (hg : gradoAuxiliar A = 1) (ha : reales A ≤ 1) :
    D.q = 0 := by
  unfold reales at ha
  have hk := (puenteGrados A).2.2
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hu := (gradoSinTruncar A hv).1
  have hi := Marca.conservaIdentidad A
  have hj := Marca.costePositivo A hv hc hg
  have hlib := Vacio.libresLe A hv
  rw [Diagrama.coste] at hj
  omega

theorem unica (A : Ficha D) (ha : longitudTotal A = 1) :
    ∃ p ∈ enlaces D, longitud (A.cadena p) = 1 ∧
      paresElementales A + 1 = D.k + (tramos (A.cadena p)).card := by
  unfold longitudTotal at ha
  have he : ∃ p ∈ enlaces D, longitud (A.cadena p) ≠ 0 := by
    by_contra! hn
    rw [sum_eq_zero hn] at ha
    contradiction
  obtain ⟨p,hp,hn⟩ := he
  rw [← add_sum_erase _ _ hp] at ha
  have hz : (∑ q ∈ (enlaces D).erase p, longitud (A.cadena q)) = 0 := by omega
  have hq' (q) (hq' : q ∈ (enlaces D).erase p) : (tramos (A.cadena q)).card = 1 := by
    have hl := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz q hq'
    simp [tramos,hl]
  refine ⟨p,hp,by omega,?_⟩
  unfold paresElementales
  rw [← add_sum_erase _ _ hp,sum_congr rfl hq',sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem hp]
  have hc : D.k = (enlaces D).card := rfl
  have := card_pos.mpr (show (enlaces D).Nonempty from ⟨p,hp⟩)
  omega

theorem presente (A : Ficha D) (ha : gradoSitios A = 2) (hq : D.q = 0) :
    0 < longitudTotal A := by
  by_contra! hn
  have hzero : (∑ p ∈ enlaces D, longitud (A.cadena p)) = 0 :=
    by unfold longitudTotal at hn; omega
  have hs : (∑ i, (A.orden i + 1)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    exact (show False by have := i.isLt; omega).elim
  have hz (p) (hp : p ∈ enlaces D) : (A.cadena p).sitios.sum = 0 := by
    have hl := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero p hp
    rw [List.length_eq_zero_iff.mp hl,List.sum_nil]
  unfold gradoSitios at ha
  rw [hs,zero_add,sum_add_distrib,hzero,sum_eq_zero hz] at ha
  contradiction

theorem anula (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo)
    (i : (redAbierta X D).indice) (hg : gradoAuxiliar (fichasRed E D i) = 1)
    (h2 : gradoSitios (fichasRed E D i) = 2) (ha : reales (fichasRed E D i) ≤ 1) :
    (redAbierta X D).peso i = 0 := by
  have hq := uno _ hv hc hg ha
  have hi := presente _ h2 hq
  have hl : longitudTotal (fichasRed E D i) = 1 := by unfold reales at ha; omega
  obtain ⟨v,hv',hl',he⟩ := unica _ hl
  obtain ⟨_,ht,k,t,u,rfl,hu⟩ := Marca.retorno _ hv hc hq hg hv' hl' he
  exact Vacio.vueltaRed h i k t u hv' hu hl' ht

/-- Las dos inserciones son de primer orden cada una. Ningún jet
residual de los sitios interviene en esa parte de las redes. -/
def sinExceso (A : Ficha D) : Prop :=
  reales A = 2 ∧ (∑ i, A.orden i) = 0 ∧
    (∑ p ∈ enlaces D, (A.cadena p).sitios.sum) = 0

theorem soporta (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo)
    (i : (redAbierta X D).indice) (hg : grados (fichasRed E) D i = (2,1))
    (hp : (redAbierta X D).peso i ≠ 0) : sinExceso (fichasRed E D i) := by
  let A := fichasRed E D i
  have ha : gradoSitios A = 2 := congrArg Prod.fst hg
  have hb : gradoAuxiliar A = 1 := congrArg Prod.snd hg
  have hh : ¬ reales A ≤ 1 := fun hle => hp (anula h hv hc i hb ha hle)
  change sinExceso A
  unfold sinExceso reales longitudTotal
  unfold reales longitudTotal at hh
  unfold gradoSitios at ha
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at ha
  omega

def reducida (E : Etiquetas X) (S : Finset Diagrama) : ℂ :=
  ∑ D ∈ S, ∑ i ∈ ((redAbierta X D).claves.filter fun i =>
    grados (fichasRed E) D i = (2,1)).filter (fun i => sinExceso (fichasRed E D i)),
      (redAbierta X D).peso i

theorem exacta (h : Vacio.SinVuelta E) (S : Finset Diagrama)
    (hS : ∀ d ∈ S, d.Valido ∧ d.Conexo) :
    redes X (grados (fichasRed E)) S 2 1 = reducida E S := by
  unfold redes reducida porGrados
  refine sum_congr rfl fun d hd => ?_
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  by_contra ne
  exact hn (mem_filter.mpr ⟨hi,soporta h (hS d hd).1 (hS d hd).2 i (mem_filter.mp hi).2 ne⟩)

/-- La misma restricción vale para los dos catálogos, con el corte
de coste que lleve cada uno. -/
theorem ambas (h : Vacio.SinVuelta E) (j : ℕ) :
    redes X (grados (fichasRed E)) (sumasFinitas j T).1.choose 2 1 =
        reducida E (sumasFinitas j T).1.choose ∧
    conMarca X (grados (fichasRed E)) j 2 1 =
        reducida E (sumasFinitas j T).2.choose := by
  constructor
  · exact exacta h _ (fun d hd => by
      obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas j T).1.choose_spec.1 d).mp hd
      exact ⟨hv,hc⟩)
  · exact exacta h _ (fun d hd => by
      obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas j T).2.choose_spec.1 d).mp hd
      exact ⟨hv,hc⟩)

end
end ReinasEmpareja.DosSitios
