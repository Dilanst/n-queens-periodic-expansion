import ReinasC2Mixtas

namespace ReinasC2Fisica.Ventana
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasC2Respuesta ReinasC2Catalogo ReinasC2Filas
open ReinasFirmada (TieneTubo)
open Raiz
open ReinasC2Cierre.Inserciones (cincoCostes sumaCinco)
open ReinasC2Paso.Ensamble (Perfil Admitida izq der)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


variable (d : Diagrama) (t : ↥(enlaces d) → Perfil)

/-- Un enlace de dos identidades es el único que pierde un grado respecto de k. -/
def dobles := univ.filter fun v => t v = (false,false)

theorem peaje : Redes.cuenta d t univ + (dobles d t).card = d.k := by
  have he : (dobles d t).card =
      ∑ v, if t v = (false,false) then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [dobles]
  have hk : d.k = ∑ _v : ↥(enlaces d), (1:ℕ) := by
    simp [show (enlaces d).card = d.k from rfl]
  rw [hk,he,Redes.cuenta,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : t v = (false,false) <;> simp [Redes.grado,h]

theorem dentro : (dobles d t).card ≤ (Red.otros d t).card := by
  refine card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [(mem_filter.mp hv).2]
  decide

theorem extremos (hv : d.Valido) (v : ↥(enlaces d)) (he : v ∈ dobles d t) :
    let A := molde (D:=d) 0 t
    ¬ enCampo A v.val ∧ ¬ enCampo A (d.par v.val) := by
  have ht := (mem_filter.mp he).2
  obtain ⟨hp,hf,ho⟩ := mem_filter.mp v.property
  obtain ⟨_,hi,_,hf'⟩ := v_par hv hp
  simp [enCampo,molde,v.property,ho,not_lt.mpr ho.le,hi,ht,tramos,longitud]

/-- Sin sitios originales, si sólo se ha gastado una libertad y hay un
doble extremo de identidad, los dos puertos pertenecen al mismo nudo. -/
theorem mismoNudo (hv : d.Valido) (hq : d.q = 0) (v : ↥(enlaces d))
    (he : v ∈ dobles d t)
    (hb : d.f + Redes.marca d t ≤ Redes.libresT d t + d.xb + 1) :
    d.f + Redes.marca d t = Redes.libresT d t + d.xb + 1 ∧
      ∃ k i j, v.val = .nudo k i ∧ d.par v.val = .nudo k j := by
  let A := molde (D:=d) 0 t
  have hf : d.f = d.m := by simp [Diagrama.f,hq]
  have hx := ReinasEmpareja.Marca.conservaIdentidad A
  change d.f + (marcaIdentidad A).card ≤ (libres A).card + d.xb + 1 at hb
  change d.f + (marcaIdentidad A).card = (libres A).card + d.xb + 1 ∧ _
  obtain ⟨hp,hc,_⟩ := mem_filter.mp v.property
  obtain ⟨hp',_,hne,hc'⟩ := v_par hv hp
  have u := extremos d t hv v he
  rcases ReinasEmpareja.Marca.extremoFijo A hq hp hc u.1 with
      ⟨_,h₁⟩|⟨_,k,i,h₁,hk,hk'⟩ <;>
    rcases ReinasEmpareja.Marca.extremoFijo A hq hp' (hc'.trans hc) u.2 with
      ⟨_,h₂⟩|⟨_,l,j,h₂,hl,hl'⟩
  · exact (hne (h₂.trans h₁.symm)).elim
  · omega
  · omega
  · have heq : l = k := by
      by_contra h
      have hn : l ∉ insert k (libres A) := by simp [h,hl']
      have hc' : insert l (insert k (libres A)) ⊆ range d.m :=
        insert_subset (mem_range.mpr hl) (insert_subset (mem_range.mpr hk) (filter_subset _ _))
      have hcard := card_le_card hc'
      rw [card_insert_of_not_mem hn,card_insert_of_not_mem hk',card_range] at hcard
      omega
    exact ⟨by omega,k,i,j,h₁,by rw [h₂,heq]⟩

theorem bloqueMismo (k : ℕ) (i : ReinasC2Respuesta.Red.Ind n L) :
    Enlace.bloque Y k i i = 0 := by
  simp [Enlace.bloque,Matrix.sum_apply,Matrix.smul_apply,Red.arista,Red.relacion]

theorem retornoCorto (hv : d.Valido) (hq : d.q = 0) (v : ↥(enlaces d))
    (he : v ∈ dobles d t)
    (hb : d.f + Redes.marca d t ≤ Redes.libresT d t + d.xb + 1)
    (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)
    (h : Admitida Y d y l m) (k : ℕ) :
    Redes.breve Y d y l m h t k v = 0 := by
  obtain ⟨_,a,i,j,h₁,h₂⟩ := mismoNudo d t hv hq v he hb
  have hij : izq Y d y l m h v = der Y d y l m h v := by
    apply Subtype.ext
    simp only [izq,der]
    rw [h₂,h₁]
    rfl
  rw [Redes.breve,(mem_filter.mp he).2,hij]
  exact bloqueMismo Y k _

theorem sobrecoste (hv : d.Valido) (g : ℕ) (hp : t ∈ Redes.perfiles d)
    (hg : Redes.entrada d t g) (hj : (g:ℤ) < d.coste) :
    d.q = 0 ∧ (Red.otros d t).card = 2 ∧
      d.f + Redes.marca d t = Redes.libresT d t + d.xb + 1 ∧
      (dobles d t).card = 2 := by
  have ha := hg.1
  unfold Redes.altura at ha
  have ht : d.q + (Red.otros d t).card ≤ 2 := (mem_filter.mp hp).2
  have hk := peaje d t
  have hc := dentro d t
  have hl : Redes.libresT d t ≤ d.f :=
    ReinasEmpareja.Vacio.libresLe (molde (D:=d) 0 t) hv
  have hx : d.xb ≤ Redes.marca d t :=
    ReinasEmpareja.Marca.conservaIdentidad (molde (D:=d) 0 t)
  unfold Diagrama.coste at hj
  by_cases h2 : d.q = 2
  · have hr := (ReinasNexos.Nudos.rangoDos (D:=d) h2).1
    omega
  have hr := ReinasRamas.Primera.rangoUno (D:=d) (by omega)
  have hq : d.q = 0 := by omega
  obtain ⟨v,he⟩ := card_pos.mp (show 0 < (dobles d t).card by omega)
  have heq := (mismoNudo d t hv hq v he (by omega)).1
  exact ⟨hq,by omega,heq,by omega⟩

/-- El retorno es nulo *antes* de sumar los índices. La cadena larga
no se sustituye por la corta cuando hay un solo enlace cambiado. -/
theorem principalNulo (hv : d.Valido) (g : ℕ) (hp : t ∈ Redes.perfiles d)
    (hg : Redes.entrada d t g) (hj : (g:ℤ) < d.coste)
    (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)
    (h : Admitida Y d y l m) (k : ℕ) :
    Redes.principal Y d y l m h t k = 0 := by
  obtain ⟨hq,hc,he,hp2⟩ := sobrecoste d t hv g hp hg hj
  obtain ⟨v,hv'⟩ := card_pos.mp (show 0 < (dobles d t).card by omega)
  rw [Redes.principal,if_neg (by omega : ¬ (d.q = 0 ∧ (Red.otros d t).card = 1))]
  apply mul_eq_zero_of_right
  unfold Redes.producto
  refine prod_eq_zero (mem_univ v) ?_
  have ht := (mem_filter.mp hv').2
  rw [if_neg (by rw [ht]; decide : t v ≠ (true,true))]
  exact retornoCorto Y d t hv hq v hv' he.le y l m h k

theorem secundarioDebajo (hv : d.Valido) (g : ℕ)
    (hs : Redes.siguiente d t g) : d.coste < (g:ℤ) := by
  obtain ⟨hg,hq,hc,_⟩ := hs
  have hr := ReinasRamas.Primera.rangoUno (D:=d) (by omega)
  have hl : Redes.libresT d t ≤ d.f :=
    ReinasEmpareja.Vacio.libresLe (molde (D:=d) 0 t) hv
  have hx : d.xb ≤ Redes.marca d t :=
    ReinasEmpareja.Marca.conservaIdentidad (molde (D:=d) 0 t)
  have hk := peaje d t
  have ht := dentro d t
  unfold Redes.altura at hg
  unfold Diagrama.coste
  by_contra h
  obtain ⟨v,hv'⟩ := card_pos.mp (show 0 < (dobles d t).card by omega)
  have e := (mismoNudo d t hv hq v hv' (by omega)).1
  omega

theorem anula (hv : d.Valido) (g : ℕ) (hj : (g:ℤ) < d.coste)
    (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ) (k : ℕ) :
    Redes.lectura Y d y l m k g = 0 := by
  rw [Redes.lectura]
  split
  · rw [← zero_add (0:ℂ)]
    refine congrArg₂ (· + ·) (sum_eq_zero fun z hz => ?_) (sum_eq_zero fun z hz => ?_)
    · obtain ⟨hp,ho⟩ := mem_filter.mp hz
      exact principalNulo Y d z hv g hp ho hj y l m _ k
    obtain ⟨_,ho⟩ := mem_filter.mp hz
    exact (not_lt.mpr (secundarioDebajo d z hv g ho).le hj).elim
  rfl

theorem anulaRed (hv : d.Valido) (g : ℕ) (hj : (g:ℤ) < d.coste) (k : ℕ) :
    Redes.diagrama Y d k g = 0 := by
  simp only [Redes.diagrama,anula Y d hv g hj,sum_const_zero,mul_zero]

theorem dosEnTecho (hv : d.Valido) (g : ℕ) (hp : t ∈ Redes.perfiles d)
    (hg : Redes.entrada d t g) (hq : d.q = 2) (hj : (g:ℤ) = d.coste) :
    d.rango = 2 ∧ ∀ i j, d.Mismo i j := by
  have ha := hg.1
  unfold Redes.altura at ha
  have ht : d.q + (Red.otros d t).card ≤ 2 := (mem_filter.mp hp).2
  have hk := peaje d t
  have hc := dentro d t
  have hl : Redes.libresT d t ≤ d.f :=
    ReinasEmpareja.Vacio.libresLe (molde (D:=d) 0 t) hv
  have hx : d.xb ≤ Redes.marca d t :=
    ReinasEmpareja.Marca.conservaIdentidad (molde (D:=d) 0 t)
  unfold Diagrama.coste at hj
  obtain ⟨hr,hm⟩ := ReinasNexos.Nudos.rangoDos (D:=d) hq
  exact ⟨by omega,hm (by omega)⟩

def sumaTres (A : ℕ → Finset Diagrama) (i g : ℕ) :=
  (s:ℂ)^g * ∑ j ∈ Icc (g-2-i) (g-i), ∑ d ∈ A j with d.q ≤ 2, Redes.diagrama Y d 0 g

theorem acorta (A : ℕ → Finset Diagrama) (i g : ℕ)
    (hA : ∀ j, ∀ d ∈ A j, d.Valido ∧ d.coste = ((j+i:ℕ):ℤ)) :
    sumaCinco Y A i g = sumaTres Y A i g := by
  rw [sumaCinco,sumaTres]
  apply congrArg ((s:ℂ)^g * ·)
  symm
  apply sum_subset
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  intro j hj h
  refine sum_eq_zero fun z hz => ?_
  obtain ⟨hv,hc⟩ := hA j z (mem_filter.mp hz).1
  rw [mem_Icc] at hj h
  exact anulaRed Y z hv g (by omega) 0

def ordinaria (g : ℕ) :=
  sumaTres Y (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose) 0 g

def marcada (g : ℕ) :=
  sumaTres Y (fun j => (sumasFinitas (j+1) (Balance.motor Y).T).2.choose) 1 g

theorem ordinariaExacta (g : ℕ) : ReinasC2Cierre.Inserciones.ordinaria Y g = ordinaria Y g := by
  unfold ReinasC2Cierre.Inserciones.ordinaria ordinaria
  refine acorta Y _ _ _ ?_
  intro j z hz
  obtain ⟨hv,_,_,hc⟩ := ((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 z).mp hz
  exact ⟨hv,hc⟩

theorem marcadaExacta (g : ℕ) : ReinasC2Cierre.Inserciones.marcada Y g = marcada Y g := by
  unfold ReinasC2Cierre.Inserciones.marcada marcada
  refine acorta Y _ _ _ ?_
  intro j z hz
  obtain ⟨hv,_,_,hc⟩ := ((sumasFinitas (j+1) (Balance.motor Y).T).2.choose_spec.1 z).mp hz
  exact ⟨hv,hc⟩

def primera (G : ℕ) : Prop :=
  (∀ g ≤ G, 2 ≤ g →
    ReinasC2Articulo.Insercion.ordinaria (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g =
      ordinaria Y g) ∧
  (∀ g ≤ G, 2 ≤ g →
    ReinasC2Articulo.Insercion.marcada (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g =
      marcada Y g)

theorem primeraIff (G : ℕ) : ReinasC2Cierre.Inserciones.primera Y G ↔ primera Y G := by
  simp only [ReinasC2Cierre.Inserciones.primera,primera,ordinariaExacta,marcadaExacta]

end
end ReinasC2Fisica.Ventana
