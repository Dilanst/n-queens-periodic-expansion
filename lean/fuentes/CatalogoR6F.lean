import CatalogoR6E

/-! Catálogo, sexta parte: una forma con sus posiciones y sus líneas es una palabra de sitios,
nudos y marca, y sus puertos son los de los vértices de la palabra. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasMarca
open ReinasRecorte hiding forma
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

/-- Diagrama sin emparejar, con sus sitios, sus nudos y la familia de su marca. -/
def figura {q n : ℕ} (d : Fin q → Finset Fam) (f : Fin n → Fam × ℕ) (o : Option Fam) : Diagrama :=
  ⟨q,fun i => if h : i < q then d ⟨i,h⟩ else ∅,n,fun k => if h : k < n then (f ⟨k,h⟩).1 else .R,
    fun k => if h : k < n then (f ⟨k,h⟩).2 else 0,o,id,fun _ => .identidad⟩

variable (M) in
abbrev Sitio := Finset Fam × (Fin M.T.n × Fin M.T.n)
abbrev Clase := ReinasExtraccion.Linea × ℕ

variable (M) in
/-- Las letras de una palabra: sitios y nudos. El bit b señala los nudos que se toman libres. -/
def letras {q n : ℕ} (z : Fin q → Sitio M) (k : Fin n → Clase) (b : Fin n → Bool) :
    Fin q ⊕ Fin n → Indice M :=
  Sum.elim (fun i => Sum.inl (z i)) (fun i => Sum.inr (b i,k i))

variable (M) in
/-- Los vértices de una palabra, con la marca en un tipo aparte. -/
def pinta {V : Type} (o : Option ReinasExtraccion.Linea) (x : V → Indice M) :
    V ⊕ ↥o.toFinset → Vertice Pto DosL :=
  Sum.elim (fun v => vertice M (x v)) (fun x => marcaEn M x.val)

variable {q n : ℕ} (z : Fin q → Sitio M) (k : Fin n → Clase) (o : Option ReinasExtraccion.Linea)

variable (M) in
def plana : Diagrama := figura (fun i => (z i).1) (fun i => ((k i).1.1,(k i).2)) (o.map Prod.fst)
def lugar : Fin q → Fin M.T.n × Fin M.T.n := fun i => (z i).2
def renglon : Fin n → ℤ := fun i => (k i).1.2
def altura : ℤ := (o.map Prod.snd).getD 0

abbrev Pata {V : Type} (x : V → Vertice Pto DosL) := Σ v, Fin (x v).puertos.length

/-- Nombre de cada puerto de la palabra en el catálogo. -/
def nombra {U : Type} (x : (Fin q ⊕ Fin n) ⊕ U → Vertice Pto DosL) : Pata x → Puerto
  | ⟨.inl (.inl i),t⟩ => .sitio i ((x (.inl (.inl i))).puertos.get t).2.1
  | ⟨.inl (.inr i),t⟩ => .nudo i t
  | ⟨.inr _,_⟩ => .marca

def nombraV {U : Type} : (Fin q ⊕ Fin n) ⊕ U → ReinasCoste.Vertice
  | .inl (.inl i) => .sitio i
  | .inl (.inr i) => .nudo i
  | .inr _ => .marca

variable (b : Fin n → Bool)

theorem uneMarca (x : ↥o.toFinset) : o = some x.val := Option.mem_toFinset.mp x.2

theorem rotuloNombra (p : Pata (pinta M o (letras M z k b))) :
    rotulo (plana M z k o) (lugar z) (renglon k) (altura o) b (nombra _ p) =
      (pinta M o (letras M z k b) p.1).puertos.get p.2 := by
  obtain ⟨(i|i)|x,t⟩ := p
  · have h := List.get_mem (pinta M o (letras M z k b) (.inl (.inl i))).puertos t
    obtain ⟨F,_,hF⟩ := List.mem_map.mp h
    simp only [nombra]
    rw [← hF]
    simp only [rotulo,modoDe,Diagrama.lineaP,plana,figura,lugar,i.isLt,dif_pos]
    rfl
  · have h := List.get_mem (pinta M o (letras M z k b) (.inl (.inr i))).puertos t
    have h' := List.eq_of_mem_replicate h
    rw [h']
    simp only [nombra,rotulo,modoDe,Diagrama.lineaP,plana,figura,renglon,i.isLt,dif_pos]
  · have h := List.get_mem (pinta M o (letras M z k b) (.inr x)).puertos t
    have h' := List.mem_singleton.mp h
    rw [h']
    have aux (o' : Option ReinasExtraccion.Linea) (w : ReinasExtraccion.Linea) (ho : o' = some w) :
        (Modo.marca,((o'.map Prod.fst).getD Fam.R,(o'.map Prod.snd).getD 0)) = (Modo.marca,w) := by
      subst ho
      rfl
    simp only [nombra,rotulo,modoDe,Diagrama.lineaP,plana,figura,altura]
    exact aux o _ (uneMarca o x)

theorem limpia (F : Finset Fam) (p : Fin M.T.n × Fin M.T.n) :
    (vertice M (.inl (F,p))).puertos.Nodup := by
  refine List.Nodup.map ?_ (List.Nodup.filter _ (by decide))
  intro f g h
  exact congrArg (fun x : Pto => x.2.1) h

theorem nombraInj : Function.Injective (nombra (pinta M o (letras M z k b))) := by
  rintro ⟨(i|i)|x,t⟩ ⟨(j|j)|x',t'⟩ h <;> simp only [nombra] at h
  · obtain ⟨h1,h2⟩ := Puerto.sitio.inj h
    obtain rfl := Fin.ext h1
    have hf : ∀ t, ((pinta M o (letras M z k b) (.inl (.inl i))).puertos.get t) =
        (Modo.sitio,M.T.linea ((pinta M o (letras M z k b) (.inl (.inl i))).puertos.get t).2.1 (z i).2) := by
      intro t
      obtain ⟨F,_,hF⟩ := List.mem_map.mp
        (List.get_mem (pinta M o (letras M z k b) (.inl (.inl i))).puertos t)
      rw [← hF]
      rfl
    have := List.nodup_iff_injective_get.mp (limpia (M:=M) (z i).1 (z i).2)
    have ht : t = t' := this (by
      have := hf t
      rw [h2,← hf t'] at this
      exact this)
    rw [ht]
  · cases h
  · cases h
  · cases h
  · obtain ⟨h1,h2⟩ := Puerto.nudo.inj h
    obtain rfl := Fin.ext h1
    obtain rfl := Fin.ext h2
    rfl
  · cases h
  · cases h
  · cases h
  · have hx : x = x' := Subtype.ext (Option.some.inj ((uneMarca o x).symm.trans (uneMarca o x')))
    subst hx
    have h1 : ∀ t : Fin (pinta M o (letras M z k b) (.inr x)).puertos.length, t.val = 0 := fun t =>
      Nat.lt_one_iff.mp t.isLt
    rw [Fin.ext ((h1 t).trans (h1 t').symm)]

theorem nombraMem (p : Pata (pinta M o (letras M z k b))) :
    nombra _ p ∈ (plana M z k o).Puertos := by
  obtain ⟨(i|i)|x,t⟩ := p
  · obtain ⟨F,hm,hF⟩ := List.mem_map.mp
      (List.get_mem (pinta M o (letras M z k b) (.inl (.inl i))).puertos t)
    simp only [nombra]
    rw [← hF]
    refine (sitio_mem _ _ _).mpr ⟨i.isLt,?_⟩
    have h1 := (List.mem_filter.mp hm).2
    simp only [plana,figura,i.isLt,dif_pos]
    exact of_decide_eq_true h1
  · refine (nudo_mem _ _ _).mpr ⟨i.isLt,?_⟩
    have h : (pinta M o (letras M z k b) (.inl (.inr i))).puertos.length = (k i).2 :=
      List.length_replicate
    have ht := lt_of_lt_of_eq t.isLt h
    simpa only [plana,figura,i.isLt,dif_pos] using ht
  · refine (marca_mem _).mpr ?_
    simp only [plana,figura]
    rw [uneMarca o x]
    rfl

theorem nombraSobre (p : Puerto) (hp : p ∈ (plana M z k o).Puertos) :
    ∃ r, nombra (pinta M o (letras M z k b)) r = p := by
  cases p with
  | sitio i F =>
    obtain ⟨hi,hF⟩ := (sitio_mem _ _ _).mp hp
    change i < q at hi
    simp only [plana,figura,hi,dif_pos] at hF
    have hm : (Modo.sitio,M.T.linea F (z ⟨i,hi⟩).2) ∈
        (pinta M o (letras M z k b) (.inl (.inl ⟨i,hi⟩))).puertos :=
      List.mem_map.mpr ⟨F,List.mem_filter.mpr ⟨by cases F <;> decide,decide_eq_true hF⟩,rfl⟩
    obtain ⟨t,ht⟩ := List.get_of_mem hm
    refine ⟨⟨.inl (.inl ⟨i,hi⟩),t⟩,?_⟩
    simp only [nombra]
    rw [ht]
    rfl
  | nudo i t =>
    obtain ⟨hi,ht⟩ := (nudo_mem _ _ _).mp hp
    change i < n at hi
    simp only [plana,figura,hi,dif_pos] at ht
    have h : (pinta M o (letras M z k b) (.inl (.inr ⟨i,hi⟩))).puertos.length = (k ⟨i,hi⟩).2 :=
      List.length_replicate
    exact ⟨⟨.inl (.inr ⟨i,hi⟩),⟨t,by rw [h]; exact ht⟩⟩,rfl⟩
  | marca =>
    have h := (marca_mem _).mp hp
    simp only [plana,figura] at h
    cases o with
    | none => cases h
    | some x => exact ⟨⟨.inr ⟨x,by simp⟩,⟨0,by exact Nat.one_pos⟩⟩,rfl⟩

theorem nombraVInj : Function.Injective (nombraV (q:=q) (n:=n) (U:=↥o.toFinset)) := by
  rintro ((i|i)|x) ((j|j)|x') h <;> simp only [nombraV] at h
  · rw [Fin.ext (ReinasCoste.Vertice.sitio.inj h)]
  · cases h
  · cases h
  · cases h
  · rw [Fin.ext (ReinasCoste.Vertice.nudo.inj h)]
  · cases h
  · cases h
  · cases h
  · rw [Subtype.ext (Option.some.inj ((uneMarca o x).symm.trans (uneMarca o x')))]

/-- Lo que pide el catálogo a las letras de una palabra. -/
def Legal : Prop := (∀ i, (z i).1.card = 3 ∨ (z i).1.card = 4) ∧ (∀ i, 3 ≤ (k i).2)

theorem conPatas (h : Legal z k) : Function.Surjective (fun p : Pata (pinta M o (letras M z k b)) => p.1) := by
  suffices hh : ∀ v, 0 < (pinta M o (letras M z k b) v).puertos.length by
    exact fun v => ⟨⟨v,⟨0,hh v⟩⟩,rfl⟩
  rintro ((i|i)|x)
  · have : ((z i).1).Nonempty := card_pos.mp (by rcases h.1 i with h|h <;> omega)
    obtain ⟨F,hF⟩ := this
    refine List.length_pos_of_mem (a:=(Modo.sitio,M.T.linea F (z i).2)) ?_
    exact List.mem_map.mpr ⟨F,List.mem_filter.mpr ⟨by cases F <;> decide,decide_eq_true hF⟩,rfl⟩
  · have e : (pinta M o (letras M z k b) (.inl (.inr i))).puertos.length = (k i).2 :=
      List.length_replicate
    rw [e]
    have := h.2 i
    omega
  · exact Nat.one_pos

theorem pesaLetras : ∏ v, (pinta M o (letras M z k b) v).peso =
    num (nudos M.T (plana M z k o)) * (sube (polSitios M.etiquetas (plana M z k o) (lugar z)) * reparto b) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  have h1 : ∏ i : Fin q, (pinta M o (letras M z k b) (.inl (.inl i))).peso =
      sube (polSitios M.etiquetas (plana M z k o) (lugar z)) := by
    unfold polSitios
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    have e : (plana M z k o).dirs i = (z i).1 := by simp [plana,figura]
    change sube (polSitio M (z i).1 (z i).2) = sube (polSitio M ((plana M z k o).dirs i) (z i).2)
    rw [e]
  have h2 : ∏ i : Fin n, (pinta M o (letras M z k b) (.inl (.inr i))).peso =
      num (∏ i : Fin n, (pesoNudo (k i).2 : ℂ)) * reparto b := by
    unfold reparto
    simp only [num,map_prod]
    rw [← prod_mul_distrib]
    rfl
  have h3 : ∏ x : ↥o.toFinset, (pinta M o (letras M z k b) (.inr x)).peso =
      num ((plana M z k o).pesoMarca M.T : ℂ) := by
    cases o with
    | none =>
      have e : (plana M z k none).pesoMarca M.T = 1 := rfl
      rw [e]
      simp [num]
    | some x =>
      have e : (plana M z k (some x)).pesoMarca M.T = 1/(2*M.T.s) := rfl
      rw [e]
      have hu : (univ : Finset ↥(some x).toFinset) = {⟨x,by simp⟩} := by
        ext y
        have := (uneMarca (some x) y)
        simp only [mem_univ,mem_singleton,true_iff]
        exact Subtype.ext (Option.some.inj this).symm
      rw [hu,prod_singleton]
      rfl
  rw [h1,h2,h3]
  have h4 : nudos M.T (plana M z k o) =
      (∏ i : Fin n, (pesoNudo (k i).2 : ℂ)) * ((plana M z k o).pesoMarca M.T : ℂ) := by
    unfold nudos
    rw [Complex.ofReal_mul,Complex.ofReal_prod]
    refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
    have e : (plana M z k o).puertos i = (k i).2 := by simp [plana,figura]
    rw [e]
  rw [h4,numMul]
  ring

/-- El valor de una forma con sus posiciones y líneas es la suma de sus palabras. -/
theorem valorPalabra (h : Legal z k) :
    valorD A (plana M z k o) (lugar z) (renglon k) (altura o) =
      ∑ b : Fin n → Bool, rama (QC A) (pinta M o (letras M z k b)) := by
  unfold valorD valorForma
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold rama
  rw [pesaLetras,mul_assoc,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·) ?_))
  exact cambiaPuertos A (nombra (pinta M o (letras M z k b))) (nombraInj z k o b) (nombraMem z k o b)
    (nombraSobre z k o b) _ (conPatas z k o b h) nombraV (nombraVInj o)
    (by rintro ⟨(i|i)|x,t⟩ <;> rfl) (rotulo (plana M z k o) (lugar z) (renglon k) (altura o) b)
    (rotuloNombra z k o b)

end
end FilasR6.Cat
