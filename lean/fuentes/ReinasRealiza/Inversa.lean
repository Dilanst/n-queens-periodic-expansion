import ReinasEnlace.Tres
import ReinasRealiza.Rango

/-! Realización de las identidades de tres sitios, con numeraciones completas. -/
namespace ReinasRealiza.Inversa
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasFisica.Ordinarios (referencia)
open ReinasEnlace.Tres
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

abbrev K (I : Perfil) := Fin (llenas I).card
abbrev Lista (I : Perfil) := K I ≃ ↥(llenas I)
abbrev Puertas (I : Perfil) := K I → Equiv.Perm (Fin 3)

def Tam (I : Perfil) := ∀ i, (I i).card = 3 ∨ (I i).card = 4

variable {I : Perfil} (e : Lista I) (σ : Puertas I)

def S (i : Fin 3) (F : Fam) : Puerto := .sitio i F
def N (k : K I) (t : Fin 3) : Puerto := .nudo k t

def otro (I : Perfil) (i : Fin 3) (F : Fam) : Fin 3 :=
  if h : ∃ j : Fin 3, i ≠ j ∧ F ∈ I j then h.choose else i

def vuelta (i : Fin 3) (F : Fam) : Puerto :=
  if h : F ∈ llenas I then
    let k := e.symm ⟨F,h⟩
    N k ((σ k).symm i)
  else S (otro I i F) F

def red : Diagrama where
  q := 3
  dirs i := if hi : i < 3 then I ⟨i,hi⟩ else ∅
  m := (llenas I).card
  fam k := if hk : k < (llenas I).card then (e ⟨k,hk⟩).val else .R
  puertos k := if k < (llenas I).card then 3 else 0
  marca := none
  par
    | .sitio i F =>
      if hi : i < 3 then
        if F ∈ I ⟨i,hi⟩ then vuelta e σ ⟨i,hi⟩ F else .sitio i F
      else .sitio i F
    | .nudo k t =>
      if h : k < (llenas I).card ∧ t < 3 then
        S (σ ⟨k,h.1⟩ ⟨t,h.2⟩) (e ⟨k,h.1⟩).val
      else .nudo k t
    | .marca => .marca
  tipo _ := .identidad

theorem esta (k : K I) (i : Fin 3) : (e k).val ∈ I i :=
  (mem_filter.mp (e k).property).2 i

theorem direccion (i : Fin 3) : (red e σ).dirs i = I i := by
  simp [red,i.isLt]

theorem familia (k : K I) : (red e σ).fam k = (e k).val := by
  simp [red,k.isLt]

theorem tieneS (i : Fin 3) (F : Fam) : S i F ∈ (red e σ).Puertos ↔ F ∈ I i := by
  rw [S,sitio_mem,direccion]
  exact and_iff_right i.isLt

theorem tieneN (k : K I) (t : Fin 3) : N k t ∈ (red e σ).Puertos := by
  simp [N,nudo_mem,red,k.isLt,t.isLt]

theorem parte (k : K I) (t : Fin 3) :
    (red e σ).par (N k t) = S (σ k t) (e k).val := by
  simp [N,red,k.isLt,t.isLt]

theorem regresa (k : K I) (i : Fin 3) :
    (red e σ).par (S i (e k).val) = N k ((σ k).symm i) := by
  have h : (e k).val ∈ llenas I := (e k).property
  simp only [S,red,dif_pos i.isLt,Fin.eta,if_pos (esta e k i),vuelta,dif_pos h,
    Subtype.coe_eta,Equiv.symm_apply_apply]

theorem regresaExacta (k : K I) (t : Fin 3) :
    (red e σ).par (S (σ k t) (e k).val) = N k t := by
  rw [regresa,Equiv.symm_apply_apply]

theorem fuerza {i j : Fin 3} {F : Fam} (hi : F ∈ I i) (hj : F ∈ I j)
    (hne : i ≠ j) (hn : F ∉ llenas I) : otro I i F = j := by
  have hx : ∃ l : Fin 3, i ≠ l ∧ F ∈ I l := ⟨j,hne,hj⟩
  rw [otro,dif_pos hx]
  obtain ⟨hil,hl⟩ := hx.choose_spec
  by_contra hjl
  apply hn
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro r
  rcases (show r = i ∨ r = j ∨ r = hx.choose by omega) with h|h|h
  · rwa [h]
  · rwa [h]
  · rwa [h]

theorem directa {i j : Fin 3} {F : Fam} (hi : F ∈ I i) (hj : F ∈ I j)
    (hne : i ≠ j) (hn : F ∉ llenas I) : (red e σ).par (S i F) = S j F := by
  simp only [S,red,dif_pos i.isLt,Fin.eta,if_pos hi,vuelta,dif_neg hn,fuerza hi hj hne hn]

theorem casos (hd : dobles I) (a : Puerto) (ha : a ∈ (red e σ).Puertos) :
    (∃ k : K I, ∃ t : Fin 3, a = N k t ∨ a = S (σ k t) (e k).val) ∨
    ∃ i j : Fin 3, ∃ F, F ∈ I i ∧ F ∈ I j ∧ i ≠ j ∧ F ∉ llenas I ∧ a = S i F := by
  cases a with
  | marca => simp [marca_mem,red] at ha
  | nudo k t =>
    obtain ⟨hk,ht⟩ := (nudo_mem _ _ _).mp ha
    change k < (llenas I).card at hk
    have ht' : t < 3 := by simpa [red,hk] using ht
    exact Or.inl ⟨⟨k,hk⟩,⟨t,ht'⟩,Or.inl rfl⟩
  | sitio i F =>
    obtain ⟨hi,hF⟩ := (sitio_mem _ _ _).mp ha
    let r : Fin 3 := ⟨i,hi⟩
    have hr : F ∈ I r := (tieneS e σ r F).mp ha
    by_cases h : F ∈ llenas I
    · let k := e.symm ⟨F,h⟩
      refine Or.inl ⟨k,(σ k).symm r,Or.inr ?_⟩
      rw [Equiv.apply_symm_apply]
      simp [k,S,r]
    obtain ⟨j,l,hjl,hj,hl⟩ := hd F (mem_filter.mpr ⟨mem_univ _,⟨r,hr⟩,h⟩)
    by_cases he : r = j
    · exact Or.inr ⟨r,l,F,hr,hl,he.symm ▸ hjl,h,rfl⟩
    exact Or.inr ⟨r,j,F,hr,hj,he,h,rfl⟩

theorem exterior (a : Puerto) (ha : a ∉ (red e σ).Puertos) :
    (red e σ).par a = a ∧ (red e σ).tipo a = .identidad := by
  refine ⟨?_,rfl⟩
  cases a with
  | marca => rfl
  | nudo k t =>
    by_cases h : k < (llenas I).card ∧ t < 3
    · exact (ha (tieneN e σ ⟨k,h.1⟩ ⟨t,h.2⟩)).elim
    simp [red,h]
  | sitio i F =>
    by_cases h : i < 3
    · have hF : F ∉ I ⟨i,h⟩ := fun hh => ha ((tieneS e σ _ F).mpr hh)
      simp [red,h,hF]
    simp [red,h]

theorem valida (ht : Tam I) (hd : dobles I) : (red e σ).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,exterior e σ,?_⟩
  · intro i hi
    rw [show (red e σ).dirs i = I ⟨i,hi⟩ from direccion e σ ⟨i,hi⟩]
    exact ht _
  · intro i hi
    change 3 ≤ i at hi
    simp [red,not_lt.mpr hi]
  · intro k hk
    change k < (llenas I).card at hk
    simp [red,hk]
  · intro k hk
    change (llenas I).card ≤ k at hk
    simp [red,not_lt.mpr hk]
  · intro F hF
    cases hF
  · intro a ha
    rcases casos e σ hd a ha with ⟨k,t,rfl|rfl⟩ | ⟨i,j,F,hi,hj,hn,hF,rfl⟩
    · rw [parte,regresaExacta]
      exact ⟨(tieneS e σ _ _).mpr (esta e _ _),rfl,by simp [S,N],rfl⟩
    · rw [regresaExacta,parte]
      exact ⟨tieneN e σ _ _,rfl,by simp [S,N],rfl⟩
    · rw [directa e σ hi hj hn hF,directa e σ hj hi hn.symm hF]
      exact ⟨(tieneS e σ _ _).mpr hj,rfl,fun h => hn (Fin.ext (Puerto.sitio.inj h).1.symm),rfl⟩
  · intro a ha _
    rcases casos e σ hd a ha with ⟨k,t,rfl|rfl⟩ | ⟨i,j,F,hi,hj,hn,hF,rfl⟩
    · rw [parte]
      exact ⟨(familia e σ k).symm,by simp [S,Puerto.esNudo]⟩
    · rw [regresaExacta]
      exact ⟨familia e σ k,by simp [S,Puerto.esNudo]⟩
    · rw [directa e σ hi hj hn hF]
      exact ⟨rfl,by simp [S,Puerto.esNudo]⟩

theorem centro (ht : Tam I) : (llenas I).Nonempty := by
  have hu : (univ : Finset Fam).card = 4 := by decide
  have hc (A B : Finset Fam) : A.card + B.card ≤ 4 + (A ∩ B).card := by
    have h := (card_le_card (subset_univ (A ∪ B))).trans hu.le
    have := card_union_add_card_inter A B
    omega
  have hx : 0 < ((I 0 ∩ I 1) ∩ I 2).card := by
    have h₀ := ht 0
    have h₁ := ht 1
    have h₂ := ht 2
    have h₃ := hc (I 0) (I 1)
    have h₄ := hc (I 0 ∩ I 1) (I 2)
    omega
  obtain ⟨F,hF⟩ := card_pos.mp hx
  obtain ⟨hab,hc'⟩ := mem_inter.mp hF
  obtain ⟨ha,hb⟩ := mem_inter.mp hab
  refine ⟨F,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc'

theorem conexa (ht : Tam I) (hd : dobles I) : (red e σ).Conexo := by
  obtain ⟨F,hF⟩ := centro ht
  let k₀ := e.symm ⟨F,hF⟩
  refine ⟨⟨_,tieneN e σ k₀ 0⟩,?_⟩
  rintro T hc ⟨p,hp,hz⟩ q hq
  have une (k : K I) (i : Fin 3) : Vertice.nudo k ∈ T ↔ Vertice.sitio i ∈ T := by
    constructor
    · intro h
      have hh := hc _ (tieneN e σ k ((σ k).symm i)) h
      rw [parte,Equiv.apply_symm_apply] at hh
      exact hh
    · intro h
      have hh := hc _ ((tieneS e σ i (e k).val).mpr (esta e k i)) h
      rw [regresa] at hh
      exact hh
  have todos (a : Puerto) (ha : a ∈ (red e σ).Puertos) :
      a.vertice ∈ T ↔ Vertice.nudo k₀ ∈ T := by
    rcases casos e σ hd a ha with ⟨k,t,rfl|rfl⟩ | ⟨i,_,_,_,_,_,_,rfl⟩
    · exact (une k 0).trans (une k₀ 0).symm
    · exact (une k₀ (σ k t)).symm
    · exact (une k₀ i).symm
  exact (todos q hq).mpr ((todos p hp).mp hz)

theorem sinLibres : (red e σ).f = 0 := by
  rw [Diagrama.f,card_eq_zero]
  apply Finset.eq_empty_of_forall_not_mem
  intro k hk
  obtain ⟨hm,hn⟩ := mem_filter.mp hk
  let u : K I := ⟨k,mem_range.mp hm⟩
  apply hn
  refine ⟨0,(e u).val,((σ u).symm 0).val,show 0 < 3 by decide,?_,rfl,regresa e σ u 0⟩
  exact ((sitio_mem _ _ _).mp ((tieneS e σ 0 _).mpr (esta e u 0))).2

theorem sinCampos : (red e σ).k = 0 := by
  rw [Diagrama.k,card_eq_zero]
  apply Finset.eq_empty_of_forall_not_mem
  intro a ha
  have ht : Tipo.identidad = Tipo.campo := (mem_filter.mp ha).2.1
  cases ht

theorem unida (i j : Fin 3) (hne : i ≠ j) (F : Fam) (hi : F ∈ I i) (hj : F ∈ I j) :
    (red e σ).Unido F i j := by
  refine ⟨i.isLt,j.isLt,by rwa [direccion],by rwa [direccion],rfl,rfl,?_⟩
  by_cases h : F ∈ llenas I
  · let k := e.symm ⟨F,h⟩
    have hh (l : Fin 3) : (red e σ).par (S l F) = N k ((σ k).symm l) := by
      have he : (e k).val = F := by simp [k]
      have hn := regresa e σ k l
      rwa [he] at hn
    exact Or.inr ⟨k,((σ k).symm i).val,((σ k).symm j).val,hh i,hh j⟩
  exact Or.inl (directa e σ hi hj hne h)

theorem admite (ht : Tam I) (hd : dobles I) : red e σ ∈ grupo := by
  have hq : (red e σ).q = 3 := rfl
  have hr : (red e σ).rango = 4 := by
    apply ReinasRealiza.Rango.saturado hq
    · intro i
      rw [direccion e σ i]
      have := ht i
      omega
    · intro i j hij F hi hj
      have hi' := (tieneS e σ i F).mp ((sitio_mem _ _ _).mpr ⟨i.isLt,hi⟩)
      have hj' := (tieneS e σ j F).mp ((sitio_mem _ _ _).mpr ⟨j.isLt,hj⟩)
      exact unida e σ i j hij F hi' hj'
  have h0 : (red e σ).xb = 0 := by simp [Diagrama.xb,red]
  have hv := valida e σ ht hd
  have hc := conexa e σ ht hd
  have hm := (ReinasTriple.Catalogo.rangoTres hq).2 hr
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,by omega⟩,hq⟩
  · refine ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr ⟨hv,hc,rfl,?_⟩
    norm_num [Diagrama.coste,hr,hq,sinLibres,sinCampos,h0]
  exact ⟨by rw [hq,sinCampos],hm,by omega,fun _ => sinLibres e σ⟩

theorem realizaRed (ht : Tam I) (hd : dobles I) : red e σ ∈ realiza I :=
  mem_filter.mpr ⟨admite e σ ht hd,direccion e σ⟩

theorem nudoLeido (h : red e σ ∈ realiza I) (k : K I) :
    orden h k = numera I (e k) := by
  change ReinasEnlace.Tres.etiqueta h k = _
  unfold ReinasEnlace.Tres.etiqueta
  apply congrArg (numera I)
  exact Subtype.ext (familia e σ k)

theorem puertosLeidos (h : red e σ ∈ realiza I) (k : K I) : ordenPuerto h k = σ k := by
  apply Equiv.ext
  intro t
  have hd := (mem_filter.mp h).1
  have hh : (red e σ).par (N k t) = S (ordenPuerto h k t) ((red e σ).fam k) :=
    (permuta hd (dentro h k)).choose_spec t
  rw [parte] at hh
  exact Fin.ext (Puerto.sitio.inj hh).1.symm

theorem numeraciones (ht : Tam I) (hd : dobles I) : Function.Surjective (codigo I) := by
  rintro ⟨α,β⟩
  let E : Lista I := α.trans (numera I).symm
  have h := realizaRed E β ht hd
  refine ⟨⟨red E β,h⟩,Prod.ext ?_ ?_⟩
  · change orden h = α
    apply Equiv.ext
    intro k
    rw [nudoLeido]
    exact (numera I).apply_symm_apply (α k)
  · exact funext (puertosLeidos E β h)

theorem porDirecciones (ht : Tam I) (hd : dobles I) :
    (realiza I).card = (llenas I).card.factorial * 6^(llenas I).card := by
  have he := Fintype.card_congr (Equiv.ofBijective (codigo I) ⟨determina I,numeraciones ht hd⟩)
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,show Nat.factorial 3 = 6 by decide] using he

theorem tamDireccion (f : Fin 3 → Option Fam) : Tam (direcciones f) := by
  intro i
  change (repone (f i)).card = 3 ∨ (repone (f i)).card = 4
  cases f i with
  | none => decide
  | some F => cases F <;> decide

theorem lectura (f : Fin 3 → Option Fam) : ausencias (direcciones f) = f := by
  funext i
  change omite (repone (f i)) = f i
  cases f i with
  | none => decide
  | some F => cases F <;> decide

theorem todosPerfiles (p : ℕ × ℕ) : (perfiles p).image ausencias = opciones p := by
  refine Subset.antisymm (admisibles p) ?_
  intro f hf
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hf
  let E := (numera (direcciones f)).symm
  let β : Puertas (direcciones f) := fun _ => Equiv.refl _
  have hr := realizaRed E β (tamDireccion f) hd
  have hc := (indice hr).trans hs
  refine mem_image.mpr ⟨direcciones f,?_,lectura f⟩
  exact mem_image.mpr ⟨red E β,mem_filter.mpr ⟨(mem_filter.mp hr).1,hc⟩,funext (direccion E β)⟩

theorem fibraCompleta {p : ℕ × ℕ} (hp : I ∈ perfiles p) :
    (fibra p I).card = p.1.factorial * 6^p.1 := by
  obtain ⟨D,hD,he⟩ := mem_image.mp hp
  obtain ⟨hd,hc⟩ := mem_filter.mp hD
  have hr : D ∈ realiza I := mem_filter.mpr ⟨hd,by rw [← he]; exact fun _ => rfl⟩
  have hm := (indice hr).symm.trans hc
  have heq : fibra p I = realiza I := by
    ext d
    constructor
    · intro h
      obtain ⟨hk,hv⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_filter.mp hk).1,?_⟩
      rw [← hv]
      exact fun _ => rfl
    · intro h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,(indice h).trans hm⟩,funext hb⟩
  have ht : Tam I := by
    rw [← recupera hp]
    exact tamDireccion _
  have hk : (llenas I).card = p.1 := congrArg Prod.fst hm
  rw [heq,porDirecciones ht (tieneDos hr),hk]

/-- Las ordenaciones de los nudos y las de cada terna de puertos
son independientes y agotan la fibra del perfil de sitios. -/
theorem exacta (p : ℕ × ℕ) :
    cantidad p = (opciones p).card * p.1.factorial * 6^p.1 := by
  have hc := card_image_of_injOn (inyeccion p)
  rw [todosPerfiles] at hc
  rw [desglosa,sum_congr rfl (fun J (hi : J ∈ perfiles p) => fibraCompleta hi),
    sum_const,smul_eq_mul,hc,mul_assoc]

end Trabajo
end
end ReinasRealiza.Inversa
