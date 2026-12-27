import ReinasFisica

/-! Sector de un sitio. El precio de cada diagrama se reduce a las
familias de sus puertos. Para el par de ejes la anulación es local. -/
namespace ReinasEtiquetas.Ejes
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia
open ReinasRecorte hiding orienta
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasInserta ReinasDiscos
open ReinasFibras.Insercion hiding indicador
open ReinasMetas.Exterior hiding sitio
open ReinasRefina ReinasRamas
open ReinasMascara (cuatro cardCuatro)
open ReinasTerna.Puerto (entrada orienta)
open ReinasRetorno.Marca (indices lineas masaEje)
open ReinasFisica ReinasFisica.UnSitio
open ReinasFisica.Ordinarios (sitio natural arco signo par)
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 800000
set_option maxRecDepth 2600

variable {D : Diagrama} {v a : Puerto} {n s J p : ℕ} {L R C U : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ} {u : Fin n × Fin n}
    (Y : DatosRama n s J p b B K r U L R C w)

theorem fijado (s : ℕ) (L : Finset ℕ) (h : Forma D) (u : Fin n × Fin n)
    (ha : a ∈ D.Puertos) :
    let T := tablero n s L
    D.lineaP T (fun _ => u) (indices (T:=T) D u) 0 a = sitio u (D.famP a) := by
  intro T
  have hn := sinMarca h ha
  cases a with
  | marca => contradiction
  | sitio i F =>
    rw [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp ha).1]
    rfl
  | nudo k t =>
    rw [Diagrama.lineaP,dif_pos ((nudo_mem _ _ _).mp ha).1]
    rfl

include Y in
theorem escala (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) (F G : Fam) :
    (s:ℂ) * d n s R C (sitio u F) (sitio u G) = par (natural F) (natural G) :=
  (Ordinarios.escala Y _ _).trans (Ordinarios.canonico Y
    (Ordinarios.vive Y hu F) (Ordinarios.vive Y hu G))

include Y in
theorem precioArco (h : Forma D) (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (ha : a ∈ D.primeros) :
    let T := tablero n s L
    (if D.tipo a = .campo then (s:ℂ) else 1) *
      entrada T D (fun _ => u) (indices (T:=T) D u) 0 a (d n s R C) = arco D a := by
  intro T
  have hp := (mem_filter.mp ha).1
  have hb := (v_par h.valida hp).1
  have hx := fijado s L h u hp
  have hy := fijado s L h u hb
  cases ht : D.tipo a with
  | identidad =>
    have hf := (v_ident h.valida hp ht).1
    cases ha : a.esNudo <;> cases hb : (D.par a).esNudo <;>
      simp [entrada,orienta,Diagrama.entrada,arco,signo,delta,ht,ha,hb,T,hx,hy,hf]
  | campo =>
    have he := escala Y hu (D.famP a) (D.famP (D.par a))
    have hr := (escala Y hu (D.famP (D.par a)) (D.famP a)).trans (Ordinarios.simetria _ _)
    cases ha : a.esNudo <;> cases hb : (D.par a).esNudo <;>
      simp only [entrada,orienta,arco,signo,ht,ha,hb,if_true,T,hx,hy,neg_one_mul,mul_neg,he,hr,one_mul]

theorem principal (s : ℕ) (L : Finset ℕ) (h : Forma D) (hv : v ∈ enlaces D)
    (u : Fin n × Fin n) (M : Finset ℕ) :
    let T := tablero n s L
    entrada T D (fun _ => u) (indices (T:=T) D u) 0 v (indicador n M) =
      indicador n M (sitio u (D.famP v)) (sitio u (D.famP (D.par v))) * signo D v := by
  intro T
  obtain ⟨hp,ht,_⟩ := mem_filter.mp hv
  have hx := fijado s L h u hp
  have hy := fijado s L h u (v_par h.valida hp).1
  have hi (x y) : indicador n M y x = indicador n M x y := by
    by_cases he : x = y
    · rw [he]
    by_cases hx : x ∈ soporte n M <;> by_cases hy : y ∈ soporte n M <;>
      simp [indicador,hx,hy,he,Ne.symm he]
  cases ha : v.esNudo <;> cases hb : (D.par v).esNudo <;>
    simp only [entrada,orienta,signo,ht,ha,hb,T,hx,hy,
      hi (sitio u (D.famP v)) (sitio u (D.famP (D.par v)))] <;> ring

def anclado (D : Diagrama) (v : Puerto) :=
  signo D v * ∏ a ∈ D.primeros.erase v, arco D a

theorem sencillo (h : Forma D) (hf : D.f = 0) (hv : v ∈ enlaces D) :
    ((D.primeros.erase v).filter (fun a => D.tipo a = .campo)).card = 1 := by
  have he : (D.primeros.erase v).filter (fun a => D.tipo a = .campo) = (enlaces D).erase v := by
    ext a
    simp only [Diagrama.primeros,enlaces,mem_filter,mem_erase]
    tauto
  rw [he,card_erase_of_mem hv,show (enlaces D).card = D.k from rfl,cantidad h,hf]

include Y in
theorem precioFijo (h : Forma D) (hf : D.f = 0) (hv : v ∈ enlaces D)
    (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) (M : Finset ℕ) :
    (s:ℂ) * baseFija s L R C D v u M =
      indicador n M (sitio u (D.famP v)) (sitio u (D.famP (D.par v))) * anclado D v := by
  let T := tablero n s L
  let l := indices (T:=T) D u
  have hl : l ∈ lineas T D := by
    refine Fintype.mem_piFinset.mpr fun k => ?_
    exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (sitio u (D.fam k))).mpr
      (Ordinarios.vive Y hu (D.fam k))
  have he : (∏ a ∈ D.primeros.erase v, if D.tipo a = .campo then (s:ℂ) else 1) = (s:ℂ) := by
    rw [← prod_filter,prod_const,sencillo h hf hv,pow_one]
  have hp : (s:ℂ) * (∏ a ∈ D.primeros.erase v,
      entrada T D (fun _ => u) l 0 a (d n s R C)) =
      ∏ a ∈ D.primeros.erase v, arco D a := by
    conv_lhs => lhs; rw [← he]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ ha => precioArco Y h hu (mem_of_mem_erase ha)
  dsimp only [baseFija]
  rw [if_pos hl,principal s L h hv u M,mul_left_comm,hp,anclado,mul_assoc]

include Y in
theorem masa (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) (F G : Fam) :
    let T := tablero n s L
    masaEje (T.lineas F) F (soporte n R) (soporte n C) s (T.linea G u) =
      par (natural F) (natural G) := by
  intro T
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  apply mul_left_cancel₀ hs
  have he (l) (hl : l ∈ T.lineas F) :
      (s:ℂ) * d n s R C (F,l) (T.linea G u) = par (natural F) (natural G) :=
    (Ordinarios.escala Y (F,l) (sitio u G)).trans (Ordinarios.canonico Y
      ((Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (F,l)).mp hl) (Ordinarios.vive Y hu G))
  rw [← ReinasRetorno.Marca.sumaEje,mul_sum]
  change (∑ l ∈ T.lineas F, (s:ℂ) * d n s R C (F,l) (T.linea G u)) = _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  by_cases hf : Extremos.eje F
  · rw [show (T.lineas F).card = s from Ordinarios.tamEje Y F hf]
  have h' : F ≠ .R ∧ F ≠ .C := not_or.mp hf
  simp [natural,h'.1,h'.2,Ordinarios.par]

def suelto (D : Diagrama) (v : Puerto) : ℂ :=
  ∑ F ∈ restante D v, -par (natural (D.fam 0)) (natural F) * (3/4)

include Y in
theorem precioLibre (h : Suelto D v)
    (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) (M : Finset ℕ) :
    (s:ℂ) * baseLibre s L R C D v u M =
      indicador n M (sitio u (D.famP v)) (sitio u (D.famP (D.par v))) * suelto D v := by
  let T := tablero n s L
  let x := D.lineaP T (fun _ => u) (fun _ => 0) 0
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  have hd : (s:ℂ) * diagonal s = 3 / 4 := by
    unfold diagonal
    push_cast
    field_simp
    ring
  have hp (a) (ha : ∃ F, a = Puerto.sitio 0 F) : x a = sitio u (D.famP a) := by
    obtain ⟨F,rfl⟩ := ha
    have hq : 0 < D.q := by rw [h.uno]; decide
    simp only [x,Diagrama.lineaP,dif_pos hq]
    rfl
  obtain ⟨F,_,G,_,_,hF,hG⟩ := dosSitios h
  dsimp only [x,T] at hp
  dsimp only [baseLibre]
  rw [hp v ⟨F,hF⟩,hp (D.par v) ⟨G,hG⟩,mul_left_comm,mul_sum]
  unfold suelto
  refine congrArg (_ * ·) (sum_congr rfl fun H _ => ?_)
  rw [masa Y hu,mul_left_comm,hd]

def peso (D : Diagrama) (v : Puerto) : ℂ :=
  (if D.m = 0 then (1:ℂ) else 1/3) * (if D.f = 0 then anclado D v else suelto D v)

include Y in
theorem escalaPrecio (h : Forma D) (hv : v ∈ permitidos D)
    (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) (M : Finset ℕ) :
    (s:ℂ) * estructura s L R C D v u M =
      indicador n M (sitio u (D.famP v)) (sitio u (D.famP (D.par v))) * peso D v := by
  rw [estructura,peso,mul_left_comm]
  by_cases hf : D.f = 0
  · rw [if_pos hf,if_pos hf,precioFijo Y h hf (mem_filter.mp hv).1 hu M,mul_left_comm]
  rw [if_neg hf,if_neg hf,precioLibre Y ⟨h,hf,hv⟩ hu M,mul_left_comm]

section Axial

theorem hayDiagonal (h : Forma D) :
    ∃ F ∈ D.dirs 0, ¬ Extremos.eje F := by
  by_contra! he
  have hs : D.dirs 0 ⊆ ({Fam.R,Fam.C} : Finset Fam) := by
    intro F hF
    rw [mem_insert,mem_singleton]
    exact he F hF
  have hu := card_le_card hs
  have hq := h.uno
  have hc := v_card h.valida (i:=0) (by omega)
  have h₂ : ({Fam.R,Fam.C} : Finset Fam).card = 2 := by decide
  omega

/-- Una identidad en una diagonal obliga a que los demás puertos
del mismo nudo sean de campo. Sólo hay un sitio de esa familia. -/
theorem segundo (h : Forma D) {k t : ℕ} {F : Fam}
    (hk : k < D.m) (hf : D.fam k = F)
    (he : D.par (.sitio 0 F) = .nudo k t) :
    ∃ t', Puerto.nudo k t' ∈ D.Puertos ∧ D.tipo (.nudo k t') = .campo := by
  let r := if t = 0 then 1 else 0
  have hn : r ≠ t := by unfold r; split <;> omega
  have hu := v_puertos h.valida hk
  have hp := (nudo_mem D k r).mpr ⟨hk,by unfold r; split <;> omega⟩
  refine ⟨r,hp,?_⟩
  cases ht : D.tipo (.nudo k r) with
  | campo => rfl
  | identidad =>
    obtain ⟨hb,hi,_,_⟩ := v_par h.valida hp
    obtain ⟨hg,hno⟩ := v_ident h.valida hp ht
    have hm := sinMarca h hb
    cases ha : D.par (.nudo k r) with
    | marca => contradiction
    | nudo => simp [ha,Puerto.esNudo] at hno
    | sitio j G =>
      rw [ha] at hb hi hg
      have hj := ((sitio_mem D j G).mp hb).1
      have hq := h.uno
      have hg' : G = D.fam k := hg
      rw [show j = 0 by omega,hg',hf,he] at hi
      exact (hn (Puerto.nudo.inj hi).2.symm).elim

theorem campoDiagonal (h : Forma D) :
    ∃ a ∈ D.Puertos, D.tipo a = .campo ∧ ¬ Extremos.eje (D.famP a) := by
  obtain ⟨F,hF,hn⟩ := hayDiagonal h
  have hq := h.uno
  have hp := (sitio_mem D 0 F).mpr ⟨by omega,hF⟩
  cases ht : D.tipo (.sitio 0 F) with
  | campo => exact ⟨_,hp,ht,hn⟩
  | identidad =>
    obtain ⟨hb,_,hne,_⟩ := v_par h.valida hp
    have hg := (v_ident h.valida hp ht).1
    have hm := sinMarca h hb
    cases he : D.par (.sitio 0 F) with
    | marca => contradiction
    | sitio j G =>
      rw [he] at hb hg
      have hj := ((sitio_mem D j G).mp hb).1
      have hg' : G = F := hg
      exact (hne (by rw [he,hg',show j = 0 by omega])).elim
    | nudo k t =>
      rw [he] at hb hg
      have hk := ((nudo_mem D k t).mp hb).1
      have hf : D.fam k = F := hg
      obtain ⟨t',hp',ht'⟩ := segundo h hk hf he
      exact ⟨_,hp',ht',by simpa only [Diagrama.famP,hf] using hn⟩

theorem sinArco {F : Fam} (h : ¬ Extremos.eje F) (G : Fam) :
    par (natural F) (natural G) = 0 := by
  have hn : F ≠ .R ∧ F ≠ .C := not_or.mp h
  simp [natural,hn.1,hn.2,Ordinarios.par]

theorem ancladoNulo (h : Forma D) (hv : Extremos.eje (D.famP v))
    (hw : Extremos.eje (D.famP (D.par v))) : anclado D v = 0 := by
  obtain ⟨p,hp,ht,hn⟩ := campoDiagonal h
  obtain ⟨a,ha,he⟩ := menor h hp
  have hv' : a ≠ v := by
    intro hx
    rcases he with he|he
    · exact hn (by rw [← he,hx]; exact hv)
    · exact hn (by rw [← he,hx]; exact hw)
  have hz : arco D a = 0 := by
    unfold arco
    rcases he with he|he
    · rw [he,if_pos ht,sinArco hn,mul_zero]
    · have ht' := (v_par h.valida (mem_filter.mp ha).1).2.2.2
      rw [he] at ht'
      rw [if_pos (ht'.symm.trans ht),he,Ordinarios.simetria,sinArco hn,mul_zero]
  rw [anclado,prod_eq_zero (mem_erase.mpr ⟨hv',ha⟩) hz,mul_zero]

theorem libreNulo (h : Suelto D v) (hv : Extremos.eje (D.famP v))
    (hw : Extremos.eje (D.famP (D.par v))) : suelto D v = 0 := by
  obtain ⟨F,_,G,_,hne,hF,hG⟩ := dosSitios h
  rw [hF] at hv
  rw [hG] at hw
  have hx : F = .R ∨ F = .C := hv
  have hy : G = .R ∨ G = .C := hw
  refine sum_eq_zero fun H hH => ?_
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hH
  have hn : ¬ Extremos.eje H := by
    rw [hF] at h₁
    rw [hG] at h₂
    intro he
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      rcases he with rfl|rfl <;> contradiction
  rw [Ordinarios.simetria,sinArco hn,neg_zero,zero_mul]

theorem nuloPorEjes (h : Forma D) (hv : v ∈ permitidos D)
    (he : Extremos.eje (D.famP v)) (he' : Extremos.eje (D.famP (D.par v))) :
    peso D v = 0 := by
  unfold peso
  by_cases hf : D.f = 0
  · rw [if_pos hf,ancladoNulo h he he',mul_zero]
  rw [if_neg hf,libreNulo ⟨h,hf,hv⟩ he he',mul_zero]

end Axial

section Contacto

theorem enPunto (s : ℕ) (L R C : Finset ℕ) (i j : Fin n) (M : Finset ℕ) :
    contacto n s L R C (cuatro i j) M = coeficiente s L R C (i,j) M := by
  unfold contacto
  rw [sum_eq_single_of_mem (i,j) (mem_univ _),if_pos rfl]
  rintro ⟨p,q⟩ _ h
  refine if_neg fun he => h ?_
  change cuatro i j = cuatro p q at he
  have hx := enCasilla s L (i,j) .R
  have hy := enCasilla s L (i,j) .C
  change sitio (i,j) .R ∈ soporte n (cuatro i j) at hx
  change sitio (i,j) .C ∈ soporte n (cuatro i j) at hy
  rw [he,nombresCasilla] at hx hy
  simp [Ordinarios.sitio,idx] at hx hy
  have hx' : i = p := Fin.ext hx
  have hy' : j = q := Fin.ext hy
  rw [hx',hy']

include Y in
theorem contactoFamilias (i j : Fin n) (hu : cuatro i j ∈ fibrasFila (catalogo n U) L)
    (M : Finset ℕ) :
    contacto n s L R C (cuatro i j) M =
      ∑ D ∈ lista Ordinarios.referencia, ∑ v ∈ permitidos D,
        indicador n M (sitio (i,j) (D.famP v)) (sitio (i,j) (D.famP (D.par v))) * peso D v := by
  rw [enPunto,coeficiente,mul_sum]
  refine sum_congr (listaUnica _ _) fun D hD => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v hv => escalaPrecio Y (u:=(i,j)) (formaLista hD) hv hu M

theorem enPar (i j : Fin n) (x : Linea) (hx : x ∈ soporte n {i.val,n+j.val}) :
    Extremos.eje x.1 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  rw [Extremos.eje]
  rw [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · simp [nombre,i.isLt]
  · simp [nombre,show ¬ n + j.val < n by omega,show n + j.val < 2*n by omega]

include Y in
/-- Cada sumando del contacto con el par de ejes es nulo. -/
theorem parNulo (i j : Fin n) (hu : cuatro i j ∈ fibrasFila (catalogo n U) L) :
    contacto n s L R C (cuatro i j) {i.val,n+j.val} = 0 := by
  rw [contactoFamilias Y i j hu]
  refine sum_eq_zero fun D hD => sum_eq_zero fun v hv => ?_
  unfold indicador
  split
  · rename_i he
    rw [nuloPorEjes (formaLista hD) hv (enPar i j _ he.1) (enPar i j _ he.2.1),mul_zero]
  · exact zero_mul _

def importe (D : Diagrama) (v : Puerto) :=
  if D.famP v = D.famP (D.par v) then (0:ℂ) else peso D v

def constante := ∑ D ∈ lista Ordinarios.referencia, ∑ v ∈ permitidos D, importe D v

theorem misma (u : Fin n × Fin n) (F G : Fam) :
    sitio u F = sitio u G ↔ F = G :=
  ⟨fun h => congrArg Prod.fst h,fun h => by rw [h]⟩

include Y in
theorem completo (i j : Fin n) (hu : cuatro i j ∈ fibrasFila (catalogo n U) L) :
    contacto n s L R C (cuatro i j) (cuatro i j) = constante := by
  rw [contactoFamilias Y i j hu]
  have he (F : Fam) : sitio (i,j) F ∈ soporte n (cuatro i j) := enCasilla s L (i,j) F
  unfold constante
  refine sum_congr rfl fun D _ => sum_congr rfl fun v _ => ?_
  by_cases hn : D.famP v = D.famP (D.par v) <;>
    simp [indicador,importe,he,Ne,misma,hn]

end Contacto

section Multiplicidades

/-- En el caso libre sólo hay una elección del enlace. El nudo vale
un tercio y su retorno vale tres cuartos después de extraer la escala. -/
theorem cubico (h : Suelto D v) {F : Fam} (hf : restante D v = {F}) :
    (∑ a ∈ permitidos D, importe D a) =
      -par (natural (D.fam 0)) (natural F) / 4 := by
  obtain ⟨G,_,H,_,hne,hG,hH⟩ := dosSitios h
  have hn : D.famP v ≠ D.famP (D.par v) := by
    rw [hH,hG]
    exact hne
  have hm : D.m ≠ 0 := by rw [(cuenta h).1]; decide
  rw [unaEleccion h,sum_singleton,importe,if_neg hn,peso,if_neg hm,if_neg h.libre,
    suelto,hf,sum_singleton]
  ring

theorem sitioUnico (h : Forma D) (hm : D.m = 0) (ha : a ∈ D.Puertos) :
    a = Puerto.sitio 0 (D.famP a) := by
  have hn := sinMarca h ha
  have hq := h.uno
  cases a with
  | marca => contradiction
  | nudo k t => have hk := ((nudo_mem D k t).mp ha).1; omega
  | sitio i F =>
    have hi := ((sitio_mem D i F).mp ha).1
    rw [show i = 0 by omega]
    rfl

theorem sinNudo (h : Forma D) (hm : D.m = 0) (ha : a ∈ D.primeros) :
    D.tipo a = .campo ∧ D.famP a ≠ D.famP (D.par a) ∧ signo D a = 1 := by
  have hp := (mem_filter.mp ha).1
  obtain ⟨hb,_,hn,_⟩ := v_par h.valida hp
  have he := sitioUnico h hm hp
  have he' := sitioUnico h hm hb
  have hf : D.famP a ≠ D.famP (D.par a) := by
    intro e
    exact hn (he'.trans ((congrArg (Puerto.sitio 0) e.symm).trans he.symm))
  have ht : D.tipo a = .campo := by
    cases ht : D.tipo a with
    | campo => rfl
    | identidad => exact (hf (v_ident h.valida hp ht).1.symm).elim
  have ha' : a.esNudo = false := by rw [he]; rfl
  have hb' : (D.par a).esNudo = false := by rw [he']; rfl
  exact ⟨ht,hf,by simp only [signo,ht,ha',hb']⟩

theorem axialDistinto {F G : Fam} (h : F ≠ G) :
    par (natural F) (natural G) =
      if Extremos.eje F ∧ Extremos.eje G then -(1/4) else 0 := by
  cases F <;> cases G <;> simp [natural,Ordinarios.par,Extremos.eje] at h ⊢

/-- Sin nudo, de los dos enlaces uno es la inserción y el otro
contribuye exactamente un cuarto negativo si une los dos ejes. -/
theorem cuartico (h : Forma D) (hm : D.m = 0) (hv : v ∈ permitidos D) :
    ∃ a, D.primeros.erase v = {a} ∧ importe D v =
      if Extremos.eje (D.famP a) ∧ Extremos.eje (D.famP (D.par a)) then -(1/4) else 0 := by
  have hf : D.f = 0 := by
    rcases formas h with h|h
    · exact h.2.1
    · omega
  obtain ⟨hp,_,ho⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨_,hne,hs⟩ := sinNudo h hm (mem_filter.mpr ⟨hp,ho⟩ : v ∈ D.primeros)
  have hc := sencillo h hf (mem_filter.mp hv).1
  have he : (D.primeros.erase v).filter (fun a => D.tipo a = .campo) = D.primeros.erase v :=
    filter_true_of_mem (fun _ ha => (sinNudo h hm (mem_of_mem_erase ha)).1)
  rw [he] at hc
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  have ha' : a ∈ D.primeros.erase v := by rw [ha]; simp
  obtain ⟨ht,hn,hs'⟩ := sinNudo h hm (mem_of_mem_erase ha')
  refine ⟨a,ha,?_⟩
  rw [importe,if_neg hne,peso,if_pos hm,if_pos hf,anclado,hs,ha,prod_singleton,arco,
    if_pos ht,hs',one_mul,one_mul,one_mul,axialDistinto hn]

end Multiplicidades

end Trabajo
end
end ReinasEtiquetas.Ejes
