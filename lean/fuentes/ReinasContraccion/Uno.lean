import ReinasContraccion.Marcada

/-! B5. Un sitio y una marca. Se designa la familia F conectada a la
marca y se eligen dos de las otras tres familias para el lazo de campo.
El orden de sus puertos hace que cada lazo figure una vez. -/
namespace ReinasContraccion.Uno
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasRamas ReinasFisica ReinasDiscos ReinasInserta
open ReinasMetas.Puertos (Clave llaves buenas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3000

def otras : Fam → Fin 3 → Fam
  | .R => ![.C,.D,.A]
  | .C => ![.R,.D,.A]
  | .D => ![.R,.C,.A]
  | .A => ![.R,.C,.D]

def Y (t : Fin 3) (F : Fam) := otras F (if t.val = 0 then 1 else 0)
def Z (t : Fin 3) (F : Fam) := otras F (if t.val = 2 then 1 else 2)
def x := Puerto.sitio 0
def y (t : Fin 3) (F : Fam) := x (Y t F)
def z (t : Fin 3) (F : Fam) := x (Z t F)
def punta (F : Fam) := if F = .R then x F else Puerto.marca
def terna (t : Fin 3) (F : Fam) : Finset Fam := {F,Y t F,Z t F}

def red (t : Fin 3) (F G : Fam) (a : Tipo) : Diagrama :=
  ⟨1, fun i => if i = 0 then terna t F else ∅, 0, fun _ => .R, fun _ => 0, some G,
    fun p => if p = .marca then x F else if p = x F then .marca else
      if p = y t F then z t F else if p = z t F then y t F else p,
    fun p => if p = .marca ∨ p = x F then a else
      if p = y t F ∨ p = z t F then .campo else .identidad⟩

theorem elige : ∀ F B H : Fam, F ≠ B → F ≠ H → (x B).orden < (x H).orden →
    ∃ t : Fin 3, Y t F = B ∧ Z t F = H := by decide

theorem unica : ∀ (F : Fam) (t u : Fin 3), terna t F = terna u F → t = u := by decide

variable (t : Fin 3) (F G : Fam) (a : Tipo)

theorem tres : (terna t F).card = 3 := by cases F <;> fin_cases t <;> decide

theorem distintos :
    x F ≠ y t F ∧ x F ≠ z t F ∧ y t F ≠ z t F ∧
    (y t F).orden < (z t F).orden ∧
    ((x F).orden < Puerto.marca.orden ↔ F = .R) ∧
    (Puerto.marca.orden < (x F).orden ↔ F ≠ .R) := by
  cases F <;> fin_cases t <;> decide

theorem puertos : (red t F G a).Puertos = {Puerto.marca, x F, y t F, z t F} := by
  simp only [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,
    Diagrama.puertosMarca,red,range_zero,biUnion_empty,range_one,singleton_biUnion,
    union_empty,Option.isSome_some,if_true,terna]
  cases F <;> fin_cases t <;> decide

theorem tablas :
    (red t F G a).par .marca = x F ∧ (red t F G a).par (x F) = .marca ∧
    (red t F G a).par (y t F) = z t F ∧ (red t F G a).par (z t F) = y t F ∧
    (red t F G a).tipo .marca = a ∧ (red t F G a).tipo (x F) = a ∧
    (red t F G a).tipo (y t F) = .campo ∧ (red t F G a).tipo (z t F) = .campo := by
  obtain ⟨h1,h2,h3,_⟩ := distintos t F
  have hm : x F ≠ .marca := by simp [x]
  have hm' : y t F ≠ .marca := by simp [y,x]
  have hm'' : z t F ≠ .marca := by simp [z,x]
  simp [red,h1.symm,h2.symm,h3.symm,hm,hm',hm'']

theorem primeros : (red t F G a).primeros = {punta F, y t F} := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := distintos t F
  obtain ⟨hm,hx,hy,hz,_⟩ := tablas t F G a
  rw [Diagrama.primeros,puertos]
  simp only [filter_insert,filter_singleton,hm,hx,hy,hz,h4,h5,h6,punta,not_lt.mpr h4.le]
  by_cases ht : F = .R <;> simp [ht]

theorem primero : ReinasTerna.Puerto.primero (red t F G a) = punta F := by
  simp only [ReinasTerna.Puerto.primero,(tablas t F G a).1,(distintos t F).2.2.2.2.2,punta]
  by_cases h : F = .R <;> simp [h]

theorem separado : punta F ≠ y t F := by
  unfold punta
  split
  · exact (distintos t F).1
  · simp [y,x]

theorem valido (h : G = .R ∨ G = .C) (he : a = .identidad → F = G) :
    (red t F G a).Valido := by
  obtain ⟨hm,hx,hy,hz,km,kx,ky,kz⟩ := tablas t F G a
  obtain ⟨_,_,h3,_⟩ := distintos t F
  refine ⟨?_,?_,fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ => ⟨rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro i hi
    have : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    exact .inl (tres t F)
  · intro i hi
    change 1 ≤ i at hi
    simp [red,show i ≠ 0 by omega]
  · intro i hi; cases Option.some.inj (show some G = some i from hi); exact h
  · rw [puertos]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      simp [hm,hx,hy,hz,km,kx,ky,kz,h3,h3.symm,show x F ≠ .marca by simp [x],
        show Puerto.marca ≠ x F by simp [x]]
  · rw [puertos]
    intro p hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [red,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  · rw [puertos]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [km,kx,ky,kz,hm,hx]
    · intro ha; simp [Diagrama.famP,x,red,he ha,Puerto.esNudo]
    · intro ha; simp [Diagrama.famP,x,red,he ha,Puerto.esNudo]
    · simp
    · simp

theorem conexo : (red t F G a).Conexo := by
  obtain ⟨hm,hx,_⟩ := tablas t F G a
  unfold Diagrama.Conexo
  rw [puertos]
  refine ⟨⟨.marca,by simp⟩,?_⟩
  intro S f l p hp
  have f1 := f .marca (by simp)
  have f2 := f (x F) (by simp)
  rw [hm] at f1
  rw [hx] at f2
  simp only [mem_insert,mem_singleton] at hp l
  obtain ⟨q,hq,hqs⟩ := l
  have h0 : Vertice.sitio 0 ∈ S := by
    rcases hq with rfl|rfl|rfl|rfl
    · exact f1 hqs
    all_goals exact hqs
  rcases hp with rfl|rfl|rfl|rfl
  · exact f2 h0
  all_goals exact h0

theorem numeros : (red t F G a).k + (red t F G a).xb = 2 := by
  let D := red t F G a
  change D.k + D.xb = 2
  have he : D.k = (D.primeros.filter (fun p => D.tipo p = .campo)).card := by
    unfold Diagrama.k Diagrama.primeros
    rw [filter_filter]
    congr 1
    exact filter_congr fun _ _ => and_comm
  rw [he,Diagrama.xb]
  unfold D
  rw [primeros]
  have hn := separado t F
  have htp : (red t F G a).tipo (punta F) = a := by
    obtain ⟨_,_,_,_,m,u,_⟩ := tablas t F G a
    unfold punta; split <;> assumption
  obtain ⟨_,_,_,_,hm,_,hy,_⟩ := tablas t F G a
  have hum : (red t F G a).marca.isSome = true := rfl
  cases a <;> simp [filter_insert,filter_singleton,htp,hy,hn,hum,hm]

theorem admisible : ReinasTerna.Puerto.apto (red t F G a) := by
  refine ⟨by simp [Diagrama.f,red],congrArg (· + 1) (numeros t F G a),?_⟩
  intro i j
  have e : i = j := Fin.ext (by
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    omega)
  rw [e]
  exact mismo_refl _ _

theorem coste : (red t F G a).coste = 1 := by
  have hk := numeros t F G a
  rw [Diagrama.coste,Primera.rangoUno (D:=red t F G a) (show 1 ≤ 1 from le_rfl),
    (admisible t F G a).1,show (red t F G a).q = 1 from rfl]
  omega

theorem lazo : Nudos.lista (red t F G a) := by
  obtain ⟨_,_,hd,ho,_⟩ := distintos t F
  obtain ⟨_,_,hy,_,_,_,ky,_⟩ := tablas t F G a
  refine .inr (.inl ⟨rfl,rfl,tres t F,Y t F,?_,Z t F,?_,?_,?_,hy⟩)
  · simp [red,terna]
  · simp [red,terna]
  · exact fun h => hd (congrArg x h)
  · change y t F ∈ enlaces (red t F G a)
    rw [enlaces,mem_filter,puertos,ky,hy]
    exact ⟨by simp,rfl,ho⟩

def arma (u : Clave) := red u.1 u.2.1 u.2.2.1 u.2.2.2

theorem inyectiva : Function.Injective arma := by
  rintro ⟨t,F,G,a⟩ ⟨t',F',G',a'⟩ e
  change red t F G a = red t' F' G' a' at e
  have h1 : F = F' := by
    have h : x F = x F' := by rw [← (tablas t F G a).1,e,(tablas t' F' G' a').1]
    exact (Puerto.sitio.inj h).2
  have h2 : G = G' := Option.some.inj (congrArg Diagrama.marca e)
  have h3 : a = a' := by rw [← (tablas t F G a).2.2.2.2.1,e,(tablas t' F' G' a').2.2.2.2.1]
  subst F' G' a'
  have h4 : t = t' := unica F t t' (congrArg (fun d : Diagrama => d.dirs 0) e)
  rw [h4]

theorem realizado {u : Clave} (h : u ∈ buenas) : arma u ∈ Marcada.grupo 1 := by
  obtain ⟨t,F,G,a⟩ := u
  obtain ⟨hl,he⟩ := mem_filter.mp h
  have hg : G = .R ∨ G = .C := by
    simpa using (mem_product.mp (mem_product.mp (mem_product.mp hl).2).2).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,
    lazo t F G a⟩,Nat.zero_lt_one⟩,admisible t F G a⟩,rfl⟩
  exact ((sumasFinitas 1 Ordinarios.referencia).2.choose_spec.1 _).mpr
    ⟨valido t F G a hg he,conexo t F G a,by simp [arma,red],coste t F G a⟩

theorem completo {D : Diagrama} (hv : D.Valido) (hq : D.q = 1) (hm : D.m = 0)
    (hg : D.marca = some G) (hp : D.par .marca = x F)
    (ht : D.dirs 0 = terna t F) (hyz : D.par (y t F) = z t F)
    (hty : D.tipo (y t F) = .campo) :
    D = red t F G (D.tipo .marca) := by
  have he : D.Puertos = {Puerto.marca, x F, y t F, z t F} := by
    rw [← puertos t F G (D.tipo .marca)]
    simp [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,
      Diagrama.puertosMarca,hq,hm,ht,hg,red]
  have hm₀ : Puerto.marca ∈ D.Puertos := by rw [he];simp
  have hym : y t F ∈ D.Puertos := by rw [he];simp
  have hx := v_par hv hm₀
  rw [hp] at hx
  have hy := v_par hv hym
  rw [hyz] at hy
  obtain ⟨um,ux,uy,uz,km,kx,ky,kz⟩ := tablas t F G (D.tipo .marca)
  have hc : ∀ p : Puerto, D.par p = (red t F G (D.tipo .marca)).par p ∧
      D.tipo p = (red t F G (D.tipo .marca)).tipo p := by
    intro p
    by_cases ht : p ∈ D.Puertos
    · rw [he] at ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl
      · exact ⟨hp.trans um.symm,km.symm⟩
      · exact ⟨hx.2.1.trans ux.symm,hx.2.2.2.trans kx.symm⟩
      · exact ⟨hyz.trans uy.symm,hty.trans ky.symm⟩
      · exact ⟨hy.2.1.trans uz.symm,hy.2.2.2.trans (hty.trans kz.symm)⟩
    · have h := v_fuera hv ht
      rw [he] at ht
      simp only [mem_insert,mem_singleton,not_or] at ht
      simp [red,h.1,h.2,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]
  apply Diagrama.ext
  · exact hq
  · funext i
    by_cases h : i = 0
    · subst i; exact ht
    · simpa only [red,if_neg h] using (v_dirs hv (i:=i) (by omega))
  · exact hm
  · exact funext fun i => (v_norm hv (κ:=i) (by omega)).2
  · exact funext fun i => (v_norm hv (κ:=i) (by omega)).1
  · exact hg
  · exact funext fun p => (hc p).1
  · exact funext fun p => (hc p).2

theorem catalogo : Marcada.grupo 1 = buenas.image arma := by
  ext D
  constructor
  · intro h
    obtain ⟨h,hq⟩ := mem_filter.mp h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,hl⟩ := mem_filter.mp h
    obtain ⟨hv,_,hmk,_⟩ := ((sumasFinitas 1 Ordinarios.referencia).2.choose_spec.1 D).mp h
    rcases hl with ⟨h0,_⟩ | ⟨_,hm,h3,B,hb,H,hc,_,hen,hbc⟩ | ⟨h2,_⟩
    · omega
    swap
    · omega
    obtain ⟨G,hg⟩ := Option.ne_none_iff_exists'.mp hmk
    have hu := hv.2.2.2.2.1 _ hg
    have hp := ReinasRetorno.Marca.marcada hmk
    obtain ⟨hpar,hrev,hne,_⟩ := v_par hv hp
    have hmF : ∃ F ∈ D.dirs 0, D.par .marca = .sitio 0 F := by
      cases eq : D.par .marca with
      | marca => exact (hne eq).elim
      | nudo i j =>
        rw [eq] at hpar
        have hi := ((nudo_mem ..).mp hpar).1
        omega
      | sitio i F =>
        rw [eq] at hpar
        obtain ⟨hi,hf⟩ := (sitio_mem ..).mp hpar
        have : i = 0 := by omega
        subst i
        exact ⟨F,hf,rfl⟩
    obtain ⟨F,hf,hpf⟩ := hmF
    rw [hpf] at hrev
    obtain ⟨hb',hcampo,hlt⟩ := mem_filter.mp hen
    rw [hbc] at hlt
    have hcb := (v_par hv hb').2.1
    rw [hbc] at hcb
    have hfb : F ≠ B := by
      rintro rfl
      rw [hbc] at hrev
      contradiction
    have hfc : F ≠ H := by
      rintro rfl
      rw [hcb] at hrev
      contradiction
    obtain ⟨t,rfl,rfl⟩ := elige F B H hfb hfc hlt
    have ht : D.dirs 0 = terna t F := by
      symm
      refine eq_of_subset_of_card_le ?_ (by simp [tres,h3])
      intro K hk
      simp only [terna,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · exact hf
      · exact hb
      · exact hc
    have he : D.tipo .marca = .identidad → F = G := by
      intro hi
      have hi' := (v_ident hv hp hi).1
      simpa [hpf,Diagrama.famP,hg] using hi'
    refine mem_image.mpr ⟨(t,F,G,D.tipo .marca),mem_filter.mpr ⟨?_,he⟩,
      (completo t F G hv hq hm hg hpf ht hbc hcampo).symm⟩
    cases hh : D.tipo .marca <;> simp [llaves,hu]
  intro h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact realizado hu

theorem valor :
    Marcada.cargo (red t F G a) = -(1/2) * Marcada.peso G F a := by
  obtain ⟨hm,_,hy,_,km,_,ky,_⟩ := tablas t F G a
  have hf : Marcada.factor (red t F G a) = 1/2 := by
    norm_num [Marcada.factor,red,Nat.factorial]
  have hs : Ordinarios.signo (red t F G a) (y t F) = 1 := by
    rw [Ordinarios.signo,ky,hy]
    rfl
  have he : punta F ∉ ({y t F} : Finset Puerto) := by simp [separado t F]
  rw [Marcada.cargo,hf,primeros,primero,erase_insert he,prod_singleton,hs,
    ReinasRetorno.Marca.signo,hm,km]
  simp [x,Diagrama.famP,Puerto.esNudo,red]

theorem grupo (t : Fin 3) (F : Fam) :
    (∑ u ∈ Marcada.cargos, if (u.2 = .identidad → F = u.1) then
      Marcada.cargo (arma (t,F,u)) else 0) = -(1/2) * Marcada.mide F := by
  rw [← Marcada.agrupa,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [arma,valor,mul_ite,mul_zero]

theorem importe : Marcada.importe 1 = -(3/2) := by
  rw [Marcada.importe,catalogo,sum_image inyectiva.injOn,buenas,sum_filter]
  change (∑ u ∈ (univ : Finset (Fin 3)) ×ˢ (univ : Finset Fam) ×ˢ Marcada.cargos,
    if (u.2.2.2 = .identidad → u.2.1 = u.2.2.1) then
      Marcada.cargo (arma u) else 0) = _
  have hF : (univ : Finset Fam) = {.R,.C,.D,.A} := by decide
  have ht (t : Fin 3) : (∑ u ∈ (univ : Finset Fam) ×ˢ Marcada.cargos,
      if (u.2.2 = .identidad → u.1 = u.2.1) then
        Marcada.cargo (arma (t,u)) else 0) = -(1/2) := by
    rw [sum_product,sum_congr rfl (fun F _ => grupo t F),hF]
    rw [sum_insert (by decide : Fam.R ∉ ({Fam.C,Fam.D,Fam.A} : Finset Fam)),
      sum_insert (by decide : Fam.C ∉ ({Fam.D,Fam.A} : Finset Fam)),
      sum_insert (by decide : Fam.D ∉ ({Fam.A} : Finset Fam)),sum_singleton]
    norm_num [Marcada.mide,show Fam.C ≠ Fam.R by decide,
      show Fam.D ≠ Fam.R by decide,show Fam.D ≠ Fam.C by decide,
      show Fam.A ≠ Fam.R by decide,show Fam.A ≠ Fam.C by decide]
  rw [sum_product,sum_congr rfl (fun t _ => ht t),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end
end ReinasContraccion.Uno
