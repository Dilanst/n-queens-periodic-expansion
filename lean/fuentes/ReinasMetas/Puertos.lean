import ReinasDiscos
namespace ReinasMetas.Puertos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes ReinasDiscos ReinasCoste
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
variable {D : Diagrama} {T : Tablero} {X : Campos T}

/-- El puerto t va a la marca. Los otros dos se toman en orden creciente. -/
def x (t : Fin 3) := Puerto.nudo 0 t.val
def y (t : Fin 3) := Puerto.nudo 0 (if t.val = 0 then 1 else 0)
def z (t : Fin 3) := Puerto.nudo 0 (if t.val = 2 then 1 else 2)
def punta (t : Fin 3) := if t.val = 0 then x t else Puerto.marca

def cubo (t : Fin 3) (F G : Fam) (a : Tipo) : Diagrama :=
  ⟨0, fun _ => ∅, 1, fun i => if i = 0 then F else .R,
    fun i => if i = 0 then 3 else 0, some G,
    fun p => if p = .marca then x t else if p = x t then .marca else
      if p = y t then z t else if p = z t then y t else p,
    fun p => if p = .marca ∨ p = x t then a else
      if p = y t ∨ p = z t then .campo else .identidad⟩

variable (t : Fin 3) (F G : Fam) (a : Tipo)
theorem distintos :
    x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t ∧
    (y t).orden < (z t).orden ∧
    ((x t).orden < Puerto.marca.orden ↔ t.val = 0) ∧
    (Puerto.marca.orden < (x t).orden ↔ t.val ≠ 0) := by
  fin_cases t <;> decide

theorem puertos : (cubo t F G a).Puertos = {Puerto.marca, x t, y t, z t} := by
  have hr : range 3 = {0,1,2} := by decide
  simp only [Diagrama.Puertos, Diagrama.puertosSitio,Diagrama.puertosNudo,
    Diagrama.puertosMarca,cubo,range_zero,biUnion_empty,range_one,singleton_biUnion,
    empty_union,Option.isSome_some,if_true,hr]
  fin_cases t <;> decide

theorem tablas :
    (cubo t F G a).par .marca = x t ∧ (cubo t F G a).par (x t) = .marca ∧
    (cubo t F G a).par (y t) = z t ∧ (cubo t F G a).par (z t) = y t ∧
    (cubo t F G a).tipo .marca = a ∧ (cubo t F G a).tipo (x t) = a ∧
    (cubo t F G a).tipo (y t) = .campo ∧ (cubo t F G a).tipo (z t) = .campo := by
  obtain ⟨h1,h2,h3,_⟩ := distintos t
  have hm : x t ≠ .marca := by simp [x]
  have hm' : y t ≠ .marca := by simp [y]
  have hm'' : z t ≠ .marca := by simp [z]
  simp [cubo,h1.symm,h2.symm,h3.symm,hm,hm',hm'']

theorem primeros : (cubo t F G a).primeros = {punta t, y t} := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := distintos t
  obtain ⟨hm,hx,hy,hz,_⟩ := tablas t F G a
  rw [Diagrama.primeros,puertos]
  by_cases ht : t.val = 0 <;>
    simp [filter_insert,filter_singleton,hm,hx,hy,hz,h4,h5,h6,ht,punta,not_lt.mpr h4.le]

theorem valido (h : G = .R ∨ G = .C) (he : a = .identidad → F = G) :
    (cubo t F G a).Valido := by
  obtain ⟨hm,hx,hy,hz,km,kx,ky,kz⟩ := tablas t F G a
  obtain ⟨_,_,h3,_⟩ := distintos t
  refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ => rfl, ?_,?_,?_,?_,?_,?_⟩
  · intro i hi; have : i = 0 := Nat.lt_one_iff.mp hi
    subst i; exact le_rfl
  · intro i hi; change 1 ≤ i at hi; simp [cubo,show i ≠ 0 by omega]
  · intro i hi; cases Option.some.inj (show some G = some i from hi); exact h
  · rw [puertos]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      simp [hm,hx,hy,hz,km,kx,ky,kz,h3,h3.symm,show x t ≠ .marca by simp [x],
        show Puerto.marca ≠ x t by simp [x]]
  · rw [puertos]
    intro p hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [cubo,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  · rw [puertos]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [km,kx,ky,kz,hm,hx]
    · intro ha; simp [Diagrama.famP,x,cubo,he ha,Puerto.esNudo]
    · intro ha; simp [Diagrama.famP,x,cubo,he ha,Puerto.esNudo]
    · simp
    · simp

theorem conexo : (cubo t F G a).Conexo := by
  obtain ⟨hm,hx,_⟩ := tablas t F G a
  unfold Diagrama.Conexo
  rw [puertos]
  refine ⟨⟨.marca,by simp⟩,?_⟩
  intro S f l p hp
  have f1 := f .marca (by simp)
  have f2 := f (x t) (by simp)
  rw [hm] at f1
  rw [hx] at f2
  simp only [mem_insert,mem_singleton] at hp l
  obtain ⟨q,hq,hqs⟩ := l
  have h0 : Vertice.nudo 0 ∈ S := by
    rcases hq with rfl|rfl|rfl|rfl
    · exact f1 hqs
    all_goals exact hqs
  rcases hp with rfl|rfl|rfl|rfl
  · exact f2 h0
  all_goals exact h0

theorem completo {D : Diagrama} (hv : D.Valido) (hq : D.q = 0) (hm : D.m = 1)
    (h3 : D.puertos 0 = 3) (hg : D.marca = some G) (hp : D.par .marca = x t) :
    D = cubo t (D.fam 0) G (D.tipo .marca) := by
  have he : D.Puertos = {Puerto.marca, x t, y t, z t} := by
    rw [← puertos t (D.fam 0) G (D.tipo .marca)]
    simp [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,
      Diagrama.puertosMarca,hq,hm,h3,hg,cubo]
  have hm₀ : Puerto.marca ∈ D.Puertos := by rw [he];simp
  have hym : y t ∈ D.Puertos := by rw [he];simp
  have hx := v_par hv hm₀
  rw [hp] at hx
  obtain ⟨h1,h2,h3',_⟩ := distintos t
  have hy := v_par hv hym
  have hyz : D.par (y t) = z t := by
    have h := hy.1
    rw [he] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with e|e|e|e
    · exact (h1 (hp.symm.trans ((congrArg D.par e).symm.trans hy.2.1))).elim
    · have ee := hy.2.1
      rw [e,hx.2.1] at ee
      simp [y] at ee
    · exact (hy.2.2.1 e).elim
    · exact e
  have hty : D.tipo (y t) = .campo := by
    cases ht : D.tipo (y t) with
    | campo => rfl
    | identidad =>
      have h := (v_ident hv hym ht).2
      rw [hyz] at h
      exact (h ⟨rfl,rfl⟩).elim
  rw [hyz] at hy
  obtain ⟨um,ux,uy,uz,km,kx,ky,kz⟩ := tablas t (D.fam 0) G (D.tipo .marca)
  have hc : ∀ p : Puerto, D.par p = (cubo t (D.fam 0) G (D.tipo .marca)).par p ∧
      D.tipo p = (cubo t (D.fam 0) G (D.tipo .marca)).tipo p := by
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
      simp [cubo,h.1,h.2,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]
  apply Diagrama.ext
  · exact hq
  · exact funext fun i => v_dirs hv (by omega)
  · exact hm
  · funext i
    by_cases h : i = 0
    · subst i; rfl
    · simpa only [cubo,if_neg h] using (v_norm hv (κ:=i) (by omega)).2
  · funext i
    by_cases h : i = 0
    · subst i; exact h3
    · simpa only [cubo,if_neg h] using (v_norm hv (κ:=i) (by omega)).1
  · exact hg
  · exact funext fun p => (hc p).1
  · exact funext fun p => (hc p).2

theorem rangoVacio {D : Diagrama} (hq : D.q = 0) : D.rango = 0 := by
  have he : D.Ecu = ∅ := by
    ext r
    constructor
    · rintro ⟨_,i,_,_,_⟩; have := i.isLt; omega
    · simp
  simp [Diagrama.rango,he]

theorem coste : (cubo t F G a).coste = 1 := by
  let D := cubo t F G a
  have hf : D.f = 1 := by simp [Diagrama.f,D,cubo]
  have hd : D.k + D.xb = 2 := by
    have he : D.k = (D.primeros.filter (fun p => D.tipo p = .campo)).card := by
      unfold Diagrama.k Diagrama.primeros
      rw [filter_filter]
      congr 1
      exact filter_congr fun _ _ => and_comm
    rw [he,Diagrama.xb]
    unfold D
    rw [primeros]
    have hn : punta t ≠ y t := by
      unfold punta; split
      · exact (distintos t).1
      · simp [y]
    have htp : (cubo t F G a).tipo (punta t) = a := by
      obtain ⟨_,_,_,_,m,u,_⟩ := tablas t F G a
      unfold punta; split <;> assumption
    obtain ⟨_,_,_,_,hm,_,hy,_⟩ := tablas t F G a
    have hum : (cubo t F G a).marca.isSome = true := rfl
    cases a <;> simp [filter_insert,filter_singleton,htp,hy,hn,hum,hm]
  change D.coste = _
  rw [Diagrama.coste,hf,rangoVacio (show D.q = 0 by rfl),show D.q = 0 from rfl]
  omega

abbrev Clave := Fin 3 × Fam × Fam × Tipo

def llaves : Finset Clave :=
  univ ×ˢ (univ ×ˢ (({Fam.R,Fam.C} : Finset Fam) ×ˢ ({Tipo.campo, Tipo.identidad} : Finset Tipo)))

def buenas := llaves.filter (fun u => u.2.2.2 = .identidad → u.2.1 = u.2.2.1)

def arma (u : Clave) := cubo u.1 u.2.1 u.2.2.1 u.2.2.2

theorem inyectiva : Function.Injective arma := by
  rintro ⟨t,F,G,a⟩ ⟨t',F',G',a'⟩ e
  change cubo t F G a = cubo t' F' G' a' at e
  have h1 : F = F' := congrArg (fun d : Diagrama => d.fam 0) e
  have h2 : G = G' := Option.some.inj (congrArg Diagrama.marca e)
  have h3 : x t = x t' := by rw [← (tablas t F G a).1,e,(tablas t' F' G' a').1]
  have h4 : a = a' := by rw [← (tablas t F G a).2.2.2.2.1,e,(tablas t' F' G' a').2.2.2.2.1]
  have h5 : t = t' := Fin.ext (Puerto.nudo.inj h3).2
  rw [h1,h2,h4,h5]

theorem captura (A : Ficha D) (hv : D.Valido) (hm : D.marca ≠ none)
    (ha : gradoSitios A = 0) (hg : gradoAuxiliar A = 1) :
    D ∈ buenas.image arma := by
  obtain ⟨hq,_,hm',h3,i,hi,hp⟩ := unicoCubico A hv hm ha hg
  obtain ⟨G,hg'⟩ := Option.ne_none_iff_exists'.mp hm
  have hu := hv.2.2.2.2.1 _ hg'
  have he : D.tipo .marca = .identidad → D.fam 0 = G := by
    intro ha'
    have h := (v_ident hv ((marca_mem D).mpr (by simp [hg'])) ha').1
    simpa [hp, Diagrama.famP,hg'] using h
  refine mem_image.mpr ⟨(⟨i,hi⟩,D.fam 0,G,D.tipo .marca),mem_filter.mpr ⟨?_,he⟩,
    (completo ⟨i,hi⟩ G hv hq hm' h3 hg' hp).symm⟩
  cases hh : D.tipo .marca <;> simp [llaves,hu]

theorem realizado {u : Clave} (h : u ∈ buenas) :
    (arma u).Valido ∧ (arma u).Conexo ∧ (arma u).marca ≠ none ∧ (arma u).coste = 1 := by
  obtain ⟨t,F,G,a⟩ := u
  obtain ⟨hl,he⟩ := mem_filter.mp h
  have hg : G = .R ∨ G = .C := by
    simpa using (mem_product.mp (mem_product.mp (mem_product.mp hl).2).2).1
  exact ⟨valido t F G a hg he,conexo t F G a,by simp [arma,cubo],coste t F G a⟩

end
end ReinasMetas.Puertos
