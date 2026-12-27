import ReinasEnlace.Triple

/-! Dos sitios y un campo, para el núcleo de las tres inserciones. -/
namespace ReinasEnlace.Dos
open Finset ReinasCoste ReinasNexos ReinasEmpareja
open ReinasFisica.Ordinarios (referencia signo)
open ReinasEtiquetas.Siete (grupo pertenece identidades extremos puntas
  enBoca total enExtremos pares asignacion asigna Caso)
open ReinasCatalogo.Dos (antes rangoDos cuatroFamilias sumaFam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

variable (M : Fam → Fam → ℂ) (hs : ∀ a b, M a b = M b a) (hd : ∀ a, M a a = 0)
    {D : Diagrama} {a b : Fam} {S : Finset Fam} {l i t r : ℕ} {p : Puerto}

def producto (D : Diagrama) := ∏ a ∈ D.primeros, Triple.arco M D a

def parte (c : Caso) := ∑ D ∈ grupo c, Paralelas.factor referencia D * producto M D

theorem dentro (c : Caso) :
    parte M c = ReinasEtiquetas.Siete.factor c * ∑ D ∈ grupo c, producto M D := by
  rw [parte,mul_sum]
  exact sum_congr rfl fun _ h => congrArg (· * producto M _) (ReinasEtiquetas.Siete.factorReal h)

def suma := ∑ a, ∑ b, M a b

section Bucles
open ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques

include hd in
theorem bucle {c : Caso} (hc : c = .simple ∨ c = .cuatro) : parte M c = 0 := by
  unfold parte
  refine sum_eq_zero fun D h => ?_
  obtain ⟨hd',hp⟩ := (ReinasEtiquetas.Siete.pertenece c).mp h
  have hv := (ReinasFisica.Ordinarios.catalogada hd').1.valida
  have hx : D.m = 1 ∧ D.k = 1 ∧ D.puertos 0 = (identidades D 0).card + 2 := by
    rcases hc with rfl|rfl <;> simp only [ReinasEtiquetas.Siete.perfil,ReinasEtiquetas.Siete.nudo] at hp <;> omega
  have he : puntas D 0 = extremos D := by
    apply eq_of_subset_of_card_le (enExtremos (D:=D) (k:=0) (by omega))
    have ht := ReinasEtiquetas.Siete.total D 0
    rw [ReinasTransferencias.Clases.Libre.cuentaExtremos hv]
    omega
  have hf (p) (h : p ∈ extremos D) : D.famP p = D.fam 0 := by
    rw [← he] at h
    obtain ⟨t,_,rfl⟩ := enBoca.mp (mem_sdiff.mp h).1
    rfl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (enlaces D).card by
    change 0 < D.k
    omega)
  obtain ⟨ha,ht,ho⟩ := mem_filter.mp hp
  obtain ⟨hb,_,_,hk⟩ := v_par hv ha
  have hw : Triple.arco M D p = 0 := by
    rw [Triple.arco,if_pos ht,hf p (mem_filter.mpr ⟨ha,ht⟩),
      hf _ (mem_filter.mpr ⟨hb,hk.trans ht⟩),hd,mul_zero]
  have hp' : p ∈ D.primeros := mem_filter.mpr ⟨ha,ho⟩
  rw [producto,prod_eq_zero hp' hw,mul_zero]

end Bucles
namespace Sin
open ReinasCatalogo.Dos

def carga (z : Dato) : ℂ := M z.1 z.2.1 * (-1)^z.2.2.card

theorem lectura (h : bueno a b S) : producto M (arma a b S) = carga M (a,b,S) := by
  have hn : Puerto.sitio 0 a ∉ S.image (Puerto.sitio 0) := by simp [h.1]
  have hi : Function.Injective (Puerto.sitio 0) := fun _ _ e => (Puerto.sitio.inj e).2
  have hp : Triple.arco M (arma a b S) (.sitio 0 a) = M a b := by
    simp [Triple.arco,signo,Puerto.esNudo,Diagrama.famP,arma]
  have hm (F) (hF : F ∈ S) : Triple.arco M (arma a b S) (.sitio 0 F) = -1 := by
    simp [Triple.arco,signo,Puerto.esNudo,arma,(separa h hF).1,hF]
  rw [producto,primeros h,prod_insert hn,hp,prod_image hi.injOn,prod_congr rfl hm,prod_const]
  rfl

theorem porDatos : parte M .sin = 1/2 * ∑ z ∈ opciones, carga M z := by
  rw [dentro,ReinasEtiquetas.Siete.factor]
  congr 1
  symm
  refine sum_bij (fun z _ => diagrama z) (fun _ h => biyeccion.1 h)
    (fun _ h _ g => inyectiva h g) (fun _ h => by
      obtain ⟨z,hz,he⟩ := biyeccion.2.2 h
      exact ⟨z,hz,he⟩) ?_
  rintro ⟨a,b,S⟩ h
  exact (lectura M ((enOpciones ..).mp h)).symm

theorem directa (a b : Fam) :
    (∑ S, if bueno a b S then M a b * (-1)^S.card else 0) =
      (if a = b then 2 else 1) * M a b := by
  have hu : (univ : Finset Fam).card = 4 := by rw [cuatroFamilias]; decide
  rw [← sum_filter,elecciones,sum_union ((restantes a b).pairwise_disjoint_powersetCard
    (by decide : 2 ≠ 3)),sumaPorTamano,sumaPorTamano]
  by_cases h : a = b
  · subst b
    have hc : (restantes a a).card = 3 := by
      rw [restantes,erase_idem,card_erase_of_mem (mem_univ _),hu]
    rw [hc,if_pos rfl,show Nat.choose 3 2 = 3 by decide,show Nat.choose 3 3 = 1 by decide]
    push_cast
    ring
  have hc : (restantes a b).card = 2 := by
    rw [restantes,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),hu]
  rw [hc,if_neg h,show Nat.choose 2 2 = 1 by decide,show Nat.choose 2 3 = 0 by decide]
  push_cast
  ring

include hd in
theorem totalSin : parte M .sin = 1/2 * suma M := by
  have hu (a b : Fam) : (if a = b then (2:ℂ) else 1) * M a b = M a b := by
    by_cases h : a = b <;> simp [h,hd]
  rw [porDatos]
  simp only [opciones,sum_filter,Fintype.sum_prod_type,carga,directa,hu,suma]

end Sin

namespace Doble
open ReinasTransferencias.Clases
variable {z : Par}

def cargo (a b : Fam) := if a = b then M a b else -M a b

include hs in
theorem leeArco (h : buena l a b i S) (hz : z ∈ pares l)
    (hp : p ∈ (arma l a b i S z).primeros) :
    Triple.arco M (arma l a b i S z) p =
      (if p ∈ directas S then -1 else 1) *
      (if (arma l a b i S z).tipo p = .campo then cargo M a b else 1) := by
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  have ha : Puerto.sitio 0 a ∉ directas S := by simp [directas,h.1]
  have hb : Puerto.sitio i b ∉ directas S := by
    intro hm
    obtain ⟨F,hF,hx⟩ := mem_image.mp hm
    exact (separa h hF).2 (Puerto.sitio.inj hx).2
  unfold Triple.arco signo
  rcases cubiertos h hz hp with rfl|rfl|rfl|rfl|⟨j,hj,F,hf,rfl⟩|rfl|rfl
  · simp [(cero h hz).1,(cero h hz).2.2.1,Puerto.esNudo,ha]
  · simp [(uno h hz).1,(uno h hz).2.2.1,Puerto.esNudo,directas]
  · simp [(cero h hz).2.1,(cero h hz).2.2.2,Puerto.esNudo,directas]
  · simp [(uno h hz).2.1,(uno h hz).2.2.2,Puerto.esNudo,directas]
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · have hu : Puerto.sitio 0 F ∈ directas S := mem_image_of_mem _ hf
      simp [(directa h z hf).1,(directa h z hf).2.2.1,Puerto.esNudo,hu]
    · rw [(directa h z hf).2.1] at ho
      exact (not_lt.mpr (antes F F).le ho).elim
  · rw [(campo h hz).1,(campo h hz).2.2.1]
    by_cases he : a = b
    · subst b
      simp [cargo,izq,der,Puerto.esNudo,Diagrama.famP,arma,directas]
    simp [cargo,izq,der,he,Puerto.esNudo,Diagrama.famP,arma,directas]
  · rw [(campo h hz).2.1,(campo h hz).2.2.2]
    by_cases he : a = b
    · subst b
      simp [cargo,izq,der,Puerto.esNudo,Diagrama.famP,arma,directas]
    simp [cargo,izq,der,he,Puerto.esNudo,Diagrama.famP,arma,hb]
    exact hs _ _

include hs in
theorem calcula (h : buena l a b i S) (hz : z ∈ pares l) :
    producto M (arma l a b i S z) = (-1)^S.card * cargo M a b := by
  have he : ((arma l a b i S z).primeros.filter (fun p => p ∈ directas S)) = directas S := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨primeras h z hp,hp⟩⟩
  have hc : ((arma l a b i S z).primeros.filter
      (fun p => (arma l a b i S z).tipo p = .campo)).card = 1 := by
    rw [Diagrama.primeros,filter_filter]
    have hk := campoUnico h hz
    unfold Diagrama.k at hk
    simpa only [and_comm] using hk
  have hd : (directas S).card = S.card :=
    card_image_of_injective _ (show Function.Injective (Puerto.sitio 0) from
      fun _ _ e => (Puerto.sitio.inj e).2)
  rw [producto,prod_congr rfl (fun _ hp => leeArco M hs h hz hp),prod_mul_distrib,
    ← prod_filter,← prod_filter,he,prod_const,prod_const,hd,hc,pow_one]

def precio (e : Eleccion) : ℂ := (-1)^e.2.2.2.card * cargo M e.1 e.2.1

include hs in
theorem porDatos (hl : l = 3 ∨ l = 4) :
    parte M (clase l) =
      ReinasEtiquetas.Siete.factor (clase l) *
        ((pares l).card * ∑ e ∈ elecciones l, precio M e) := by
  have he : (∑ d ∈ datos l, precio M d.1) =
      ((pares l).card:ℂ) * ∑ e ∈ elecciones l, precio M e := by
    rw [datos,sum_product,mul_sum]
    simp only [sum_const,nsmul_eq_mul]
  rw [dentro,← he]
  congr 1
  symm
  refine sum_bij (fun d _ => diagrama l d) (fun _ h => (biyeccion hl).1 h)
    (fun _ h _ g => inyectiva l h g) (fun _ h => by
      obtain ⟨d,hd,he⟩ := (biyeccion hl).2.2 h
      exact ⟨d,hd,he⟩) ?_
  rintro ⟨⟨a,b,i,S⟩,z⟩ h
  exact (calcula M hs (enDatos.mp h).1 (enDatos.mp h).2).symm

/-- Suma de las familias elegidas para las identidades directas. -/
def porFila (l : ℕ) (a b : Fam) (i : ℕ) : ℂ :=
  ∑ S, if buena l a b i S then (-1)^S.card * cargo M a b else 0

theorem cuenta (a b : Fam) (hi : i < 2) :
    porFila M 3 a b i = if a = b then 0 else -M a b := by
  by_cases hn : a = b
  · simp [porFila,buena,hn]
  have hc : (ReinasCatalogo.Dos.restantes a b).card = 2 := by
    have hu : (univ : Finset Fam).card = 4 := by rw [cuatroFamilias]; decide
    rw [ReinasCatalogo.Dos.restantes,
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hn,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),hu]
  have he (S : Finset Fam) : buena 3 a b i S ↔ ReinasCatalogo.Dos.bueno a b S := by
    simp only [buena,ReinasCatalogo.Dos.bueno]
    constructor
    · rintro ⟨ha,hb,h|h⟩
      · exact ⟨ha,hb,.inl h.2.2.2⟩
      · exact (hn h.2.1).elim
    · rintro ⟨ha,hb,hs⟩
      have hsub : S ⊆ ReinasCatalogo.Dos.restantes a b :=
        fun _ hf => mem_erase.mpr ⟨fun e => hb (e ▸ hf),
          mem_erase.mpr ⟨fun e => ha (e ▸ hf),mem_univ _⟩⟩
      have := card_le_card hsub
      exact ⟨ha,hb,.inl ⟨trivial,hn,hi,by omega⟩⟩
  have ht := congrArg Neg.neg (Sin.directa M a b)
  rw [if_neg hn,one_mul,← sum_neg_distrib] at ht
  rw [if_neg hn]
  refine Eq.trans ?_ ht
  unfold porFila
  refine sum_congr rfl fun S _ => ?_
  by_cases h : buena 3 a b i S
  · rw [if_pos h,if_pos ((he _).mp h),cargo,if_neg hn]
    change (-1:ℂ)^S.card * -M a b = -(M a b * (-1)^S.card)
    ring
  rw [if_neg h,if_neg (mt (he _).mpr h),neg_zero]

include hs hd in
theorem totalDoble : parte M .doble = -2 * suma M := by
  change parte M (clase 3) = _
  rw [porDatos M hs (.inl rfl),ReinasEtiquetas.Siete.seis]
  have he : (∑ e ∈ elecciones 3, precio M e) =
      ∑ a, ∑ b, (porFila M 3 a b 0 + porFila M 3 a b 1) := by
    simp only [elecciones,sum_filter,sum_product,precio,porFila,sum_range_succ,sum_range_zero,zero_add]
  rw [he,show ReinasEtiquetas.Siete.factor (clase 3) = 1/6 from rfl]
  have hg (a b : Fam) : (if a = b then (0:ℂ) else -M a b) = -M a b := by
    by_cases h : a = b <;> simp [h,hd]
  simp only [cuenta M _ _ Nat.zero_lt_two,cuenta M _ _ Nat.one_lt_two,hg,suma,sum_add_distrib,sum_neg_distrib]
  push_cast
  ring

end Doble

namespace Fijos
open ReinasTransferencias.Clases ReinasTransferencias.Clases.Cubicos
variable {c : Codigo} {z : Par}

def lectura (c : Codigo) (p : Puerto) : ℂ :=
  (if p ∈ directas c.S then -1 else 1) *
    (if esPuenteP c p then M c.a c.b else 1)

include hs in
theorem evalua (h : Bien c) (hm : c.m = false) (hp : p ∈ (red c).primeros) :
    Triple.arco M (red c) p = lectura M c p := by
  have he := puente h
  have ha : (red c).famP c.x = c.a := by simp [Diagrama.famP,Codigo.x,red,h.hk]
  have hb : (red c).famP c.y = c.b := by simp [Diagrama.famP,Codigo.y,red,h.hr,h.ne]
  have hx : c.x ∉ directas c.S := by simp [directas,Codigo.x]
  have hy : c.y ∉ directas c.S := by simp [directas,Codigo.y]
  have hx' : c.x.esNudo = true := rfl
  have hy' : c.y.esNudo = true := rfl
  by_cases hw : esPuenteP c p
  · rcases hw with rfl|rfl
    · simp [Triple.arco,signo,lectura,esPuenteP,ha,hb,hx,hx',hy',he.1,he.2.2.1]
    simp [Triple.arco,signo,lectura,esPuenteP,ha,hb,hy,hx',hy',he.2.1,he.2.2.2]
    exact hs _ _
  have hsub : (red c).primeros.filter (esPuenteP c) = Libre.campos (red c) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨hu,he'⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨hu,?_⟩
      rcases he' with rfl|rfl
      · exact he.2.2.1
      exact he.2.2.2
    simp only [Libre.numCampos,dosCampos h,cuentaPuente h,hm,Bool.false_eq_true,if_false,le_refl]
  have hn : (red c).tipo p ≠ .campo := by
    intro hh
    have hq : p ∈ (red c).primeros.filter (esPuenteP c) := by
      rw [hsub]
      exact mem_filter.mpr ⟨hp,hh⟩
    exact hw (mem_filter.mp hq).2
  simpa [Triple.arco,lectura,ReinasFisica.Ordinarios.arco,lecturaP,hn,hw] using porArco h hp

def importe (f : Familia) : ℂ := (-1)^f.2.2.card * M f.1 f.2.1

include hs in
theorem calcula (h : Bien c) (hm : c.m = false) :
    producto M (red c) = importe M (c.a,c.b,c.S) := by
  let D := red c
  have hd : D.primeros.filter (fun p => p ∈ directas c.S) = directas c.S := by
    ext p
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    intro hp
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨sitioMem Nat.zero_lt_two (enP.mpr (.inr (.inr hF))),
      by rw [(directo h hF).1];exact antes F F⟩
  have hc : (directas c.S).card = c.S.card := card_image_of_injective _
    (show Function.Injective (Puerto.sitio 0) from fun _ _ e => (Puerto.sitio.inj e).2)
  rw [producto,prod_congr rfl (fun _ hp => evalua M hs h hm hp)]
  simp only [lectura,prod_mul_distrib]
  rw [← prod_filter,← prod_filter,hd,prod_const,prod_const,hc,cuentaPuente h,pow_one]
  rfl

include hs in
theorem porDatos : parte M .fijos = ∑ e ∈ familiasDos false, importe M e := by
  change parte M (claseDos false) = _
  have he : (∑ x ∈ datosDos false, importe M x.1) =
      ∑ D ∈ grupo (claseDos false), producto M D := by
    refine sum_bij (fun x _ => red (cod false x)) (fun _ h => (ReinasTransferencias.Clases.Cubicos.biyeccion false).1 h)
      (fun _ h _ g => (ReinasTransferencias.Clases.Cubicos.biyeccion false).2.1 h g) (fun _ h => by
        obtain ⟨d,hd,he⟩ := (ReinasTransferencias.Clases.Cubicos.biyeccion false).2.2 h
        exact ⟨d,hd,he⟩) ?_
    exact fun x h => (calcula M hs ((enDatosDos false x).mp h) rfl).symm
  have hf : ReinasEtiquetas.Siete.factor (claseDos false) = 1/36 := rfl
  rw [dentro,hf,← he,datosDos,sum_product,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  change 1/36 * (∑ _ ∈ posicionesDos false, importe M f) = _
  rw [sum_const,nsmul_eq_mul,multiplicidad]
  push_cast
  ring

def parF (a b : Fam) :=
  ∑ S, if permitida false a b S then importe M (a,b,S) else 0

theorem cuenta (a b : Fam) : parF M a b = if a = b then 0 else -M a b := by
  by_cases hn : a = b
  · simp [parF,permitida,hn]
  let T := ReinasCatalogo.Dos.restantes a b
  have he : univ.filter (permitida false a b) = T.powersetCard 1 ∪ T.powersetCard 2 := by
    ext S
    have hs : S ⊆ T ↔ a ∉ S ∧ b ∉ S := by
      constructor
      · intro h
        exact ⟨fun ha => (mem_erase.mp (mem_erase.mp (h ha)).2).1 rfl,
          fun hb => (mem_erase.mp (h hb)).1 rfl⟩
      · rintro ⟨ha,hb⟩ F hF
        exact mem_erase.mpr ⟨fun e => hb (e ▸ hF),
          mem_erase.mpr ⟨fun e => ha (e ▸ hF),mem_univ _⟩⟩
    simp [permitida,hn,hs]
    tauto
  have hc : T.card = 2 := by
    have hu : (univ : Finset Fam).card = 4 := by rw [cuatroFamilias]; decide
    rw [show T = ReinasCatalogo.Dos.restantes a b from rfl,ReinasCatalogo.Dos.restantes,
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hn,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),hu]
  simp only [parF,importe]
  rw [← sum_filter,he,sum_union (T.pairwise_disjoint_powersetCard (by decide : 1 ≠ 2)),
    cuentaT,cuentaT,hc,if_neg hn,show Nat.choose 2 1 = 2 by decide,show Nat.choose 2 2 = 1 by decide]
  push_cast
  ring

include hs hd in
theorem totalFijos : parte M .fijos = -suma M := by
  rw [porDatos M hs]
  have he : (∑ e ∈ familiasDos false, importe M e) = ∑ a, ∑ b, parF M a b := by
    simp only [familiasDos,sum_filter,Fintype.sum_prod_type,parF]
  have hg (a b : Fam) : (if a = b then (0:ℂ) else -M a b) = -M a b := by
    by_cases h : a = b <;> simp [h,hd]
  rw [he]
  simp only [cuenta,hg,sum_neg_distrib,suma]

end Fijos

section Lectura
open ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques

open ReinasEtiquetas.Siete (clase clasifica perfil)
open ReinasFisica.Ordinarios (lista)

def cinco : Finset Caso := {.sin,.simple,.doble,.cuatro,.fijos}

theorem cincoIff (hd' : D ∈ lista referencia) : clase D ∈ cinco ↔ D.f = 0 := by
  have hp := clasifica hd'
  cases h : clase D <;> simp only [h,perfil] at hp <;> simp [cinco,hp.2.1]

theorem seleccion :
    (Triple.positivos referencia).filter (fun D => D.q = 2) =
      (lista referencia).filter (fun D => D.f = 0) := by
  ext D
  simp only [Triple.positivos,ReinasTriple.Catalogo.unos,lista,mem_filter]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,_⟩,hq⟩
    have H := ReinasFisica.Ordinarios.forma ha hq
    have hf := hb.2.2.2 (by omega)
    have hc := H.coste
    rw [Diagrama.coste,show D.xb = 0 by simp [Diagrama.xb,H.marca]] at hc
    have hk := hb.1
    exact ⟨⟨ha,hq,by omega⟩,hf⟩
  rintro ⟨⟨ha,hq,hr⟩,hf⟩
  have H := ReinasFisica.Ordinarios.forma ha hq
  have hk := Ordinarios.campos H hr
  have hh := ReinasTriple.Catalogo.formas H.valida H.conexo H.marca
    (by rw [H.coste]; decide) (by omega)
  have hd' := hh.resolve_right (fun he => by have := he.1; omega)
  exact ⟨⟨⟨ha,hd'.2⟩,by omega⟩,hq⟩

theorem particion : Triple.coeficiente M 2 =
    parte M .sin + parte M .simple + parte M .doble + parte M .cuatro + parte M .fijos := by
  have hh : Triple.coeficiente M 2 = ∑ c ∈ cinco, parte M c := by
    rw [Triple.coeficiente,seleccion,sum_filter]
    simp only [parte,grupo,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun D hD => ?_
    by_cases hf : D.f = 0
    · rw [if_pos hf,sum_eq_single_of_mem (clase D) ((cincoIff hD).mpr hf)]
      · simp [producto]
      exact fun c _ hc => if_neg (Ne.symm hc)
    rw [if_neg hf]
    symm
    refine sum_eq_zero fun c hc => if_neg fun he => hf ((cincoIff hD).mp ?_)
    rwa [he]
  rw [hh]
  simp [cinco,add_assoc]

include hs hd in
theorem general : Triple.coeficiente M 2 = -(5/2) * suma M := by
  rw [particion,Sin.totalSin M hd,bucle M hd (.inl rfl),Doble.totalDoble M hs hd,
    bucle M hd (.inr rfl),Fijos.totalFijos M hs hd]
  ring

theorem dos (t z : ℂ) : Triple.coeficiente (Triple.modelo t z) 2 = -5*(t+z)-25*z := by
  have he (a b : Fam) : Triple.modelo t z a b = Triple.modelo t z b a := by
    simp only [Triple.modelo,eq_comm,and_comm]
  have hz (a : Fam) : Triple.modelo t z a a = 0 := by simp [Triple.modelo]
  rw [general _ he hz,suma]
  simp only [sumaFam]
  simp [Triple.modelo,Triple.ejes,
    show Fam.R ≠ Fam.C by decide,
    show Fam.R ≠ Fam.D by decide,
    show Fam.R ≠ Fam.A by decide,
    show Fam.C ≠ Fam.R by decide,
    show Fam.C ≠ Fam.D by decide,
    show Fam.C ≠ Fam.A by decide,
    show Fam.D ≠ Fam.R by decide,
    show Fam.D ≠ Fam.C by decide,
    show Fam.D ≠ Fam.A by decide,
    show Fam.A ≠ Fam.R by decide,
    show Fam.A ≠ Fam.C by decide,
    show Fam.A ≠ Fam.D by decide]
  ring

end Lectura
end
end ReinasEnlace.Dos
