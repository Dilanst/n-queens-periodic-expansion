import ReinasEnlace.Triple

/-! B5, tres inserciones, un único sitio. Ninguna pareja de enlaces
puede usar dos veces la entrada axial fuera de la diagonal. -/
namespace ReinasEnlace.Uno
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open ReinasNexos.Cadenas ReinasEnlace.Triple
open ReinasFisica.Ordinarios (referencia signo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2600

variable {D : Diagrama} {a b : Puerto}

def lista := (positivos referencia).filter fun D => D.q = 1

theorem forma (hd : D ∈ lista) : UnSitio.Forma D ∧ D.f = 0 ∧ (enlaces D).card = 2 := by
  obtain ⟨hp,hq⟩ := mem_filter.mp hd
  obtain ⟨hu,_⟩ := mem_filter.mp hp
  obtain ⟨hc,ha⟩ := mem_filter.mp hu
  obtain ⟨hv,_,hm,hj⟩ := ((sumasFinitas 1 referencia).1.choose_spec.1 D).mp hc
  have hk := ha.1
  exact ⟨⟨hv,hm,hq,hj⟩,ha.2.2.2 (by omega),show D.k = 2 by omega⟩

theorem simple (h : UnSitio.Forma D) (ha : a ∈ D.Puertos) (hn : D.famP a ≠ D.fam 0) :
    a = Puerto.sitio 0 (D.famP a) := by
  have hm : D.m ≤ 1 := by
    rcases UnSitio.formas h with ⟨hm,_⟩|⟨hm,_⟩ <;> omega
  cases a with
  | marca => exact (UnSitio.sinMarca h ha rfl).elim
  | nudo k t =>
    have hk := ((nudo_mem _ _ _).mp ha).1
    exact (hn (by rw [show k = 0 by omega]; rfl)).elim
  | sitio i F =>
    have hi := ((sitio_mem _ _ _).mp ha).1
    have := h.uno
    rw [show i = 0 by omega]
    rfl

theorem repite (h : UnSitio.Forma D) (ha : a ∈ D.Puertos) (hb : b ∈ D.Puertos)
    (hn : a ≠ b) (he : D.famP a = D.famP b) : D.famP a = D.fam 0 := by
  by_contra hh
  exact hn ((simple h ha hh).trans ((congrArg (Puerto.sitio 0) he).trans
    (simple h hb (he ▸ hh)).symm))

theorem toca {F G H : Fam} (hf : ejes F) (hg : ejes G) (hh : ejes H) (hn : G ≠ H) :
    F = G ∨ F = H := by
  rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> simp_all

theorem axial {F G : Fam} (h : modelo 1 0 F G ≠ 0) : F ≠ G ∧ ejes F ∧ ejes G := by
  by_cases he : F = G
  · simp [modelo,he] at h
  refine ⟨he,?_⟩
  by_contra hn
  simp [modelo,hn] at h

def linea (D : Diagrama) (t z : ℂ) (a : Puerto) := modelo t z (D.famP a) (D.famP (D.par a))

theorem excluye (h : UnSitio.Forma D) (ha : a ∈ enlaces D) (hb : b ∈ enlaces D)
    (hn : a ≠ b) : linea D 1 0 a * linea D 1 0 b = 0 := by
  by_contra hw
  obtain ⟨he,ha₁,ha₂⟩ := axial (F:=D.famP a) (G:=D.famP (D.par a)) (left_ne_zero_of_mul hw)
  obtain ⟨hf,hb₁,hb₂⟩ := axial (F:=D.famP b) (G:=D.famP (D.par b)) (right_ne_zero_of_mul hw)
  obtain ⟨hp,_,ha'⟩ := mem_filter.mp ha
  obtain ⟨hq,_,hb'⟩ := mem_filter.mp hb
  have hp' := (v_par h.valida hp).1
  have hq' := (v_par h.valida hq).1
  obtain ⟨h₁,h₂,h₃⟩ := UnSitio.distintos h
    (mem_filter.mpr ⟨hp,ha'⟩) (mem_filter.mpr ⟨hq,hb'⟩) hn
  have hu : D.famP a = D.fam 0 := (toca ha₁ hb₁ hb₂ hf).elim
    (repite h hp hq hn) (repite h hp hq' h₁)
  have hv : D.famP (D.par a) = D.fam 0 := (toca ha₂ hb₁ hb₂ hf).elim
    (repite h hp' hq h₂) (repite h hp' hq' h₃)
  exact he (hu.trans hv.symm)

theorem producto (hd : D ∈ lista) (t z : ℂ) :
    (∏ a ∈ enlaces D, linea D t z a) =
      (z^2-t*z)*(∏ a ∈ enlaces D, linea D 0 1 a) +
      t*z*(∏ a ∈ enlaces D, linea D 1 1 a) := by
  obtain ⟨h,_,hk⟩ := forma hd
  obtain ⟨a,b,hn,he⟩ := card_eq_two.mp hk
  have hx := excluye h (a:=a) (b:=b) (by simp [he]) (by simp [he]) hn
  have hl (u v : ℂ) (p : Puerto) : linea D u v p = linea D 1 0 p*u + linea D 0 1 p*v :=
    lineal _ _ _ _
  simp only [he,prod_pair hn]
  rw [hl t z a,hl t z b,hl 1 1 a,hl 1 1 b]
  linear_combination (t^2-t*z)*hx

theorem dosValores (t z : ℂ) :
    coeficiente (modelo t z) 1 = (z^2-t*z)*coeficiente (modelo 0 1) 1 +
      t*z*coeficiente (modelo 1 1) 1 := by
  simp only [coeficiente,campos,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun D hd => ?_
  have hx := producto (D:=D) hd t z
  unfold linea at hx
  rw [hx]
  ring

theorem desdeDos (h₀ : coeficiente (modelo 0 1) 1 = 27)
    (h₁ : coeficiente (modelo 1 1) 1 = 36) (t z : ℂ) :
    coeficiente (modelo t z) 1 = 9*(t+z)*z+18*z^2 := by
  rw [dosValores,h₀,h₁]
  ring


section Contracciones
open ReinasContraccion.Uno (Y Z)

/-- Los tres emparejamientos de cuatro familias distintas. -/
def cuatro (M : Fam → Fam → ℂ) :=
  M .R .C*M .D .A + M .R .D*M .C .A + M .R .A*M .C .D

/-- Ternas con el nudo anclado en F. Sus seis numeraciones,
multiplicadas por el factor 1/3 del cúbico, dan el factor dos. -/
def ancladas (M : Fam → Fam → ℂ) :=
  2 * ∑ F : Fam, ∑ i : Fin 3, M F (Y i F) * M F (Z i F)

theorem cuatroModelo (t z : ℂ) :
    cuatro (modelo t z) = (t+z)*z + 2*z^2 := by
  simp [cuatro,modelo,ejes]
  ring

theorem ancladasModelo (t z : ℂ) :
    ancladas (modelo t z) = 8*(t+z)*z + 16*z^2 := by
  have hF : (univ : Finset Fam) = {.R,.C,.D,.A} := by decide
  rw [ancladas,hF]
  rw [sum_insert (by decide : Fam.R ∉ ({Fam.C,Fam.D,Fam.A} : Finset Fam)),
      sum_insert (by decide : Fam.C ∉ ({Fam.D,Fam.A} : Finset Fam)),
      sum_insert (by decide : Fam.D ∉ ({Fam.A} : Finset Fam)),sum_singleton]
  simp only [Fin.sum_univ_three]
  let M := modelo t z
  let f (F B H E : Fam) := M F H*M F E + M F B*M F E + M F B*M F H
  change 2*(f .R .C .D .A + (f .C .R .D .A + (f .D .R .C .A + f .A .R .C .D))) = _
  simp [f,M,modelo,ejes]
  ring

theorem contrae (t z : ℂ) :
    cuatro (modelo t z) + ancladas (modelo t z) = 9*(t+z)*z + 18*z^2 := by
  rw [cuatroModelo,ancladasModelo]
  ring

end Contracciones

theorem reparto (h : UnSitio.Forma D) :
    D.Puertos = D.primeros ∪ D.primeros.image D.par ∧
    Disjoint D.primeros (D.primeros.image D.par) ∧
    Set.InjOn D.par (↑D.primeros : Set Puerto) := by
  refine ⟨Subset.antisymm ?_ (union_subset (filter_subset _ _) ?_),?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl|rfl⟩ := UnSitio.menor h hp
    · exact mem_union_left _ hq
    · exact mem_union_right _ (mem_image.mpr ⟨_,hq,rfl⟩)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (v_par h.valida (mem_filter.mp hq).1).1
  · refine disjoint_left.mpr fun p hp ht => ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have hx := (mem_filter.mp hp).2
    obtain ⟨hq,hl⟩ := mem_filter.mp hq
    rw [(v_par h.valida hq).2.1] at hx
    omega
  intro p hp q hq he
  exact (v_par h.valida (mem_filter.mp hp).1).2.1.symm.trans
    ((congrArg D.par he).trans (v_par h.valida (mem_filter.mp hq).1).2.1)

theorem cantidades (h : UnSitio.Forma D) :
    D.primeros.card = 2 + D.m ∧ (D.Puertos.filter fun a => a.esNudo = true).card = 3*D.m := by
  obtain ⟨he,hd,hi⟩ := reparto h
  have ht := UnSitio.techo h
  have hs := UnSitio.suelo h 3 (fun _ hk => v_puertos h.valida hk)
  have hc : D.Puertos.card = D.primeros.card+D.primeros.card := by
    rw [he,card_union_of_disjoint hd,card_image_iff.mpr hi]
  constructor
  · rcases UnSitio.formas h with ⟨hm,_,hd⟩|⟨hm,_,hd,_⟩ <;> omega
  have he' : (D.Puertos.filter fun a => a.esNudo = true) =
      (range (3*D.m)).image (Puerto.nudo 0) := by
    ext p
    cases p with
    | sitio => simp [Puerto.esNudo]
    | marca => simp [Puerto.esNudo]
    | nudo k t =>
      simp only [mem_filter,nudo_mem,Puerto.esNudo,and_true,mem_image,mem_range,Puerto.nudo.injEq]
      rcases UnSitio.formas h with ⟨hm,_⟩|⟨hm,_,_,hp⟩
      · simp [hm]
      · by_cases hk : k = 0
        · simp [hk,hm,hp]
        · simp [hm,Ne.symm hk,show ¬ k < 1 by omega]
  rw [he',card_image_of_injective _ (fun _ _ he => (Puerto.nudo.inj he).2),card_range]

def polo (a : Puerto) : ℂ := if a.esNudo then -1 else 1

theorem signoTotal (hd : D ∈ lista) : (∏ a ∈ D.primeros, signo D a) = 1 := by
  obtain ⟨h,_,hk⟩ := forma hd
  have hs (a) (ha : a ∈ D.primeros) :
      signo D a = (if D.tipo a = .campo then (1:ℂ) else -1) * (polo a * polo (D.par a)) := by
    have hx := v_ident h.valida (mem_filter.mp ha).1
    cases he : D.tipo a <;> cases hf : a.esNudo <;> cases hg : (D.par a).esNudo <;>
      simp [he,hf,hg,polo,signo] at hx ⊢
  obtain ⟨he,hd',hi⟩ := reparto h
  obtain ⟨hc,hn⟩ := cantidades h
  have hp : (∏ a ∈ D.primeros, polo a) * (∏ a ∈ D.primeros, polo (D.par a)) =
      (-1:ℂ)^(3*D.m) := by
    rw [← prod_image hi,← prod_union hd',← he,← hn]
    unfold polo
    rw [← prod_filter,prod_const]
  have hf : (D.primeros.filter fun a => D.tipo a = .campo) = enlaces D := by
    ext a
    simp only [Diagrama.primeros,enlaces,mem_filter]
    tauto
  have hi' : (D.primeros.filter fun a => ¬D.tipo a = .campo).card = D.m := by
    have hu := filter_card_add_filter_neg_card_eq_card (s:=D.primeros) (fun a => D.tipo a = .campo)
    rw [hf,hk,hc] at hu
    omega
  rw [prod_congr rfl hs,prod_mul_distrib,prod_mul_distrib,hp]
  have ht (a : Puerto) : (if D.tipo a = .campo then (1:ℂ) else -1) =
      (if ¬D.tipo a = .campo then -1 else 1) := by by_cases hz : D.tipo a = .campo <;> simp [hz]
  simp only [ht,← prod_filter,prod_const,hi']
  rcases UnSitio.formas h with ⟨hm,_⟩|⟨hm,_⟩ <;> norm_num [hm]

/-- Enlaces con sus familias distintas. Se eliminan exactamente los
lazos diagonales antes de contar las aristas axiales. -/
def distintos (D : Diagrama) := ∀ a ∈ enlaces D, D.famP a ≠ D.famP (D.par a)

def usa (D : Diagrama) (a : Puerto) := ejes (D.famP a) ∧ ejes (D.famP (D.par a))

def hay (D : Diagrama) := ∃ a ∈ enlaces D, usa D a

def vivos := lista.filter distintos

def conEje := vivos.filter hay

def sinEje := vivos.filter (fun D => ¬hay D)

theorem valorAristas (hd : D ∈ vivos) (t z : ℂ) :
    (∏ a ∈ enlaces D, linea D t z a) = if hay D then (t+z)*z else z^2 := by
  obtain ⟨hd,hn⟩ := mem_filter.mp hd
  obtain ⟨h,_,hk⟩ := forma hd
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hk
  have ha : a ∈ enlaces D := by simp [he]
  have hb : b ∈ enlaces D := by simp [he]
  have hx := excluye h ha hb hab
  have hh : hay D ↔ usa D a ∨ usa D b := by simp [hay,he]
  simp only [he,prod_pair hab,hh]
  unfold usa
  by_cases hu : ejes (D.famP a) ∧ ejes (D.famP (D.par a)) <;>
    by_cases hv : ejes (D.famP b) ∧ ejes (D.famP (D.par b)) <;>
    simp [linea,modelo,hn a ha,hn b hb,hu,hv,mul_comm,sq] at hx ⊢

theorem termino (hd : D ∈ lista) (t z : ℂ) :
    Paralelas.factor referencia D * (∏ a ∈ D.primeros, arco (modelo t z) D a) =
      if distintos D then
        (if D.m = 0 then 1 else 1/3)*(if hay D then (t+z)*z else z^2)
      else 0 := by
  rw [campos,signoTotal hd,one_mul,UnSitio.factor (forma hd).1]
  by_cases hx : distintos D
  · rw [if_pos hx]
    exact congrArg (fun v : ℂ => (if D.m = 0 then 1 else 1/3)*v)
      (valorAristas (D:=D) (mem_filter.mpr ⟨hd,hx⟩) t z)
  rw [if_neg hx]
  unfold distintos at hx
  push_neg at hx
  obtain ⟨a,ha,he⟩ := hx
  have hz : modelo t z (D.famP a) (D.famP (D.par a)) = 0 := by simp [modelo,he]
  rw [prod_eq_zero ha hz,mul_zero]

/-- Multiplicidades enteras con denominador común tres. -/
def cuenta (S : Finset Diagrama) :=
  3*(S.filter fun D => D.m = 0).card + (S.filter fun D => D.m ≠ 0).card

theorem total (S : Finset Diagrama) :
    (∑ D ∈ S, if D.m = 0 then (1:ℂ) else 1/3) = (cuenta S:ℂ) / 3 := by
  rw [← sum_filter_add_sum_filter_not S (fun D => D.m = 0)]
  have h₁ (D : Diagrama) (h : D ∈ S.filter (fun D => D.m = 0)) :
      (if D.m = 0 then (1:ℂ) else 1/3) = 1 := if_pos (mem_filter.mp h).2
  have h₂ (D : Diagrama) (h : D ∈ S.filter (fun D => ¬D.m = 0)) :
      (if D.m = 0 then (1:ℂ) else 1/3) = 1/3 := if_neg (mem_filter.mp h).2
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,cuenta]
  push_cast
  ring

theorem recuento (t z : ℂ) : coeficiente (modelo t z) 1 =
    (cuenta conEje:ℂ)/3*((t+z)*z) + (cuenta sinEje:ℂ)/3*z^2 := by
  change (∑ D ∈ lista, Paralelas.factor referencia D *
    ∏ a ∈ D.primeros, arco (modelo t z) D a) = _
  rw [sum_congr rfl (fun D hd => termino (D:=D) hd t z),← sum_filter]
  conv_rhs =>
    rw [← total,← total,sum_mul,sum_mul,conEje,sinEje,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : hay D <;> simp [h]

theorem criterio :
    (∀ t z : ℂ, coeficiente (modelo t z) 1 = 9*(t+z)*z+18*z^2) ↔
      cuenta conEje = 27 ∧ cuenta sinEje = 54 := by
  constructor
  · intro h
    have h₀ := h 0 1
    have h₁ := h 1 1
    rw [recuento] at h₀ h₁
    have hA : (cuenta conEje:ℂ) = 27 := by linear_combination 3*h₁ - 3*h₀
    have hB : (cuenta sinEje:ℂ) = 54 := by linear_combination 6*h₀ - 3*h₁
    exact ⟨by exact_mod_cast hA,by exact_mod_cast hB⟩
  rintro ⟨h₁,h₂⟩ t z
  rw [recuento,h₁,h₂]
  norm_num
  ring

end
end ReinasEnlace.Uno
