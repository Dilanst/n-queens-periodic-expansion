import ReinasContraccion.Marcada

/-! El puerto marcado se liga al sitio escogido o al tercer puerto
del único nudo cúbico. En los dos casos S son las identidades directas. -/
namespace ReinasContraccion.Dos
open Finset ReinasCoste ReinasEmpareja ReinasNexos
open ReinasExtraccion hiding arista
open ReinasCorrespondencia hiding extremos
open ReinasRecorte ReinasComponentes ReinasDiscos
open ReinasInserta hiding pares
open ReinasContraccion.Marcada
open ReinasTransferencias.Clases (arista correcto inv verifica menor Par bajos posiciones)
open ReinasEtiquetas.Siete (pares extremos)
open ReinasCatalogo.Dos (rangoDos antes)
open ReinasTerna.Puerto (primero)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

structure Codigo where
  m : Bool
  F : Fam
  S : Finset Fam
  z : Par
  G : Fam
  a : Tipo

variable {c : Codigo} {F : Fam} {j i : ℕ} {p : Puerto} {D : Diagrama}

structure Bien (c : Codigo) : Prop where
  hn : c.F ∉ c.S
  ht : c.G = .R ∨ c.G = .C
  he : c.a = .identidad → c.F = c.G
  h₀ : c.m = false → c.S.card = 3 ∧ c.z.1 < 2 ∧ c.z.2 = 0
  h₁ : c.m = true → (c.S.card = 2 ∨ c.S.card = 3) ∧ c.z ∈ pares 3

def extremo (c : Codigo) : Puerto :=
  if c.m then .nudo 0 (menor c.z) else .sitio c.z.1 c.F

def directo (c : Codigo) : Puerto → Puerto
  | .sitio i H => if i < 2 ∧ H ∈ c.S then .sitio (1-i) H else .sitio i H
  | v => v

def red (c : Codigo) : Diagrama where
  q := 2
  m := if c.m then 1 else 0
  dirs j := if j < 2 then if c.m = true ∨ j = c.z.1 then insert c.F c.S else c.S else ∅
  fam k := if c.m = true ∧ k = 0 then c.F else .R
  puertos k := if c.m = true ∧ k = 0 then 3 else 0
  marca := some c.G
  par v := if v = .marca then extremo c else if v = extremo c then .marca
    else if c.m then ReinasTransferencias.Clases.fijo c.F c.S c.z v else directo c v
  tipo v := if v = .marca ∨ v = extremo c then c.a else .identidad

theorem enSitio (hj : j < 2) :
    Puerto.sitio j F ∈ (red c).Puertos ↔ F ∈ c.S ∨ ((c.m = true ∨ j = c.z.1) ∧ F = c.F) := by
  rw [sitio_mem]
  simp only [red,hj,true_and,if_true]
  by_cases hm : c.m = true ∨ j = c.z.1
  · rw [if_pos hm,mem_insert]
    tauto
  rw [if_neg hm]
  tauto

theorem enNudo (i : ℕ) : Puerto.nudo 0 i ∈ (red c).Puertos ↔ c.m = true ∧ i < 3 := by
  cases hm : c.m <;> simp [nudo_mem,red,hm]

theorem punta : extremo c ≠ .marca := by unfold extremo; split <;> simp

theorem famPunta : (red c).famP (extremo c) = c.F := by
  cases hm : c.m <;> simp [red,extremo,hm,Diagrama.famP]

theorem hay (h : Bien c) : extremo c ∈ (red c).Puertos := by
  cases hm : c.m with
  | false =>
    rw [extremo,if_neg (by simp [hm])]
    exact (enSitio (h.h₀ hm).2.1).mpr (.inr ⟨.inr rfl,rfl⟩)
  | true =>
    rw [extremo,if_pos hm]
    exact (enNudo _).mpr ⟨hm,(bajos (h.h₁ hm).2 (.inl rfl)).1⟩

theorem marca : arista (red c) .marca (extremo c) c.a := by
  simp [arista,red,punta]

theorem directa (h : Bien c) (hf : F ∈ c.S) :
    arista (red c) (.sitio 0 F) (.sitio 1 F) .identidad := by
  have hn : F ≠ c.F := fun e => h.hn (e ▸ hf)
  cases hm : c.m <;> simp [arista,red,extremo,hm,hn,hf,directo,ReinasTransferencias.Clases.fijo]

theorem anclas (h : Bien c) (hm : c.m = true) :
    arista (red c) (.sitio 0 c.F) (.nudo 0 c.z.1) .identidad ∧
    arista (red c) (.sitio 1 c.F) (.nudo 0 c.z.2) .identidad := by
  have hz := (h.h₁ hm).2
  obtain ⟨_,hx,hy⟩ := bajos hz (.inl rfl)
  simp [arista,red,extremo,hm,hx.symm,hy.symm,ReinasTransferencias.Clases.fijo,
    (posiciones hz).2.2.symm]

theorem cubre (h : Bien c) (hp : p ∈ (red c).Puertos) :
    p = .marca ∨ p = extremo c ∨
    (∃ H ∈ c.S, p = .sitio 0 H ∨ p = .sitio 1 H) ∨
    (c.m = true ∧ (p = .sitio 0 c.F ∨ p = .sitio 1 c.F ∨
      p = .nudo 0 c.z.1 ∨ p = .nudo 0 c.z.2)) := by
  cases p with
  | marca => exact .inl rfl
  | sitio j F =>
    have hj : j < 2 := ((sitio_mem ..).mp hp).1
    rcases (enSitio hj).mp hp with hf|⟨h',rfl⟩
    · exact .inr (.inr (.inl ⟨F,hf,by simp;omega⟩))
    cases hm : c.m with
    | false =>
      have he := h'.resolve_left (by simp [hm])
      simp [extremo,hm,he]
    | true => exact .inr (.inr (.inr ⟨rfl,by simp;omega⟩))
  | nudo k t =>
    obtain ⟨hk,ht⟩ := (nudo_mem ..).mp hp
    cases hm : c.m with
    | false => simp [red,hm] at hk
    | true =>
      have hk' : k = 0 := by simpa [red,hm] using hk
      subst k
      have ht' : t < 3 := (enNudo _).mp hp |>.2
      rcases ReinasTransferencias.Clases.Cubicos.tresIndices (h.h₁ hm).2 ht' with rfl|rfl|rfl <;>
        simp [hm,extremo]

theorem hayMarca (c : Codigo) : Puerto.marca ∈ (red c).Puertos := (marca_mem _).mpr rfl

theorem hayDirecta (hj : j < 2) (hf : F ∈ c.S) : Puerto.sitio j F ∈ (red c).Puertos :=
  (enSitio hj).mpr (.inl hf)

theorem hayF (hj : j < 2) (hm : c.m = true) : Puerto.sitio j c.F ∈ (red c).Puertos :=
  (enSitio hj).mpr (.inr ⟨.inl hm,rfl⟩)

theorem parejas (h : Bien c) (hp : p ∈ (red c).Puertos) : correcto (red c) p := by
  rcases cubre h hp with rfl|rfl|⟨F,hf,rfl|rfl⟩|⟨hm,hx⟩
  · exact verifica marca (hay h) punta (fun ht => ⟨famPunta.trans (h.he ht),by simp [Puerto.esNudo]⟩)
  · exact verifica (inv marca) (hayMarca c) (Ne.symm punta)
      (fun ht => ⟨(famPunta.trans (h.he ht)).symm,by simp [Puerto.esNudo]⟩)
  · exact verifica (directa h hf) (hayDirecta Nat.one_lt_two hf) (by simp)
      (by simp [Diagrama.famP,Puerto.esNudo])
  · exact verifica (inv (directa h hf)) (hayDirecta Nat.zero_lt_two hf) (by simp)
      (by simp [Diagrama.famP,Puerto.esNudo])
  obtain ⟨hu,hv,_⟩ := posiciones (h.h₁ hm).2
  obtain ⟨ha,hb⟩ := anclas h hm
  rcases hx with rfl|rfl|rfl|rfl
  · exact verifica ha ((enNudo _).mpr ⟨hm,hu⟩) (by simp)
      (by simp [red,hm,Diagrama.famP,Puerto.esNudo])
  · exact verifica hb ((enNudo _).mpr ⟨hm,hv⟩) (by simp)
      (by simp [red,hm,Diagrama.famP,Puerto.esNudo])
  · exact verifica (inv ha) (hayF Nat.zero_lt_two hm) (by simp)
      (by simp [red,hm,Diagrama.famP,Puerto.esNudo])
  · exact verifica (inv hb) (hayF Nat.one_lt_two hm) (by simp)
      (by simp [red,hm,Diagrama.famP,Puerto.esNudo])

theorem fuera (h : Bien c) (hp : p ∉ (red c).Puertos) :
    (red c).par p = p ∧ (red c).tipo p = .identidad := by
  have hx : p ≠ .marca := fun e => hp (e.symm ▸ hayMarca c)
  have hy : p ≠ extremo c := fun e => hp (e.symm ▸ hay h)
  simp only [red,hx,hy,or_self,if_false,and_true]
  cases p with
  | marca => contradiction
  | sitio j F =>
    by_cases hj : j < 2
    · have hf : F ∉ c.S := fun hh => hp (hayDirecta hj hh)
      cases hm : c.m with
      | false => simp [directo,hf]
      | true =>
        have hn : F ≠ c.F := fun e => hp (e.symm ▸ hayF hj hm)
        simp [ReinasTransferencias.Clases.fijo,hf,hn]
    simp [ReinasTransferencias.Clases.fijo,directo,hj]
  | nudo k t =>
    cases hm : c.m with
    | false => rfl
    | true =>
      by_cases hk : k = 0
      · subst k
        obtain ⟨hu,hv,_⟩ := posiciones (h.h₁ hm).2
        have hn : ¬ t < 3 := fun hh => hp ((enNudo _).mpr ⟨hm,hh⟩)
        simp [ReinasTransferencias.Clases.fijo,show t ≠ c.z.1 by omega,show t ≠ c.z.2 by omega]
      simp [ReinasTransferencias.Clases.fijo,hk]

theorem valida (h : Bien c) : (red c).Valido := by
  refine ⟨?_,?_,?_,?_,?_,fun _ hp => (parejas h hp).1,fun _ => fuera h,fun _ hp => (parejas h hp).2⟩
  · intro j hj
    change j < 2 at hj
    cases hm : c.m with
    | false =>
      simp only [red,hj,hm,if_true,Bool.false_eq_true,false_or]
      split <;> simp [card_insert_of_not_mem h.hn,(h.h₀ hm).1]
    | true =>
      simp only [red,hj,hm,if_true,true_or,card_insert_of_not_mem h.hn]
      have := (h.h₁ hm).1;omega
  · intro j hj
    change 2 ≤ j at hj
    simp [red,not_lt.mpr hj]
  · intro k hk
    cases hm : c.m <;> simp [red,hm] at hk
    simp [red,hm,hk]
  · intro k hk
    cases hm : c.m
    · simp [red,hm]
    simp [red,hm] at hk
    simp [red,hm,show k ≠ 0 by omega]
  · intro G hg
    have he := Option.some.inj (show some c.G = some G from hg)
    rw [← he]; exact h.ht

theorem dos (h : Bien c) : 1 < c.S.card := by
  cases hm : c.m
  · rw [(h.h₀ hm).1];decide
  have := (h.h₁ hm).1;omega

theorem conexa (h : Bien c) : (red c).Conexo := by
  obtain ⟨F,hf⟩ := card_pos.mp (Nat.lt_trans Nat.zero_lt_one (dos h))
  refine ⟨⟨_,hayMarca c⟩,?_⟩
  rintro Z hc ⟨p,hp,hp'⟩ q hq
  have e {p q : Puerto} {τ : Tipo} (he : arista (red c) p q τ) (hp : p ∈ (red c).Puertos) :
      p.vertice ∈ Z ↔ q.vertice ∈ Z := by
    have hq := (v_par (valida h) hp).1
    rw [he.1] at hq
    have h₁ := hc p hp
    have h₂ := hc q hq
    rw [he.1] at h₁
    rw [he.2.1] at h₂
    exact ⟨h₁,h₂⟩
  have hs : Vertice.sitio 0 ∈ Z ↔ Vertice.sitio 1 ∈ Z := e (directa h hf) (hayDirecta Nat.zero_lt_two hf)
  have hn (hm : c.m = true) : Vertice.sitio 0 ∈ Z ↔ Vertice.nudo 0 ∈ Z :=
    e (anclas h hm).1 (hayF Nat.zero_lt_two hm)
  have hx : Vertice.sitio 0 ∈ Z ↔ (extremo c).vertice ∈ Z := by
    cases hm : c.m with
    | true => rw [extremo,if_pos hm];exact hn hm
    | false =>
      rw [extremo,if_neg (by simp [hm])]
      have := (h.h₀ hm).2.1
      rcases (show c.z.1 = 0 ∨ c.z.1 = 1 by omega) with h|h
      · simp [h,Puerto.vertice]
      simpa only [h,Puerto.vertice] using hs
  have todo (v : Puerto) (hv : v ∈ (red c).Puertos) : Vertice.sitio 0 ∈ Z ↔ v.vertice ∈ Z := by
    rcases cubre h hv with rfl|rfl|⟨G,_,rfl|rfl⟩|⟨hm,hv⟩
    · exact hx.trans (e marca (hayMarca c)).symm
    · exact hx
    · rfl
    · exact hs
    rcases hv with rfl|rfl|rfl|rfl
    · rfl
    · exact hs
    · exact hn hm
    · exact hn hm
  exact (todo q hq).mp ((todo p hp).mpr hp')

theorem coste (h : Bien c) : (red c).k + (red c).xb = 1 := by
  cases ha : c.a with
  | identidad => simp [Diagrama.xb,Diagrama.k,red,ha]
  | campo =>
    have he : extremos (red c) = {Puerto.marca,extremo c} := by
      ext p
      rw [extremos,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,hp⟩
        by_contra hn
        simp [red,hn] at hp
      · rintro (rfl|rfl)
        · exact ⟨hayMarca c,(marca (c:=c)).2.2.1.trans ha⟩
        exact ⟨hay h,(marca (c:=c)).2.2.2.trans ha⟩
    have h₁ := ReinasNudos.Puentes.unPar (valida h) (by rw [he]; simp [Ne.symm (punta (c:=c))])
    rw [h₁]
    simp [Diagrama.xb,red,ha]

theorem ninguna (h : Bien c) : (red c).f = 0 := by
  cases hm : c.m with
  | false => simp [Diagrama.f,red,hm]
  | true =>
    refine card_eq_zero.mpr (eq_empty_of_forall_not_mem ?_)
    intro k hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    have hk' : k = 0 := by simpa [red,hm] using hk
    subst k
    exact hn ⟨0,c.F,c.z.1,Nat.zero_lt_two,((sitio_mem ..).mp (hayF Nat.zero_lt_two hm)).2,
      (anclas h hm).1.2.2.1,(anclas h hm).1.1⟩

theorem rango (h : Bien c) : (red c).rango = 2 := by
  have hu (F) (hf : F ∈ c.S) : (red c).Unido F 0 1 := by
    have hd := directa h hf
    exact ⟨Nat.zero_lt_two,Nat.one_lt_two,((sitio_mem ..).mp (hayDirecta Nat.zero_lt_two hf)).2,
      ((sitio_mem ..).mp (hayDirecta Nat.one_lt_two hf)).2,hd.2.2.1,hd.2.2.2,.inl hd.1⟩
  obtain ⟨F,hF,G,hG,hn⟩ := one_lt_card.mp (dos h)
  exact rangoDos rfl hn (hu F hF) (hu G hG)

theorem clasifica (h : Bien c) : Nudos.lista (red c) := by
  refine .inr (.inr ⟨rfl,coste h,?_⟩)
  cases hm : c.m with
  | false =>
    obtain ⟨hc,hi,_⟩ := h.h₀ hm
    have hj : 1-c.z.1 < 2 := by omega
    have hn : c.z.1 ≠ 1-c.z.1 := by omega
    have hj' : (red c).dirs (1-c.z.1) = c.S := by simp [red,hj,hm,hn.symm]
    have hi' : (red c).dirs c.z.1 = insert c.F c.S := by simp [red,hi]
    refine .inl ⟨by simp [red,hm],c.z.1,hi,1-c.z.1,hj,hn,c.F,?_,?_,?_,?_,?_,?_⟩
    · rw [(marca (c:=c)).1,extremo,if_neg (by simp [hm])]
    · rw [hj'];exact h.hn
    · rw [hi',hj']
    · rw [hi',card_insert_of_not_mem h.hn,hc]
    · rw [hj',hc]
    rw [hj']
    intro F hf
    have he := directa h hf
    rcases (show c.z.1 = 0 ∨ c.z.1 = 1 by omega) with heq|heq <;> rw [heq]
    · exact ⟨he.2.2.2,he.2.1⟩
    exact ⟨he.2.2.1,he.1⟩
  | true =>
    have hd (j) (hj : j < 2) : (red c).dirs j = insert c.F c.S := by simp [red,hm,hj]
    have hf : (red c).fam 0 = c.F := by simp [red,hm]
    refine .inr ⟨by simp [red,hm],by simp [red,hm],⟨menor c.z,?_⟩,?_,?_,?_⟩
    · rw [(marca (c:=c)).1,extremo,if_pos hm]
    · rw [hd 0 Nat.zero_lt_two,hd 1 Nat.one_lt_two]
    · intro j hj
      change j < 2 at hj
      rw [hd _ hj,hf]
      refine ⟨mem_insert_self _ _,?_⟩
      obtain ⟨ha,hb⟩ := anclas h hm
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact ⟨ha.2.2.1,_,ha.1⟩
      exact ⟨hb.2.2.1,_,hb.1⟩
    rw [hd 0 Nat.zero_lt_two,hf]
    intro F hF hn
    have hd := directa h ((mem_insert.mp hF).resolve_left hn)
    exact ⟨hd.2.2.1,hd.1⟩

theorem pertenece (h : Bien c) : red c ∈ grupo 2 := by
  have hr := rango h
  have hj := coste h
  have hf := ninguna h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,clasifica h⟩,
    Nat.zero_lt_two⟩,hf,?_,(Nudos.rangoDos (D:=red c) rfl).2 hr⟩,rfl⟩
  · apply ((sumasFinitas 1 ReinasFisica.Ordinarios.referencia).2.choose_spec.1 _).mpr
    refine ⟨valida h,conexa h,by simp [red],?_⟩
    rw [Diagrama.coste,hr,hf,show (red c).q = 2 from rfl]
    omega
  rw [hj,show (red c).q = 2 from rfl]

def coincide (D : Diagrama) (c : Codigo) : Prop :=
  D.q = 2 ∧ D.m = (red c).m ∧ D.dirs = (red c).dirs ∧ D.puertos = (red c).puertos ∧
  D.fam = (red c).fam ∧ D.marca = some c.G ∧ arista D .marca (extremo c) c.a ∧
  (∀ F ∈ c.S, arista D (.sitio 0 F) (.sitio 1 F) .identidad) ∧
  (c.m = true → arista D (.sitio 0 c.F) (.nudo 0 c.z.1) .identidad ∧
    arista D (.sitio 1 c.F) (.nudo 0 c.z.2) .identidad)

theorem extiende (h : Bien c) (hv : D.Valido) (hc : coincide D c) : D = red c := by
  obtain ⟨hq,hm,hd,hp,hf,hg,hx,ht,ha⟩ := hc
  have he : D.Puertos = (red c).Puertos := by
    simp only [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,Diagrama.puertosMarca,
      hd,hq,hp,hm,hg,show (red c).q = 2 from rfl,show (red c).marca = some c.G from rfl]
  have eq (p : Puerto) : D.par p = (red c).par p ∧ D.tipo p = (red c).tipo p := by
    have aux {p q : Puerto} {a : Tipo} (h₁ : arista D p q a) (h₂ : arista (red c) p q a) :
        D.par p = (red c).par p ∧ D.tipo p = (red c).tipo p :=
      ⟨h₁.1.trans h₂.1.symm,h₁.2.2.1.trans h₂.2.2.1.symm⟩
    by_cases hh : p ∈ (red c).Puertos
    · rcases cubre h hh with rfl|rfl|⟨F,hF,rfl|rfl⟩|⟨h',hh⟩
      · exact aux hx marca
      · exact aux (inv hx) (inv marca)
      · exact aux (ht F hF) (directa h hF)
      · exact aux (inv (ht F hF)) (inv (directa h hF))
      rcases hh with rfl|rfl|rfl|rfl
      · exact aux (ha h').1 (anclas h h').1
      · exact aux (ha h').2 (anclas h h').2
      · exact aux (inv (ha h').1) (inv (anclas h h').1)
      · exact aux (inv (ha h').2) (inv (anclas h h').2)
    obtain ⟨h₀,h₁⟩ := fuera h hh
    rw [← he] at hh
    obtain ⟨h₂,h₃⟩ := v_fuera hv hh
    exact ⟨h₂.trans h₀.symm,h₃.trans h₁.symm⟩
  exact Diagrama.ext hq hd hm hf hp hg (funext fun p => (eq p).1) (funext fun p => (eq p).2)

theorem parDe (hv : D.Valido) {q : Puerto} {a : Tipo} (hp : p ∈ D.Puertos)
    (ht : D.tipo p = a) (he : D.par p = q) : arista D p q a := by
  subst q
  obtain ⟨_,hi,_,hc⟩ := v_par hv hp
  exact ⟨rfl,hi,ht,hc.trans ht⟩

theorem completo (hd : D ∈ grupo 2) : ∃ c, Bien c ∧ red c = D := by
  obtain ⟨hd,hq⟩ := mem_filter.mp hd
  obtain ⟨hv,hm,_,_,hl⟩ := partida hd
  have hp := ReinasRetorno.Marca.marcada hm
  obtain ⟨G,hg⟩ := Option.ne_none_iff_exists'.mp hm
  have ht := hv.2.2.2.2.1 _ hg
  have he (ha : D.tipo .marca = .identidad) : D.famP (D.par .marca) = G :=
    (v_ident hv hp ha).1.trans (by simp [Diagrama.famP,hg])
  rcases hl with ⟨h,_⟩|⟨h,_⟩|⟨_,_,h|h⟩
  · omega
  · omega
  · obtain ⟨h₀,i,hi,j,hj,hn,F,hF,hx,hy,_,hs,hb⟩ := h
    let c : Codigo := ⟨false,F,D.dirs j,(i,0),G,D.tipo .marca⟩
    have hh : Bien c := by
      refine ⟨hx,ht,fun e => ?_,fun _ => ⟨hs,by change i < 2;omega,rfl⟩,by simp [c]⟩
      have h := he e
      rw [hF] at h
      exact h
    refine ⟨c,hh,(extiende hh hv ?_).symm⟩
    refine ⟨hq,h₀,?_,?_,?_,hg,parDe hv hp rfl hF,?_,by simp [c]⟩
    · funext k
      by_cases hk : k < 2
      · rcases (show k = i ∨ k = j by omega) with rfl|rfl
        · simp [red,c,hk,hy]
        simp [red,c,hk,hn.symm]
      simp [red,hk,v_dirs hv (i:=k) (by omega)]
    · funext k;simpa [red,c] using (v_norm hv (κ:=k) (by omega)).1
    · funext k;simpa [red,c] using (v_norm hv (κ:=k) (by omega)).2
    intro H hH
    obtain ⟨ha,hb'⟩ := hb H hH
    have h' := parDe hv ((sitio_mem ..).mpr ⟨hj,hH⟩) ha hb'
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact inv h'
    exact h'
  obtain ⟨h₁,h₃,⟨t,hT⟩,hd',hu,hb⟩ := h
  have h0 : 0 < D.q := by omega
  have h1 : 1 < D.q := by omega
  obtain ⟨hF,ha,⟨v,hv'⟩⟩ := hu 0 h0
  obtain ⟨hF',ha',⟨w,hw'⟩⟩ := hu 1 h1
  have ap := parDe hv ((sitio_mem ..).mpr ⟨h0,hF⟩) ha hv'
  have bp := parDe hv ((sitio_mem ..).mpr ⟨h1,hF'⟩) ha' hw'
  have cp := parDe hv hp rfl hT
  have lt {p : Puerto} {u : ℕ} (hp : p ∈ D.Puertos) (he : D.par p = .nudo 0 u) : u < 3 := by
    have hh := (v_par hv hp).1
    rw [he] at hh
    rw [← h₃]
    exact ((nudo_mem ..).mp hh).2
  have ht' := lt hp hT
  have hv'' := lt ((sitio_mem ..).mpr ⟨h0,hF⟩) hv'
  have hw'' := lt ((sitio_mem ..).mpr ⟨h1,hF'⟩) hw'
  have hne : v ≠ w := by intro e; have hh := ap.2.1;rw [e,bp.2.1] at hh;simp at hh
  have hn₁ : t ≠ v := by intro e; have hh := cp.2.1;rw [e,ap.2.1] at hh;contradiction
  have hn₂ : t ≠ w := by intro e; have hh := cp.2.1;rw [e,bp.2.1] at hh;contradiction
  have hz : (v,w) ∈ pares 3 := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr hv'',mem_range.mpr hw''⟩,hne⟩
  have hh : t = menor (v,w) := by
    rcases ReinasTransferencias.Clases.Cubicos.tresIndices hz ht' with h|h|h
    · exact (hn₁ h).elim
    · exact (hn₂ h).elim
    exact h
  let c : Codigo := ⟨true,D.fam 0,(D.dirs 0).erase (D.fam 0),(v,w),G,D.tipo .marca⟩
  have hn : Bien c := by
    refine ⟨not_mem_erase _ _,ht,fun e => ?_,by simp [c],fun _ => ⟨?_,hz⟩⟩
    · have h := he e;rw [hT] at h;exact h
    simp only [c,card_erase_of_mem hF]
    have := v_card hv h0
    omega
  refine ⟨c,hn,(extiende hn hv ?_).symm⟩
  refine ⟨hq,h₁,?_,?_,?_,hg,?_,?_,fun _ => ⟨ap,bp⟩⟩
  · funext k
    by_cases hk : k < 2
    · have he : D.dirs k = D.dirs 0 := by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
        · rfl
        exact hd'.symm
      simp [red,c,hk,insert_erase hF,he]
    simp [red,hk,v_dirs hv (i:=k) (by omega)]
  · funext k
    by_cases hk : k = 0
    · simp [red,c,hk,h₃]
    simp [red,c,hk,(v_norm hv (κ:=k) (by omega)).1]
  · funext k
    by_cases hk : k = 0
    · simp [red,c,hk]
    simp [red,c,hk,(v_norm hv (κ:=k) (by omega)).2]
  · rw [hh] at cp;exact cp
  intro H hH
  obtain ⟨hn,hH'⟩ := mem_erase.mp hH
  obtain ⟨ha'',hp'⟩ := hb H hH' hn
  exact parDe hv ((sitio_mem ..).mpr ⟨h0,hH'⟩) ha'' hp'

theorem recupera (h : Bien c) :
    ((red c).dirs 0).erase c.F = c.S := by
  simp only [red,if_pos Nat.zero_lt_two]
  split
  · exact erase_insert h.hn
  exact erase_eq_of_not_mem h.hn

theorem inyectiva {d : Codigo} (h : Bien c) (g : Bien d) (he : red c = red d) : c = d := by
  have hm : c.m = d.m := by
    have h' := congrArg Diagrama.m he
    cases hc : c.m <;> cases hd : d.m <;> simp [red,hc,hd] at h' ⊢
  have hg : c.G = d.G := Option.some.inj (congrArg Diagrama.marca he)
  have ha : c.a = d.a := by
    have h' := (marca (c:=c)).2.2.1
    rw [he,(marca (c:=d)).2.2.1] at h'
    exact h'.symm
  have hx : extremo c = extremo d := by rw [← (marca (c:=c)).1,← (marca (c:=d)).1,he]
  have hf : c.F = d.F := by rw [← famPunta (c:=c),← famPunta (c:=d),he,hx]
  have hs : c.S = d.S := by rw [← recupera h,← recupera g,he,hf]
  have hz : c.z = d.z := by
    cases hc : c.m with
    | false =>
      have hd := hm.symm.trans hc
      simp [extremo,hc,hd] at hx
      exact Prod.ext hx.1 ((h.h₀ hc).2.2.trans (g.h₀ hd).2.2.symm)
    | true =>
      obtain ⟨h₀,h₁⟩ := anclas h hc
      obtain ⟨g₀,g₁⟩ := anclas g (hm.symm.trans hc)
      have h₀' := h₀.1
      have h₁' := h₁.1
      rw [he,hf,g₀.1] at h₀'
      rw [he,hf,g₁.1] at h₁'
      exact Prod.ext (Puerto.nudo.inj h₀'.symm).2 (Puerto.nudo.inj h₁'.symm).2
  cases c
  cases d
  simp only at hm hg ha hf hs hz
  simp [hm,hg,ha,hf,hs,hz]

def directas (c : Codigo) := c.S.image (Puerto.sitio 0)

def otros (c : Codigo) := (red c).primeros.erase (primero (red c))

theorem enOtros (h : Bien c) : directas c ⊆ otros c := by
  intro p hp
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
  have hx := (directa h hF).1
  refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hayDirecta Nat.zero_lt_two hF,by rw [hx];exact antes _ _⟩⟩
  intro he
  have hy := (ReinasTerna.Puerto.orientacion (valida h) (by simp [red])).2
  rw [← he,hx] at hy
  simp at hy

theorem signos (h : Bien c) (hp : p ∈ otros c) :
    ReinasFisica.Ordinarios.signo (red c) p = if p ∈ directas c then -1 else 1 := by
  obtain ⟨hp',ho⟩ := mem_filter.mp (mem_of_mem_erase hp)
  obtain ⟨hx,hy⟩ := ReinasRetorno.Marca.ajeno (valida h) hp
  rcases cubre h hp' with rfl|rfl|⟨F,hF,rfl|rfl⟩|⟨hm,hp'⟩
  · contradiction
  · exact (hy (marca (c:=c)).2.1).elim
  · have he := directa h hF
    simp only [if_pos (show Puerto.sitio 0 F ∈ directas c from mem_image_of_mem _ hF),
      ReinasFisica.Ordinarios.signo,he.1,he.2.2.1,Puerto.esNudo]
  · rw [(directa h hF).2.1] at ho
    exact (not_lt.mpr (antes F F).le ho).elim
  obtain ⟨ha,hb⟩ := anclas h hm
  rcases hp' with rfl|rfl|rfl|rfl <;>
    simp [ReinasFisica.Ordinarios.signo,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,
      hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,Puerto.esNudo,directas,h.hn]

theorem producto (h : Bien c) :
    (∏ p ∈ otros c, ReinasFisica.Ordinarios.signo (red c) p) = (-1:ℂ)^c.S.card := by
  have he : (otros c).filter (fun p => p ∈ directas c) = directas c := by
    ext p
    rw [mem_filter]
    exact and_iff_right_of_imp fun e => enOtros h e
  rw [prod_congr rfl (fun p hp => signos h hp),← prod_filter,he,prod_const,directas,
    card_image_of_injective _ (show Function.Injective (Puerto.sitio 0) from
      fun _ _ e => (Puerto.sitio.inj e).2)]

def escala (m : Bool) : ℂ := if m then 1/12 else -(1/4)

theorem factorSigno (c : Codigo) : factor (red c) * ReinasRetorno.Marca.signo (red c) = escala c.m := by
  have hc (k : Fin (red c).m) : (red c).puertos k = 3 := by
    have hk := k.isLt
    cases hm : c.m <;> simp [red,hm] at hk
    simp [red,hm,hk]
  rw [factor,prod_congr rfl (fun k _ => congrArg pesoNudo (hc k)),prod_const,card_univ,
    Fintype.card_fin,ReinasRetorno.Marca.signo,(marca (c:=c)).1]
  cases hm : c.m <;> norm_num [extremo,hm,escala,Puerto.esNudo,red,pesoNudo,Nat.factorial]

theorem precio (h : Bien c) :
    cargo (red c) = (-1:ℂ)^c.S.card * (escala c.m * peso c.G c.F c.a) := by
  rw [cargo,factorSigno,(marca (c:=c)).1,(marca (c:=c)).2.2.1,famPunta,
    show (red c).marca.getD .R = c.G from rfl]
  rw [show (∏ p ∈ (red c).primeros.erase (primero (red c)), ReinasFisica.Ordinarios.signo (red c) p) =
    (-1:ℂ)^c.S.card from producto h]
  ring

abbrev Datos := Fam × Finset Fam × Par × Fam × Tipo

def cod (m : Bool) (x : Datos) : Codigo := ⟨m,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩

def conjuntos (m : Bool) (F : Fam) :=
  let T := (univ : Finset Fam).erase F
  if m then T.powersetCard 2 ∪ T.powersetCard 3 else T.powersetCard 3

def puntos (m : Bool) := if m then pares 3 else range 2 ×ˢ ({0} : Finset ℕ)

def datos (m : Bool) :=
  ((univ : Finset Fam) ×ˢ (univ : Finset (Finset Fam)) ×ˢ puntos m ×ˢ cargos).filter
    fun x => x.2.1 ∈ conjuntos m x.1 ∧ (x.2.2.2.2 = .identidad → x.1 = x.2.2.2.1)

theorem enDatos (m : Bool) (x : Datos) : x ∈ datos m ↔ Bien (cod m x) := by
  rcases x with ⟨F,S,z,G,a⟩
  have hs : S ⊆ univ.erase F ↔ F ∉ S := by
    constructor
    · exact fun h ha => (mem_erase.mp (h ha)).1 rfl
    · exact fun h _ hx => mem_erase.mpr ⟨fun e => h (e ▸ hx),mem_univ _⟩
  have ha : a ∈ ({Tipo.campo,Tipo.identidad} : Finset Tipo) := by cases a <;> simp
  simp only [datos,mem_filter,mem_product,cargos,ha,mem_univ,true_and,and_true]
  simp only [mem_insert,mem_singleton]
  cases m with
  | false =>
    simp only [conjuntos,puntos,Bool.false_eq_true,if_false,mem_powersetCard,hs,mem_product,
      mem_range,mem_singleton]
    constructor
    · rintro ⟨⟨⟨hz,hz'⟩,hg⟩,⟨hn,hS⟩,he⟩
      exact ⟨hn,hg,he,fun _ => ⟨hS,hz,hz'⟩,by simp [cod]⟩
    intro h
    obtain ⟨hS,hz,hz'⟩ := h.h₀ rfl
    exact ⟨⟨⟨hz,hz'⟩,h.ht⟩,⟨h.hn,hS⟩,h.he⟩
  | true =>
    simp only [conjuntos,puntos,if_true,mem_union,mem_powersetCard,hs,← and_or_left]
    constructor
    · rintro ⟨⟨hz,hg⟩,⟨hn,hS⟩,he⟩
      exact ⟨hn,hg,he,by simp [cod],fun _ => ⟨hS,hz⟩⟩
    intro h
    obtain ⟨hS,hz⟩ := h.h₁ rfl
    exact ⟨⟨hz,h.ht⟩,⟨h.hn,hS⟩,h.he⟩

def parte (m : Bool) := (grupo 2).filter fun D => D.m = if m then 1 else 0

theorem suma (m : Bool) :
    (∑ D ∈ parte m, cargo D) =
      ∑ x ∈ datos m, (-1:ℂ)^x.2.1.card * (escala m * peso x.2.2.2.1 x.1 x.2.2.2.2) := by
  symm
  refine sum_bij (fun x _ => red (cod m x)) ?_ ?_ ?_
    (fun x hx => (precio ((enDatos m x).mp hx)).symm)
  · exact fun x hx => mem_filter.mpr ⟨pertenece ((enDatos m x).mp hx),rfl⟩
  · intro x hx y hy he
    have e := inyectiva ((enDatos m x).mp hx) ((enDatos m y).mp hy) he
    exact congrArg (fun c : Codigo => (c.F,c.S,c.z,c.G,c.a)) e
  intro D hD
  obtain ⟨hD,hm⟩ := mem_filter.mp hD
  obtain ⟨c,hc,rfl⟩ := completo hD
  have he : m = c.m := by
    cases h : c.m <;> cases m <;> simp [red,h] at hm ⊢
  subst m
  exact ⟨(c.F,c.S,c.z,c.G,c.a),(enDatos _ _).mpr hc,rfl⟩

theorem porFamilia (m : Bool) (F : Fam) :
    (∑ S ∈ conjuntos m F, ∑ _ ∈ puntos m, ∑ u ∈ cargos,
      if (u.2 = .identidad → F = u.1) then
        (-1:ℂ)^S.card * (escala m * peso u.1 F u.2) else 0) =
    if m then mide F else mide F / 2 := by
  have he (S : Finset Fam) :
      (∑ _ ∈ puntos m, ∑ u ∈ cargos, if (u.2 = .identidad → F = u.1) then
        (-1:ℂ)^S.card * (escala m * peso u.1 F u.2) else 0) =
        (-1:ℂ)^S.card * ((puntos m).card * (escala m * mide F)) := by
    rw [sum_const,nsmul_eq_mul,← agrupa F]
    simp only [mul_sum,mul_ite,mul_zero]
    exact sum_congr rfl fun _ _ => by split <;> ring
  let T := (univ : Finset Fam).erase F
  have hc : T.card = 3 := ReinasNudos.Puentes.tres F
  rw [sum_congr rfl (fun S _ => he S)]
  cases m with
  | false =>
    change (∑ S ∈ T.powersetCard 3, (-1:ℂ)^S.card * ((puntos false).card * (escala false * mide F))) = _
    rw [ReinasTransferencias.Clases.Cubicos.cuentaT,hc]
    norm_num [puntos,escala,Nat.choose]
    ring
  | true =>
    change (∑ S ∈ T.powersetCard 2 ∪ T.powersetCard 3, (-1:ℂ)^S.card * ((puntos true).card * (escala true * mide F))) = _
    rw [sum_union (T.pairwise_disjoint_powersetCard (by decide : 2 ≠ 3)),
      ReinasTransferencias.Clases.Cubicos.cuentaT,ReinasTransferencias.Clases.Cubicos.cuentaT,hc]
    norm_num [puntos,escala,Nat.choose,ReinasEtiquetas.Siete.seis]
    ring

theorem precioParte (m : Bool) : (∑ D ∈ parte m, cargo D) = if m then 1 else 1/2 := by
  rw [suma,datos,sum_filter,sum_product]
  have aux (F : Fam) :
      (∑ x ∈ (univ : Finset (Finset Fam)) ×ˢ puntos m ×ˢ cargos,
        if x.1 ∈ conjuntos m F ∧ (x.2.2.2 = .identidad → F = x.2.2.1) then
          (-1:ℂ)^x.1.card * (escala m * peso x.2.2.1 F x.2.2.2) else 0) =
      if m then mide F else mide F/2 := by
    rw [sum_product,← porFamilia]
    have ht : conjuntos m F = univ.filter (fun S => S ∈ conjuntos m F) := by ext; simp
    conv_rhs => rw [ht,sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_product]
    by_cases h : S ∈ conjuntos m F <;> simp [h]
  rw [sum_congr rfl (fun F _ => aux F),ReinasCatalogo.Dos.sumaFam]
  cases m <;> norm_num [mide,show Fam.C ≠ Fam.R by decide,
    show Fam.D ≠ Fam.R by decide,show Fam.D ≠ Fam.C by decide,
    show Fam.A ≠ Fam.R by decide,show Fam.A ≠ Fam.C by decide]

theorem importe : Marcada.importe 2 = 3/2 := by
  have he : parte false = (grupo 2).filter fun D => ¬ D.m = 1 := by
    refine filter_congr fun D hd => ?_
    obtain ⟨hh,hq⟩ := mem_filter.mp hd
    have := (partida hh).2.2.2.2
    simp only [Bool.false_eq_true,if_false]
    rcases this with ⟨h,_⟩|⟨h,_⟩|⟨_,_,⟨h,_⟩|⟨h,_⟩⟩ <;> omega
  have ht := precioParte true
  have hf := precioParte false
  rw [he] at hf
  unfold parte at ht
  simp only [if_true] at ht
  simp only [Bool.false_eq_true,if_false] at hf
  rw [Marcada.importe,← sum_filter_add_sum_filter_not (grupo 2) (fun D => D.m = 1),ht,hf]
  norm_num

end
end ReinasContraccion.Dos
