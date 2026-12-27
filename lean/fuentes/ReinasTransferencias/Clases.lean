import ReinasNudos

/-! Los dos sitios fijan el mismo nudo por dos puertos ordenados. El
campo une el puerto restante al otro eje, o cierra un bucle en el
cuártico. Se conserva el catálogo completo, incluidos los pesos cero. -/
namespace ReinasTransferencias.Clases
open Finset ReinasCoste ReinasNexos ReinasEmpareja
open ReinasFisica.Ordinarios
open ReinasEtiquetas.Siete (grupo pertenece identidades extremos puntas
  enBoca total enExtremos pares asignacion asigna Caso)
open ReinasCatalogo.Dos (antes rangoDos cuatroFamilias sumaFam)
open ReinasNudos.Puentes (unPar)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

abbrev Par := ℕ × ℕ
variable {D : Diagrama} {a b F : Fam} {l i j t : ℕ} {p q : Puerto} {z : Par} {S : Finset Fam}

def menor (z : Par) : ℕ :=
  if z.1 ≠ 0 ∧ z.2 ≠ 0 then 0 else if z.1 ≠ 1 ∧ z.2 ≠ 1 then 1 else 2

def mayor (z : Par) := 6 - (z.1 + z.2 + menor z)

theorem posiciones (hz : z ∈ pares l) : z.1 < l ∧ z.2 < l ∧ z.1 ≠ z.2 := by
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  exact ⟨mem_range.mp (mem_product.mp h).1,mem_range.mp (mem_product.mp h).2,h'⟩

theorem bajos (hz : z ∈ pares l) (hl : l = 3 ∨ l = 4) :
    menor z < l ∧ menor z ≠ z.1 ∧ menor z ≠ z.2 := by
  obtain ⟨h₁,h₂,hn⟩ := posiciones hz
  unfold menor
  split_ifs <;> omega

theorem altos (hz : z ∈ pares 4) :
    mayor z < 4 ∧ mayor z ≠ z.1 ∧ mayor z ≠ z.2 ∧ mayor z ≠ menor z := by
  obtain ⟨h₁,h₂,hn⟩ := posiciones hz
  unfold mayor menor
  split_ifs <;> omega

theorem cubre (hz : z ∈ pares l) (hl : l = 3 ∨ l = 4) (ht : t < l)
    (h₁ : t ≠ z.1) (h₂ : t ≠ z.2) : t = menor z ∨ (l = 4 ∧ t = mayor z) := by
  obtain ⟨ha,hb,hn⟩ := posiciones hz
  unfold mayor menor
  split_ifs <;> omega

/-- En el cúbico b es la familia de la salida al sitio i. En el
cuártico b = a e i = 0 fijan una representación única. -/
def buena (l : ℕ) (a b : Fam) (i : ℕ) (S : Finset Fam) :=
  a ∉ S ∧ b ∉ S ∧
    ((l = 3 ∧ a ≠ b ∧ i < 2 ∧ S.card = 2) ∨
     (l = 4 ∧ a = b ∧ i = 0 ∧ (S.card = 2 ∨ S.card = 3)))

theorem aridad (h : buena l a b i S) : l = 3 ∨ l = 4 :=
  h.2.2.imp And.left And.left

theorem indices (h : buena l a b i S) : i < 2 ∧ (l = 4 ↔ a = b) := by
  rcases h.2.2 with ⟨rfl,hn,hi,_⟩|⟨rfl,rfl,rfl,_⟩
  · simp [hn,hi]
  · simp

theorem separa (h : buena l a b i S) (hf : F ∈ S) : F ≠ a ∧ F ≠ b :=
  ⟨fun e => h.1 (e ▸ hf),fun e => h.2.1 (e ▸ hf)⟩

def familias (a b : Fam) (i : ℕ) (S : Finset Fam) (j : ℕ) :=
  if j < 2 then if j = i then insert a (insert b S) else insert a S else ∅

def izq (z : Par) := Puerto.nudo 0 (menor z)

def der (a b : Fam) (i : ℕ) (z : Par) : Puerto :=
  if a = b then .nudo 0 (mayor z) else .sitio i b

def fijo (a : Fam) (S : Finset Fam) (z : Par) : Puerto → Puerto
  | .sitio j F =>
    if j < 2 then
      if F = a then .nudo 0 (if j = 0 then z.1 else z.2)
      else if F ∈ S then .sitio (1-j) F else .sitio j F
    else .sitio j F
  | .nudo k t =>
    if k = 0 ∧ t = z.1 then .sitio 0 a
    else if k = 0 ∧ t = z.2 then .sitio 1 a else .nudo k t
  | .marca => .marca

def arma (l : ℕ) (a b : Fam) (i : ℕ) (S : Finset Fam) (z : Par) : Diagrama where
  q := 2
  dirs := familias a b i S
  m := 1
  fam k := if k = 0 then a else .R
  puertos k := if k = 0 then l else 0
  marca := none
  par p := if p = izq z then der a b i z else if p = der a b i z then izq z else fijo a S z p
  tipo p := if p = izq z ∨ p = der a b i z then .campo else .identidad

theorem enSitio (hj : j < 2) :
    F ∈ familias a b i S j ↔ F = a ∨ F ∈ S ∨ (j = i ∧ F = b) := by
  rw [familias,if_pos hj]
  by_cases h : j = i <;> simp [h]
  tauto

theorem enSitio' (hj : j < 2) :
    Puerto.sitio j F ∈ (arma l a b i S z).Puertos ↔
      F = a ∨ F ∈ S ∨ (j = i ∧ F = b) := by
  exact (sitio_mem ..).trans ((and_iff_right hj).trans (enSitio hj))

theorem enNudo :
    Puerto.nudo 0 t ∈ (arma l a b i S z).Puertos ↔ t < l := by
  simp [nudo_mem,arma]

theorem distintos (h : buena l a b i S) (hz : z ∈ pares l) : izq z ≠ der a b i z := by
  by_cases he : a = b
  · have hx := (indices h).2.mpr he
    subst l
    simp [izq,der,he,(altos hz).2.2.2.symm]
  simp [izq,der,he]

theorem puntasMem (h : buena l a b i S) (hz : z ∈ pares l) :
    izq z ∈ (arma l a b i S z).Puertos ∧ der a b i z ∈ (arma l a b i S z).Puertos := by
  refine ⟨enNudo.mpr (bajos hz (aridad h)).1,?_⟩
  by_cases he : a = b
  · have hx := (indices h).2.mpr he
    subst l
    rw [der,if_pos he]
    exact enNudo.mpr (altos hz).1
  rw [der,if_neg he]
  exact (enSitio' (indices h).1).mpr (.inr (.inr ⟨rfl,rfl⟩))

theorem cubiertos (h : buena l a b i S) (hz : z ∈ pares l)
    (hp : p ∈ (arma l a b i S z).Puertos) :
    p = .sitio 0 a ∨ p = .sitio 1 a ∨ p = .nudo 0 z.1 ∨ p = .nudo 0 z.2 ∨
      (∃ j < 2, ∃ F ∈ S, p = .sitio j F) ∨ p = izq z ∨ p = der a b i z := by
  cases p with
  | marca => simp [marca_mem,arma] at hp
  | sitio j F =>
    have hj : j < 2 := ((sitio_mem ..).mp hp).1
    rcases (enSitio' hj).mp hp with rfl|hf|⟨e,eF⟩
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp
    · exact .inr (.inr (.inr (.inr (.inl ⟨j,hj,F,hf,rfl⟩))))
    · subst b
      by_cases he : a = F
      · rw [← he]
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp
      simp [der,he,e]
  | nudo k u =>
    have hk : k < 1 := ((nudo_mem ..).mp hp).1
    have : k = 0 := by omega
    subst k
    by_cases h₁ : u = z.1
    · simp [h₁]
    by_cases h₂ : u = z.2
    · simp [h₂]
    rcases cubre hz (aridad h) (enNudo.mp hp) h₁ h₂ with he|⟨hl,he⟩
    · simp [izq,he]
    · simp [der,(indices h).2.mp hl,he]

def arista (D : Diagrama) (p q : Puerto) (c : Tipo) : Prop :=
  D.par p = q ∧ D.par q = p ∧ D.tipo p = c ∧ D.tipo q = c

theorem datosNudo (h : buena l a b i S) (hz : z ∈ pares l) {u : ℕ}
    (hu : u = z.1 ∨ u = z.2) : Puerto.nudo 0 u ≠ izq z ∧ Puerto.nudo 0 u ≠ der a b i z := by
  obtain ⟨_,ha,hb⟩ := bajos hz (aridad h)
  by_cases he : a = b
  · have hx := (indices h).2.mpr he
    subst l
    obtain ⟨_,hc,hd,_⟩ := altos hz
    rcases hu with rfl|rfl <;> simp [izq,der,he,ha.symm,hb.symm,hc.symm,hd.symm]
  rcases hu with rfl|rfl <;> simp [izq,der,he,ha.symm,hb.symm]

theorem sinSalida (a b : Fam) (i j : ℕ) (z : Par) : Puerto.sitio j a ≠ der a b i z := by
  by_cases h : a = b <;> simp [der,h]

theorem cero (h : buena l a b i S) (hz : z ∈ pares l) :
    arista (arma l a b i S z) (.sitio 0 a) (.nudo 0 z.1) .identidad := by
  obtain ⟨ha,hb⟩ := datosNudo h hz (Or.inl rfl : z.1 = z.1 ∨ z.1 = z.2)
  have hs : Puerto.sitio 0 a ≠ izq z := by simp [izq]
  simp [arista,arma,hs,ha,hb,sinSalida,fijo]

theorem uno (h : buena l a b i S) (hz : z ∈ pares l) :
    arista (arma l a b i S z) (.sitio 1 a) (.nudo 0 z.2) .identidad := by
  obtain ⟨ha,hb⟩ := datosNudo h hz (Or.inr rfl : z.2 = z.1 ∨ z.2 = z.2)
  have hs : Puerto.sitio 1 a ≠ izq z := by simp [izq]
  simp [arista,arma,hs,ha,hb,sinSalida,fijo,(posiciones hz).2.2.symm]

theorem directa (h : buena l a b i S) (z : Par) (hf : F ∈ S) :
    arista (arma l a b i S z) (.sitio 0 F) (.sitio 1 F) .identidad := by
  obtain ⟨ha,hb⟩ := separa h hf
  by_cases he : a = b <;> simp [arista,arma,izq,der,fijo,hf,he,ha,hb]

theorem campo (h : buena l a b i S) (hz : z ∈ pares l) :
    arista (arma l a b i S z) (izq z) (der a b i z) .campo := by
  simp [arista,arma,(distintos h hz).symm]

theorem inv {c : Tipo} (h : arista D p q c) : arista D q p c :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def correcto (D : Diagrama) (p : Puerto) :=
  (D.par p ∈ D.Puertos ∧ D.par (D.par p) = p ∧ D.par p ≠ p ∧
    D.tipo (D.par p) = D.tipo p) ∧
  (D.tipo p = .identidad → D.famP (D.par p) = D.famP p ∧
      ¬(p.esNudo = true ∧ (D.par p).esNudo = true))

theorem verifica {c : Tipo} (he : arista D p q c) (hq : q ∈ D.Puertos) (hn : q ≠ p)
    (hf : c = .identidad → D.famP q = D.famP p ∧
      ¬(p.esNudo = true ∧ q.esNudo = true)) : correcto D p := by
  unfold correcto
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
  exact ⟨⟨hq,rfl,hn,rfl⟩,hf⟩

theorem parejas (h : buena l a b i S) (hz : z ∈ pares l)
    (hp : p ∈ (arma l a b i S z).Puertos) : correcto (arma l a b i S z) p := by
  obtain ⟨hu,hv,_⟩ := posiciones hz
  rcases cubiertos h hz hp with rfl|rfl|rfl|rfl|⟨j,hj,F,hf,rfl⟩|rfl|rfl
  · exact verifica (cero h hz) (enNudo.mpr hu) (by simp)
      (by simp [Diagrama.famP,Puerto.esNudo,arma])
  · exact verifica (uno h hz) (enNudo.mpr hv) (by simp)
      (by simp [Diagrama.famP,Puerto.esNudo,arma])
  · exact verifica (inv (cero h hz)) ((enSitio' Nat.zero_lt_two).mpr (.inl rfl)) (by simp)
      (by simp [Diagrama.famP,Puerto.esNudo,arma])
  · exact verifica (inv (uno h hz)) ((enSitio' Nat.one_lt_two).mpr (.inl rfl)) (by simp)
      (by simp [Diagrama.famP,Puerto.esNudo,arma])
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact verifica (directa h z hf) ((enSitio' Nat.one_lt_two).mpr (.inr (.inl hf)))
        (by simp) (by simp [Diagrama.famP,Puerto.esNudo])
    · exact verifica (inv (directa h z hf)) ((enSitio' Nat.zero_lt_two).mpr (.inr (.inl hf)))
        (by simp) (by simp [Diagrama.famP,Puerto.esNudo])
  · exact verifica (campo h hz) (puntasMem h hz).2 (distintos h hz).symm (by simp)
  · exact verifica (inv (campo h hz)) (puntasMem h hz).1 (distintos h hz) (by simp)

theorem fuera (h : buena l a b i S) (hz : z ∈ pares l) (hp : p ∉ (arma l a b i S z).Puertos) :
    (arma l a b i S z).par p = p ∧ (arma l a b i S z).tipo p = .identidad := by
  have hx : p ≠ izq z := fun e => hp (e.symm ▸ (puntasMem h hz).1)
  have hy : p ≠ der a b i z := fun e => hp (e.symm ▸ (puntasMem h hz).2)
  simp only [arma,hx,hy,if_false,or_self,and_true]
  cases p with
  | marca => rfl
  | sitio j F =>
    by_cases hj : j < 2
    · have hf := mt (enSitio' hj).mpr hp
      simp only [not_or] at hf
      simp [fijo,hj,hf.1,hf.2.1]
    simp [fijo,hj]
  | nudo k u =>
    by_cases hk : k = 0
    · subst k
      have hu := mt enNudo.mpr hp
      have h₁ : u ≠ z.1 := fun e => hu (e.symm ▸ (posiciones hz).1)
      have h₂ : u ≠ z.2 := fun e => hu (e.symm ▸ (posiciones hz).2.1)
      simp [fijo,h₁,h₂]
    simp [fijo,hk]

theorem tam (h : buena l a b i S) (hj : j < 2) :
    (familias a b i S j).card = 3 ∨ (familias a b i S j).card = 4 := by
  rw [familias,if_pos hj]
  have ha := h.1
  have hb := h.2.1
  rcases h.2.2 with ⟨_,hn,_,hc⟩|⟨_,rfl,_,hc⟩
  · split
    · rw [card_insert_of_not_mem (by simp [hn,ha]),card_insert_of_not_mem hb,hc]
      exact Or.inr rfl
    · rw [card_insert_of_not_mem ha,hc]
      exact Or.inl rfl
  · simp only [insert_idem,ite_self,card_insert_of_not_mem ha]
    omega

theorem valido (h : buena l a b i S) (hz : z ∈ pares l) : (arma l a b i S z).Valido := by
  refine ⟨fun _ hj => tam h hj,?_,?_,?_,?_,fun _ hp => (parejas h hz hp).1,
    fun _ => fuera h hz,fun _ hp => (parejas h hz hp).2⟩
  · intro j hj
    change 2 ≤ j at hj
    simp [arma,familias,not_lt.mpr hj]
  · intro k hk
    change k < 1 at hk
    have : k = 0 := by omega
    subst k
    have hl := aridad h
    change 3 ≤ l
    omega
  · intro k hk
    change 1 ≤ k at hk
    simp [arma,show k ≠ 0 by omega]
  · intro F hf; cases hf

theorem conexo (h : buena l a b i S) (hz : z ∈ pares l) : (arma l a b i S z).Conexo := by
  let M := arma l a b i S z
  have h₀ : Puerto.sitio 0 a ∈ M.Puertos := (enSitio' Nat.zero_lt_two).mpr (.inl rfl)
  have h₁ : Puerto.sitio 1 a ∈ M.Puertos := (enSitio' Nat.one_lt_two).mpr (.inl rfl)
  refine ⟨⟨_,h₀⟩,?_⟩
  rintro Z hc ⟨p,hp,hp'⟩ q hq
  have hj : Vertice.sitio 0 ∈ Z ↔ Vertice.nudo 0 ∈ Z := by
    constructor
    · intro ht
      have := hc _ h₀ ht
      rw [(cero h hz).1] at this
      exact this
    · intro ht
      have := hc _ (enNudo.mpr (posiciones hz).1) ht
      rw [(cero h hz).2.1] at this
      exact this
  have hk : Vertice.sitio 1 ∈ Z ↔ Vertice.nudo 0 ∈ Z := by
    constructor
    · intro ht
      have := hc _ h₁ ht
      rw [(uno h hz).1] at this
      exact this
    · intro ht
      have := hc _ (enNudo.mpr (posiciones hz).2.1) ht
      rw [(uno h hz).2.1] at this
      exact this
  have todo (p) (hp : p ∈ M.Puertos) : p.vertice ∈ Z ↔ Vertice.nudo 0 ∈ Z := by
    cases p with
    | marca => simp [marca_mem,M,arma] at hp
    | sitio j F =>
      have h : j < 2 := ((sitio_mem ..).mp hp).1
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact hj
      · exact hk
    | nudo k u =>
      have h : k < 1 := ((nudo_mem ..).mp hp).1
      have : k = 0 := by omega
      subst k; rfl
  exact (todo q hq).mpr ((todo p hp).mp hp')

theorem rango (h : buena l a b i S) (z : Par) : (arma l a b i S z).rango = 2 := by
  have hu (F) (hf : F ∈ S) : (arma l a b i S z).Unido F 0 1 := by
    have hd := directa h z hf
    exact ⟨Nat.zero_lt_two,Nat.one_lt_two,(enSitio Nat.zero_lt_two).mpr (.inr (.inl hf)),
      (enSitio Nat.one_lt_two).mpr (.inr (.inl hf)),hd.2.2.1,hd.2.2.2,.inl hd.1⟩
  have ht : 1 < S.card := by rcases h.2.2 with ⟨_,_,_,hc⟩|⟨_,_,_,hc⟩ <;> omega
  obtain ⟨F,hF,G,hG,hn⟩ := one_lt_card.mp ht
  exact rangoDos rfl hn (hu F hF) (hu G hG)

theorem campoUnico (h : buena l a b i S) (hz : z ∈ pares l) :
    (arma l a b i S z).k = 1 := by
  have he : extremos (arma l a b i S z) = {izq z,der a b i z} := by
    ext p
    rw [extremos,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,hp⟩
      by_contra hn
      simp [arma,hn] at hp
    · rintro (rfl|rfl)
      · exact ⟨(puntasMem h hz).1,(campo h hz).2.2.1⟩
      · exact ⟨(puntasMem h hz).2,(campo h hz).2.2.2⟩
  exact unPar (valido h hz) (by rw [he]; simp [distintos h hz])

theorem dosIdentidades (h : buena l a b i S) (hz : z ∈ pares l) :
    identidades (arma l a b i S z) 0 = {.nudo 0 z.1,.nudo 0 z.2} := by
  ext p
  rw [identidades,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hp,hp'⟩
    obtain ⟨u,hu,rfl⟩ := enBoca.mp hp
    by_cases h₁ : u = z.1
    · exact .inl (by rw [h₁])
    by_cases h₂ : u = z.2
    · exact .inr (by rw [h₂])
    have hf : Puerto.nudo 0 u = izq z ∨ Puerto.nudo 0 u = der a b i z := by
      rcases cubre hz (aridad h) (show u < l from hu) h₁ h₂ with he|⟨hl,he⟩
      · exact .inl (by rw [he]; rfl)
      · exact .inr (by rw [der,if_pos ((indices h).2.mp hl),he])
    simp [arma,hf] at hp'
  · rintro (rfl|rfl)
    · exact ⟨enBoca.mpr ⟨_,(posiciones hz).1,rfl⟩,(cero h hz).2.2.2⟩
    · exact ⟨enBoca.mpr ⟨_,(posiciones hz).2.1,rfl⟩,(uno h hz).2.2.2⟩

def clase (l : ℕ) : Caso := if l = 3 then .doble else .cuatro

theorem perteneceReal (h : buena l a b i S) (hz : z ∈ pares l) :
    arma l a b i S z ∈ grupo (clase l) := by
  have hf : (arma l a b i S z).f = 0 := by
    have hn : ¬libre (arma l a b i S z) 0 := by
      intro hh
      exact hh ⟨0,a,z.1,Nat.zero_lt_two,(enSitio Nat.zero_lt_two).mpr (.inl rfl),
        (cero h hz).2.2.1,(cero h hz).1⟩
    rw [← ReinasEtiquetas.Siete.libres,show (arma l a b i S z).m = 1 from rfl,range_one]
    simp [filter_singleton,hn]
  have hk := campoUnico h hz
  have hr := rango h z
  refine (pertenece (clase l)).mpr ⟨mem_filter.mpr ⟨?_,rfl,hr⟩,?_⟩
  · apply ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
    refine ⟨valido h hz,conexo h hz,rfl,?_⟩
    have hx : (arma l a b i S z).xb = 0 := by simp [Diagrama.xb,arma]
    simp only [Diagrama.coste,hr,hf,hk,hx,show (arma l a b i S z).q = 2 from rfl]
    norm_num
  · have hh : (identidades (arma l a b i S z) 0).card = 2 := by
      rw [dosIdentidades h hz]; simp [(posiciones hz).2.2]
    rcases aridad h with rfl|rfl <;> exact ⟨rfl,hf,hk,rfl,hh⟩

/-- Datos recuperados en el catálogo. El orden de z coincide con
la numeración de los dos sitios. -/
structure Base (D : Diagrama) (l : ℕ) (z : Par) : Prop where
  forma : Forma D
  hm : D.m = 1
  hk : D.k = 1
  hu : D.puertos 0 = l
  hl : l = 3 ∨ l = 4
  hz : z ∈ pares l
  he : identidades D 0 = {.nudo 0 z.1,.nudo 0 z.2}
  cero : arista D (.sitio 0 (D.fam 0)) (.nudo 0 z.1) .identidad
  uno : arista D (.sitio 1 (D.fam 0)) (.nudo 0 z.2) .identidad

theorem recuperaBase (hl : l = 3 ∨ l = 4) (hd : D ∈ grupo (clase l)) : ∃ z, Base D l z := by
  obtain ⟨hd,hc⟩ := (pertenece _).mp hd
  have hf := (catalogada hd).1
  have hx : D.m = 1 ∧ D.k = 1 ∧ D.puertos 0 = l ∧ (identidades D 0).card = 2 := by
    rcases hl with rfl|rfl <;> exact ⟨hc.1,hc.2.2.1,hc.2.2.2⟩
  obtain ⟨hm,hk,hu,hi⟩ := hx
  have hm' : 0 < D.m := by omega
  obtain ⟨z,⟨hz,h₁,h₂⟩,_⟩ := asignacion hf hm' hi
  rw [hu] at hz
  have he : identidades D 0 = {.nudo 0 z.1,.nudo 0 z.2} := by
    refine eq_of_subset_of_card_le ?_ (by simp [hi,(posiciones hz).2.2])
    have hs := ReinasEtiquetas.Siete.cobertura hf hm'
    rw [hf.sitios,show range 2 = {0,1} by decide] at hs
    simpa [h₁,h₂] using hs
  have aux (j u) (hp : D.par (.sitio j (D.fam 0)) = .nudo 0 u)
      (hm : Puerto.nudo 0 u ∈ identidades D 0) :
      arista D (.sitio j (D.fam 0)) (.nudo 0 u) .identidad := by
    have hs : Puerto.sitio j (D.fam 0) ∈ D.Puertos := by
      by_contra hn
      have := (v_fuera hf.valida hn).1
      rw [hp] at this
      contradiction
    obtain ⟨_,hb,_,ht⟩ := v_par hf.valida hs
    rw [hp] at hb ht
    have hc := (mem_filter.mp hm).2
    exact ⟨hp,hb,ht.symm.trans hc,hc⟩
  exact ⟨z,hf,hm,hk,hu,hl,hz,he,aux _ _ h₁ (by rw [he];simp),aux _ _ h₂ (by rw [he];simp)⟩

theorem enCampo (H : Base D l z) (ht : t < l) (hu : t ≠ z.1) (hv : t ≠ z.2) :
    Puerto.nudo 0 t ∈ extremos D := by
  apply enExtremos (show 0 < D.m by rw [H.hm]; decide)
  rw [puntas,H.he]
  exact mem_sdiff.mpr ⟨enBoca.mpr ⟨t,by rw [H.hu]; exact ht,rfl⟩,by simp [hu,hv]⟩

theorem recuperaCampo (H : Base D l z) :
    ∃ b i, ((l = 3 ∧ D.fam 0 ≠ b ∧ i < 2) ∨ (l = 4 ∧ D.fam 0 = b ∧ i = 0)) ∧
      extremos D = {izq z,der (D.fam 0) b i z} ∧
      arista D (izq z) (der (D.fam 0) b i z) .campo := by
  obtain ⟨ht,hu,hv⟩ := bajos H.hz H.hl
  have hp : izq z ∈ extremos D := enCampo H ht hu hv
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  obtain ⟨hq,hb,hn,hh⟩ := v_par H.forma.valida hp
  have he : extremos D = {izq z,D.par (izq z)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hp,hc⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hq,hh.trans hc⟩))) ?_
    have hk : (extremos D).card ≤ 2*D.k := fn_campo H.forma.valida
    simpa [H.hk,Ne.symm hn] using hk
  have hr : arista D (izq z) (D.par (izq z)) .campo := ⟨rfl,hb,hc,hh.trans hc⟩
  rcases H.hl with hl|hl
  · cases hq' : D.par (izq z) with
    | marca => simp [hq',marca_mem,H.forma.marca] at hq
    | nudo k t =>
      rw [hq'] at hq hn hh
      obtain ⟨hk,ht⟩ := (nudo_mem ..).mp hq
      rw [H.hm] at hk
      have : k = 0 := by omega
      subst k
      rw [H.hu] at ht
      have ha : t ≠ z.1 := by
        intro e
        rw [e,H.cero.2.2.2,hc] at hh
        contradiction
      have hb : t ≠ z.2 := by
        intro e
        rw [e,H.uno.2.2.2,hc] at hh
        contradiction
      rcases cubre H.hz H.hl ht ha hb with hf|⟨hf,_⟩
      · exact (hn (by rw [hf]; rfl)).elim
      · omega
    | sitio j F =>
      rw [hq'] at hq hh
      have hj : j < 2 := by simpa [H.forma.sitios] using ((sitio_mem ..).mp hq).1
      have hne : D.fam 0 ≠ F := by
        rintro rfl
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
        · rw [H.cero.2.2.1,hc] at hh; contradiction
        · rw [H.uno.2.2.1,hc] at hh; contradiction
      refine ⟨F,j,.inl ⟨hl,hne,hj⟩,?_⟩
      rw [der,if_neg hne,← hq']
      exact ⟨he,hr⟩
  · have hz : z ∈ pares 4 := hl ▸ H.hz
    obtain ⟨hm,ha,hb,hm'⟩ := altos hz
    have hy := enCampo H (show mayor z < l by omega) ha hb
    rw [he,mem_insert,mem_singleton] at hy
    have heq := hy.resolve_left (by simp [izq,hm'])
    refine ⟨D.fam 0,0,.inr ⟨hl,rfl,rfl⟩,?_⟩
    rw [der,if_pos rfl,heq]
    exact ⟨he,hr⟩

def centro (D : Diagrama) :=
  (D.dirs 0).filter fun F => F ≠ D.fam 0 ∧ D.tipo (.sitio 0 F) = .identidad

theorem directoReal (H : Base D l z) (hj : j < 2) (hf : F ∈ D.dirs j)
    (hn : F ≠ D.fam 0) (ht : D.tipo (.sitio j F) = .identidad) :
    F ∈ centro D ∧ F ∈ D.dirs 1 ∧ arista D (.sitio 0 F) (.sitio 1 F) .identidad := by
  have hp := (sitio_mem D j F).mpr ⟨by rw [H.forma.sitios]; exact hj,hf⟩
  obtain ⟨hq,hb,he,hc⟩ := v_par H.forma.valida hp
  have hs := (v_ident H.forma.valida hp ht).1
  cases h : D.par (.sitio j F) with
  | marca => simp [h,marca_mem,H.forma.marca] at hq
  | nudo k t =>
    rw [h] at hq hs
    have hk := ((nudo_mem ..).mp hq).1
    rw [H.hm] at hk
    have : k = 0 := by omega
    subst k
    exact (hn (Eq.symm hs)).elim
  | sitio k G =>
    rw [h] at hq hs hb he hc
    have hGF : G = F := hs
    subst G
    obtain ⟨hk,hg⟩ := (sitio_mem ..).mp hq
    rw [H.forma.sitios] at hk
    have hne : k ≠ j := fun e => he (by rw [e])
    rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨mem_filter.mpr ⟨hf,hn,ht⟩,hg,h,hb,ht,hc.trans ht⟩
    · exact ⟨mem_filter.mpr ⟨hg,hn,hc.trans ht⟩,hf,hb,h,hc.trans ht,ht⟩

theorem leeCentro (H : Base D l z) (hf : F ∈ centro D) :
    F ∈ D.dirs 0 ∧ F ∈ D.dirs 1 ∧ arista D (.sitio 0 F) (.sitio 1 F) .identidad := by
  obtain ⟨hm,hn,ht⟩ := mem_filter.mp hf
  exact ⟨hm,(directoReal H Nat.zero_lt_two hm hn ht).2⟩

theorem direcciones (H : Base D l z)
    (he : extremos D = {izq z,der (D.fam 0) b i z}) :
    D.dirs = familias (D.fam 0) b i (centro D) := by
  have hm : 0 < D.m := by rw [H.hm]; decide
  have hs (j) (hj : j < 2) : D.fam 0 ∈ D.dirs j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · have hx := (v_par H.forma.valida ((nudo_mem D 0 z.1).mpr
        ⟨hm,by rw [H.hu]; exact (posiciones H.hz).1⟩)).1
      rw [H.cero.2.1] at hx
      exact ((sitio_mem ..).mp hx).2
    · have hx := (v_par H.forma.valida ((nudo_mem D 0 z.2).mpr
        ⟨hm,by rw [H.hu]; exact (posiciones H.hz).2.1⟩)).1
      rw [H.uno.2.1] at hx
      exact ((sitio_mem ..).mp hx).2
  funext j
  by_cases hj : j < 2
  · ext F
    rw [enSitio hj]
    constructor
    · intro hf
      by_cases hn : F = D.fam 0
      · exact .inl hn
      cases ht : D.tipo (.sitio j F) with
      | identidad => exact .inr (.inl (directoReal H hj hf hn ht).1)
      | campo =>
        have hx : Puerto.sitio j F ∈ extremos D := mem_filter.mpr
          ⟨(sitio_mem ..).mpr ⟨by rw [H.forma.sitios];exact hj,hf⟩,ht⟩
        rw [he] at hx
        by_cases ha : D.fam 0 = b
        · simp [izq,der,ha] at hx
        · simp [izq,der,ha] at hx
          exact .inr (.inr hx)
    · rintro (rfl|hf|⟨e₁,e₂⟩)
      · exact hs j hj
      · obtain ⟨h₀,h₁,_⟩ := leeCentro H hf
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
        · exact h₀
        · exact h₁
      · subst i b
        by_cases hn : D.fam 0 = F
        · rw [← hn]; exact hs _ hj
        have hx : Puerto.sitio j F ∈ extremos D := by simp [he,der,hn]
        exact ((sitio_mem ..).mp (mem_filter.mp hx).1).2
  rw [v_dirs H.forma.valida (i:=j) (by rw [H.forma.sitios];omega)]
  simp [familias,hj]

theorem recuperaDatos (H : Base D l z)
    (hm : (l = 3 ∧ D.fam 0 ≠ b ∧ i < 2) ∨ (l = 4 ∧ D.fam 0 = b ∧ i = 0))
    (he : extremos D = {izq z,der (D.fam 0) b i z}) :
    buena l (D.fam 0) b i (centro D) := by
  have ha : D.fam 0 ∉ centro D := fun h => (mem_filter.mp h).2.1 rfl
  have hd := direcciones H he
  have hi : i < 2 := by rcases hm with ⟨_,_,hi⟩|⟨_,_,hi⟩ <;> omega
  have hc := v_card H.forma.valida (i:=i) (by rw [H.forma.sitios];exact hi)
  have hne : 1-i ≠ i := by omega
  have hj : 1-i < 2 := by omega
  have ht := v_card H.forma.valida (i:=1-i) (by rw [H.forma.sitios];exact hj)
  rw [hd] at ht hc
  simp only [familias,if_pos hj,if_neg hne,card_insert_of_not_mem ha] at ht
  rcases hm with ⟨hl,hn,hj⟩|⟨hl,hb,hi⟩
  · have hb : b ∉ centro D := by
      intro hf
      obtain ⟨_,_,ha⟩ := leeCentro H hf
      have hx : Puerto.sitio i b ∈ extremos D := by simp [he,der,hn]
      have hs := (mem_filter.mp hx).2
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [ha.2.2.1] at hs; contradiction
      · rw [ha.2.2.2] at hs; contradiction
    simp only [familias,if_pos hi,if_pos rfl,if_true] at hc
    rw [card_insert_of_not_mem (by simp [hn,ha]),card_insert_of_not_mem hb] at hc
    exact ⟨ha,hb,.inl ⟨hl,hn,hj,by omega⟩⟩
  exact ⟨ha,by rw [← hb];exact ha,.inr ⟨hl,hb,hi,by omega⟩⟩

theorem determina (H : Base D l z) (h : buena l (D.fam 0) b i (centro D))
    (hd : D.dirs = familias (D.fam 0) b i (centro D))
    (hc : arista D (izq z) (der (D.fam 0) b i z) .campo) :
    D = arma l (D.fam 0) b i (centro D) z := by
  let M := arma l (D.fam 0) b i (centro D) z
  have heq (p) : D.par p = M.par p ∧ D.tipo p = M.tipo p := by
    have paso {p q c} (h₁ : arista D p q c) (h₂ : arista M p q c) :
        D.par p = M.par p ∧ D.tipo p = M.tipo p :=
      ⟨h₁.1.trans h₂.1.symm,h₁.2.2.1.trans h₂.2.2.1.symm⟩
    by_cases hp : p ∈ M.Puertos
    · rcases cubiertos h H.hz hp with rfl|rfl|rfl|rfl|⟨j,hj,F,hf,rfl⟩|rfl|rfl
      · exact paso H.cero (cero h H.hz)
      · exact paso H.uno (uno h H.hz)
      · exact paso (inv H.cero) (inv (cero h H.hz))
      · exact paso (inv H.uno) (inv (uno h H.hz))
      · have hf' := (leeCentro H hf).2.2
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
        · exact paso hf' (directa h z hf)
        · exact paso (inv hf') (inv (directa h z hf))
      · exact paso hc (campo h H.hz)
      · exact paso (inv hc) (inv (campo h H.hz))
    have hn : p ∉ D.Puertos := by
      intro hm
      apply hp
      cases p with
      | marca => simp [marca_mem,H.forma.marca] at hm
      | sitio j F =>
        rw [sitio_mem,H.forma.sitios,hd] at hm
        exact (sitio_mem ..).mpr hm
      | nudo k u =>
        obtain ⟨hk,hu⟩ := (nudo_mem ..).mp hm
        rw [H.hm] at hk
        have : k = 0 := by omega
        subst k
        rw [H.hu] at hu
        exact enNudo.mpr hu
    obtain ⟨ha,hb⟩ := v_fuera H.forma.valida hn
    obtain ⟨ha',hb'⟩ := fuera h H.hz hp
    exact ⟨ha.trans ha'.symm,hb.trans hb'.symm⟩
  refine Diagrama.ext H.forma.sitios hd H.hm ?_ ?_ H.forma.marca
    (funext fun p => (heq p).1) (funext fun p => (heq p).2)
  · funext k
    by_cases hk : k = 0
    · subst k; rfl
    simp [arma,hk,(v_norm H.forma.valida (κ:=k) (by rw [H.hm];omega)).2]
  · funext k
    by_cases hk : k = 0
    · subst k; exact H.hu
    simp [arma,hk,(v_norm H.forma.valida (κ:=k) (by rw [H.hm];omega)).1]

abbrev Eleccion := Fam × Fam × ℕ × Finset Fam
abbrev Dato := Eleccion × Par

def elecciones (l : ℕ) : Finset Eleccion :=
  (univ ×ˢ univ ×ˢ range 2 ×ˢ univ).filter fun e => buena l e.1 e.2.1 e.2.2.1 e.2.2.2

def datos (l : ℕ) := elecciones l ×ˢ pares l

def diagrama (l : ℕ) (d : Dato) :=
  arma l d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 d.2

theorem enDatos :
    ((a,b,i,S),z) ∈ datos l ↔ buena l a b i S ∧ z ∈ pares l := by
  simp only [datos,elecciones,mem_product,mem_filter,mem_univ,mem_range,true_and,and_true]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(indices h.1).1,h.1⟩,h.2⟩⟩

theorem seleccion (h : buena l a b i S) :
    (familias a b i S (1-i)).erase a = S := by
  have hi := (indices h).1
  have hj : 1-i < 2 := by omega
  have he : 1-i ≠ i := by omega
  rw [familias,if_pos hj,if_neg he,erase_insert h.1]

theorem inyectiva (l : ℕ) : Set.InjOn (diagrama l) (↑(datos l)) := by
  rintro ⟨⟨a,b,i,S⟩,z⟩ h₁ ⟨⟨a',b',i',S'⟩,z'⟩ h₂ he
  obtain ⟨h,hz⟩ := enDatos.mp h₁
  obtain ⟨h',hz'⟩ := enDatos.mp h₂
  change arma l a b i S z = arma l a' b' i' S' z' at he
  have ha : a = a' := congrArg (fun D : Diagrama => D.fam 0) he
  subst a'
  have h₀ := (cero h hz).1
  have h₁ := (uno h hz).1
  rw [he,(cero h' hz').1] at h₀
  rw [he,(uno h' hz').1] at h₁
  have : z' = z := Prod.ext (Puerto.nudo.inj h₀).2 (Puerto.nudo.inj h₁).2
  subst z'
  have hx : b = b' ∧ i = i' := by
    rcases h.2.2 with ⟨hl,hn,_,_⟩|⟨hl,hb,hi,_⟩
    · have hn' : a ≠ b' := fun e => by have := (indices h').2.mpr e; omega
      have hc := (campo h hz).1
      rw [he,(campo h' hz').1,der,der,if_neg hn',if_neg hn] at hc
      exact ⟨(Puerto.sitio.inj hc).2.symm,(Puerto.sitio.inj hc).1.symm⟩
    rcases h'.2.2 with ⟨hr,_,_,_⟩|⟨_,hb',hi',_⟩
    · omega
    exact ⟨hb.symm.trans hb',hi.trans hi'.symm⟩
  obtain ⟨hb,hi⟩ := hx
  subst b' i'
  have hs : (familias a b i S (1-i)).erase a = (familias a b i S' (1-i)).erase a :=
    congrArg (fun D : Diagrama => (D.dirs (1-i)).erase a) he
  rw [seleccion h,seleccion h'] at hs
  rw [hs]

theorem biyeccion (hl : l = 3 ∨ l = 4) :
    Set.BijOn (diagrama l) (↑(datos l)) (↑(grupo (clase l))) := by
  refine ⟨?_,inyectiva l,?_⟩
  · rintro ⟨⟨a,b,i,S⟩,z⟩ h
    exact perteneceReal (enDatos.mp h).1 (enDatos.mp h).2
  · intro D hd
    obtain ⟨z,H⟩ := recuperaBase hl hd
    obtain ⟨b,i,hm,he,hc⟩ := recuperaCampo H
    have h := recuperaDatos H hm he
    exact ⟨((D.fam 0,b,i,centro D),z),enDatos.mpr ⟨h,H.hz⟩,
      (determina H h (direcciones H he) hc).symm⟩

def directas (S : Finset Fam) := S.image (Puerto.sitio 0)

theorem primeras (h : buena l a b i S) (z : Par) : directas S ⊆ (arma l a b i S z).primeros := by
  intro p hp
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨(enSitio' Nat.zero_lt_two).mpr (.inr (.inl hf)),
    by rw [(directa h z hf).1];exact antes F F⟩

def nucleo (a b : Fam) := par (natural a) (natural b)
def carga (a b : Fam) := if a = b then nucleo a b else -nucleo a b

theorem valorArco (h : buena l a b i S) (hz : z ∈ pares l)
    (hp : p ∈ (arma l a b i S z).primeros) :
    arco (arma l a b i S z) p =
      (if p ∈ directas S then -1 else 1) *
      (if (arma l a b i S z).tipo p = .campo then carga a b else 1) := by
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  have ha : Puerto.sitio 0 a ∉ directas S := by simp [directas,h.1]
  have hb : Puerto.sitio i b ∉ directas S := by
    intro hm
    obtain ⟨F,hF,hx⟩ := mem_image.mp hm
    exact (separa h hF).2 (Puerto.sitio.inj hx).2
  unfold arco signo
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
      simp [carga,nucleo,izq,der,Puerto.esNudo,Diagrama.famP,arma,directas]
    simp [carga,nucleo,izq,der,he,Puerto.esNudo,Diagrama.famP,arma,directas]
  · rw [(campo h hz).2.1,(campo h hz).2.2.2]
    by_cases he : a = b
    · subst b
      simp [carga,nucleo,izq,der,Puerto.esNudo,Diagrama.famP,arma,directas]
    simp [carga,nucleo,izq,der,he,Puerto.esNudo,Diagrama.famP,arma,hb]
    exact simetria _ _

theorem peso (h : buena l a b i S) (hz : z ∈ pares l) :
    contraccion (arma l a b i S z) = (-1)^S.card * carga a b := by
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
  rw [contraccion,prod_congr rfl (fun _ hp => valorArco h hz hp),prod_mul_distrib,
    ← prod_filter,← prod_filter,he,prod_const,prod_const,hd,hc,pow_one]

def valor (e : Eleccion) : ℂ := (-1)^e.2.2.2.card * carga e.1 e.2.1

theorem modelo (hl : l = 3 ∨ l = 4) :
    ReinasEtiquetas.Siete.importe (clase l) =
      ReinasEtiquetas.Siete.factor (clase l) *
        ((pares l).card * ∑ e ∈ elecciones l, valor e) := by
  have he : (∑ d ∈ datos l, valor d.1) =
      ((pares l).card:ℂ) * ∑ e ∈ elecciones l, valor e := by
    rw [datos,sum_product,mul_sum]
    simp only [sum_const,nsmul_eq_mul]
  rw [ReinasEtiquetas.Siete.interior,← he]
  congr 1
  symm
  refine sum_bij (fun d _ => diagrama l d) (fun _ h => (biyeccion hl).1 h)
    (fun _ h _ g => inyectiva l h g) (fun _ h => by
      obtain ⟨d,hd,he⟩ := (biyeccion hl).2.2 h
      exact ⟨d,hd,he⟩) ?_
  rintro ⟨⟨a,b,i,S⟩,z⟩ h
  exact (peso (enDatos.mp h).1 (enDatos.mp h).2).symm

/-- Suma de las familias elegidas para las identidades directas. -/
def porSitio (l : ℕ) (a b : Fam) (i : ℕ) : ℂ :=
  ∑ S, if buena l a b i S then (-1)^S.card * carga a b else 0

theorem cuentaTres (a b : Fam) (hi : i < 2) :
    porSitio 3 a b i = if a = b then 0 else -nucleo a b := by
  by_cases hn : a = b
  · simp [porSitio,buena,hn]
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
  have ht := congrArg Neg.neg (ReinasCatalogo.Dos.porExtremos a b)
  rw [if_neg hn,one_mul,← sum_neg_distrib] at ht
  rw [if_neg hn]
  refine Eq.trans ?_ ht
  unfold porSitio
  refine sum_congr rfl fun S _ => ?_
  by_cases h : buena 3 a b i S
  · rw [if_pos h,if_pos ((he _).mp h),carga,if_neg hn]
    change (-1:ℂ)^S.card * -nucleo a b = -(nucleo a b * (-1)^S.card)
    ring
  rw [if_neg h,if_neg (mt (he _).mpr h),neg_zero]

theorem cuentaCuatro (a b : Fam) (i : ℕ) :
    porSitio 4 a b i = if a = b ∧ i = 0 then 2*nucleo a b else 0 := by
  by_cases hn : a = b ∧ i = 0
  · obtain ⟨hb,hi⟩ := hn
    subst b i
    have he (S : Finset Fam) : buena 4 a a 0 S ↔ ReinasCatalogo.Dos.bueno a a S := by
      simp [buena,ReinasCatalogo.Dos.bueno]
    have ht := ReinasCatalogo.Dos.porExtremos a a
    rw [if_pos rfl] at ht
    rw [if_pos (And.intro rfl rfl)]
    refine Eq.trans ?_ ht
    unfold porSitio
    refine sum_congr rfl fun S _ => ?_
    by_cases h : buena 4 a a 0 S
    · rw [if_pos h,if_pos ((he _).mp h),carga,if_pos rfl]
      exact mul_comm _ _
    rw [if_neg h,if_neg (mt (he _).mpr h)]
  rw [if_neg hn]
  unfold porSitio
  apply sum_eq_zero
  intro S _
  apply if_neg
  rintro ⟨_,_,h|h⟩
  · have := h.1; contradiction
  exact hn ⟨h.2.1,h.2.2.1⟩

theorem porFamilias (l : ℕ) :
    (∑ e ∈ elecciones l, valor e) =
      ∑ a, ∑ b, (porSitio l a b 0 + porSitio l a b 1) := by
  simp only [elecciones,sum_filter,sum_product,valor,porSitio,sum_range_succ,sum_range_zero,zero_add]

theorem sumaTres : (∑ e ∈ elecciones 3, valor e) = 1 := by
  rw [porFamilias]
  simp only [cuentaTres _ _ Nat.zero_lt_two,cuentaTres _ _ Nat.one_lt_two,sumaFam]
  simp [nucleo,par,natural,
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
    show Fam.A ≠ Fam.D by decide,
    show true ≠ false by decide,show false ≠ true by decide]
  norm_num

theorem sumaCuatro : (∑ e ∈ elecciones 4, valor e) = 3 := by
  rw [porFamilias]
  simp only [cuentaCuatro,sumaFam]
  simp [nucleo,par,natural,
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
    show Fam.A ≠ Fam.D by decide,
    show true ≠ false by decide,show false ≠ true by decide]
  norm_num

theorem doble : ReinasEtiquetas.Siete.importe .doble = 1 := by
  change ReinasEtiquetas.Siete.importe (clase 3) = 1
  rw [modelo (.inl rfl),sumaTres,ReinasEtiquetas.Siete.seis]
  norm_num [clase,ReinasEtiquetas.Siete.factor]

theorem cuatro : ReinasEtiquetas.Siete.importe .cuatro = -(9/2) := by
  change ReinasEtiquetas.Siete.importe (clase 4) = -(9/2)
  rw [modelo (.inr rfl),sumaCuatro,ReinasEtiquetas.Siete.doce]
  norm_num [clase,ReinasEtiquetas.Siete.factor]

theorem reduccion : ReinasNudos.Cinco.resto = -(7/2) +
    (ReinasEtiquetas.Siete.importe .fijos + ReinasEtiquetas.Siete.importe .libre +
      ReinasEtiquetas.Siete.importe .mixto) := by
  rw [ReinasNudos.Cinco.resto,doble,cuatro]
  ring

namespace Libre

open ReinasNudos.Puentes (otro tercero tres enLibres directo sitio nudo puertos)
open ReinasEtiquetas.Siete (boca)

def red (a b : Fam) (i t : ℕ) : Diagrama :=
  { ReinasNudos.Puentes.arma a i t with
    fam := fun k => if k = 0 then b else .R
    tipo := fun
      | .sitio j F => if j = i ∧ F = a then .campo else .identidad
      | .nudo k u => if k = 0 ∧ u < 3 then .campo else .identidad
      | .marca => .identidad }

theorem valida (a b : Fam) (hi : i < 2) (ht : t < 3) : (red a b i t).Valido := by
  have hv := ReinasNudos.Puentes.valido a hi ht
  refine ⟨hv.1,hv.2.1,hv.2.2.1,?_,hv.2.2.2.2.1,?_,?_,?_⟩
  · intro k hk
    change 1 ≤ k at hk
    simp [red,ReinasNudos.Puentes.arma,show k ≠ 0 by omega]
  · intro p hp
    obtain ⟨hq,hb,hne,_⟩ := v_par hv hp
    refine ⟨hq,hb,hne,?_⟩
    rcases puertos (a:=a) (i:=i) (t:=t) hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
    · simp [red,ReinasNudos.Puentes.arma,hi,ht]
    · simp [red,ReinasNudos.Puentes.arma,hj,hn]
    · simp [red,ReinasNudos.Puentes.arma,hi,ht]
    · simp [red,ReinasNudos.Puentes.arma,hu,hn,(tercero ht hu hn).1]
  · intro p hp
    refine ⟨(v_fuera hv hp).1,?_⟩
    cases p with
    | marca => rfl
    | sitio j F =>
      have hn : ¬(j = i ∧ F = a) := by rintro ⟨rfl,rfl⟩; exact hp (sitio hi t _)
      simp only [red,if_neg hn]
    | nudo k u =>
      have hn : ¬(k = 0 ∧ u < 3) := by rintro ⟨rfl,hu⟩; exact hp (nudo hu a i t)
      simp only [red,if_neg hn]
  · intro p hp hc
    rcases puertos (a:=a) (i:=i) (t:=t) hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
    · simp [red] at hc
    · simp [red,ReinasNudos.Puentes.arma,hj,hn,Diagrama.famP,Puerto.esNudo]
    · simp [red,ht] at hc
    · simp [red,hu] at hc

theorem rangoRed (a b : Fam) (i t : ℕ) : (red a b i t).rango = 2 := by
  have hu (F) (hf : F ∈ ReinasNudos.Puentes.libres a) : (red a b i t).Unido F 0 1 := by
    have hn := enLibres.mp hf
    exact ⟨Nat.zero_lt_two,Nat.one_lt_two,((sitio_mem ..).mp (directo (by decide : 0 < 2) hn i t)).2,
      ((sitio_mem ..).mp (directo (by decide : 1 < 2) hn i t)).2,by simp [red,hn],
      by simp [red,hn],Or.inl (by simp [red,ReinasNudos.Puentes.arma,hn])⟩
  obtain ⟨F,hF,G,hG,hn⟩ := one_lt_card.mp (show 1 < (ReinasNudos.Puentes.libres a).card by rw [tres]; decide)
  exact rangoDos rfl hn (hu F hF) (hu G hG)

theorem cubico (D : Diagrama) (h : D.puertos 0 = 3) : (boca D 0).card = 3 := by
  have hj : Function.Injective (Puerto.nudo 0) := fun _ _ e => (Puerto.nudo.inj e).2
  rw [boca,card_image_of_injective _ hj,card_range,h]

theorem cuentaExtremos (hv : D.Valido) : (extremos D).card = 2 * D.k := by
  let P := D.Puertos.filter fun p => D.tipo p = .campo ∧ p.orden < (D.par p).orden
  have ht : P.card = D.k := rfl
  have hs : P ∪ P.image D.par ⊆ extremos D := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨hm,hc,_⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hm,hc⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hc,_⟩ := mem_filter.mp hq
    obtain ⟨ha,_,_,he⟩ := v_par hv hm
    exact mem_filter.mpr ⟨ha,he.trans hc⟩
  have hd : Disjoint P (P.image D.par) := by
    apply disjoint_left.mpr
    intro p hp hpar
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hpar
    have ho := (mem_filter.mp hp).2.2
    obtain ⟨hm,_,hh⟩ := mem_filter.mp hq
    rw [(v_par hv hm).2.1] at ho
    exact not_lt.mpr hh.le ho
  have hi : Set.InjOn D.par (↑P) := by
    intro p hp q hq he
    have h' := congrArg D.par he
    rw [(v_par hv (mem_filter.mp hp).1).2.1,(v_par hv (mem_filter.mp hq).1).2.1] at h'
    exact h'
  apply le_antisymm (fn_campo hv)
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn hi,ht] at hh
  simpa only [two_mul] using hh

theorem participa (a b : Fam) (hi : i < 2) (ht : t < 3) : red a b i t ∈ grupo .libre := by
  let M := red a b i t
  have hv : M.Valido := valida a b hi ht
  have he : extremos M = insert (.sitio i a) (boca M 0) := by
    ext p
    rw [extremos,mem_filter,mem_insert]
    constructor
    · rintro ⟨hp,hc⟩
      rcases puertos (a:=a) (i:=i) (t:=t) hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
      · exact .inl rfl
      · simp [M,red,hn] at hc
      · exact .inr (enBoca.mpr ⟨t,ht,rfl⟩)
      · exact .inr (enBoca.mpr ⟨u,hu,rfl⟩)
    · rintro (rfl|hp)
      · exact ⟨sitio hi t a,by simp [M,red]⟩
      obtain ⟨u,hu,rfl⟩ := enBoca.mp hp
      change u < 3 at hu
      exact ⟨nudo hu a i t,by simp [M,red,hu]⟩
  have hk : M.k = 2 := by
    have hh := cuentaExtremos hv
    rw [he,card_insert_of_not_mem (by simp [boca]),cubico M rfl] at hh
    omega
  have hi' : (identidades M 0).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_not_mem
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨u,hu,rfl⟩ := enBoca.mp hp
    change u < 3 at hu
    simp [M,red,hu] at hc
  have hf : M.f = 1 := by
    have hl : libre M 0 := by
      rintro ⟨j,F,u,hj,hF,hy,hp⟩
      obtain ⟨hm,_,_,he⟩ := v_par hv ((sitio_mem M j F).mpr ⟨hj,hF⟩)
      rw [hp] at hm he
      have hx : Puerto.nudo 0 u ∈ identidades M 0 := mem_filter.mpr
        ⟨enBoca.mpr ⟨u,((nudo_mem ..).mp hm).2,rfl⟩,he.trans hy⟩
      rw [card_eq_zero.mp hi'] at hx
      exact not_mem_empty _ hx
    rw [← ReinasEtiquetas.Siete.libres,show M.m = 1 from rfl,range_one]
    simp [filter_singleton,hl]
  have hr : M.rango = 2 := rangoRed a b i t
  change M ∈ grupo .libre
  refine (pertenece .libre).mpr ⟨mem_filter.mpr ⟨?_,rfl,hr⟩,rfl,hf,hk,rfl,hi'⟩
  apply ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
  refine ⟨hv,ReinasNudos.Puentes.conexo a hi ht,rfl,?_⟩
  have hx : M.xb = 0 := by simp [Diagrama.xb,M,red,ReinasNudos.Puentes.arma]
  simp only [Diagrama.coste,hr,hf,hk,hx,show M.q = 2 from rfl]
  norm_num

theorem halla (h : D ∈ grupo .libre) :
    ∃ a i t, i < 2 ∧ t < 3 ∧ D.par (.nudo 0 t) = .sitio i a ∧
      extremos D = insert (.sitio i a) (boca D 0) := by
  obtain ⟨hd,hm,_,hk,hu,hi⟩ := (pertenece .libre).mp h
  have hf := (catalogada hd).1
  have hsub : boca D 0 ⊆ extremos D := by
    have hx := enExtremos (show 0 < D.m by omega)
    simpa [puntas,card_eq_zero.mp hi] using hx
  have hc := cuentaExtremos hf.valida
  have hb := cubico D hu
  have hy : ¬extremos D ⊆ boca D 0 := by
    intro he
    have := card_le_card he
    omega
  obtain ⟨p,hp,hn⟩ := not_subset.mp hy
  have hs : extremos D = insert p (boca D 0) := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hp hsub) ?_
    rw [card_insert_of_not_mem hn]
    omega
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨hq,hq',hne,hg⟩ := v_par hf.valida hp
  have hx : D.par p ∈ extremos D := mem_filter.mpr ⟨hq,hg.trans ht⟩
  rw [hs,mem_insert] at hx
  obtain ⟨t,ht',he⟩ := enBoca.mp (hx.resolve_left hne)
  cases p with
  | marca => simp [marca_mem,hf.marca] at hp
  | nudo k u =>
    obtain ⟨hk,hu⟩ := (nudo_mem ..).mp hp
    have : k = 0 := by omega
    subst k
    exact (hn (enBoca.mpr ⟨u,hu,rfl⟩)).elim
  | sitio i F =>
    have hi := ((sitio_mem ..).mp hp).1
    rw [hf.sitios] at hi
    exact ⟨F,i,t,hi,by omega,by rw [he,hq'],hs⟩

theorem recupera (h : D ∈ grupo .libre) :
    ∃ a i t, i < 2 ∧ t < 3 ∧ D = red a (D.fam 0) i t := by
  obtain ⟨hd,hm,_,_,hu,_⟩ := (pertenece .libre).mp h
  have hf := (catalogada hd).1
  have hq := hf.sitios
  obtain ⟨A₀,i,t,hi,ht,ha,hx⟩ := halla h
  have hp := (nudo_mem D 0 t).mpr ⟨by omega,by omega⟩
  obtain ⟨h₁,h₂,_,_⟩ := v_par hf.valida hp
  rw [ha] at h₁ h₂
  have h₃ : A₀ ∈ D.dirs i := ((sitio_mem ..).mp h₁).2
  have hc (u) (hu' : u < 3) : D.tipo (.nudo 0 u) = .campo := by
    have h : Puerto.nudo 0 u ∈ extremos D := by
      rw [hx]
      exact mem_insert_of_mem (enBoca.mpr ⟨u,by omega,rfl⟩)
    exact (mem_filter.mp h).2
  have htipo (j F) (hp : Puerto.sitio j F ∈ D.Puertos) :
      D.tipo (.sitio j F) = if j = i ∧ F = A₀ then .campo else .identidad := by
    by_cases he : j = i ∧ F = A₀
    · have hm : Puerto.sitio j F ∈ extremos D := by rw [hx,he.1,he.2];simp
      rw [if_pos he]
      exact (mem_filter.mp hm).2
    rw [if_neg he]
    cases ht' : D.tipo (.sitio j F) with
    | identidad => rfl
    | campo =>
      have hm : Puerto.sitio j F ∈ extremos D := mem_filter.mpr ⟨hp,ht'⟩
      simp [hx,boca,he] at hm
  have hdirecto (j) (hj : j < 2) (F) (hF : F ∈ D.dirs j) :
      (j = i ∧ F = A₀) ∨ (F ≠ A₀ ∧ F ∈ D.dirs (1-j) ∧
        D.par (.sitio j F) = .sitio (1-j) F) := by
    by_cases hh : j = i ∧ F = A₀
    · exact .inl hh
    have hs := (sitio_mem D j F).mpr ⟨by omega,hF⟩
    obtain ⟨hq',hb,hne,hg⟩ := v_par hf.valida hs
    have ht' := (htipo j F hs).trans (if_neg hh)
    have hfa := (v_ident hf.valida hs ht').1
    cases hp' : D.par (.sitio j F) with
    | marca => simp [hp',marca_mem,hf.marca] at hq'
    | nudo k u =>
      rw [hp'] at hq' hg
      obtain ⟨hk,hU⟩ := (nudo_mem ..).mp hq'
      have : k = 0 := by omega
      subst k
      rw [hc u (by omega),ht'] at hg
      contradiction
    | sitio l G =>
      rw [hp'] at hq' hb hne hfa
      have hGF : G = F := hfa
      subst G
      obtain ⟨hl,hG⟩ := (sitio_mem ..).mp hq'
      have hlj : l ≠ j := fun e => hne (by rw [e])
      have hl' : l = 1-j := by omega
      have hn : F ≠ A₀ := by
        intro hn
        subst F
        rcases (show j = i ∨ l = i by omega) with e|e
        · rw [e,h₂] at hp'
          contradiction
        · rw [e,h₂] at hb
          contradiction
      exact .inr ⟨hn,hl' ▸ hG,by rw [hl']⟩
  have hs : D.dirs (1-i) = ReinasNudos.Puentes.libres A₀ := by
    have hj : 1-i < 2 := by omega
    refine eq_of_subset_of_card_le ?_ ?_
    · intro F hF
      rcases hdirecto (1-i) hj F hF with ⟨he,_⟩|⟨hn,_,_⟩
      · omega
      exact enLibres.mpr hn
    · rw [tres]
      have hc := v_card hf.valida (i:=1-i) (by omega)
      omega
  have hfull : D.dirs i = univ := by
    apply eq_univ_of_forall
    intro F
    by_cases hn : F = A₀
    · rw [hn]; exact h₃
    have hF : F ∈ D.dirs (1-i) := hs.symm ▸ (enLibres.mpr hn)
    rcases hdirecto (1-i) (by omega) F hF with ⟨_,h'⟩|⟨_,hu',_⟩
    · contradiction
    rw [show 1-(1-i) = i by omega] at hu'
    exact hu'
  have hdirs : D.dirs = (red A₀ (D.fam 0) i t).dirs := by
    funext j
    by_cases hj : j < 2
    · by_cases he : j = i
      · subst j
        simpa [red,ReinasNudos.Puentes.arma,hi] using hfull
      have hj' : j = 1-i := by omega
      simpa [red,ReinasNudos.Puentes.arma,hj,he] using (show D.dirs j = ReinasNudos.Puentes.libres A₀ by rw [hj',hs])
    · simpa [red,ReinasNudos.Puentes.arma,hj] using v_dirs hf.valida (i:=j) (by omega)
  have hnudo (u) (hu' : u < 3) (hn : u ≠ t) :
      D.par (.nudo 0 u) = .nudo 0 (otro t u) ∧ D.tipo (.nudo 0 u) = .campo := by
    have hp' := (nudo_mem D 0 u).mpr ⟨by omega,by omega⟩
    obtain ⟨hq',hb,hne,hg⟩ := v_par hf.valida hp'
    have hh : D.par (.nudo 0 u) ∈ extremos D := mem_filter.mpr ⟨hq',hg.trans (hc u hu')⟩
    rw [hx,mem_insert] at hh
    have hh' : D.par (.nudo 0 u) ≠ .sitio i A₀ := by
      intro he
      rw [he,h₂] at hb
      exact hn (Puerto.nudo.inj hb.symm).2
    obtain ⟨v,hv,hv'⟩ := enBoca.mp (hh.resolve_left hh')
    have hvu : v ≠ u := fun e => hne (by rw [← hv',e])
    have hvt : v ≠ t := by
      intro he
      rw [← hv',he,ha] at hb
      contradiction
    exact ⟨by rw [← hv',show v = otro t u by unfold otro; omega],hc u hu'⟩
  have hpar (p) : D.par p = (red A₀ (D.fam 0) i t).par p ∧ D.tipo p = (red A₀ (D.fam 0) i t).tipo p := by
    by_cases hp' : p ∈ D.Puertos
    · cases p with
      | marca => simp [marca_mem,hf.marca] at hp'
      | sitio j F =>
        obtain ⟨hj,hF⟩ := (sitio_mem ..).mp hp'
        rw [hq] at hj
        have htipo' := htipo j F hp'
        rcases hdirecto j hj F hF with ⟨he',hf'⟩|⟨hne,_,hb⟩
        · rw [htipo',he',hf']
          simp [red,ReinasNudos.Puentes.arma,hi,h₂]
        · simp [red,ReinasNudos.Puentes.arma,hj,hne,hb,htipo']
      | nudo k u =>
        obtain ⟨hk,hU⟩ := (nudo_mem ..).mp hp'
        have : k = 0 := by omega
        subst k
        have hu' : u < 3 := by omega
        by_cases hn : u = t
        · subst u
          simp [red,ReinasNudos.Puentes.arma,ht,ha,hc t ht]
        obtain ⟨hc,hg⟩ := hnudo u hu' hn
        simp [red,ReinasNudos.Puentes.arma,hu',hn,hc,hg]
    have hp'' : p ∉ (red A₀ (D.fam 0) i t).Puertos := by
      intro hh
      apply hp'
      cases p with
      | marca => simp [marca_mem,red,ReinasNudos.Puentes.arma] at hh
      | sitio j F =>
        rw [sitio_mem] at hh ⊢
        rw [hdirs,hq]
        exact hh
      | nudo k u =>
        obtain ⟨hk,hU⟩ := (nudo_mem ..).mp hh
        change k < 1 at hk
        have : k = 0 := by omega
        subst k
        change u < 3 at hU
        exact (nudo_mem ..).mpr ⟨by omega,by omega⟩
    obtain ⟨a₁,a₂⟩ := v_fuera hf.valida hp'
    obtain ⟨b₁,b₂⟩ := v_fuera (valida A₀ (D.fam 0) hi ht) hp''
    exact ⟨a₁.trans b₁.symm,a₂.trans b₂.symm⟩
  refine ⟨A₀,i,t,hi,ht,Diagrama.ext hq hdirs hm ?_ ?_ hf.marca
    (funext fun p => (hpar p).1) (funext fun p => (hpar p).2)⟩
  · funext k
    by_cases hk : k = 0
    · subst k; rfl
    simp [red,ReinasNudos.Puentes.arma,hk,(v_norm hf.valida (κ:=k) (by omega)).2]
  · funext k
    by_cases hk : k = 0
    · subst k; exact hu
    simp [red,ReinasNudos.Puentes.arma,hk,(v_norm hf.valida (κ:=k) (by omega)).1]

abbrev DatoLibre := Fam × Fam × ℕ × ℕ

def opciones : Finset DatoLibre := univ ×ˢ univ ×ˢ range 2 ×ˢ range 3

def diagramaLibre (d : DatoLibre) := red d.1 d.2.1 d.2.2.1 d.2.2.2

theorem enOpciones : (a,b,i,t) ∈ opciones ↔ i < 2 ∧ t < 3 := by simp [opciones]

theorem inyectiva : Set.InjOn diagramaLibre (↑opciones) := by
  rintro ⟨a,b,i,t⟩ hi ⟨c,d,j,u⟩ hj h
  change red a b i t = red c d j u at h
  obtain ⟨hi,ht⟩ := enOpciones.mp hi
  have he : b = d := congrArg (fun D : Diagrama => D.fam 0) h
  subst d
  have hx := congrArg (fun D : Diagrama => D.tipo (.sitio i a)) h
  have hs : i = j ∧ a = c := by
    by_contra he
    simp [red,he] at hx
  obtain ⟨h₁,h₂⟩ := hs
  subst j c
  have hp := congrArg (fun D : Diagrama => D.par (.sitio i a)) h
  simp [red,ReinasNudos.Puentes.arma,hi] at hp
  rw [hp]

theorem biyeccion : Set.BijOn diagramaLibre (↑opciones) (↑(grupo .libre)) := by
  refine ⟨?_,inyectiva,?_⟩
  · rintro ⟨a,b,i,t⟩ h
    obtain ⟨hi,ht⟩ := enOpciones.mp h
    exact participa a b hi ht
  · intro D h
    obtain ⟨a,i,t,hi,ht,he⟩ := recupera h
    exact ⟨(a,D.fam 0,i,t),enOpciones.mpr ⟨hi,ht⟩,he.symm⟩

def campos (M : Diagrama) := M.primeros.filter fun p => M.tipo p = .campo

theorem numCampos (M : Diagrama) : (campos M).card = M.k := by
  rw [campos,Diagrama.primeros,filter_filter,Diagrama.k]
  exact congrArg Finset.card (filter_congr fun _ _ => and_comm)

theorem lectura (b : Fam) (hi : i < 2) (ht : t < 3) (hp : p ∈ (red a b i t).primeros) :
    arco (red a b i t) p =
      (if p ∈ ReinasNudos.Puentes.directas a then -1 else 1) *
      (if (ReinasNudos.Puentes.arma a i t).tipo p = .campo then nucleo b b else 1) *
      (if (red a b i t).tipo p = .campo ∧ (ReinasNudos.Puentes.arma a i t).tipo p ≠ .campo
        then -nucleo a b else 1) := by
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  rcases puertos (a:=a) (i:=i) (t:=t) hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
  · have hx : Puerto.sitio i a ∉ ReinasNudos.Puentes.directas a := by
      intro hx
      obtain ⟨G,hG,hg⟩ := mem_image.mp hx
      exact enLibres.mp hG (Puerto.sitio.inj hg).2
    simp [arco,signo,red,ReinasNudos.Puentes.arma,Puerto.esNudo,hi,hx,Diagrama.famP,nucleo]
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · have hx : Puerto.sitio 0 F ∈ ReinasNudos.Puentes.directas a :=
        mem_image_of_mem _ (enLibres.mpr hn)
      simp [arco,signo,red,ReinasNudos.Puentes.arma,Puerto.esNudo,hn,hx]
    · simp [red,ReinasNudos.Puentes.arma,hn,not_lt.mpr (antes F F).le] at ho
  · simp [arco,signo,red,ReinasNudos.Puentes.arma,Puerto.esNudo,
      ReinasNudos.Puentes.directas,ht,nucleo,Diagrama.famP]
    exact simetria _ _
  · simp [arco,signo,red,ReinasNudos.Puentes.arma,Puerto.esNudo,
      ReinasNudos.Puentes.directas,hu,hn,nucleo,Diagrama.famP]

theorem peso (a b : Fam) (hi : i < 2) (ht : t < 3) :
    contraccion (red a b i t) = nucleo b b * nucleo a b := by
  let M := red a b i t
  let N := ReinasNudos.Puentes.arma a i t
  have hk : M.k = 2 := ((pertenece .libre).mp (participa a b hi ht)).2.2.2.1
  have hk' : N.k = 1 := ReinasNudos.Puentes.campo a hi ht
  have hsub : campos N ⊆ campos M := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,?_⟩
    cases p with
    | marca => simp [N,ReinasNudos.Puentes.arma] at he
    | sitio => simp [N,ReinasNudos.Puentes.arma] at he
    | nudo k u =>
      obtain ⟨hk,hu⟩ := (nudo_mem ..).mp (mem_filter.mp hp).1
      change k < 1 at hk
      have : k = 0 := by omega
      subst k
      change u < 3 at hu
      simp [M,red,hu]
  have h₁ : M.primeros.filter (fun p => p ∈ ReinasNudos.Puentes.directas a) =
      ReinasNudos.Puentes.directas a := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨ReinasNudos.Puentes.directasPrimeras a i t hp,hp⟩⟩
  have h₂ : M.primeros.filter (fun p => N.tipo p = .campo) = campos N := rfl
  have h₃ : M.primeros.filter (fun p => M.tipo p = .campo ∧ N.tipo p ≠ .campo) =
      campos M \ campos N := by
    ext p
    change (p ∈ M.primeros.filter (fun p => M.tipo p = .campo ∧ N.tipo p ≠ .campo)) ↔
      p ∈ (M.primeros.filter fun p => M.tipo p = .campo) \
        (M.primeros.filter fun p => N.tipo p = .campo)
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [contraccion,prod_congr rfl (fun _ hp => lectura b hi ht hp),prod_mul_distrib,
    prod_mul_distrib,← prod_filter,← prod_filter,← prod_filter,h₁,h₂,h₃,prod_const,
    prod_const,prod_const,card_sdiff hsub,ReinasNudos.Puentes.cardDirectas,
    numCampos,numCampos,hk,hk']
  norm_num

theorem modelo : ReinasEtiquetas.Siete.importe .libre =
    1/6 * ∑ z ∈ opciones, nucleo z.2.1 z.2.1 * nucleo z.1 z.2.1 := by
  rw [ReinasEtiquetas.Siete.interior,ReinasEtiquetas.Siete.factor]
  congr 1
  symm
  refine sum_bij (fun z _ => diagramaLibre z) (fun _ h => biyeccion.1 h)
    (fun _ h _ g => inyectiva h g) (fun _ h => by
      obtain ⟨z,hz,he⟩ := biyeccion.2.2 h
      exact ⟨z,hz,he⟩) ?_
  rintro ⟨a,b,i,t⟩ h
  obtain ⟨hi,ht⟩ := enOpciones.mp h
  exact (peso a b hi ht).symm

theorem importe : ReinasEtiquetas.Siete.importe .libre = 3/4 := by
  rw [modelo]
  simp only [opciones,sum_product,sum_const,card_range,nsmul_eq_mul,sumaFam]
  simp [nucleo,par,natural,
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
    show Fam.A ≠ Fam.D by decide,
    show true ≠ false by decide,show false ≠ true by decide]
  norm_num

end Libre


theorem quedanDos : ReinasNudos.Cinco.resto = -(11/4) +
    (ReinasEtiquetas.Siete.importe .fijos + ReinasEtiquetas.Siete.importe .mixto) := by
  rw [reduccion,Libre.importe]
  ring

namespace Cubicos

open ReinasNudos.Puentes (otro tercero)
open ReinasEtiquetas.Siete (boca)

structure Codigo where
  m : Bool
  k : ℕ
  a : Fam
  b : Fam
  z : Par
  w : Par
  S : Finset Fam

variable {c : Codigo} {m : Bool} {r u : ℕ} {w : Par}

def Codigo.segundo (c : Codigo) := 1-c.k
def Codigo.extremo (c : Codigo) := if c.m then c.w.1 else menor c.w
def Codigo.x (c : Codigo) := Puerto.nudo c.k (menor c.z)
def Codigo.y (c : Codigo) := Puerto.nudo c.segundo c.extremo
def Codigo.P (c : Codigo) := insert c.a (if c.m then c.S else insert c.b c.S)

structure Bien (c : Codigo) : Prop where
  hk : c.k < 2
  hz : c.z ∈ pares 3
  ha : c.a ∉ c.S
  f : c.m = false → c.k = 0 ∧ c.w ∈ pares 3 ∧ c.a ≠ c.b ∧ c.b ∉ c.S ∧
    (c.S.card = 1 ∨ c.S.card = 2)
  g : c.m = true → c.w.1 < 3 ∧ c.w.2 = 0 ∧ (c.S.card = 2 ∨ c.S.card = 3)

theorem Bien.hr (_h : Bien c) : c.segundo < 2 := by unfold Codigo.segundo; omega
theorem Bien.ne (h : Bien c) : c.segundo ≠ c.k := by have := h.hk; unfold Codigo.segundo; omega
theorem Bien.ht (h : Bien c) : c.extremo < 3 := by
  cases hm : c.m with
  | false => simpa [Codigo.extremo,hm] using (bajos (h.f hm).2.1 (.inl rfl)).1
  | true => simpa [Codigo.extremo,hm] using (h.g hm).1

theorem dosIndices (h : Bien c) (hr : r < 2) : r = c.k ∨ r = c.segundo := by
  have := h.hk
  unfold Codigo.segundo
  omega

theorem tresIndices (hz : z ∈ pares 3) (hu : u < 3) :
    u = z.1 ∨ u = z.2 ∨ u = menor z := by
  obtain ⟨h₁,h₂,h₃⟩ := posiciones hz
  obtain ⟨h₄,h₅,h₆⟩ := bajos hz (.inl rfl)
  omega

def atado (a : Fam) (z : Par) (p : Puerto) (u : ℕ) :=
  if u = z.1 then Puerto.sitio 0 a else if u = z.2 then .sitio 1 a else p

def red (c : Codigo) : Diagrama where
  q := 2
  dirs j := if j < 2 then c.P else ∅
  m := 2
  fam r := if r < 2 then if r = c.k then c.a else c.b else .R
  puertos r := if r < 2 then 3 else 0
  marca := none
  par
    | .sitio j F =>
      if j < 2 then
        if F = c.a then .nudo c.k (if j = 0 then c.z.1 else c.z.2)
        else if c.m = false ∧ F = c.b then .nudo c.segundo (if j = 0 then c.w.1 else c.w.2)
        else if F ∈ c.S then .sitio (1-j) F else .sitio j F
      else .sitio j F
    | .nudo k u =>
      if k < 2 ∧ u < 3 then
        if k = c.k then atado c.a c.z c.y u
        else if c.m then if u = c.extremo then c.x else .nudo c.segundo (otro c.extremo u)
        else atado c.b c.w c.x u
      else .nudo k u
    | .marca => .marca
  tipo
    | .nudo k u =>
      if k < 2 ∧ u < 3 ∧ (if k = c.k then u = menor c.z else c.m = true ∨ u = c.extremo)
      then .campo else .identidad
    | _ => .identidad

theorem enP : F ∈ c.P ↔ F = c.a ∨ (c.m = false ∧ F = c.b) ∨ F ∈ c.S := by
  cases hm : c.m <;> simp [Codigo.P,hm]

theorem sitioMem (hj : j < 2) (h : F ∈ c.P) : Puerto.sitio j F ∈ (red c).Puertos :=
  (sitio_mem ..).mpr ⟨hj,by simpa [red,hj] using h⟩

theorem nudoMem (c : Codigo) (hr : r < 2) (hu : u < 3) : Puerto.nudo r u ∈ (red c).Puertos :=
  (nudo_mem ..).mpr ⟨hr,by simpa [red,hr] using hu⟩

def anclado (D : Diagrama) (a : Fam) (r : ℕ) (z : Par) : Prop :=
  arista D (.sitio 0 a) (.nudo r z.1) .identidad ∧
  arista D (.sitio 1 a) (.nudo r z.2) .identidad

theorem primera (h : Bien c) : anclado (red c) c.a c.k c.z := by
  obtain ⟨ha,hb,hn⟩ := posiciones h.hz
  obtain ⟨_,hx,hy⟩ := bajos h.hz (.inl rfl)
  simp [anclado,arista,red,h.hk,ha,hb,hn.symm,hx.symm,hy.symm,atado]

theorem segunda (h : Bien c) (hm : c.m = false) : anclado (red c) c.b c.segundo c.w := by
  obtain ⟨_,hz,hn,_⟩ := h.f hm
  obtain ⟨ha,hb,hne⟩ := posiciones hz
  obtain ⟨_,hx,hy⟩ := bajos hz (.inl rfl)
  simp [anclado,arista,red,h.hr,ha,hb,hne.symm,hx.symm,hy.symm,atado,
    h.ne,hm,hn.symm,Codigo.extremo]

theorem directo (h : Bien c) (hf : F ∈ c.S) :
    arista (red c) (.sitio 0 F) (.sitio 1 F) .identidad := by
  have ha : F ≠ c.a := fun e => h.ha (e ▸ hf)
  have hb : ¬(c.m = false ∧ F = c.b) :=
    fun he => (h.f he.1).2.2.2.1 (he.2 ▸ hf)
  simp only [arista,red,ha,hb,hf,if_pos Nat.zero_lt_two,if_pos Nat.one_lt_two,
    if_false,if_true,true_and]

theorem puente (h : Bien c) : arista (red c) c.x c.y .campo := by
  obtain ⟨ht,h₁,h₂⟩ := bajos h.hz (.inl rfl)
  have hy : (red c).par c.y = c.x ∧ (red c).tipo c.y = .campo := by
    cases hm : c.m with
    | true => simp [red,Codigo.y,h.hr,h.ht,h.ne,hm]
    | false =>
      obtain ⟨_,hz,_,_⟩ := h.f hm
      obtain ⟨ht,hx,hy⟩ := bajos hz (.inl rfl)
      simp [red,Codigo.y,Codigo.extremo,hm,h.hr,h.ne,ht,hx,hy,atado]
  exact ⟨by simp [red,Codigo.x,h.hk,ht,h₁,h₂,atado],hy.1,
    by simp [red,Codigo.x,h.hk,ht],hy.2⟩

theorem bucle (h : Bien c) (hm : c.m = true) (hu : u < 3) (hn : u ≠ c.extremo) :
    arista (red c) (.nudo c.segundo u) (.nudo c.segundo (otro c.extremo u)) .campo := by
  obtain ⟨ha,hb,_,he⟩ := tercero h.ht hu hn
  simp [arista,red,h.hr,h.ne,hu,hn,hm,ha,hb,he]

def reglas (D : Diagrama) (c : Codigo) : Prop :=
  anclado D c.a c.k c.z ∧ (c.m = false → anclado D c.b c.segundo c.w) ∧
  (∀ F ∈ c.S, arista D (.sitio 0 F) (.sitio 1 F) .identidad) ∧
  arista D c.x c.y .campo ∧
  (c.m = true → ∀ u < 3, u ≠ c.extremo → arista D (.nudo c.segundo u) (.nudo c.segundo (otro c.extremo u)) .campo)

theorem reglasDe (h : Bien c) : reglas (red c) c :=
  ⟨primera h,segunda h,fun _ => directo h,puente h,fun hm _ => bucle h hm⟩

/-- Para verificar identidades puerto a puerto basta comprobar las
cuatro clases de aristas, con ambas orientaciones. -/
theorem recorre (h : Bien c) (hp : p ∈ (red c).Puertos)
    (R : Puerto → Puerto → Tipo → Prop)
    (ha : ∀ r a z, r < 2 → a ∈ c.P → z ∈ pares 3 → (red c).fam r = a →
      (∀ D, reglas D c → anclado D a r z) →
      (R (.sitio 0 a) (.nudo r z.1) .identidad ∧ R (.nudo r z.1) (.sitio 0 a) .identidad) ∧
      (R (.sitio 1 a) (.nudo r z.2) .identidad ∧ R (.nudo r z.2) (.sitio 1 a) .identidad))
    (hd : ∀ F ∈ c.S, R (.sitio 0 F) (.sitio 1 F) .identidad ∧
      R (.sitio 1 F) (.sitio 0 F) .identidad)
    (hx : R c.x c.y .campo ∧ R c.y c.x .campo)
    (hb : c.m = true → ∀ u < 3, u ≠ c.extremo → R (.nudo c.segundo u) (.nudo c.segundo (otro c.extremo u)) .campo) :
    ∃ q τ, R p q τ := by
  have h₁ := ha c.k c.a c.z h.hk (enP.mpr (.inl rfl)) h.hz
    (by simp [red,h.hk]) (fun _ hr => hr.1)
  have h₂ (hm : c.m = false) := ha c.segundo c.b c.w h.hr
    (enP.mpr (.inr (.inl ⟨hm,rfl⟩))) (h.f hm).2.1
    (by simp [red,h.hr,h.ne]) (fun _ hr => hr.2.1 hm)
  cases p with
  | marca => simp [marca_mem,red] at hp
  | sitio j F =>
    obtain ⟨hj,hF⟩ := (sitio_mem ..).mp hp
    change j < 2 at hj
    simp only [red,if_pos hj] at hF
    rcases enP.mp hF with rfl|⟨hm,rfl⟩|hf
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact ⟨_,_,h₁.1.1⟩
      · exact ⟨_,_,h₁.2.1⟩
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact ⟨_,_,(h₂ hm).1.1⟩
      · exact ⟨_,_,(h₂ hm).2.1⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨_,_,(hd F hf).1⟩
    · exact ⟨_,_,(hd F hf).2⟩
  | nudo r u =>
    obtain ⟨hr,hu⟩ := (nudo_mem ..).mp hp
    change r < 2 at hr
    simp only [red,if_pos hr] at hu
    rcases dosIndices h hr with e|e
    · subst r
      rcases tresIndices h.hz hu with hu|hu|hu <;> subst u
      · exact ⟨_,_,h₁.1.2⟩
      · exact ⟨_,_,h₁.2.2⟩
      · exact ⟨_,_,hx.1⟩
    subst r
    cases hm : c.m with
    | false =>
      rcases tresIndices (h.f hm).2.1 hu with hu|hu|hu <;> subst u
      · exact ⟨_,_,(h₂ hm).1.2⟩
      · exact ⟨_,_,(h₂ hm).2.2⟩
      · rw [← show c.extremo = menor c.w by simp [Codigo.extremo,hm]]
        exact ⟨_,_,hx.2⟩
    | true =>
      by_cases hn : u = c.extremo
      · subst u; exact ⟨_,_,hx.2⟩
      exact ⟨_,_,hb hm u hu hn⟩

theorem correctas (h : Bien c) (hp : p ∈ (red c).Puertos) : correcto (red c) p := by
  let R (p _q : Puerto) (_ : Tipo) := correcto (red c) p
  have hx : c.x ≠ c.y := by simp [Codigo.x,Codigo.y,h.ne.symm]
  have he := puente h
  have hg : ∃ q τ, R p q τ := by
    refine recorre h hp R ?_ ?_ ?_ ?_
    · intro r a z hr ha hz he hn
      obtain ⟨h₁,h₂⟩ := hn _ (reglasDe h)
      obtain ⟨hu,hv,_⟩ := posiciones hz
      exact ⟨⟨verifica h₁ (nudoMem c hr hu) (by simp) (by simp [Diagrama.famP,he,Puerto.esNudo]),
        verifica (inv h₁) (sitioMem Nat.zero_lt_two ha) (by simp)
          (by simp [Diagrama.famP,he,Puerto.esNudo])⟩,
        ⟨verifica h₂ (nudoMem c hr hv) (by simp) (by simp [Diagrama.famP,he,Puerto.esNudo]),
        verifica (inv h₂) (sitioMem Nat.one_lt_two ha) (by simp)
          (by simp [Diagrama.famP,he,Puerto.esNudo])⟩⟩
    · intro F hF
      have hs : F ∈ c.P := enP.mpr (.inr (.inr hF))
      exact ⟨verifica (directo h hF) (sitioMem Nat.one_lt_two hs) (by simp)
        (by simp [Diagrama.famP,Puerto.esNudo]),
        verifica (inv (directo h hF)) (sitioMem Nat.zero_lt_two hs) (by simp)
          (by simp [Diagrama.famP,Puerto.esNudo])⟩
    · exact ⟨verifica he (nudoMem c h.hr h.ht) hx.symm (by simp),
        verifica (inv he) (nudoMem c h.hk (bajos h.hz (.inl rfl)).1) hx (by simp)⟩
    · intro hm u hu hn
      have ht := tercero h.ht hu hn
      exact verifica (bucle h hm hu hn) (nudoMem c h.hr ht.1)
        (by simp [ht.2.2.1]) (by simp)
  obtain ⟨_,_,hh⟩ := hg
  exact hh

theorem tamP (h : Bien c) : c.P.card = 3 ∨ c.P.card = 4 := by
  cases hm : c.m with
  | false =>
    obtain ⟨_,_,hn,hb,hs⟩ := h.f hm
    simp only [Codigo.P,hm,Bool.false_eq_true,if_false]
    rw [card_insert_of_not_mem (by simp [hn,h.ha]),card_insert_of_not_mem hb]
    omega
  | true =>
    have hs := (h.g hm).2.2
    rw [Codigo.P,if_pos hm,card_insert_of_not_mem h.ha]
    omega

theorem valida (h : Bien c) : (red c).Valido := by
  refine ⟨?_,?_,?_,?_,?_,fun _ hp => (correctas h hp).1,?_,fun _ hp => (correctas h hp).2⟩
  · intro j hj
    change j < 2 at hj
    simpa [red,hj] using tamP h
  · intro j hj
    change 2 ≤ j at hj
    simp [red,not_lt.mpr hj]
  · intro r hr
    change r < 2 at hr
    simp [red,hr]
  · intro r hr
    change 2 ≤ r at hr
    simp [red,not_lt.mpr hr]
  · intro F hf; cases hf
  · intro p hp
    cases p with
    | marca => exact ⟨rfl,rfl⟩
    | nudo r u =>
      by_cases hr : r < 2
      · have hu : ¬u < 3 := fun e => hp (nudoMem c hr e)
        simp [red,hu]
      simp [red,hr]
    | sitio j F =>
      by_cases hj : j < 2
      · have hn : F ∉ c.P := fun e => hp (sitioMem hj e)
        have ha : F ≠ c.a := fun e => hn (enP.mpr (.inl e))
        have hb : ¬(c.m = false ∧ F = c.b) := fun e => hn (enP.mpr (.inr (.inl e)))
        have hs : F ∉ c.S := fun e => hn (enP.mpr (.inr (.inr e)))
        simp only [red,if_pos hj,if_neg ha,if_neg hb,if_neg hs,and_self]
      simp [red,hj]

theorem conexa (h : Bien c) : (red c).Conexo := by
  have ha : c.a ∈ c.P := enP.mpr (.inl rfl)
  have h₀ := sitioMem Nat.zero_lt_two ha
  have h₁ := sitioMem Nat.one_lt_two ha
  refine ⟨⟨_,h₀⟩,?_⟩
  rintro Z hc ⟨p,hp,hp'⟩ q hq
  have eq (p q : Puerto) (hp : p ∈ (red c).Puertos) (he : (red c).par p = q) :
      p.vertice ∈ Z ↔ q.vertice ∈ Z := by
    subst q
    refine ⟨hc _ hp,?_⟩
    intro hq
    obtain ⟨hp',hf,_⟩ := v_par (valida h) hp
    have := hc _ hp' hq
    rw [hf] at this
    exact this
  have hx := eq _ _ (nudoMem c h.hk (bajos h.hz (.inl rfl)).1) (puente h).1
  have todo (p) (hp : p ∈ (red c).Puertos) :
      p.vertice ∈ Z ↔ Vertice.nudo c.k ∈ Z := by
    cases p with
    | marca => simp [marca_mem,red] at hp
    | sitio j F =>
      have hj : j < 2 := ((sitio_mem ..).mp hp).1
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact eq _ _ h₀ (primera h).1.1
      · exact eq _ _ h₁ (primera h).2.1
    | nudo k u =>
      rcases dosIndices h (show k < 2 from ((nudo_mem ..).mp hp).1) with he|he <;> subst k
      · rfl
      · exact hx.symm
  exact (todo q hq).mpr ((todo p hp).mp hp')

theorem rangoRed (h : Bien c) : (red c).rango = 2 := by
  have ha : c.a ∈ c.P := enP.mpr (.inl rfl)
  have hs : 0 < c.S.card := by
    cases hm : c.m with
    | false => have := (h.f hm).2.2.2.2;omega
    | true => have := (h.g hm).2.2;omega
  obtain ⟨F,hF⟩ := card_pos.mp hs
  have hn : F ≠ c.a := fun e => h.ha (e ▸ hF)
  have hf : F ∈ c.P := enP.mpr (.inr (.inr hF))
  obtain ⟨hu,hv⟩ := primera h
  have hd := directo h hF
  refine rangoDos rfl hn ?_ ?_
  · exact ⟨Nat.zero_lt_two,Nat.one_lt_two,hf,hf,hd.2.2.1,hd.2.2.2,.inl hd.1⟩
  · exact ⟨Nat.zero_lt_two,Nat.one_lt_two,ha,ha,hu.2.2.1,hv.2.2.1,
      .inr ⟨_,_,_,hu.1,hv.1⟩⟩

theorem porNudo (h : Bien c) :
    (identidades (red c) c.k).card = 2 ∧
    (identidades (red c) c.segundo).card = if c.m then 0 else 2 := by
  have uno (r : ℕ) (hr : r < 2) (t : ℕ) (ht : t < 3)
      (he : ∀ u < 3, (red c).tipo (.nudo r u) = .identidad ↔ u ≠ t) :
      (identidades (red c) r).card = 2 := by
    have hx : identidades (red c) r = ((range 3).erase t).image (Puerto.nudo r) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hm,hf⟩ := mem_filter.mp hp
        obtain ⟨u,hu,rfl⟩ := enBoca.mp hm
        simp [red,hr] at hu
        exact mem_image.mpr ⟨u,mem_erase.mpr ⟨(he u hu).mp hf,mem_range.mpr hu⟩,rfl⟩
      intro hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨hn,hu⟩ := mem_erase.mp hu
      have hu' := mem_range.mp hu
      exact mem_filter.mpr ⟨enBoca.mpr ⟨u,by simp [red,hr,hu'],rfl⟩,(he u hu').mpr hn⟩
    rw [hx,card_image_of_injective _ (show Function.Injective (Puerto.nudo r) from
      fun _ _ e => (Puerto.nudo.inj e).2),card_erase_of_mem (mem_range.mpr ht),card_range]
  constructor
  · apply uno _ h.hk _ (bajos h.hz (.inl rfl)).1
    intro u hu
    simp [red,h.hk,hu]
  cases hm : c.m with
  | false =>
    apply uno _ h.hr _ h.ht
    intro u hu
    simp [red,h.hr,h.ne,hm,hu]
  | true =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_not_mem
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨u,hu,rfl⟩ := enBoca.mp hp
    simp [red,h.hr] at hu
    simp [red,h.hr,h.ne,hm,hu] at he

def claseDos (m : Bool) : Caso := if m then .mixto else .fijos

theorem dosCampos (h : Bien c) :
    (red c).k = if c.m then 2 else 1 := by
  have he : extremos (red c) = puntas (red c) c.k ∪ puntas (red c) c.segundo := by
    refine Subset.antisymm ?_ (union_subset (enExtremos h.hk) (enExtremos h.hr))
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    cases p with
    | marca => simp [red] at he
    | sitio => simp [red] at he
    | nudo r u =>
      obtain ⟨hr,hu⟩ := (nudo_mem ..).mp hp
      have hx : Puerto.nudo r u ∈ puntas (red c) r := by
        refine mem_sdiff.mpr ⟨enBoca.mpr ⟨u,hu,rfl⟩,fun e => ?_⟩
        have ht := (mem_filter.mp e).2
        rw [he] at ht
        contradiction
      rcases dosIndices h hr with ha|ha <;> subst r
      · exact mem_union_left _ hx
      · exact mem_union_right _ hx
  have ht := Libre.cuentaExtremos (valida h)
  rw [he,card_union_of_disjoint (ReinasEtiquetas.Siete.separadas _ h.ne.symm)] at ht
  have ha := total (red c) c.k
  have hb := total (red c) c.segundo
  rw [(porNudo h).1,show (red c).puertos c.k = 3 by simp [red,h.hk]] at ha
  rw [(porNudo h).2,show (red c).puertos c.segundo = 3 by simp [red,h.hr]] at hb
  split_ifs at hb ⊢ <;> omega

theorem libresDos (h : Bien c) : (red c).f = if c.m then 1 else 0 := by
  have hf (r a z) (_hr : r < 2) (ha : a ∈ c.P) (he : anclado (red c) a r z) :
      ¬libre (red c) r :=
    fun hx => hx ⟨0,a,z.1,Nat.zero_lt_two,ha,he.1.2.2.1,he.1.1⟩
  have h₁ := hf _ _ _ h.hk (enP.mpr (.inl rfl)) (primera h)
  have h₂ : libre (red c) c.segundo ↔ c.m = true := by
    cases hm : c.m with
    | false =>
      have hx := hf _ _ _ h.hr (enP.mpr (.inr (.inl ⟨hm,rfl⟩))) (segunda h hm)
      simp [hx]
    | true =>
      refine ⟨fun _ => rfl,fun _ => ?_⟩
      rintro ⟨j,F,u,hj,hF,ht,hp⟩
      obtain ⟨hq,_,_,he⟩ := v_par (valida h) ((sitio_mem ..).mpr ⟨hj,hF⟩)
      rw [hp] at hq he
      have hx : Puerto.nudo c.segundo u ∈ identidades (red c) c.segundo :=
        mem_filter.mpr ⟨enBoca.mpr ⟨u,((nudo_mem ..).mp hq).2,rfl⟩,he.trans ht⟩
      have hy := (porNudo h).2
      rw [if_pos hm,card_eq_zero] at hy
      rw [hy] at hx
      exact not_mem_empty _ hx
  have hr : range (red c).m = {c.k,c.segundo} := by
    change range 2 = _
    ext r
    rw [mem_range,mem_insert,mem_singleton]
    refine ⟨dosIndices h,?_⟩
    rintro (rfl|rfl)
    · exact h.hk
    · exact h.hr
  rw [← ReinasEtiquetas.Siete.libres,hr]
  cases hm : c.m <;> simp [filter_insert,filter_singleton,h₁,h₂,hm]

theorem perteneceC (h : Bien c) : red c ∈ grupo (claseDos c.m) := by
  have hr := rangoRed h
  have hk := dosCampos h
  have hf := libresDos h
  refine (pertenece _).mpr ⟨mem_filter.mpr ⟨?_,rfl,hr⟩,?_⟩
  · apply ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
    refine ⟨valida h,conexa h,rfl,?_⟩
    have hx : (red c).xb = 0 := by simp [Diagrama.xb,red]
    simp only [Diagrama.coste,hr,hf,hk,hx,show (red c).q = 2 from rfl]
    cases c.m <;> norm_num
  obtain ⟨h₁,h₂⟩ := porNudo h
  have hl := h.hk
  cases hm : c.m with
  | false =>
    have hz := (h.f hm).1
    have ho : c.segundo = 1 := by simp [Codigo.segundo,hz]
    rw [hz] at h₁
    rw [ho,if_neg (by simp [hm])] at h₂
    rw [if_neg (by simp [hm])] at hf hk
    exact ⟨rfl,hf,hk,⟨rfl,h₁⟩,rfl,h₂⟩
  | true =>
    rw [if_pos hm] at hf hk h₂
    refine ⟨rfl,hf,hk,?_⟩
    rcases (show c.k = 0 ∨ c.k = 1 by omega) with hz|hz
    · have ho : c.segundo = 1 := by simp [Codigo.segundo,hz]
      rw [hz] at h₁
      rw [ho] at h₂
      exact .inr ⟨⟨rfl,h₁⟩,rfl,h₂⟩
    · have ho : c.segundo = 0 := by simp [Codigo.segundo,hz]
      rw [hz] at h₁
      rw [ho] at h₂
      exact .inl ⟨⟨rfl,h₂⟩,rfl,h₁⟩

structure Perfil (D : Diagrama) (m : Bool) (k : ℕ) : Prop where
  hf : Forma D
  hm : D.m = 2
  hk : D.k = if m then 2 else 1
  hu : ∀ r < 2, D.puertos r = 3
  hi : k < 2
  h₀ : m = false → k = 0
  ha : (identidades D k).card = 2
  hb : (identidades D (1-k)).card = if m then 0 else 2

variable {k : ℕ}

theorem perfiles (hd : D ∈ grupo (claseDos m)) : ∃ k, Perfil D m k := by
  obtain ⟨hd,hc⟩ := (pertenece _).mp hd
  have hf := (catalogada hd).1
  have hu (h₀ : D.puertos 0 = 3) (h₁ : D.puertos 1 = 3) : ∀ r < 2, D.puertos r = 3 := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> assumption
  cases m with
  | false =>
    obtain ⟨hm,_,hk,⟨h₀,ha⟩,h₁,hb⟩ := hc
    exact ⟨0,hf,hm,hk,hu h₀ h₁,Nat.zero_lt_two,fun _ => rfl,ha,hb⟩
  | true =>
    obtain ⟨hm,_,hk,hq⟩ := hc
    rcases hq with ⟨⟨h₀,ha⟩,h₁,hb⟩|⟨⟨h₀,ha⟩,h₁,hb⟩
    · exact ⟨1,hf,hm,hk,hu h₀ h₁,Nat.one_lt_two,by simp,hb,ha⟩
    · exact ⟨0,hf,hm,hk,hu h₀ h₁,Nat.zero_lt_two,by simp,ha,hb⟩

theorem anclas (H : Perfil D m k) (hr : r < 2) (hi : (identidades D r).card = 2) :
    ∃ z ∈ pares 3, anclado D (D.fam r) r z := by
  have hr' : r < D.m := by rw [H.hm];exact hr
  obtain ⟨z,⟨hz,h₁,h₂⟩,_⟩ := asignacion H.hf hr' hi
  rw [H.hu r hr] at hz
  have he : identidades D r = {.nudo r z.1,.nudo r z.2} := by
    refine eq_of_subset_of_card_le ?_ (by simp [hi,(posiciones hz).2.2])
    have hs := ReinasEtiquetas.Siete.cobertura H.hf hr'
    rw [H.hf.sitios,show range 2 = {0,1} by decide] at hs
    simpa [h₁,h₂] using hs
  have aux (j u) (hp : D.par (.sitio j (D.fam r)) = .nudo r u)
      (hm : Puerto.nudo r u ∈ identidades D r) :
      arista D (.sitio j (D.fam r)) (.nudo r u) .identidad := by
    have hs : Puerto.sitio j (D.fam r) ∈ D.Puertos := by
      by_contra hn
      have := (v_fuera H.hf.valida hn).1
      rw [hp] at this
      contradiction
    obtain ⟨_,hb,_,ht⟩ := v_par H.hf.valida hs
    rw [hp] at hb ht
    have hc := (mem_filter.mp hm).2
    exact ⟨hp,hb,ht.symm.trans hc,hc⟩
  exact ⟨z,hz,aux _ _ h₁ (by rw [he];simp),aux _ _ h₂ (by rw [he];simp)⟩

theorem todosNudos (H : Perfil D m k) :
    extremos D = puntas D k ∪ puntas D (1-k) := by
  have hr : 1-k < 2 := by omega
  have hk := H.hi
  have hh : k ≠ 1-k := by omega
  symm
  refine eq_of_subset_of_card_le (union_subset (enExtremos (show k < D.m by rw [H.hm];exact hk))
    (enExtremos (show 1-k < D.m by rw [H.hm];exact hr))) ?_
  rw [card_union_of_disjoint (ReinasEtiquetas.Siete.separadas D hh),Libre.cuentaExtremos H.hf.valida,H.hk]
  have h₁ := total D k
  have h₂ := total D (1-k)
  rw [H.hu k hk,H.ha] at h₁
  rw [H.hu _ hr,H.hb] at h₂
  split_ifs at h₂ ⊢ <;> omega

theorem extremoNudo (H : Perfil D m k) (hp : p ∈ extremos D) :
    ∃ r < 2, ∃ u < 3, p = Puerto.nudo r u := by
  rw [todosNudos H] at hp
  have aux {r : ℕ} (hr : r < 2) (hp : p ∈ puntas D r) :
      ∃ r < 2, ∃ u < 3, p = Puerto.nudo r u := by
    obtain ⟨u,hu,rfl⟩ := enBoca.mp (mem_sdiff.mp hp).1
    rw [H.hu _ hr] at hu
    exact ⟨r,hr,u,hu,rfl⟩
  rcases mem_union.mp hp with hp|hp
  · exact aux H.hi hp
  exact aux (by omega) hp

theorem lleva (H : Perfil D m k) (hr : r < 2) (hz : z ∈ pares 3)
    (ha : anclado D (D.fam r) r z) :
    ∀ u < 3, D.tipo (.nudo r u) = .campo ↔ u = menor z := by
  have hb : identidades D r = {.nudo r z.1,.nudo r z.2} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · obtain ⟨hu,hv,_⟩ := posiciones hz
      exact insert_subset (mem_filter.mpr ⟨enBoca.mpr ⟨z.1,by rw [H.hu _ hr]; exact hu,rfl⟩,
        ha.1.2.2.2⟩) (singleton_subset_iff.mpr (mem_filter.mpr
          ⟨enBoca.mpr ⟨z.2,by rw [H.hu _ hr]; exact hv,rfl⟩,ha.2.2.2.2⟩))
    simpa [(posiciones hz).2.2] using ReinasEtiquetas.Siete.dos H.hf
      (show r < D.m by rw [H.hm];exact hr)
  intro u hu
  obtain ⟨_,hx,hy⟩ := bajos hz (.inl rfl)
  rcases tresIndices hz hu with e|e|e <;> subst u
  · simp [ha.1.2.2.2,hx.symm]
  · simp [ha.2.2.2,hy.symm]
  have hp : Puerto.nudo r (menor z) ∈ puntas D r :=
    mem_sdiff.mpr ⟨enBoca.mpr ⟨_,by rw [H.hu _ hr]; exact hu,rfl⟩,by simp [hb,hx,hy]⟩
  have ht := (mem_filter.mp (enExtremos (show r < D.m by rw [H.hm];exact hr) hp)).2
  exact ⟨fun _ => rfl,fun _ => ht⟩

theorem esPuente (H : Perfil D m k) (hz : z ∈ pares 3) (ha : anclado D (D.fam k) k z) :
    ∃ t < 3, arista D (.nudo k (menor z)) (.nudo (1-k) t) .campo := by
  have hf := lleva H H.hi hz ha
  have hu := (bajos hz (.inl rfl)).1
  have hc := (hf _ hu).mpr rfl
  have hp := (nudo_mem D k (menor z)).mpr
    ⟨by rw [H.hm];exact H.hi,by rw [H.hu _ H.hi];exact hu⟩
  obtain ⟨hq,he,hn,ht⟩ := v_par H.hf.valida hp
  obtain ⟨r,hr,t,ht',hb⟩ := extremoNudo H (mem_filter.mpr ⟨hq,ht.trans hc⟩)
  rw [hb] at he hn ht
  have hne : r ≠ k := by
    rintro rfl
    have h := (hf _ ht').mp (ht.trans hc)
    exact hn (by rw [h])
  have hi := H.hi
  have hh : r = 1-k := by omega
  subst r
  exact ⟨t,ht',hb,he,hc,ht.trans hc⟩

theorem gira (H : Perfil D true k) (hz : z ∈ pares 3) (ha : anclado D (D.fam k) k z)
    (ht : t < 3) (hp : arista D (.nudo k (menor z)) (.nudo (1-k) t) .campo)
    (hu : u < 3) (hn : u ≠ t) :
    arista D (.nudo (1-k) u) (.nudo (1-k) (otro t u)) .campo := by
  have hr : 1-k < 2 := by omega
  have hb : (identidades D (1-k)).card = 0 := H.hb
  have he : Puerto.nudo (1-k) u ∈ puntas D (1-k) :=
    mem_sdiff.mpr ⟨enBoca.mpr ⟨u,by rw [H.hu _ hr];exact hu,rfl⟩,by simp [card_eq_zero.mp hb]⟩
  obtain ⟨hm,hc⟩ := mem_filter.mp (enExtremos (show 1-k < D.m by rw [H.hm];exact hr) he)
  obtain ⟨hq,hg,hne,hy⟩ := v_par H.hf.valida hm
  obtain ⟨s,hs,v,hv,hb⟩ := extremoNudo H (mem_filter.mpr ⟨hq,hy.trans hc⟩)
  rw [hb] at hg hne hy
  have hk := H.hi
  have hs' : s ≠ k := by
    intro e
    subst s
    rw [(lleva H H.hi hz ha _ hv).mp (hy.trans hc),hp.1] at hg
    exact hn (Puerto.nudo.inj hg.symm).2
  have hh : s = 1-k := by omega
  subst s
  have hv' : v ≠ t := by
    intro e
    rw [e,hp.2.1] at hg
    have := (Puerto.nudo.inj hg).1
    omega
  have hvu : v ≠ u := fun e => hne (by rw [e])
  rw [← show v = otro t u by unfold otro;omega]
  exact ⟨hb,hg,hc,hy.trans hc⟩

def comunes (D : Diagrama) (m : Bool) (k : ℕ) :=
  (D.dirs 0).filter fun F => F ≠ D.fam k ∧ ¬(m = false ∧ F = D.fam (1-k))

theorem directaReal (H : Perfil D m k) (hj : j < 2) (hf : F ∈ D.dirs j)
    (ha : F ≠ D.fam k) (hb : ¬(m = false ∧ F = D.fam (1-k))) :
    F ∈ comunes D m k ∧ F ∈ D.dirs 1 ∧ arista D (.sitio 0 F) (.sitio 1 F) .identidad := by
  have hp := (sitio_mem D j F).mpr ⟨by rw [H.hf.sitios];exact hj,hf⟩
  have ht : D.tipo (.sitio j F) = .identidad := by
    cases ht : D.tipo (.sitio j F) with
    | identidad => rfl
    | campo =>
      obtain ⟨_,_,_,_,he⟩ := extremoNudo H (mem_filter.mpr ⟨hp,ht⟩)
      contradiction
  obtain ⟨hq,hu,hne,hg⟩ := v_par H.hf.valida hp
  have he := (v_ident H.hf.valida hp ht).1
  cases hx : D.par (.sitio j F) with
  | marca => simp [hx,marca_mem,H.hf.marca] at hq
  | nudo r u =>
    rw [hx] at hq hg he
    obtain ⟨hr,hU⟩ := (nudo_mem ..).mp hq
    rw [H.hm] at hr
    have hk := H.hi
    rcases (show r = k ∨ r = 1-k by omega) with h|h <;> subst r
    · exact (ha (Eq.symm he)).elim
    cases hm : m with
    | false => exact (hb ⟨hm,Eq.symm he⟩).elim
    | true =>
      have hy : Puerto.nudo (1-k) u ∈ identidades D (1-k) :=
        mem_filter.mpr ⟨enBoca.mpr ⟨u,hU,rfl⟩,hg.trans ht⟩
      have hz := H.hb
      rw [if_pos hm,card_eq_zero] at hz
      rw [hz] at hy
      exact (not_mem_empty _ hy).elim
  | sitio r G =>
    rw [hx] at hq hu hne hg he
    have hg' : G = F := he
    subst G
    obtain ⟨hr,hy⟩ := (sitio_mem ..).mp hq
    rw [H.hf.sitios] at hr
    have hrj : r ≠ j := fun e => hne (by rw [e])
    rcases (show j = 0 ∧ r = 1 ∨ j = 1 ∧ r = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨mem_filter.mpr ⟨hf,ha,hb⟩,hy,hx,hu,ht,hg.trans ht⟩
    · exact ⟨mem_filter.mpr ⟨hy,ha,hb⟩,hf,hu,hx,hg.trans ht,ht⟩

def modeloC (D : Diagrama) (m : Bool) (k : ℕ) (z w : Par) : Codigo :=
  ⟨m,k,D.fam k,D.fam (1-k),z,w,comunes D m k⟩

theorem dosSitios (H : Perfil D m k) (ha : anclado D (D.fam k) k z)
    (hb : m = false → anclado D (D.fam (1-k)) (1-k) w) (hj : j < 2) :
    D.dirs j = (modeloC D m k z w).P := by
  have aux {a r z} (he : anclado D a r z) : a ∈ D.dirs j := by
    by_contra hn
    have hh := (v_fuera H.hf.valida (p:=.sitio j a)
      (fun h => hn ((sitio_mem ..).mp h).2)).1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [he.1.1] at hh; contradiction
    · rw [he.2.1] at hh; contradiction
  ext F
  rw [enP]
  change F ∈ D.dirs j ↔ F = D.fam k ∨ (m = false ∧ F = D.fam (1-k)) ∨ F ∈ comunes D m k
  constructor
  · intro hf
    by_cases hn : F = D.fam k
    · exact .inl hn
    by_cases ho : m = false ∧ F = D.fam (1-k)
    · exact .inr (.inl ho)
    exact .inr (.inr (directaReal H hj hf hn ho).1)
  · rintro (hf|⟨hm,hf⟩|hf)
    · rw [hf]; exact aux ha
    · rw [hf]; exact aux (hb hm)
    obtain ⟨hF,hn,ho⟩ := mem_filter.mp hf
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact hF
    exact (directaReal H Nat.zero_lt_two hF hn ho).2.1

theorem bienReal (H : Perfil D m k) (hz : z ∈ pares 3)
    (ha : anclado D (D.fam k) k z) (hb : m = false → anclado D (D.fam (1-k)) (1-k) w)
    (hw : m = false → w ∈ pares 3) (ht : m = true → w.1 < 3 ∧ w.2 = 0) :
    Bien (modeloC D m k z w) := by
  have hx := v_card H.hf.valida (i:=0) (by rw [H.hf.sitios]; decide)
  rw [dosSitios H ha hb Nat.zero_lt_two] at hx
  have hs : D.fam k ∉ comunes D m k := fun h => (mem_filter.mp h).2.1 rfl
  refine ⟨H.hi,hz,hs,?_,?_⟩
  · intro hm
    change m = false at hm
    have hne : D.fam k ≠ D.fam (1-k) := by
      intro he
      have hg := ha.1.1
      rw [he,(hb hm).1.1] at hg
      have := (Puerto.nudo.inj hg).1
      have hk := H.hi
      omega
    have hn : D.fam (1-k) ∉ comunes D m k := fun e => (mem_filter.mp e).2.2 ⟨hm,rfl⟩
    refine ⟨H.h₀ hm,hw hm,hne,hn,?_⟩
    change (comunes D m k).card = 1 ∨ (comunes D m k).card = 2
    simp only [modeloC,Codigo.P,if_neg (show m ≠ true by simp [hm])] at hx
    rw [card_insert_of_not_mem (by simp [hne,hs]),card_insert_of_not_mem hn] at hx
    omega
  intro hm
  change m = true at hm
  refine ⟨(ht hm).1,(ht hm).2,?_⟩
  change (comunes D m k).card = 2 ∨ (comunes D m k).card = 3
  simp only [modeloC,Codigo.P,if_pos hm,card_insert_of_not_mem hs] at hx
  omega

theorem extiende (h : Bien c) (he : reglas D c)
    (hp : p ∈ (red c).Puertos) : D.par p = (red c).par p ∧ D.tipo p = (red c).tipo p := by
  let R (p q : Puerto) (s : Tipo) := arista D p q s ∧ arista (red c) p q s
  have aux : ∃ q s, R p q s := by
    refine recorre h hp R ?_ ?_ ?_ ?_
    · intro r a z _ _ _ _ hr
      obtain ⟨ha,hb⟩ := hr _ he
      obtain ⟨ha',hb'⟩ := hr _ (reglasDe h)
      exact ⟨⟨⟨ha,ha'⟩,inv ha,inv ha'⟩,⟨hb,hb'⟩,inv hb,inv hb'⟩
    · intro F hF
      have hx := he.2.2.1 F hF
      have hy := directo h hF
      exact ⟨⟨hx,hy⟩,inv hx,inv hy⟩
    · have hx := he.2.2.2.1
      have hy := puente h
      exact ⟨⟨hx,hy⟩,inv hx,inv hy⟩
    · exact fun hm u hu hn => ⟨he.2.2.2.2 hm u hu hn,bucle h hm hu hn⟩
  obtain ⟨q,s,ha,hb⟩ := aux
  exact ⟨ha.1.trans hb.1.symm,ha.2.2.1.trans hb.2.2.1.symm⟩

theorem coincide (H : Perfil D m k) (h : Bien (modeloC D m k z w))
    (ha : anclado D (D.fam k) k z) (hb : m = false → anclado D (D.fam (1-k)) (1-k) w)
    (hx : arista D (modeloC D m k z w).x (modeloC D m k z w).y .campo)
    (hy : m = true → ∀ u < 3, u ≠ (modeloC D m k z w).extremo →
      arista D (.nudo (1-k) u) (.nudo (1-k) (otro (modeloC D m k z w).extremo u)) .campo) :
    D = red (modeloC D m k z w) := by
  let c := modeloC D m k z w
  have he : reglas D c := by
    refine ⟨ha,hb,?_,hx,hy⟩
    intro F hF
    obtain ⟨hf,hn,ho⟩ := mem_filter.mp (show F ∈ comunes D m k from hF)
    exact (directaReal H Nat.zero_lt_two hf hn ho).2.2
  have hd : D.dirs = (red c).dirs := by
    funext j
    by_cases hj : j < 2
    · rw [dosSitios H ha hb hj]
      simp [red,hj,c]
    rw [v_dirs H.hf.valida (i:=j) (by rw [H.hf.sitios];omega)]
    simp [red,hj]
  have hp : D.puertos = (red c).puertos := by
    funext r
    by_cases hr : r < 2
    · simp [red,hr,H.hu r hr]
    simp [red,hr,(v_norm H.hf.valida (κ:=r) (by rw [H.hm];omega)).1]
  have eq (p) : D.par p = (red c).par p ∧ D.tipo p = (red c).tipo p := by
    by_cases hm : p ∈ (red c).Puertos
    · exact extiende h he hm
    have hn : p ∉ D.Puertos := by
      intro hh
      apply hm
      cases p with
      | marca => simp [marca_mem,H.hf.marca] at hh
      | sitio j F =>
        rw [sitio_mem,hd,H.hf.sitios] at hh
        exact (sitio_mem ..).mpr hh
      | nudo r u =>
        rw [nudo_mem,hp,H.hm] at hh
        exact (nudo_mem ..).mpr hh
    obtain ⟨h₀,h₁⟩ := v_fuera H.hf.valida hn
    obtain ⟨h₂,h₃⟩ := v_fuera (valida h) hm
    exact ⟨h₀.trans h₂.symm,h₁.trans h₃.symm⟩
  refine Diagrama.ext H.hf.sitios hd H.hm ?_ hp H.hf.marca
    (funext fun p => (eq p).1) (funext fun p => (eq p).2)
  funext r
  by_cases hr : r < 2
  · rcases dosIndices h hr with e|e
    · subst r; simp [red,H.hi,c,modeloC]
    · subst r
      simp only [red,if_pos hr,if_neg h.ne]
      rfl
  simp [red,hr,(v_norm H.hf.valida (κ:=r) (by rw [H.hm];omega)).2]

theorem recupera (hd : D ∈ grupo (claseDos m)) :
    ∃ c, c.m = m ∧ Bien c ∧ D = red c := by
  obtain ⟨k,H⟩ := perfiles hd
  obtain ⟨z,hz,ha⟩ := anclas H H.hi H.ha
  obtain ⟨t,ht,hp⟩ := esPuente H hz ha
  have hr : 1-k < 2 := by omega
  cases m with
  | false =>
    obtain ⟨w,hw,hb⟩ := anclas H hr (show (identidades D (1-k)).card = 2 from H.hb)
    have hh := bienReal H hz ha (fun _ => hb) (fun _ => hw) (by simp)
    refine ⟨_,rfl,hh,coincide H hh ha (fun _ => hb) ?_ (by simp)⟩
    have hq := (lleva H hr hw hb _ ht).mp hp.2.2.2
    subst t
    exact hp
  | true =>
    have hh := bienReal (w:=(t,0)) H hz ha (by simp) (by simp) (fun _ => ⟨ht,rfl⟩)
    exact ⟨_,rfl,hh,coincide H hh ha (by simp) hp (fun _ _ hu hn => gira H hz ha ht hp hu hn)⟩

theorem recuperaS (h : Bien c) : comunes (red c) c.m c.k = c.S := by
  have h₁ : (red c).fam c.k = c.a := by simp [red,h.hk]
  have h₂ : (red c).fam (1-c.k) = c.b := by
    change (red c).fam c.segundo = c.b
    simp [red,h.hr,h.ne]
  have h₃ : (red c).dirs 0 = c.P := rfl
  ext F
  rw [comunes,mem_filter,h₁,h₂,h₃,enP]
  constructor
  · rintro ⟨hf,ha,hb⟩
    exact (hf.resolve_left ha).resolve_left hb
  · intro hf
    exact ⟨.inr (.inr hf),fun e => h.ha (e ▸ hf),fun e => (h.f e.1).2.2.2.1 (e.2 ▸ hf)⟩

theorem inyectiva {d : Codigo} (h : Bien c) (g : Bien d) (hm : c.m = d.m)
    (he : red c = red d) : c = d := by
  have hk : c.k = d.k := by
    cases hw : c.m with
    | false => exact (h.f hw).1.trans (g.f (hm.symm.trans hw)).1.symm
    | true =>
      rcases dosIndices g h.hk with hh|hh
      · exact hh
      have hn := (porNudo h).1
      rw [he,hh,(porNudo g).2,if_pos (hm.symm.trans hw)] at hn
      contradiction
  have hr : c.segundo = d.segundo := by rw [Codigo.segundo,Codigo.segundo,hk]
  have ha : c.a = d.a := by
    have e : (red c).fam c.k = (red d).fam d.k := by rw [he,hk]
    simpa [red,h.hk,g.hk] using e
  have hb : c.b = d.b := by
    have e : (red c).fam c.segundo = (red d).fam d.segundo := by rw [he,hr]
    simpa [red,h.hr,g.hr,h.ne,g.ne] using e
  have hz : c.z = d.z := by
    have h₁ := (primera h).1.1
    have h₂ := (primera h).2.1
    rw [he,ha,(primera g).1.1] at h₁
    rw [he,ha,(primera g).2.1] at h₂
    exact Prod.ext (Puerto.nudo.inj h₁.symm).2 (Puerto.nudo.inj h₂.symm).2
  have hw : c.w = d.w := by
    cases hc : c.m with
    | false =>
      have h₁ := (segunda h hc).1.1
      have h₂ := (segunda h hc).2.1
      rw [he,hb,(segunda g (hm.symm.trans hc)).1.1] at h₁
      rw [he,hb,(segunda g (hm.symm.trans hc)).2.1] at h₂
      exact Prod.ext (Puerto.nudo.inj h₁.symm).2 (Puerto.nudo.inj h₂.symm).2
    | true =>
      have hx : c.x = d.x := by rw [Codigo.x,Codigo.x,hk,hz]
      have hy := (puente h).1
      rw [he,hx,(puente g).1] at hy
      have ht := (Puerto.nudo.inj hy.symm).2
      have hd := hm.symm.trans hc
      exact Prod.ext (by simpa [Codigo.extremo,hc,hd] using ht)
        ((h.g hc).2.1.trans (g.g hd).2.1.symm)
  have hs : c.S = d.S := by rw [← recuperaS h,← recuperaS g,he,hm,hk]
  cases c
  cases d
  simp only at hm hk ha hb hz hw hs
  simp [hm,hk,ha,hb,hz,hw,hs]

abbrev Familia := Fam × Fam × Finset Fam
abbrev Posicion := ℕ × Par × Par

def permitida (m : Bool) (a b : Fam) (S : Finset Fam) :=
  a ∉ S ∧ if m then (S.card = 2 ∨ S.card = 3)
    else (a ≠ b ∧ b ∉ S ∧ (S.card = 1 ∨ S.card = 2))

def familiasDos (m : Bool) : Finset Familia :=
  univ.filter fun e => permitida m e.1 e.2.1 e.2.2

def posicionesDos (m : Bool) : Finset Posicion :=
  (if m then range 2 else {0}) ×ˢ pares 3 ×ˢ (if m then range 3 ×ˢ {0} else pares 3)

def cod (m : Bool) (x : Familia × Posicion) : Codigo :=
  ⟨m,x.2.1,x.1.1,x.1.2.1,x.2.2.1,x.2.2.2,x.1.2.2⟩

def datosDos (m : Bool) := familiasDos m ×ˢ posicionesDos m

theorem enDatosDos (m : Bool) (x : Familia × Posicion) :
    x ∈ datosDos m ↔ Bien (cod m x) := by
  rcases x with ⟨⟨a,b,S⟩,k,z,w⟩
  cases m with
  | false =>
    simp only [datosDos,familiasDos,permitida,posicionesDos,mem_product,mem_filter,
      mem_univ,true_and,mem_singleton,mem_range,Bool.false_eq_true,if_false,if_true]
    constructor
    · rintro ⟨⟨ha,hn,hb,hs⟩,hk,hz,hw⟩
      refine ⟨?_,hz,ha,fun _ => ⟨hk,hw,hn,hb,hs⟩,by simp [cod]⟩
      change k < 2
      omega
    intro h
    obtain ⟨hk,hw,hn,hb,hs⟩ := h.f rfl
    exact ⟨⟨h.ha,hn,hb,hs⟩,hk,h.hz,hw⟩
  | true =>
    simp only [datosDos,familiasDos,permitida,posicionesDos,mem_product,mem_filter,
      mem_univ,true_and,mem_singleton,mem_range,Bool.false_eq_true,if_false,if_true]
    constructor
    · rintro ⟨⟨ha,hs⟩,hk,hz,hw,hw'⟩
      exact ⟨hk,hz,ha,by simp [cod],fun _ => ⟨hw,hw',hs⟩⟩
    intro h
    obtain ⟨hw,hw',hs⟩ := h.g rfl
    exact ⟨⟨h.ha,hs⟩,h.hk,h.hz,hw,hw'⟩

theorem biyeccion (m : Bool) :
    Set.BijOn (fun x => red (cod m x)) (↑(datosDos m)) (↑(grupo (claseDos m))) := by
  refine ⟨fun x h => perteneceC ((enDatosDos m x).mp h),?_,?_⟩
  · intro x hx y hy he
    have hh := inyectiva ((enDatosDos m x).mp hx) ((enDatosDos m y).mp hy) rfl he
    rcases x with ⟨⟨a,b,S⟩,k,z,w⟩
    rcases y with ⟨⟨a',b',T⟩,j,v,u⟩
    simp [cod] at hh
    rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl
  intro D hd
  obtain ⟨c,hm,h,he⟩ := recupera hd
  subst m
  exact ⟨((c.a,c.b,c.S),c.k,c.z,c.w),(enDatosDos ..).mpr h,he.symm⟩

def esPuenteP (c : Codigo) (p : Puerto) := p = c.x ∨ p = c.y

def lecturaP (c : Codigo) (p : Puerto) : ℂ :=
  (if p ∈ directas c.S then -1 else 1) *
    (if esPuenteP c p then nucleo c.a c.b else 1) *
    (if (red c).tipo p = .campo ∧ ¬esPuenteP c p then nucleo c.b c.b else 1)

theorem noPuente (h : Bien c) (ht : (red c).tipo p = .identidad) : ¬esPuenteP c p := by
  rintro (rfl|rfl)
  · rw [(puente h).2.2.1] at ht; contradiction
  rw [(puente h).2.2.2] at ht; contradiction

theorem pesoAncla (h : Bien c) (ha : anclado (red c) a r z) :
    arco (red c) (.sitio 0 a) = lecturaP c (.sitio 0 a) ∧
    arco (red c) (.nudo r z.1) = lecturaP c (.nudo r z.1) ∧
    arco (red c) (.sitio 1 a) = lecturaP c (.sitio 1 a) ∧
    arco (red c) (.nudo r z.2) = lecturaP c (.nudo r z.2) := by
  have hn : a ∉ c.S := by
    intro hf
    have he := (directo h hf).1
    rw [ha.1.1] at he
    contradiction
  refine ⟨?_,?_,?_,?_⟩
  · simp [arco,signo,lecturaP,noPuente h ha.1.2.2.1,ha.1.1,ha.1.2.2.1,Puerto.esNudo,directas,hn]
  · simp [arco,signo,lecturaP,noPuente h ha.1.2.2.2,ha.1.2.1,ha.1.2.2.2,Puerto.esNudo,directas]
  · simp [arco,signo,lecturaP,noPuente h ha.2.2.2.1,ha.2.1,ha.2.2.2.1,Puerto.esNudo,directas]
  · simp [arco,signo,lecturaP,noPuente h ha.2.2.2.2,ha.2.2.1,ha.2.2.2.2,Puerto.esNudo,directas]

theorem porArco (h : Bien c) (hp : p ∈ (red c).primeros) :
    arco (red c) p = lecturaP c p := by
  let R (p _q : Puerto) (_ : Tipo) := p ∈ (red c).primeros → arco (red c) p = lecturaP c p
  have aux : ∃ q s, R p q s := by
    refine recorre h (mem_filter.mp hp).1 R ?_ ?_ ?_ ?_
    · intro r a z _ _ _ _ hr
      obtain ⟨h₁,h₂,h₃,h₄⟩ := pesoAncla h (hr _ (reglasDe h))
      exact ⟨⟨fun _ => h₁,fun _ => h₂⟩,fun _ => h₃,fun _ => h₄⟩
    · intro F hF
      have he := directo h hF
      constructor
      · intro _
        have hd : Puerto.sitio 0 F ∈ directas c.S := mem_image_of_mem _ hF
        simp [arco,signo,lecturaP,he.1,he.2.2.1,Puerto.esNudo,hd,noPuente h he.2.2.1]
      · intro hu
        have ho := (mem_filter.mp hu).2
        rw [he.2.1] at ho
        exact (not_lt.mpr (antes F F).le ho).elim
    · have he := puente h
      have ha : (red c).famP c.x = c.a := by simp [Diagrama.famP,Codigo.x,red,h.hk]
      have hb : (red c).famP c.y = c.b := by simp [Diagrama.famP,Codigo.y,red,h.hr,h.ne]
      have hx : c.x ∉ directas c.S := by simp [directas,Codigo.x]
      have hy : c.y ∉ directas c.S := by simp [directas,Codigo.y]
      have hx' : c.x.esNudo = true := rfl
      have hy' : c.y.esNudo = true := rfl
      constructor
      · intro _
        simp [arco,signo,lecturaP,esPuenteP,ha,hb,hx,hx',hy',he.1,he.2.2.1,nucleo]
      · intro _
        simp [arco,signo,lecturaP,esPuenteP,ha,hb,hy,hx',hy',he.2.1,he.2.2.2,nucleo]
        exact simetria _ _
    · intro hm u hu hn _
      have he := bucle h hm hu hn
      have hb (v) : (red c).famP (.nudo c.segundo v) = c.b := by simp [Diagrama.famP,red,h.hr,h.ne]
      have ht : ¬ esPuenteP c (.nudo c.segundo u) := by simp [esPuenteP,Codigo.x,Codigo.y,h.ne,hn]
      simp [arco,signo,lecturaP,he.1,he.2.2.1,Puerto.esNudo,hb,ht,directas,nucleo]
  obtain ⟨_,_,ha⟩ := aux
  exact ha hp

theorem cuentaPuente (h : Bien c) :
    ((red c).primeros.filter (esPuenteP c)).card = 1 := by
  have he := puente h
  have hn : c.x.orden ≠ c.y.orden := fun e => h.ne (Puerto.nudo.inj (orden_inj e).symm).1
  have hx : c.x ∈ (red c).Puertos := nudoMem c h.hk (bajos h.hz (.inl rfl)).1
  have hy : c.y ∈ (red c).Puertos := nudoMem c h.hr h.ht
  apply card_eq_one.mpr
  rcases Nat.lt_or_gt_of_ne hn with ho|ho
  · refine ⟨c.x,?_⟩
    ext p
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hp,rfl|rfl⟩
      · rfl
      have hh := (mem_filter.mp hp).2
      rw [he.2.1] at hh
      omega
    rintro rfl
    exact ⟨mem_filter.mpr ⟨hx,by rw [he.1]; exact ho⟩,.inl rfl⟩
  refine ⟨c.y,?_⟩
  ext p
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hp,rfl|rfl⟩
    · have hh := (mem_filter.mp hp).2
      rw [he.1] at hh
      omega
    rfl
  rintro rfl
  exact ⟨mem_filter.mpr ⟨hy,by rw [he.2.1]; exact ho⟩,.inr rfl⟩

def valorDos (m : Bool) (f : Familia) : ℂ :=
  (-1)^f.2.2.card * nucleo f.1 f.2.1 * (if m then nucleo f.2.1 f.2.1 else 1)

theorem peso (h : Bien c) : contraccion (red c) = valorDos c.m (c.a,c.b,c.S) := by
  let D := red c
  let P := D.primeros.filter (esPuenteP c)
  have hs : P ⊆ Libre.campos D := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,?_⟩
    rcases he with rfl|rfl
    · exact (puente h).2.2.1
    · exact (puente h).2.2.2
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
  have hb : D.primeros.filter (fun p => D.tipo p = .campo ∧ ¬esPuenteP c p) =
      Libre.campos D \ P := by
    ext p
    simp only [P,Libre.campos,mem_filter,mem_sdiff]
    tauto
  rw [contraccion,prod_congr rfl (fun _ hp => porArco h hp)]
  simp only [lecturaP,prod_mul_distrib]
  rw [← prod_filter,← prod_filter,← prod_filter,hd,hb,prod_const,prod_const,prod_const,
    card_sdiff hs,hc,Libre.numCampos,dosCampos h,cuentaPuente h]
  cases hm : c.m <;> simp [valorDos,hm]

theorem multiplicidad (m : Bool) : (posicionesDos m).card = 36 := by
  cases m <;> simp [posicionesDos,card_product,ReinasEtiquetas.Siete.seis]

theorem modelo (m : Bool) :
    ReinasEtiquetas.Siete.importe (claseDos m) = ∑ e ∈ familiasDos m, valorDos m e := by
  have he : (∑ x ∈ datosDos m, valorDos m x.1) =
      ∑ D ∈ grupo (claseDos m), contraccion D := by
    refine sum_bij (fun x _ => red (cod m x)) (fun _ h => (biyeccion m).1 h)
      (fun _ h _ g => (biyeccion m).2.1 h g) (fun _ h => by
        obtain ⟨d,hd,he⟩ := (biyeccion m).2.2 h
        exact ⟨d,hd,he⟩) ?_
    exact fun x h => (peso ((enDatosDos m x).mp h)).symm
  have hf : ReinasEtiquetas.Siete.factor (claseDos m) = 1/36 := by cases m <;> rfl
  rw [ReinasEtiquetas.Siete.interior,hf,← he,datosDos,sum_product,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  change 1/36 * (∑ _ ∈ posicionesDos m, valorDos m f) = _
  rw [sum_const,nsmul_eq_mul,multiplicidad]
  push_cast
  ring

def porPar (m : Bool) (a b : Fam) :=
  ∑ S, if permitida m a b S then valorDos m (a,b,S) else 0

theorem cuentaT (T : Finset Fam) (n : ℕ) (w : ℂ) :
    (∑ S ∈ T.powersetCard n, (-1)^S.card * w) =
      (T.card.choose n : ℂ) * ((-1)^n * w) := by
  rw [sum_congr rfl (show ∀ S ∈ T.powersetCard n, (-1)^S.card * w = (-1)^n * w from
    fun _ h => by rw [(mem_powersetCard.mp h).2]),sum_const,nsmul_eq_mul,card_powersetCard]

theorem cuentaFijos (a b : Fam) : porPar false a b = if a = b then 0 else -nucleo a b := by
  by_cases hn : a = b
  · simp [porPar,permitida,hn]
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
  simp only [porPar,valorDos,Bool.false_eq_true,if_false,mul_one]
  rw [← sum_filter,he,sum_union (T.pairwise_disjoint_powersetCard (by decide : 1 ≠ 2)),
    cuentaT,cuentaT,hc,if_neg hn,show Nat.choose 2 1 = 2 by decide,show Nat.choose 2 2 = 1 by decide]
  push_cast
  ring

theorem cuentaMixto (a b : Fam) : porPar true a b = 2 * nucleo a b * nucleo b b := by
  let T := (univ : Finset Fam).erase a
  have he : univ.filter (permitida true a b) = T.powersetCard 2 ∪ T.powersetCard 3 := by
    ext S
    have hs : S ⊆ T ↔ a ∉ S := by
      constructor
      · exact fun h ha => (mem_erase.mp (h ha)).1 rfl
      · exact fun ha _ hf => mem_erase.mpr ⟨fun e => ha (e ▸ hf),mem_univ _⟩
    simp [permitida,hs]
    tauto
  have hc : T.card = 3 := ReinasNudos.Puentes.tres a
  simp only [porPar,valorDos,if_true,mul_assoc]
  rw [← sum_filter,he,sum_union (T.pairwise_disjoint_powersetCard (by decide : 2 ≠ 3)),
    cuentaT,cuentaT,hc,show Nat.choose 3 2 = 3 by decide,show Nat.choose 3 3 = 1 by decide]
  push_cast
  ring

theorem familia (m : Bool) :
    (∑ e ∈ familiasDos m, valorDos m e) = ∑ a, ∑ b, porPar m a b := by
  simp only [familiasDos,sum_filter,Fintype.sum_prod_type,porPar]

theorem fijos : ReinasEtiquetas.Siete.importe .fijos = 1/2 := by
  change ReinasEtiquetas.Siete.importe (claseDos false) = _
  rw [modelo,familia]
  simp only [cuentaFijos,sumaFam]
  simp [nucleo,par,natural,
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
    show Fam.A ≠ Fam.D by decide,
    show true ≠ false by decide,show false ≠ true by decide]
  norm_num

theorem mixto : ReinasEtiquetas.Siete.importe .mixto = 3/2 := by
  change ReinasEtiquetas.Siete.importe (claseDos true) = _
  rw [modelo,familia]
  simp only [cuentaMixto,sumaFam]
  simp [nucleo,par,natural,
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
    show Fam.A ≠ Fam.D by decide,
    show true ≠ false by decide,show false ≠ true by decide]
  norm_num

end Cubicos

theorem resto : ReinasNudos.Cinco.resto = -(3/4) := by
  rw [quedanDos,Cubicos.fijos,Cubicos.mixto]
  norm_num

end
end ReinasTransferencias.Clases
