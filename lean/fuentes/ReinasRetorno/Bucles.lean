import ReinasTerna.Vuelta

/-! En el vacío de coste uno quedan tres maneras de cerrar el cuártico
y nueve maneras de tender un puente entre dos cúbicos con retorno. -/
namespace ReinasRetorno.Bucles
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasNexos ReinasEmpareja ReinasRamas ReinasTerna
open ReinasNexos.Paralelas (factor)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 2200

variable {D : Diagrama} {T : Tablero}

/-- El menor de cada par orienta el enlace. Los demás puertos forman su imagen disjunta. -/
theorem tam (hf : Vuelta.Forma D) :
    (∑ k ∈ range D.m, D.puertos k) = 2 * D.k := by
  let S := (range D.m).sigma fun k => range (D.puertos k)
  let f : (Σ _ : ℕ, ℕ) → Puerto := fun x => .nudo x.1 x.2
  have hi : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    obtain ⟨rfl,rfl⟩ := Puerto.nudo.inj he
    rfl
  have hP : S.image f = D.Puertos := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨i,t⟩,h,rfl⟩ := mem_image.mp hp
      exact (nudo_mem D i t).mpr (by simpa [S] using h)
    · intro hp
      obtain ⟨i,t,rfl,_⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hp
      exact mem_image.mpr ⟨⟨i,t⟩,by simpa [S] using (nudo_mem D i t).mp hp,rfl⟩
  have hs : (∑ k ∈ range D.m, D.puertos k) = D.Puertos.card := by
    rw [← hP,card_image_of_injective _ hi]
    simp [S,card_sigma]
  rw [hs]
  apply le_antisymm
  · have h := fn_campo hf.valida
    rw [filter_true_of_mem (fun _ hp => Vuelta.campo hf hp)] at h
    exact h
  have hd : Disjoint (enlaces D) ((enlaces D).image D.par) := by
    rw [disjoint_left]
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have hh := (mem_filter.mp hp).2.2
    rw [(v_par hf.valida (mem_filter.mp hq).1).2.1] at hh
    exact (not_lt.mpr hh.le) (mem_filter.mp hq).2.2
  have hin : Set.InjOn D.par (enlaces D) := by
    intro p hp q hq e
    rw [← (v_par hf.valida (mem_filter.mp hp).1).2.1,e,
      (v_par hf.valida (mem_filter.mp hq).1).2.1]
  have hu : enlaces D ∪ (enlaces D).image D.par ⊆ D.Puertos := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (v_par hf.valida (mem_filter.mp hq).1).1
  have hh := card_le_card hu
  rw [card_union_of_disjoint hd,card_image_of_injOn hin,← two_mul] at hh
  exact hh

theorem clases (hf : Vuelta.Forma D) (hc : D.Conexo) :
    (D.m = 1 ∧ D.puertos 0 = 4) ∨
      (D.m = 2 ∧ D.puertos 0 = 3 ∧ D.puertos 1 = 3) := by
  have hj := hf.coste
  rw [Diagrama.coste,Primera.rangoUno (D:=D) (by rw [hf.sinSitios]; decide),
    show D.f = D.m by simp [Diagrama.f,hf.sinSitios],
    show D.xb = 0 by simp [Diagrama.xb,hf.vacio],hf.sinSitios] at hj
  have h := tam hf
  have hb : 3*D.m ≤ 2*D.k := by
    rw [← h]
    simpa [mul_comm] using sum_le_sum (s:=range D.m) (f:=fun _ => (3:ℕ))
      (fun k hk => v_puertos hf.valida (mem_range.mp hk))
  obtain ⟨p,hp⟩ := hc.1
  obtain ⟨k,t,_,hk⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hp
  rcases show D.m = 1 ∨ D.m = 2 by omega with he|he
  · rw [he,range_one,sum_singleton] at h
    exact Or.inl ⟨he,by omega⟩
  rw [he,show 2 = (1:ℕ)+1 from rfl,sum_range_succ,range_one,sum_singleton] at h
  have := v_puertos hf.valida (κ:=0) (by omega)
  have := v_puertos hf.valida (κ:=1) (by omega)
  exact Or.inr ⟨he,by omega,by omega⟩

abbrev I := Fin 3
def x (k : ℕ) (i : I) := Puerto.nudo k i.val
def y (k : ℕ) (i : I) := Puerto.nudo k (if i.val = 0 then 1 else 0)
def z (k : ℕ) (i : I) := Puerto.nudo k (if i.val = 2 then 1 else 2)
def w := Puerto.nudo 0 3

def clip (a b : Puerto) (g : Puerto → Puerto) (p : Puerto) :=
  if p = a then b else if p = b then a else g p

def parUno (i : I) := clip w (x 0 i) (clip (y 0 i) (z 0 i) id)
def parDos (i j : I) := clip (x 0 i) (x 1 j)
  (clip (y 0 i) (z 0 i) (clip (y 1 j) (z 1 j) id))

def uno (F : Fam) (i : I) : Diagrama :=
  ⟨0,fun _ => ∅,1,fun k => if k = 0 then F else .R,
    fun k => if k = 0 then 4 else 0,none,parUno i,
    fun p => if parUno i p = p then .identidad else .campo⟩

def dos (F G : Fam) (i j : I) : Diagrama :=
  ⟨0,fun _ => ∅,2,fun k => if k = 0 then F else if k = 1 then G else .R,
    fun k => if k < 2 then 3 else 0,none,parDos i j,
    fun p => if parDos i j p = p then .identidad else .campo⟩

def punta (i j : I) :=
  if (x 0 i).orden < (x 1 j).orden then x 0 i else x 1 j

variable (F G : Fam) (i j : I)

theorem puertosUno : (uno F i).Puertos = {w,x 0 i,y 0 i,z 0 i} := by
  change (uno .R i).Puertos = _
  fin_cases i <;> decide

theorem puertosDos :
    (dos F G i j).Puertos = {x 0 i,x 1 j,y 0 i,z 0 i,y 1 j,z 1 j} := by
  change (dos .R .R i j).Puertos = _
  fin_cases i <;> fin_cases j <;> decide

theorem paresUno :
    parUno i w = x 0 i ∧ parUno i (x 0 i) = w ∧
    parUno i (y 0 i) = z 0 i ∧ parUno i (z 0 i) = y 0 i ∧
    w ≠ x 0 i ∧ y 0 i ≠ z 0 i ∧ x 0 i ≠ y 0 i ∧ x 0 i ≠ z 0 i := by
  fin_cases i <;> decide

theorem paresDos :
    parDos i j (x 0 i) = x 1 j ∧ parDos i j (x 1 j) = x 0 i ∧
    parDos i j (y 0 i) = z 0 i ∧ parDos i j (z 0 i) = y 0 i ∧
    parDos i j (y 1 j) = z 1 j ∧ parDos i j (z 1 j) = y 1 j ∧
    x 0 i ≠ x 1 j ∧ y 0 i ≠ z 0 i ∧ y 1 j ≠ z 1 j := by
  fin_cases i <;> fin_cases j <;> decide

theorem enlacesUno : enlaces (uno F i) = {x 0 i,y 0 i} := by
  change enlaces (uno .R i) = _
  fin_cases i <;> decide

theorem enlacesDos : enlaces (dos F G i j) = {punta i j,y 0 i,y 1 j} := by
  change enlaces (dos .R .R i j) = _
  fin_cases i <;> fin_cases j <;> decide

theorem validoUno : (uno F i).Valido := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := paresUno i
  refine ⟨fun k h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl,?_,?_,(fun _ h => by cases h),?_,?_,?_⟩
  · intro k h
    have : k = 0 := Nat.lt_one_iff.mp h
    subst k
    exact Nat.le_succ _
  · intro k h
    change 1 ≤ k at h
    simp [uno,show k ≠ 0 by omega]
  · rw [puertosUno]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp [uno,h₁,h₂,h₃,h₄,h₅,h₆,h₅.symm,h₆.symm]
  · rw [puertosUno]
    intro p hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [uno,parUno,clip,hp]
  · rw [puertosUno]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp [uno,h₁,h₂,h₃,h₄,h₅,h₆,h₅.symm,h₆.symm]

theorem validoDos : (dos F G i j).Valido := by
  obtain ⟨a,b,c,d,e,f,g,h,k⟩ := paresDos i j
  refine ⟨fun u hu => (Nat.not_lt_zero _ hu).elim,fun _ _ => rfl,?_,?_,(fun _ h => by cases h),?_,?_,?_⟩
  · intro l hl
    change l < 2 at hl
    simp [dos,hl]
  · intro l hl
    change 2 ≤ l at hl
    simp [dos,show l ≠ 0 by omega,show l ≠ 1 by omega,not_lt.mpr hl]
  · rw [puertosDos]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dos,a,b,c,d,e,f,g,h,k,g.symm,h.symm,k.symm]
  · rw [puertosDos]
    intro p hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [dos,parDos,clip,hp]
  · rw [puertosDos]
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dos,a,b,c,d,e,f,g,h,k,g.symm,h.symm,k.symm]

theorem conexoUno : (uno F i).Conexo := by
  unfold Diagrama.Conexo
  rw [puertosUno]
  refine ⟨⟨w,by simp⟩,?_⟩
  rintro S _ ⟨p,hp,he⟩ q hq
  simp only [mem_insert,mem_singleton] at hp hq
  have hh : Vertice.nudo 0 ∈ S := by rcases hp with rfl|rfl|rfl|rfl <;> exact he
  rcases hq with rfl|rfl|rfl|rfl <;> exact hh

theorem conexoDos : (dos F G i j).Conexo := by
  unfold Diagrama.Conexo
  rw [puertosDos]
  refine ⟨⟨x 0 i,by simp⟩,?_⟩
  rintro S ht ⟨p,hp,he⟩ q hq
  have h₁ := ht (x 0 i) (by simp)
  have h₂ := ht (x 1 j) (by simp)
  simp only [dos,(paresDos i j).1,(paresDos i j).2.1] at h₁ h₂
  simp only [mem_insert,mem_singleton] at hp hq
  have hh : Vertice.nudo 0 ∈ S := by
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact he | exact h₂ he
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hh | exact h₁ hh

theorem dif :
    punta i j ≠ y 0 i ∧ punta i j ≠ y 1 j ∧ y 0 i ≠ y 1 j ∧
    x 1 j ≠ y 1 j ∧ x 1 j ≠ z 1 j ∧ y 1 j ≠ z 1 j := by
  fin_cases i <;> fin_cases j <;> decide

theorem enUno : uno F i ∈ Resta.sinSitio T := by
  refine mem_filter.mpr ⟨((sumasFinitas 1 T).1.choose_spec.1 _).mpr
    ⟨validoUno F i,conexoUno F i,rfl,?_⟩,rfl⟩
  have hk : (uno F i).k = 2 := by
    change (enlaces _).card = _
    rw [enlacesUno,card_insert_of_not_mem (by simp [(paresUno i).2.2.2.2.2.2.1]),card_singleton]
  rw [Diagrama.coste,hk,Primera.rangoUno (D:=uno F i) (by change (0:ℕ) ≤ 1; decide)]
  norm_num [Diagrama.f,Diagrama.xb,uno]

theorem enDos : dos F G i j ∈ Resta.sinSitio T := by
  refine mem_filter.mpr ⟨((sumasFinitas 1 T).1.choose_spec.1 _).mpr
    ⟨validoDos F G i j,conexoDos F G i j,rfl,?_⟩,rfl⟩
  have hk : (dos F G i j).k = 3 := by
    obtain ⟨h,h',h'',_⟩ := dif i j
    change (enlaces _).card = _
    rw [enlacesDos,card_insert_of_not_mem (by simp [h,h']),
      card_insert_of_not_mem (by simp [h'']),card_singleton]
  rw [Diagrama.coste,hk,Primera.rangoUno (D:=dos F G i j) (by change (0:ℕ) ≤ 1; decide)]
  norm_num [Diagrama.f,Diagrama.xb,dos]

theorem vueltasUno : Vuelta.vueltas (uno F i) = {x 0 i,y 0 i} := by
  rw [Vuelta.vueltas,enlacesUno,filter_true_of_mem]
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact ⟨0,_,3,rfl,(paresUno i).2.1⟩
  rw [mem_singleton] at hp
  subst p
  exact ⟨0,_,_,rfl,(paresUno i).2.2.1⟩

theorem vueltasDos : Vuelta.vueltas (dos F G i j) = {y 0 i,y 1 j} := by
  obtain ⟨h,h',hl,_,hr,_⟩ := paresDos i j
  have hn : ¬ ∃ k t u, punta i j = Puerto.nudo k t ∧
      (dos F G i j).par (punta i j) = .nudo k u := by
    unfold punta
    split <;> simp only [dos,h,h'] <;> simp [x]
  have ha : ∃ k t u, y 0 i = Puerto.nudo k t ∧ (dos F G i j).par (y 0 i) = .nudo k u :=
    ⟨0,_,_,rfl,hl⟩
  have hb : ∃ k t u, y 1 j = Puerto.nudo k t ∧ (dos F G i j).par (y 1 j) = .nudo k u :=
    ⟨1,_,_,rfl,hr⟩
  rw [Vuelta.vueltas,enlacesDos]
  rw [filter_insert,if_neg hn,filter_insert,if_pos ha,filter_singleton,if_pos hb]

theorem misma (hf : Vuelta.Forma D) {E : Diagrama} (he : Vuelta.Forma E)
    (hm : D.m = E.m) (hu : ∀ k < D.m, D.puertos k = E.puertos k)
    (hl : ∀ k < D.m, D.fam k = E.fam k)
    (hp : ∀ p ∈ D.Puertos, D.par p = E.par p) : D = E := by
  have eq : D.Puertos = E.Puertos := by
    ext p
    cases p with
    | sitio a F => simp [sitio_mem,hf.sinSitios,he.sinSitios]
    | marca => simp [marca_mem,hf.vacio,he.vacio]
    | nudo k t =>
      by_cases hk : k < D.m
      · rw [nudo_mem,nudo_mem,hu _ hk,hm]
      · simp [nudo_mem,← hm,hk]
  apply Diagrama.ext
  · rw [hf.sinSitios,he.sinSitios]
  · funext k
    rw [v_dirs hf.valida (by rw [hf.sinSitios]; omega),v_dirs he.valida (by rw [he.sinSitios]; omega)]
  · exact hm
  · funext k
    by_cases h : k < D.m
    · exact hl k h
    rw [(v_norm hf.valida (not_lt.mp h)).2,(v_norm he.valida (by omega : E.m ≤ k)).2]
  · funext k
    by_cases h : k < D.m
    · exact hu k h
    rw [(v_norm hf.valida (not_lt.mp h)).1,(v_norm he.valida (by omega : E.m ≤ k)).1]
  · rw [hf.vacio,he.vacio]
  · funext p
    by_cases h : p ∈ D.Puertos
    · exact hp p h
    rw [(v_fuera hf.valida h).1,(v_fuera he.valida (by rw [← eq]; exact h : p ∉ E.Puertos)).1]
  · funext p
    by_cases h : p ∈ D.Puertos
    · rw [Vuelta.campo hf h,Vuelta.campo he (by rw [← eq]; exact h : p ∈ E.Puertos)]
    rw [(v_fuera hf.valida h).2,(v_fuera he.valida (by rw [← eq]; exact h : p ∉ E.Puertos)).2]

theorem deSuma (h : D ∈ Resta.sinSitio T) : Vuelta.Forma D ∧ D.Conexo := by
  obtain ⟨hd,hq⟩ := mem_filter.mp h
  obtain ⟨hv,hc,hm,hj⟩ := ((sumasFinitas 1 T).1.choose_spec.1 D).mp hd
  exact ⟨⟨hv,hq,hm,by simpa using hj⟩,hc⟩

theorem recuperaUno (T : Tablero) (hf : Vuelta.Forma D) (hm : D.m = 1) (hu : D.puertos 0 = 4) :
    ∃ i, D = uno (D.fam 0) i := by
  have hw : w ∈ D.Puertos := (nudo_mem _ _ _).mpr ⟨by omega,by omega⟩
  obtain ⟨hp,hinv,hn,_⟩ := v_par hf.valida hw
  obtain ⟨k,t,ht,hk⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hp
  have : k = 0 := by omega
  subst k
  rw [ht] at hp hinv hn
  have := ((nudo_mem D 0 t).mp hp).2
  have hne : t ≠ 3 := by intro h; subst t; exact hn rfl
  let u : I := ⟨t,by omega⟩
  have he : D.Puertos = {w,x 0 u,y 0 u,z 0 u} := by
    rw [← puertosUno (D.fam 0) u]
    simp [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,
      Diagrama.puertosMarca,hf.sinSitios,hm,hu,hf.vacio,uno]
  change D.par (x 0 u) = w at hinv
  change D.par w = x 0 u at ht
  obtain ⟨a,b,c,d,_,_,hxy,_⟩ := paresUno u
  obtain ⟨hy,hy',hny,_⟩ := v_par hf.valida (show y 0 u ∈ D.Puertos by rw [he];simp)
  have hyz : D.par (y 0 u) = z 0 u := by
    rw [he] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with e|e|e|e
    · rw [e,ht] at hy'
      contradiction
    · rw [e,hinv] at hy'
      have hne : w ≠ y 0 u := by unfold w y; split <;> decide
      contradiction
    · contradiction
    · exact e
  rw [hyz] at hy'
  refine ⟨u,misma hf (deSuma (enUno (T:=T) (D.fam 0) u)).1 hm ?_ ?_ ?_⟩
  · intro k hk
    have : k = 0 := by omega
    subst k
    exact hu
  · intro k hk
    have : k = 0 := by omega
    subst k
    rfl
  · intro p hp
    rw [he] at hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [uno,ht,hinv,hyz,hy',a,b,c,d]

theorem dosRestantes (a b : I) (h : a ≠ b) : ∃ u : I,
    (a.val = (if u.val = 0 then 1 else 0) ∧ b.val = (if u.val = 2 then 1 else 2)) ∨
    (b.val = (if u.val = 0 then 1 else 0) ∧ a.val = (if u.val = 2 then 1 else 2)) := by
  revert h
  fin_cases a <;> fin_cases b <;> decide

theorem tresPuntas (k : ℕ) (a b : I) : x k a = x k b ∨ x k a = y k b ∨ x k a = z k b := by
  simp only [x,y,z,Puerto.nudo.injEq,true_and]
  split_ifs <;> omega

theorem distintos (k : ℕ) (a : I) : x k a ≠ y k a ∧ x k a ≠ z k a := by
  simp only [x,y,z,ne_eq,Puerto.nudo.injEq,true_and]
  split_ifs <;> omega

/-- Una vuelta ocupa dos puertos del primer nudo. El tercero determina
el puente y los dos puertos que quedan en el otro nudo. -/
theorem tercio (hf : Vuelta.Forma D) (hm : D.m = 2) (hu : ∀ k < 2, D.puertos k = 3)
    {k l : ℕ} (hk : k < 2) (hl : l < 2) (hne : k ≠ l) (a : I)
    (ha : D.par (y k a) = z k a) :
    ∃ b : I, D.par (x k a) = x l b ∧ D.par (y l b) = z l b := by
  have hh (m : ℕ) (hm' : m < 2) (u : I) : x m u ∈ D.Puertos ∧ y m u ∈ D.Puertos := by
    simp only [x,y,nudo_mem,hm,hm',hu m hm',true_and]
    exact ⟨u.isLt,by split <;> decide⟩
  have todos (p) (h : p ∈ D.Puertos) : ∃ t : I, p = x k t ∨ p = x l t := by
    obtain ⟨m,t,rfl,h₀⟩ := Cadenas.deNudo hf.sinSitios hf.vacio h
    have ht := ((nudo_mem D m t).mp h).2
    rw [hu m (by omega)] at ht
    refine ⟨⟨t,ht⟩,?_⟩
    rcases show m = k ∨ m = l by omega with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hy := (v_par hf.valida (hh k hk a).2).2.1
  rw [ha] at hy
  obtain ⟨hp,hinv,hn,_⟩ := v_par hf.valida (hh k hk a).1
  obtain ⟨b,hb⟩ := todos _ hp
  have he : D.par (x k a) = x l b := by
    rcases hb with h|h
    · rcases tresPuntas k b a with e|e|e
      · exact (hn (h.trans e)).elim
      · rw [h,e,ha] at hinv
        exact ((distintos k a).2 hinv.symm).elim
      · rw [h,e,hy] at hinv
        exact ((distintos k a).1 hinv.symm).elim
    · exact h
  rw [he] at hinv
  refine ⟨b,he,?_⟩
  obtain ⟨hq,hq',hn',_⟩ := v_par hf.valida (hh l hl b).2
  obtain ⟨u,hu'⟩ := todos _ hq
  rcases hu' with hu'|hu'
  · rcases tresPuntas k u a with e|e|e
    · rw [hu',e,he] at hq'
      exact ((distintos l b).1 hq').elim
    · rw [hu',e,ha] at hq'
      exact (hne (Puerto.nudo.inj hq').1).elim
    · rw [hu',e,hy] at hq'
      exact (hne (Puerto.nudo.inj hq').1).elim
  · rcases tresPuntas l u b with e|e|e
    · rw [hu',e,hinv] at hq'
      exact (hne (Puerto.nudo.inj hq').1).elim
    · exact (hn' (hu'.trans e)).elim
    exact hu'.trans e

theorem puente (hf : Vuelta.Forma D) (hm : D.m = 2) (hu : ∀ k < 2, D.puertos k = 3)
    (hv : (Vuelta.vueltas D).Nonempty) :
    ∃ i j : I, D.par (x 0 i) = x 1 j ∧ D.par (y 0 i) = z 0 i ∧ D.par (y 1 j) = z 1 j := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨hp,k,t,u,rfl,he⟩ := mem_filter.mp hv
  have h := (mem_filter.mp hp).1
  obtain ⟨hq,hinv,hne,_⟩ := v_par hf.valida h
  rw [he] at hq hinv hne
  obtain ⟨hk,ht⟩ := (nudo_mem D k t).mp h
  have hx := ((nudo_mem D k u).mp hq).2
  rw [hu k (by omega)] at ht hx
  obtain ⟨a,ha⟩ := dosRestantes ⟨t,ht⟩ ⟨u,hx⟩
    (fun h => hne (congrArg (Puerto.nudo k) (congrArg Fin.val h.symm)))
  have hy : D.par (y k a) = z k a := by
    rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · unfold y z
      rw [← h₁,← h₂]
      exact he
    · unfold y z
      rw [← h₁,← h₂]
      exact hinv
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · obtain ⟨b,hb,hb'⟩ := tercio hf hm hu (l:=1) (by decide) (by decide) (by decide) a hy
    exact ⟨a,b,hb,hy,hb'⟩
  · obtain ⟨b,hb,hb'⟩ := tercio hf hm hu (l:=0) (by decide) (by decide) (by decide) a hy
    have h₁ : x 1 a ∈ D.Puertos := (nudo_mem D 1 a.val).mpr ⟨by omega,by rw [hu 1 (by decide)];exact a.isLt⟩
    have h₂ := (v_par hf.valida h₁).2.1
    rw [hb] at h₂
    exact ⟨b,a,h₂,hb',hy⟩

theorem recuperaDos (T : Tablero) (hf : Vuelta.Forma D) (hm : D.m = 2)
    (h₀ : D.puertos 0 = 3) (h₁ : D.puertos 1 = 3) (hv : (Vuelta.vueltas D).Nonempty) :
    ∃ i j, D = dos (D.fam 0) (D.fam 1) i j := by
  have hu (k : ℕ) (hk : k < 2) : D.puertos k = 3 := by
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;> assumption
  obtain ⟨a,b,hx,hy,hz⟩ := puente hf hm hu hv
  have he : D.Puertos = {x 0 a,x 1 b,y 0 a,z 0 a,y 1 b,z 1 b} := by
    rw [← puertosDos (D.fam 0) (D.fam 1) a b]
    ext p
    cases p with
    | sitio => simp [sitio_mem,hf.sinSitios,dos]
    | marca => simp [marca_mem,hf.vacio,dos]
    | nudo k t =>
      by_cases hk : k < 2
      · simp [nudo_mem,hm,hk,hu k hk,dos]
      · simp [nudo_mem,hm,hk,dos]
  have hx' := (v_par hf.valida (show x 0 a ∈ D.Puertos by rw [he];simp)).2.1
  have hy' := (v_par hf.valida (show y 0 a ∈ D.Puertos by rw [he];simp)).2.1
  have hz' := (v_par hf.valida (show y 1 b ∈ D.Puertos by rw [he];simp)).2.1
  rw [hx] at hx'
  rw [hy] at hy'
  rw [hz] at hz'
  refine ⟨a,b,misma hf (deSuma (enDos (T:=T) (D.fam 0) (D.fam 1) a b)).1 hm ?_ ?_ ?_⟩
  · intro k hk
    rw [hm] at hk
    simp [dos,hk,hu k hk]
  · intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;> rfl
  · intro p hp
    rw [he] at hp
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,_⟩ := paresDos a b
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [dos,hx,hy,hz,hx',hy',hz',a₁,a₂,a₃,a₄,a₅,a₆]

abbrev A₁ := Fam × I
abbrev A₂ := Fam × Fam × I × I

def cuartico (a : A₁) := uno a.1 a.2
def cubicos (a : A₂) := dos a.1 a.2.1 a.2.2.1 a.2.2.2

theorem unoInj : Function.Injective cuartico := by
  rintro ⟨F,i⟩ ⟨G,j⟩ e
  change uno F i = uno G j at e
  have hf : F = G := congrArg (fun d : Diagrama => d.fam 0) e
  have hx : x 0 i = x 0 j := (paresUno i).1.symm.trans
    ((congrArg (fun d : Diagrama => d.par w) e).trans (paresUno j).1)
  exact Prod.ext hf (Fin.ext (Puerto.nudo.inj hx).2)

theorem unicoPuente {u v : I} (e : parDos i j (x 0 u) = x 1 v) : i = u ∧ j = v := by
  obtain ⟨a,_,c,d,_⟩ := paresDos i j
  rcases tresPuntas 0 u i with h|h|h
  · rw [h,a] at e
    exact ⟨Fin.ext (Puerto.nudo.inj h.symm).2,Fin.ext (Puerto.nudo.inj e).2⟩
  · rw [h,c] at e
    simp [x,z] at e
  · rw [h,d] at e
    simp [x,y] at e

theorem dosInj : Function.Injective cubicos := by
  rintro ⟨F,G,i,j⟩ ⟨F',G',u,v⟩ e
  change dos F G i j = dos F' G' u v at e
  have hf : F = F' := congrArg (fun d : Diagrama => d.fam 0) e
  have hg : G = G' := congrArg (fun d : Diagrama => d.fam 1) e
  have h := unicoPuente i j (u:=u) (v:=v)
    ((congrArg (fun d : Diagrama => d.par (x 0 u)) e).trans (paresDos u v).1)
  exact Prod.ext hf (Prod.ext hg (Prod.ext h.1 h.2))

/-- La suma admite las dos parametrizaciones inyectivas. Los diagramas sin
retorno permanecen fuera de sus imágenes y contribuyen cero. -/
theorem catalogoCompleto (T : Tablero) (f : Diagrama → ℂ)
    (hz : ∀ E, Vuelta.vueltas E = ∅ → f E = 0) :
    (∑ d ∈ Resta.sinSitio T, f d) = (∑ a : A₁, f (cuartico a)) + ∑ b : A₂, f (cubicos b) := by
  have hd : Disjoint (univ.image cuartico) (univ.image cubicos) := by
    rw [disjoint_left]
    intro d h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,_,he⟩ := mem_image.mp h₂
    have : (2:ℕ) = 1 := congrArg Diagrama.m he
    contradiction
  have hs : univ.image cuartico ∪ univ.image cubicos ⊆ Resta.sinSitio T := by
    intro d h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact enUno _ _
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact enDos _ _ _ _
  rw [← sum_image unoInj.injOn,← sum_image dosInj.injOn,← sum_union hd]
  symm
  refine sum_subset hs ?_
  intro d hd' hn
  refine hz d (not_nonempty_iff_eq_empty.mp ?_)
  intro hv
  obtain ⟨hf,hc⟩ := deSuma hd'
  rcases clases hf hc with ⟨hm,h₀⟩|⟨hm,h₀,h₁⟩
  · obtain ⟨u,he⟩ := recuperaUno T hf hm h₀
    exact hn (mem_union_left _ (mem_image.mpr ⟨(d.fam 0,u),mem_univ _,he.symm⟩))
  · obtain ⟨u,v,he⟩ := recuperaDos T hf hm h₀ h₁ hv
    exact hn (mem_union_right _ (mem_image.mpr ⟨(d.fam 0,d.fam 1,u,v),mem_univ _,he.symm⟩))

def porFamilias (T : Tablero) (A d : Linea → Linea → ℂ) :=
  (-3/2:ℂ)*(∑ F : Fam, ∑ a ∈ T.lineas F, A (F,a) (F,a) * d (F,a) (F,a)) +
    (1/2:ℂ)*(∑ F : Fam, ∑ G : Fam, ∑ a ∈ T.lineas F, ∑ b ∈ T.lineas G,
      d (F,a) (G,b) * (A (F,a) (F,a) * d (G,b) (G,b) + A (G,b) (G,b) * d (F,a) (F,a)))

theorem factorUno (T : Tablero) : factor T (uno F i) = -1/4 := by
  have he : (∏ κ : Fin (uno F i).m, pesoNudo ((uno F i).puertos κ)) = pesoNudo 4 :=
    Fintype.prod_unique (fun κ : Fin 1 => pesoNudo ((uno F i).puertos κ))
  rw [factor,he]
  norm_num [uno,Diagrama.pesoMarca,pesoNudo,Nat.factorial]

theorem factorDos (T : Tablero) : factor T (dos F G i j) = 1/18 := by
  have he : (∏ κ : Fin (dos F G i j).m, pesoNudo ((dos F G i j).puertos κ)) =
      pesoNudo 3 * pesoNudo 3 :=
    Fin.prod_univ_two (fun κ => pesoNudo ((dos F G i j).puertos κ))
  rw [factor,he]
  norm_num [dos,Diagrama.pesoMarca,pesoNudo,Nat.factorial]

theorem unaLinea (T : Tablero) (f : Linea → ℂ) :
    (∑ lam ∈ Fintype.piFinset (fun k : Fin 1 => T.lineas ((uno F i).fam k)),
      f (F,lam 0)) = ∑ a ∈ T.lineas F, f (F,a) := by
  refine sum_bij (fun lam _ => lam 0) ?_ ?_ ?_ ?_
  · intro lam hm
    exact Fintype.mem_piFinset.mp hm 0
  · intro l _ l' _ e
    funext k
    fin_cases k
    exact e
  · intro a ha
    refine ⟨fun _ => a,Fintype.mem_piFinset.mpr ?_,rfl⟩
    intro k
    fin_cases k
    exact ha
  · exact fun _ _ => rfl

def linea (D : Diagrama) (lam : Fin D.m → ℤ) : Puerto → Linea
  | .nudo k _ => if h : k < D.m then (D.fam k,lam ⟨k,h⟩) else (D.fam k,0)
  | _ => (.R,0)

def pieza (A d : Linea → Linea → ℂ) (D : Diagrama) (lam : Fin D.m → ℤ) (v : Puerto) :=
  let l := linea D lam
  A (l v) (l v) * ∏ t ∈ (enlaces D).erase v, d (l t) (l (D.par t))

def lectura (T : Tablero) (A d : Linea → Linea → ℂ) (D : Diagrama) :=
  ∑ v ∈ Vuelta.vueltas D, ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
    factor T D * pieza A d D lam v

variable (A d : Linea → Linea → ℂ)

theorem unaPieza (lam : Fin 1 → ℤ) :
    (∑ v ∈ Vuelta.vueltas (uno F i), pieza A d (uno F i) lam v) =
      2 * (A (F,lam 0) (F,lam 0) * d (F,lam 0) (F,lam 0)) := by
  obtain ⟨_,a,b,_,_,_,h,_⟩ := paresUno i
  rw [vueltasUno,sum_pair h]
  simp only [pieza]
  rw [enlacesUno]
  simp only [erase_insert (by simp [h] : x 0 i ∉ ({y 0 i} : Finset Puerto)),
    erase_insert_of_ne h,erase_singleton,insert_empty_eq,prod_singleton,
    show (uno F i).par (x 0 i) = w from a,show (uno F i).par (y 0 i) = z 0 i from b]
  rw [two_mul]
  rfl

theorem dosPiezas (hs : ∀ a b, d a b = d b a) (lam : Fin 2 → ℤ) :
    let X := (F,lam 0)
    let Y := (G,lam 1)
    (∑ v ∈ Vuelta.vueltas (dos F G i j), pieza A d (dos F G i j) lam v) =
      d X Y * (A X X * d Y Y + A Y Y * d X X) := by
  intro X Y
  let D := dos F G i j
  let l := linea D lam
  obtain ⟨a,b,c,_,e,_⟩ := paresDos i j
  obtain ⟨h,h',h'',_⟩ := dif i j
  have hp : d (l (punta i j)) (l (D.par (punta i j))) = d X Y := by
    unfold punta
    split
    · rw [show D.par (x 0 i) = x 1 j from a]
      rfl
    · rw [show D.par (x 1 j) = x 0 i from b]
      exact hs Y X
  rw [vueltasDos,sum_pair h'']
  simp only [pieza]
  rw [enlacesDos]
  have he₁ : ({punta i j,y 0 i,y 1 j} : Finset Puerto).erase (y 0 i) =
      {punta i j,y 1 j} := by
    rw [erase_insert_of_ne h,erase_insert (by simp [h''])]
  have he₂ : ({punta i j,y 0 i,y 1 j} : Finset Puerto).erase (y 1 j) =
      {punta i j,y 0 i} := by
    rw [erase_insert_of_ne h',erase_insert_of_ne h'',erase_singleton,insert_empty_eq]
  rw [he₁,he₂,prod_pair h',prod_pair h]
  change A X X * (d (l (punta i j)) (l (D.par (punta i j))) * d Y (l (D.par (y 1 j)))) +
    A Y Y * (d (l (punta i j)) (l (D.par (punta i j))) * d X (l (D.par (y 0 i)))) = _
  rw [hp,show D.par (y 1 j) = z 1 j from e,show D.par (y 0 i) = z 0 i from c]
  change A X X * (d X Y * d Y Y) + A Y Y * (d X Y * d X X) = _
  ring

theorem lecturaUno (T : Tablero) :
    lectura T A d (uno F i) = (-1/2:ℂ) *
      ∑ a ∈ T.lineas F, A (F,a) (F,a) * d (F,a) (F,a) := by
  rw [lectura,sum_comm,← unaLinea F i T (fun X => A X X * d X X),mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [← mul_sum,factorUno,unaPieza]
  ring

theorem lecturaDos (T : Tablero) (hs : ∀ a b, d a b = d b a) :
    lectura T A d (dos F G i j) = (1/18:ℂ) *
      ∑ a ∈ T.lineas F, ∑ b ∈ T.lineas G, d (F,a) (G,b) *
        (A (F,a) (F,a) * d (G,b) (G,b) + A (G,b) (G,b) * d (F,a) (F,a)) := by
  rw [lectura,sum_comm,← Abiertas.dosLineas (F:=F) (G:=G) T (Equiv.refl (Fin 3))
    (fun X Y => d X Y * (A X X * d Y Y + A Y Y * d X X)),mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [← mul_sum,factorDos]
  exact congrArg ((1/18:ℂ)*·) (dosPiezas F G i j A d hs lam)

/-- El cuártico aporta tres veces dos elecciones con factor −1/4.
Los cúbicos aportan nueve puentes con factor 1/18 y dos vueltas por puente. -/
theorem recuento (T : Tablero) (hs : ∀ a b, d a b = d b a) :
    (∑ D ∈ Resta.sinSitio T, lectura T A d D) = porFamilias T A d := by
  rw [catalogoCompleto T _ (by intro E h; simp [lectura,h]),porFamilias]
  congr 1
  · rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun F _ => ?_
    simp only [cuartico,lecturaUno,sum_const,card_univ,I,Fintype.card_fin,nsmul_eq_mul]
    ring
  · rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun G _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [cubicos,lecturaDos F G _ _ A d T hs,sum_const,card_univ,I,Fintype.card_fin,nsmul_eq_mul]
    ring

open ReinasRecorte ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina
variable {n s J p : ℕ} {L R C U : Finset ℕ} {B b K r : ℝ}
    {W : Finset ℕ → ℂ → ℂ}

def vuelta (Y : DatosRama n s J p b B K r U L R C W) (u : Linea) :=
  let H := Cuadrado.H n (catalogo n U) L (viva L Y.x)
  (-(((2*r:ℝ):ℂ)^2) * ∑ j ∈ soporte n L, H u j * H j u)

/-- Las etiquetas de nudo se suman independientemente incluso si sus
familias coinciden. El signo de la cadena está incluido en «vuelta». -/
theorem fisica (Y : DatosRama n s J p b B K r U L R C W) :
    Vuelta.retorno Y = porFamilias (Balance.motor Y).T (fun i _ => vuelta Y i)
      (fun i j => (dTorres (soporte n R) (soporte n C) s i j : ℂ)) := by
  let M := Balance.motor Y
  let a : Linea → Linea → ℂ := fun i _ => vuelta Y i
  let e := fun i j => (dTorres (soporte n R) (soporte n C) s i j : ℂ)
  have hs (i j) : e i j = e j i :=
    congrArg Complex.ofReal (simetriaTorres (separadas n Y.H.separa) s i j)
  refine Eq.trans ?_ (recuento a e M.T hs)
  refine sum_congr rfl fun D hd => ?_
  have hf := (deSuma hd).1
  letI : IsEmpty (Fin D.q) := ⟨fun i => by have := i.isLt; have := hf.sinSitios; omega⟩
  rw [Vuelta.diagrama,lectura]
  refine sum_congr rfl fun v hv => ?_
  rw [Fintype.sum_unique]
  refine sum_congr rfl fun lam _ => congrArg (factor M.T D * ·) ?_
  have hline (t) (ht : t ∈ D.Puertos) :
      D.lineaP M.T default lam 0 t = linea D lam t := by
    obtain ⟨k,u,rfl,_⟩ := Cadenas.deNudo hf.sinSitios hf.vacio ht
    rfl
  have hv' := (mem_filter.mp (mem_filter.mp hv).1).1
  change a (D.lineaP M.T default lam 0 v) (D.lineaP M.T default lam 0 v) *
    (∏ t ∈ (enlaces D).erase v,
      e (D.lineaP M.T default lam 0 t) (D.lineaP M.T default lam 0 (D.par t))) = _
  simp only [pieza]
  rw [hline _ hv']
  refine congrArg (a (linea D lam v) (linea D lam v) * ·) (prod_congr rfl ?_)
  intro t ht
  have hm := (mem_filter.mp (mem_of_mem_erase ht)).1
  rw [hline _ hm,hline _ (v_par hf.valida hm).1]

end
end ReinasRetorno.Bucles
