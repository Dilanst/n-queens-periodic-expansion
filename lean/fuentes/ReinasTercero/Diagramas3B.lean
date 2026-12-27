import ReinasTercero.Diagramas3A

/-! # Los diagramas como armazones, 2: la región y las configuraciones

Los puntos de la región son, uno a uno, las configuraciones del diagrama que cumplen todas las identidades. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama} (K : di_Carta D) {n : ℕ}

/-! ## 1. La red -/

/-- La fila (`false`) y la columna (`true`) del sitio i, como formas. -/
def di_sitio (i : Fin D.q) (b : Bool) : di_V K → ℤ := Sum.elim (if b then K.col i else K.fil i) fun _ => 0

theorem di_sitioVale (i : Fin D.q) (x : di_V K → ℤ) (b : Bool) :
    lleva (di_sitio K i) x b = if b then (K.cas i (di_base K x)).2 else (K.cas i (di_base K x)).1 := by
  unfold lleva di_sitio di_Carta.cas di_base
  rw [Fintype.sum_sum_type]
  cases b <;> simp

/-- La casilla de un sitio está en el tablero. -/
def di_enTablero (n : ℕ) (u : ℤ × ℤ) : Prop := (0 ≤ u.1 ∧ u.1 < n) ∧ 0 ≤ u.2 ∧ u.2 < n

theorem di_enLinea {u : ℤ × ℤ} (h : di_enTablero n u) (F : Fam) : idx F u.1 u.2 ∈ lineasFis n F := by
  unfold di_enTablero at h
  cases F <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega

/-- Las caras de las casillas de los sitios y el rango de las etiquetas libres; sin paridades; los muros y las
mallas, los de las casillas. -/
def di_red (ma : List (Cara Bool)) : Red (di_V K) :=
  ⟨((List.finRange D.q).flatMap fun i => (redCasilla []).caras.map (Cara.trae (di_sitio K i))) ++
      (univ : Finset (di_L D)).toList.flatMap fun l => rangoCaras (di_famL l) (.inr l),[],
    (List.finRange D.q).flatMap fun i => (redCasilla []).muros.map (Cara.trae (di_sitio K i)),
    (List.finRange D.q).flatMap fun i => ma.map (Cara.trae (di_sitio K i))⟩

theorem di_rango {V : Type} [Fintype V] (F : Fam) (v : V) (x : V → ℤ) :
    (∀ C ∈ rangoCaras F v, 0 ≤ C.en n x) ↔ x v ∈ lineasFis n F := by
  have e (a b : ℤ) (k : ℤ) : (⟨Pi.single v k,a,b⟩ : Cara V).en n x = k * x v + a*n + b := by
    simp [Cara.en,afin,Pi.single_apply]
  cases F <;> simp only [rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,e,lineasFis,mem_Ico,mem_Ioo] <;> constructor <;> intro h <;> omega

theorem di_dentro (ma : List (Cara Bool)) (x : di_V K → ℤ) : (di_red K ma).dentro n x ↔
    (∀ i, di_enTablero n (K.cas i (di_base K x))) ∧ ∀ l : di_L D, x (.inr l) ∈ lineasFis n (di_famL l) := by
  have s (i : Fin D.q) : (∀ C ∈ (redCasilla []).caras, 0 ≤ (C.trae (di_sitio K i)).en n x) ↔
      di_enTablero n (K.cas i (di_base K x)) := by
    have h := dentroCasilla [] n (lleva (di_sitio K i) x)
    rw [di_sitioVale,di_sitioVale] at h
    simp only [Bool.false_eq_true,if_false,if_true] at h
    refine Iff.trans ⟨fun a => ⟨fun C hC => ?_,fun π hπ => by cases hπ⟩,fun a C hC => ?_⟩ h
    · rw [Cara.traeEn]; exact a.1 C hC
    · have := a C hC; rwa [Cara.traeEn] at this
  unfold Red.dentro di_red
  simp only [List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,and_true]
  refine and_congr ⟨fun h i => (s i).mp fun C hC => h _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨C,hC,rfl⟩⟩),fun h C hC => ?_⟩
    ⟨fun h l => (di_rango _ _ x).mp fun C hC => h C (List.mem_flatMap.mpr
      ⟨l,mem_toList.mpr (mem_univ l),hC⟩),fun h C hC => ?_⟩
  · obtain ⟨i,-,hC⟩ := List.mem_flatMap.mp hC
    obtain ⟨C',hC',rfl⟩ := List.mem_map.mp hC
    exact (s i).mpr (h i) C' hC'
  · obtain ⟨l,-,hC⟩ := List.mem_flatMap.mp hC
    exact (di_rango _ _ x).mpr (h l) C hC

/-! ## 2. La línea de cada puerto está en el tablero -/

section Linea
variable {K} (hv : D.Valido) {x : di_V K → ℤ} (h1 : ∀ i, di_enTablero n (K.cas i (di_base K x)))
  (h2 : ∀ l : di_L D, x (.inr l) ∈ lineasFis n (di_famL l))
include hv h1 h2

theorem di_nudoDentro (κ : Fin D.m) : co_val (di_nudo K κ) x ∈ lineasFis n (D.fam κ) := by
  by_cases h : di_libre D (.inl κ)
  · have := h2 ⟨.inl κ,h⟩
    rwa [di_nudo,dif_pos h,di_solaVale]
  · obtain ⟨i,t,-,-,-,e⟩ := di_nudoPegado K hv h
    rw [e,di_linVale]
    exact di_enLinea (h1 i) _

theorem di_pieDentro {p : Puerto} (hp : p ∈ D.Puertos) (hm : p ≠ .marca) :
    co_val (di_pie K p) x ∈ lineasFis n (D.famP p) := by
  cases p with
  | sitio i F =>
    have hi := ((sitio_mem D i F).mp hp).1
    rw [di_pieSitio K ⟨i,hi⟩ F,di_linVale]
    exact di_enLinea (h1 ⟨i,hi⟩) _
  | nudo κ t =>
    have hκ := ((nudo_mem D κ t).mp hp).1
    have : di_pie K (.nudo κ t) = di_nudo K ⟨κ,hκ⟩ := dif_pos hκ
    rw [this]
    exact di_nudoDentro hv h1 h2 ⟨κ,hκ⟩
  | marca => exact absurd rfl hm

theorem di_puertoDentro {p : Puerto} (hp : p ∈ D.Puertos) :
    co_val (di_puerto K p) x ∈ lineasFis n (D.famP p) := by
  by_cases hm : p = .marca
  · subst hm
    rw [di_puertoMarca]
    by_cases h : di_libre D (.inr ())
    · have := h2 ⟨.inr (),h⟩
      rwa [di_marca,dif_pos h,di_solaVale]
    · have ht : D.tipo .marca = .identidad := by
        cases e : D.tipo .marca with
        | identidad => rfl
        | campo => exact absurd ⟨(marca_mem D).mp hp,e⟩ h
      obtain ⟨a,-,b,-⟩ := v_par hv hp
      rw [di_marcaFija K ht,← (v_ident hv hp ht).1]
      exact di_pieDentro hv h1 h2 a b
  · have : di_puerto K p = di_pie K p := if_neg hm
    rw [this]
    exact di_pieDentro hv h1 h2 hp hm

end Linea

/-! ## 3. Configuraciones -/

abbrev di_Conf (D : Diagrama) (n : ℕ) := (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ

/-- Un tablero con las masas T/n y un campo cualquiera. -/
def di_tab (T : ∀ n, Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ) (n : ℕ) : Tablero :=
  tableroDe n (lineasFis n) (T n) dd n

/-- Las identidades del diagrama en una configuración. -/
def di_cumple (T : ∀ n, Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ) (c : di_Conf D n) : Prop :=
  ∀ p ∈ D.Puertos, D.tipo p = .identidad →
    D.lineaP (di_tab T dd n) c.1 c.2.1 c.2.2 p = D.lineaP (di_tab T dd n) c.1 c.2.1 c.2.2 (D.par p)

/-- Un entero de 0 a n − 1 como índice. -/
def di_dedo (hn : 0 < n) (a : ℤ) : Fin n := ⟨a.toNat % n,Nat.mod_lt _ hn⟩

theorem di_dedoVale (hn : 0 < n) {a : ℤ} (h : 0 ≤ a ∧ a < n) : ((di_dedo hn a : ℕ) : ℤ) = a := by
  unfold di_dedo
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- La configuración de un punto. -/
def di_conf (hn : 0 < n) (x : di_V K → ℤ) : di_Conf D n :=
  (fun i => (di_dedo hn (K.cas i (di_base K x)).1,di_dedo hn (K.cas i (di_base K x)).2),
    fun κ => co_val (di_nudo K κ) x,co_val (di_marca K) x)

variable {T : ∀ n, Fin n → Fin n → ℝ} {dd : Fam × ℤ → Fam × ℤ → ℝ}

theorem di_confLinea (hn : 0 < n) {x : di_V K → ℤ} (h1 : ∀ i, di_enTablero n (K.cas i (di_base K x)))
    (p : Puerto) : D.lineaP (di_tab T dd n) (di_conf K hn x).1 (di_conf K hn x).2.1 (di_conf K hn x).2.2 p =
      (di_raya K p).en x := by
  cases p with
  | sitio i F =>
    unfold Diagrama.lineaP di_raya Raya.en
    dsimp only
    split_ifs with h
    · rw [di_puertoSitio K ⟨i,h⟩ F,di_linVale]
      refine Prod.ext rfl ?_
      change idx F (((di_conf K hn x).1 ⟨i,h⟩).1 : ℤ) (((di_conf K hn x).1 ⟨i,h⟩).2 : ℤ) = _
      unfold di_conf
      dsimp only
      rw [di_dedoVale hn (h1 ⟨i,h⟩).1,di_dedoVale hn (h1 ⟨i,h⟩).2]
    · have : di_puerto K (.sitio i F) = 0 := (if_neg (by simp)).trans (dif_neg h)
      rw [this,di_ceroVale]
      rfl
  | nudo κ t =>
    unfold Diagrama.lineaP di_raya Raya.en
    dsimp only
    split_ifs with h
    · rw [di_puertoNudo K ⟨κ,h⟩ t]
      rfl
    · have : di_puerto K (.nudo κ t) = 0 := (if_neg (by simp)).trans (dif_neg h)
      rw [this,di_ceroVale]
      rfl
  | marca =>
    unfold Diagrama.lineaP di_raya Raya.en
    rw [di_puertoMarca]
    rfl

end
end ReinasTercero
