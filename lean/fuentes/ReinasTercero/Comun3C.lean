import ReinasTercero.Comun3B

/-! # Módulo común de las reducciones de c₃, parte C: cruces leídos en etiquetas cualesquiera, separación por
paridades y sumas de tablas y de vectores de líneas -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {n : ℕ} {T : ∀ n, Fin n → Fin n → ℝ}

/-! ## 1. Las entradas de G y su acción en un vector -/

/-- G es la matriz de cruces más el proyector axial, por n. -/
theorem co_GVale (hn : 0 < n) (a b : LinFis n) :
    co_G T n a b = cruceM T n a.val b.val + signoAx a.val.1 * signoAx b.val.1/2 := by
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold co_G cruceM
  rw [Matrix.smul_apply,matH,Matrix.of_apply,HFis,smul_eq_mul,mul_add]
  congr 1
  · unfold cruceFis
    split_ifs
    · rw [mul_zero]
    · rw [mul_sum]
      exact sum_congr rfl fun e _ => by field_simp
  · unfold proyFis; field_simp; ring

/-- La matriz de cruces de masas t/n es h por la de cruces por n. -/
theorem co_cruceN (l m : Fam × ℤ) :
    cruceFis n (fun i j => T n i j / n) l m = (1/(n:ℝ)) * cruceM T n l m := by
  unfold cruceM cruceFis
  split_ifs
  · rw [mul_zero]
  · rw [mul_sum]
    exact sum_congr rfl fun e _ => by ring

/-- G aplicada a un vector, normalizada: un margen de una tabla más una constante en cada familia. -/
theorem co_GAccion (hn : 0 < n) (u : LinFis n → ℝ) (l : LinFis n) :
    (1/(n:ℝ)) * (co_G T n).mulVec u l =
      ma_Mar n (fun i j => T n i j * ∑ F, if l.val.1 = F then 0 else u (ma_Lin n F (i,j))) l.val +
        signoAx l.val.1/2 * ((1/(n:ℝ)) * ∑ b : LinFis n, signoAx b.val.1 * u b) := by
  have h : (co_G T n).mulVec u l = (∑ b : LinFis n, cruceM T n l.val b.val * u b) +
      signoAx l.val.1/2 * ∑ b : LinFis n, signoAx b.val.1 * u b := by
    change ∑ b, co_G T n l b * u b = _
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun b _ => by rw [co_GVale hn]; ring
  have a (b : LinFis n) : cruceM T n l.val b.val * u b =
      ∑ e : Fin n × Fin n, T n e.1 e.2 * delta l.val (lineaC n l.val.1 e) *
        (delta b.val (lineaC n b.val.1 e) * if l.val.1 = b.val.1 then 0 else u b) := by
    unfold cruceM cruceFis
    split_ifs with h
    · simp
    · rw [sum_mul]; exact sum_congr rfl fun e _ => by ring
  rw [h,mul_add]
  congr 1
  · unfold ma_Mar
    congr 1
    simp only [a]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum,ma_porCasilla e fun b : LinFis n => if l.val.1 = b.val.1 then 0 else u b]
    change _ * (∑ F, if l.val.1 = F then 0 else u (ma_Lin n F e)) = _
    ring
  · ring

/-! ## 2. Leer una línea en una forma entera de las etiquetas -/

section Lee
variable {W E : Type} [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- El valor de una forma entera. -/
def co_val (c : W → ℤ) (y : W → ℤ) : ℤ := ∑ w, c w * y w

/-- Las caras de una etiqueta, vistas en la forma c. -/
def co_pon (c : W → ℤ) (F : Cara Unit) : Cara W := ⟨fun w => F.c () * c w,F.a,F.b⟩

theorem co_ponTrae (c : W → ℤ) (F : Cara Unit) : F.trae (fun _ => c) = co_pon c F := by
  simp only [Cara.trae,univ_unique,sum_singleton]; rfl

theorem co_ponEn (c : W → ℤ) (F : Cara Unit) (n : ℕ) (y : W → ℤ) :
    (co_pon c F).en n y = F.en n fun _ => co_val c y := by
  rw [← co_ponTrae,Cara.traeEn]; rfl

theorem co_ponSube (c : W → ℤ) (F : Cara Unit) (s : W → ℤ) :
    (co_pon c F).sube s = F.sube fun _ => co_val c s := by
  rw [← co_ponTrae,Cara.traeSube]; rfl

/-- La red mínima en la que se puede leer una línea de la familia F en la forma c, con su paridad. -/
def co_redLee (F : Fam) (e : ℤ) (c : W → ℤ) (mallas : List (Cara Unit)) : Red W :=
  ⟨(rangoCaras F ()).map (co_pon c),if Oblicua F then [(c,e)] else [],(rangoMuros F ()).map (co_pon c),
    mallas.map (co_pon c)⟩

theorem co_redLeeDentro (F : Fam) (e : ℤ) (c : W → ℤ) (mallas : List (Cara Unit)) (n : ℕ) (y : W → ℤ) :
    (co_redLee F e c mallas).dentro n y ↔
      co_val c y ∈ lineasFis n F ∧ (Oblicua F → (2:ℤ) ∣ co_val c y + e) := by
  have h := dentroLinea F mallas n fun _ => co_val c y
  rw [← h]
  unfold co_redLee Red.dentro
  refine and_congr ?_ ?_
  · simp only [List.forall_mem_map,co_ponEn,redLinea,List.not_mem_nil,false_implies,implies_true,and_true]
  · by_cases o : Oblicua F
    · simp [o,co_val]
    · simp [o]

/-- Leer un peso de línea, con la paridad fija si es oblicua. -/
theorem co_leeLinea {F : Fam} {e : ℤ} {mallas : List (Cara Unit)} {g : ℕ → (Unit → ℤ) → E}
    (h : Regular (redLineaPar F e mallas) g) (c : W → ℤ) :
    Regular (co_redLee F e c mallas) fun n y => g n fun _ => co_val c y := by
  refine h.trae (R' := co_redLee F e c mallas) (fun _ => c) (fun n y hy => ?_) (fun s hs => ?_) (fun U hU => ?_)
    fun U hU => ?_
  · have hy := (co_redLeeDentro F e c mallas n y).mp hy
    refine ⟨((dentroLinea F mallas n _).mpr hy.1).1,fun π hπ => ?_⟩
    simp only [redLineaPar] at hπ
    split_ifs at hπ with o
    · rw [List.mem_singleton.mp hπ]
      simpa [lleva,co_val] using hy.2 o
    · cases hπ
  · intro π hπ
    simp only [redLineaPar] at hπ
    split_ifs at hπ with o
    · rw [List.mem_singleton.mp hπ]
      have := hs (c,e) (by simp [co_redLee,o])
      simpa [lleva] using this
    · cases hπ
  · rw [co_ponTrae]; exact List.mem_map.mpr ⟨U,hU,rfl⟩
  · rw [co_ponTrae]; exact List.mem_map.mpr ⟨U,hU,rfl⟩

/-- Un vector de líneas regular, leído en la forma c. -/
theorem LineaRegular.co_leeForma {u : ∀ n, LinFis n → ℝ} (h : LineaRegular u) (F : Fam) :
    ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧ ∀ (e : ℤ) (c : W → ℤ),
      Regular (co_redLee F e c mallas) fun n y => ma_Vec u F n fun _ => co_val c y := by
  obtain ⟨L,hL,h⟩ := h F
  refine ⟨L,hL,fun e c => co_leeLinea (h.co_sube (R' := redLineaPar F e L) (List.Subset.refl _) ?_
    (List.Subset.refl _) (List.Subset.refl _)) c⟩
  simp [redLinea]

/-! ## 3. El cruce de dos líneas leído en dos formas enteras -/

/-- Las formas de la fila y de la columna del cruce, por m + 1. -/
def co_formas (s : Cambio Bool Bool) (τ : Bool → W → ℤ) (b : Bool) (w : W) : ℤ := ∑ b', s.c b b' * τ b' w

/-- La red mínima del cruce de las líneas τ false y τ true. -/
def co_redCruce (m : ℕ) (s : Cambio Bool Bool) (τ : Bool → W → ℤ) (mallas : List (Cara Bool)) : Red W :=
  ⟨(redCasilla []).caras.map (co_trae m (co_formas s τ)),
    if m = 0 then [] else [(fun w => τ false w + τ true w,0)],
    (redCasilla []).muros.map (co_trae m (co_formas s τ)),mallas.map (co_trae m (co_formas s τ))⟩

theorem co_formasVale (s : Cambio Bool Bool) (hs : ∀ b, s.a b = 0 ∧ s.b b = 0) (τ : Bool → W → ℤ) (n : ℕ)
    (y : W → ℤ) (b : Bool) : lleva (co_formas s τ) y b = s.forma n (fun b' => co_val (τ b') y) b := by
  obtain ⟨h1,h2⟩ := hs b
  unfold Cambio.forma afin lleva co_formas co_val
  rw [h1,h2]
  simp only [zero_mul,add_zero,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b' _ => sum_congr rfl fun w _ => by ring

theorem co_cruzaCero {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F G = some (m,s)) (b : Bool) :
    s.a b = 0 ∧ s.b b = 0 := by
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> exact ⟨rfl,rfl⟩

/-- Hay divisibilidad si y sólo si la suma de las dos etiquetas es par, cuando m = 1. -/
theorem co_cruzaPar {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F G = some (m,s)) (τ : Bool → W → ℤ)
    (y : W → ℤ) : (∀ b, ((m:ℤ)+1) ∣ lleva (co_formas s τ) y b) ↔
      (m = 0 ∨ (2:ℤ) ∣ co_val (fun w => τ false w + τ true w) y) := by
  have e : co_val (fun w => τ false w + τ true w) y = co_val (τ false) y + co_val (τ true) y := by
    simp only [co_val,add_mul,sum_add_distrib]
  simp only [co_formasVale s (co_cruzaCero h) τ 0]
  rw [e]
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;>
    simp only [Cambio.forma,afin,Bool.forall_bool,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,Pi.add_apply,
      sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,suma1,Pi.zero_apply,zero_mul,add_zero] <;>
    norm_num <;> omega

/-- La región de la red mínima: el cruce existe y cae en el tablero. -/
theorem co_redCruceDentro {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F G = some (m,s))
    (τ : Bool → W → ℤ) (mallas : List (Cara Bool)) (n : ℕ) (y : W → ℤ) :
    (co_redCruce m s τ mallas).dentro n y ↔ (∀ b, ((m:ℤ)+1) ∣ lleva (co_formas s τ) y b) ∧
      (redCasilla mallas).dentro n (co_parte m (co_formas s τ) y) := by
  have hq : (0:ℤ) < (m:ℤ)+1 := by positivity
  have p : (∀ π ∈ (co_redCruce m s τ mallas).pares, (2:ℤ) ∣ ∑ v, π.1 v * y v + π.2) ↔
      ∀ b, ((m:ℤ)+1) ∣ lleva (co_formas s τ) y b := by
    rw [co_cruzaPar h]
    by_cases hm : m = 0
    · simp [co_redCruce,hm]
    · simp [co_redCruce,hm,co_val]
  have k (d : ∀ b, ((m:ℤ)+1) ∣ lleva (co_formas s τ) y b) :
      (∀ C ∈ (co_redCruce m s τ mallas).caras, 0 ≤ C.en n y) ↔
        (redCasilla mallas).dentro n (co_parte m (co_formas s τ) y) := by
    have q : (redCasilla mallas).dentro n (co_parte m (co_formas s τ) y) ↔
        ∀ C ∈ (redCasilla []).caras, 0 ≤ C.en n (co_parte m (co_formas s τ) y) := by
      unfold Red.dentro
      simp only [redCasilla,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [q]
    simp only [co_redCruce,List.forall_mem_map]
    refine forall₂_congr fun C _ => ?_
    rw [co_traeEn C n d]
    exact ⟨fun a => nonneg_of_mul_nonneg_right a hq,fun a => mul_nonneg hq.le a⟩
  unfold Red.dentro at p k ⊢
  rw [p]
  exact ⟨fun a => ⟨a.2,(k a.2).mp a.1⟩,fun a => ⟨(k a.1).mpr a.2,a.1⟩⟩

/-- El cruce de dos líneas de familias distintas es un peso regular en su red mínima. Con `co_sube` se lleva a
cualquier red que tenga esas caras, esa paridad, esos muros y esas mallas. -/
theorem co_cruceRegular {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F G = some (m,s))
    {L : List (Cara Bool)} (hT : Regular (redCasilla L) (tablaZ T)) (τ : Bool → W → ℤ) :
    Regular (co_redCruce m s τ L) fun n y => cruceM T n (F,co_val (τ false) y) (G,co_val (τ true) y) := by
  have a := hT.co_lee (R' := co_redCruce m s τ L) m (co_formas s τ)
    (fun n y hy => (co_redCruceDentro h τ L n y).mp hy)
    (fun t ht => ⟨(co_cruzaPar h τ t).mpr (by
      by_cases hm : m = 0
      · exact Or.inl hm
      · refine Or.inr ?_
        have := ht (fun w => τ false w + τ true w,0) (by simp [co_redCruce,hm])
        exact this),fun π hπ => by cases hπ⟩)
    (fun C hC => List.mem_map.mpr ⟨C,hC,rfl⟩) fun C hC => List.mem_map.mpr ⟨C,hC,rfl⟩
  refine a.co_igual (N := 0) fun n _ hn y hy => ?_
  have hd := ((co_redCruceDentro h τ L n y).mp hy).1
  have k := cruceLee (T := T) h hn fun b => if b then co_val (τ true) y else co_val (τ false) y
  have e : (n:ℝ) * cruceFis n (fun i j => T n i j / n) (F,co_val (τ false) y) (G,co_val (τ true) y) =
      cruceM T n (F,co_val (τ false) y) (G,co_val (τ true) y) := by
    rw [co_cruceN,← mul_assoc,mul_one_div_cancel (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),one_mul]
  have f (b : Bool) : s.forma n (fun b => if b then co_val (τ true) y else co_val (τ false) y) b =
      lleva (co_formas s τ) y b := by
    rw [co_formasVale s (co_cruzaCero h) τ n]
    congr 1
    funext b'; cases b' <;> rfl
  rw [← e]
  refine k.trans ?_
  unfold Cambio.lee
  simp only [f]
  rw [if_pos hd]
  rfl

/-- Fuera de la región el cruce es cero. -/
theorem co_cruceFuera {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F G = some (m,s)) (hn : 0 < n)
    (τ : Bool → W → ℤ) (L : List (Cara Bool)) (y : W → ℤ) (hy : ¬ (co_redCruce m s τ L).dentro n y) :
    cruceM T n (F,co_val (τ false) y) (G,co_val (τ true) y) = 0 := by
  have k := cruceLee (T := T) h hn fun b => if b then co_val (τ true) y else co_val (τ false) y
  have e : (n:ℝ) * cruceFis n (fun i j => T n i j / n) (F,co_val (τ false) y) (G,co_val (τ true) y) =
      cruceM T n (F,co_val (τ false) y) (G,co_val (τ true) y) := by
    rw [co_cruceN,← mul_assoc,mul_one_div_cancel (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),one_mul]
  have f (b : Bool) : s.forma n (fun b => if b then co_val (τ true) y else co_val (τ false) y) b =
      lleva (co_formas s τ) y b := by
    rw [co_formasVale s (co_cruzaCero h) τ n]
    congr 1
    funext b'; cases b' <;> rfl
  rw [← e]
  refine k.trans ?_
  unfold Cambio.lee
  simp only [f]
  split_ifs with hd
  · have : ¬ (redCasilla L).dentro n (co_parte m (co_formas s τ) y) := fun a =>
      hy ((co_redCruceDentro h τ L n y).mpr ⟨hd,a⟩)
    rw [dentroCasilla] at this
    exact dif_neg this
  · rfl

/-- Dos líneas de la misma familia no se cruzan. -/
theorem co_cruceMisma (F : Fam) (v w : ℤ) : cruceM T n (F,v) (F,w) = 0 := if_pos rfl

theorem co_cruceSim (l m : Fam × ℤ) : cruceM T n l m = cruceM T n m l := by
  unfold cruceM cruceFis
  by_cases h : l.1 = m.1
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg fun a => h a.symm]
    exact sum_congr rfl fun e _ => by ring

end Lee

/-! ## 4. Separar una suma por paridades -/

section Paridad
variable {V : Type} [Fintype V] {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ}

/-- La misma red con una paridad más. -/
def Red.co_par (R : Red V) (π : V → ℤ) (e : ℤ) : Red V := { R with pares := (π,e) :: R.pares }

theorem co_parDentro (π : V → ℤ) (e : ℤ) (n : ℕ) (x : V → ℤ) :
    (R.co_par π e).dentro n x ↔ R.dentro n x ∧ (2:ℤ) ∣ co_val π x + e := by
  unfold Red.dentro Red.co_par
  simp only [List.forall_mem_cons]
  unfold co_val
  tauto

theorem co_parSuma (π : V → ℤ) (n : ℕ) :
    R.suma K g n = (R.co_par π 0).suma K g n + (R.co_par π 1).suma K g n := by
  unfold Red.suma
  rw [← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [co_parDentro]
  by_cases h : R.dentro n x
  · by_cases p : (2:ℤ) ∣ co_val π x
    · rw [if_pos h,if_pos ⟨h,by simpa using p⟩,if_neg fun a => by have := a.2; omega,add_zero]
    · rw [if_pos h,if_neg fun a => p (by simpa using a.2),if_pos ⟨h,by omega⟩,zero_add]
  · rw [if_neg h,if_neg fun a => h a.1,if_neg fun a => h a.1,add_zero]

/-- Con una paridad más el peso sigue siendo regular. -/
theorem Regular.co_par {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℕ → (V → ℤ) → E}
    (h : Regular R g) (π : V → ℤ) (e : ℤ) : Regular (R.co_par π e) g :=
  h.co_sube (List.Subset.refl _) (List.subset_cons_self _ _) (List.Subset.refl _) (List.Subset.refl _)

end Paridad

/-! ## 5. La suma de una tabla y la de un vector de líneas -/

/-- La suma normalizada de una tabla regular sólo ve la paridad. -/
theorem co_sumaTabla (hP : LeyParalelos) (hT : TablaRegular T) :
    Pares 3 fun n => (1/(n:ℝ))^2 * ∑ i, ∑ j, T n i j := by
  obtain ⟨L,hL,h⟩ := hT
  have caja (n : ℕ) (x : Bool → ℤ) (_ : 0 < n) (hx : (redCasilla L).dentro n x) : EnCaja 1 n x := by
    have := (dentroCasilla L n x).mp hx
    intro b
    cases b <;> rw [abs_le] <;> constructor <;> push_cast <;> omega
  have a := hP (redCasilla L) 1 (tablaZ T) caja (fun W hW => ?_) h (fun F hF => ?_) (fun W hW => ?_)
    fun F hF G hG hl => Or.inl ?_
  · refine a.desde (N := 1) fun n hn => ?_
    unfold Red.suma
    congr 1
    have e (i j : Fin n) : tablaZ T n (fun b => if b then (j:ℤ) else i) = T n i j := by
      unfold tablaZ
      rw [dif_pos (by simp)]
      simp
    rw [← sum_product' univ univ fun i j => T n i j,← sum_filter]
    symm
    refine sum_nbij' (fun x => ((⟨(x false).toNat % n,Nat.mod_lt _ hn⟩ : Fin n),
      (⟨(x true).toNat % n,Nat.mod_lt _ hn⟩ : Fin n))) (fun p b => if b then (p.2:ℤ) else p.1) ?_ ?_ ?_ ?_ ?_
    · intro x _; simp
    · intro p _
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have d : (redCasilla L).dentro n fun b => if b then (p.2:ℤ) else p.1 :=
        (dentroCasilla L n _).mpr (by simp)
      exact mem_filter.mpr ⟨enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (caja n _ hn d v)),d⟩
    · intro x hx
      have := (dentroCasilla L n x).mp (mem_filter.mp hx).2
      funext b
      cases b <;> simp <;> rw [Int.emod_eq_of_lt] <;> omega
    · intro p _
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [Nat.mod_eq_of_lt]
    · intro x hx
      have := (dentroCasilla L n x).mp (mem_filter.mp hx).2
      rw [← e]
      congr 1
      funext b
      cases b <;> simp <;> rw [Int.emod_eq_of_lt] <;> omega
  · rcases List.mem_append.mp hW with h | h
    · simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at h
      intro e
      have e1 := congrFun e false
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at e1
    · exact hL W h
  · have lic (s : Bool → ℤ) : (redCasilla L).licito s := by intro π hπ; cases hπ
    simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
  · have lic (s : Bool → ℤ) : (redCasilla L).licito s := by intro π hπ; cases hπ
    simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 0 else 2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 2 else 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 0 else 2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
  · have lic (s : Bool → ℤ) : (redCasilla L).licito s := by intro π hπ; cases hπ
    have no {F : Cara Bool} (hl : Libres F F) : False := by
      obtain ⟨v,w,hl⟩ := hl; exact hl (mul_comm _ _)
    simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hF hG
    rcases hF with rfl | rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl | rfl
    · exact (no hl).elim
    · obtain ⟨v,w,hl⟩ := hl; cases v <;> cases w <;> simp at hl
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 2 else 0,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · obtain ⟨v,w,hl⟩ := hl; cases v <;> cases w <;> simp at hl
    · exact (no hl).elim
    · exact ⟨fun b => if b then 0 else 2,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 0 else 2,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · exact (no hl).elim
    · obtain ⟨v,w,hl⟩ := hl; cases v <;> cases w <;> simp at hl
    · exact ⟨fun b => if b then 2 else 0,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube],by simp [Cara.sube]⟩
    · obtain ⟨v,w,hl⟩ := hl; cases v <;> cases w <;> simp at hl
    · exact (no hl).elim

/-- La suma normalizada de un peso regular de línea en una familia sólo ve la paridad. -/
theorem co_sumaFamilia (hP : LeyParalelos) (F : Fam) {L : List (Cara Unit)} (hL : ∀ W ∈ L, W.c ≠ 0)
    {f : ℕ → (Unit → ℤ) → ℝ} (h : Regular (redLinea F L) f) :
    Pares 3 fun n => (1/(n:ℝ)) * ∑ v ∈ lineasFis n F, f n fun _ => v := by
  have lic (s : Unit → ℤ) : (redLinea F L).licito s := by intro π hπ; cases hπ
  have a := hP (redLinea F L) 2 f (fun n x hn hx => ?_) (fun W hW => ?_) h (fun C hC => ?_) (fun W hW => ?_)
    fun C _ G _ hl => ?_
  · refine a.desde (N := 1) fun n hn => ?_
    have s := co_sumaEn (R := redLinea F L) (K := 2) (g := f) (n := n)
      (s := (lineasFis n F).map ⟨fun v (_ : Unit) => v,fun a b e => congrFun e ()⟩)
      (fun x hx => ?_) fun x hx => ?_
    · rw [s,Fintype.card_unit,pow_one,sum_map]
      congr 1
      refine sum_congr rfl fun v hv => ?_
      rw [if_pos ((dentroLinea F L n _).mpr hv)]; rfl
    · have hx := (dentroLinea F L n x).mp hx
      intro v
      cases v
      have := mem_Icc.mp (cajaLinea hn F hx)
      exact abs_le.mpr this
    · have hx := (dentroLinea F L n x).mp hx
      exact mem_map.mpr ⟨x (),hx,rfl⟩
  · have hx := (dentroLinea F L n x).mp hx
    intro v
    cases v
    have := mem_Icc.mp (cajaLinea hn F hx)
    exact abs_le.mpr this
  · rcases List.mem_append.mp hW with h | h
    · intro e
      have e1 := congrFun e ()
      cases F <;> simp only [redLinea,rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at h
      · rcases h with rfl | rfl | rfl <;> simp at e1
      · rcases h with rfl | rfl | rfl <;> simp at e1
    · exact hL W h
  · cases F <;> simp only [redLinea,rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;>
      rcases hC with rfl | rfl
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => -2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 4,lic _,by simp [Cara.sube]⟩
  · cases F <;> simp only [redLinea,rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW
    · rcases hW with rfl | rfl | rfl
      · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
      · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
      · exact ⟨fun _ => -2,lic _,by simp [Cara.sube]⟩
    · rcases hW with rfl | rfl | rfl
      · exact ⟨fun _ => 2,lic _,by simp [Cara.sube]⟩
      · exact ⟨fun _ => 0,lic _,by simp [Cara.sube]⟩
      · exact ⟨fun _ => 4,lic _,by simp [Cara.sube]⟩
  · obtain ⟨v,w,hl⟩ := hl
    exact absurd (by cases v; cases w; ring) hl

/-- La suma normalizada de un vector de líneas regular en todas las líneas sólo ve la paridad. -/
theorem co_sumaTodas (hP : LeyParalelos) {u : ∀ n, LinFis n → ℝ} (h : LineaRegular u) :
    Pares 3 fun n => (1/(n:ℝ)) * ∑ l : LinFis n, u n l := by
  have a := paresSuma univ (f := fun F n => (1/(n:ℝ)) * ∑ v ∈ lineasFis n F, ma_Vec u F n fun _ => v)
    fun F _ => by
      obtain ⟨L,hL,h⟩ := h F
      exact co_sumaFamilia hP F hL h
  refine a.desde (N := 0) fun n _ => ?_
  rw [← mul_sum]
  congr 1
  let g (l : Fam × ℤ) : ℝ := ma_Vec u l.1 n fun _ => l.2
  rw [← sumaLineas g]
  refine sum_congr rfl fun l _ => ?_
  exact (co_vecVale (u := u) (x := fun _ => l.val.2) (enTodas.mp l.2)).symm

end
end ReinasTercero
#print axioms ReinasTercero.co_GAccion
#print axioms ReinasTercero.co_cruceRegular
#print axioms ReinasTercero.co_cruceFuera
#print axioms ReinasTercero.co_sumaTabla
#print axioms ReinasTercero.co_sumaTodas
