import ReinasTercero.HilosF

/-! # Hilos, parte G: el hilo del cruce directo y las matrices por niveles

Una matriz entre líneas es de nivel j si cada bloque de dos familias es una suma finita de hilos de nivel j. La
matriz M de los cruces directos tiene nivel uno. En el producto normalizado los niveles se suman, hasta tres. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} {L : List (Cara Bool)} {T : ∀ n, Fin n → Fin n → ℝ}

/-! ## 1. El hilo del cruce directo -/

/-- La cara depende de las dos líneas. -/
def hi_mixta (C : Cara Bool) : Prop := C.c false ≠ 0 ∧ C.c true ≠ 0

/-- La red del cruce sólo con las caras que dependen de las dos líneas. -/
def hi_cruceRed (m : ℕ) (s : Cambio Bool Bool) (L : List (Cara Bool)) : Red Bool :=
  { co_redCruce m s lee1 L with
    caras := (co_redCruce m s lee1 L).caras.filter fun C => decide (hi_mixta C) }

theorem hi_cruceMixta {C : Cara Bool} : C ∈ (hi_cruceRed m s L).caras ↔
    C ∈ (co_redCruce m s lee1 L).caras ∧ hi_mixta C := by
  change C ∈ List.filter _ _ ↔ _
  rw [List.mem_filter,decide_eq_true_eq]

/-- Con el rango de los extremos axiales, las caras mixtas dan toda la casilla. -/
theorem hi_cruceCaras (h : cruza F G = some (m,s)) {n : ℕ} {y : Bool → ℤ}
    (hF : ¬ Oblicua F → y false ∈ lineasFis n F) (hG : ¬ Oblicua G → y true ∈ lineasFis n G)
    (hy : (hi_cruceRed m s L).dentro n y) : (co_redCruce m s lee1 L).dentro n y := by
  refine ⟨fun C hC => ?_,hy.2⟩
  rcases hi_cruceTipo h hC with ⟨k,k'⟩ | ⟨o,k⟩ | ⟨o,k⟩
  · refine hy.1 C (hi_cruceMixta.mpr ⟨hC,?_,?_⟩)
    · rcases k with k | k <;> rw [k] <;> decide
    · rcases k' with k | k <;> rw [k] <;> decide
  · exact (hi_rango F false n y).mpr (hF o) C k
  · exact (hi_rango G true n y).mpr (hG o) C k

theorem hi_rangoCero {F : Fam} {v w : Bool} {C : Cara Bool} (hC : C ∈ rangoCaras F v) (hw : w ≠ v) :
    C.c w = 0 := by
  cases F <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;>
    rcases hC with rfl | rfl <;> simp [Pi.single_apply,hw]

theorem hi_crucePar (h : cruza F G = some (m,s)) {t : Bool → ℤ} (h1 : Oblicua F → (2:ℤ) ∣ t false)
    (h2 : Oblicua G → (2:ℤ) ∣ t true) : (co_redCruce m s lee1 L).licito t := by
  have o : m = 0 ∨ Oblicua F ∧ Oblicua G := by
    cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> simp [Oblicua]
  intro π hπ
  change π ∈ (if m = 0 then [] else [((fun w => lee1 false w + lee1 true w : Bool → ℤ),(0:ℤ))]) at hπ
  rcases o with o | ⟨o,o'⟩
  · rw [if_pos o] at hπ; exact absurd hπ List.not_mem_nil
  · split_ifs at hπ with q
    · exact absurd hπ List.not_mem_nil
    · rw [List.mem_singleton.mp hπ]
      simp only [add_mul,sum_add_distrib,suma1]
      exact dvd_add (h1 o) (h2 o')

theorem hi_cruceLetra (h : cruza F G = some (m,s)) (hL : ∀ W ∈ L, W.c ≠ 0)
    (hT : Regular (redCasilla L) (tablaZ T)) :
    hi_Letra F G (hi_cruceRed m s L) fun n y => cruceM T n (F,y false) (G,y true) where
  regular := by
    have a := co_cruceRegular h hT (lee1 (V := Bool))
    simp only [hi_val1] at a
    refine hi_cambia a (fun n y hy => ?_) (fun s hs => hs) (List.Subset.refl _) (List.Subset.refl _)
    obtain ⟨h0,h1,h2⟩ := (hi_conRangoDentro _ n y).mp hy
    exact hi_cruceCaras h (fun _ => h1) (fun _ => h2) h0
  par := fun t h1 h2 => hi_crucePar (L := L) h h1 h2
  uno := fun C hC => by
    obtain ⟨hC,k1,k2⟩ := hi_cruceMixta.mp hC
    have e (u w : ℤ) : C.sube (hi_ex u w) = C.c true * (2*w) + C.c false * (2*u) + 2*C.a := by
      unfold Cara.sube; rw [Fintype.sum_bool]; rfl
    rcases hi_cruceTipo h hC with ⟨k,k'⟩ | ⟨_,k⟩ | ⟨_,k⟩
    · have q : C.c false * C.c false = 1 := by rcases k with k | k <;> rw [k] <;> norm_num
      have q' : C.c true * C.c true = 1 := by rcases k' with k | k <;> rw [k] <;> norm_num
      refine ⟨fun u => ⟨-(C.c true * (C.a + C.c false * u)),?_⟩,
        fun v => ⟨-(C.c false * (C.a + C.c true * v)),?_⟩⟩
      · rw [e]; linear_combination (-2*(C.a + C.c false * u)) * q'
      · rw [e]; linear_combination (-2*(C.a + C.c true * v)) * q
    · exact absurd (hi_rangoCero k (by decide)) k2
    · exact absurd (hi_rangoCero k (by decide)) k1
  dos := fun C hC C' hC' l => hi_cruceDos h (hi_cruceMixta.mp hC).1 (hi_cruceMixta.mp hC').1 l
  muros := fun W hW => by
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hW
    obtain ⟨⟨a,ha,b,hb,k⟩,_⟩ := hi_muroUno hD
    exact ⟨a,ha,b,hb,by rw [hi_traeSube h,k,mul_zero]⟩
  trans := fun W hW => by
    have q : ((m:ℤ)+1) ≠ 0 := by positivity
    have u (D : Cara Bool) (hD : D.c ≠ 0) :
        ∃ a b : ℤ, co_val (co_trae m (co_formas s lee1) D).c (hi_bl F G a b) ≠ 0 := by
      simp only [hi_traeVal h]
      by_cases k : D.c false = 0
      · refine ⟨0,1,mul_ne_zero q ?_⟩
        rw [mul_zero,mul_one,zero_add]
        exact fun k' => hD (funext fun b => by cases b <;> assumption)
      · exact ⟨1,0,mul_ne_zero q (by rwa [mul_zero,mul_one,add_zero])⟩
    rcases List.mem_append.mp hW with k | k
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp k; exact u D (hi_muroUno hD).2
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp k; exact u D (hL D hD)
  der := by
    by_cases o : Oblicua G
    · exact Or.inr fun n y hy h1 =>
        (hi_cruceAcota h (hi_cruceCaras h (fun _ => h1) (fun k => absurd o k) hy).1).2
    · exact Or.inl fun C hC C' hC' l => hi_cruceDos h (hi_cruceMixta.mp hC).1 ((hi_cruceRango h).2 o C' hC') l
  izq := by
    by_cases o : Oblicua F
    · exact Or.inr fun n y hy h1 =>
        (hi_cruceAcota h (hi_cruceCaras h (fun k => absurd o k) (fun _ => h1) hy).1).1
    · exact Or.inl fun C hC C' hC' l => hi_cruceDos h (hi_cruceMixta.mp hC).1 ((hi_cruceRango h).1 o C' hC') l

/-- El cruce directo de una tabla regular tiene nivel uno. -/
theorem hi_cruceEn (hT : TablaRegular T) (F G : Fam) :
    hi_En 1 F G fun n l k => cruceM T n (F,l) (G,k) := by
  obtain ⟨L,hL,hT⟩ := hT
  cases h : cruza F G with
  | none =>
    obtain rfl := cruzaNada.mp h
    exact hi_enCero.igual fun n _ l _ k _ => co_cruceMisma F l k
  | some q =>
    obtain ⟨m,s⟩ := q
    refine (hi_En.uno (h := hi_letra F G (hi_cruceRed m s L) fun n y => cruceM T n (F,y false) (G,y true))
      ⟨hi_letraBase (hi_cruceLetra h hL hT),fun k => absurd k (by norm_num),
        fun k => absurd k (by norm_num)⟩).igual fun n hn l hl k hk => ?_
    rw [hi_letraValor]
    split_ifs with d
    · rfl
    · have z := co_cruceFuera (T := T) h hn (lee1 (V := Bool)) L (fun t => if t then k else l) fun a =>
        d ⟨fun C hC => a.1 C (hi_cruceMixta.mp hC).1,a.2⟩
      simpa only [hi_val1,if_true,Bool.false_eq_true,if_false] using z

/-! ## 2. Matrices por niveles -/

variable {A B : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {i j k : ℕ}

/-- Cada bloque es una suma finita de hilos de nivel j. -/
def hi_Mat (j : ℕ) (A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∀ F G, hi_En j F G fun n l m => nucleoDe (A n) (F,l) (G,m)

theorem hi_nucleo {n : ℕ} (M : Matrix (LinFis n) (LinFis n) ℝ) {F G : Fam} {l m : ℤ} (hl : l ∈ lineasFis n F)
    (hm : m ∈ lineasFis n G) : nucleoDe M (F,l) (G,m) = M ⟨(F,l),enTodas.mpr hl⟩ ⟨(G,m),enTodas.mpr hm⟩ :=
  dif_pos ⟨enTodas.mpr hl,enTodas.mpr hm⟩

theorem hi_Mat.igual (h : hi_Mat j A) (e : ∀ n, 0 < n → B n = A n) : hi_Mat j B := fun F G =>
  (h F G).igual fun n hn _ _ _ _ => by rw [e n hn]

theorem hi_Mat.baja (h : hi_Mat j A) (hi : i ≤ j) : hi_Mat i A := fun F G => (h F G).baja hi

theorem hi_Mat.mas (hA : hi_Mat j A) (hB : hi_Mat j B) : hi_Mat j fun n => A n + B n := fun F G =>
  ((hA F G).mas (hB F G)).igual fun n _ l hl m hm => by
    rw [hi_nucleo _ hl hm,hi_nucleo _ hl hm,hi_nucleo _ hl hm]; rfl

theorem hi_Mat.escala (hA : hi_Mat j A) (c : ℝ) : hi_Mat j fun n => c • A n := fun F G =>
  ((hA F G).escala c).igual fun n _ l hl m hm => by
    rw [hi_nucleo _ hl hm,hi_nucleo _ hl hm]; rfl

theorem hi_Mat.cero : hi_Mat j fun _ => 0 := fun F G =>
  hi_enCero.igual fun n _ l hl m hm => by rw [hi_nucleo _ hl hm]; rfl

theorem hi_Mat.suma {ι : Type} (s : Finset ι) {A : ι → ∀ n, Matrix (LinFis n) (LinFis n) ℝ}
    (h : ∀ a ∈ s, hi_Mat j (A a)) : hi_Mat j fun n => ∑ a ∈ s, A a n := by
  induction s using Finset.induction_on with
  | empty => simpa using hi_Mat.cero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).mas (ih fun b hb => h b (mem_insert_of_mem hb))

/-- En el producto normalizado los niveles se suman, hasta tres. -/
theorem hi_Mat.por (hA : hi_Mat i A) (hB : hi_Mat j B) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : k ≤ i+j) (h3 : k ≤ 3) :
    hi_Mat k fun n => (1/(n:ℝ)) • (A n * B n) := fun F G => by
  refine (hi_En.suma univ fun H _ => (hA F H).por (hB H G) hi hj hk h3).igual fun n _ l hl m hm => ?_
  rw [hi_nucleo _ hl hm]
  beta_reduce
  rw [Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,← mul_sum,
    ← sumaLineas fun p => nucleoDe (A n) (F,l) p * nucleoDe (B n) p (G,m)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold nucleoDe
  rw [dif_pos ⟨enTodas.mpr hl,p.2⟩,dif_pos ⟨p.2,enTodas.mpr hm⟩]

end
end ReinasTercero
