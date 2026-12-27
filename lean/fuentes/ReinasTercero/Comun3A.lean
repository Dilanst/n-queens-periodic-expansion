import ReinasTercero.ControlTercero
import ReinasMalla.MasasB

/-! # Módulo común de las reducciones de c₃, parte A: cierres de los pesos regulares

Lo que necesitan a la vez las pruebas de la inversa, los hilos, las filas y los diagramas. Aquí no se demuestra
ninguna ley. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V W : Type} [Fintype V] [Fintype W]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {R R' : Red V} {f g : ℕ → (V → ℤ) → E}

/-! ## 1. Cierres en una misma red -/

/-- Con más caras, paridades, muros o mallas el peso sigue siendo regular. -/
theorem Regular.co_sube (h : Regular R f) (hc : R.caras ⊆ R'.caras) (hp : R.pares ⊆ R'.pares)
    (hm : R.muros ⊆ R'.muros) (hk : R.mallas ⊆ R'.mallas) : Regular R' f := by
  obtain ⟨k,h⟩ := h
  have d {n : ℕ} {x : V → ℤ} (a : R'.dentro n x) : R.dentro n x :=
    ⟨fun F hF => a.1 F (hc hF),fun π hπ => a.2 π (hp hπ)⟩
  have l {s : V → ℤ} (a : R'.licito s) : R.licito s := fun π hπ => a π (hp hπ)
  refine ⟨k,fun B => ?_⟩
  obtain ⟨C,M,N,hC,h⟩ := h B
  refine ⟨C,M,N,hC,fun n hn hp x => ?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := h n hn hp x
  refine ⟨fun a => h0 (d a),fun s hs ls a b => h1 s hs (l ls) (d a) (d b),
    fun s t hs ht ls lt a b b' c hW => h2 s t hs ht (l ls) (l lt) (d a) (d b) (d b') (d c)
      fun W hW' => hW W (hm hW'),
    fun a hW => h3 (fun i hi => d (a i hi)) fun W hW' => hW W ?_⟩
  rcases List.mem_append.mp hW' with a | a
  · exact List.mem_append_left _ (hm a)
  · exact List.mem_append_right _ (hk a)

theorem Regular.co_mas (hf : Regular R f) (hg : Regular R g) : Regular R fun n x => f n x + g n x := by
  obtain ⟨c,p,M,m⟩ := R
  exact (Regular.mas hf hg).co_sube (List.Subset.refl _) (List.Subset.refl _)
    (List.append_subset.mpr ⟨List.Subset.refl _,List.Subset.refl _⟩)
    (List.append_subset.mpr ⟨List.Subset.refl _,List.Subset.refl _⟩)

theorem Regular.co_por {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℕ → (V → ℤ) → F}
    (β : E →L[ℝ] F →L[ℝ] G) (hf : Regular R f) (hg : Regular R g) : Regular R fun n x => β (f n x) (g n x) := by
  obtain ⟨c,p,M,m⟩ := R
  exact (Regular.por β hf hg).co_sube (List.Subset.refl _) (List.Subset.refl _)
    (List.append_subset.mpr ⟨List.Subset.refl _,List.Subset.refl _⟩)
    (List.append_subset.mpr ⟨List.Subset.refl _,List.Subset.refl _⟩)

theorem Regular.co_mul {f g : ℕ → (V → ℤ) → ℝ} (hf : Regular R f) (hg : Regular R g) :
    Regular R fun n x => f n x * g n x := hf.co_por (ContinuousLinearMap.mul ℝ ℝ) hg

/-- Un peso con valores en ℝ por otro con valores en un espacio normado. -/
theorem Regular.co_smul {a : ℕ → (V → ℤ) → ℝ} (ha : Regular R a) (hf : Regular R f) :
    Regular R fun n x => a n x • f n x := ha.co_por (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem Regular.co_escala (hf : Regular R f) (c : ℝ) : Regular R fun n x => c • f n x :=
  (regularCte R c).co_smul hf

theorem Regular.co_lineal (hf : Regular R f) (A : E →L[ℝ] F) : Regular R fun n x => A (f n x) :=
  (regularCte R A).co_por (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf

/-- Basta conocer el peso dentro de la región y desde un tamaño. -/
theorem Regular.co_igual (hf : Regular R f) {N : ℕ}
    (e : ∀ n ≥ N, 0 < n → ∀ x, R.dentro n x → g n x = f n x) : Regular R g := by
  have b : Regular R fun n x => g n x - f n x :=
    regularError (C := 0) (N := N) le_rfl fun n hn hp x hx => by rw [e n hn hp x hx]; simp
  have := hf.co_mas b
  simpa only [add_sub_cancel] using this

/-- Un error O(1/n³) no quita la regularidad. -/
theorem Regular.co_error (hf : Regular R f) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (e : ∀ n ≥ N, 0 < n → ∀ x, R.dentro n x → ‖g n x - f n x‖ ≤ C/(n:ℝ)^3) : Regular R g := by
  have := hf.co_mas (regularError (f := fun n x => g n x - f n x) hC e)
  simpa only [add_sub_cancel] using this

theorem Regular.co_menos (hf : Regular R f) (hg : Regular R g) : Regular R fun n x => f n x - g n x := by
  have := hf.co_mas (hg.co_escala (-1))
  simpa only [neg_one_smul,← sub_eq_add_neg] using this

theorem co_regularSuma {ι : Type} (s : Finset ι) {φ : ι → ℕ → (V → ℤ) → E} (h : ∀ i ∈ s, Regular R (φ i)) :
    Regular R fun n x => ∑ i ∈ s, φ i n x := by
  induction s using Finset.induction_on with
  | empty => simpa using regularCte R (0:E)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).co_mas (ih fun j hj => h j (mem_insert_of_mem hj))

theorem co_regularProd {ι : Type} (s : Finset ι) {φ : ι → ℕ → (V → ℤ) → ℝ} (h : ∀ i ∈ s, Regular R (φ i)) :
    Regular R fun n x => ∏ i ∈ s, φ i n x := by
  induction s using Finset.induction_on with
  | empty => simpa using regularCte R (1:ℝ)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).co_mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem co_regularLista (l : List (ℕ → (V → ℤ) → ℝ)) (h : ∀ φ ∈ l, Regular R φ) :
    Regular R fun n x => (l.map fun φ => φ n x).prod := by
  induction l with
  | nil => simpa using regularCte R (1:ℝ)
  | cons φ l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h φ List.mem_cons_self).co_mul (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- Dos pesos regulares con distintas listas de muros y mallas, en una red común. -/
theorem co_junta {c : List (Cara V)} {p : List ((V → ℤ) × ℤ)} {M₁ M₂ m₁ m₂ : List (Cara V)}
    {g : ℕ → (V → ℤ) → F} (hf : Regular ⟨c,p,M₁,m₁⟩ f) (hg : Regular ⟨c,p,M₂,m₂⟩ g) :
    Regular ⟨c,p,M₁++M₂,m₁++m₂⟩ f ∧ Regular ⟨c,p,M₁++M₂,m₁++m₂⟩ g :=
  ⟨hf.co_sube (List.Subset.refl _) (List.Subset.refl _) (List.subset_append_left _ _)
      (List.subset_append_left _ _),
    hg.co_sube (List.Subset.refl _) (List.Subset.refl _) (List.subset_append_right _ _)
      (List.subset_append_right _ _)⟩

/-! ## 2. Leer un peso en coordenadas divididas por un entero -/

/-- Las coordenadas viejas: formas enteras de las nuevas, divididas por m + 1. -/
def co_parte (m : ℕ) (σ : V → W → ℤ) (y : W → ℤ) (v : V) : ℤ := lleva σ y v / ((m:ℤ)+1)

/-- Una cara vieja en las etiquetas nuevas, multiplicada por m + 1. -/
def co_trae (m : ℕ) (σ : V → W → ℤ) (F : Cara V) : Cara W :=
  ⟨fun w => ∑ v, F.c v * σ v w,((m:ℤ)+1)*F.a,((m:ℤ)+1)*F.b⟩

variable {m : ℕ} {σ : V → W → ℤ}

theorem co_parteMas {y s : W → ℤ} (hs : ∀ v, ((m:ℤ)+1) ∣ lleva σ s v) :
    co_parte m σ (fun w => y w + s w) = fun v => co_parte m σ y v + co_parte m σ s v := by
  funext v
  unfold co_parte
  rw [llevaMas]
  exact Int.add_ediv_of_dvd_right (hs v)

theorem co_parteVale {y : W → ℤ} (h : ∀ v, ((m:ℤ)+1) ∣ lleva σ y v) (v : V) :
    ((m:ℤ)+1) * co_parte m σ y v = lleva σ y v := Int.mul_ediv_cancel' (h v)

theorem co_traeEn (F : Cara V) (n : ℕ) {y : W → ℤ} (h : ∀ v, ((m:ℤ)+1) ∣ lleva σ y v) :
    (co_trae m σ F).en n y = ((m:ℤ)+1) * F.en n (co_parte m σ y) := by
  unfold Cara.en co_trae afin
  rw [traeSuma,sum_congr rfl fun v _ => by rw [← co_parteVale h v]]
  rw [mul_add,mul_add,mul_sum]
  congr 1
  · congr 1
    · exact sum_congr rfl fun v _ => by ring
    · ring

theorem co_traeSube (F : Cara V) {s : W → ℤ} (h : ∀ v, ((m:ℤ)+1) ∣ lleva σ s v) :
    (co_trae m σ F).sube s = ((m:ℤ)+1) * F.sube (co_parte m σ s) := by
  unfold Cara.sube co_trae
  rw [traeSuma,sum_congr rfl fun v _ => by rw [← co_parteVale h v]]
  rw [mul_add,mul_sum]
  congr 1
  · exact sum_congr rfl fun v _ => by ring
  · ring

/-- Como `Regular.trae`, con las coordenadas viejas divididas por m + 1. Hace falta en el cruce de las dos
oblicuas: allí la fila es la mitad de la suma de las dos etiquetas. -/
theorem Regular.co_lee {R : Red V} {R' : Red W} {f : ℕ → (V → ℤ) → E} (hf : Regular R f) (m : ℕ) (σ : V → W → ℤ)
    (hd : ∀ n y, R'.dentro n y → (∀ v, ((m:ℤ)+1) ∣ lleva σ y v) ∧ R.dentro n (co_parte m σ y))
    (hl : ∀ s, R'.licito s → (∀ v, ((m:ℤ)+1) ∣ lleva σ s v) ∧ R.licito (co_parte m σ s))
    (hm : ∀ F ∈ R.muros, co_trae m σ F ∈ R'.muros) (hk : ∀ F ∈ R.mallas, co_trae m σ F ∈ R'.mallas) :
    Regular R' fun n y => f n (co_parte m σ y) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨k,fun B => ?_⟩
  let S : ℕ := ∑ v, ∑ w, (σ v w).natAbs
  obtain ⟨C,M,N,hC,h⟩ := hf (S*B)
  have hq : (0:ℤ) < (m:ℤ)+1 := by positivity
  have cota (s : W → ℤ) (hs : ∀ w, |s w| ≤ B) (v : V) : |co_parte m σ s v| ≤ (S*B:ℕ) := by
    have h1 : |lleva σ s v| ≤ ∑ w, |σ v w| * B := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun w _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs w) (abs_nonneg _))
    have h2 : ∑ w, |σ v w| ≤ (S:ℤ) := by
      have : (∑ w, (σ v w).natAbs) ≤ S :=
        single_le_sum (f := fun v => ∑ w, (σ v w).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)
      calc _ = ((∑ w, (σ v w).natAbs : ℕ) : ℤ) := by push_cast; rfl
        _ ≤ _ := by exact_mod_cast this
    rw [← sum_mul] at h1
    have h3 : |lleva σ s v| ≤ (S*B:ℕ) := by
      push_cast
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h4 : |lleva σ s v / ((m:ℤ)+1)| ≤ |lleva σ s v| := Int.abs_ediv_le_abs _ _
    exact h4.trans h3
  have lejos (F : Cara V) {n : ℕ} {y : W → ℤ} (hy : ∀ v, ((m:ℤ)+1) ∣ lleva σ y v)
      (a : ((m:ℤ)+1)*M < |(co_trae m σ F).en n y|) : M < |F.en n (co_parte m σ y)| := by
    rw [co_traeEn F n hy,abs_mul,abs_of_pos hq] at a
    exact lt_of_mul_lt_mul_left a hq.le
  refine ⟨C,((m:ℤ)+1)*M,N,hC,fun n hn hp y => ?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := h n hn hp (co_parte m σ y)
  refine ⟨fun a => h0 (hd _ _ a).2,fun s hs l a b => ?_,fun s t hs ht l l' a b b' d hW => ?_,fun a hW => ?_⟩
  · have e := co_parteMas (y := y) (hl s l).1
    have := h1 _ (cota s hs) (hl s l).2 (hd _ _ a).2 (by rw [← e]; exact (hd _ _ b).2)
    simp only [avance] at this ⊢
    rwa [e]
  · have e1 := co_parteMas (y := y) (hl s l).1
    have e2 := co_parteMas (y := y) (hl t l').1
    have e3 := co_parteMas (y := fun w => y w + s w) (hl t l').1
    have e4 := co_parteMas (y := fun w => y w + t w) (hl s l).1
    have := h2 _ _ (cota s hs) (cota t ht) (hl s l).2 (hl t l').2 (hd _ _ a).2
      (by rw [← e1]; exact (hd _ _ b).2) (by rw [← e2]; exact (hd _ _ b').2)
      (by have := (hd _ _ d).2; rw [e3,e1] at this; exact this) fun F hF => by
        rcases hW _ (hm F hF) with w | ⟨w,w'⟩
        · exact Or.inl (lejos F (hd _ _ a).1 w)
        · rw [co_traeSube F (hl s l).1] at w
          rw [co_traeSube F (hl t l').1] at w'
          exact Or.inr ⟨(mul_eq_zero.mp w).resolve_left hq.ne',(mul_eq_zero.mp w').resolve_left hq.ne'⟩
    simp only [avance] at this ⊢
    rw [e1,e4,e2]
    exact this
  · rw [quietoCero]
    have := h3 (fun i hi => (hd _ _ (a i hi)).2) fun F hF => by
      have y0 := (hd _ _ (a 0 (Nat.zero_le _))).1
      rcases List.mem_append.mp hF with h' | h'
      · exact lejos F y0 (hW _ (List.mem_append_left _ (hm F h')))
      · exact lejos F y0 (hW _ (List.mem_append_right _ (hk F h')))
    rwa [quietoCero] at this

/-! ## 3. Tablas de casillas y vectores de líneas -/

variable {T T' : ∀ n, Fin n → Fin n → ℝ} {u v : ∀ n, LinFis n → ℝ}

theorem co_redCasilla {L L' : List (Cara Bool)} (h : L ⊆ L') {f : ℕ → (Bool → ℤ) → E}
    (hf : Regular (redCasilla L) f) : Regular (redCasilla L') f :=
  hf.co_sube (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _) h

theorem co_redLinea {G : Fam} {L L' : List (Cara Unit)} (h : L ⊆ L') {f : ℕ → (Unit → ℤ) → E}
    (hf : Regular (redLinea G L) f) : Regular (redLinea G L') f :=
  hf.co_sube (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _) h

theorem co_noCero {X : Type} {L L' : List (Cara X)} (h : ∀ W ∈ L, W.c ≠ 0) (h' : ∀ W ∈ L', W.c ≠ 0) :
    ∀ W ∈ L ++ L', W.c ≠ 0 := fun W hW => (List.mem_append.mp hW).elim (h W) (h' W)

theorem TablaRegular.co_mas (h : TablaRegular T) (h' : TablaRegular T') :
    TablaRegular fun n i j => T n i j + T' n i j := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨L',hL',h'⟩ := h'
  refine ⟨L++L',co_noCero hL hL',((co_redCasilla (List.subset_append_left _ _) h).co_mas
    (co_redCasilla (List.subset_append_right _ _) h')).co_igual (N := 0) fun n _ _ x _ => ?_⟩
  unfold tablaZ; split_ifs <;> simp

theorem TablaRegular.co_mul (h : TablaRegular T) (h' : TablaRegular T') :
    TablaRegular fun n i j => T n i j * T' n i j := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨L',hL',h'⟩ := h'
  refine ⟨L++L',co_noCero hL hL',((co_redCasilla (List.subset_append_left _ _) h).co_mul
    (co_redCasilla (List.subset_append_right _ _) h')).co_igual (N := 0) fun n _ _ x _ => ?_⟩
  unfold tablaZ; split_ifs <;> simp

theorem TablaRegular.co_escala (h : TablaRegular T) (c : ℝ) : TablaRegular fun n i j => c * T n i j := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨L,hL,(h.co_escala c).co_igual (N := 0) fun n _ _ x _ => ?_⟩
  unfold tablaZ; split_ifs <;> simp

theorem co_tablaCte (c : ℝ) : TablaRegular fun _ _ _ => c := by
  refine ⟨[],by simp,(regularCte _ c).co_igual (N := 0) fun n _ _ x hx => ?_⟩
  unfold tablaZ
  rw [dif_pos ((dentroCasilla _ _ _).mp hx)]

theorem TablaRegular.co_menos (h : TablaRegular T) (h' : TablaRegular T') :
    TablaRegular fun n i j => T n i j - T' n i j := by
  have := h.co_mas (h'.co_escala (-1))
  simpa only [neg_one_mul,← sub_eq_add_neg] using this

/-- Dos tablas iguales desde un tamaño, o a distancia O(1/n³). -/
theorem TablaRegular.co_error (h : TablaRegular T) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (e : ∀ n ≥ N, 0 < n → ∀ i j, |T' n i j - T n i j| ≤ C/(n:ℝ)^3) : TablaRegular T' := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨L,hL,h.co_error hC (N := N) fun n hn hp x hx => ?_⟩
  have hx := (dentroCasilla _ _ _).mp hx
  unfold tablaZ
  rw [dif_pos hx,dif_pos hx,Real.norm_eq_abs]
  exact e n hn hp _ _

theorem co_tablaProd {ι : Type} (s : Finset ι) {T : ι → ∀ n, Fin n → Fin n → ℝ}
    (h : ∀ i ∈ s, TablaRegular (T i)) : TablaRegular fun n i j => ∏ a ∈ s, T a n i j := by
  induction s using Finset.induction_on with
  | empty => simpa using co_tablaCte 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).co_mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem co_tablaSuma {ι : Type} (s : Finset ι) {T : ι → ∀ n, Fin n → Fin n → ℝ}
    (h : ∀ i ∈ s, TablaRegular (T i)) : TablaRegular fun n i j => ∑ a ∈ s, T a n i j := by
  induction s using Finset.induction_on with
  | empty => simpa using co_tablaCte 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).co_mas (ih fun j hj => h j (mem_insert_of_mem hj))

theorem co_vecVale {G : Fam} {n : ℕ} {x : Unit → ℤ} (h : x () ∈ lineasFis n G) :
    ma_Vec u G n x = u n ⟨(G,x ()),enTodas.mpr h⟩ := dif_pos h

/-- Un vector de líneas es regular si coincide, en cada familia, con un peso regular. -/
theorem co_lineaDe {φ : Fam → ℕ → (Unit → ℤ) → ℝ}
    (h : ∀ G, ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧ Regular (redLinea G mallas) (φ G)) {N : ℕ}
    (e : ∀ n ≥ N, 0 < n → ∀ l : LinFis n, u n l = φ l.val.1 n fun _ => l.val.2) : LineaRegular u := by
  intro G
  obtain ⟨L,hL,h⟩ := h G
  refine ⟨L,hL,h.co_igual (N := N) fun n hn hp x hx => ?_⟩
  have hx := (dentroLinea _ _ _ _).mp hx
  rw [co_vecVale hx,e n hn hp]

theorem LineaRegular.co_mas (h : LineaRegular u) (h' : LineaRegular v) :
    LineaRegular fun n l => u n l + v n l := by
  intro G
  obtain ⟨L,hL,h⟩ := h G
  obtain ⟨L',hL',h'⟩ := h' G
  refine ⟨L++L',co_noCero hL hL',((co_redLinea (List.subset_append_left _ _) h).co_mas
    (co_redLinea (List.subset_append_right _ _) h')).co_igual (N := 0) fun n _ _ x _ => ?_⟩
  unfold ma_Vec; split_ifs <;> simp

theorem LineaRegular.co_mul (h : LineaRegular u) (h' : LineaRegular v) :
    LineaRegular fun n l => u n l * v n l := by
  intro G
  obtain ⟨L,hL,h⟩ := h G
  obtain ⟨L',hL',h'⟩ := h' G
  refine ⟨L++L',co_noCero hL hL',((co_redLinea (List.subset_append_left _ _) h).co_mul
    (co_redLinea (List.subset_append_right _ _) h')).co_igual (N := 0) fun n _ _ x _ => ?_⟩
  unfold ma_Vec; split_ifs <;> simp

theorem LineaRegular.co_escala (h : LineaRegular u) (c : ℝ) : LineaRegular fun n l => c * u n l := by
  intro G
  obtain ⟨L,hL,h⟩ := h G
  refine ⟨L,hL,(h.co_escala c).co_igual (N := 0) fun n _ _ x _ => ?_⟩
  unfold ma_Vec; split_ifs <;> simp

/-- Un valor constante en cada familia, quizá distinto en cada una. -/
theorem co_lineaCte (c : Fam → ℝ) : LineaRegular fun _ l => c l.val.1 :=
  co_lineaDe (φ := fun G _ _ => c G) (N := 0) (fun G => ⟨[],by simp,regularCte _ _⟩) fun _ _ _ _ => rfl

theorem LineaRegular.co_menos (h : LineaRegular u) (h' : LineaRegular v) :
    LineaRegular fun n l => u n l - v n l := by
  have := h.co_mas (h'.co_escala (-1))
  simpa only [neg_one_mul,← sub_eq_add_neg] using this

theorem LineaRegular.co_error (h : LineaRegular u) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (e : ∀ n ≥ N, 0 < n → ∀ l, |v n l - u n l| ≤ C/(n:ℝ)^3) : LineaRegular v := by
  intro G
  obtain ⟨L,hL,h⟩ := h G
  refine ⟨L,hL,h.co_error hC (N := N) fun n hn hp x hx => ?_⟩
  have hx := (dentroLinea _ _ _ _).mp hx
  rw [co_vecVale hx,co_vecVale hx,Real.norm_eq_abs]
  exact e n hn hp _

theorem co_lineaSuma {ι : Type} (s : Finset ι) {u : ι → ∀ n, LinFis n → ℝ} (h : ∀ i ∈ s, LineaRegular (u i)) :
    LineaRegular fun n l => ∑ a ∈ s, u a n l := by
  induction s using Finset.induction_on with
  | empty => simpa using co_lineaCte 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).co_mas (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Los coeficientes de la línea de la familia G en la fila (`false`) y la columna (`true`). -/
def co_dir : Fam → Bool → ℤ
  | .R, b => if b then 0 else 1
  | .C, b => if b then 1 else 0
  | .D, b => if b then -1 else 1
  | .A, _ => 1

theorem co_dirVale (G : Fam) (y : Bool → ℤ) : ∑ b, co_dir G b * y b = idx G (y false) (y true) := by
  rw [Fintype.sum_bool]
  cases G <;> simp only [co_dir,idx] <;> norm_num <;> ring

/-- Un vector de líneas regular, leído en la línea de la familia G de cada casilla, es una tabla regular. -/
theorem LineaRegular.co_lectura (h : LineaRegular u) (G : Fam) :
    TablaRegular fun n i j => u n (ma_Lin n G (i,j)) := by
  obtain ⟨L,hL,h⟩ := h G
  let σ : Unit → Bool → ℤ := fun _ b => co_dir G b
  have hσ (y : Bool → ℤ) : lleva σ y = fun _ => idx G (y false) (y true) := funext fun _ => co_dirVale G y
  refine ⟨L.map (Cara.trae σ),fun W hW => ?_,(h.trae (R' := redCasilla (L.map (Cara.trae σ))) σ
    (fun n y hy => ?_) (fun s _ => by intro π hπ; simp [redLinea] at hπ) (fun W hW => ?_)
    fun W hW => List.mem_map.mpr ⟨W,hW,rfl⟩).co_igual (N := 0) fun n _ hp y hy => ?_⟩
  · obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    intro e
    refine hL U hU (funext fun a => ?_)
    have e1 (b : Bool) : U.c () * co_dir G b = 0 := by
      have := congrFun e b
      simpa [Cara.trae,σ] using this
    cases a
    cases G
    · simpa [co_dir] using e1 false
    · simpa [co_dir] using e1 true
    · simpa [co_dir] using e1 false
    · simpa [co_dir] using e1 false
  · have hy := (dentroCasilla _ _ _).mp hy
    rw [hσ]
    refine (dentroLinea _ _ _ _).mpr ?_
    cases G <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega
  · have k (U : Cara Unit) : U.trae σ = ⟨fun b => U.c () * co_dir G b,U.a,U.b⟩ := by
      simp only [Cara.trae,σ,univ_unique,sum_singleton]
    rw [k]
    cases G
    · simp [redLinea,rangoMuros] at hW
    · simp [redLinea,rangoMuros] at hW
    · have q : (fun b : Bool => (1:ℤ) * co_dir .D b) = (fun b : Bool => if b then (0:ℤ) else 1) -
          fun b : Bool => if b then (1:ℤ) else 0 := by funext b; cases b <;> simp [co_dir]
      simp only [redLinea,rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW
      rcases hW with rfl | rfl | rfl <;> simp only [Pi.single_eq_same,q,redCasilla] <;> simp
    · have q : (fun b : Bool => (1:ℤ) * co_dir .A b) = (fun b : Bool => if b then (0:ℤ) else 1) +
          fun b : Bool => if b then (1:ℤ) else 0 := by funext b; cases b <;> simp [co_dir]
      simp only [redLinea,rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW
      rcases hW with rfl | rfl | rfl <;> simp only [Pi.single_eq_same,q,redCasilla] <;> simp
  · have hy := (dentroCasilla _ _ _).mp hy
    have hm : idx G (y false) (y true) ∈ lineasFis n G := by
      cases G <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega
    rw [hσ,co_vecVale hm]
    unfold tablaZ
    rw [dif_pos hy]
    refine congrArg (u n) (Subtype.ext ?_)
    simp only [ma_Lin,lineaC,Prod.mk.injEq,true_and]
    rw [Int.toNat_of_nonneg hy.1.1,Int.toNat_of_nonneg hy.2.1]

/-! ## 4. Sumas en una región -/

section Sumas
variable {R : Red V} {K : ℕ} {f g : ℕ → (V → ℤ) → ℝ} {n : ℕ}

theorem co_sumaIgual (h : ∀ x, R.dentro n x → f n x = g n x) : R.suma K f n = R.suma K g n := by
  unfold Red.suma
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs with a
  · exact h x a
  · rfl

theorem co_sumaMas : R.suma K (fun n x => f n x + g n x) n = R.suma K f n + R.suma K g n := by
  unfold Red.suma
  rw [← mul_add,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

theorem co_sumaEscala (c : ℝ) : R.suma K (fun n x => c * f n x) n = c * R.suma K f n := by
  unfold Red.suma
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

theorem co_sumaFin {ι : Type} (s : Finset ι) (φ : ι → ℕ → (V → ℤ) → ℝ) :
    R.suma K (fun n x => ∑ i ∈ s, φ i n x) n = ∑ i ∈ s, R.suma K (φ i) n := by
  induction s using Finset.induction_on with
  | empty => simp [Red.suma]
  | @insert i s hi ih => simp only [sum_insert hi]; rw [co_sumaMas,ih]

/-- La suma en la región, sobre cualquier conjunto finito que la contenga. -/
theorem co_sumaEn {s : Finset (V → ℤ)} (h : ∀ x, R.dentro n x → EnCaja K n x) (hs : ∀ x, R.dentro n x → x ∈ s) :
    R.suma K g n = (1/(n:ℝ))^Fintype.card V * ∑ x ∈ s, if R.dentro n x then g n x else 0 := by
  unfold Red.suma
  congr 1
  rw [← sum_filter,← sum_filter]
  refine sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [mem_filter]
  exact ⟨fun a => ⟨hs x a.2,a.2⟩,fun a => ⟨enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (h x a.2 v)),a.2⟩⟩

/-- El radio de la caja no importa si la región cabe en las dos. -/
theorem co_sumaRadio {K' : ℕ} (h : ∀ x, R.dentro n x → EnCaja K n x) (h' : ∀ x, R.dentro n x → EnCaja K' n x) :
    R.suma K g n = R.suma K' g n :=
  co_sumaEn h fun x hx => enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (h' x hx v))

end Sumas

end
end ReinasTercero
#print axioms ReinasTercero.Regular.co_lee
#print axioms ReinasTercero.LineaRegular.co_lectura
