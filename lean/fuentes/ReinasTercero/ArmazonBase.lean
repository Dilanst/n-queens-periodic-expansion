import ReinasTercero.ArmazonMeta

/-! # Armazones, 1: redes leídas en otras etiquetas y uniones de redes

`ar_trae` lee una red en formas enteras de otras etiquetas; `ar_une` junta a una red todo lo de una lista de
redes. Al final, unas cuentas con formas y caras. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V W : Type} [Fintype V] [Fintype W]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Redes -/

/-- Como `Regular.co_sube`: basta que la región y los pasos lícitos de la red nueva lo sean en la vieja. -/
theorem ar_dentro {R R' : Red V} {f : ℕ → (V → ℤ) → E} (h : Regular R f)
    (hd : ∀ n x, 0 < n → R'.dentro n x → R.dentro n x) (hl : ∀ s, R'.licito s → R.licito s)
    (hm : R.muros ⊆ R'.muros) (hk : R.mallas ⊆ R'.mallas) : Regular R' f := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun B => ?_⟩
  obtain ⟨C,M,N,hC,h⟩ := h B
  refine ⟨C,M,N,hC,fun n hn hp x => ?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := h n hn hp x
  have d (i : ℕ) {y : V → ℤ} (a : R'.dentro (n+i) y) : R.dentro (n+i) y := hd _ _ (by omega) a
  refine ⟨fun a => h0 (d 0 a),fun s hs ls a b => h1 s hs (hl _ ls) (d 0 a) (d 2 b),
    fun s t hs ht ls lt a b b' c hW => h2 s t hs ht (hl _ ls) (hl _ lt) (d 0 a) (d 2 b) (d 2 b')
      (d 4 c) fun W hW' => hW W (hm hW'),
    fun a hW => h3 (fun i hi => d (2*i) (a i hi)) fun W hW' => hW W ?_⟩
  rcases List.mem_append.mp hW' with a | a
  · exact List.mem_append_left _ (hm a)
  · exact List.mem_append_right _ (hk a)

/-- Una red leída en otras etiquetas. -/
def ar_trae (σ : V → W → ℤ) (R : Red V) : Red W :=
  ⟨R.caras.map (Cara.trae σ),R.pares.map fun π => (fun w => ∑ v, π.1 v * σ v w,π.2),
    R.muros.map (Cara.trae σ),R.mallas.map (Cara.trae σ)⟩

theorem ar_traeDentro (σ : V → W → ℤ) (R : Red V) (n : ℕ) (y : W → ℤ) :
    (ar_trae σ R).dentro n y ↔ R.dentro n (lleva σ y) := by
  unfold Red.dentro ar_trae
  simp only [List.forall_mem_map,Cara.traeEn,traeSuma]

theorem ar_traeLicito (σ : V → W → ℤ) (R : Red V) (s : W → ℤ) :
    (ar_trae σ R).licito s ↔ R.licito (lleva σ s) := by
  unfold Red.licito ar_trae
  simp only [List.forall_mem_map,traeSuma]

/-- Un peso regular, leído en otras etiquetas, lo es en la red leída. -/
theorem ar_traeRegular {R : Red V} {f : ℕ → (V → ℤ) → E} (h : Regular R f) (σ : V → W → ℤ) :
    Regular (ar_trae σ R) fun n y => f n (lleva σ y) :=
  h.trae σ (fun n y a => (ar_traeDentro σ R n y).mp a) (fun s a => (ar_traeLicito σ R s).mp a)
    (fun F hF => List.mem_map.mpr ⟨F,hF,rfl⟩) fun F hF => List.mem_map.mpr ⟨F,hF,rfl⟩

/-- Una red con todo lo de una lista de redes. -/
def ar_une (R : Red V) (l : List (Red V)) : Red V :=
  ⟨R.caras ++ l.flatMap Red.caras,R.pares ++ l.flatMap Red.pares,R.muros ++ l.flatMap Red.muros,
    R.mallas ++ l.flatMap Red.mallas⟩

theorem ar_uneDentro (R : Red V) (l : List (Red V)) (n : ℕ) (x : V → ℤ) :
    (ar_une R l).dentro n x ↔ R.dentro n x ∧ ∀ Q ∈ l, Q.dentro n x := by
  unfold Red.dentro ar_une
  simp only [List.forall_mem_append,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c⟩,fun Q hQ => ⟨fun F hF => b F ⟨Q,hQ,hF⟩,fun π hπ => d π ⟨Q,hQ,hπ⟩⟩⟩
  · rintro ⟨⟨a,c⟩,h⟩
    exact ⟨⟨a,fun F ⟨Q,hQ,hF⟩ => (h Q hQ).1 F hF⟩,c,fun π ⟨Q,hQ,hπ⟩ => (h Q hQ).2 π hπ⟩

theorem ar_uneLicito (R : Red V) (l : List (Red V)) (s : V → ℤ) :
    (ar_une R l).licito s ↔ R.licito s ∧ ∀ Q ∈ l, Q.licito s := by
  unfold Red.licito ar_une
  simp only [List.forall_mem_append,List.mem_flatMap]
  exact ⟨fun ⟨a,b⟩ => ⟨a,fun Q hQ π hπ => b π ⟨Q,hQ,hπ⟩⟩,fun ⟨a,b⟩ => ⟨a,fun π ⟨Q,hQ,hπ⟩ => b Q hQ π hπ⟩⟩

theorem ar_uneTiene (R : Red V) {l : List (Red V)} {Q : Red V} (h : Q ∈ l) :
    Q.caras ⊆ (ar_une R l).caras ∧ Q.pares ⊆ (ar_une R l).pares ∧ Q.muros ⊆ (ar_une R l).muros ∧
      Q.mallas ⊆ (ar_une R l).mallas :=
  ⟨fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨Q,h,hx⟩),
    fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨Q,h,hx⟩),
    fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨Q,h,hx⟩),
    fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨Q,h,hx⟩)⟩

/-- Un paso de entradas pares conserva todas las paridades. -/
theorem ar_todoPar (R : Red V) {s : V → ℤ} (h : ∀ v, (2:ℤ) ∣ s v) : R.licito s := fun _ _ =>
  dvd_sum fun v _ => (h v).mul_left _

/-! ## 2. Formas -/

/-- El rango de una etiqueta, dicho con sus caras. -/
theorem ar_rango (F : Fam) (v : V) (n : ℕ) (x : V → ℤ) :
    (∀ C ∈ rangoCaras F v, 0 ≤ C.en n x) ↔ x v ∈ lineasFis n F := by
  have e (a b : ℤ) (k : ℤ) : (⟨Pi.single v k,a,b⟩ : Cara V).en n x = k * x v + a*n + b := by
    simp [Cara.en,afin,Pi.single_apply]
  cases F <;> simp only [rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,e,lineasFis,mem_Ico,mem_Ioo] <;> constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> omega

theorem ar_valUna (w : W) (y : W → ℤ) : co_val (Pi.single w 1) y = y w := suma1 w y

theorem ar_valTrae (σ : V → W → ℤ) (c : V → ℤ) (y : W → ℤ) :
    co_val (fun w => ∑ v, c v * σ v w) y = co_val c (lleva σ y) := traeSuma σ c y

theorem ar_valSuma {Y : Type} [Fintype Y] (c : V ⊕ Y → ℤ) (y : V ⊕ Y → ℤ) :
    co_val c y = co_val (fun v => c (.inl v)) (fun v => y (.inl v)) +
      co_val (fun v => c (.inr v)) (fun v => y (.inr v)) := Fintype.sum_sum_type _

/-- Dos caras cuyas formas son proporcionales por un entero no son libres. -/
theorem ar_noLibres {C C' : Cara V} {k : ℤ} (h : ∀ v, C'.c v = k * C.c v) : ¬ Libres C C' := by
  rintro ⟨v,w,e⟩
  exact e (by rw [h,h]; ring)

/-- Leídas en otras etiquetas, dos caras libres lo eran ya antes. -/
theorem ar_libresTrae {σ : V → W → ℤ} {C C' : Cara V} (h : Libres (C.trae σ) (C'.trae σ)) : Libres C C' := by
  by_contra a
  have a (v w : V) : C.c v * C'.c w = C.c w * C'.c v := by
    by_contra b
    exact a ⟨v,w,b⟩
  obtain ⟨x,y,h⟩ := h
  apply h
  simp only [Cara.trae,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  linear_combination (σ v y * σ w x) * a w v

end
end ReinasTercero
