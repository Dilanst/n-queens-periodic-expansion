import ReinasExtraccion.Redes

/-! Radio común del artículo 6. En los productos de matrices se mantienen
los índices intermedios y cada sumando complejo. No se toma la norma de
la matriz ya sumada para acotar las aperturas por grado. -/
namespace ReinasExtraccion
noncomputable section
open Finset ReinasRecorte ReinasCoste
open scoped Classical
set_option maxHeartbeats 1200000

abbrev MatPaq := Linea → Linea → Paquete

def caminoProd (S : Finset Linea) (A B : MatPaq) : MatPaq :=
  fun x y => unePaq S (fun k => cruzaPaq (A x k) (B k y))

def filaPaq (S : Finset Linea) (A : MatPaq) (x : Linea) := ∑ i ∈ S, carga (A x i)
def colPaq (S : Finset Linea) (A : MatPaq) (y : Linea) := ∑ i ∈ S, carga (A i y)

/-- El camino de longitud l es B(HB)^l antes del signo alternado. -/
def camino (S : Finset Linea) (B H : MatPaq) : ℕ → MatPaq
  | 0 => B
  | l+1 => caminoProd S (caminoProd S (camino S B H l) H) B

theorem precioProd (S : Finset Linea) (A B : MatPaq) (x y : Linea) :
    carga (caminoProd S A B x y) = ∑ i ∈ S, carga (A x i) * carga (B i y) := by
  simp only [caminoProd, cargaUne, cargaCruza]

theorem filaProd (S : Finset Linea) (A B : MatPaq) (x : Linea) {c : ℝ}
    (h : ∀ i, filaPaq S B i ≤ c) :
    filaPaq S (caminoProd S A B) x ≤ filaPaq S A x * c := by
  unfold filaPaq
  simp only [precioProd]
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i) (cargaNN _)

theorem reservaProd (S : Finset Linea) (A B : MatPaq) (x y : Linea) {c : ℝ}
    (h : ∀ i, carga (B i y) ≤ c) :
    carga (caminoProd S A B x y) ≤ filaPaq S A x * c := by
  rw [precioProd, filaPaq, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (cargaNN _)

theorem columnaProd (S : Finset Linea) (A B : MatPaq) (x y : Linea) {c : ℝ}
    (h : ∀ i, carga (A x i) ≤ c) :
    carga (caminoProd S A B x y) ≤ c * colPaq S B y := by
  rw [precioProd, colPaq, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (cargaNN _)

/-- u es el producto C_b ρ. Para H sólo hace falta la norma por fila
además de su cota puntual, pues se reserva la última entrada de H. -/
structure RadioLocal (S : Finset Linea) (B H : MatPaq) (u s : ℝ) : Prop where
  escala : 0 < s
  nn : 0 ≤ u
  radio : 2 * u ≤ 1/2
  bf : ∀ i, filaPaq S B i ≤ 2
  bc : ∀ i, colPaq S B i ≤ 2
  hf : ∀ i, filaPaq S H i ≤ u
  he : ∀ i j, carga (H i j) ≤ u / s

section
variable {S : Finset Linea} {B H : MatPaq} {u s : ℝ} (h : RadioLocal S B H u s)
include h

theorem filaCamino (x : Linea) (l : ℕ) :
    filaPaq S (camino S B H l) x ≤ 2 * (1/2)^l := by
  induction l with
  | zero => simpa [camino] using h.bf x
  | succ l ih =>
    rw [camino]
    have hx := filaProd S (camino S B H l) H x h.hf
    calc
      _ ≤ filaPaq S (caminoProd S (camino S B H l) H) x * 2 :=
        filaProd _ _ _ _ h.bf
      _ ≤ (2*(1/2:ℝ)^l * u)*2 := mul_le_mul_of_nonneg_right
        (hx.trans (mul_le_mul_of_nonneg_right ih h.nn)) (by norm_num)
      _ = 2*(1/2:ℝ)^l * (2*u) := by ring
      _ ≤ 2*(1/2:ℝ)^l * (1/2) := mul_le_mul_of_nonneg_left h.radio (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem entradaCamino (x y : Linea) (l : ℕ) :
    carga (camino S B H (l+1) x y) ≤ 4*u/s * (1/2)^l := by
  have h0 := h.nn
  have h1 := h.escala
  have hres : ∀ i, carga (caminoProd S (camino S B H l) H x i) ≤
      (2 * (1/2:ℝ)^l) * (u/s) := fun i =>
    (reservaProd _ _ _ _ _ (fun k => h.he k i)).trans
      (mul_le_mul_of_nonneg_right (filaCamino h x l) (by positivity))
  rw [camino]
  exact (columnaProd S _ B x y hres).trans
    ((mul_le_mul_of_nonneg_left (h.bc y) (by positivity)).trans (le_of_eq (by ring)))

end

/-- Fondo elemental E en longitud cero y caminos no vacíos alternados.
Los signos de los extremos se aplican al leer los puertos de la red. -/
def arista (S : Finset Linea) (E B H : MatPaq) (L : ℕ) : MatPaq :=
  fun x y => unePaq (range (L+1)) fun l =>
    if l = 0 then E x y
    else escalaPaq ((-1:ℂ)^(l-1)) (camino S B H l x y)

theorem mediaGeometrica (L : ℕ) : (∑ i ∈ range L, (1/2:ℝ)^i) ≤ 2 := by
  have aux : ∑ i ∈ range L, (1/2:ℝ)^i = 2 - 2*(1/2:ℝ)^L := by
    induction L with
    | zero => norm_num
    | succ l ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [aux]
  exact sub_le_self _ (by positivity)

theorem precioArista {S : Finset Linea} {B H : MatPaq} {u s : ℝ}
    (h : RadioLocal S B H u s) (E : MatPaq) {c : ℝ}
    (hE : ∀ i j, carga (E i j) ≤ c/s) (L : ℕ) (x y : Linea) :
    carga (arista S E B H L x y) ≤ (c + 8*u)/s := by
  have h0 := h.nn
  have h1 := h.escala
  rw [arista, cargaUne, sum_range_succ']
  simp only [Nat.succ_ne_zero, Nat.add_one_ne_zero, if_false, if_true, if_pos rfl, cargaEscala,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ (∑ l ∈ range L, 4*u/s * (1/2)^l) + c/s :=
      add_le_add (sum_le_sum fun l _ => entradaCamino h x y l) (hE x y)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left (mediaGeometrica L)
        (by positivity : 0 ≤ 4*u/s)) (le_refl (c/s))).trans (le_of_eq (by ring))

/-- En el tablero mayorante todos los campos se toman iguales a K/s. -/
def techoTablero (T : Tablero) (K : ℝ) : Tablero :=
  { T with x := fun _ _ => K/T.s, d := fun _ _ => K/T.s }

theorem techoAcotado (T : Tablero) {K : ℝ} (hK : 1 ≤ K)
    (hs : 1 ≤ T.s) (hn : (T.n:ℝ) ≤ K*T.s)
    (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s) :
    Acotado K (techoTablero T K) := by
  have h : 0 ≤ K/T.s := div_nonneg (zero_le_one.trans hK) (zero_le_one.trans hs)
  exact ⟨hs,hn,hl,fun _ _ => (abs_of_nonneg h).le, fun _ _ => (abs_of_nonneg h).le⟩

def camposCaminos (T : Tablero) (K : ℝ)
    (x : Finset Fam → Fin T.n → Fin T.n → Paquete)
    (S : Finset Linea) (E B H : MatPaq) (L : ℕ) : Campos (techoTablero T K) :=
  ⟨x, arista S E B H L⟩

theorem dominadosCaminos {T : Tablero} {K u c : ℝ}
    {x : Finset Fam → Fin T.n → Fin T.n → Paquete}
    {S : Finset Linea} {E B H : MatPaq}
    (h : RadioLocal S B H u T.s) (hE : ∀ i j, carga (E i j) ≤ c/T.s)
    (hx : ∀ F i j, carga (x F i j) ≤ K/T.s)
    (hk : c+8*u ≤ K) (L : ℕ) :
    Dominados (camposCaminos T K x S E B H L) := by
  exact ⟨fun F i j => (hx F i j).trans (le_abs_self _),
    fun i j => (precioArista h E hE L i j).trans
      ((div_le_div_of_nonneg_right hk h.escala.le).trans (le_abs_self _))⟩

/-! Lectura univariante de hP. La suma de grados se hace después de
multiplicar las aperturas, conservando las multiplicidades ordenadas. -/

abbrev SerieUna := ℕ → ℂ

def olvidaG (X : Serie2) : SerieUna := fun a => ∑' g, X a g

def convUna (X Y : SerieUna) : SerieUna :=
  fun a => ∑ i ∈ range (a+1), X i * Y (a-i)

def prodUna (V : ℕ → SerieUna) : List ℕ → SerieUna
  | [] => fun a => if a = 0 then 1 else 0
  | i::l => convUna (V i) (prodUna V l)

def marcaUna (A V : ℕ → SerieUna) (j : ℕ) : SerieUna :=
  fun a => A j a + ∑ v ∈ Icc 1 j, ((-1:ℂ)^(v-1)/(v:ℂ)) *
    ((composiciones v j).map fun c => prodUna V c a).sum

theorem olvidaFin {j : ℕ} {X : Serie2} (h : CabeEn j X) (a G : ℕ) (hg : a+5*j ≤ G) :
    olvidaG X a = ∑ g ∈ range (G+1), X a g := by
  refine tsum_eq_sum (fun g h' => ?_)
  by_contra hn
  have := (h a g hn).1
  rw [mem_range] at h'
  omega

theorem trianguloExacto (N : ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ k l, f k l ≠ 0 → k+l ≤ N) :
    (∑ a ∈ range (N+1), ∑ i ∈ range (a+1), f i (a-i)) =
      ∑ i ∈ range (N+1), ∑ k ∈ range (N+1), f i k := by
  let T : Finset (Σ _ : ℕ, ℕ) := (range (N+1)).sigma (fun a => range (a+1))
  let u : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 - x.2)
  have hinj : Set.InjOn u T := by
    rintro ⟨a,i⟩ hi ⟨b,j⟩ hj hij
    simp [T, u] at hi hj hij
    have : i = j := hij.1
    have : a = b := by omega
    subst b j
    rfl
  have hsub : T.image u ⊆ range (N+1) ×ˢ range (N+1) := by
    intro x hx
    obtain ⟨⟨a,i⟩, hi, rfl⟩ := mem_image.mp hx
    simp [T, u] at hi ⊢
    omega
  rw [sum_sigma' (σ := fun _ => ℕ) (range (N+1)) (fun a => range (a+1))
    (fun a i => f i (a-i)), ← sum_product (range (N+1)) (range (N+1)) (fun x => f x.1 x.2)]
  calc
    _ = ∑ x ∈ T.image u, f x.1 x.2 := by rw [sum_image hinj]
    _ = _ := by
      apply sum_subset hsub
      rintro ⟨i,k⟩ _ hx
      by_contra hn
      have h := hf i k hn
      apply hx
      exact mem_image.mpr ⟨⟨i+k,i⟩, by simp [T]; omega, by simp [u]⟩

theorem olvidaConv {i j : ℕ} {X Y : Serie2} (hx : CabeEn i X) (hy : CabeEn j Y) :
    olvidaG (conv X Y) = convUna (olvidaG X) (olvidaG Y) := by
  funext a
  let G := a+5*(i+j)
  rw [olvidaFin (cabeConv hx hy) a G le_rfl]
  unfold conv convUna
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [mem_range] at hb
  rw [olvidaFin hx b G (by unfold G; omega),
    olvidaFin hy (a-b) G (by unfold G; omega), sum_mul]
  simp_rw [mul_sum]
  refine trianguloExacto G (fun k l => X b k * Y (a-b) l) ?_
  intro k l hn
  have h1 := (hx b k (left_ne_zero_of_mul hn)).1
  have h2 := (hy (a-b) l (right_ne_zero_of_mul hn)).1
  unfold G
  omega

theorem olvidaProd {V : ℕ → Serie2} (hv : ∀ j, CabeEn j (V j)) (L : List ℕ) :
    olvidaG (prodMarcas V L) = prodUna (fun i => olvidaG (V i)) L := by
  induction L with
  | nil =>
    funext a
    rw [olvidaFin (cabeLista hv []) a (a+5*([].sum:ℕ)) le_rfl]
    rw [sum_eq_single 0]
    · simp [prodMarcas, prodUna]
    · intro g _ hg
      simp [prodMarcas, hg]
    · simp
  | cons i L ih =>
    rw [prodMarcas, prodUna, olvidaConv (hv i) (cabeLista hv L), ih]

theorem sumaListaG (S : Finset ℕ) (L : List (List ℕ)) (f : List ℕ → ℕ → ℂ) :
    (∑ g ∈ S, (L.map (fun c => f c g)).sum) =
      (L.map fun c => ∑ g ∈ S, f c g).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem olvidaMarca {A V : ℕ → Serie2} (ha : ∀ j, CabeEn j (A j))
    (hv : ∀ j, CabeEn j (V j)) (j : ℕ) :
    olvidaG (marca A V j) = marcaUna (fun i => olvidaG (A i)) (fun i => olvidaG (V i)) j := by
  funext a
  let G := a+5*j
  rw [olvidaFin (cabeMarca ha hv j) a G le_rfl]
  unfold marca marcaUna
  rw [sum_add_distrib, ← olvidaFin (ha j) a G le_rfl, sum_comm]
  apply congrArg (fun z : ℂ => olvidaG (A j) a + z)
  apply sum_congr rfl
  intro v _
  rw [← mul_sum]
  apply congrArg (fun z : ℂ => ((-1 : ℂ)^(v-1)/(v:ℂ)) * z)
  refine (sumaListaG (range (G+1)) (composiciones v j)
    (fun c g => prodMarcas V c a g)).trans ?_
  apply congrArg (fun L : List ℂ => L.sum)
  refine List.map_congr_left (fun L hL => ?_)
  change (∑ g ∈ range (G+1), prodMarcas V L a g) = prodUna (fun i => olvidaG (V i)) L a
  exact (olvidaFin (cabeLista hv L) a G (by rw [ct_comp_suma v j L hL])).symm.trans
    (congrFun (olvidaProd hv L) a)

/-- Los soportes de U y V se usan también por separado al evaluar la suma en g. -/
theorem soportesUV {T : Tablero} (X : Campos T) (d : GradosRed X) (ciclos : Serie2)
    (hr : Registradas X d) (h0 : ∀ a g, ciclos a g ≠ 0 → g ≤ a) :
    (∀ j, CabeEn j (sinMarca X d ciclos j)) ∧ (∀ j, CabeEn j (conMarca X d j)) := by
  constructor
  · intro j a g h
    have hs : CabeEn j (redes X d (sumasFinitas j T).1.choose) := by
      apply cabeRed hr
      intro D hD
      obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j T).1.choose_spec.1 D).mp hD
      exact ⟨hv,hc,he⟩
    by_cases hc : ciclos a g = 0 ∨ j ≠ 0
    · apply hs
      rcases hc with hc | hc <;> simpa [sinMarca, hc] using h
    · push_neg at hc
      have := h0 a g hc.1
      omega
  · intro j
    apply cabeRed hr
    intro D hD
    obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j T).2.choose_spec.1 D).mp hD
    exact ⟨hv,hc,he⟩

/-- Coeficiente de grado a sin leer en ningún momento la segunda etiqueta. -/
def leeRed {T : Tablero} (X : Campos T) (d : GradosRed X) (S : Finset Diagrama) : SerieUna :=
  fun a => ∑ D ∈ S, ∑ x ∈ (redAbierta X D).claves with (d D x).1 = a,
    (redAbierta X D).peso x

theorem evaluaRedes {T : Tablero} (X : Campos T) (d : GradosRed X)
    (hr : Registradas X d) (j : ℕ) (S : Finset Diagrama)
    (hS : ∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j:ℤ))
    (a : ℕ) :
    (∑ g ∈ range (a+5*j+1), redes X d S a g) = leeRed X d S a := by
  unfold redes leeRed
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hv,hc,he⟩ := hS D hD
  let P := redAbierta X D
  let I := P.claves.filter (fun x => (d D x).1 = a)
  calc
    _ = ∑ g ∈ range (a+5*j+1), ∑ i ∈ I with (d D i).2 = g, P.peso i := by
      apply sum_congr rfl
      intro g _
      unfold porGrados I
      rw [filter_filter]
      exact sum_congr (filter_congr (fun i _ => Prod.ext_iff)) (fun _ _ => rfl)
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter]
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      by_contra hne
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have hx := (limitesRastro hv hc he (hr D hv hc i h1 hne)).1
      rw [h2] at hx
      exact hn (mem_filter.mpr ⟨hi, mem_range.mpr (by omega)⟩)

def sinMarcaUna {T : Tablero} (X : Campos T) (d : GradosRed X) (ciclos : Serie2)
    (j : ℕ) : SerieUna := fun a =>
  leeRed X d (sumasFinitas j T).1.choose a + if j = 0 then olvidaG ciclos a else 0

def conMarcaUna {T : Tablero} (X : Campos T) (d : GradosRed X) (j : ℕ) : SerieUna :=
  leeRed X d (sumasFinitas j T).2.choose

theorem lecturaPotencial {T : Tablero} (X : Campos T) (d : GradosRed X) (ciclos : Serie2)
    (hr : Registradas X d) (h0 : ∀ a g, ciclos a g ≠ 0 → g ≤ a) (j : ℕ) :
    olvidaG (marca (sinMarca X d ciclos) (conMarca X d) j) =
      marcaUna (sinMarcaUna X d ciclos) (conMarcaUna X d) j := by
  obtain ⟨hU,hV⟩ := soportesUV X d ciclos hr h0
  have hc : CabeEn 0 ciclos := by
    intro a g hn
    have := h0 a g hn
    omega
  have h1 : (fun j => olvidaG (sinMarca X d ciclos j)) = sinMarcaUna X d ciclos := by
    funext k a
    rw [olvidaFin (hU k) a (a+5*k) le_rfl]
    unfold sinMarca sinMarcaUna
    rw [sum_add_distrib, evaluaRedes X d hr k _ (by
      intro D hD
      obtain ⟨hv,hc',_,he⟩ := ((sumasFinitas k T).1.choose_spec.1 D).mp hD
      exact ⟨hv,hc',he⟩) a]
    by_cases hk : k = 0
    · subst k
      simp only [if_true, olvidaFin hc a (a+5*0) le_rfl]
    · simp [hk]
  have h2 : (fun j => olvidaG (conMarca X d j)) = conMarcaUna X d := by
    funext k a
    rw [olvidaFin (hV k) a (a+5*k) le_rfl]
    unfold conMarca conMarcaUna
    exact evaluaRedes X d hr k _ (by
      intro D hD
      obtain ⟨hv,hc',_,he⟩ := ((sumasFinitas k T).2.choose_spec.1 D).mp hD
      exact ⟨hv,hc',he⟩) a
  rw [olvidaMarca hU hV, h1, h2]

theorem proyectaPotencial {T : Tablero} (X : Campos T) (d : GradosRed X) (ciclos : Serie2)
    (hr : Registradas X d) (h0 : ∀ a g, ciclos a g ≠ 0 → g ≤ a) (a J : ℕ) :
    (∑ j ∈ range (J+1), ∑' g, marca (sinMarca X d ciclos) (conMarca X d) j a g) =
      ∑ j ∈ range (J+1), marcaUna (sinMarcaUna X d ciclos) (conMarcaUna X d) j a :=
  sum_congr rfl fun j _ => congrFun (lecturaPotencial X d ciclos hr h0 j) a

/-! Fondo axial de torres. Dos etiquetas distintas para la identidad y
el campo mantienen la posibilidad de leer g antes de la cancelación. -/
def filaT (A B : Finset Linea) (s : ℝ) (j : Linea) : ℝ :=
  if j ∈ A then 3/(4*s) else if j ∈ B then -(1/(4*s)) else 0

def dTorres (R C : Finset Linea) (s : ℝ) (i j : Linea) : ℝ :=
  if i ∈ R then filaT R C s j else if i ∈ C then filaT C R s j else 0

def eTorres (R C : Finset Linea) (s : ℝ) : MatPaq :=
  fun i j => atomoPaq (dTorres R C s i j)

def pTorres (R C : Finset Linea) (s : ℝ) : MatPaq :=
  fun i j => unePaq (range 2) fun a =>
    if a = 0 then atomoPaq (if i = j then 1 else 0)
    else escalaPaq (-1) (eTorres R C s i j)

theorem simetriaTorres {R C : Finset Linea} (hd : Disjoint R C) (s : ℝ) (i j : Linea) :
    dTorres R C s i j = dTorres R C s j i := by
  have hi : i ∈ R → i ∈ C → False := fun h h' => Finset.disjoint_left.mp hd h h'
  have hj : j ∈ R → j ∈ C → False := fun h h' => Finset.disjoint_left.mp hd h h'
  unfold dTorres filaT
  split_ifs <;> first | rfl | contradiction | exact (hi (by assumption) (by assumption)).elim | exact (hj (by assumption) (by assumption)).elim

theorem costeETorres {s : ℝ} (hs : 0 < s) (R C : Finset Linea) (i j : Linea) :
    carga (eTorres R C s i j) ≤ 1/s := by
  rw [eTorres, cargaAtomo, Complex.norm_real, Real.norm_eq_abs]
  have hp : 3/(4*s) ≤ 1/s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    linarith
  have hq : 1/(4*s) ≤ 1/s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    linarith
  unfold dTorres filaT
  split_ifs <;> simp only [abs_neg, abs_zero, abs_of_nonneg (show 0 ≤ 3/(4*s) by positivity),
    abs_of_nonneg (show 0 ≤ 1/(4*s) by positivity)] <;> first | exact hp | exact hq | positivity

theorem sumaFilaT (S A B : Finset Linea) {s : ℝ} (hs : 0 < s)
    (hA : (A.card:ℝ) ≤ s) (hB : (B.card:ℝ) ≤ s) :
    (∑ j ∈ S, |filaT A B s j|) ≤ 1 := by
  have aux : ∀ (F : Finset Linea) (c : ℝ), (F.card:ℝ) ≤ s → 0 ≤ c →
      (∑ j ∈ S, if j ∈ F then c else 0) ≤ s*c := by
    intro F c hF hc
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h : (S.filter (fun j => j ∈ F)).card ≤ F.card :=
      card_le_card fun j hj => (mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans hF) hc
  calc
    _ ≤ ∑ j ∈ S, ((if j ∈ A then 3/(4*s) else 0) +
          (if j ∈ B then 1/(4*s) else 0)) := by
      apply sum_le_sum
      intro j _
      unfold filaT
      split_ifs <;> simp only [abs_neg, abs_zero, abs_of_nonneg (show 0 ≤ 3/(4*s) by positivity),
        abs_of_nonneg (show 0 ≤ 1/(4*s) by positivity), add_zero, zero_add] <;>
        first | exact le_rfl | exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add (aux A _ hA (by positivity)) (aux B _ hB (by positivity))).trans ?_
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)]
      linarith

theorem precioPTorres (R C : Finset Linea) (s : ℝ) (i j : Linea) :
    carga (pTorres R C s i j) = (if i = j then 1 else 0) + |dTorres R C s i j| := by
  by_cases h : i = j <;>
    simp [pTorres, cargaUne, sum_range_succ, h, cargaAtomo, cargaEscala, eTorres]

theorem radioTorres {S R C : Finset Linea} {s u : ℝ} {H : MatPaq}
    (hs : 0 < s) (hd : Disjoint R C) (hr : (R.card:ℝ) ≤ s) (hc : (C.card:ℝ) ≤ s)
    (hu : 0 ≤ u) (hu' : 2*u ≤ 1/2) (hf : ∀ i, filaPaq S H i ≤ u)
    (he : ∀ i j, carga (H i j) ≤ u/s) :
    RadioLocal S (pTorres R C s) H u s := by
  have hrow : ∀ i, filaPaq S (pTorres R C s) i ≤ 2 := by
    intro i
    have h1 : (∑ j ∈ S, if i = j then (1:ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq S i (fun _ => (1:ℝ))]
      split <;> norm_num
    have h2 : (∑ j ∈ S, |dTorres R C s i j|) ≤ 1 := by
      by_cases hi : i ∈ R
      · simpa [dTorres, hi] using sumaFilaT S R C hs hr hc
      by_cases hi' : i ∈ C
      · simpa [dTorres, hi, hi'] using sumaFilaT S C R hs hc hr
      · simp [dTorres, hi, hi']
    simp only [filaPaq, precioPTorres, sum_add_distrib]
    exact (add_le_add h1 h2).trans (by norm_num)
  refine ⟨hs,hu,hu',hrow,?_,hf,he⟩
  intro i
  calc
    colPaq S (pTorres R C s) i = filaPaq S (pTorres R C s) i := by
      apply sum_congr rfl
      intro j _
      rw [precioPTorres, precioPTorres, simetriaTorres hd s j i]
      simp only [eq_comm]
    _ ≤ _ := hrow i

end
end ReinasExtraccion
