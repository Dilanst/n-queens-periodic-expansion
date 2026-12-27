import ReinasRecorte

/-! Artículo 6, radio común. Los paquetes retienen todas las etiquetas hasta
haber asignado los grados a la apertura completa. En particular es lícito
contar P, f₀ y x_b⁰ antes de comprimir y sólo entonces formar el grado g.
Todos los pesos de sitio y de campo llevan ya el factor del radio. -/
namespace ReinasExtraccion
open Finset ReinasRecorte ReinasCoste
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Una familia finita con multiplicidades etiquetadas. -/
structure Paquete where
  indice : Type
  claves : Finset indice
  peso : indice → ℂ

def carga (P : Paquete) : ℝ := ∑ x ∈ P.claves, ‖P.peso x‖
def totalPaq (P : Paquete) : ℂ := ∑ x ∈ P.claves, P.peso x

def escalaPaq (t : ℂ) (P : Paquete) : Paquete :=
  ⟨P.indice, P.claves, fun i => t * P.peso i⟩

def atomoPaq (t : ℂ) : Paquete := ⟨Unit, {()}, fun _ => t⟩

def unePaq {ι : Type} (s : Finset ι) (P : ι → Paquete) : Paquete :=
  ⟨Σ i, (P i).indice, s.sigma (fun i => (P i).claves), fun x => (P x.1).peso x.2⟩

def cruzaPaq (P Q : Paquete) : Paquete :=
  ⟨P.indice × Q.indice, P.claves ×ˢ Q.claves, fun x => P.peso x.1 * Q.peso x.2⟩

def prodPaq {ι : Type} [Fintype ι] (P : ι → Paquete) : Paquete :=
  ⟨∀ i, (P i).indice, Fintype.piFinset (fun i => (P i).claves),
    fun f => ∏ i, (P i).peso (f i)⟩

theorem cargaNN (P : Paquete) : 0 ≤ carga P :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem cargaEscala (t : ℂ) (P : Paquete) :
    carga (escalaPaq t P) = ‖t‖ * carga P := by
  simp [carga, escalaPaq, norm_mul, mul_sum]

theorem cargaAtomo (t : ℂ) : carga (atomoPaq t) = ‖t‖ := by
  simp [carga, atomoPaq]

theorem cargaUne {ι : Type} (s : Finset ι) (P : ι → Paquete) :
    carga (unePaq s P) = ∑ i ∈ s, carga (P i) := by
  simp only [carga, unePaq, sum_sigma]

theorem cargaCruza (P Q : Paquete) :
    carga (cruzaPaq P Q) = carga P * carga Q := by
  simp only [carga, cruzaPaq, sum_product, norm_mul, sum_mul, mul_sum]
  exact sum_comm

theorem cargaProd {ι : Type} [Fintype ι] (P : ι → Paquete) :
    carga (prodPaq P) = ∏ i, carga (P i) := by
  simp only [carga, prodPaq, norm_prod]
  exact (prod_univ_sum (fun i => (P i).claves) (fun i x => ‖(P i).peso x‖)).symm

/-- Asignación posterior de grados, permitiendo que cada fibra conserve
múltiples aperturas de igual peso sin identificarlas. -/
def porGrados (P : Paquete) (d : P.indice → ℕ × ℕ) : Serie2 :=
  fun a g => ∑ x ∈ P.claves with d x = (a,g), P.peso x

theorem precioPorGrados (N G : ℕ) (P : Paquete) (d : P.indice → ℕ × ℕ) :
    masa N G (porGrados P d) ≤ carga P := by
  let T := range (N+1) ×ˢ range (G+1)
  unfold masa porGrados carga
  rw [← sum_product _ _ (fun x : ℕ × ℕ =>
    ‖∑ i ∈ P.claves with d i = x, P.peso i‖)]
  calc
    _ ≤ ∑ x ∈ T, ∑ i ∈ P.claves with d i = x, ‖P.peso i‖ :=
      sum_le_sum fun x _ => norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)

/-- La evaluación de todas las fibras sin el recorte devuelve exactamente el
total complejo. Es el paso de reagrupación de la lectura del potencial. -/
theorem evaluaFibras (P : Paquete) (d : P.indice → ℕ × ℕ) (T : Finset (ℕ × ℕ))
    (ht : ∀ i ∈ P.claves, d i ∈ T) :
    (∑ x ∈ T, porGrados P d x.1 x.2) = totalPaq P := by
  exact sum_fiberwise_of_maps_to (fun i hi => ht i hi) P.peso

abbrev Linea := Fam × ℤ

/-- T registra sólo la geometría y los mayorantes reales. Los paquetes
complejos contienen los valores de la red y los signos. -/
structure Campos (T : Tablero) where
  sitio : Finset Fam → Fin T.n → Fin T.n → Paquete
  campo : Linea → Linea → Paquete

def Dominados {T : Tablero} (X : Campos T) : Prop :=
  (∀ F i j, carga (X.sitio F i j) ≤ |T.x i j|) ∧
  (∀ l l', carga (X.campo l l') ≤ |T.d l l'|)

section
variable {T : Tablero} (X : Campos T) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)

/-- Tabla de signos de los puertos. Las identidades se toman literalmente
de Diagrama.entrada. Los pares KS invierten el orden de lectura. -/
def parAbierto (p : Puerto) : Paquete :=
  let l := D.lineaP T pos lam mu p
  let l' := D.lineaP T pos lam mu (D.par p)
  match D.tipo p, p.esNudo, (D.par p).esNudo with
  | .identidad, _, _ => atomoPaq (D.entrada T pos lam mu p)
  | .campo, false, true => escalaPaq (-1) (X.campo l l')
  | .campo, true, false => escalaPaq (-1) (X.campo l' l)
  | .campo, _, _ => X.campo l l'

theorem cargaPar (hd : Dominados X) (p : Puerto) :
    carga (parAbierto X D pos lam mu p) ≤ |D.entrada T pos lam mu p| := by
  unfold parAbierto Diagrama.entrada
  cases D.tipo p <;> cases p.esNudo <;> cases (D.par p).esNudo <;>
    simp only [cargaAtomo, cargaEscala, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, norm_one, one_mul, abs_neg, le_refl, hd.2]

def terminoAbierto : Paquete :=
  escalaPaq (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T : ℝ) : ℂ)
    (cruzaPaq (prodPaq (fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2))
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)))

theorem cargaTermino (hd : Dominados X) :
    carga (terminoAbierto X D pos lam mu) ≤
      |(∏ i, T.x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
        D.pesoMarca T * ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp| := by
  have h1 : (∏ i : Fin D.q, carga (X.sitio (D.dirs i) (pos i).1 (pos i).2)) ≤
      |∏ i, T.x (pos i).1 (pos i).2| := by
    rw [abs_prod]
    exact prod_le_prod (fun _ _ => cargaNN _) (fun _ _ => hd.1 _ _ _)
  have h2 : (∏ p : D.primeros, carga (parAbierto X D pos lam mu p)) ≤
      |∏ pp ∈ D.primeros, D.entrada T pos lam mu pp| := by
    rw [abs_prod, ← prod_attach D.primeros (fun p => |D.entrada T pos lam mu p|), ← univ_eq_attach]
    exact prod_le_prod (fun _ _ => cargaNN _) (fun p _ => cargaPar X D pos lam mu hd p)
  unfold terminoAbierto
  rw [cargaEscala, cargaCruza, cargaProd, cargaProd, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
    (prod_nonneg fun _ _ => cargaNN _) (abs_nonneg _)) (abs_nonneg _)).trans ?_
  rw [← abs_mul, ← abs_mul]
  exact le_of_eq (congrArg abs (by ring))

def redAbierta : Paquete :=
  escalaPaq ((1 / ((D.q.factorial : ℝ)*D.m.factorial) : ℝ) : ℂ)
    (unePaq (univ : Finset (Fin D.q → Fin T.n × Fin T.n)) fun p =>
      unePaq (Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ))) fun l =>
        unePaq (D.lineasMarca T) fun u => terminoAbierto X D p l u)

/-- Reutilización de las tres sumas de asignaciones de ReinasCoste.
El término que se introduce en ct_triple es positivo y domina incluso las
selecciones de aperturas por grados. -/
theorem cargaRedPrevia (hv : D.Valido) {K : ℝ} (hK : 1 ≤ K)
    (hT : Acotado K T) (hd : Dominados X) :
    carga (redAbierta X D) ≤
      (K ^ (D.q + D.k + 1 + D.f + (2*D.q - D.rango))) * T.s ^ (-D.coste) := by
  let PN := |∏ κ : Fin D.m, pesoNudo (D.puertos κ)|
  have hs : 0 < T.s := one_pos.trans_le hT.1
  have hK0 := zero_le_one.trans hK
  have hp : 0 ≤ K/T.s := div_nonneg hK0 hs.le
  have hq : 0 ≤ K*T.s := mul_nonneg hK0 hs.le
  have hPN : PN ≤ 1 := by
    unfold PN
    rw [abs_prod]
    apply prod_le_one (fun _ _ => abs_nonneg _)
    intro κ _
    let l := D.puertos κ
    have hnum : ((l-1).factorial : ℝ) ≤ (l.factorial:ℝ) :=
      by exact_mod_cast Nat.factorial_le (Nat.sub_le l 1)
    unfold pesoNudo
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hnum (by positivity)
  have hi : ∀ {P : Prop} {d : Decidable P}, 0 ≤ @ite ℝ P d 1 0 :=
    fun {P d} => by split_ifs <;> norm_num
  have key := ct_triple (univ : Finset (Fin D.q → Fin T.n × Fin T.n))
    (fun _ => Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)))
    (fun _ _ => D.lineasMarca T) (fun p l u => carga (terminoAbierto X D p l u))
    (fun p => if ct_S D p then 1 else 0)
    (fun p l => ∏ κ, if ct_N D p κ (l κ) then (1 : ℝ) else 0)
    (fun p l u => |D.pesoMarca T| * if ct_M D T p l u then 1 else 0)
    ((K / T.s) ^ D.q * PN * (K / T.s) ^ D.k)
    ((K * T.s) ^ (2 * D.q - D.rango)) ((K * T.s) ^ D.f)
    (K * T.s ^ (-(D.xb : ℤ)))
    (mul_nonneg (mul_nonneg (pow_nonneg hp _) (abs_nonneg _)) (pow_nonneg hp _))
    (fun _ => hi) (fun _ _ => prod_nonneg fun _ _ => hi)
    (fun p l u => by
      rw [abs_of_nonneg (cargaNN _)]
      exact (cargaTermino X D p l u hd).trans (ct_termino hv T hT hK0 p l u))
    (ct_suma_mu hv hK T hT) (ct_suma_lam D T hT) (ct_suma_pos D T hT)
    (mul_nonneg hK0 (zpow_nonneg hs.le _)) (pow_nonneg hq _)
  have fac : 1 / ((D.q.factorial:ℝ)*D.m.factorial) ≤ 1 := by
    have h1 : 1 ≤ (D.q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos D.q
    have h2 : 1 ≤ (D.m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos D.m
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le h1 h2) (by positivity)
  unfold redAbierta
  rw [cargaEscala, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (cargaNN _) fac).trans ?_
  simp only [cargaUne]
  refine ((le_abs_self _).trans key).trans ?_
  have e1 (q : ℕ) : (K/T.s)^q = K^q * T.s^(-(q:ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e2 : (K * T.s) ^ D.f = K ^ D.f * T.s ^ (D.f : ℤ) := by
    rw [mul_pow, zpow_natCast]
  have e3 : (K * T.s) ^ (2 * D.q - D.rango) =
      K ^ (2 * D.q - D.rango) * T.s ^ (2 * (D.q : ℤ) - D.rango) := by
    rw [mul_pow, ← zpow_natCast T.s]
    congr 2
    have := ct_rango_le D
    push_cast [this]
    ring
  calc
    _ = PN * (K ^ (D.q + D.k + 1 + D.f + (2*D.q - D.rango)) * T.s ^ (-D.coste)) := by
      rw [e1, e1, e2, e3, ← escala D T.s hs.ne']
      simp only [pow_add, pow_one]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hPN

theorem cargaRed (hv : D.Valido) (hc : D.Conexo) {j : ℕ} (hj : 0 < j)
    (hcoste : D.coste = (j:ℤ)) {K : ℝ} (hK : 1 ≤ K) (hT : Acotado K T)
    (hd : Dominados X) : carga (redAbierta X D) ≤ (K^18)^j / T.s^j := by
  have ⟨hq,hk⟩ := tamanoFinal D hv hc (by omega)
  have he : D.q + D.k + 1 + D.f + (2 * D.q - D.rango) ≤ 18 * j := by omega
  have hs : 0 ≤ T.s := zero_le_one.trans hT.1
  refine (cargaRedPrevia X D hv hK hT hd).trans ?_
  rw [hcoste, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hK he) (pow_nonneg hs _)

end

abbrev GradosRed {T : Tablero} (X : Campos T) :=
  ∀ D : Diagrama, (redAbierta X D).indice → ℕ × ℕ

def redes {T : Tablero} (X : Campos T) (d : GradosRed X) (S : Finset Diagrama) : Serie2 :=
  fun a g => ∑ D ∈ S, porGrados (redAbierta X D) (d D) a g

/-- Cota uniforme con constante K^18 por unidad de coste. No se
necesita cobrar otra vez los factoriales de los nudos. -/
theorem asignacionesFisicas {T : Tablero} {K : ℝ} (X : Campos T) (d : GradosRed X)
    (hK : 1 ≤ K) (hT : Acotado K T) (hd : Dominados X)
    (N G j : ℕ) (hj : 0 < j) (S : Finset Diagrama)
    (hS : ∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j:ℤ)) :
    Asignaciones N G j (K^18) T.s (redes X d S) := by
  refine ⟨S, fun D => porGrados (redAbierta X D) (d D), hS, ?_, rfl⟩
  intro D h
  obtain ⟨hv,hc,hj'⟩ := hS D h
  refine ((precioPorGrados N G _ _).trans (cargaRed X D hv hc hj hj' hK hT hd)).trans ?_
  have hf : 1 ≤ (factNudos D : ℝ) := by
    have hfp : 0 < factNudos D := prod_pos (fun _ _ => Nat.factorial_pos _)
    exact_mod_cast hfp
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right
    (pow_nonneg (pow_nonneg (zero_le_one.trans hK) _) _) hf)
      (pow_nonneg (zero_le_one.trans hT.1) _)

/-- Los dos inventarios son los mismos que en el valor escalar. En coste cero
se deja un término adicional libre en la parte sin marca para los ciclos
puramente cuadráticos, que pertenecen al determinante. -/
def sinMarca {T : Tablero} (X : Campos T) (d : GradosRed X) (ciclos : Serie2) (j : ℕ) :
    Serie2 := fun a g =>
  redes X d (sumasFinitas j T).1.choose a g + if j = 0 then ciclos a g else 0

def conMarca {T : Tablero} (X : Campos T) (d : GradosRed X) (j : ℕ) : Serie2 :=
  redes X d (sumasFinitas j T).2.choose

theorem huFisica {T : Tablero} {K : ℝ} (X : Campos T) (d : GradosRed X)
    (ciclos : Serie2) (hK : 1 ≤ K) (hT : Acotado K T) (hd : Dominados X)
    (N G j : ℕ) (hj : 0 < j) :
    Asignaciones N G j (K^18) T.s (sinMarca X d ciclos j) ∧
    Asignaciones N G j (K^18) T.s (conMarca X d j) := by
  have h0 : sinMarca X d ciclos j = redes X d (sumasFinitas j T).1.choose := by
    funext a g
    simp [sinMarca, hj.ne']
  rw [h0, conMarca]
  constructor
  · apply asignacionesFisicas X d hK hT hd N G j hj
    intro D h
    obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j T).1.choose_spec.1 D).mp h
    exact ⟨hv,hc,he⟩
  · apply asignacionesFisicas X d hK hT hd N G j hj
    intro D h
    obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j T).2.choose_spec.1 D).mp h
    exact ⟨hv,hc,he⟩

/-- Para una potencia de z fijada, la suma de los grados recupera la
evaluación sin separar los grados. No se exige positividad. -/
theorem evaluaPorGrado (P : Paquete) (d : P.indice → ℕ × ℕ)
    (a : ℕ) (G : Finset ℕ) (h : ∀ i ∈ P.claves, (d i).1 = a → (d i).2 ∈ G) :
    (∑ g ∈ G, porGrados P d a g) =
      ∑ i ∈ P.claves with (d i).1 = a, P.peso i := by
  have hm : ∀ i ∈ P.claves.filter (fun i => (d i).1 = a), (d i).2 ∈ G :=
    fun i hi => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [← sum_fiberwise_of_maps_to hm P.peso]
  apply sum_congr rfl
  intro g _
  unfold porGrados
  rw [filter_filter]
  exact sum_congr (filter_congr (fun i _ => Prod.ext_iff)) (fun _ _ => rfl)

/-- Los dos índices se leen en momentos diferentes de la misma apertura.
P, f₀ y las dos cuentas de marca se leen antes de comprimir los caminos,
mientras que k y el rango son los del diagrama comprimido. -/
def Rastro (D : Diagrama) (a g : ℕ) : Prop :=
  (D.coste = 0 ∧ g = 0) ∨
  (0 < D.coste ∧ ∃ P l f₀ xb xd : ℕ, xb + xd = D.xb + D.xd ∧
    D.q + l ≤ a ∧ P ≤ D.k + l ∧ D.k ≤ P + l ∧
    g + f₀ = P + xb ∧ 3*f₀ + xd ≤ 2*P + xb)

theorem limitesRastro {D : Diagrama} (hv : D.Valido) (hc : D.Conexo)
    {a g j : ℕ} (hj : D.coste = (j:ℤ)) (h : Rastro D a g) :
    g ≤ a + 5*j ∧ j ≤ a + 3*g := by
  rcases h with ⟨h,h0⟩ | ⟨h,P,l,f,xb,xd,hx,hq,hP,hk,hg,hf⟩
  · omega
  have h1 := (tamanoFinal D hv hc (by omega)).2
  have h2 := ct_rango_le D
  have h3 : j ≤ D.q + D.k + D.xb := by
    unfold Diagrama.coste at hj
    omega
  omega

/-- Condición de inventario sólo para aperturas de peso no nulo. -/
def Registradas {T : Tablero} (X : Campos T) (d : GradosRed X) : Prop :=
  ∀ D, D.Valido → D.Conexo → ∀ i ∈ (redAbierta X D).claves,
    (redAbierta X D).peso i ≠ 0 → Rastro D (d D i).1 (d D i).2

def CabeEn (j : ℕ) (X : Serie2) : Prop :=
  ∀ a g, X a g ≠ 0 → g ≤ a + 5*j ∧ j ≤ a + 3*g

theorem cabeRed {T : Tablero} {X : Campos T} {d : GradosRed X}
    (hr : Registradas X d) (j : ℕ) (S : Finset Diagrama)
    (hS : ∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j:ℤ)) :
    CabeEn j (redes X d S) := by
  intro a g hn
  unfold redes at hn
  obtain ⟨D,hD,hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hv,hc,hj⟩ := hS D hD
  unfold porGrados at hp
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  have h := hr D hv hc i hi' hne
  rw [he] at h
  exact limitesRastro hv hc hj h

theorem cabeConv {i j : ℕ} {X Y : Serie2}
    (hx : CabeEn i X) (hy : CabeEn j Y) : CabeEn (i+j) (conv X Y) := by
  intro a g hn
  unfold conv at hn
  obtain ⟨b,hb,hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨l,hl,hne⟩ := exists_ne_zero_of_sum_ne_zero hp
  have h1 := hx b l (left_ne_zero_of_mul hne)
  have h2 := hy (a-b) (g-l) (right_ne_zero_of_mul hne)
  rw [mem_range] at hb hl
  omega

theorem cabeLista {V : ℕ → Serie2} (hv : ∀ j, CabeEn j (V j)) (L : List ℕ) :
    CabeEn L.sum (prodMarcas V L) := by
  induction L with
  | nil =>
    intro a g h
    by_cases t : a = 0 ∧ g = 0
    · simp [t.1, t.2]
    · simp [prodMarcas, t] at h
  | cons i L ih =>
    rw [List.sum_cons, prodMarcas]
    exact cabeConv (hv i) ih

theorem cabeMarca {A V : ℕ → Serie2} (hA : ∀ j, CabeEn j (A j))
    (hV : ∀ j, CabeEn j (V j)) (j : ℕ) : CabeEn j (marca A V j) := by
  intro a g hn
  by_contra h
  apply hn
  unfold marca
  have h0 : A j a g = 0 := Classical.byContradiction fun hne => h (hA j a g hne)
  rw [h0, zero_add]
  apply sum_eq_zero
  intro v _
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨L,hl,rfl⟩ := List.mem_map.mp hz
  by_contra hne
  have ht := cabeLista hV L a g hne
  rw [ct_comp_suma v j L hl] at ht
  exact h ht

theorem soporteFisico {T : Tablero} (X : Campos T) (d : GradosRed X) (ciclos : Serie2)
    (hr : Registradas X d) (h0 : ∀ a g, ciclos a g ≠ 0 → g ≤ a) (N : ℕ) :
    SoporteAbierto N (marca (sinMarca X d ciclos) (conMarca X d)) := by
  have hU : ∀ j, CabeEn j (sinMarca X d ciclos j) := by
    intro j a g hn
    have hh := cabeRed hr j (sumasFinitas j T).1.choose (by
      intro D hD
      obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j T).1.choose_spec.1 D).mp hD
      exact ⟨hv,hc,he⟩)
    by_cases he : redes X d (sumasFinitas j T).1.choose a g = 0
    · by_cases hj : j = 0
      · subst j
        simp [sinMarca, he] at hn
        have := h0 a g hn
        omega
      · simp [sinMarca, he, hj] at hn
    · exact hh a g he
  have hV : ∀ j, CabeEn j (conMarca X d j) := by
    intro j
    apply cabeRed hr
    intro D hD
    obtain ⟨hv,hc,_,he⟩ := ((sumasFinitas j T).2.choose_spec.1 D).mp hD
    exact ⟨hv,hc,he⟩
  exact fun a _ j g hn => cabeMarca hU hV j (a+1) g hn

end
end ReinasExtraccion
