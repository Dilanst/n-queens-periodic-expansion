import ReinasMalla.EstacionariasA
import ReinasMalla.Nucleos

/-! # De los índices de la raíz a etiquetas enteras, para n fijo

Una casilla (i, j) es el átomo `atomoCeldaV (i,j)` y un índice de línea i es la etiqueta `clave i`. Aquí se
escriben con etiquetas los márgenes de una función de casillas, la lectura en una casilla, las matrices sobre
los índices de línea y la matriz `matrizR n t`. -/
namespace ReinasMalla
open Finset Filter Topology ReinasCoste ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasComponentes (atomoCeldaV soporteCeldaV sumaCeldasV)
open ReinasC2Cierre.Celdas (clave familia esLinea cuatroFamilias)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ}

/-! ## Casillas y líneas -/

theorem es_enLinea (e : Fin n × Fin n) (i : Fin (raiz n).card) :
    i ∈ inc n (raiz n) (atomoCeldaV e) ↔ (clave i).2 = idx (clave i).1 e.1 e.2 := by
  rw [reduce_mem,soporteCeldaV,claveLinea]
  constructor
  · intro h; exact congrArg Prod.snd h
  · intro h; exact Prod.ext rfl h

theorem es_cardCelda (e : Fin n × Fin n) : (inc n (raiz n) (atomoCeldaV e)).card = 4 :=
  (ReinasTrayecto.soporte n (raiz n) _).2.2.mpr ⟨e.1,e.2,soporteCeldaV e⟩

/-- Suma de una tabla en la línea de familia F y etiqueta v. -/
def es_linea (n : ℕ) (T : Fin n → Fin n → ℝ) (F : Fam) (v : ℤ) : ℝ :=
  ∑ e : Fin n × Fin n, if v = idx F e.1 e.2 then T e.1 e.2 else 0

/-- La tabla de una función de átomos. -/
def es_celdas (x : VectorR n) (i j : Fin n) : ℝ := x (atomoCeldaV (i,j))

/-- El margen de una función nula en las vacantes. -/
theorem es_margen {x : VectorR n} (hx : ∀ a, (inc n (raiz n) a).card ≠ 4 → x a = 0) (i : Fin (raiz n).card) :
    ReinasMascara.margen (inc n (raiz n)) univ x i = es_linea n (es_celdas x) (clave i).1 (clave i).2 := by
  unfold ReinasMascara.margen es_linea
  rw [sum_filter]
  have h : (∑ a, if i ∈ inc n (raiz n) a then x a else 0) =
      ∑ a ∈ interiorT n, if i ∈ inc n (raiz n) a then x a else 0 := by
    refine (sum_subset (subset_univ _) fun a _ ha => ?_).symm
    have : (inc n (raiz n) a).card ≠ 4 := fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hx a this,ite_self]
  rw [h,sumaCeldasV]
  exact sum_congr rfl fun e _ => if_congr (es_enLinea e i) rfl rfl

/-- Lectura en una casilla: una etiqueta por familia. -/
theorem es_lectura (W : Fam × ℤ → ℝ) (e : Fin n × Fin n) :
    ReinasMascara.lectura (inc n (raiz n)) (fun i => W (clave i)) (atomoCeldaV e) =
      ∑ F, W (F,idx F e.1 e.2) := by
  rw [← cuatroFamilias e fun F => W (F,idx F e.1 e.2)]
  exact sum_congr rfl fun i hi => congrArg W (esLinea e hi)

/-! ## Matrices sobre las líneas -/

/-- Una matriz de la raíz, en las líneas físicas. -/
def es_fis (B : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  if h : 0 < n then B.submatrix (equivRaiz h).symm (equivRaiz h).symm else 0

variable {B C : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ}

theorem es_fisClave (hn : 0 < n) (i j : Fin (raiz n).card) :
    nucleoDe (es_fis B) (clave i) (clave j) = B i j := by
  have hi : clave i ∈ todasFis n := (equivRaiz hn i).2
  have hj : clave j ∈ todasFis n := (equivRaiz hn j).2
  unfold nucleoDe es_fis
  rw [dif_pos ⟨hi,hj⟩,dif_pos hn,Matrix.submatrix_apply]
  have e (k : Fin (raiz n).card) (h : clave k ∈ todasFis n) : (equivRaiz hn).symm ⟨clave k,h⟩ = k :=
    (equivRaiz hn).symm_apply_apply k
  rw [e,e]

theorem es_fisPor : es_fis (B * C) = es_fis B * es_fis C := by
  unfold es_fis
  by_cases h : 0 < n
  · simp only [dif_pos h]
    exact (Matrix.submatrix_mul_equiv B C _ _ _).symm
  · simp [dif_neg h]

theorem es_fisMenos : es_fis (-B) = -es_fis B := by
  unfold es_fis
  by_cases h : 0 < n
  · simp only [dif_pos h]; rfl
  · simp [dif_neg h]

theorem es_sumaIndices (hn : 0 < n) (g : Fam × ℤ → ℝ) :
    ∑ i : Fin (raiz n).card, g (clave i) = ∑ F, ∑ v ∈ lineasFis n F, g (F,v) := by
  rw [← sumaLineas]
  exact (equivRaiz hn).sum_comp fun j => g j.val

theorem es_traza (hn : 0 < n) :
    B.trace = ∑ F, ∑ v ∈ lineasFis n F, nucleoDe (es_fis B) (F,v) (F,v) := by
  rw [← es_sumaIndices hn fun l => nucleoDe (es_fis B) l l]
  exact sum_congr rfl fun i _ => (es_fisClave hn i i).symm

/-- La derivada pasa a los núcleos. -/
theorem es_fisPrima (M : ℝ → Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ) (t : ℝ) (l l' : Fam × ℤ) :
    nucleoDe (es_fis (es_prima M t)) l l' = deriv (fun s => nucleoDe (es_fis (M s)) l l') t := by
  unfold nucleoDe es_fis
  by_cases h : l ∈ todasFis n ∧ l' ∈ todasFis n
  · simp only [dif_pos h]
    by_cases hn : 0 < n
    · simp only [dif_pos hn]; rfl
    · simp [dif_neg hn]
  · simp [dif_neg h]

theorem es_fisAnalitica {M : ℝ → Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) (l l' : Fam × ℤ) :
    AnalyticAt ℝ (fun t => nucleoDe (es_fis (M t)) l l') 0 := by
  unfold nucleoDe es_fis
  by_cases hl : l ∈ todasFis n ∧ l' ∈ todasFis n
  · simp only [dif_pos hl]
    by_cases hn : 0 < n
    · simp only [dif_pos hn]; exact h _ _
    · simp only [dif_neg hn]; exact analyticAt_const
  · simp only [dif_neg hl]; exact analyticAt_const

/-- Producto de una matriz por un margen, con etiquetas. -/
theorem es_matrizVector (hn : 0 < n) (w : Fam × ℤ → ℝ) (i : Fin (raiz n).card) :
    B.mulVec (fun j => w (clave j)) i =
      ∑ F, ∑ v ∈ lineasFis n F, nucleoDe (es_fis B) (clave i) (F,v) * w (F,v) := by
  rw [← es_sumaIndices hn fun l => nucleoDe (es_fis B) (clave i) l * w l]
  change ∑ j, B i j * w (clave j) = _
  exact sum_congr rfl fun j _ => by rw [es_fisClave hn]

/-! ## La matriz corregida -/

/-- Fuera de la diagonal sólo cuentan las casillas. -/
theorem es_cruceFuera (x : VectorR n) {a b : Fin (raiz n).card} (h : a ≠ b) :
    ReinasMascara.cruce (inc n (raiz n)) univ x a b = cruceFis n (es_celdas x) (clave a) (clave b) := by
  rw [cruceSuma x a b h,cruceFis]
  have hp (e : Fin n × Fin n) : pesoAtomos n (raiz n) x (ReinasMascara.cuatro e.1 e.2) = x (atomoCeldaV e) := by
    rw [← soporteCeldaV e,fp_pesoEnumera]
  have hc (i : Fin (raiz n).card) (e : Fin n × Fin n) :
      enumera (raiz n) i ∈ ReinasMascara.cuatro e.1 e.2 ↔ clave i = lineaC n (clave i).1 e := claveLinea _ e
  split_ifs with hF
  · refine sum_eq_zero fun e _ => if_neg ?_
    rintro ⟨ha,hb⟩
    refine h (enum_iny (raiz n) (lineaIny n ?_))
    exact ((hc a e).mp ha).trans ((congrArg (fun F => lineaC n F e) hF).trans ((hc b e).mp hb).symm)
  · refine sum_congr rfl fun e _ => ?_
    rw [hp e]
    simp only [hc,ReinasCoste.delta,es_celdas]
    by_cases ha : clave a = lineaC n (clave a).1 e <;> by_cases hb : clave b = lineaC n (clave b).1 e
    · rw [if_pos ⟨ha,hb⟩,if_pos ha,if_pos hb,mul_one,mul_one]
    · rw [if_neg fun h => hb h.2,if_neg hb,mul_zero]
    · rw [if_neg fun h => ha h.1,if_neg ha,mul_zero,zero_mul]
    · rw [if_neg fun h => hb h.2,if_neg hb,mul_zero]

/-- El exceso de la respuesta sobre la masa, nulo en las vacantes. -/
theorem es_excesoNulo (t : ℝ) (a : Ind n (raiz n)) (h : (inc n (raiz n) a).card ≠ 4) :
    respuestaEscala n t a - familiaRaiz n t a = 0 := by
  rw [respuestaEscala,if_neg h,sub_self]

/-- En la diagonal, uno más el exceso de la línea. -/
theorem es_cruceDiagonal {t : ℝ} (hp : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t))
    (a : Fin (raiz n).card) : ReinasMascara.cruce (inc n (raiz n)) univ (respuestaEscala n t) a a =
      1 + es_linea n (es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a)
        (clave a).1 (clave a).2 := by
  rw [← es_margen (es_excesoNulo t),ReinasMascara.margen,sum_sub_distrib]
  have h := hp.eq a (mem_univ a)
  rw [h]
  simp only [ReinasMascara.cruce,and_self]
  ring

theorem es_matriz {t : ℝ} (hp : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t)) (a b : Fin (raiz n).card) :
    matrizR n t a b = ReinasCoste.delta (clave a) (clave b) *
        (1 + es_linea n (es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a)
          (clave a).1 (clave a).2) +
      HFis n (es_celdas (respuestaEscala n t)) (clave a) (clave b) := by
  have hpi : polar n (raiz n) a * polar n (raiz n) b/(∑ k, polar n (raiz n) k^2) =
      proyFis n (clave a) (clave b) := by
    rw [polarRaiz,polarSigno,polarSigno]; rfl
  rw [matrizR,Matrix.of_apply,corregida,hpi,HFis,← add_assoc]
  congr 1
  by_cases h : a = b
  · subst h
    rw [es_cruceDiagonal hp,ReinasCoste.delta,if_pos rfl,cruceFis,if_pos rfl]
    ring
  · have hne : clave a ≠ clave b := fun e => h (enum_iny (raiz n) (lineaIny n e))
    rw [es_cruceFuera _ h,ReinasCoste.delta,if_neg hne,zero_mul,zero_add]

/-- El núcleo de `matrizR n t`. -/
theorem es_nucleoMatriz (hn : 0 < n) {t : ℝ} (hp : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t))
    (F F' : Fam) (x : Bool → ℤ) :
    nucleoDe (es_fis (matrizR n t)) (F,x false) (F',x true) = dosLineas F F' n x * (igualZ F F' n x *
        (1 + es_linea n (es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a) F (x false)) +
      HFis n (es_celdas (respuestaEscala n t)) (F,x false) (F',x true)) := by
  by_cases h : x false ∈ lineasFis n F ∧ x true ∈ lineasFis n F'
  · rw [dosUno h,one_mul]
    obtain ⟨a,ha⟩ := (equivRaiz hn).surjective ⟨(F,x false),enTodas.mpr h.1⟩
    obtain ⟨b,hb⟩ := (equivRaiz hn).surjective ⟨(F',x true),enTodas.mpr h.2⟩
    have ha' : clave a = (F,x false) := congrArg Subtype.val ha
    have hb' : clave b = (F',x true) := congrArg Subtype.val hb
    rw [← ha',← hb',es_fisClave hn,es_matriz hp,ha',hb']
    rfl
  · rw [dosCero h,zero_mul,nucleoDe,dif_neg fun h1 => h ⟨enTodas.mp h1.1,enTodas.mp h1.2⟩]

end
end ReinasMalla
