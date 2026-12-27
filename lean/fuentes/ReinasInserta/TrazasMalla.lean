import ReinasInserta.Trazas

namespace ReinasInserta
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo ReinasTasas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n : ℕ}

/-- Cruces de las dos respuestas, con las vacancias de v y w. -/
def cruceUno (n : ℕ) (v : VectorR n) : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ :=
  Matrix.of (cruce (inc n (raiz n)) univ (v + aporte1 n))

def cruceDos (n : ℕ) (v w : VectorR n) : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ :=
  Matrix.of (cruce (inc n (raiz n)) univ (w + aporte2 (n:=n) v))

def giroUno (n : ℕ) := (gramCero n)⁻¹ * cruceUno n (vM n)
def giroDos (n : ℕ) := (gramCero n)⁻¹ * cruceDos n (vM n) (wM n)

theorem gramRegular (hd : 0 < detFis n) : (gramCero n).det ≠ 0 := by
  unfold gramCero
  rw [familiaRaiz,mul_zero]
  exact hd.ne'

theorem filasTrazas (hd : 0 < detFis n) :
    let D := dFija n (vM n) (wM n)
    estaticaUno n = mediaFija polUno n + D.uno/(4*(n:ℝ)) +
      ((giroUno n).trace - D.base)/2 ∧
    estaticaDos n = mediaFija polDos n + D.dos/(12*(n:ℝ)) +
      ((giroDos n).trace - (giroUno n * giroUno n).trace - D.uno)/4 := by
  let T := determinanteT (matrizFija n (vM n) (wM n))
  have h : T.uno / T.base = (giroUno n).trace ∧
      T.dos / T.base - (T.uno / T.base)^2 =
      (giroDos n).trace - (giroUno n * giroUno n).trace :=
    dosTrazas (gramCero n) (cruceUno n (vM n)) (cruceDos n (vM n) (wM n)) (gramRegular hd)
  unfold T at h
  constructor
  · simp only [estaticaUno,fijoUno,h.1,← add_assoc]
  · simp only [estaticaDos,fijoDos,h.2,← add_assoc]

/-- Al ponderar por n la primera fila, D.uno/4 desaparece por
completo. No hace falta conocer su límite ni introducir dos errores. -/
def sumaTrazas (n : ℕ) : ℝ :=
  let D := dFija n (vM n) (wM n)
  (n:ℝ)*mediaFija polUno n + mediaFija polDos n + D.dos/(12*(n:ℝ)) +
    (n:ℝ)*((giroUno n).trace - D.base)/2 +
    ((giroDos n).trace - (giroUno n * giroUno n).trace)/4

theorem cancelaFilas (hn : 0 < n) (hd : 0 < detFis n) : sumaM n = sumaTrazas n := by
  obtain ⟨h₁,h₂⟩ := filasTrazas hd
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [sumaM,h₁,h₂,sumaTrazas]
  field_simp
  ring

theorem sumaTrazasEventual : sumaM =ᶠ[atTop] sumaTrazas := by
  filter_upwards [eventually_ge_atTop 1,detFisPos] with n hn hd
  exact cancelaFilas hn hd

def MallaTrazas : Prop :=
  ∃ a b : ℝ, Tendsto (fun n : ℕ => sumaTrazas n - (n:ℝ)*a) atTop (𝓝 b)

theorem mallaTrazasIff : MallaUnida ↔ MallaTrazas := by
  rw [unidaIff]
  unfold MallaTrazas Afin
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply tendsto_congr'
  filter_upwards [sumaTrazasEventual] with n hn
  rw [hn]

/-- Normalización por columnas. En la convención de derivadas de Trio,
el factor dos está en el término cruzado de la segunda fila. -/
def diagonalUno (n : ℕ) := Matrix.diagonal fun i => (datoLinea n (vM n) (wM n) i).base

def diagonalDos (n : ℕ) := Matrix.diagonal fun i : Fin (raiz n).card =>
  ∑ a ∈ vecinosM n i, aporte2 (n:=n) (vM n) a

def kUno (n : ℕ) := cruceUno n (vM n) - gramCero n * diagonalUno n

def kDos (n : ℕ) := cruceDos n (vM n) (wM n) - gramCero n * diagonalDos n -
  (2:ℝ) • (kUno n * diagonalUno n)

def normalUno (n : ℕ) := (gramCero n)⁻¹ * kUno n
def normalDos (n : ℕ) := (gramCero n)⁻¹ * kDos n

theorem trazasDiagonales (n : ℕ) :
    let D := dFija n (vM n) (wM n)
    D.base = (diagonalUno n).trace ∧
      D.uno = (diagonalDos n).trace - (diagonalUno n * diagonalUno n).trace := by
  constructor <;> simp [diagonalUno,diagonalDos,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
    dFija,datoLinea,pow_two,sum_sub_distrib]

theorem normalizaGiros (hd : 0 < detFis n) :
    normalUno n = giroUno n - diagonalUno n ∧
    normalDos n = giroDos n - diagonalDos n - (2:ℝ) • (normalUno n * diagonalUno n) := by
  have h := Matrix.nonsing_inv_mul (gramCero n) (isUnit_iff_ne_zero.mpr (gramRegular hd))
  constructor
  · rw [normalUno,giroUno,kUno,Matrix.mul_sub,← Matrix.mul_assoc,h,Matrix.one_mul]
  · rw [normalDos,giroDos,kDos,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc,h,
      Matrix.one_mul,Matrix.mul_smul,← Matrix.mul_assoc,normalUno]

/-- En el producto ordenado de grado dos sólo se permutan factores
dentro de una traza. La igualdad no presupone conmutación matricial. -/
theorem trazasNormales (hd : 0 < detFis n) :
    let D := dFija n (vM n) (wM n)
    (normalUno n).trace = (giroUno n).trace - D.base ∧
      (normalDos n).trace - (normalUno n * normalUno n).trace =
        (giroDos n).trace - (giroUno n * giroUno n).trace - D.uno := by
  obtain ⟨h₁,h₂⟩ := normalizaGiros hd
  obtain ⟨d₁,d₂⟩ := trazasDiagonales n
  constructor
  · rw [h₁,Matrix.trace_sub,d₁]
  · rw [h₂,h₁,d₂]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      Matrix.trace_mul_comm (diagonalUno n) (giroUno n)]
    ring

/-- Versión de las dos filas con incrementos normalizados. -/
theorem filasNormales (hd : 0 < detFis n) :
    let D := dFija n (vM n) (wM n)
    estaticaUno n = mediaFija polUno n + D.uno/(4*(n:ℝ)) + (normalUno n).trace/2 ∧
    estaticaDos n = mediaFija polDos n + D.dos/(12*(n:ℝ)) +
      ((normalDos n).trace - (normalUno n * normalUno n).trace)/4 := by
  obtain ⟨h₁,h₂⟩ := trazasNormales hd
  rw [h₁,h₂]
  exact filasTrazas hd

/-- Peso de la corrección de rango uno. Sólo sobrevive en las líneas
axiales y su suma es exactamente uno. -/
def pesoCalibre (n : ℕ) (i : Fin (raiz n).card) : ℝ :=
  polar n (raiz n) i ^ 2 / (2*(n:ℝ))

theorem pesoAxial (n : ℕ) (i : Fin (raiz n).card) :
    pesoCalibre n i =
      if (indiceRaiz n i).val.1 = .R ∨ (indiceRaiz n i).val.1 = .C
      then 1 / (2*(n:ℝ)) else 0 := by
  rw [pesoCalibre,polarSigno]
  cases (indiceRaiz n i).val.1 <;> simp [ReinasCoste.signoAx]

theorem masaCalibre (hn : 0 < n) : ∑ i, pesoCalibre n i = 1 := by
  unfold pesoCalibre
  rw [← sum_div,polarRaiz,div_self (by positivity)]

theorem diagonalesCruce (hn : 128 ≤ n) (hd : 0 < detFis n) (i : Fin (raiz n).card) :
    gramCero n i i = 1 + pesoCalibre n i ∧
    cruceUno n (vM n) i i = diagonalUno n i i ∧
    cruceDos n (vM n) (wM n) i i = diagonalDos n i i := by
  have hP : EsProyector n (familiaRaiz n 0) (proyM n) := by
    obtain ⟨P,hP⟩ := proyectorRaiz (by omega) (perfilOrigen hn) hd rfl
    rw [unicaProyeccion hn hd hP]
    exact hP
  have hv : Tangente (vM n) := (hP (fuenteUno n)).1
  have hw : Tangente (wM n) := (hP (fuenteDos n (vM n))).1
  have hq : ∑ a ∈ vecinosM n i, familiaRaiz n 0 a = 1 :=
    (perfilOrigen hn).eq i (mem_univ _)
  unfold vecinosM at hq
  constructor
  · simp only [gramCero,Matrix.of_apply,corregida,cruce,and_self,hq,polarRaiz,pesoCalibre]
    rw [pow_two]
  · constructor <;> simp [cruceUno,cruceDos,cruce,sum_add_distrib,hv i,hw i,diagonalUno,
      diagonalDos,datoLinea,vecinosM]

/-- La diagonal de los incrementos normalizados se reduce al calibre.
El resultado se obtiene línea por línea antes de tomar trazas. -/
theorem diagonalesK (hn : 128 ≤ n) (hd : 0 < detFis n) (i : Fin (raiz n).card) :
    kUno n i i = pesoCalibre n i * (-diagonalUno n i i) ∧
    kDos n i i = pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i) := by
  obtain ⟨h,h₁,h₂⟩ := diagonalesCruce hn hd i
  have hu : kUno n i i = pesoCalibre n i * (-diagonalUno n i i) := by
    rw [kUno,Matrix.sub_apply,h₁]
    unfold diagonalUno
    rw [Matrix.mul_diagonal,Matrix.diagonal_apply_eq,h]
    ring
  refine ⟨hu,?_⟩
  rw [kDos,Matrix.sub_apply,Matrix.sub_apply,h₂,Matrix.smul_apply,smul_eq_mul]
  have hv : (kUno n * diagonalUno n) i i = kUno n i i * diagonalUno n i i := by
    unfold diagonalUno
    rw [Matrix.mul_diagonal,Matrix.diagonal_apply_eq]
  rw [hv,hu]
  unfold diagonalDos
  rw [Matrix.mul_diagonal,Matrix.diagonal_apply_eq,h]
  ring

theorem trazasSimples (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (kUno n).trace = ∑ i, pesoCalibre n i * (-diagonalUno n i i) ∧
    (kDos n).trace = ∑ i, pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i) :=
  ⟨sum_congr rfl fun i _ => (diagonalesK hn hd i).1,
   sum_congr rfl fun i _ => (diagonalesK hn hd i).2⟩

/-- Parte del resolvente que queda al separar la identidad. -/
def restoGram (n : ℕ) := (gramCero n)⁻¹ - 1

/-- El residuo coincide con Π menos el campo de la máscara. Esto permite
usar el mismo campo que en las estimaciones de lazos de la raíz. -/
theorem restoEnCampo (n : ℕ) :
    restoGram n = matrizPi n (raiz n) -
      matrizCampo n (raiz n) (masaPoisson n (raiz n)) := by
  have hmass : (fun e => masaPoisson n (raiz n) (enumera (atomos n (raiz n)) e)) =
      puntoEscala n (raiz n) 0 := funext (fp_pesoEnumera n (raiz n) _)
  have hW : gramCero n = matrizW n (raiz n) (masaPoisson n (raiz n)) := by
    rw [gramCero,matrizW,hmass,familiaRaiz,mul_zero]
  rw [restoGram,hW,matrizCampo]
  abel

/-- Se conservan también los pares con i = j. -/
def pares (n : ℕ) (Y Z : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ) :=
  ∑ i, ∑ j, Y i j * Z j i

theorem descomponeTraza (n : ℕ) (Y : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ) :
    ((gramCero n)⁻¹ * Y).trace = Y.trace + pares n (restoGram n) Y := by
  have h : pares n (restoGram n) Y = (restoGram n * Y).trace := rfl
  rw [h,restoGram,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub]
  ring

def sumaPares (n : ℕ) : ℝ :=
  let D := dFija n (vM n) (wM n)
  let a := ∑ i, pesoCalibre n i * (-diagonalUno n i i)
  let b := ∑ i, pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i)
  (n:ℝ)*mediaFija polUno n + mediaFija polDos n + D.uno/4 + D.dos/(12*(n:ℝ)) +
    (n:ℝ)*(a + pares n (restoGram n) (kUno n))/2 +
    (b + pares n (restoGram n) (kDos n) - pares n (normalUno n) (normalUno n))/4

/-- Reducción de la suma conjunta a casillas, líneas y pares de líneas.
En el primer orden figura sólo una diagonal de calibre y un producto. -/
theorem sumaPorPares (hn : 128 ≤ n) (hd : 0 < detFis n) : sumaM n = sumaPares n := by
  obtain ⟨h₁,h₂⟩ := filasNormales hd
  obtain ⟨s₁,s₂⟩ := trazasSimples hn hd
  have t₁ : (normalUno n).trace = (kUno n).trace + pares n (restoGram n) (kUno n) :=
    descomponeTraza n (kUno n)
  have t₂ : (normalDos n).trace = (kDos n).trace + pares n (restoGram n) (kDos n) :=
    descomponeTraza n (kDos n)
  have t₃ : (normalUno n * normalUno n).trace = pares n (normalUno n) (normalUno n) := rfl
  have h0 : (n:ℝ) ≠ 0 := by positivity
  simp only [sumaM,h₁,h₂,t₁,t₂,t₃,s₁,s₂,sumaPares]
  field_simp
  ring

def MallaPares : Prop :=
  ∃ a b : ℝ, Tendsto (fun n : ℕ => sumaPares n - (n:ℝ)*a) atTop (𝓝 b)

theorem mallaParesIff : MallaUnida ↔ MallaPares := by
  rw [unidaIff]
  unfold MallaPares Afin
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  rw [sumaPorPares hn hd]

end
end ReinasInserta
