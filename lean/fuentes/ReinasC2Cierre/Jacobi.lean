import ReinasC2Cierre.Trazas

/-! Apéndice C, identidad de Jacobi de primer orden.
Se conservan las vacantes y el proyector axial durante las contracciones. -/
namespace ReinasC2Cierre.Jacobi
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Filas.Perfil
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3000
variable {n : ℕ}

def d (n : ℕ) : MatV n := matrizCampo n (raiz n) (masaPoisson n (raiz n))
def E (n : ℕ) : MatV n := matrizPi n (raiz n)
def G (n : ℕ) : MatV n := matrizV (masa n)
def B (n : ℕ) (i : LineasD n) := baseV n i - ∑ j, d n i j * baseV n j

theorem campo (n : ℕ) : d n = E n - restoGram n := by
  rw [restoEnCampo]
  unfold d E
  abel

theorem simetriaD (i j : LineasD n) : d n i j = d n j i := by
  rw [campo,Matrix.sub_apply,Matrix.sub_apply,ReinasTriple.Malla.simetria n i j]
  simp only [E,matrizPi,Matrix.of_apply,mul_comm]

theorem nula (i : LineasD n) (a : At n) :
    (∑ j ∈ inc n (raiz n) a, E n i j) = 0 := by
  have h : ∑ j ∈ inc n (raiz n) a, polar n (raiz n) j = 0 := fq_nula n _ a
  simp only [E,matrizPi,Matrix.of_apply,← sum_div,← mul_sum,h,mul_zero,zero_div]

/-- El proyector se anula sobre cualquier cruce de las incidencias. -/
theorem anula (x : VectorR n) : E n * matrizV x = 0 := by
  ext i j
  rw [← Matrix.mul_one (E n * matrizV x),puenteCruceV]
  simp [nula]

theorem proyector (hn : 0<n) : E n * E n = E n := by
  ext i j
  let f := polar n (raiz n)
  simp only [Matrix.mul_apply,E,matrizPi,Matrix.of_apply,polarRaiz]
  have ht (k : LineasD n) :
      f i * f k / (2*n) * (f k * f j / (2*n)) =
      (f i*f j / (2*n)^2) * f k^2 := by ring
  change (∑ k, f i * f k / (2*n) * (f k * f j / (2*n))) = f i * f j / (2*n)
  simp only [ht,← mul_sum]
  rw [show (∑ k, f k^2) = 2*(n:ℝ) from polarRaiz n]
  field_simp
  ring

theorem matrizFisica (n : ℕ) : gramCero n = G n + E n := rfl

theorem accionCampo (hn : 0<n) (hd : 0 < detFis n) :
    d n * G n = gramCero n - 1 := by
  have hE : E n * G n = 0 := anula _
  have hG : G n * E n = 0 := by
    ext i j
    rw [← Matrix.one_mul (G n)]
    unfold G
    rw [puenteCruceV]
    have hz (a : At n) : (∑ k ∈ inc n (raiz n) a, E n k j) = 0 := by
      have he (k : LineasD n) : E n k j = E n j k := by
        simp only [E,matrizPi,Matrix.of_apply,mul_comm]
      simp only [he,nula]
    simp [hz]
  have h₁ : gramCero n * E n = E n := by
    rw [matrizFisica,Matrix.add_mul,hG,proyector hn,zero_add]
  have hi := Matrix.nonsing_inv_mul (gramCero n) (isUnit_iff_ne_zero.mpr (gramRegular hd))
  have h₂ : (gramCero n)⁻¹ * E n = E n := by
    conv_lhs => rhs; rw [← h₁]
    rw [← Matrix.mul_assoc,hi,Matrix.one_mul]
  have hg : G n = gramCero n - E n := by rw [matrizFisica,add_sub_cancel_right]
  rw [campo,Matrix.sub_mul,hE,restoGram,hg,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,hi,h₂]
  abel

/-- Primera fórmula de Jacobi en el campo d de la máscara física. -/
theorem jacobiUno (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (normalUno n).trace = -(d n * cruceUno n (vM n)).trace := by
  have he : E n * cruceUno n (vM n) = 0 := anula _
  have hc : (cruceUno n (vM n)).trace = (diagonalUno n).trace :=
    sum_congr rfl fun i _ => (diagonalesCruce hn hd i).2.1
  rw [(normalizaGiros hd).1,giroUno,campo,Matrix.sub_mul,he,restoGram,
    Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_zero,hc]
  ring

theorem presionExacta (i : LineasD n) : presion (restoGram n) i = B n i := by
  have h : (∑ j, E n i j * baseV n j) = 0 := by
    unfold baseV
    rw [incidenciaV]
    simp [nula]
  rw [B,campo,presion]
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib,h]
  ring

theorem respuesta (a : At n) :
    vM n a = aporte1 n a - masa n a * (∑ i ∈ inc n (raiz n) a, B n i) := by
  rw [respuestaUno,ReinasTriple.Malla.comun,(fuenteJota a).2]
  simp only [presionExacta,masa,mul_sub]

/-- Sólo las entradas fuera de la diagonal. -/
def fuera (n : ℕ) : MatV n := d n - Matrix.diagonal (fun i => d n i i)

theorem valorFuera (i j : LineasD n) : fuera n i j = if i=j then 0 else d n i j := by
  by_cases h : i=j <;> simp [fuera,Matrix.diagonal_apply,h]

theorem simetriaFuera (i j : LineasD n) : fuera n i j = fuera n j i := by
  rw [valorFuera,valorFuera,simetriaD i j]
  by_cases h : i=j
  · subst j
    rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem fueraSuma (a : At n) :
    enlaceV (fuera n) a a = enlaceV (d n) a a - diagonalLeidaV (d n) a := by
  simp only [enlaceV,fuera,Matrix.sub_apply,sum_sub_distrib,diagonalLeidaV]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [Matrix.diagonal_apply,hi]

def mixta (n : ℕ) : MatV n := Matrix.diagonal (B n) * fuera n

theorem mixtaSuma (a : At n) :
    enlaceV (mixta n) a a =
      ∑ i ∈ inc n (raiz n) a, ∑ j ∈ inc n (raiz n) a, fuera n i j * B n i := by
  simp only [enlaceV,mixta,Matrix.diagonal_mul,mul_comm]

def tripleCon (w : LineasD n → ℝ) (a : At n) :=
  ∑ i ∈ inc n (raiz n) a, ∑ j ∈ inc n (raiz n) a, ∑ k ∈ inc n (raiz n) a,
    if i=j ∨ k=i ∨ k=j then 0 else d n i j * w k

def triple (a : At n) := tripleCon (B n) a

/-- Para i distinto de j, las coincidencias k=i y k=j son disjuntas. -/
theorem quitaDos (s : Finset (LineasD n)) (i j : LineasD n) (hi : i ∈ s) (hj : j ∈ s) :
    (∑ k ∈ s, if i=j ∨ k=i ∨ k=j then 0 else d n i j * B n k) =
      fuera n i j * (∑ k ∈ s, B n k) - fuera n i j * B n i - fuera n i j * B n j := by
  rw [valorFuera]
  by_cases h : i=j
  · simp [h]
  have he (k : LineasD n) : (if i=j ∨ k=i ∨ k=j then 0 else d n i j * B n k) =
      d n i j * B n k - (if k=i then d n i j * B n i else 0) -
        (if k=j then d n i j * B n j else 0) := by
    by_cases u : k=i
    · subst k
      simp [h]
    by_cases v : k=j
    · subst k
      simp [h,Ne.symm h]
    simp [h,u,v]
  simp only [he,sum_sub_distrib,if_neg h,← mul_sum]
  simp [hi,hj]

theorem separaTres (a : At n) :
    enlaceV (fuera n) a a * (∑ i ∈ inc n (raiz n) a, B n i) =
      triple a + 2*enlaceV (mixta n) a a := by
  let S := inc n (raiz n) a
  have hs : (∑ i ∈ S, ∑ j ∈ S, fuera n i j * B n j) =
      ∑ i ∈ S, ∑ j ∈ S, fuera n i j * B n i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [simetriaFuera j i]
  have ht : triple a = ∑ i ∈ S, ∑ j ∈ S, (fuera n i j * (∑ k ∈ S, B n k) -
      fuera n i j * B n i - fuera n i j * B n j) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => quitaDos S i j hi hj
  simp only [sum_sub_distrib] at ht
  rw [hs] at ht
  rw [ht,mixtaSuma,enlaceV]
  unfold S
  simp only [sum_mul]
  ring

theorem sinVacantes :
    (∑ a : At n, triple a * masa n a) = ∑ a ∈ interiorT n, triple a * masa n a := by
  rw [interiorT,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  split
  · rfl
  next h =>
    have hc : (inc n (raiz n) a).card = 1 :=
      (soporte n (raiz n) a).2.1.resolve_right h
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    simp [triple,tripleCon,hi]

theorem contrae (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (∑ a, enlaceV (mixta n) a a * masa n a) =
      ∑ i, B n i * (E n i i - d n i i) := by
  have hp : 0 < n := by omega
  rw [← trazaCruceV]
  change (∑ i, (mixta n * G n) i i) = _
  have h (i : LineasD n) : G n i i = 1 := by
    simp only [G,matrizV,Matrix.of_apply,ReinasMascara.cruce,and_self,masa]
    exact (perfilOrigen hn).eq i (mem_univ _)
  refine sum_congr rfl fun i _ => ?_
  rw [mixta,Matrix.mul_assoc,Matrix.diagonal_mul,fuera,Matrix.sub_mul,
    accionCampo hp hd,Matrix.sub_apply,Matrix.diagonal_mul,h,Matrix.sub_apply,
    matrizFisica,Matrix.add_apply,h,Matrix.one_apply_eq]
  ring


def directa (n : ℕ) := ∑ a ∈ interiorT n, (masa n a)^2 * enlaceV (d n) a a

theorem pesoCuadrado (u : LineasD n → ℝ) :
    (∑ i, u i * baseV n i) =
      3*(n:ℝ) * ∑ a ∈ interiorT n, (masa n a)^2 * (∑ i ∈ inc n (raiz n) a, u i) := by
  unfold baseV
  rw [incidenciaV,interiorT,sum_filter,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [(fuenteJota a).2,campoJota,masa]
  split <;> ring

theorem sumaDirecta (n : ℕ) :
    (∑ a, enlaceV (d n) a a * aporte1 n a) = 3*(n:ℝ) * directa n := by
  rw [directa,interiorT,sum_filter,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [(fuenteJota a).2,campoJota,masa]
  split <;> ring

theorem enAtomo (a : At n) :
    enlaceV (d n) a a * (vM n + aporte1 n) a =
      2*(enlaceV (d n) a a * aporte1 n a) - diagonalLeidaV (d n) a * aporte1 n a -
      2*(enlaceV (mixta n) a a * masa n a) - triple a * masa n a +
      diagonalLeidaV (d n) a * vM n a := by
  have h := separaTres a
  rw [fueraSuma] at h
  rw [Pi.add_apply,respuesta]
  linear_combination -(masa n a)*h

/-- Las cuatro contracciones tras retirar las tres posibles coincidencias.
La suma con tres índices distintos ya no recibe vacantes. -/
def lectura (n : ℕ) :=
  6*(n:ℝ) * directa n - (∑ i, d n i i * baseV n i) -
    2*(∑ i, B n i * (E n i i - d n i i)) -
    ∑ a ∈ interiorT n, triple a * masa n a

theorem contracciones (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (d n * cruceUno n (vM n)).trace = lectura n := by
  have hz : (∑ a, diagonalLeidaV (d n) a * vM n a) = 0 := by
    rw [← residualMargenV,residualV]
    refine sum_eq_zero fun i _ => ?_
    rw [(diagonalesCruce hn hd i).2.1,baseSinRespuestaV,Matrix.diagonal_apply_eq,
      sub_self,mul_zero]
  have ha : (∑ a, diagonalLeidaV (d n) a * aporte1 n a) =
      ∑ i, d n i i * baseV n i := (incidenciaV (fun i => d n i i) (aporte1 n)).symm
  change (d n * matrizV (vM n + aporte1 n)).trace = _
  rw [trazaCruceV]
  simp only [enAtomo,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [hz,ha,sumaDirecta,contrae hn hd,sinVacantes,lectura]
  ring

/-- Identidad de primer orden con los pesos de la tabla real. -/
theorem fisica (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (normalUno n).trace/2 = -(lectura n)/2 := by
  rw [jacobiUno hn hd,contracciones hn hd]


def dA (n : ℕ) (i : LineasD n) := ∑ j, d n i j * baseV n j

def tres (n : ℕ) (w : LineasD n → ℝ) :=
  ∑ a ∈ interiorT n, tripleCon w a * masa n a

theorem distribuye (a : At n) :
    triple a = tripleCon (baseV n) a - tripleCon (dA n) a := by
  unfold triple tripleCon
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split
  · rw [sub_zero]
  · rw [B,mul_sub]
    rfl

/-- Los signos y factores de las siete sumas del artículo en la normalización
A = 3n por el margen de las masas al cuadrado. -/
theorem siete (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (normalUno n).trace/2 =
      -3*(n:ℝ)*directa n - (∑ i, d n i i * baseV n i)/2 +
      (∑ i, E n i i * baseV n i) - (∑ i, E n i i * dA n i) +
      (∑ i, d n i i * dA n i) +
      tres n (baseV n)/2 - tres n (dA n)/2 := by
  have h : (∑ i, B n i * (E n i i - d n i i)) =
      (∑ i, E n i i * baseV n i) - (∑ i, d n i i * baseV n i) -
      (∑ i, E n i i * dA n i) + (∑ i, d n i i * dA n i) := by
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold B dA; ring
  have t : (∑ a ∈ interiorT n, triple a * masa n a) = tres n (baseV n) - tres n (dA n) := by
    simp only [tres,distribuye,sub_mul,sum_sub_distrib]
  rw [fisica hn hd,lectura,h,t]
  ring


/-- Cada puerto de la tercera línea se une a una casilla de peso cuadrado
por una identidad o por el campo. -/
def pareja (X : MatV n) (a b : At n) :=
  tripleCon (fun k => ∑ l ∈ inc n (raiz n) b, X k l) a

theorem porPuerto (X : MatV n) (a : At n) :
    tripleCon (fun k => ∑ l, X k l * baseV n l) a =
      3*(n:ℝ) * ∑ b ∈ interiorT n, (masa n b)^2 * pareja X a b := by
  let S := inc n (raiz n) a
  let T := interiorT n
  let w := fun (b : At n) k => ∑ l ∈ inc n (raiz n) b, X k l
  let f := fun (b : At n) (i j k : LineasD n) =>
    (masa n b)^2 * (if i=j ∨ k=i ∨ k=j then 0 else d n i j * w b k)
  have h (i j k : LineasD n) :
      (if i=j ∨ k=i ∨ k=j then 0 else d n i j * (∑ l, X k l * baseV n l)) =
        ∑ b ∈ T, 3*(n:ℝ) * f b i j k := by
    rw [pesoCuadrado (X k)]
    split
    next u => simp [f,u]
    next u =>
      simp only [f,if_neg u,T]
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold w; ring
  unfold tripleCon
  simp only [h]
  rw [show (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ b ∈ T, 3*(n:ℝ) * f b i j k) =
      ∑ b ∈ T, ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, 3*(n:ℝ) * f b i j k from by
        rw [sum_comm (s:=T)]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm (s:=T)]
        exact sum_congr rfl fun j _ => sum_comm]
  simp only [pareja,tripleCon,f,mul_sum,T,S,w]

def dosSitios (X : MatV n) :=
  ∑ a ∈ interiorT n, ∑ b ∈ interiorT n, (masa n a * (masa n b)^2) * pareja X a b

theorem ternas :
    tres n (baseV n) = 3*(n:ℝ) * dosSitios (1 : MatV n) ∧
    tres n (dA n) = 3*(n:ℝ) * dosSitios (d n) := by
  have h (X : MatV n) :
      tres n (fun k => ∑ l, X k l * baseV n l) = 3*(n:ℝ) * dosSitios X := by
    simp only [tres,porPuerto,dosSitios,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨?_,h (d n)⟩
  simpa [Matrix.one_apply,ite_mul] using h 1

end
end ReinasC2Cierre.Jacobi
