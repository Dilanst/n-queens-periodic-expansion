import ReinasDoble.Inversa

namespace ReinasDoble.Inversa
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {n : ℕ}

def discrepancia (hn : 0 < n) (f : Linea → ℝ) :=
  (∫ z, f z ∂tab) - (1/(n:ℝ)) * ∑ k : Etiqueta n hn, f (lineaFis k)

def EsError (hn : 0 < n) (a : ℝ) (f : Linea → ℝ) : Prop :=
  Integrable f tab ∧ a = discrepancia hn f

variable {hn : 0 < n} {a b : ℝ} {f g : Linea → ℝ}

theorem EsError.mas (ha : EsError hn a f) (hb : EsError hn b g) :
    EsError hn (a+b) (fun z => f z + g z) := by
  refine ⟨ha.1.add hb.1,?_⟩
  rw [ha.2,hb.2]
  unfold discrepancia
  rw [integral_add ha.1 hb.1,sum_add_distrib]
  ring

theorem EsError.menos (ha : EsError hn a f) (hb : EsError hn b g) :
    EsError hn (a-b) (fun z => f z - g z) := by
  refine ⟨ha.1.sub hb.1,?_⟩
  rw [ha.2,hb.2]
  unfold discrepancia
  rw [integral_sub ha.1 hb.1,sum_sub_distrib]
  ring

theorem EsError.izq (ha : EsError hn a f) (c : ℝ) :
    EsError hn (c*a) (fun z => c*f z) := by
  refine ⟨ha.1.const_mul c,?_⟩
  rw [ha.2]
  unfold discrepancia
  rw [integral_const_mul,← mul_sum]
  ring

theorem EsError.der (ha : EsError hn a f) (c : ℝ) :
    EsError hn (a*c) (fun z => f z*c) := by
  simpa only [mul_comm c] using ha.izq c

theorem EsError.divide (ha : EsError hn a f) (c : ℝ) :
    EsError hn (a/c) (fun z => f z/c) := by
  simpa only [div_eq_mul_inv] using ha.der c⁻¹

theorem errorSuma {ι : Type} (S : Finset ι) {v : ι → ℝ} {F : ι → Linea → ℝ}
    (h : ∀ i, EsError hn (v i) (F i)) :
    EsError hn (∑ i ∈ S, v i) (fun z => ∑ i ∈ S, F i z) := by
  have hi (i : ι) (_ : i ∈ S) := (h i).1
  refine ⟨integrable_finset_sum S hi,?_⟩
  have he : (∑ i ∈ S, v i) = ∑ i ∈ S, discrepancia hn (F i) :=
    sum_congr rfl fun i _ => (h i).2
  rw [he]
  unfold discrepancia
  rw [integral_finset_sum S hi,sum_sub_distrib,← mul_sum,sum_comm]

abbrev NucleoL := Nucleo Linea ReinasL2.Espacio

def parContinuo (N : NucleoL) (x y z : Linea) := N.H x z * N.J z y

/-- Se fija la sección puntual del núcleo, también cuando x e y coinciden. -/
theorem integralPar {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N) (x y : Linea) :
    Integrable (parContinuo N x y) tab ∧
      (∫ z, parContinuo N x y z ∂tab) = -(N.H x y + N.J x y) := by
  obtain ⟨hp,hH,hc,hq,hK⟩ := hN
  obtain ⟨_,_,_,d⟩ := datosFisicos hp
  have sec : Secciones N ReinasL2.Representa := by
    unfold Secciones
    rw [hH,hc,hq,hK]
    exact ⟨d.resta,d.fila,d.accion⟩
  have em : Empareja N ReinasL2.Representa tab := by
    constructor
    · rw [hH]; exact d.integrable
    · rw [hH,hq,hc]; exact d.par
  have hv := em.par x _ _ ((ReinasGanancia.caras N sec).2.1 y)
  have hw : parContinuo N x y = fun z => N.H z x * N.J z y := by
    funext z
    rw [parContinuo,N.simH x z]
  rw [hw]
  refine ⟨hv.1,?_⟩
  rw [← hv.2,Nucleo.J,map_neg]
  ring

theorem defectoPar {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N)
    (hn : 0 < n) (i j : Etiqueta n hn) :
    EsError hn ((-(ReinasOperador.compone (1/(n:ℝ))
      (muestraInv (lineaFis (hn:=hn)) N.H) (muestraInv (lineaFis (hn:=hn)) N.J))) i j)
      (parContinuo N (lineaFis i) (lineaFis j)) := by
  obtain ⟨hi,he⟩ := integralPar hN (lineaFis i) (lineaFis j)
  refine ⟨hi,?_⟩
  rw [discrepancia,he]
  simp only [ReinasOperador.compone,ReinasOperador.encadena,Matrix.neg_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,muestraInv,Matrix.of_apply,parContinuo]
  ring

def corrigePar (N : NucleoL) (hn : 0 < n) (i j : Etiqueta n hn) (z : Linea) :=
  parContinuo N (lineaFis i) (lineaFis j) z +
    (1/(n:ℝ)) * ∑ k : Etiqueta n hn, N.J (lineaFis i) (lineaFis k) *
      parContinuo N (lineaFis k) (lineaFis j) z

theorem corrigeError {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N)
    (hn : 0 < n) (i j : Etiqueta n hn) :
    EsError hn (correccion (1/(n:ℝ)) (muestraInv (lineaFis (hn:=hn)) N.H)
      (muestraInv (lineaFis (hn:=hn)) N.J) i j) (corrigePar N hn i j) := by
  have hs := errorSuma univ (fun k : Etiqueta n hn =>
    (defectoPar hN hn k j).izq (N.J (lineaFis i) (lineaFis k)))
  have ha := (defectoPar hN hn i j).mas (hs.izq (1/(n:ℝ)))
  simpa only [corrigePar,correccion,ReinasOperador.encadena,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,muestraInv,Matrix.of_apply] using ha

def integrando (N : NucleoL) (hn : 0 < n) (z : Linea) : MatV n :=
  Matrix.of fun i j => (1/(n:ℝ))*corrigePar N hn (lineasHojas hn i) (lineasHojas hn j) z

theorem errorMatriz {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N)
    (hn : 0 < n) (i j : LineasD n) :
    EsError hn (incremento P N.J n i j) (fun z => integrando N hn z i j) := by
  have he : N.H = Hfis P := hN.choose_spec.1
  rw [incremento,dif_pos hn,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
    pesosPerfil,← he]
  exact (corrigeError hN hn (lineasHojas hn i) (lineasHojas hn j)).izq (1/(n:ℝ))

theorem errorLineal (hn : 0 < n) (P : Perfil) (X Y : MatV n) (F : Linea → MatV n)
    (hY : ∀ i j, EsError hn (Y i j) (fun z => F z i j)) (p : PuntoV n) :
    EsError hn (lineal P X Y p) (fun z => lineal P X (F z) p) := by
  let S := soportePuntoV p
  have he : EsError hn (entradaEscaladaV Y p p) (fun z => entradaEscaladaV (F z) p p) :=
    (errorSuma S (fun i => errorSuma S (hY i))).izq (n:ℝ)
  have hd : EsError hn (diagonalEscaladaV Y p) (fun z => diagonalEscaladaV (F z) p) :=
    (errorSuma S (fun i => hY i i)).izq (n:ℝ)
  have hv : EsError hn (ReinasMetas.Malla.accion Y (areas P) p)
      (fun z => ReinasMetas.Malla.accion (F z) (areas P) p) :=
    errorSuma S (fun i => errorSuma univ (fun j => (hY i j).der (areas P j)))
  let w := ReinasEnergia.peso P p.1 p.2
  let d := cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2)
  let c := 3*factorParV (ReinasEnergia.peso P) X p (9/2)
  have ht := ((he.menos hd).izq (3/2)).der w
  have h₁ := ((he.izq 3).menos (hd.izq (3/2))).der (w^2)
  exact ((h₁.menos (ht.der d)).menos (hv.izq c)).menos
    (ht.der (ReinasMetas.Malla.accion X (areas P) p))

def funcionPrueba (P : Perfil) (N : NucleoL) (hn : 0 < n) (z : Linea) :=
  promedioPlano (lineal P (muestraJ N.J n) (integrando N hn z))

theorem errorPromedio {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N) (hn : 0 < n) :
    EsError hn (promedioPlano (lineal P (muestraJ N.J n) (incremento P N.J n)))
      (funcionPrueba P N hn) :=
  (errorSuma univ (errorLineal hn P (muestraJ N.J n) (incremento P N.J n)
    (integrando N hn) (errorMatriz hN hn))).divide ((n:ℝ)^2)

theorem variacionComoError {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N) (hn : 0 < n) :
    variacion P N.J n = (n:ℝ) * discrepancia hn (funcionPrueba P N hn) :=
  congrArg (fun x : ℝ => (n:ℝ)*x) (errorPromedio hN hn).2

/-- La contribución común de las integrales se cancela antes de acotar.
La diferencia de las dos reglas de muestreo conserva sus signos. -/
theorem duplicaVariacion {P : Perfil} {N : NucleoL} (hN : nucleoFisicoJ P N)
    (hn : 0 < n) (hd : 0 < 2*n) :
    2*variacion P N.J n - variacion P N.J (2*n) =
      2*(n:ℝ)*(∫ z, (funcionPrueba P N hn z - funcionPrueba P N hd z) ∂tab) -
      2*(∑ k : Etiqueta n hn, funcionPrueba P N hn (lineaFis k)) +
      ∑ k : Etiqueta (2*n) hd, funcionPrueba P N hd (lineaFis k) := by
  have hp : (0:ℝ) < n := by positivity
  rw [variacionComoError hN hn,variacionComoError hN hd,
    integral_sub (errorPromedio hN hn).1 (errorPromedio hN hd).1]
  unfold discrepancia
  push_cast
  field_simp
  ring

end
end ReinasDoble.Inversa
