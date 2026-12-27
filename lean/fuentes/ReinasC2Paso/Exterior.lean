import ReinasCierreDos

/-! Segunda traza de la malla física. Se extraen las lecturas de una sola
casilla antes de pasar al límite. Las igualdades de margen se imponen
sobre el tablero completo, con sus átomos de vacante. -/
namespace ReinasC2Paso.Exterior
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400
variable {n : ℕ}

/-- El proyector exacto permite usar un mismo argumento para ambas fuentes. -/
def respuesta (f : VectorR n) (a : At n) :=
  f a - ∑ b, transmisionV (restoGram n) a b * (masa n b * f b)

theorem proyeccion (f : VectorR n) (a : At n) :
    proyM n (fun b => masa n b * f b) a = masa n a * respuesta f a := by
  have he (b : At n) : enlaceV (1+restoGram n) a b = transmisionV (restoGram n) a b := by
    rw [transmisionV,← enlaceUnidadV]
    simp only [enlaceV,Matrix.add_apply,sum_add_distrib]
  change masa n a * f a - masa n a * lecturaJ (gramCero n)⁻¹ (fun b => masa n b * f b) a = _
  rw [show (gramCero n)⁻¹ = 1+restoGram n by unfold restoGram; abel,
    lecturaPorEnlacesV,respuesta,mul_sub]
  simp only [he]

theorem tangente (hn : 128 ≤ n) (hd : 0 < detFis n) (f : VectorR n) :
    Tangente (fun a => masa n a * respuesta f a) := by
  have hp : EsProyector n (familiaRaiz n 0) (proyM n) := by
    obtain ⟨P,hP⟩ := proyectorRaiz (by omega) (perfilOrigen hn) hd rfl
    rw [unicaProyeccion hn hd hP]
    exact hP
  rw [← show proyM n (fun b => masa n b * f b) = (fun a => masa n a * respuesta f a)
    from funext (proyeccion f)]
  exact (hp _).1

theorem margenes (hn : 128 ≤ n) (hd : 0 < detFis n) :
    Tangente (fun a => masa n a * razonUnoV (restoGram n) a) ∧
    Tangente (fun a => masa n a * razonDosV (restoGram n) a) :=
  ⟨tangente hn hd (campoJota n),tangente hn hd (fuenteBrutaV (restoGram n))⟩

def cara (i j : Fin 4) : Valor := fun n p =>
  let h := Nat.zero_lt_of_lt p.1.isLt
  (n:ℝ) * restoGram n (caraFisicaV h p i) (caraFisicaV h p j)

theorem caraConcorde (i j : Fin 4) : Concorde (cara i j) := by
  obtain ⟨P,N,hN,_,T,D,_,hd,h⟩ := fisicas
  apply ReinasTriple.Malla.conserva (comparacionCara hN i j) hd
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp p
  have ht : (0:ℝ)<n := by positivity
  rw [cara,← leeCara hp,← mul_sub,abs_mul,abs_of_pos ht]
  have he := hn.2 (caraFisicaV hp p i) (caraFisicaV hp p j)
  rw [Matrix.sub_apply] at he
  exact (mul_le_mul_of_nonneg_left he ht.le).trans_eq (by field_simp; ring)

def cruce : Valor := fun n p => (n:ℝ) * enlaceV (restoGram n) (atomoCeldaV p) (atomoCeldaV p)
def propios : Valor := fun n p => (n:ℝ) * diagonalLeidaV (restoGram n) (atomoCeldaV p)

theorem carasConcordes : Concorde cruce ∧ Concorde propios := by
  have ht := sumaFija univ (fun i n x => ∑ j, cara i j n x)
    (fun i => sumaFija univ (cara i) (caraConcorde i))
  have hd := sumaFija univ (fun i => cara i i) (fun i => caraConcorde i i)
  have he : cruce = (fun n x => ∑ i, ∑ j, cara i j n x) := by
    funext n p
    simp only [cruce,enlaceCarasV (Nat.zero_lt_of_lt p.1.isLt),mul_sum,cara]
  have hf : propios = (fun n x => ∑ i, cara i i n x) := by
    funext n p
    simp only [propios,diagonalLeidaV,sumaCarasV (Nat.zero_lt_of_lt p.1.isLt),mul_sum,cara]
  rw [he,hf]
  exact ⟨ht,hd⟩


def cuadrados (n : ℕ) (a : At n) :=
  ∑ i ∈ inc n (raiz n) a, (presion (restoGram n) i)^2

def fuente (n : ℕ) (a : At n) := fuenteBrutaV (restoGram n) a - cuadrados n a

theorem vacanteNula (a : At n) (ha : (inc n (raiz n) a).card ≠ 4) :
    fuente n a = 0 := by
  have ht : (inc n (raiz n) a).card = 1 := by
    have := (soporte n (raiz n) a).2.1
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp ht
  simp only [fuente,cuadrados,fuenteBrutaV,ReinasTriple.Malla.comun,campoJota,if_neg ha]
  simp only [hi,sum_singleton]
  ring

/-- La proyección de un campo de línea multiplicado por la masa es cero
en la métrica de Poisson. La corrección se realiza antes de quitar vacantes. -/
theorem gradiente (hn : 128 ≤ n) (hd : 0 < detFis n) :
    proyM n (fun a => masa n a * cuadrados n a) = 0 := by
  have hp : EsProyector n (familiaRaiz n 0) (proyM n) := by
    obtain ⟨P,hP⟩ := proyectorRaiz (by omega) (perfilOrigen hn) hd rfl
    rw [unicaProyeccion hn hd hP]
    exact hP
  symm
  apply determinaP (perfilOrigen hn).pos hp (by intro i; simp)
  intro y hy
  have he := parNulo hy (fun i => (presion (restoGram n) i)^2)
  refine Eq.trans ?_ (show -(∑ a, y a * cuadrados n a) = 0 from neg_eq_zero.mpr he)
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hq : 0 < familiaRaiz n 0 a := (perfilOrigen hn).pos a
  simp only [Pi.zero_apply,masa]
  field_simp
  ring

def arrastre (n : ℕ) (p : PuntoV n) :=
  ∑ q : PuntoV n, transmisionV (restoGram n) (atomoCeldaV p) (atomoCeldaV q) *
    (masa n (atomoCeldaV q) * fuente n (atomoCeldaV q))

theorem respuestaCasillas (hn : 128 ≤ n) (hd : 0 < detFis n) (p : PuntoV n) :
    razonDosV (restoGram n) (atomoCeldaV p) = fuente n (atomoCeldaV p) - arrastre n p := by
  let X := restoGram n
  let a := atomoCeldaV p
  have he : proyM n (fun b => masa n b * fuente n b) =
      proyM n (fun b => masa n b * fuenteBrutaV X b) := by
    have hu : (fun b => masa n b * fuente n b) =
        (fun b => masa n b * fuenteBrutaV X b) - (fun b => masa n b * cuadrados n b) := by
      funext b
      rw [Pi.sub_apply,fuente,mul_sub]
    rw [hu,map_sub,gradiente hn hd,sub_zero]
  have hq := congrFun he a
  rw [proyeccion,proyeccion] at hq
  have hf : razonDosV X a = respuesta (fuente n) a :=
    (mul_left_cancel₀ (show masa n a ≠ 0 from ((perfilOrigen hn).pos a).ne') hq).symm
  let f := fun b => transmisionV X a b * (masa n b * fuente n b)
  have ht : (∑ b, f b) = ∑ b ∈ interiorT n, f b := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split
    · rfl
    next hb => simp [f,vacanteNula b hb]
  change razonDosV X a = _
  rw [hf,respuesta]
  exact congrArg (fuente n a - ·) (ht.trans (sumaCeldasV f))

def bruta : Valor := fun n p => fuente n (atomoCeldaV p)


def ajuste : Valor := fun n p =>
  let g := 3*pCel n p
  4*g*primeraCelda restoGram n p + 8/3*g^2

theorem jota (p : PuntoV n) : campoJota n (atomoCeldaV p) = 3*pCel n p :=
  if_pos ((soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩)

theorem dosFuentes : Concorde bruta ∧ Concorde ajuste := by
  obtain ⟨x,_,_,r⟩ := concordancia
  unfold Concorde at x r ⊢
  let c := cte Prueba
  have g := (c 3).por x
  have h := ((r.pot 2).mas (((c 2).por g).por r)).mas ((g.pot 2).entre 3)
  refine ⟨?_,(((c 4).por g).por r).mas ((c (8/3)).por (g.pot 2))⟩
  have su := sumaFija univ (fun i n p => (presionCara i n p)^2)
    (fun i => by have hi := presionConcorde i; unfold Concorde at hi ⊢; exact hi.pot 2)
  have hs {m : ℕ} (p : PuntoV m) : (∑ i, (presionCara i m p)^2) =
      cuadrados m (atomoCeldaV p) :=
    (sumaCarasV (Nat.zero_lt_of_lt p.1.isLt) p (fun j => (presion (restoGram m) j)^2)).symm
  unfold Concorde at su
  apply (h.menos su).igual
  filter_upwards with n i
  simp only [bruta,fuente,fuenteBrutaV,jota,primeraCelda,hs,eq_self,and_self]

def directa : Valor := fun n p => pCel n p *
  (cruce n p * ajuste n p + (cruce n p - propios n p) * bruta n p)

theorem directaConcorde : Concorde directa := by
  have hp := concordancia.1
  obtain ⟨he,hd⟩ := carasConcordes
  obtain ⟨hf,ha⟩ := dosFuentes
  unfold Concorde at *
  exact hp.por ((he.por ha).mas ((he.menos hd).por hf))

def viaLineas (n : ℕ) := promedioPlano fun p : PuntoV n =>
  pCel n p * (cruce n p - propios n p) * arrastre n p

/-- La parte diagonal de la segunda respuesta tiene suma cero. Después
de quitarla, las vacantes se anulan una a una. -/
theorem lineal (hn : 128 ≤ n) (hd : 0 < detFis n) :
    linealV (restoGram n) (pesoDosV (restoGram n)) =
      promedioPlano (directa n) - viaLineas n := by
  let X := restoGram n
  let f := fun a => enlaceV X a a * pesoDosV X a -
    masa n a * razonDosV X a * diagonalLeidaV X a
  have hz : (∑ a, masa n a * razonDosV X a * diagonalLeidaV X a) = 0 :=
    parNulo (margenes hn hd).2 (fun i => X i i)
  have he : linealV X (pesoDosV X) = ∑ a ∈ interiorT n, f a := by
    rw [interiorT,sum_filter]
    have hf (a) : (if (inc n (raiz n) a).card = 4 then f a else 0) = f a := by
      split
      · rfl
      next ha =>
        simp only [f,pesoDosV,diagonalVacanciaV X a ha,masa,campoJota,if_neg ha]
        ring
    simp only [hf,f,sum_sub_distrib,hz,sub_zero,linealV]
  rw [he,sumaCeldasV,viaLineas,promedioPlano,promedioPlano,← sub_div,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [f,pesoDosV,X,respuestaCasillas hn hd,directa,ajuste,primeraCelda,bruta,cruce,propios,
    jota,pCel,masa]
  field_simp
  ring

theorem limiteDirecta :
    ∃ b D : ℝ, Tendsto (fun n => promedioPlano (directa n)) atTop (𝓝 b) ∧
      ∀ᶠ n : ℕ in atTop, |promedioPlano (directa n) - b| ≤ D/n :=
  limiteConTasa directaConcorde


section Contactos

def corte (n : ℕ) : MatV n := Matrix.diagonal (baseV n)
def matriz (n : ℕ) := matrizV (pesoUnoV (restoGram n))
def pares (n : ℕ) : MatV n := matriz n - corte n
def mixto (n : ℕ) : MatV n := restoGram n * corte n + corte n * restoGram n

theorem valorMixto (i j : LineasD n) :
    mixto n i j = restoGram n i j * (baseV n i + baseV n j) := by
  simp only [mixto,corte,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

theorem diagonalCero (hn : 128 ≤ n) (hd : 0 < detFis n) (i : LineasD n) :
    pares n i i = 0 := by
  have ht : (∑ a ∈ vecinosM n i, masa n a * razonUnoV (restoGram n) a) = 0 := (margenes hn hd).1 i
  have hu (a : At n) : pesoUnoV (restoGram n) a = masa n a * razonUnoV (restoGram n) a + aporte1 n a := by
    rw [pesoUnoV,mul_add,(fuenteJota a).2]
    rfl
  rw [pares,Matrix.sub_apply,corte,Matrix.diagonal_apply_eq,sub_eq_zero]
  simp only [matriz,matrizV,Matrix.of_apply,ReinasMascara.cruce,and_self,hu,sum_add_distrib]
  change (∑ a ∈ vecinosM n i, masa n a * razonUnoV (restoGram n) a) + baseV n i = _
  rw [ht,zero_add]

/-- La matriz sin diagonal se construye sólo con casillas, aun si una
de las dos líneas que se cruzan es oblicua. -/
theorem porCeldas (hn : 128 ≤ n) (hd : 0 < detFis n) (i j : LineasD n) :
    pares n i j = if i = j then 0 else ∑ p : PuntoV n,
      if i ∈ soportePuntoV p ∧ j ∈ soportePuntoV p then
        pesoUnoV (restoGram n) (atomoCeldaV p) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [diagonalCero hn hd,if_pos rfl]
  rw [if_neg hij,pares,Matrix.sub_apply,corte,Matrix.diagonal_apply_ne _ hij,sub_zero]
  let f := fun a : At n => if i ∈ inc n (raiz n) a ∧ j ∈ inc n (raiz n) a then
    pesoUnoV (restoGram n) a else 0
  have he : matriz n i j = ∑ a ∈ interiorT n, f a := by
    simp only [matriz,matrizV,Matrix.of_apply,ReinasMascara.cruce,interiorT,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : i ∈ inc n (raiz n) a ∧ j ∈ inc n (raiz n) a
    · have hc := (soporte n (raiz n) a).2.1
      have ht := one_lt_card.mpr ⟨i,h.1,j,h.2,hij⟩
      simp [f,h,show (inc n (raiz n) a).card = 4 by omega]
    simp [f,h]
  rw [he,sumaCeldasV]
  rfl

theorem cortaTraza (X C B : MatV n) :
    (X*C*C).trace = (X*(C-B)*(C-B)).trace +
      ((X*B+B*X)*C).trace - (X*B*B).trace := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.trace_sub,Matrix.trace_add]
  rw [Matrix.trace_mul_comm (X*C) B,← Matrix.mul_assoc B X C]
  ring

def enlaceMixto : Valor := fun n p => (n:ℝ) * enlaceV (mixto n) (atomoCeldaV p) (atomoCeldaV p)
def diagonalMixta : Valor := fun n p => (n:ℝ) * diagonalLeidaV (mixto n) (atomoCeldaV p)

def caraMixta (i j : Fin 4) : Valor := fun n p =>
  cara i j n p * (baseCara i n p + baseCara j n p)

theorem mixtas : Concorde enlaceMixto ∧ Concorde diagonalMixta := by
  obtain ⟨P,N,hN,hP,_⟩ := fisicas
  have hc (i j : Fin 4) : Concorde (caraMixta i j) := by
    have hx := caraConcorde i j
    have hb := baseConcorde hN hP
    unfold Concorde at *
    exact hx.por ((hb i).mas (hb j))
  have ht := sumaFija univ (fun i n x => ∑ j, caraMixta i j n x)
    (fun i => sumaFija univ (caraMixta i) (hc i))
  have hd := sumaFija univ (fun i => caraMixta i i) (fun i => hc i i)
  have he : enlaceMixto = (fun n x => ∑ i, ∑ j, caraMixta i j n x) := by
    funext n p
    simp only [enlaceMixto,enlaceCarasV (Nat.zero_lt_of_lt p.1.isLt),mul_sum,valorMixto,
      caraMixta,cara,baseCara,mul_assoc]
  have hf : diagonalMixta = (fun n x => ∑ i, caraMixta i i n x) := by
    funext n p
    simp only [diagonalMixta,diagonalLeidaV,sumaCarasV (Nat.zero_lt_of_lt p.1.isLt),mul_sum,
      valorMixto,caraMixta,cara,baseCara,mul_assoc]
  rw [he,hf]
  exact ⟨ht,hd⟩

def comunMixta : Valor := fun n p => pCel n p *
  (enlaceMixto n p * (primeraCelda restoGram n p + 3*pCel n p) -
    diagonalMixta n p * (primeraCelda restoGram n p + (3*pCel n p)/2))

theorem comunConcorde : Concorde comunMixta := by
  obtain ⟨x,_,_,r⟩ := concordancia
  obtain ⟨m,d⟩ := mixtas
  unfold Concorde at *
  have g := (cte Prueba 3).por x
  exact x.por ((m.por (r.mas g)).menos (d.por (r.mas (g.entre 2))))

def terminos (n : ℕ) (a : At n) :=
  enlaceV (mixto n) a a * pesoUnoV (restoGram n) a -
    diagonalLeidaV (mixto n) a * (masa n a * razonUnoV (restoGram n) a + aporte1 n a/2)

/-- Los dos productos mixtos de la base se reúnen sin conmutar las matrices.
La doble contribución diagonal se corrige una sola vez. -/
theorem identidadMixta (hn : 128 ≤ n) (hd : 0 < detFis n) :
    ((mixto n) * matriz n).trace - (restoGram n * corte n * corte n).trace =
      ∑ a, terminos n a := by
  let S := mixto n
  have ht : (restoGram n * corte n * corte n).trace =
      ∑ a, diagonalLeidaV S a * aporte1 n a / 2 := by
    rw [← sum_div]
    unfold diagonalLeidaV
    rw [← incidenciaV (fun i => S i i) (aporte1 n),sum_div]
    change (∑ i, (restoGram n * corte n * corte n) i i) = _
    refine sum_congr rfl fun i _ => ?_
    change _ = S i i * baseV n i / 2
    simp only [S,corte,Matrix.mul_diagonal,valorMixto]
    ring
  have hz : (∑ a, masa n a * razonUnoV (restoGram n) a * diagonalLeidaV S a) = 0 :=
    parNulo (margenes hn hd).1 (fun i => S i i)
  rw [ht,matriz,trazaCruceV]
  conv_lhs => rw [← sub_zero (_ - _),← hz,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold terminos S
  ring

theorem sumaMixta (hn : 128 ≤ n) (hd : 0 < detFis n) :
    (mixto n * matriz n).trace - (restoGram n * corte n * corte n).trace =
      promedioPlano (comunMixta n) := by
  have he : (∑ a, terminos n a) = ∑ a ∈ interiorT n, terminos n a := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split
    · rfl
    next ha =>
      simp only [terminos,pesoUnoV,diagonalVacanciaV (mixto n) a ha,(fuenteJota a).2,
        masa,campoJota,if_neg ha]
      ring
  rw [identidadMixta hn hd,he,sumaCeldasV,promedioPlano,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [terminos,pesoUnoV,(fuenteJota _).2,jota,comunMixta,enlaceMixto,diagonalMixta,
    primeraCelda,pCel,masa]
  field_simp
  ring

theorem contacto (hn : 128 ≤ n) (hd : 0 < detFis n) :
    contactoV (restoGram n) (pesoUnoV (restoGram n)) =
      (restoGram n * pares n * pares n).trace + promedioPlano (comunMixta n) := by
  rw [← trazaContactoV,← sumaMixta hn hd,pares,mixto,matriz,
    cortaTraza (restoGram n) (matrizV _) (corte n)]
  ring

theorem retorno (n : ℕ) :
    retornoV (restoGram n) (pesoUnoV (restoGram n)) =
      (restoGram n * matriz n * restoGram n * matriz n).trace :=
  (trazaDobleV (restoGram n) (restoGram n) _ _).symm

end Contactos

def simple : Valor := fun n p => (directa n p - 2*comunMixta n p)/4

def dosTrazas (n : ℕ) :=
  2*(restoGram n * pares n * pares n).trace +
    (restoGram n * matriz n * restoGram n * matriz n).trace

def resto (n : ℕ) :=
  ReinasFibras.Malla.contacto n - (viaLineas n + dosTrazas n)/4

theorem exacta (hn : 128 ≤ n) (hd : 0 < detFis n) :
    exterior n = resto n + promedioPlano (simple n) := by
  unfold ReinasTriple.Malla.exterior ReinasComponentes.corrienteV resto dosTrazas
  rw [lineal hn hd,contacto hn hd,retorno]
  simp only [promedioPlano,simple,← sum_div,sum_sub_distrib,← mul_sum]
  ring

theorem simpleConcorde : Concorde simple := by
  have hf := directaConcorde
  have hg := comunConcorde
  unfold Concorde at *
  exact (hf.menos ((cte Prueba 2).por hg)).entre 4

theorem limiteSimple :
    ∃ b D : ℝ, Tendsto (fun n => promedioPlano (simple n)) atTop (𝓝 b) ∧
      ∀ᶠ n : ℕ in atTop, |promedioPlano (simple n) - b| ≤ D/n :=
  limiteConTasa simpleConcorde

theorem reduce :
    (∃ b : ℝ, Tendsto exterior atTop (𝓝 b)) ↔ ∃ b : ℝ, Tendsto resto atTop (𝓝 b) := by
  obtain ⟨a,_,ha,_⟩ := limiteSimple
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b-a,(hb.sub ha).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
    rw [exacta hn hd,add_sub_cancel_right]
  rintro ⟨b,hb⟩
  refine ⟨b+a,(hb.add ha).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  exact (exacta hn hd).symm


section Trazas

def inicio (n : ℕ) (a : At n) :=
  (n:ℝ) * masa n a * (enlaceV (restoGram n) a a - diagonalLeidaV (restoGram n) a)
def llegada (n : ℕ) (a : At n) := masa n a * fuente n a

def producto (u v : VectorR n) : MatV n := Matrix.of fun i j =>
  ReinasMascara.margen (inc n (raiz n)) univ v i *
    ReinasMascara.margen (inc n (raiz n)) univ u j

/-- El transporte de la fuente es una traza con un producto exterior de
los dos márgenes. Sólo se evalúa la inversa en una pareja de líneas. -/
theorem bilineal (X : MatV n) (u v : VectorR n) :
    (X * producto u v).trace = ∑ a, u a * lecturaJ X v a := by
  let S := inc n (raiz n)
  let L := ReinasMascara.margen S univ
  let z := X.mulVec (L v)
  have he (i : LineasD n) : (X * producto u v) i i = z i * L u i := by
    simp only [z,Matrix.mulVec,dotProduct,Matrix.mul_apply,producto,Matrix.of_apply,
      L,S,sum_mul,mul_assoc]
  change (∑ i, (X * producto u v) i i) = _
  rw [sum_congr rfl (fun i _ => he i)]
  refine (incidenciaV z u).trans ?_
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem transporta (p : PuntoV n) :
    lecturaJ (1+restoGram n) (llegada n) (atomoCeldaV p) = arrastre n p := by
  let X := restoGram n
  let a := atomoCeldaV p
  have he (b : At n) : enlaceV (1+X) a b = transmisionV X a b := by
    rw [transmisionV,← enlaceUnidadV]
    simp only [enlaceV,Matrix.add_apply,sum_add_distrib]
  let f := fun b => transmisionV X a b * llegada n b
  have hf : (∑ b, f b) = ∑ b ∈ interiorT n, f b := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split
    · rfl
    next hb => simp [f,llegada,vacanteNula b hb]
  change lecturaJ (1+X) (llegada n) a = _
  rw [lecturaPorEnlacesV]
  simp only [he]
  exact hf.trans (sumaCeldasV f)

def rangoUno (n : ℕ) : MatV n := (1/(n:ℝ)) • producto (inicio n) (llegada n)

theorem viaTraza (hn : 0 < n) :
    viaLineas n = ((1+restoGram n) * rangoUno n).trace := by
  let X := restoGram n
  let f := fun a => inicio n a * lecturaJ (1+X) (llegada n) a
  have hf : (∑ a, f a) = ∑ a ∈ interiorT n, f a := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split
    · rfl
    next ha => simp [f,inicio,diagonalVacanciaV (restoGram n) a ha]
  rw [rangoUno,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,bilineal]
  change _ = _ * ∑ a, f a
  rw [hf,sumaCeldasV,mul_sum,viaLineas,promedioPlano,sum_div]
  have hp : (0:ℝ)<n := by positivity
  refine sum_congr rfl fun p _ => ?_
  rw [show f (atomoCeldaV p) = inicio n (atomoCeldaV p) * arrastre n p from
    congrArg (inicio n (atomoCeldaV p) * ·) (transporta p)]
  simp only [inicio,cruce,propios,pCel,masa]
  field_simp
  ring

/-- Un contacto tiene cuatro entradas diagonales y doce orientadas. -/
def bloque (p : PuntoV n) (u d : ℝ) : MatV n :=
  Matrix.of fun i j => if i ∈ soportePuntoV p ∧ j ∈ soportePuntoV p then
    u + (if i = j then d-u else 0) else 0

theorem trazaBloque (X : MatV n) (p : PuntoV n) (u d : ℝ) :
    (X * bloque p u d).trace =
      enlaceV X (atomoCeldaV p) (atomoCeldaV p) * u +
        diagonalLeidaV X (atomoCeldaV p) * (d-u) := by
  let S := soportePuntoV p
  have he (i : LineasD n) :
      (X * bloque p u d) i i =
        if i ∈ S then (∑ j ∈ S, X i j)*u + X i i*(d-u) else 0 := by
    by_cases hi : i ∈ S
    · rw [Matrix.mul_apply,if_pos hi]
      have hh (j : LineasD n) : X i j * bloque p u d j i =
          if j ∈ S then X i j * u + (if j = i then X i j*(d-u) else 0) else 0 := by
        by_cases hj : j ∈ S <;> simp [bloque,← show S = soportePuntoV p from rfl,hi,hj,mul_add,mul_ite]
      rw [sum_congr rfl (fun j _ => hh j),← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_add_distrib,← sum_mul,sum_ite_eq',if_pos hi]
    rw [Matrix.mul_apply,if_neg hi]
    exact sum_eq_zero fun j _ => by simp [bloque,← show S = soportePuntoV p from rfl,hi]
  change (∑ i, (X * bloque p u d) i i) = _
  rw [sum_congr rfl (fun i _ => he i),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_add_distrib,← sum_mul,← sum_mul]
  rfl

def sumaBloques (n : ℕ) : MatV n :=
  let P := perfilIntegradoC
  let N := nucleoIntegradoC
  ∑ p : PuntoV n,
    let w := pesoV P n p
    bloque p (3*w^2-3/2*w*(areaV P n p+ReinasFirmada.Doble.centro P N p)) (3/2*w^2)

def salto (n : ℕ) := ReinasDoble.Inversa.incremento perfilIntegradoC nucleoIntegradoC.J n

theorem contactoTraza (hn : 0 < n) :
    ReinasFibras.Malla.contacto n = (salto n * sumaBloques n).trace := by
  rw [ReinasFibras.Malla.contacto,dif_pos hn,← ReinasFibras.Malla.dosLecturas,
    promedioPlano,sum_div,mul_sum]
  simp only [sumaBloques,mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [trazaBloque,ReinasFibras.Malla.conserva,ReinasFirmada.Doble.desplaza]
  simp only [salto,entradaEscaladaV,diagonalEscaladaV,mul_zero,sub_zero]
  have hp : (0:ℝ)<n := by positivity
  field_simp
  ring

/-- Las cuatro contribuciones se contraen en el mismo espacio de líneas.
Se conserva el signo de la primera variación del contacto y se cuentan
dos veces las parejas con una línea común. -/
def matrizResto (n : ℕ) : MatV n :=
  let X := restoGram n
  let C := matriz n
  let K := pares n
  salto n * sumaBloques n -
    ((1/4:ℝ) • ((1+X)*rangoUno n + (X*K*K + X*K*K + X*C*X*C)))

theorem trazaResto (hn : 0 < n) : resto n = (matrizResto n).trace := by
  rw [resto,contactoTraza hn,viaTraza hn,dosTrazas]
  simp only [matrizResto,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_add]
  ring

theorem criterio :
    (∃ b : ℝ, Tendsto exterior atTop (𝓝 b)) ↔
    ∃ b : ℝ, Tendsto (fun n => (matrizResto n).trace) atTop (𝓝 b) := by
  rw [reduce]
  have he : resto =ᶠ[atTop] fun n => (matrizResto n).trace :=
    (eventually_gt_atTop 0).mono fun _ hn => trazaResto hn
  exact exists_congr fun _ => tendsto_congr' he

end Trazas


section Compacidad

theorem acotaContacto :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, |ReinasFibras.Malla.contacto n| ≤ B := by
  let P := perfilIntegradoC
  let N := nucleoIntegradoC
  have hN := fisicoIntegradoC
  obtain ⟨A,ha,hA⟩ := precioIncremento hN
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  obtain ⟨C,hc,hC⟩ := cotaCuatroAreas hN.choose
  obtain ⟨D,hd,hD⟩ := ReinasFirmada.cotaPotencial hN
  let U := 3*B^2 + 3/2*B*(C+4*D)
  let V := 3/2*B^2
  let T := 16*A*U + 4*A*(V+U)
  refine ⟨T,by unfold T U V; positivity,?_⟩
  filter_upwards [hA,eventually_gt_atTop 0] with n hx hn
  have hp : (0:ℝ)<n := by positivity
  rw [contactoTraza hn]
  simp only [sumaBloques,mul_sum,Matrix.trace_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _p : PuntoV n, T/(n:ℝ)^2) (sum_le_sum fun p _ => ?_) ?_
  · let w := pesoV P n p
    let z := areaV P n p + ReinasFirmada.Doble.centro P N p
    let u := 3*w^2 - 3/2*w*z
    let d := 3/2*w^2
    have hw : |w| ≤ B := hB n _ _
    have hz : |z| ≤ C+4*D := (abs_add_le _ _).trans (add_le_add (hC n hn p)
      (ReinasFirmada.Doble.cuatro (fun i => hD (ReinasEnergia.caras p.1 p.2 i))))
    have hs : |w^2| ≤ B^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have h3 : |(3:ℝ)| ≤ 3 := by norm_num
    have h2 : |(3/2:ℝ)| ≤ 3/2 := (abs_of_pos (by norm_num : (0:ℝ) < 3/2)).le
    have hu : |u| ≤ U := (abs_sub _ _).trans (add_le_add (productoAbsoluto h3 hs)
      (productoAbsoluto (productoAbsoluto h2 hw) hz))
    have hv : |d| ≤ V := productoAbsoluto h2 hs
    let a := atomoCeldaV p
    have he := ReinasDoble.Cubo.enlace (by positivity) hx a a
    have hi : |diagonalLeidaV (salto n) a| ≤ 4*(A/(n:ℝ)^2) :=
      corto a (by positivity) (fun i => hx i i)
    rw [trazaBloque]
    exact ((abs_add_le _ _).trans (add_le_add (productoAbsoluto he hu)
      (productoAbsoluto hi ((abs_sub _ _).trans (add_le_add hv hu))))).trans_eq
        (by unfold T; ring)
  apply le_of_eq
  rw [sum_const,nsmul_eq_mul,card_univ]
  simp only [PuntoV,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  ring

theorem acotaExterior :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, |ReinasTriple.Malla.exterior n| ≤ B := by
  obtain ⟨C,hc,hC⟩ := acotaContacto
  obtain ⟨P,N,_,_,T,D,ht,hd,h⟩ := fisicas
  obtain ⟨E,he,hE⟩ := corriente (amplifica (X:=restoGram) (Y:=muestraJ N.J) ht hd h)
  refine ⟨C+E,add_nonneg hc he,?_⟩
  filter_upwards [hC,hE] with n h₁ h₂
  exact (abs_add_le _ _).trans (add_le_add h₁ (h₂ ()).1)

def traza (n : ℕ) := (matrizResto n).trace

theorem acotaTraza :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, traza n ∈ Set.Icc (-B) B := by
  obtain ⟨A,_,hA⟩ := acotaExterior
  obtain ⟨B,_,hB⟩ := acotada simpleConcorde
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB,eventually_ge_atTop 128,detFisPos] with n ha hb hn hd
  have hp : 0<n := by omega
  have ht : traza n = ReinasTriple.Malla.exterior n - promedioPlano (simple n) := by
    rw [traza,← trazaResto hp,exacta hn hd,add_sub_cancel_right]
  rw [ht,Set.mem_Icc,← abs_le]
  have hc : |promedioPlano (simple n)| ≤ B := by
    have ht := cotaPromedioPlano hp (g:=simple n) (f:=fun _ => 0) (B:=B) (by simpa using hb)
    simpa [promedioPlano] using ht
  exact (abs_sub _ _).trans (add_le_add ha hc)

theorem subsucesion (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ∃ b : ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (traza ∘ (φ ∘ ψ)) atTop (𝓝 b) := by
  obtain ⟨B,hB⟩ := acotaTraza
  have hh : ∀ᶠ n : ℕ in atTop, (traza ∘ φ) n ∈ Set.Icc (-B) B := hφ.eventually hB
  obtain ⟨b,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  exact ⟨b,ψ,hψ,ht⟩

def Acumula (b : ℝ) := ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (traza ∘ φ) atTop (𝓝 b)

theorem existe : ∃ b : ℝ, Acumula b := by
  obtain ⟨b,ψ,hψ,ht⟩ := subsucesion id tendsto_id
  exact ⟨b,ψ,hψ.tendsto_atTop,ht⟩

theorem unicidad :
    (∃ b : ℝ, Tendsto ReinasTriple.Malla.exterior atTop (𝓝 b)) ↔
      ∀ a b, Acumula a → Acumula b → a = b := by
  rw [criterio]
  constructor
  · rintro ⟨b,h⟩ x y ⟨φ,hφ,hx⟩ ⟨ψ,hψ,hy⟩
    exact (tendsto_nhds_unique hx (h.comp hφ)).trans (tendsto_nhds_unique (h.comp hψ) hy)
  intro h
  obtain ⟨a,ha⟩ := existe
  refine ⟨a,tendsto_of_subseq_tendsto ?_⟩
  intro φ hφ
  obtain ⟨b,ψ,hψ,hb⟩ := subsucesion φ hφ
  have he : b = a := h b a ⟨φ ∘ ψ,hφ.comp hψ.tendsto_atTop,hb⟩ ha
  subst b
  exact ⟨ψ,hb⟩

end Compacidad

end
end ReinasC2Paso.Exterior

