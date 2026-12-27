import ReinasC2Cierre.Pares
import ReinasC2Cierre.Jacobi

/-! Dos términos de la primera traza, con y sin igualdad de las familias. -/
namespace ReinasC2Cierre.Celdas
open ReinasC2Cierre.Pares ReinasC2Cierre.Jacobi
open ReinasCoste (Fam lineaC)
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
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400

variable {n : ℕ}

def clave (i : LineasD n) := lineaDe n (enumera (raiz n) i)
def familia (i : LineasD n) : Fam := (clave i).1

theorem esLinea (e : PuntoV n) {i : LineasD n}
    (hi : i ∈ inc n (raiz n) (atomoCeldaV e)) :
    clave i = lineaC n (familia i) e := by
  rw [reduce_mem,soporteCeldaV] at hi
  exact (claveLinea _ e).mp hi

theorem cuatroFamilias (e : PuntoV n) (g : Fam → ℝ) :
    (∑ i ∈ inc n (raiz n) (atomoCeldaV e), g (familia i)) = ∑ F, g F := by
  let I := inc n (raiz n) (atomoCeldaV e)
  have inj : Set.InjOn familia (I : Set (LineasD n)) := by
    intro i hi j hj h
    apply enum_iny _
    apply lineaIny n
    change clave i = clave j
    rw [esLinea e hi,esLinea e hj,h]
  have eq : I.image familia = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj]
    have hc : I.card = 4 :=
      (ReinasTrayecto.soporte n (raiz n) _).2.2.mpr ⟨e.1,e.2,soporteCeldaV e⟩
    rw [hc]
    decide
  exact (sum_image (f:=g) inj).symm.trans (congrArg (fun s => ∑ F ∈ s, g F) eq)

theorem leeCampo (hn : 0<n) (hq : ∃ q, EsPunto n (raiz n) 0 q)
    (i j : LineasD n) : d n i j = (tabla n).d (clave i) (clave j) := by
  have hx : (fun i j : Fin n => tablaRaiz n i j / n) = casillaRaiz n := by
    funext a b
    rw [tablaRaiz,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    rfl
  change d n i j = ReinasCoste.campoFis n (fun a b => tablaRaiz n a b / n) _ _
  have hi : clave i ∈ ReinasCoste.todasFis n := (indiceRaiz n i).property
  have hj : clave j ∈ ReinasCoste.todasFis n := (indiceRaiz n j).property
  rw [d,identificaMatriz hn hq,Matrix.submatrix_apply,hx,ReinasCoste.campoFis,
    ReinasCoste.nucleoDe,dif_pos (And.intro hi hj)]
  rfl

def par (e : PuntoV n) (F G : Fam) :=
  (tabla n).d (lineaC n F e) (lineaC n G e)

theorem entradas (hn : 0<n) (hq : ∃ q, EsPunto n (raiz n) 0 q)
    (e : PuntoV n) :
    enlaceV (d n) (atomoCeldaV e) (atomoCeldaV e) = ∑ F, ∑ G, par e F G ∧
    diagonalLeidaV (d n) (atomoCeldaV e) = ∑ F, par e F F := by
  constructor
  · rw [enlaceV,← cuatroFamilias e (fun F => ∑ G, par e F G)]
    refine sum_congr rfl fun i hi => ?_
    rw [← cuatroFamilias e (par e (familia i))]
    refine sum_congr rfl fun j hj => ?_
    rw [leeCampo hn hq,esLinea e hi,esLinea e hj]
    rfl
  · rw [diagonalLeidaV,← cuatroFamilias e (fun F => par e F F)]
    refine sum_congr rfl fun i hi => ?_
    rw [leeCampo hn hq,esLinea e hi]
    rfl

def suma (n : ℕ) (F G : Fam) := ∑ e : PuntoV n, aporte1 n (atomoCeldaV e) * par e F G

theorem escala (hn : 0<n) (F G : Fam) :
    suma n F G = 3 * contraccion F G n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  change suma n F G = 3 * ((n:ℝ) * ∑ e : PuntoV n, (tablaRaiz n e.1 e.2 / n)^2 * par e F G)
  rw [suma,mul_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h := aporteCeldaV e
  have he : (0:ℝ) ≠ n := hp.ne
  rw [show aporte1 n (atomoCeldaV e) = 3 * (tablaRaiz n e.1 e.2)^2 / n from
    (eq_div_iff he.symm).mpr (by rw [mul_comm]; exact h)]
  field_simp <;> ring

theorem soporte (u : At n → ℝ) :
    (∑ a, u a * aporte1 n a) =
      ∑ e : PuntoV n, aporte1 n (atomoCeldaV e) * u (atomoCeldaV e) := by
  rw [← sumaCeldasV (fun a => aporte1 n a * u a),interiorT,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [(fuenteJota a).2,campoJota]
  split <;> ring

theorem dos (hn : 0<n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    3*(n:ℝ)*Jacobi.directa n = ∑ F, ∑ G, suma n F G ∧
    (∑ i, d n i i * baseV n i) = ∑ F, suma n F F := by
  constructor
  · rw [← sumaDirecta,soporte (fun a => enlaceV (d n) a a)]
    simp_rw [(fun e => (entradas hn hq e).1),mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun F _ => sum_comm
  · simp only [baseV]
    rw [incidenciaV (fun i => d n i i) (aporte1 n),
      soporte (fun a => ∑ i ∈ inc n (raiz n) a, d n i i)]
    change (∑ e : PuntoV n, aporte1 n (atomoCeldaV e) *
      diagonalLeidaV (d n) (atomoCeldaV e)) = _
    simp_rw [(fun e => (entradas hn hq e).2),mul_sum]
    exact sum_comm

theorem cubiertas :
    ∃ x y : ℝ,
      ReinasExistencia.Plano (fun n : ℕ => 3*(n:ℝ)*Jacobi.directa n) x ∧
      ReinasExistencia.Plano (fun n : ℕ => ∑ i, d n i i * baseV n i) y := by
  let t := fun F G => (todos F G).choose
  have h (F G : Fam) : ReinasExistencia.Plano (fun n => suma n F G) (3*t F G) :=
    ReinasCoste.fc_plano_congr (fun n hn => (escala hn F G).symm)
      (ReinasCoste.fc_plano_mul (ReinasCoste.fc_plano_const 3) (todos F G).choose_spec)
  refine ⟨∑ F, ∑ G, 3*t F G,∑ F, 3*t F F,?_,?_⟩
  · refine ReinasTasas.cambiaPlano ?_ (ReinasCoste.fc_plano_sum univ
      (u:=fun F n => ∑ G, suma n F G) (t:=fun F => ∑ G, 3*t F G)
      (fun F _ => ReinasCoste.fc_plano_sum univ (u:=fun G n => suma n F G)
        (t:=fun G => 3*t F G) fun G _ => h F G))
    filter_upwards [puntoEnRaiz,eventually_gt_atTop 0] with n hq hn
    exact (dos hn hq).1.symm
  · refine ReinasTasas.cambiaPlano ?_ (ReinasCoste.fc_plano_sum univ
      (u:=fun F n => suma n F F) (t:=fun F => 3*t F F) (fun F _ => h F F))
    filter_upwards [puntoEnRaiz,eventually_gt_atTop 0] with n hq hn
    exact (dos hn hq).2.symm

end
end ReinasC2Cierre.Celdas
