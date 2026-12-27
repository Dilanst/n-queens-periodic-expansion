import ReinasC2Mixtas.Ternas

/-! Transporte de las dos contracciones de línea. Las líneas oblicuas
permanecen en la misma suma aunque el proyector axial se anule sobre ellas. -/
namespace ReinasC2Mixtas.Transporte
open ReinasC2Cierre.Pares ReinasC2Cierre.Jacobi
open ReinasC2Cierre.Celdas (clave familia esLinea cuatroFamilias leeCampo)
open ReinasCoste (Fam lineaC Tipo fc_plano_sum fc_plano_const fc_plano_mul)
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

theorem celda (hn : 0 < n) (e : PuntoV n) :
    masa n (atomoCeldaV e) = (tabla n).x e.1 e.2 := by
  change familiaRaiz n 0 (atomoCeldaV e) = tablaRaiz n e.1 e.2 / n
  exact (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr (by rw [mul_comm]; exact tablaCeldaV e)

theorem porLineas (hn : 0 < n) (g : Fam × ℤ → ℝ) :
    (∑ i : LineasD n, g (clave i)) =
      ∑ F : Fam, ∑ j ∈ (tabla n).lineas F, g (F,j) := by
  let s := ReinasCoste.todasFis n
  calc
    _ = ∑ j : ReinasCoste.LinFis n, g j.val :=
      (equivRaiz hn).sum_comp (fun j => g j.val)
    _ = ∑ l ∈ s, g l := by
      rw [← sum_attach s g] <;> rfl
    _ = _ := by
      unfold s ReinasCoste.todasFis
      rw [sum_biUnion]
      · refine sum_congr rfl fun F _ => ?_
        rw [sum_image]
        · rfl
        · exact (fun _ _ _ _ he => (Prod.mk.inj he).2)
      · intro F _ G _ hne
        change Disjoint ((ReinasCoste.lineasFis n F).image (Prod.mk F))
          ((ReinasCoste.lineasFis n G).image (Prod.mk G))
        rw [Finset.disjoint_left]
        intro l hl hk
        rcases mem_image.mp hl with ⟨a,_,rfl⟩
        rcases mem_image.mp hk with ⟨b,_,he⟩
        exact hne (Prod.mk.inj he).1.symm

theorem proyector (i : LineasD n) :
    E n i i = ReinasCoste.proyFis n (clave i) (clave i) := by
  simp only [E,matrizPi,Matrix.of_apply,polarRaiz]
  simp only [polarSigno]
  rfl

def cargaFis (n : ℕ) (w : Fam × ℤ → ℝ) (F M : Fam) : ℝ :=
  (n:ℝ) * ∑ e : PuntoV n, ((tabla n).x e.1 e.2)^2 *
    ∑ j ∈ (tabla n).lineas M, (tabla n).d (lineaC n F e) (M,j) * w (M,j)

theorem lectura (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q)
    (w : Fam × ℤ → ℝ) :
    (∑ i, w (clave i) * dA n i) = 3 * ∑ F, ∑ M, cargaFis n w F M := by
  let x := fun (e : PuntoV n) => (tabla n).x e.1 e.2
  let c := fun (e : PuntoV n) F M =>
    ∑ j ∈ (tabla n).lineas M, (tabla n).d (lineaC n F e) (M,j) * w (M,j)
  have h (i : LineasD n) :
      w (clave i) * dA n i =
        3*(n:ℝ) * ∑ e : PuntoV n, (x e)^2 *
          ∑ F, (tabla n).d (lineaC n F e) (clave i) * w (clave i) := by
    rw [dA,pesoCuadrado (d n i),sumaCeldasV,mul_left_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [celda hn,mul_left_comm,← cuatroFamilias e (fun F =>
        (tabla n).d (lineaC n F e) (clave i) * w (clave i))]
    unfold x
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [simetriaD i j,leeCampo hn hq j i,esLinea e hj,mul_comm]
  simp_rw [h]
  rw [← mul_sum,sum_comm]
  have he (e : PuntoV n) :
      (∑ i : LineasD n, (x e)^2 * ∑ F, (tabla n).d (lineaC n F e) (clave i) * w (clave i)) =
        ∑ F, ∑ M, (x e)^2 * c e F M := by
    rw [← mul_sum,sum_comm,mul_sum]
    refine sum_congr rfl fun F _ => ?_
    rw [← mul_sum,porLineas hn (fun l => (tabla n).d (lineaC n F e) l * w l)]
  simp_rw [he]
  rw [sum_comm,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_comm,mul_sum] <;> rfl

/-- La familia de límites puede depender de los puertos, sin requerir
una tasa común para puertos fuera del catálogo. -/
theorem sumaPlana {ι : Type*} [Fintype ι] (u : ι → ℕ → ℝ)
    (h : ∀ i, ∃ s : ℝ, ReinasExistencia.Plano (u i) s) :
    ∃ s : ℝ, ReinasExistencia.Plano (fun n => ∑ i, u i n) s :=
  ⟨_,fc_plano_sum univ (u:=u) (t:=fun i => (h i).choose) (fun i _ => (h i).choose_spec)⟩

theorem limite (a : (n : ℕ) → LineasD n → ℝ) (w : ℕ → Fam × ℤ → ℝ)
    (ha : ∀ {n : ℕ}, 0 < n → (∃ q, EsPunto n (raiz n) 0 q) →
      ∀ i, a n i = w n (clave i))
    (hw : ∀ F M, ∃ s : ℝ, ReinasExistencia.Plano (fun n => cargaFis n (w n) F M) s) :
    ∃ s : ℝ, ReinasExistencia.Plano (fun n => ∑ i, a n i * dA n i) s := by
  obtain ⟨s,hs⟩ := sumaPlana (fun F n => ∑ M, cargaFis n (w n) F M)
    (fun F => sumaPlana (fun M n => cargaFis n (w n) F M) (hw F))
  refine ⟨3*s,cambiaPlano ?_ (fc_plano_mul (fc_plano_const 3) hs)⟩
  filter_upwards [puntoEnRaiz,eventually_gt_atTop 0] with n hq hn
  simp only [ha hn hq]
  exact (lectura hn hq (w n)).symm

end
end ReinasC2Mixtas.Transporte

/-! Identificación exacta de las ternas ordenadas de la traza.
La condición de distinción pertenece a los tres puertos del primer
sitio, no a las dos casillas del sumatorio. -/
namespace ReinasC2Mixtas.Puertos
open ReinasC2Cierre.Pares ReinasC2Cierre.Jacobi
open ReinasC2Cierre.Celdas (clave familia esLinea cuatroFamilias leeCampo)
open ReinasCoste (Fam lineaC Tipo fc_plano_sum fc_plano_const fc_plano_mul)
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

abbrev Codigo := Fam × Fam × Fam × Fam

def repetido (p : Codigo) : Prop :=
  p.1 = p.2.1 ∨ p.2.2.1 = p.1 ∨ p.2.2.1 = p.2.1

def matriz (t : Tipo) (n : ℕ) : MatV n := if t = .identidad then 1 else d n

theorem claveIny : Function.Injective (clave (n:=n)) := by
  intro i j h
  exact enum_iny _ (lineaIny n h)

theorem misma (e : PuntoV n) {i j : LineasD n}
    (hi : i ∈ inc n (raiz n) (atomoCeldaV e))
    (hj : j ∈ inc n (raiz n) (atomoCeldaV e)) :
    familia i = familia j ↔ i = j := by
  refine ⟨fun h => claveIny ?_,fun h => congrArg familia h⟩
  rw [esLinea e hi,esLinea e hj,h]

theorem indice (hn : 0<n) (hq : ∃ q, EsPunto n (raiz n) 0 q)
    (t : Tipo) (i j : LineasD n) :
    matriz t n i j = Ternas.enlace t (tabla n) (clave i) (clave j) := by
  by_cases ht : t = .identidad
  · simp only [matriz,ht,if_true,Matrix.one_apply,Ternas.enlace,ReinasCoste.delta,
      claveIny.eq_iff]
  · simp only [matriz,if_neg ht,Ternas.enlace,leeCampo hn hq]

def termino (t : Tipo) (e b : PuntoV n) (p : Codigo) :=
  if repetido p then 0 else
    (tabla n).d (lineaC n p.1 e) (lineaC n p.2.1 e) *
      Ternas.enlace t (tabla n) (lineaC n p.2.2.1 e) (lineaC n p.2.2.2 b)

theorem localiza (hn : 0<n) (hq : ∃ q, EsPunto n (raiz n) 0 q)
    (t : Tipo) (e b : PuntoV n) :
    pareja (matriz t n) (atomoCeldaV e) (atomoCeldaV b) = ∑ p, termino t e b p := by
  simp only [pareja,tripleCon,Fintype.sum_prod_type]
  rw [← cuatroFamilias e (fun f => ∑ g, ∑ h, ∑ l, termino t e b (f,g,h,l))]
  refine sum_congr rfl fun i hi => ?_
  rw [← cuatroFamilias e (fun g => ∑ h, ∑ l, termino t e b (familia i,g,h,l))]
  refine sum_congr rfl fun j hj => ?_
  rw [← cuatroFamilias e (fun h => ∑ l, termino t e b (familia i,familia j,h,l))]
  refine sum_congr rfl fun k hk => ?_
  rw [← cuatroFamilias b (fun l => termino t e b (familia i,familia j,familia k,l))]
  simp only [termino,repetido,misma e hi hj,misma e hk hi,misma e hk hj]
  by_cases he : i=j ∨ k=i ∨ k=j
  · simp [he]
  · simp only [if_neg he,mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [indice hn hq,leeCampo hn hq,esLinea e hi,esLinea e hj,esLinea e hk,esLinea b hl]

def suma (t : Tipo) (p : Codigo) (n : ℕ) :=
  if repetido p then 0 else Ternas.contraccion t p.1 p.2.1 p.2.2.1 p.2.2.2 n

theorem parte (t : Tipo) (p : Codigo) (n : ℕ) :
    suma t p n =
      (n:ℝ) * ∑ e : PuntoV n, ∑ b : PuntoV n,
        ((tabla n).x e.1 e.2 * ((tabla n).x b.1 b.2)^2) * termino t e b p := by
  by_cases h : repetido p
  · simp [suma,termino,h]
  · simp only [suma,termino,if_neg h]
    rfl

theorem incompatibles (h l : Fam) (hne : h ≠ l) (f g : Fam) (n : ℕ) :
    Ternas.contraccion .identidad f g h l n = 0 := by
  simp [Ternas.contraccion,Ternas.pieza,Ternas.enlace,ReinasCoste.delta,
    ReinasCoste.Tablero.linea,hne]

theorem registro (hn : 0<n) (hq : ∃ q, EsPunto n (raiz n) 0 q)
    (t : Tipo) :
    (n:ℝ) * dosSitios (matriz t n) = ∑ p, suma t p n := by
  simp only [dosSitios,sumaCeldasV,Transporte.celda hn,localiza hn hq,parte]
  rw [← mul_sum]
  congr 1
  symm
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

end
end ReinasC2Mixtas.Puertos
