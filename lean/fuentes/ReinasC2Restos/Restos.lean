import ReinasC2Fisica

/-! Artículo 6, inserciones. La identidad factorial se transporta con
la reserva de sitios, antes de tomar el cociente y de abrir los dos
extremos. La convolución auxiliar conserva el término sin sitios. -/
namespace ReinasC2Restos.Restos
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasUnion ReinasOperador
open ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto ReinasC2Respuesta
open ReinasEnlace.General (resta selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3200

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)
    {A F : Interior.Fuente} {h : Aux}

def factor (R : Finset ℕ) : Interior.Fuente :=
  fun T g => (coefIns (cuentaFila R T) g : ℂ)

def fondo : Aux := Fuente.sin 0 + Fuente.dif 0

theorem sumaInicial (R : Finset ℕ) (T : Atomos) :
    PowerSeries.mk ((Interior.axial R + Interior.marca R) T) =
      fondo * PowerSeries.mk (factor R T) := by
  have h₀ : PowerSeries.mk ((Interior.axial R + Interior.marca R) T) =
      Fuente.sin (cuentaFila R T) + Fuente.dif (cuentaFila R T) := by
    apply PowerSeries.ext
    intro g
    rw [map_add,Fuente.sin,Fuente.dif,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    rfl
  rw [h₀,Fuente.identidad,mul_comm]
  rfl

theorem mueve (n : ℕ) (D L e : Finset ℕ)
    (hf : ∀ T, PowerSeries.mk (A T) = h * PowerSeries.mk (F T)) (T : Atomos) :
    PowerSeries.mk (Interior.cambio (n:=n) (D:=D) (L:=L) e A T) =
      h * PowerSeries.mk (Interior.cambio (n:=n) (D:=D) (L:=L) e F T) := by
  have paso (G : Interior.Fuente) :
      PowerSeries.mk (Interior.cambio (n:=n) (D:=D) (L:=L) e G T) =
        (if e ∈ disponibles (catalogo n D) L T then PowerSeries.mk (G (insert e T)) else 0) -
          PowerSeries.mk (G T) := by
    apply PowerSeries.ext
    intro g
    by_cases he : e ∈ disponibles (catalogo n D) L T <;>
      simp [Interior.cambio,resta,he]
  rw [paso,paso,hf (insert e T),hf T,mul_sub,mul_ite,mul_zero]

/-- La convolución en el grado auxiliar conmuta con todas las
inserciones, incluidas las que encuentran una etiqueta ya usada. -/
theorem transporta (hf : ∀ T, PowerSeries.mk (A T) = h * PowerSeries.mk (F T)) :
    Interior.conectada Y A = PowerSeries.C Aux h * Interior.conectada Y F := by
  apply mul_right_cancel₀ (Interior.fondoNe Y)
  rw [Interior.factoriza,mul_assoc,Interior.factoriza]
  apply extDos
  intro a g
  induction a using Nat.strong_induction_on generalizing A F with
  | h a ih =>
    cases a with
    | zero =>
      rw [lee,lee,PowerSeries.coeff_C_mul]
      apply congrArg (PowerSeries.coeff ℂ g)
      rw [dos,dos,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
      have hi (G : Interior.Fuente) : Interior.bruta Y G 0 = G ∅ :=
        funext (Interior.empieza Y G)
      rw [hi,hi,hf]
    | succ a =>
      apply mul_left_cancel₀ (show (a:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero a)
      rw [← leeD,← leeD,dzProducto,show dz (PowerSeries.C Aux h) = 0 from PowerSeries.derivative_C h,
        mul_zero,add_zero,Interior.extrae,Interior.extrae,Interior.transfiere,Interior.transfiere,
        mul_sum,leeFin,leeFin]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_left_comm (PowerSeries.C Aux h),Interior.coefSitio,Interior.coefSitio]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [ih (a-i) (by omega) (mueve n D L e hf)]

theorem reserva (T : Atomos) :
    Interior.fijada Y T (Interior.axial R) + Interior.fijada Y T (Interior.marca R) =
    PowerSeries.C Aux fondo * Interior.fijada Y T (factor R) := by
  unfold Interior.fijada
  rw [← Interior.suma]
  apply transporta
  intro U
  by_cases hu : T = ∅ ∨ Disjoint T U ∧ cabe (catalogo n D) L (T ∪ U)
  · have hx (G : Interior.Fuente) : Interior.reserva (catalogo n D) L T G U =
        G (T ∪ U) := by funext; exact if_pos hu
    rw [Pi.add_apply,hx,hx,hx]
    exact sumaInicial R (T ∪ U)
  have hz (G : Interior.Fuente) : Interior.reserva (catalogo n D) L T G U =
      0 := by funext; exact if_neg hu
  rw [Pi.add_apply,hz,hz,hz,zero_add]
  have hzero : PowerSeries.mk (0 : ℕ → ℂ) = 0 := by
    ext; simp
  rw [hzero,mul_zero]

theorem sinReserva :
    1 + dos (selloN Y) =
    PowerSeries.C Aux fondo * Interior.conectada Y (factor R) := by
  rw [← Interior.unidad Y,← Interior.marcada Y,← Interior.suma]
  exact transporta Y (sumaInicial R)

theorem unExtremo (e : At) :
    anclada Y (Interior.axial R) e + anclada Y (Interior.marca R) e =
    PowerSeries.C Aux fondo * anclada Y (factor R) e := by
  unfold anclada
  split
  · exact reserva Y {e}
  rw [zero_add,mul_zero]

theorem dosExtremos (e z : At) :
    Pares.dosSitios Y (Interior.axial R) e z + Pares.dosSitios Y (Interior.marca R) e z =
    PowerSeries.C Aux fondo * Pares.dosSitios Y (factor R) e z := by
  unfold Pares.dosSitios
  split
  · exact reserva Y {z,e}
  rw [zero_add,mul_zero]

/-- Se conservan los dos productos cruzados y la fuente sin reserva. -/
def combinado (e z : At) : Dos :=
  Pares.dosSitios Y (factor R) e z -
    anclada Y (factor R) e * anclada Y (Interior.axial R) z -
    anclada Y (factor R) z * anclada Y (Interior.axial R) e +
    Interior.conectada Y (factor R) *
      (anclada Y (Interior.axial R) e * anclada Y (Interior.axial R) z -
       Pares.ordinaria Y e z)

theorem directa (e z : At) : Pares.marcada Y e z = PowerSeries.C Aux fondo * combinado Y e z := by
  rw [Pares.doble,combinado,mul_add (PowerSeries.C Aux fondo),mul_sub (PowerSeries.C Aux fondo),
    mul_sub (PowerSeries.C Aux fondo), ← mul_assoc (PowerSeries.C Aux fondo) (anclada Y (factor R) e),
    ← mul_assoc (PowerSeries.C Aux fondo) (anclada Y (factor R) z),
    ← mul_assoc (PowerSeries.C Aux fondo) (Interior.conectada Y (factor R)),
    ← dosExtremos Y e z,← unExtremo Y e,← unExtremo Y z,← sinReserva Y]
  unfold Pares.ordinaria Pares.conjunta
  ring


open ReinasC2Radios.Firma (amplitud)

/-- Suma del triángulo en el anillo auxiliar. Se fija el corte en cada
coeficiente del catálogo, sin extraer la marca del grado equivocado. -/
def proyectada (G : At → At → Dos) (a : ℕ) : Aux :=
  ∑ k ∈ range a, ∑ i ∈ range (a-k), ∑ e ∈ activos n D L, ∑ z ∈ activos n D L,
    PowerSeries.C ℂ (amplitud Y k e * amplitud Y i z / (((a-k-1:ℕ):ℂ)+1)) *
      PowerSeries.coeff Aux (a-k-1-i) (G e z)

theorem proyectaConstante (G : At → At → Dos) (a : ℕ) (c : Aux) :
    proyectada Y (fun e z => PowerSeries.C Aux c * G e z) a = c * proyectada Y G a := by
  simp only [proyectada,mul_sum,PowerSeries.coeff_C_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
  ring

def catalogada (H : ℕ → Red.Doble) (a : ℕ) : Aux :=
  PowerSeries.mk fun g => PowerSeries.coeff ℂ g (proyectada Y (fun e z => dos (H g e z)) a)

theorem diferencia (G : At → At → Dos) (H : ℕ → Red.Doble) (a g : ℕ) :
    Red.diferencia Y G (H g) a g =
      PowerSeries.coeff ℂ g (proyectada Y G a - catalogada Y H a) := by
  rw [map_sub,catalogada,PowerSeries.coeff_mk]
  simp only [Red.diferencia,Red.proyecta,proyectada,map_sum,PowerSeries.coeff_C_mul,
    ← sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
  unfold lee dos
  simp only [PowerSeries.coeff_mk]
  ring

def precioU (a : ℕ) := proyectada Y (Pares.ordinaria Y) a - catalogada Y (Red.podadoU Y a) a

def precioV (a : ℕ) := fondo * proyectada Y (combinado Y) a - catalogada Y (Red.podadoV Y a) a

open ReinasC2Cierre.Inserciones (ordinarios restoOrdinario)

theorem residuoU (a g : ℕ) (ha : a < ordenInsercion J n) :
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (ordinarios Y a g) a g =
      PowerSeries.coeff ℂ g (precioU Y a) := by
  rw [← restoOrdinario Y a g ha,precioU,← diferencia]
  exact (Triangulo.frontera Y _ _ _ a g
    (fun e he z hz => (Pares.simetria Y e z he hz).1)
    (by rw [← Red.identidadU]; exact Red.simU Y a g)
    (fun k i => Compresion.fuenteU Y k i g)).symm

theorem residuoV (a g : ℕ) :
    Triangulo.resto Y (Pares.marcada Y) Compresion.marcaNormal (Red.podadoV Y a g) a g =
      PowerSeries.coeff ℂ g (precioV Y a) := by
  have h : Pares.marcada Y = (fun e z => PowerSeries.C Aux fondo * combinado Y e z) :=
    funext fun e => funext (directa Y e)
  rw [precioV,← proyectaConstante,← h,← diferencia]
  exact (Triangulo.frontera Y _ _ _ a g
    (fun e he z hz => (Pares.simetria Y e z he hz).2)
    (by rw [← Red.identidadV]; exact Red.simV Y a g)
    (fun k i => Compresion.fuenteV Y k i g)).symm


/-- La corrección constante se conserva. No se sustituye el grado
cero por un valor ficticio del catálogo reducido. -/
def limpio (Y₀ : Aux) := Y₀ - PowerSeries.C ℂ (PowerSeries.constantCoeff ℂ Y₀)

theorem sinConstante (P : Aux) (G : ℕ) :
    (∀ g ≤ G, 0 < g → PowerSeries.coeff ℂ g P = 0) ↔
    (PowerSeries.X : Aux)^(G+1) ∣ limpio P := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h g hg
    cases g with
    | zero => simp [limpio]
    | succ g =>
      rw [limpio,map_sub,PowerSeries.coeff_succ_C,sub_zero]
      exact h _ (by omega) (by omega)
  intro h g hg hp
  have hh := h g (by omega)
  rw [limpio,map_sub,PowerSeries.coeff_C,if_neg hp.ne',sub_zero] at hh
  exact hh

theorem fondoUno : PowerSeries.constantCoeff ℂ fondo = 1 := by
  rw [fondo,map_add,Fuente.sin,Fuente.dif,PowerSeries.constantCoeff_mk,PowerSeries.constantCoeff_mk,
    ReinasComponentes.brutoInicial,ReinasComponentes.diferenciaCero,add_zero]

def desmarcada (a : ℕ) := proyectada Y (combinado Y) a -
    fondo⁻¹ * (catalogada Y (Red.podadoV Y a) a +
      PowerSeries.C ℂ (PowerSeries.constantCoeff ℂ (precioV Y a)))

theorem desmarca (a : ℕ) : fondo * desmarcada Y a = limpio (precioV Y a) := by
  rw [desmarcada,mul_sub,← mul_assoc,PowerSeries.mul_inv_cancel _ (show
    PowerSeries.constantCoeff ℂ fondo ≠ 0 by rw [fondoUno]; exact one_ne_zero),one_mul,
    ← sub_sub,limpio]
  rfl

theorem sinFondo (a G : ℕ) :
    (∀ g ≤ G, 0 < g → PowerSeries.coeff ℂ g (precioV Y a) = 0) ↔
    (PowerSeries.X : Aux)^(G+1) ∣ desmarcada Y a := by
  rw [sinConstante,← desmarca]
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h fondo⟩
  have he := dvd_mul_of_dvd_left h fondo⁻¹
  rwa [mul_comm fondo, mul_assoc,PowerSeries.mul_inv_cancel _ (show
    PowerSeries.constantCoeff ℂ fondo ≠ 0 by rw [fondoUno]; exact one_ne_zero),mul_one] at he

open ReinasCierreDos.Borde (bajoU bajoV)

def ordinario (a : ℕ) : Aux := if a = 2 then limpio (precioU Y a) else precioU Y a

theorem sinBorde (a G : ℕ) (ha : 2 ≤ a) :
    (∀ g ≤ G, ¬ bajoU a g → PowerSeries.coeff ℂ g (precioU Y a) = 0) ↔
    (PowerSeries.X : Aux)^(G+1) ∣ ordinario Y a := by
  by_cases h : a = 2
  · have hb (g : ℕ) : (¬ bajoU a g) ↔ 0 < g := by unfold bajoU; omega
    simp only [ordinario,if_pos h,hb,sinConstante]
  have hb (g : ℕ) : ¬ bajoU a g := by unfold bajoU; omega
  rw [ordinario,if_neg h,PowerSeries.X_pow_dvd_iff]
  exact ⟨fun H g hg => H g (by omega) (hb g),fun H g hg _ => H g (by omega)⟩

def dosRestos : Prop :=
    (∀ a < ordenInsercion J n, 2 ≤ a →
        (PowerSeries.X : Aux)^(gradoAux (ordenInsercion J n) J + 1) ∣ ordinario Y a) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a →
        (PowerSeries.X : Aux)^(gradoAux (ordenInsercion J n) J + 1) ∣ desmarcada Y a)

theorem hojasIff {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) :
    ReinasC2Fisica.Hijas.hojas Y x y ↔ dosRestos Y := by
  unfold ReinasC2Fisica.Hijas.hojas dosRestos
  apply and_congr
  · refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun ha' => ?_
    simp only [← ReinasC2Fisica.Hijas.ordinario Y hx hy,residuoU Y _ _ ha]
    exact sinBorde Y a _ ha'
  refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun ha' => ?_
  have hb (g : ℕ) : (¬ bajoV (a+1) g) ↔ 0 < g := by unfold bajoV; omega
  simp only [← ReinasC2Fisica.Hijas.marcado Y hx hy,residuoV,hb]
  exact sinFondo Y a _

end
end ReinasC2Restos.Restos
