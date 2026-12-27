import ReinasC2Comparacion

/-! Segunda inserción en una rama física. La respuesta de la marca conserva
los dos productos cruzados, incluso si la pareja no es admisible. -/
namespace ReinasC2Conjunto.Pares
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def dosSitios (A : Interior.Fuente) (e z : At) : Dos :=
  if z ∈ disponibles (catalogo n D) L {e} then Interior.fijada Y {z,e} A else 0

def conjunta (A : Interior.Fuente) (e z : At) : Dos :=
  dosSitios Y A e z - anclada Y A e * anclada Y (Interior.axial R) z

def ordinaria (e z : At) := conjunta Y (Interior.axial R) e z

def marcada (e z : At) : Dos :=
  conjunta Y (Interior.marca R) e z -
    (anclada Y (Interior.marca R) z - dos (selloN Y) * anclada Y (Interior.axial R) z) *
      anclada Y (Interior.axial R) e -
    dos (selloN Y) * ordinaria Y e z

theorem doble (e z : At) :
    marcada Y e z =
    dosSitios Y (Interior.marca R) e z -
    anclada Y (Interior.marca R) e * anclada Y (Interior.axial R) z -
    anclada Y (Interior.marca R) z * anclada Y (Interior.axial R) e -
    dos (selloN Y) * (dosSitios Y (Interior.axial R) e z -
      2 * anclada Y (Interior.axial R) e * anclada Y (Interior.axial R) z) := by
  unfold marcada ordinaria conjunta
  ring

theorem pares (A : Interior.Fuente) (e : At) :
    Interior.extensiones Y {e} A =
      ∑ z ∈ activos n D L, Interior.sitio Y z * dosSitios Y A e z := by
  simp only [Interior.extensiones,dosSitios,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter]
  rw [inter_eq_right.mpr (show disponibles (catalogo n D) L {e} ⊆
      activos n D L from filter_subset _ _)]

theorem derivada (A : Interior.Fuente) (e : At) (he : e ∈ activos n D L) :
    Suma (activos n D L) (Interior.sitio Y) (anclada Y A e) (conjunta Y A e) := by
  unfold Suma
  have h := Interior.porConjunto Y {e} A
  rw [← ancladaActiva Y A e he,pares,sumaAnclada,mul_sum,← sum_sub_distrib] at h
  rw [h]
  exact sum_congr rfl fun z _ => by unfold conjunta; ring

theorem derivadaU (e : At) (he : e ∈ activos n D L) :
    Suma (activos n D L) (Interior.sitio Y)
      (anclada Y (Interior.axial R) e - 1) (ordinaria Y e) := by
  rw [Suma,map_sub,show dz (1:Dos) = 0 by simp [dz],sub_zero]
  exact derivada Y _ e he

theorem derivadaV (e : At) (he : e ∈ activos n D L) :
    Suma (activos n D L) (Interior.sitio Y)
      (anclada Y (Interior.marca R) e - dos (selloN Y) * anclada Y (Interior.axial R) e)
      (marcada Y e) := by
  have h₁ := derivada Y (Interior.marca R) e he
  have h₂ := derivada Y (Interior.axial R) e he
  have h₃ := Interior.fijaMarca Y
  unfold Suma at *
  rw [sumaAnclada,sumaAnclada] at h₃
  rw [map_sub,dzProducto,h₁,h₂,h₃]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by unfold marcada ordinaria; ring

def dosPesos (G : At → At → Dos) (e : At) (a g : ℕ) :=
  ∑ z ∈ activos n D L, ∑ i ∈ range (a+1),
    amplitud Y i z * lee (G e z) (a-i) g

theorem ordenU (e : At) (he : e ∈ activos n D L) (a g : ℕ) :
    ((a:ℂ)+1) * fuenteU Y e (a+1) g = dosPesos Y (ordinaria Y) e a g := by
  have h := derivadaU Y e he
  unfold Suma at h
  unfold fuenteU Raiz.lectura
  rw [Nat.add_zero,← leeD,h,leeFin]
  exact sum_congr rfl fun z _ => Interior.coefSitio Y z _ _ _

theorem ordenV (e : At) (he : e ∈ activos n D L) (a g : ℕ) :
    ((a:ℂ)+1) * fuenteV Y e (a+1) g = dosPesos Y (marcada Y) e a g := by
  have h := derivadaV Y e he
  unfold Suma at h
  unfold fuenteV Raiz.lectura
  rw [Nat.add_zero,← leeD,h,leeFin]
  exact sum_congr rfl fun z _ => Interior.coefSitio Y z _ _ _

/-- La proyección axial vale por capa. La deducimos de la suma ya probada,
sustrayendo exactamente las capas precedentes. -/
theorem todos (k : ℕ) (i g : ℕ) (F : Respuesta) :
    capa Y 0 0 k i g F =
      ∑ e ∈ activos n D L, amplitud Y k e * F e i g := by
  induction k using Nat.strong_induction_on generalizing i F with
  | h k ih =>
    let Z : Respuesta := fun e j l => F e (i+j) l
    have h : (∑ j ∈ range (k+1), capa Y 0 0 j (k-j) g Z) =
        ∑ j ∈ range (k+1), ∑ e ∈ activos n D L, amplitud Y j e * Z e (k-j) g := by
      have hr := (reparte Y 0 0 k g Z).symm.trans (ReinasC2Campo.Marca.reduce Y 0 0 k g Z)
      conv_rhs => rw [sum_comm]
      simpa only [capa,vertical,ejes,sum_add_distrib] using hr
    rw [sum_range_succ,sum_range_succ,Nat.sub_self] at h
    have h₀ : (∑ j ∈ range k, capa Y 0 0 j (k-j) g Z) =
        ∑ j ∈ range k, ∑ e ∈ activos n D L, amplitud Y j e * Z e (k-j) g :=
      sum_congr rfl fun j hj => ih j (mem_range.mp hj) _ _
    rw [h₀] at h
    exact add_left_cancel h

def lado (G : At → At → Dos) (F : Respuesta) (a g : ℕ) :=
  ∑ k ∈ range a, ∑ e ∈ activos n D L, amplitud Y k e *
    (dosPesos Y G e (a-k-1) g / (((a-k-1:ℕ):ℂ)+1) - F e (a-k) g)

theorem igual (G : At → At → Dos) (H F : Respuesta)
    (h : ∀ e ∈ activos n D L, ∀ a g : ℕ, ((a:ℂ)+1) * H e (a+1) g = dosPesos Y G e a g)
    (a g : ℕ) :
    corta Y a g (H - F) = lado Y G F a g := by
  refine sum_congr rfl fun k hk => ?_
  rw [todos]
  refine sum_congr rfl fun e he => ?_
  have h₁ := mem_range.mp hk
  have hh := h e he (a-k-1) g
  rw [show a-k-1+1 = a-k by omega] at hh
  have hp : (((a-k-1:ℕ):ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a-k-1)
  have e' : H e (a-k) g = dosPesos Y G e (a-k-1) g / (((a-k-1:ℕ):ℂ)+1) :=
    (eq_div_iff hp).mpr ((mul_comm _ _).trans hh)
  simp only [Pi.sub_apply,e']

theorem porPares :
    ReinasC2Comparacion.Respuestas.Pendiente Y ↔
    (∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → lado Y (ordinaria Y) (redU Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → lado Y (marcada Y) (redV Y a g) a g = 0) := by
  have hu (a g : ℕ) := igual Y (ordinaria Y) (fuenteU Y) (redU Y a g) (ordenU Y) a g
  have hv (a g : ℕ) := igual Y (marcada Y) (fuenteV Y) (redV Y a g) (ordenV Y) a g
  simp only [ReinasC2Comparacion.Respuestas.Pendiente,saldoU,saldoV,hu,hv]

theorem insertionEq (e z : At) : insert z ({e} : Atomos) = insert e {z} := by
  ext a
  simp [or_comm]

theorem reciproca (A : Interior.Fuente) (e z : At) (he : e ∈ activos n D L)
    (hz : z ∈ activos n D L) : dosSitios Y A e z = dosSitios Y A z e := by
  have eq : z ∈ disponibles (catalogo n D) L {e} ↔ e ∈ disponibles (catalogo n D) L {z} := by
    unfold activos at he hz
    simp only [disponibles,mem_filter,he,hz,mem_singleton,insertionEq e z,
      show (z ≠ e) = (e ≠ z) from propext ne_comm]
  unfold dosSitios
  exact if_congr eq (congrArg (fun S => Interior.fijada Y S A)
    (show ({z,e} : Atomos) = {e,z} by ext a; simp [or_comm])) rfl

theorem simetria (e z : At) (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    ordinaria Y e z = ordinaria Y z e ∧ marcada Y e z = marcada Y z e := by
  constructor
  · unfold ordinaria conjunta
    rw [reciproca Y _ _ _ he hz,mul_comm]
  · rw [doble,doble,reciproca Y (Interior.marca R) e z he hz,
      reciproca Y (Interior.axial R) e z he hz]
    ring

/-- Primera capa pendiente, con todas las parejas ordenadas incluido e=z. -/
theorem uno (G : At → At → Dos) (F : Respuesta) (g : ℕ) :
    lado Y G F 1 g =
      ∑ e ∈ activos n D L, amplitud Y 0 e *
       ((∑ z ∈ activos n D L, amplitud Y 0 z * lee (G e z) 0 g) - F e 1 g) := by
  simp only [lado,sum_range_one,Nat.sub_zero,Nat.sub_self,Nat.cast_zero,
    zero_add,div_one,dosPesos]


def par (G : At → At → Dos) (k i j g : ℕ) : ℂ :=
  ∑ e ∈ activos n D L, ∑ z ∈ activos n D L,
    amplitud Y k e * (amplitud Y i z * lee (G e z) j g)

def red (F : Respuesta) (k i g : ℕ) : ℂ :=
  ∑ e ∈ activos n D L, amplitud Y k e * F e i g

theorem traspuesta (G : At → At → Dos)
    (hs : ∀ e ∈ activos n D L, ∀ z ∈ activos n D L, G e z = G z e)
    (k i j g : ℕ) : par Y G k i j g = par Y G i k j g := by
  unfold par
  rw [sum_comm]
  refine sum_congr rfl fun z hz => sum_congr rfl fun e he => ?_
  rw [hs e he z hz,mul_left_comm]

theorem descompone (G : At → At → Dos) (F : Respuesta) (a g : ℕ) :
    lado Y G F a g =
      ∑ k ∈ range a, ((∑ i ∈ range (a-k), par Y G k i (a-k-1-i) g) /
        (((a-k-1:ℕ):ℂ)+1) - red Y F k (a-k) g) := by
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  simp only [mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div,red]
  congr 2
  unfold dosPesos par
  rw [show a-k-1+1 = a-k by omega]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_sum]
  rw [sum_comm]

/-- Las dos derivaciones de peso se cobran con 1/2 y 1. Un único
término simétrico paga ambas, incluso en la diagonal e = z. -/
theorem conjuntaDos (G : At → At → Dos)
    (hs : ∀ e ∈ activos n D L, ∀ z ∈ activos n D L, G e z = G z e)
    (F : Respuesta) (g : ℕ) :
    lado Y G F 2 g = (par Y G 0 0 1 g + 3*par Y G 1 0 0 g)/2 -
      (red Y F 0 2 g + red Y F 1 1 g) := by
  rw [descompone]
  norm_num [sum_range_succ]
  rw [traspuesta Y G hs 0 1 0 g]
  ring

theorem mismaCasilla (e : At) :
    ordinaria Y e e = -(anclada Y (Interior.axial R) e)^2 ∧
    marcada Y e e = -2 * anclada Y (Interior.axial R) e *
      (anclada Y (Interior.marca R) e - dos (selloN Y) * anclada Y (Interior.axial R) e) := by
  have h : e ∉ disponibles (catalogo n D) L {e} := by simp [disponibles]
  rw [doble]
  simp only [ordinaria,conjunta,dosSitios,if_neg h]
  constructor <;> ring

end
end ReinasC2Conjunto.Pares
