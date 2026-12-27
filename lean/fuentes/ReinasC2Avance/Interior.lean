import ReinasC2Paso

/-! Extracción de una inserción en la serie de cada fuente.
El segundo término de la derivada quita la componente que no toca
la fuente distinguida. La fuente marcada conserva su término constante. -/
namespace ReinasC2Avance.Interior
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasUnion ReinasOperador
open ReinasEnlace.General (fondo sello fondoN selloN ruta resta barre recompone arrastra)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3200

abbrev Fuente := Atomos → ℕ → ℂ

def axial (R : Finset ℕ) : Fuente := fun T => brutoW (cuentaFila R T)
def marca (R : Finset ℕ) : Fuente := fun T => diferenciaW (cuentaFila R T)

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def cambio (e : Finset ℕ) (A : Fuente) : Fuente :=
  fun T g => resta (catalogo n D) L e (fun V => A V g) T

def bruta (A : Fuente) : Serie2 := fun a g =>
  ((2*r:ℝ):ℂ)^a * ruta (catalogo n D) L (fun e => jet (viva L Y.x e)) (fun T => A T g) a

def sitio (e : Finset ℕ) : Dos :=
  dos fun i g => if g = 0 then ((i:ℂ)+1) * escalon (2*r) (viva L Y.x e) i else 0

def transfiere (F : Fuente → Dos) (A : Fuente) :=
  ∑ e ∈ fibrasFila (catalogo n D) L, sitio Y e * F (cambio (n:=n) (D:=D) (L:=L) e A)

theorem empieza (A : Fuente) (g : ℕ) : bruta Y A 0 g = A ∅ g := by
  simp [bruta,ruta]

theorem coefSitio (e : Finset ℕ) (X : Dos) (a g : ℕ) :
    lee (sitio Y e * X) a g =
      ∑ i ∈ range (a+1), (((i:ℂ)+1) * escalon (2*r) (viva L Y.x e) i) *
        lee X (a-i) g := by
  rw [leePor]
  refine sum_congr rfl fun i _ => ?_
  simp [estrella,sitio,leeDos,ite_mul]

theorem extrae (A : Fuente) :
    dz (dos (bruta Y A)) = transfiere Y (fun F => dos (bruta Y F)) A := by
  apply extDos
  intro a g
  have hn : (a:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  rw [leeD,leeDos,transfiere,leeFin]
  simp only [coefSitio,leeDos]
  conv_rhs => rw [sum_comm]
  unfold bruta
  rw [ruta,mul_left_comm,mul_div_cancel₀ _ hn,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  have hi' := mem_range.mp hi
  refine sum_congr rfl fun e _ => ?_
  have h : ((2*r:ℝ):ℂ)^(a+1) = ((2*r:ℝ):ℂ)^(i+1)*((2*r:ℝ):ℂ)^(a-i) := by
    rw [← pow_add,show i+1+(a-i) = a+1 by omega]
  rw [h,escalon]
  unfold cambio
  ring

def conectada (A : Fuente) : Dos :=
  dos fun a g => barre (fondo Y) (bruta Y A) (a+1+3*g) a g

theorem factoriza (A : Fuente) :
    conectada Y A * dos (fondo Y) = dos (bruta Y A) := by
  apply extDos
  intro a g
  rw [conectada,ReinasCierreDos.Productos.lectura,leeDos]
  exact recompone _ _ (Identidad.unidad Y) a g

theorem fondoNe : dos (fondo Y) ≠ 0 := by
  intro h
  have e := leeDos (fondo Y) 0 0
  rw [h,leeCero,Identidad.unidad] at e
  exact zero_ne_one e

theorem raices (A : Fuente) :
    transfiere Y (conectada Y) A * dos (fondo Y) = dz (dos (bruta Y A)) := by
  rw [extrae,transfiere,transfiere,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_assoc,factoriza]

theorem ordinaria :
    transfiere Y (conectada Y) (axial R) = dos (fondoN Y) := by
  apply mul_right_cancel₀ (fondoNe Y)
  rw [raices,show bruta Y (axial R) = fondo Y from rfl]
  apply extDos
  intro a g
  rw [leeD,leeDos,ReinasCierreDos.Productos.lectura]
  exact (ReinasEnlace.General.leyes Y a g).1.symm

theorem marcada : conectada Y (marca R) = dos (selloN Y) := rfl

def ligada (F : Fuente → Dos) (A : Fuente) :=
  transfiere Y F A - F A * transfiere Y F (axial R)

/-- Restar el producto retira las elecciones en las que la inserción
distinguida queda en una componente separada de la fuente. -/
theorem deriva (A : Fuente) :
    dz (conectada Y A) = ligada Y (conectada Y) A := by
  apply mul_right_cancel₀ (fondoNe Y)
  have h := congrArg dz (factoriza Y A)
  rw [dzProducto] at h
  rw [ligada,sub_mul,raices,mul_assoc,raices,show bruta Y (axial R) = fondo Y from rfl,← h]
  ring

theorem porRaiz (F : Fuente → Dos) (A : Fuente) :
    ligada Y F A =
    ∑ e ∈ fibrasFila (catalogo n D) L, sitio Y e *
      (F (cambio (n:=n) (L:=L) (D:=D) e A) -
        F A * F (cambio (n:=n) (L:=L) (D:=D) e (axial R))) := by
  rw [ligada,transfiere,transfiere,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def inicial (R : Finset ℕ) (A : Fuente) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | k+1, g => A ∅ g - ∑ j ∈ range g, inicial R A k j * axial R ∅ (g-j)

theorem base (A : Fuente) (k g : ℕ) (hg : g < k) :
    inicial R A k g = lee (conectada Y A) 0 g := by
  induction k generalizing g with
  | zero => omega
  | succ k ih =>
    have h := congrArg (fun X => lee X 0 g) (factoriza Y A)
    dsimp only at h
    rw [leePor,sum_range_one,Nat.sub_self,estrella,sum_range_succ,Nat.sub_self,leeDos,
      Identidad.unidad,mul_one,leeDos,empieza] at h
    rw [inicial,← h,add_comm,add_sub_assoc]
    have e : (∑ j ∈ range g, inicial R A k j * axial R ∅ (g-j)) =
        ∑ j ∈ range g, lee (conectada Y A) 0 j * lee (dos (fondo Y)) 0 (g-j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [ih j (by have := mem_range.mp hj; omega),leeDos]
      exact congrArg (lee (conectada Y A) 0 j * ·) (empieza Y (axial R) (g-j)).symm
    rw [e,sub_self,add_zero]

/-- Iteración en el número de inserciones. Una etapa lee todas las
fuentes en la etapa anterior. Sólo el dato inicial usa el grado auxiliar. -/
def arbol : ℕ → Fuente → Dos
  | 0, A => dos fun a g => if a = 0 then inicial R A (g+1) g else 0
  | l+1, A => dos fun a g => match a with
      | 0 => inicial R A (g+1) g
      | i+1 => lee (ligada Y (arbol l) A) i g / ((i:ℂ)+1)

theorem transfiereCerca {F H : Fuente → Dos} {a g : ℕ}
    (h : ∀ A, Cerca a g (F A) (H A)) (A : Fuente) :
    Cerca a g (transfiere Y F A) (transfiere Y H A) := by
  intro k hk u hu
  rw [transfiere,transfiere,leeFin,leeFin]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm (sitio Y e),mul_comm (sitio Y e)]
  exact ((h _).por (sitio Y e)) k hk u hu

theorem ligadaCerca {F H : Fuente → Dos} {a g : ℕ}
    (h : ∀ A, Cerca a g (F A) (H A)) (A : Fuente) :
    Cerca a g (ligada Y F A) (ligada Y H A) := by
  have e := ((h A).por (transfiere Y F (axial R)))
  have t := (transfiereCerca Y h (axial R)).por (H A)
  rw [mul_comm _ (H A),mul_comm (transfiere Y H (axial R)) (H A)] at t
  intro k hk u hu
  rw [ligada,ligada,leeResta,leeResta,transfiereCerca Y h A k hk u hu,(e.trans t) k hk u hu]

theorem estabiliza (l g : ℕ) (A : Fuente) :
    Cerca (l+1) g (arbol Y l A) (conectada Y A) := by
  induction l generalizing A with
  | zero =>
    intro a ha j _
    have e : a = 0 := by omega
    rw [e,arbol,leeDos,if_pos rfl]
    exact base Y A _ _ (by omega)
  | succ l ih =>
    intro a ha j hj
    rw [arbol,leeDos]
    cases a with
    | zero => exact base Y A _ _ (by omega)
    | succ i =>
      have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      change lee (ligada Y (arbol Y l) A) i j / ((i:ℂ)+1) = _
      rw [ligadaCerca Y ih A i (by omega) j hj,← deriva,leeD,mul_div_cancel_left₀ _ hn]

def raiz (a g : ℕ) := lee (transfiere Y (arbol Y a) (axial R)) a g
def una (a g : ℕ) := lee (arbol Y a (marca R)) a g

theorem raizFisica (a g : ℕ) : raiz Y a g = fondoN Y a g := by
  rw [raiz,transfiereCerca Y (estabiliza Y a g) (axial R) a (by omega) g le_rfl,
    ordinaria,leeDos]

theorem marcaFisica (a g : ℕ) : una Y a g = selloN Y a g := by
  rw [una,estabiliza Y a g (marca R) a (by omega) g le_rfl,marcada,leeDos]

open ReinasCierreDos.Borde (bajoU bajoV coefU coefV)
open ReinasC2Paso.Ensamble (ordinarias marcadas sectorU sectorV)
open ReinasCierreDos.Productos (ciclo)

/-- El peso de la primera inserción procede del jet de la celda y de
la elección de una de sus posiciones de Taylor. -/
theorem primera (a g : ℕ) :
    raiz Y a g =
      ∑ e ∈ fibrasFila (catalogo n D) L, ∑ i ∈ range (a+1),
        (((i:ℂ)+1) * escalon (2*r) (viva L Y.x e) i) *
          lee (arbol Y a (cambio (n:=n) (L:=L) (D:=D) e (axial R))) (a-i) g := by
  rw [raiz,transfiere,leeFin]
  exact sum_congr rfl fun e _ => coefSitio Y e _ a g

theorem filaU (a g : ℕ) :
    ordinarias Y a g = Identidad.libre Y a g - lee (dz (ciclo Y)) a g := by
  have h := congrArg (fun X => lee X a g) (ReinasCierreDos.Productos.separacion Y)
  dsimp only at h
  rw [leeResta,leeDos,leeDos,sectorU] at h
  exact h.symm

def Cruce : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g →
    raiz Y a g - lee (dz (ciclo Y)) a g = ordinarias Y a g) ∧
  (∀ a ≤ N, ∀ g ≤ G, ¬ bajoV a g → una Y a g = marcadas Y a g)

theorem criterio : ReinasC2Paso.Ensamble.Interior Y ↔ Cruce Y := by
  rw [← ReinasC2Paso.Ensamble.redes,← ReinasCierreDos.Productos.sinCiclos,
    Identidad.todas,Cruce]
  constructor
  · rintro ⟨hu,hv⟩
    constructor
    · intro a ha g hg _
      rw [raizFisica,filaU,hu a ha g hg]
    · intro a ha g hg _
      rw [marcaFisica,← sectorV,hv a ha g hg]
  rintro ⟨hu,hv⟩
  constructor
  · intro a ha g hg
    by_cases hb : bajoU a g
    · exact coefU Y a g ha hb
    have h := hu a ha g hg hb
    rw [raizFisica,filaU] at h
    simpa only [sub_add_cancel] using congrArg (· + lee (dz (ciclo Y)) a g) h
  · intro a ha g hg
    by_cases hb : bajoV a g
    · exact coefV Y a g hb
    simpa only [marcaFisica,← sectorV] using hv a ha g hg hb

open ReinasFibras.Insercion (disponibles)

theorem sumaRuta (U : Atomos) (L : Finset ℕ) (d : Finset ℕ → ℕ → ℂ)
    (A B : Atomos → ℂ) (a : ℕ) :
    ruta U L d (A+B) a = ruta U L d A a + ruta U L d B a := by
  induction a using Nat.strong_induction_on generalizing A B with
  | h a ih =>
    cases a with
    | zero => rw [ruta,ruta,ruta,Pi.add_apply]
    | succ a =>
      have e (v) : resta U L v (A+B) = resta U L v A + resta U L v B := by
        funext t
        unfold resta
        simp only [Pi.add_apply]
        split <;> ring
      simp only [ruta]
      rw [← add_div,← sum_add_distrib]
      refine congrArg (· / ((a:ℂ)+1)) (sum_congr rfl fun i hi => ?_)
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [e,ih (a-i) (by omega),mul_add]

theorem suma (A B : Fuente) :
    conectada Y (A+B) = conectada Y A + conectada Y B := by
  apply mul_right_cancel₀ (fondoNe Y)
  rw [add_mul,factoriza,factoriza,factoriza]
  apply extDos
  intro a g
  rw [leeSuma,leeDos,leeDos,leeDos,bruta,bruta,bruta,
    show (fun T => (A+B) T g) = (fun T => A T g) + (fun T => B T g) from rfl,sumaRuta,mul_add]

theorem vacia : conectada Y 0 = 0 := by
  have h := suma Y 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show conectada Y 0 + conectada Y 0 = conectada Y 0 + 0 by
    rw [add_zero]; exact h.symm))

theorem unidad : conectada Y (axial R) = 1 := by
  apply mul_right_cancel₀ (fondoNe Y)
  rw [factoriza,one_mul]
  rfl

def reserva (U : Atomos) (L : Finset ℕ) (S : Atomos) (A : Fuente) : Fuente :=
  fun T g => if S = ∅ ∨ Disjoint S T ∧ cabe U L (S ∪ T) then A (S ∪ T) g else 0

theorem agregaReserva (U : Atomos) (L e : Finset ℕ) (S : Atomos) (A : Fuente)
    (he : e ∈ fibrasFila U L) :
    (fun T g => if e ∈ disponibles U L T then reserva U L S A (insert e T) g else 0) =
      if e ∈ disponibles U L S then reserva U L (insert e S) A else 0 := by
  funext T g
  have ha : e ∈ disponibles U L T ∧
      (S = ∅ ∨ Disjoint S (insert e T) ∧ cabe U L (S ∪ insert e T)) ↔
      e ∈ disponibles U L S ∧ Disjoint (insert e S) T ∧ cabe U L (insert e S ∪ T) := by
    simp only [disponibles,mem_filter,he,true_and,disjoint_insert_left,disjoint_insert_right,
      union_insert,insert_union]
    constructor
    · rintro ⟨⟨ht,hc⟩,rfl|⟨⟨hs,hd⟩,hx⟩⟩
      · have hi : cabe U L (insert e ∅) := by
          obtain ⟨X,hX,h⟩ := hc
          exact ⟨X,hX,(insert_subset_insert e (empty_subset T)).trans h⟩
        simpa [ht] using And.intro hi hc
      obtain ⟨X,hX,h⟩ := hx
      exact ⟨⟨hs,X,hX,(insert_subset_insert e subset_union_left).trans h⟩,⟨ht,hd⟩,X,hX,h⟩
    · rintro ⟨⟨hs,_⟩,⟨ht,hd⟩,X,hX,h⟩
      exact ⟨⟨ht,X,hX,(insert_subset_insert e subset_union_right).trans h⟩,
        Or.inr ⟨⟨hs,hd⟩,X,hX,h⟩⟩
  simp only [reserva,ite_apply,Pi.zero_apply,insert_ne_empty,false_or,← ite_and,
    union_insert,insert_union]
  simp only [union_insert,insert_union] at ha
  exact if_congr ha rfl rfl

def fijada (S : Atomos) (A : Fuente) := conectada Y (reserva (catalogo n D) L S A)

theorem adicion (S : Atomos) (A : Fuente) (e : Finset ℕ)
    (he : e ∈ fibrasFila (catalogo n D) L) :
    conectada Y (cambio (n:=n) (L:=L) (D:=D) e (reserva (catalogo n D) L S A)) =
    (if e ∈ disponibles (catalogo n D) L S then fijada Y (insert e S) A else 0) -
      fijada Y S A := by
  rw [eq_sub_iff_add_eq]
  unfold fijada
  rw [← suma]
  have h := agregaReserva (catalogo n D) L e S A he
  let T := reserva (catalogo n D) L S A
  have hc : cambio (n:=n) (L:=L) (D:=D) e T + T =
      (if e ∈ disponibles (catalogo n D) L S then reserva (catalogo n D) L (insert e S) A else 0) := by
    rw [← h]
    funext V g
    simp [cambio,resta,T]
  rw [hc]
  split <;> first | rfl | exact vacia Y

def extensiones (S : Atomos) (A : Fuente) :=
  ∑ e ∈ disponibles (catalogo n D) L S, sitio Y e * fijada Y (insert e S) A

def totalSitios := ∑ e ∈ fibrasFila (catalogo n D) L, sitio Y e

theorem traslada (S : Atomos) (A : Fuente) :
    transfiere Y (conectada Y) (reserva (catalogo n D) L S A) =
      extensiones Y S A - totalSitios Y * fijada Y S A := by
  rw [transfiere,extensiones,totalSitios,sum_mul]
  have eq : (∑ e ∈ disponibles (catalogo n D) L S, sitio Y e * fijada Y (insert e S) A) =
      ∑ e ∈ fibrasFila (catalogo n D) L, sitio Y e *
        (if e ∈ disponibles (catalogo n D) L S then fijada Y (insert e S) A else 0) := by
    simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter]
    rw [inter_eq_right.mpr (show disponibles (catalogo n D) L S ⊆
      fibrasFila (catalogo n D) L from filter_subset _ _)]
  rw [eq,← sum_sub_distrib]
  exact sum_congr rfl fun e he => by rw [adicion Y S A e he,mul_sub]

theorem sinReserva (n : ℕ) (D L : Finset ℕ) (A : Fuente) :
    reserva (catalogo n D) L ∅ A = A := by
  funext T g
  simp [reserva]

theorem ancla :
    dos (fondoN Y) = extensiones Y ∅ (axial R) - totalSitios Y := by
  have h := traslada Y ∅ (axial R)
  unfold fijada at h
  rw [sinReserva,unidad,mul_one,ordinaria] at h
  exact h

/-- La misma relación para la fuente ordinaria y para la marca.
En el término positivo se admiten sólo extensiones sin choques.
El término de producto conserva todas las elecciones de la otra componente. -/
theorem porConjunto (S : Atomos) (A : Fuente) :
    dz (fijada Y S A) =
      extensiones Y S A - fijada Y S A * extensiones Y ∅ (axial R) := by
  rw [fijada,deriva,ligada,traslada,ordinaria,ancla]
  unfold fijada
  ring

theorem fijaMarca :
    dz (dos (selloN Y)) =
      extensiones Y ∅ (marca R) - dos (selloN Y) * extensiones Y ∅ (axial R) := by
  have h := porConjunto Y ∅ (marca R)
  unfold fijada at h
  rw [sinReserva,marcada] at h
  exact h

end
end ReinasC2Avance.Interior
