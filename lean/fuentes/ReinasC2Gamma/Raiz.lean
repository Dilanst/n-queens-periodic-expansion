import ReinasC2Avance

/-! Extracción de la raíz dentro del producto de diagramas.
La derivada elige un sitio ordinario, una aparición de Gram en un
enlace o una aparición en una traza. Las asignaciones y los perfiles
quedan fijos durante la elección. -/
namespace ReinasC2Gamma.Raiz
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama)
open ReinasC2Paso ReinasC2Avance
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 3200

abbrev At := Finset ℕ

section Derivada
variable {I : Atomos} {p : At → Dos}

def Suma (I : Atomos) (p : At → Dos) (X : Dos) (r : At → Dos) : Prop :=
  dz X = ∑ e ∈ I, p e * r e

theorem sumaCero (X : Dos) (h : dz X = 0) :
    Suma I p X (fun _ => 0) := by simp [Suma,h]

theorem sumaPor {X Y : Dos} {r t : At → Dos} (h : Suma I p X r) (k : Suma I p Y t) :
    Suma I p (X*Y) (fun e => r e * Y + X * t e) := by
  unfold Suma at *
  rw [dzProducto,h,k,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem sumaProd {ι : Type} [DecidableEq ι] (s : Finset ι) (X : ι → Dos)
    (r : At → ι → Dos) (h : ∀ i ∈ s, Suma I p (X i) (fun e => r e i)) :
    Suma I p (∏ i ∈ s, X i) (fun e => ∑ i ∈ s, r e i * ∏ j ∈ s.erase i, X j) := by
  unfold Suma at *
  rw [ReinasCierreDos.Productos.columnas]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable {ι : Type} [Fintype ι]

def SumaM (I : Atomos) (p : At → Dos) (A : Matrix ι ι Dos) (r : At → Matrix ι ι Dos) :=
  prima A = ∑ e ∈ I, p e • r e

omit [Fintype ι] in
theorem entradaM {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (i j : ι) : Suma I p (A i j) (fun e => r e i j) := by
  have hh := congrFun (congrFun h i) j
  simpa only [prima,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hh

theorem porM {A B : Matrix ι ι Dos} {r t : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (k : SumaM I p B t) :
    SumaM I p (A*B) (fun e => r e * B + A * t e) := by
  unfold SumaM at *
  rw [primaPor,h,k,sum_mul,mul_sum,← sum_add_distrib]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_add]

theorem izquierdaM {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (B : Matrix ι ι Dos) (hb : prima B = 0) :
    SumaM I p (B*A) (fun e => B * r e) := by
  unfold SumaM at *
  simp only [primaPor,h,hb,zero_mul,zero_add,mul_sum,Matrix.mul_smul]

theorem derechaM {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (B : Matrix ι ι Dos) (hb : prima B = 0) :
    SumaM I p (A*B) (fun e => r e * B) := by
  unfold SumaM at *
  simp only [primaPor,h,hb,mul_zero,add_zero,sum_mul,Matrix.smul_mul]

variable [DecidableEq ι]

/-- Elegir una de las copias de A. Se conserva la posición entre los
factores de la izquierda y la derecha, aunque sea un retorno. -/
def elige (A H : Matrix ι ι Dos) : ℕ → Matrix ι ι Dos
  | 0 => 0
  | k+1 => elige A H k * A + A^k * H

theorem potencia {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (k : ℕ) :
    SumaM I p (A^k) (fun e => elige A (r e) k) := by
  induction k with
  | zero => simp [SumaM,elige,primaUno]
  | succ k ih =>
    rw [pow_succ]
    exact porM ih h

theorem geometrica {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (N : ℕ) :
    SumaM I p (∑ k ∈ range N, A^k) (fun e => ∑ k ∈ range N, elige A (r e) k) := by
  apply Matrix.ext
  intro i j
  have he (k) := entradaM (potencia h k) i j
  unfold Suma at he
  simp only [prima,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,he,mul_sum]
  exact sum_comm

end Derivada

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def activos (n : ℕ) (D L : Finset ℕ) := fibrasFila (catalogo n D) L

def masaAt (e : At) : Dos :=
  ∑ i ∈ range (ordenInsercion J n), fija (escalon (2*r) (viva L Y.x e) i) *
    (PowerSeries.X:Dos)^(i+1)

def pesoAt (e : At) := dz (masaAt Y e)

theorem mismo (e : At) (a : ℕ) (ha : a < ordenInsercion J n) (g : ℕ) :
    lee (pesoAt Y e) a g = lee (Interior.sitio Y e) a g := by
  rw [pesoAt,leeD,masaAt,leeFin,Interior.sitio,leeDos]
  have h (i : ℕ) : (PowerSeries.X:Dos)^(i+1) = letra (i+1) 0 := by simp [letra]
  simp only [h,leeFija,leeLetra,Prod.mk.injEq,Nat.add_right_cancel_iff]
  by_cases hg : g = 0
  · subst g
    simp [ha]
  simp [hg,Ne.symm hg]

def contacto (n : ℕ) (e : At) (i j : Linea) : Dos :=
  if i ≠ j ∧ i ∈ soporte n e ∧ j ∈ soporte n e then 1 else 0

def gram := matriz (soporte n L) (ReinasCierreDos.Productos.sitio (indice Y))
def direccion (n : ℕ) (L : Finset ℕ) (e : At) := matriz (soporte n L) (contacto n e)

theorem gramPorAt (i j : Linea) :
    ReinasCierreDos.Productos.sitio (indice Y) i j =
      ∑ e ∈ activos n D L, masaAt Y e * contacto n e i j := by
  rw [Ensamble.gram,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : i ≠ j ∧ i ∈ soporte n e ∧ j ∈ soporte n e
  · obtain ⟨h,h₁,h₂⟩ := he
    have h' : columnasGram (columna n) (viva L Y.x) i j e = viva L Y.x e := by
      funext z
      simp [columnasGram,columna,h,h₁,h₂]
    rw [contacto,if_pos ⟨h,h₁,h₂⟩,mul_one]
    simp only [h',masaAt]
  have h : columnasGram (columna n) (viva L Y.x) i j e = fun _ => 0 := by
    funext z
    by_cases hi : i ∈ soporte n e
    · by_cases hj : j ∈ soporte n e
      · have heq : i = j := Classical.byContradiction fun hn => he ⟨hn,hi,hj⟩
        simp [columnasGram,heq]
      · simp [columnasGram,columna,hj]
    · simp [columnasGram,columna,hi]
  rw [contacto,if_neg he,mul_zero]
  simp [h,escalon,jetConstante]

theorem abreGram : SumaM (activos n D L) (pesoAt Y) (gram Y) (direccion n L) := by
  apply Matrix.ext
  intro i j
  simp only [prima,gram,direccion,matriz,gramPorAt,map_sum,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun e _ => ?_
  have h : dz (contacto n e i j) = 0 := by unfold contacto; split <;> simp [dzUno]
  simp only [dzProducto,h,mul_zero,zero_mul,zero_add,add_zero,pesoAt,mul_comm]

def fondoMat (n s : ℕ) (L R C : Finset ℕ) :=
  matriz (soporte n L) (ReinasCierreDos.Productos.base
    (tramosTorres (soporte n R) (soporte n C) s))

theorem constanteU : dz u = 0 := PowerSeries.derivative_C _

theorem constanteT (R C : Finset Linea) (s : ℝ) (i j : Linea) :
    dz (Ensamble.campoT R C s i j) = 0 := by
  rw [Ensamble.campoT,dzProducto,constanteU,show dz (fija (dTorres R C s i j)) = 0 from PowerSeries.derivative_C _,
    mul_zero,mul_zero,add_zero]

theorem constanteI (i j : Linea) : dz (Ensamble.identidadT i j) = 0 := by
  unfold Ensamble.identidadT
  split <;> simp [dzUno]

theorem fondoFijo : prima (fondoMat n s L R C) = 0 := by
  apply Matrix.ext
  intro i j
  simp only [prima,fondoMat,matriz,Ensamble.baseT,map_sub,constanteI,constanteT,
    sub_self,Matrix.zero_apply]

def paso (n s : ℕ) (L R C : Finset ℕ) (e : At) :=
  -(fondoMat n s L R C * direccion n L e)

theorem abreBucle : SumaM (activos n D L) (pesoAt Y) (bucle Y) (paso n s L R C) := by
  have h := izquierdaM (abreGram Y) (fondoMat n s L R C) fondoFijo
  unfold SumaM at *
  rw [show bucle Y = -(fondoMat n s L R C * gram Y) by
    rw [bucle,giro,neg_one_smul]; rfl]
  have hn (M : Matrix ↥(soporte n L) ↥(soporte n L) Dos) : prima (-M) = -prima M := by
    ext i j
    simp [prima]
  rw [hn,h]
  simp only [paso,smul_neg,sum_neg_distrib]

def extremo (n s : ℕ) (L R C : Finset ℕ) (a : Bool) :=
  matriz (soporte n L) (tramo (tramosTorres (soporte n R) (soporte n C) s) (punta a))

theorem extremoFijo (a : Bool) : prima (extremo n s L R C a) = 0 := by
  apply Matrix.ext
  intro i j
  cases a <;> simp [prima,extremo,matriz,Ensamble.tipoT,constanteI,constanteT]

def enlace (e : At) (t : Perfil) :=
  let N := ordenInsercion J n
  let A := bucle Y
  let H := gram Y
  let T := extremo n s L R C
  ((T t.1 * direccion n L e) * (∑ k ∈ range N, A^k) +
    (T t.1 * H) * (∑ k ∈ range N, elige A (paso n s L R C e) k)) * T t.2

theorem abreEnlace (t : Perfil) (i j : ↥(soporte n L)) :
    Suma (activos n D L) (pesoAt Y) (matrizRama Y t i j) (fun e => enlace Y e t i j) := by
  have h := porM (izquierdaM (abreGram Y) (extremo n s L R C t.1) (extremoFijo _))
    (geometrica (abreBucle Y) (ordenInsercion J n))
  have k := entradaM (derechaM h (extremo n s L R C t.2) (extremoFijo _)) i j
  have hz : dz (directa (punta t.1) (punta t.2) (eTorres (soporte n R) (soporte n C) s)
      i j) = 0 := by
    rw [Ensamble.directaT]
    split <;> simp [constanteT]
  rw [Suma,matrizRama,Ensamble.matrizFinita,map_add,hz,zero_add]
  exact k

def corona (e : At) : Dos :=
  ∑ k ∈ range (ordenInsercion J n), fija (1/(2*((k:ℂ)+1))) *
    Matrix.trace (elige (bucle Y) (paso n s L R C e) (k+1))

theorem abreCorona :
    Suma (activos n D L) (pesoAt Y) (circulos (bucle Y) (ordenInsercion J n)) (corona Y) := by
  have h (k : ℕ) : dz (Matrix.trace (bucle Y ^ (k+1))) =
      ∑ e ∈ activos n D L, pesoAt Y e * Matrix.trace (elige (bucle Y) (paso n s L R C e) (k+1)) := by
    have he (x : ↥(soporte n L)) := entradaM (potencia (abreBucle Y) (k+1)) x x
    unfold Suma at he
    simp only [Matrix.trace,Matrix.diag_apply,map_sum,he,mul_sum]
    exact sum_comm
  have hz (c : ℂ) : dz (fija c) = 0 := PowerSeries.derivative_C _
  simp only [Suma,circulos,corona,map_sum,dzProducto,h,hz,mul_zero,add_zero,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

abbrev Respuesta := At → ℕ → ℕ → ℂ

/-- Mismo peso de la primera inserción en los dos inventarios.
El desplazamiento de los nudos libres se efectúa antes de evaluar. -/
def evalua (a g : ℕ) : Respuesta →ₗ[ℂ] ℂ where
  toFun F := ∑ e ∈ activos n D L, ∑ i ∈ range (a+1),
    (((i:ℂ)+1) * escalon (2*r) (viva L Y.x e) i) * F e (a-i) g
  map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def lectura (H : At → Dos) (l : ℕ) : Respuesta := fun e i j => lee (H e) i (j+l)

theorem leeAbierta {X : Dos} {H : At → Dos}
    (h : Suma (activos n D L) (pesoAt Y) X H) (a g l : ℕ) (ha : a < ordenInsercion J n) :
    ((a:ℂ)+1) * lee X (a+1) (g+l) = evalua Y a g (lectura H l) := by
  unfold Suma at h
  rw [← leeD,h,leeFin]
  apply sum_congr rfl
  intro e _
  have hc : Cerca (ordenInsercion J n) (g+l) (pesoAt Y e) (Interior.sitio Y e) :=
    fun i hi j _ => mismo Y e i hi j
  rw [hc.por (H e) a ha _ le_rfl]
  exact Interior.coefSitio Y e _ _ _

theorem constantePotencia (k : ℕ) : dz (u^k) = 0 := by
  induction k with
  | zero => rw [pow_zero,dzUno]
  | succ k h => rw [pow_succ,dzProducto,h,constanteU,mul_zero,mul_zero,add_zero]

open ReinasC2Paso.Ensamble (polSitios Vivas Admitida izq der lecturaAsignada Coinciden
  nudosEn pesoDiagrama inventario sector ordinarias marcadas)
open ReinasMascara (cuatro)

section Asignacion
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (lam : Fin d.m → ℤ) (mu : ℤ)

def externa (e : At) : Dos :=
  ∑ k : Fin d.q, (if e = cuatro (y k).1 (y k).2 then 1 else 0) *
    ∏ j ∈ univ.erase k, masaAt Y (cuatro (y j).1 (y j).2)

theorem abreSitios (hy : Vivas d y D L) :
    Suma (activos n D L) (pesoAt Y) (polSitios (Balance.motor Y).etiquetas d y)
      (externa Y d y) := by
  have eq : polSitios (Balance.motor Y).etiquetas d y =
      ∏ k : Fin d.q, masaAt Y (cuatro (y k).1 (y k).2) := by
    rw [Ensamble.sitioFisico]
    exact prod_congr rfl fun k _ => by
      simp only [ReinasMetas.Exterior.sitio,if_pos (hy k),masaAt]
  rw [eq]
  apply sumaProd univ (fun k => masaAt Y (cuatro (y k).1 (y k).2))
    (fun e k => if e = cuatro (y k).1 (y k).2 then 1 else 0)
  intro k _
  simp [Suma,mul_ite,activos,hy k,pesoAt]

variable (h : Admitida Y d y lam mu) (t : ↥(enlaces d) → Perfil)

def via (v : ↥(enlaces d)) :=
  matrizRama Y (t v) (izq Y d y lam mu h v) (der Y d y lam mu h v)

def puntua (e : At) : Dos :=
  let U := u^(marcaIdentidad (molde (D:=d) 0 t)).card
  let W := via Y d y lam mu h t
  externa Y d y e * U * (∏ v, W v) +
    (polSitios (Balance.motor Y).etiquetas d y * U) *
    ∑ v, enlace Y e (t v) (izq Y d y lam mu h v) (der Y d y lam mu h v) *
      ∏ j ∈ univ.erase v, W j

theorem abreProducto (hy : Vivas d y D L) :
    Suma (activos n D L) (pesoAt Y)
      ((polSitios (Balance.motor Y).etiquetas d y *
        u^(marcaIdentidad (molde (D:=d) 0 t)).card) * ∏ v, via Y d y lam mu h t v)
      (puntua Y d y lam mu h t) := by
  have hh := sumaProd univ (via Y d y lam mu h t)
    (fun e v => enlace Y e (t v) (izq Y d y lam mu h v) (der Y d y lam mu h v))
    (I:=activos n D L) (p:=pesoAt Y) (fun _ _ => abreEnlace Y _ _ _)
  simpa only [puntua,mul_zero,add_zero] using
    sumaPor (sumaPor (abreSitios Y d y hy) (sumaCero _
      (constantePotencia (marcaIdentidad (molde (D:=d) 0 t)).card))) hh

def asignada : Respuesta :=
  if hh : Admitida Y d y lam mu then
    ∑ z : ↥(enlaces d) → Perfil,
      lectura (puntua Y d y lam mu hh z) (libres (molde (D:=d) 0 z)).card
  else 0

theorem abreAsignada (hy : Vivas d y D L) (a g : ℕ) (ha : a < ordenInsercion J n) :
    ((a:ℂ)+1) * lecturaAsignada Y d y lam mu (matrizRama Y) (a+1) g =
      evalua Y a g (asignada Y d y lam mu) := by
  unfold asignada lecturaAsignada
  by_cases hh : Admitida Y d y lam mu
  · rw [dif_pos hh,dif_pos hh,mul_sum,map_sum]
    exact sum_congr rfl fun z _ =>
      leeAbierta Y (abreProducto Y d y lam mu hh z hy) a g _ ha
  simp [hh]

def diagrama : Respuesta :=
  let T := (Balance.motor Y).T
  pesoDiagrama Y d • ∑ z : Fin d.q → Fin n × Fin n with Vivas d z D L,
    ∑ l ∈ nudosEn T d, ∑ m ∈ d.lineasMarca T with Coinciden T d z l m,
      asignada Y d z l m

theorem abreDiagrama (a g : ℕ) (ha : a < ordenInsercion J n) :
    ((a:ℂ)+1) * inventario Y d (matrizRama Y) (a+1) g = evalua Y a g (diagrama Y d) := by
  rw [Ensamble.filtraViva,diagrama,map_smul,smul_eq_mul,mul_left_comm ((a:ℂ)+1)]
  simp only [mul_sum,map_sum]
  refine sum_congr rfl fun z hz => sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  exact congrArg (pesoDiagrama Y d * ·) (abreAsignada Y d z l m (mem_filter.mp hz).2 a g ha)

end Asignacion

open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (fondoN selloN)

def redU (a g : ℕ) : Respuesta :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ((∑ j ∈ range (a+1+3*g+1),
    ∑ d ∈ (sumasFinitas j T).1.choose, diagrama Y d) + lectura (corona Y) 0)

def redV (a g : ℕ) : Respuesta :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ∑ j ∈ range (a+1+3*g),
    ∑ d ∈ (sumasFinitas (j+1) T).2.choose, diagrama Y d

theorem abreSector (A : Finset Diagrama) (a g : ℕ) (ha : a < ordenInsercion J n) :
    ((a:ℂ)+1) * sector Y A (a+1) g = evalua Y a g (∑ d ∈ A, diagrama Y d) := by
  rw [sector,mul_sum,map_sum]
  exact sum_congr rfl fun d _ => abreDiagrama Y d a g ha

theorem ordinaria (a g : ℕ) (ha : a < ordenInsercion J n) (hu : ¬ bajoU a g) :
    ordinarias Y a g + lee (dz (ciclo Y)) a g = evalua Y a g (redU Y a g) := by
  have h0 : a ≠ 0 := fun e => hu (.inl e)
  have h1 : ¬ (a = 1 ∧ g = 1) := fun e => hu (.inr (.inl ⟨e.1,e.2.le⟩))
  simp only [ordinarias,if_neg h0,if_neg h1,leeD,ciclo,leeDilata,
    ReinasCierreDos.Productos.traza,redU,map_smul,
    smul_eq_mul,map_add,mul_add]
  rw [mul_left_comm ((a:ℂ)+1), mul_left_comm ((a:ℂ)+1)]
  have h : ((a:ℂ)+1) * lee (circulos (bucle Y) (ordenInsercion J n)) (a+1) g =
      evalua Y a g (lectura (corona Y) 0) := leeAbierta Y (abreCorona Y) a g 0 ha
  have ab (d : Diagrama) := abreDiagrama Y d a g ha
  simp only [h,map_sum,mul_sum,ab,sector]

theorem marcada (a g : ℕ) (ha : a < ordenInsercion J n) (hv : ¬ bajoV (a+1) g) :
    ((a:ℂ)+1) * marcadas Y (a+1) g = evalua Y a g (redV Y a g) := by
  have h0 : ¬ (g = 0 ∨ a+1 = 1) := by unfold bajoV at hv; omega
  have h1 : ¬ (a+1 = 0 ∧ g = 1) := by omega
  have h2 : ¬ (a+1 = 2 ∧ g = 1) := by unfold bajoV at hv; omega
  simp only [Ensamble.marcadas,if_neg h0,if_neg h1,if_neg h2,redV,map_smul,smul_eq_mul]
  rw [mul_left_comm]
  have ab (d : Diagrama) := abreDiagrama Y d a g ha
  simp only [sector,map_sum,mul_sum,ab]

open ReinasFibras.Insercion (disponibles)

def anclada (A : Interior.Fuente) (e : At) :=
  if e ∈ disponibles (catalogo n D) L ∅ then Interior.fijada Y {e} A else 0

theorem ancladaActiva (A : Interior.Fuente) (e : At) (he : e ∈ activos n D L) :
    anclada Y A e = Interior.fijada Y {e} A := by
  exact if_pos (show e ∈ disponibles (catalogo n D) L ∅ from
    mem_filter.mpr ⟨he,by simp,
      ReinasFibras.Insercion.enJuegos.mp (ReinasFibras.Insercion.uno Y.H he)⟩)

theorem sumaAnclada (A : Interior.Fuente) :
    Interior.extensiones Y ∅ A =
      ∑ e ∈ activos n D L, Interior.sitio Y e * anclada Y A e := by
  simp only [Interior.extensiones,anclada,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter]
  rw [inter_eq_right.mpr (show disponibles (catalogo n D) L ∅ ⊆
      activos n D L from filter_subset _ _)]
  rfl

theorem leeFuente (H : At → Dos) (a g : ℕ) :
    lee (∑ e ∈ activos n D L, Interior.sitio Y e * H e) a g =
      evalua Y a g (lectura H 0) := by
  rw [leeFin]
  exact sum_congr rfl fun e _ => Interior.coefSitio Y e _ _ _

def fuenteU : Respuesta := lectura (fun e => anclada Y (Interior.axial R) e - 1) 0

def fuenteV : Respuesta := lectura (fun e =>
  anclada Y (Interior.marca R) e - dos (selloN Y) * anclada Y (Interior.axial R) e) 0

theorem componenteU (a g : ℕ) : Interior.raiz Y a g = evalua Y a g (fuenteU Y) := by
  rw [Interior.raizFisica,← leeDos (fondoN Y),Interior.ancla,sumaAnclada,
      Interior.totalSitios,fuenteU,← leeFuente]
  simp only [activos,mul_sub,mul_one,sum_sub_distrib]

theorem componenteV (a g : ℕ) :
    ((a:ℂ)+1) * Interior.una Y (a+1) g = evalua Y a g (fuenteV Y) := by
  rw [Interior.marcaFisica,← leeDos (selloN Y),← leeD,Interior.fijaMarca,sumaAnclada,sumaAnclada,
      fuenteV,← leeFuente]
  simp only [mul_sub,mul_sum,sum_sub_distrib]
  simp only [mul_left_comm]

/-- Después de elegir la raíz, basta identificar las respuestas
en los átomos vivos y los grados menores. Queda por separado la
marca sin inserciones, que no admite tal elección. -/
theorem cruce
    (h₀ : ∀ g ≤ gradoAux (ordenInsercion J n) J, ¬ bajoV 0 g →
      Interior.una Y 0 g = marcadas Y 0 g)
    (hU : ∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
      ¬ bajoU a g → ∀ e ∈ activos n D L, ∀ i ≤ a, fuenteU Y e i g = redU Y a g e i g)
    (hV : ∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
      ¬ bajoV (a+1) g → ∀ e ∈ activos n D L, ∀ i ≤ a, fuenteV Y e i g = redV Y a g e i g) :
    Interior.Cruce Y := by
  have eq (a g : ℕ) (X Z : Respuesta)
      (h : ∀ e ∈ activos n D L, ∀ i ≤ a, X e i g = Z e i g) :
      evalua Y a g X = evalua Y a g Z :=
    sum_congr rfl fun e he => sum_congr rfl fun i _ =>
      congrArg ((((i:ℂ)+1) * escalon (2*r) (viva L Y.x e) i) * ·) (h e he (a-i) (Nat.sub_le _ _))
  constructor
  · intro a ha g hg hu
    rw [sub_eq_iff_eq_add,ordinaria Y a g ha hu,componenteU]
    exact eq _ _ _ _ (hU a ha g hg hu)
  · intro a ha g hg hv
    cases a with
    | zero => exact h₀ g hg hv
    | succ a =>
      have h : a < ordenInsercion J n := ha
      apply mul_left_cancel₀ (show (a:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero a)
      rw [componenteV,marcada Y a g h hv]
      exact eq _ _ _ _ (hV a h g hg hv)

end
end ReinasC2Gamma.Raiz
