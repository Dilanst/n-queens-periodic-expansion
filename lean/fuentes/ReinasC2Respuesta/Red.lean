import ReinasC2Conjunto

/-! Segunda apertura de la red en una rama física. -/
namespace ReinasC2Respuesta.Red
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

section Reglas
variable {I : Atomos} {p : At → Dos}

theorem mas {X W : Dos} {r t : At → Dos} (h : Suma I p X r) (k : Suma I p W t) :
    Suma I p (X+W) (fun z => r z + t z) := by
  unfold Suma at *
  simp only [map_add,h,k,mul_add,sum_add_distrib]

theorem agrega {ι : Type} (s : Finset ι) {X : ι → Dos} {r : At → ι → Dos}
    (h : ∀ i ∈ s, Suma I p (X i) (fun z => r z i)) :
    Suma I p (∑ i ∈ s, X i) (fun z => ∑ i ∈ s, r z i) := by
  unfold Suma at *
  rw [map_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl h

theorem fijo {X : Dos} {r : At → Dos} (h : Suma I p X r) (u : Dos) (hu : dz u = 0) :
    Suma I p (u*X) (fun z => u*r z) := by
  simpa only [zero_mul,zero_add] using sumaPor (sumaCero u hu) h

variable {ι : Type} [Fintype ι]

theorem masM {A B : Matrix ι ι Dos} {r t : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (k : SumaM I p B t) :
    SumaM I p (A+B) (fun z => r z + t z) := by
  have ha : prima (A+B) = prima A + prima B := by ext; simp [prima]
  unfold SumaM at *
  simp only [ha,h,k,smul_add,sum_add_distrib]

theorem trazaM {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) :
    Suma I p (Matrix.trace A) (fun z => Matrix.trace (r z)) := by
  exact agrega (X:=fun i => A i i) (r:=fun z i => r z i i) univ
    (fun i _ => entradaM h i i)

theorem agregaM (s : Finset ℕ) {X : ℕ → Matrix ι ι Dos} {r : At → ℕ → Matrix ι ι Dos}
    (h : ∀ i ∈ s, SumaM I p (X i) (fun z => r z i)) :
    SumaM I p (∑ i ∈ s, X i) (fun z => ∑ i ∈ s, r z i) := by
  apply Matrix.ext
  intro i j
  have ht := agrega (X:=fun k => X k i j) (r:=fun z k => r z k i j) s
    (fun k hk => entradaM (h k hk) i j)
  simpa only [Suma,prima,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using ht

variable [DecidableEq ι]

/-- Segunda elección de posición. Las direcciones H y K están etiquetadas.
Incluso con H=K la segunda elección debe caer en otra posición. -/
def dosVeces (A H K : Matrix ι ι Dos) : ℕ → Matrix ι ι Dos
  | 0 => 0
  | k+1 => dosVeces A H K k * A + elige A H k * K + elige A K k * H

theorem segunda {A : Matrix ι ι Dos} {r : At → Matrix ι ι Dos}
    (h : SumaM I p A r) (H : Matrix ι ι Dos) (hh : prima H = 0) (k : ℕ) :
    SumaM I p (elige A H k) (fun z => dosVeces A H (r z) k) := by
  induction k with
  | zero => ext; simp [prima,elige,dosVeces]
  | succ k ih =>
    rw [elige]
    exact masM (porM ih h) (derechaM (Raiz.potencia h k) H hh)

theorem simetrica (A H K : Matrix ι ι Dos) (k : ℕ) :
    dosVeces A H K k = dosVeces A K H k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dosVeces,dosVeces,ih,add_right_comm]

end Reglas

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem direccionFija (e : At) : prima (direccion n L e) = 0 := by
  apply Matrix.ext
  intro i j
  change dz (contacto n e i j) = 0
  unfold contacto
  split <;> simp [dzUno]

theorem pasoFijo (e : At) : prima (Raiz.paso n s L R C e) = 0 := by
  have h (A : Matrix ↥(soporte n L) ↥(soporte n L) Dos) : prima (-A) = -prima A := by
    ext i j
    simp [prima]
  rw [Raiz.paso,h,primaPor,fondoFijo,direccionFija]
  simp

def viaDoble (e z : At) (t : Perfil) :=
  let A := bucle Y
  let H := gram Y
  let N := ordenInsercion J n
  let T := extremo n s L R C
  let E := direccion n L
  let P := Raiz.paso n s L R C
  ((T t.1 * E e) * (∑ k ∈ range N, elige A (P z) k) +
    ((T t.1 * E z) * (∑ k ∈ range N, elige A (P e) k) +
     (T t.1 * H) * (∑ k ∈ range N, dosVeces A (P e) (P z) k))) * T t.2

theorem abreVestido (e : At) (t : Perfil) (i j : ↥(soporte n L)) :
    Suma (activos n D L) (pesoAt Y) (enlace Y e t i j)
      (fun z => viaDoble Y e z t i j) := by
  let N := ordenInsercion J n
  let T := extremo n s L R C
  let P := Raiz.paso n s L R C
  have hc : prima (T t.1 * direccion n L e) = 0 := by
    unfold T
    rw [primaPor,extremoFijo,direccionFija,zero_mul,mul_zero,add_zero]
  have h₁ := izquierdaM (geometrica (abreBucle Y) N) _ hc
  have h₂ := izquierdaM (abreGram Y) (T t.1) (extremoFijo _)
  have h₃ := agregaM (X:=elige (bucle Y) (P e))
    (r:=fun z => dosVeces (bucle Y) (P e) (P z)) (range N)
    (fun k _ => segunda (abreBucle Y) (P e) (pasoFijo e) k)
  exact entradaM (derechaM (masM h₁ (porM h₂ h₃)) (T t.2) (extremoFijo _)) i j

def coronaDoble (e z : At) : Dos :=
  ∑ k ∈ range (ordenInsercion J n), fija (1/(2*((k:ℂ)+1))) *
    Matrix.trace (dosVeces (bucle Y) (Raiz.paso n s L R C e) (Raiz.paso n s L R C z) (k+1))

theorem abreTraza (e : At) :
    Suma (activos n D L) (pesoAt Y) (corona Y e) (coronaDoble Y e) := by
  unfold corona coronaDoble
  apply agrega
  intro k _
  exact fijo (trazaM (segunda (abreBucle Y) _ (pasoFijo e) (k+1))) _
    (PowerSeries.derivative_C _)

section Sitios
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

def indica (e : At) (i : Fin d.q) : Dos :=
  if e = cuatro (y i).1 (y i).2 then 1 else 0

def dosExternas (e z : At) : Dos :=
  ∑ k : Fin d.q, indica d y e k *
    ∑ j ∈ univ.erase k, indica d y z j *
      ∏ v ∈ (univ.erase k).erase j, masaAt Y (cuatro (y v).1 (y v).2)

theorem abreExterna (hy : Vivas d y D L) (e : At) :
    Suma (activos n D L) (pesoAt Y) (externa Y d y e) (dosExternas Y d y e) := by
  have h (v : Fin d.q) : Suma (activos n D L) (pesoAt Y)
      (masaAt Y (cuatro (y v).1 (y v).2)) (fun z => indica d y z v) := by
    simp [Suma,indica,mul_ite,activos,hy v,pesoAt]
  unfold externa dosExternas
  apply agrega
  intro k _
  exact fijo (sumaProd (univ.erase k) (fun v => masaAt Y (cuatro (y v).1 (y v).2))
    (indica d y) (fun v _ => h v)) (indica d y e k)
    (by unfold indica; split <;> simp [dzUno])

variable (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)
def cambio (e : At) (v : ↥(enlaces d)) :=
  enlace Y e (t v) (izq Y d y l m h v) (der Y d y l m h v)

def vestidos (e : At) :=
  ∑ v : ↥(enlaces d), cambio Y d y l m h t e v *
    ∏ j ∈ univ.erase v, via Y d y l m h t j

def dosVestidos (e z : At) : Dos :=
  let W := via Y d y l m h t
  let F := cambio Y d y l m h t
  ∑ v : ↥(enlaces d),
    (viaDoble Y e z (t v) (izq Y d y l m h v) (der Y d y l m h v) *
      (∏ j ∈ univ.erase v, W j) +
    F e v * ∑ j ∈ univ.erase v, F z j * ∏ k ∈ (univ.erase v).erase j, W k)

theorem abreVestidos (e : At) :
    Suma (activos n D L) (pesoAt Y) (vestidos Y d y l m h t e)
      (dosVestidos Y d y l m h t e) := by
  unfold vestidos dosVestidos
  dsimp only
  apply agrega
  intro v _
  exact sumaPor (abreVestido Y e _ _ _) (sumaProd (univ.erase v) (via Y d y l m h t)
    (cambio Y d y l m h t) (I:=activos n D L) (p:=pesoAt Y)
      (fun j _ => abreEnlace Y _ _ _))

/-- Cuatro contribuciones. La potencia que contabiliza la identidad
de la marca y el desplazamiento de los nudos libres se mantienen. -/
def pareja (e z : At) : Dos :=
  let U := u^(marcaIdentidad (molde (D:=d) 0 t)).card
  let W := via Y d y l m h t
  let F := vestidos Y d y l m h t
  dosExternas Y d y e z * U * (∏ v, W v) + externa Y d y e * U * F z +
    (externa Y d y z * U * F e + polSitios (Balance.motor Y).etiquetas d y * U *
      dosVestidos Y d y l m h t e z)

theorem abrePareja (hy : Vivas d y D L) (e : At) :
    Suma (activos n D L) (pesoAt Y) (puntua Y d y l m h t e)
      (pareja Y d y l m h t e) := by
  have hc := sumaCero (I:=activos n D L) (p:=pesoAt Y) _
      (constantePotencia (marcaIdentidad (molde (D:=d) 0 t)).card)
  have ha := sumaProd univ (via Y d y l m h t) (cambio Y d y l m h t)
    (I:=activos n D L) (p:=pesoAt Y) (fun v _ => abreEnlace Y _ _ _)
  have he := mas (sumaPor (sumaPor (abreExterna Y d y hy e) hc) ha)
    (sumaPor (sumaPor (abreSitios Y d y hy) hc) (abreVestidos Y d y l m h t e))
  simp only [mul_zero,add_zero] at he
  exact he

end Sitios

abbrev Doble := At → Respuesta

def comprueba (A : Respuesta) (H : Doble) : Prop :=
  ∀ e a g, a < ordenInsercion J n → ((a:ℂ)+1) * A e (a+1) g = evalua Y a g (H e)

theorem sumaRes {ι : Type} (s : Finset ι) {A : ι → Respuesta} {H : ι → Doble}
    (h : ∀ i ∈ s, comprueba Y (A i) (H i)) :
    comprueba Y (∑ i ∈ s, A i) (∑ i ∈ s, H i) := by
  intro e a g ha
  simp only [sum_apply,mul_sum,map_sum]
  exact sum_congr rfl fun i hi => h i hi e a g ha

theorem escalarRes {A : Respuesta} {H : Doble} (h : comprueba Y A H) (v : ℂ) :
    comprueba Y (v • A) (v • H) := by
  intro e a g ha
  simp only [Pi.smul_apply,map_smul,smul_eq_mul]
  rw [mul_left_comm,h e a g ha]

theorem sumaDos {A B : Respuesta} {H G : Doble}
    (h : comprueba Y A H) (k : comprueba Y B G) : comprueba Y (A+B) (H+G) := by
  intro e a g ha
  simp only [Pi.add_apply,map_add,mul_add,h e a g ha,k e a g ha]

section Lecturas
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

def asignacion : Doble :=
  if h : Admitida Y d y l m then
    ∑ t : ↥(enlaces d) → Perfil, fun e =>
      Raiz.lectura (pareja Y d y l m h t e) (libres (molde (D:=d) 0 t)).card
  else 0

theorem asignadaDoble (hy : Vivas d y D L) :
    comprueba Y (asignada Y d y l m) (asignacion Y d y l m) := by
  unfold asignada asignacion
  split
  next hh =>
    apply sumaRes
    intro t _ e a g ha
    exact leeAbierta Y (abrePareja Y d y l m hh t hy e) a g _ ha
  intro e a g _
  simp

def estructura : Doble :=
  let T := (Balance.motor Y).T
  pesoDiagrama Y d • ∑ z : Fin d.q → Fin n × Fin n with Vivas d z D L,
    ∑ i ∈ nudosEn T d, ∑ j ∈ d.lineasMarca T with Coinciden T d z i j,
      asignacion Y d z i j

theorem diagramaDoble : comprueba Y (diagrama Y d) (estructura Y d) := by
  unfold diagrama estructura
  apply escalarRes
  apply sumaRes
  intro z hz
  apply sumaRes
  intro i _
  apply sumaRes
  intro j _
  exact asignadaDoble Y d z i j (mem_filter.mp hz).2

end Lecturas

def abanico (a g : ℕ) : Doble :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ((∑ j ∈ range (a+1+3*g+1),
    ∑ d ∈ (sumasFinitas j T).1.choose, estructura Y d) +
    (fun e => Raiz.lectura (coronaDoble Y e) 0))

def testigo (a g : ℕ) : Doble :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ∑ j ∈ range (a+1+3*g),
    ∑ d ∈ (sumasFinitas (j+1) T).2.choose, estructura Y d

theorem normalU (a g : ℕ) : comprueba Y (redU Y a g) (abanico Y a g) := by
  unfold redU abanico
  apply escalarRes
  apply sumaDos
  · apply sumaRes
    intro j _
    apply sumaRes
    intro d _
    exact diagramaDoble Y d
  intro e i l hi
  exact leeAbierta Y (abreTraza Y e) i l 0 hi

theorem normalV (a g : ℕ) : comprueba Y (redV Y a g) (testigo Y a g) := by
  unfold redV testigo
  apply escalarRes
  apply sumaRes
  intro j _
  apply sumaRes
  intro d _
  exact diagramaDoble Y d

def nucleoU (g : ℕ) (e z : At) := abanico Y 1 g e z 0 g
def nucleoV (g : ℕ) (e z : At) := testigo Y 1 g e z 0 g

theorem origen {A : Respuesta} {H : Doble} (h : comprueba Y A H)
    (hN : 0 < ordenInsercion J n) (e : At) (g : ℕ) :
    A e 1 g = ∑ z ∈ activos n D L, amplitud Y 0 z * H e z 0 g := by
  have hh := h e 0 g hN
  simpa only [evalua,LinearMap.coe_mk,AddHom.coe_mk,amplitud,sum_range_one,Nat.cast_zero,
    Nat.sub_zero,zero_add,one_mul] using hh

def proyecta (k i : ℕ) (U : At → At → ℂ) : ℂ :=
  ∑ e ∈ activos n D L, ∑ z ∈ activos n D L, amplitud Y k e * (amplitud Y i z * U e z)

theorem paresU (hN : 1 < ordenInsercion J n) (g : ℕ) :
    Pares.red Y (redU Y 1 g) 0 1 g = proyecta Y 0 0 (nucleoU Y g) := by
  unfold Pares.red proyecta nucleoU
  exact sum_congr rfl fun e _ => by rw [origen Y (normalU Y 1 g) (by omega),mul_sum]

theorem paresV (hN : 1 < ordenInsercion J n) (g : ℕ) :
    Pares.red Y (redV Y 1 g) 0 1 g = proyecta Y 0 0 (nucleoV Y g) := by
  unfold Pares.red proyecta nucleoV
  exact sum_congr rfl fun e _ => by rw [origen Y (normalV Y 1 g) (by omega),mul_sum]

end
end ReinasC2Respuesta.Red
