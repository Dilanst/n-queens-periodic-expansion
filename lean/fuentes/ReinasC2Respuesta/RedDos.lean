import ReinasC2Respuesta.Red

/-! Proyección por parejas y lectura explícita en el origen de los sitios. -/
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

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

section Proyeccion

theorem columnaRed {A : Respuesta} {H : Doble} (h : comprueba Y A H)
    (k j g : ℕ) (hj : j < ordenInsercion J n) :
    ((j:ℂ)+1) * Pares.red Y A k (j+1) g =
    ∑ i ∈ range (j+1), proyecta Y k i (fun e z => H e z (j-i) g) := by
  unfold Pares.red proyecta
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm,h e j g hj]
  simp only [evalua,LinearMap.coe_mk,AddHom.coe_mk,amplitud,mul_sum]
  exact sum_comm

/-- Ambas elecciones exteriores se proyectan con las mismas amplitudes.
El denominador depende de la primera posición y de a. -/
def diferencia (G : At → At → Dos) (H : Doble) (a g : ℕ) :=
  ∑ k ∈ range a, (∑ i ∈ range (a-k),
    proyecta Y k i (fun e z => lee (G e z) (a-k-1-i) g - H e z (a-k-1-i) g)) /
    (((a-k-1:ℕ):ℂ)+1)

theorem coteja {A : Respuesta} {H : Doble} (h : comprueba Y A H)
    (G : At → At → Dos) (a g : ℕ) (ha : a < ordenInsercion J n) :
    Pares.lado Y G A a g = diferencia Y G H a g := by
  rw [Pares.descompone,diferencia]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hh := columnaRed Y h k (a-k-1) g (by omega)
  rw [show a-k-1+1 = a-k by omega] at hh
  have hp : (((a-k-1:ℕ):ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a-k-1)
  rw [((eq_div_iff hp).mpr ((mul_comm _ _).trans hh)),← sub_div]
  simp only [Pares.par,proyecta,mul_sub,sum_sub_distrib]

theorem ladoU (a g : ℕ) (ha : a < ordenInsercion J n) :
    Pares.lado Y (Pares.ordinaria Y) (redU Y a g) a g =
    diferencia Y (Pares.ordinaria Y) (abanico Y a g) a g :=
  coteja Y (normalU Y a g) _ a g ha

theorem ladoV (a g : ℕ) (ha : a < ordenInsercion J n) :
    Pares.lado Y (Pares.marcada Y) (redV Y a g) a g =
    diferencia Y (Pares.marcada Y) (testigo Y a g) a g :=
  coteja Y (normalV Y a g) _ a g ha

end Proyeccion

section Simetria

theorem intercambio {ι : Type} [Fintype ι] [DecidableEq ι] (A B W : ι → Dos) :
    (∑ i, A i * ∑ j ∈ univ.erase i, B j * ∏ k ∈ (univ.erase i).erase j, W k) =
    ∑ i, B i * ∑ j ∈ univ.erase i, A j * ∏ k ∈ (univ.erase i).erase j, W k := by
  have aux (i : ι) (F : ι → Dos) :
      (∑ j ∈ univ.erase i, F j) = ∑ j, if j ≠ i then F j else 0 := by
    rw [← sum_filter,show univ.filter (fun j => j ≠ i) = univ.erase i by ext; simp]
  simp_rw [aux,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  rw [if_pos h,if_pos (Ne.symm h),erase_right_comm,mul_left_comm]

theorem vestidoSim (e z : At) (t : Perfil) :
    viaDoble Y e z t = viaDoble Y z e t := by
  have eq (k : ℕ) := simetrica (bucle Y) (Raiz.paso n s L R C e) (Raiz.paso n s L R C z) k
  simp only [viaDoble,eq]
  rw [add_left_comm]

theorem coronaSim (e z : At) : coronaDoble Y e z = coronaDoble Y z e := by
  exact sum_congr rfl fun k _ => by rw [simetrica]

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)
    (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)

theorem vestidosSim (e z : At) :
    dosVestidos Y d y l m h t e z = dosVestidos Y d y l m h t z e := by
  simp only [dosVestidos,sum_add_distrib,vestidoSim Y e z]
  exact congrArg (_ + ·) (intercambio _ _ _)

theorem parejaSim (e z : At) :
    pareja Y d y l m h t e z = pareja Y d y l m h t z e := by
  have hd : dosExternas Y d y e z = dosExternas Y d y z e :=
    intercambio (indica d y e) (indica d y z) (fun v => masaAt Y (cuatro (y v).1 (y v).2))
  simp only [pareja,hd,vestidosSim Y d y l m h t e z]
  ring

def Simetrica (H : Doble) : Prop := ∀ e z, H e z = H z e

theorem fichaSim : Simetrica (asignacion Y d y l m) := by
  intro e z
  unfold asignacion
  split
  · funext k g
    simp only [sum_apply,Raiz.lectura,parejaSim Y d y l m _ _ e z]
  rfl

theorem estructuraSim : Simetrica (estructura Y d) := by
  intro e z
  simp only [estructura,Pi.smul_apply,sum_apply,fichaSim Y d _ _ _ e z]

theorem simU (a g : ℕ) : Simetrica (abanico Y a g) := by
  intro e z
  funext k j
  simp only [abanico,Pi.smul_apply,Pi.add_apply,sum_apply,estructuraSim Y _ e z,
    Raiz.lectura,coronaSim Y e z]

theorem simV (a g : ℕ) : Simetrica (testigo Y a g) := by
  intro e z
  simp only [testigo,Pi.smul_apply,sum_apply,estructuraSim Y _ e z]

theorem ordenDos (G : At → At → Dos) (H : Doble)
    (hg : ∀ e ∈ activos n D L, ∀ z ∈ activos n D L, G e z = G z e)
    (hs : Simetrica H) (g : ℕ) :
    diferencia Y G H 2 g =
      (proyecta Y 0 0 (fun e z => lee (G e z) 1 g - H e z 1 g) +
       3 * proyecta Y 1 0 (fun e z => lee (G e z) 0 g - H e z 0 g))/2 := by
  let W := fun e z => lee (G e z) 0 g - H e z 0 g
  have ht : proyecta Y 0 1 W = proyecta Y 1 0 W := by
    unfold proyecta W
    rw [sum_comm]
    refine sum_congr rfl fun z hz => sum_congr rfl fun e he => ?_
    rw [hg e he z hz,hs e z,mul_left_comm]
  unfold W at ht
  norm_num [diferencia,sum_range_succ]
  rw [ht]
  ring

end Simetria

section Origen

/-- Extraer la variable de sitios en cero, conservando toda la serie auxiliar. -/
abbrev O := PowerSeries.constantCoeff Aux
abbrev M {ι : Type} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι Dos →+* Matrix ι ι Aux := O.mapMatrix

theorem sinG : M (gram Y) = 0 := by
  apply Matrix.ext
  intro i j
  exact ReinasC2Comparacion.Respuestas.sinGram Y i j

theorem sinB : M (bucle Y) = 0 := by
  apply Matrix.ext
  intro i j
  exact ReinasC2Comparacion.Respuestas.sinBucle Y i j

section Matrices
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι Dos}

theorem diagonal (A : Matrix ι ι Dos) : O (Matrix.trace A) = Matrix.trace (M A) := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum]
  rfl

theorem potenciaPos (h : M A = 0) (k : ℕ) : M (A^(k+1)) = 0 := by
  rw [map_pow,h,zero_pow (by omega : k+1 ≠ 0)]

theorem sinElegida (h : M A = 0) (T : Matrix ι ι Dos) (k : ℕ) :
    M (elige A T (k+2)) = 0 := by
  rw [elige,map_add,map_mul,map_mul,h,potenciaPos h,mul_zero,zero_mul,zero_add]

theorem sinSegunda (h : M A = 0) (T U : Matrix ι ι Dos) (k : ℕ) :
    M (dosVeces A T U (k+3)) = 0 := by
  rw [dosVeces,map_add,map_add,map_mul,map_mul,map_mul,h,sinElegida h,sinElegida h,
      mul_zero,zero_mul,zero_mul,zero_add,zero_add]

theorem soloUno (h : M A = 0) {N : ℕ} (hn : 0 < N) :
    M (∑ k ∈ range N, A^k) = 1 := by
  rw [map_sum,sum_eq_single_of_mem 0 (mem_range.mpr hn),pow_zero,map_one]
  intro k _ hk
  cases k with
  | zero => contradiction
  | succ k => exact potenciaPos h k

theorem unaElegida (h : M A = 0) {N : ℕ} (hn : 1 < N) (T : Matrix ι ι Dos) :
    M (∑ k ∈ range N, elige A T k) = M T := by
  rw [map_sum,sum_eq_single_of_mem 1 (mem_range.mpr hn)]
  · simp [elige]
  intro k _ hk
  match k with
  | 0 => simp [elige]
  | 1 => contradiction
  | k+2 => exact sinElegida h T k

end Matrices

def corto (n s : ℕ) (L R C : Finset ℕ) (e : At) (t : Perfil) :=
  let T := extremo n s L R C
  M (T t.1 * direccion n L e * T t.2)

def largo (n s : ℕ) (L R C : Finset ℕ) (e z : At) (t : Perfil) :=
  let T := extremo n s L R C
  let E := direccion n L
  let P := Raiz.paso n s L R C
  M ((T t.1 * E e * P z + T t.1 * E z * P e) * T t.2)

def directo (n s : ℕ) (R C : Finset ℕ) (t : Perfil) (i j : Linea) : Aux :=
  if t = (true,true) then O (Ensamble.campoT (soporte n R) (soporte n C) s i j) else 0

theorem lecturaDirecta (t : Perfil) (i j : ↥(soporte n L)) :
    O (matrizRama Y t i j) = directo n s R C t i j := by
  have h (P T W : Matrix ↥(soporte n L) ↥(soporte n L) Dos) :
      O ((P * gram Y * T * W) i j) = 0 := by
    change M (P * gram Y * T * W) i j = _
    simp only [map_mul,sinG,mul_zero,zero_mul,Matrix.zero_apply]
  rw [matrizRama,Ensamble.matrizFinita,map_add,Ensamble.directaT,
      show matriz (soporte n L) (ReinasCierreDos.Productos.sitio (indice Y)) = gram Y from rfl,
      h,add_zero,directo]
  split <;> simp

theorem lecturaCorta (hn : 0 < ordenInsercion J n) (e : At) (t : Perfil)
    (i j : ↥(soporte n L)) : O (enlace Y e t i j) = corto n s L R C e t i j := by
  let A := bucle Y
  let T := extremo n s L R C
  let P := Raiz.paso n s L R C
  let N := ordenInsercion J n
  change M (((T t.1 * direccion n L e) * (∑ k ∈ range N, A^k) +
    T t.1 * gram Y * (∑ k ∈ range N, elige A (P e) k)) * T t.2) i j = _
  simp only [corto,map_mul,map_add,soloUno (sinB Y) hn,sinG,mul_zero,zero_mul,add_zero,
    mul_one,A,N,T]

theorem lecturaLarga (hn : 1 < ordenInsercion J n) (e z : At) (t : Perfil)
    (i j : ↥(soporte n L)) : O (viaDoble Y e z t i j) = largo n s L R C e z t i j := by
  change M (viaDoble Y e z t) i j = _
  simp only [viaDoble,largo,map_mul,map_add,unaElegida (sinB Y) hn,sinG,
    mul_zero,zero_mul,add_zero]

def aro (n s : ℕ) (L R C : Finset ℕ) (e z : At) : Aux :=
  let P := Raiz.paso n s L R C
  O (fija (1/4) * Matrix.trace (P e * P z + P z * P e))

theorem lecturaAro (hn : 1 < ordenInsercion J n) (e z : At) :
    O (coronaDoble Y e z) = aro n s L R C e z := by
  rw [coronaDoble,map_sum,sum_eq_single_of_mem 1 (mem_range.mpr hn)]
  · unfold aro
    norm_num [dosVeces,elige]
  intro k _ hk
  match k with
  | 0 => simp [dosVeces,elige]
  | 1 => contradiction
  | k+2 =>
    rw [map_mul,diagonal,sinSegunda (sinB Y),Matrix.trace_zero,mul_zero]

end Origen

section ProyeccionLocal

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

theorem masaCero (e : At) : O (masaAt Y e) = 0 :=
  ReinasC2Comparacion.Respuestas.sinMasa Y e

def simple (e : At) := ∑ i, O (indica d y e i)

def doble (e z : At) :=
  ∑ i, O (indica d y e i) * ∑ j ∈ univ.erase i, O (indica d y z j)

theorem nula (k : ℕ) : (0:Aux)^k = if k = 0 then 1 else 0 := by
  split
  next h => rw [h,pow_zero]
  next h => exact zero_pow h

theorem polCero (hy : Vivas d y D L) :
    O (polSitios (Balance.motor Y).etiquetas d y) = if d.q = 0 then 1 else 0 := by
  have eq : polSitios (Balance.motor Y).etiquetas d y =
      ∏ i, masaAt Y (cuatro (y i).1 (y i).2) := by
    rw [Ensamble.sitioFisico]
    exact prod_congr rfl fun i _ => by
      simp only [ReinasMetas.Exterior.sitio,if_pos (hy i),masaAt]
  rw [eq,map_prod]
  simp only [masaCero,prod_const,card_univ,Fintype.card_fin,nula]

theorem externaCero (e : At) :
    O (externa Y d y e) = if d.q = 1 then simple d y e else 0 := by
  rw [externa,map_sum,simple]
  by_cases h : d.q = 1
  · rw [if_pos h]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_mul,map_prod,masaCero,prod_const,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,h,
      Nat.sub_self,pow_zero,mul_one,indica]
  rw [if_neg h]
  refine sum_eq_zero fun i _ => ?_
  have hi := i.isLt
  simp only [map_mul,map_prod,masaCero,prod_const,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    zero_pow (by omega : d.q-1 ≠ 0),mul_zero]

theorem dosCero (e z : At) :
    O (dosExternas Y d y e z) = if d.q = 2 then doble d y e z else 0 := by
  rw [dosExternas,map_sum,doble]
  by_cases h : d.q = 2
  · rw [if_pos h]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,map_sum]
    refine congrArg (O (indica d y e i) * ·) (sum_congr rfl fun j hj => ?_)
    simp only [map_mul,map_prod,masaCero,prod_const,
      card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      show d.q-1-1 = 0 by omega,pow_zero,mul_one]
  rw [if_neg h]
  refine sum_eq_zero fun i _ => ?_
  rw [map_mul,map_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => ?_)
  have hq := card_pos.mpr (show (univ.erase i).Nonempty from ⟨_,hj⟩)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hq
  simp only [map_mul,map_prod,masaCero,prod_const,
    card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    zero_pow (by omega : d.q-1-1 ≠ 0),mul_zero]

variable (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)

def enlace0 (v : ↥(enlaces d)) :=
  directo n s R C (t v) (izq Y d y l m h v) (der Y d y l m h v)

def enlace1 (e : At) (v : ↥(enlaces d)) :=
  corto n s L R C e (t v) (izq Y d y l m h v) (der Y d y l m h v)

def enlace2 (e z : At) (v : ↥(enlaces d)) :=
  largo n s L R C e z (t v) (izq Y d y l m h v) (der Y d y l m h v)

def unoEnlace (e : At) :=
  ∑ v, enlace1 Y d y l m h t e v *
    ∏ j ∈ univ.erase v, enlace0 Y d y l m h t j

def dosEnlaces (e z : At) :=
  let W := enlace0 Y d y l m h t
  let F := enlace1 Y d y l m h t
  ∑ v, (enlace2 Y d y l m h t e z v * (∏ j ∈ univ.erase v, W j) +
    F e v * ∑ j ∈ univ.erase v, F z j * ∏ k ∈ (univ.erase v).erase j, W k)

/-- Los tres casos corresponden a dos sitios explícitos, un sitio
y un enlace, o dos posiciones de enlace, quizá en el mismo enlace. -/
def reducido (e z : At) :=
  let U := (O u)^(marcaIdentidad (molde (D:=d) 0 t)).card
  if d.q = 2 then doble d y e z * U * ∏ v, enlace0 Y d y l m h t v
  else if d.q = 1 then
    simple d y e * U * unoEnlace Y d y l m h t z + simple d y z * U * unoEnlace Y d y l m h t e
  else if d.q = 0 then U * dosEnlaces Y d y l m h t e z
  else 0

theorem parejaReducida (hy : Vivas d y D L) (hn : 1 < ordenInsercion J n) (e z : At) :
    O (pareja Y d y l m h t e z) = reducido Y d y l m h t e z := by
  have hn' : 0 < ordenInsercion J n := by omega
  have hw (v : ↥(enlaces d)) :
      O (via Y d y l m h t v) = enlace0 Y d y l m h t v := lecturaDirecta Y _ _ _
  have hf (a : At) (v : ↥(enlaces d)) :
      O (cambio Y d y l m h t a v) = enlace1 Y d y l m h t a v := lecturaCorta Y hn' _ _ _ _
  have hv (a : At) : O (vestidos Y d y l m h t a) = unoEnlace Y d y l m h t a := by
    simp only [vestidos,unoEnlace,map_sum,map_mul,map_prod,hf,hw]
  have hd : O (dosVestidos Y d y l m h t e z) = dosEnlaces Y d y l m h t e z := by
    simp only [dosVestidos,dosEnlaces,enlace2,map_sum,map_mul,map_add,map_prod,hf,hw,lecturaLarga Y hn]
  simp only [pareja,reducido,map_add,map_mul,map_prod,map_pow,dosCero,externaCero,
    polCero Y d y hy,hw,hv,hd]
  split_ifs <;> first | omega | simp

end ProyeccionLocal

section Catalogo
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

def nudo (e z : At) (g : ℕ) : ℂ :=
  if h : Admitida Y d y l m then
    ∑ t : ↥(enlaces d) → Perfil,
      PowerSeries.coeff ℂ (g+(libres (molde (D:=d) 0 t)).card) (reducido Y d y l m h t e z)
  else 0

theorem nudoFijo (hy : Vivas d y D L) (hn : 1 < ordenInsercion J n) (e z : At) (g : ℕ) :
    asignacion Y d y l m e z 0 g = nudo Y d y l m e z g := by
  unfold asignacion nudo
  split
  next h =>
    simp only [sum_apply,Raiz.lectura]
    exact sum_congr rfl fun t _ => by
      rw [lee,PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact congrArg (PowerSeries.coeff ℂ _) (parejaReducida Y d y l m h t hy hn e z)
  rfl

def grafo (e z : At) (g : ℕ) :=
  let T := (Balance.motor Y).T
  pesoDiagrama Y d * ∑ y : Fin d.q → Fin n × Fin n with Vivas d y D L,
    ∑ i ∈ nudosEn T d, ∑ j ∈ d.lineasMarca T with Coinciden T d y i j,
      nudo Y d y i j e z g

theorem lecturaGrafo (hn : 1 < ordenInsercion J n) (e z : At) (g : ℕ) :
    estructura Y d e z 0 g = grafo Y d e z g := by
  simp only [estructura,grafo,Pi.smul_apply,smul_eq_mul,sum_apply]
  refine congrArg (pesoDiagrama Y d * ·) (sum_congr rfl fun y hy =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  exact nudoFijo Y d y i j (mem_filter.mp hy).2 hn e z g

theorem muchos (hq : 2 < d.q) (e z : At) (g : ℕ) : grafo Y d e z g = 0 := by
  simp [grafo,nudo,reducido,show d.q ≠ 0 by omega, show d.q ≠ 1 by omega,show d.q ≠ 2 by omega]

def parte (A : Finset Diagrama) (e z : At) (g : ℕ) :=
  ∑ D ∈ A with D.q ≤ 2, grafo Y D e z g

theorem dosSitios (A : Finset Diagrama) (hn : 1 < ordenInsercion J n) (e z : At) (g : ℕ) :
    (∑ d ∈ A, estructura Y d) e z 0 g = parte Y A e z g := by
  simp only [sum_apply,lecturaGrafo Y _ hn,parte]
  symm
  exact sum_filter_of_ne fun d _ h => le_of_not_gt fun hg => h (muchos Y d hg e z g)

def finU (g : ℕ) (e z : At) :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g * ((∑ j ∈ range (1+1+3*g+1), parte Y (sumasFinitas j T).1.choose e z g) +
    PowerSeries.coeff ℂ g (aro n s L R C e z))

def finV (g : ℕ) (e z : At) :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g * ∑ j ∈ range (1+1+3*g), parte Y (sumasFinitas (j+1) T).2.choose e z g

theorem sector (A : ℕ → Finset Diagrama) (N : ℕ)
    (hn : 1 < ordenInsercion J n) (e z : At) (g : ℕ) :
    (∑ j ∈ range N, ∑ d ∈ A j, estructura Y d) e z 0 g =
    ∑ j ∈ range N, parte Y (A j) e z g := by
  simp only [sum_apply]
  exact sum_congr rfl fun j _ => by
    simpa only [sum_apply] using dosSitios Y (A j) hn e z g

theorem nucleoReducidoU (hn : 1 < ordenInsercion J n) (g : ℕ) (e z : At) :
    nucleoU Y g e z = finU Y g e z := by
  have hh : Raiz.lectura (coronaDoble Y e) 0 z 0 g =
      PowerSeries.coeff ℂ g (aro n s L R C e z) := by
    rw [Raiz.lectura,Nat.add_zero,lee,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (PowerSeries.coeff ℂ g) (lecturaAro Y hn e z)
  simp only [nucleoU,abanico,finU,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hh,
    sector Y (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose) (1+1+3*g+1) hn e z g]

theorem nucleoReducidoV (hn : 1 < ordenInsercion J n) (g : ℕ) (e z : At) :
    nucleoV Y g e z = finV Y g e z := by
  simp only [nucleoV,testigo,finV,Pi.smul_apply,smul_eq_mul,
    sector Y (fun j => (sumasFinitas (j+1) (Balance.motor Y).T).2.choose) (1+1+3*g) hn e z g]

end Catalogo

section Perfiles

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)
    (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)

/-- Cada enlace que no sea directo requiere al menos una posición. -/
def otros := univ.filter fun v => t v ≠ (true,true)

theorem productoNulo (S : Finset ↥(enlaces d)) (hc : (Sᶜ).card < (otros d t).card) :
    ∏ v ∈ S, enlace0 Y d y l m h t v = 0 := by
  have hn : ¬ otros d t ⊆ Sᶜ := fun hs => (not_le.mpr hc) (card_le_card hs)
  obtain ⟨v,hv,hs⟩ := Finset.not_subset.mp hn
  have hv' : v ∈ S := by simpa using hs
  exact prod_eq_zero hv' (by simp only [enlace0,directo,if_neg (mem_filter.mp hv).2])

theorem sinPerfil (hc : 2 < d.q + (otros d t).card) (e z : At) :
    reducido Y d y l m h t e z = 0 := by
  have hw (hq : d.q ≤ 1) (v : ↥(enlaces d)) :
      ∏ j ∈ univ.erase v, enlace0 Y d y l m h t j = 0 := by
    apply productoNulo
    rw [compl_erase,compl_univ]
    change 1 < _
    omega
  have hx (hq : d.q = 0) (v j : ↥(enlaces d)) :
      ∏ k ∈ (univ.erase v).erase j, enlace0 Y d y l m h t k = 0 := by
    apply productoNulo
    rw [compl_erase,compl_erase,compl_univ]
    have hf := card_insert_le j ({v} : Finset ↥(enlaces d))
    rw [card_singleton] at hf
    exact lt_of_le_of_lt hf (by omega)
  simp only [reducido]
  split_ifs with h₂ h₁ h₀
  · rw [productoNulo Y d y l m h t univ (by rw [compl_univ,card_empty]; omega),mul_zero]
  · simp only [unoEnlace,hw (by omega),mul_zero,sum_const_zero,add_zero]
  · simp only [dosEnlaces,hw (by omega),hx h₀,mul_zero,sum_const_zero,add_zero]
  · rfl

theorem recorta (e z : At) (g : ℕ) :
    nudo Y d y l m e z g =
    if h : Admitida Y d y l m then
      ∑ t : ↥(enlaces d) → Perfil with d.q + (otros d t).card ≤ 2,
        PowerSeries.coeff ℂ (g+(libres (molde (D:=d) 0 t)).card) (reducido Y d y l m h t e z)
    else 0 := by
  unfold nudo
  split
  next h =>
    symm
    apply sum_filter_of_ne
    intro t _ ht
    exact le_of_not_gt fun hg => ht (by rw [sinPerfil Y d y l m h t hg,map_zero])
  rfl

theorem unico (hq : d.q = 2) (e z : At) (g : ℕ) :
    nudo Y d y l m e z g =
    let t : ↥(enlaces d) → Perfil := fun _ => (true,true)
    if h : Admitida Y d y l m then
      PowerSeries.coeff ℂ (g+(libres (molde (D:=d) 0 t)).card) (reducido Y d y l m h t e z)
    else 0 := by
  simp only [nudo]
  split
  next h =>
    apply sum_eq_single_of_mem _ (mem_univ _)
    intro s _ hs
    have hc : 0 < (otros d s).card := by
      apply card_pos.mpr
      obtain ⟨v,hv⟩ := Function.ne_iff.mp hs
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    rw [sinPerfil Y d y l m h s (by omega),map_zero]
  rfl

end Perfiles

end
end ReinasC2Respuesta.Red
