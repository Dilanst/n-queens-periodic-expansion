import ReinasUnion.Identidad
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Productos de ciclos y cadenas en B5.

En la primera variable se cuenta el grado de inserción. En la segunda
se cuentan pares de campo antes de descontar los nudos libres y añadir
las identidades de marca. La escala s se aplica después de esa corrección.

Para A = -BH se usa D = det(1-A). La identidad de Jacobi con resto
explícito da D' + 2DC' = 0 en el corte, donde C es la suma de ciclos.
El mismo D elimina el denominador de una cadena abierta. Para distinguir
qué nudos son libres se retienen los dos tramos terminales de cada cadena.

Los resultados de rama son leyCiclos, leyFicha y sinCiclos.
productoEnlaces suma los perfiles de una red con las líneas ya elegidas.
No incluye la suma exterior sobre diagramas ni supone su igualdad con
la tabla de momentos. -/
namespace ReinasCierreDos.Productos
open Finset ReinasUnica PowerSeries
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def prima (A : Matrix ι ι Dos) : Matrix ι ι Dos := fun i j => dz (A i j)

omit [Fintype ι] in
theorem columnas (U : Finset ι) (f : ι → Dos) :
    dz (∏ i ∈ U, f i) = ∑ i ∈ U, dz (f i) * ∏ j ∈ U.erase i, f j := by
  induction U using Finset.induction_on with
  | empty => simp [dzUno]
  | @insert i U hi ih =>
    rw [prod_insert hi, dzProducto, ih, sum_insert hi, erase_insert hi, add_comm,
      mul_comm (∏ j ∈ U, f j),mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hn : j ≠ i := by rintro rfl; exact hi hj
    rw [erase_insert_of_ne hn.symm,prod_insert (by simp [hi])]
    ring

/-- Fórmula de Jacobi sobre ℂ[[u]][[z]], sin pedir una inversa. -/
theorem jacobi (A : Matrix ι ι Dos) :
    dz A.det = Matrix.trace (A.adjugate * prima A) := by
  have h (j : ι) : (A.adjugate * prima A) j j =
      (A.updateCol j (fun i => dz (A i j))).det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
    rfl
  change dz A.det = ∑ j, (A.adjugate * prima A) j j
  simp only [h,Matrix.det_apply',map_sum,dzProducto,Derivation.map_intCast,
    mul_zero,add_zero,columnas,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ (fun i => (A.updateCol j (fun k => dz (A k j))) (σ i) i)
    (mem_univ j)]
  simp only [Matrix.updateCol_self]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  simp [Matrix.updateCol_apply, (mem_erase.mp hi).1]

omit [DecidableEq ι] in
theorem primaPor (A B : Matrix ι ι Dos) :
    prima (A * B) = prima A * B + A * prima B := by
  apply Matrix.ext
  intro i j
  simp only [prima, Matrix.mul_apply,Matrix.add_apply,map_sum,dzProducto,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype ι] in
theorem primaUno : prima (1 : Matrix ι ι Dos) = 0 := by
  apply Matrix.ext
  intro i j
  by_cases he : i = j <;> simp [prima,Matrix.one_apply,he,dzUno]

theorem rota (A : Matrix ι ι Dos) (k l : ℕ) :
    Matrix.trace (prima (A^(k+1)) * A^l) =
      ((k:Dos)+1) * Matrix.trace (A^(k+l) * prima A) := by
  induction k generalizing l with
  | zero => simp [Matrix.trace_mul_comm (prima A) (A^l)]
  | succ k ih =>
    rw [pow_succ A (k+1), primaPor, add_mul, Matrix.trace_add,
      Matrix.mul_assoc, ← pow_succ', ih, Matrix.trace_mul_comm (A^(k+1)*prima A),
      ← Matrix.mul_assoc, ← pow_add]
    rw [show k+(l+1) = k+1+l by omega, show l+(k+1) = k+1+l by omega]
    push_cast
    ring

theorem derivaTraza (A : Matrix ι ι Dos) (k : ℕ) :
    dz (Matrix.trace (A^(k+1))) =
      ((k:Dos)+1) * Matrix.trace (A^k * prima A) := by
  have h := rota A k 0
  simp only [pow_zero,mul_one,Nat.add_zero] at h
  rw [← h]
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,prima]

def circulos (A : Matrix ι ι Dos) (N : ℕ) : Dos :=
  ∑ k ∈ range N, fija (1/(2*((k:ℂ)+1))) * Matrix.trace (A^(k+1))

theorem derivaCirculos (A : Matrix ι ι Dos) (N : ℕ) :
    2*dz (circulos A N) = ∑ k ∈ range N, Matrix.trace (A^k * prima A) := by
  rw [circulos,map_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h : dz (fija (1/(2*((k:ℂ)+1)))) = 0 := PowerSeries.derivative_C _
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hc : 2 * fija (1/(2*((k:ℂ)+1))) * ((k:Dos)+1) = 1 := by
    have e : 2 * (1/(2*((k:ℂ)+1))) * ((k:ℂ)+1) = 1 := by field_simp
    simpa only [map_mul,map_add,map_one,map_natCast,map_ofNat] using congrArg fija e
  rw [dzProducto,h,mul_zero,add_zero,derivaTraza,← mul_assoc,← mul_assoc,hc,one_mul]

def cola (A : Matrix ι ι Dos) (N : ℕ) :=
  Matrix.trace ((1-A).adjugate * A^N * prima A)

theorem resta (A : Matrix ι ι Dos) (N : ℕ) :
    cola A N - cola A (N+1) = (1-A).det * Matrix.trace (A^N * prima A) := by
  rw [cola,cola,← Matrix.trace_sub,← sub_mul,← mul_sub,pow_succ',
    ← one_sub_mul,← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

/-- Identidad previa al corte, con el resto de longitud N. -/
theorem exacta (A : Matrix ι ι Dos) (N : ℕ) :
    dz (1-A).det + (1-A).det * (2*dz (circulos A N)) = -cola A N := by
  rw [derivaCirculos,mul_sum]
  induction N with
  | zero =>
    have h : prima (1-A) = -prima A := by
      rw [show prima (1-A) = prima 1 - prima A by
        apply Matrix.ext; intro i j; simp only [prima,Matrix.sub_apply,map_sub], primaUno,zero_sub]
    rw [sum_range_zero,add_zero,jacobi,h,Matrix.mul_neg,Matrix.trace_neg,cola,pow_zero,mul_one]
  | succ N ih =>
    rw [sum_range_succ,← add_assoc,ih,← resta]
    ring

theorem productoCiclos (A : Matrix ι ι Dos) (ha : ∀ i j, (X:Dos) ∣ A i j) (N G : ℕ) :
    Cerca N G (dz (1-A).det + (1-A).det * (2*dz (circulos A N))) 0 := by
  choose W hW using ha
  have he : A = (X:Dos) • (show Matrix ι ι Dos from W) := by
    apply Matrix.ext
    intro i j
    exact hW i j
  have hd : (X:Dos)^N ∣ cola A N := by
    rw [cola,congrArg (fun Z : Matrix ι ι Dos => Z^N) he,smul_pow,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  intro a ha' g _
  rw [exacta,leeCero,lee,map_neg,X_pow_dvd_iff.mp hd a ha',neg_zero,map_zero]

theorem inicioDet (A : Matrix ι ι Dos) (ha : ∀ i j, (X:Dos) ∣ A i j) :
    lee (1-A).det 0 0 = 1 := by
  have he : A.map (constantCoeff Aux) = 0 := by
    apply Matrix.ext
    intro i j
    exact X_dvd_iff.mp (ha i j)
  have hz : (constantCoeff Aux).mapMatrix A = 0 := he
  rw [lee,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
    RingHom.map_det,map_sub,map_one,hz,sub_zero,Matrix.det_one,map_one]

end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasUnion ReinasComponentes ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500

variable {N G : ℕ} {F U V D S T : Dos}

theorem cancela (h : lee D 0 0 = 1) :
    Cerca N G (U*D) (V*D) ↔ Cerca N G U V := by
  constructor
  · intro e
    apply Identidad.cancela (lee D) (lee U) (lee V) h N G
    intro a ha g hg
    simpa only [leePor] using e a ha g hg
  exact fun e => e.por D

theorem doble : Cerca N G (2*U) (2*V) ↔ Cerca N G U V := by
  constructor
  · intro e a ha g hg
    have h := e a ha g hg
    rw [two_mul,two_mul,leeSuma,leeSuma,← two_mul,← two_mul] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  intro e
  rw [two_mul,two_mul]
  exact e.mas e

theorem restaComun : Cerca N G (U-T) (V-T) ↔ Cerca N G U V := by
  constructor
  · intro e a ha g hg
    have h := e a ha g hg
    rw [leeResta,leeResta] at h
    simpa only [sub_add_cancel] using congrArg (· + lee T a g) h
  intro e a ha g hg
  rw [leeResta,leeResta,e a ha g hg]

theorem izquierdo (hf : lee F 0 0 = 1) (hd : lee D 0 0 = 1)
    (ht : Cerca N G (dz D + D*(2*dz T)) 0) :
    Cerca N G (U*F) (dz F) ↔
      Cerca N G (2*(U-dz T)*(D*F^2)) (dz (D*F^2)) := by
  have h : Cerca N G (dz (D*F^2)) (2*(dz F*F*D)-2*dz T*(D*F^2)) := by
    let Z := 2*(dz F*F*D)-2*dz T*(D*F^2)
    have hx := (ht.por (F^2)).mas (Cerca.refl Z)
    rw [zero_mul,zero_add] at hx
    rw [show dz (D*F^2) = (dz D + D*(2*dz T))*F^2+Z by
      rw [pow_two,dzProducto,dzProducto]; unfold Z; ring]
    exact hx
  have he : 2*(U-dz T)*(D*F^2) = 2*(U*F*F*D)-2*dz T*(D*F^2) := by ring
  rw [he,← cancela (D:=F) hf,← cancela (D:=D) hd,← doble,
    ← restaComun (T:=2*dz T*(D*F^2))]
  exact ⟨fun e => e.trans h.sim,fun e => e.trans h⟩

theorem derecho (hf : lee F 0 0 = 1) (hd : lee D 0 0 = 1) :
    Cerca N G (V*F) S ↔ Cerca N G (V*(D*F^2)) (D*F*S) := by
  rw [← cancela (D:=F) hf,← cancela (D:=D) hd,
    show V*F*F*D = V*(D*F^2) by ring,show S*F*D = D*F*S by ring]

theorem escalaDz (s : ℕ) (P : Dos) : dilata s (dz P) = dz (dilata s P) := by
  apply extDos
  intro a g
  rw [leeDilata,leeD,leeD,leeDilata]
  ring

theorem escalaProducto (s : ℕ) (h : Cerca N G (dz D + D*(2*dz T)) 0) :
    Cerca N G (dz (dilata s D) + dilata s D*(2*dz (dilata s T))) 0 := by
  intro a ha g hg
  have e := congrArg ((s:ℂ)^g * ·) (h a ha g hg)
  dsimp only at e
  rw [← leeDilata, ← leeDilata,map_add,map_mul,map_mul,map_ofNat,escalaDz,escalaDz,map_zero] at e
  exact e

end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica PowerSeries ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500

def u : Dos := C Aux (X:Aux)
def letra (i j : ℕ) := (X:Dos)^i * u^j

theorem leeLetra (i j a g : ℕ) :
    lee (letra i j) a g = if (i,j) = (a,g) then 1 else 0 := by
  rw [letra,u,← map_pow,mul_comm,lee,coeff_C_mul_X_pow]
  by_cases ha : i = a
  · subst i
    simp [coeff_X_pow,eq_comm]
  simp [ha,Ne.symm ha]

theorem polinomio (P : Paquete) (d : P.indice → ℕ × ℕ) :
    dos (porGrados P d) =
      ∑ x ∈ P.claves, fija (P.peso x) * letra (d x).1 (d x).2 := by
  apply extDos
  intro a g
  simp only [leeDos,leeFin,leeFija,leeLetra,porGrados,sum_filter,mul_ite,
    mul_one,mul_zero,Prod.mk.eta]

def cuenta (v : Cadena) := letra (longitud v + v.sitios.sum) (gCamino v)

theorem cuentaPaso (v : Cadena) (h : ℕ) (b : Bool) :
    cuenta (prolonga v h b) = cuenta v * X^(h+1) * u^b.toNat := by
  have he : longitud (prolonga v h b) + (prolonga v h b).sitios.sum =
      longitud v + v.sitios.sum + (h+1) := by
    simp [prolonga,longitud]
    omega
  rw [cuenta,he,gProlonga,cuenta,letra,letra,pow_add,pow_add]
  ring

section Matrices
variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)

def base (i j : Linea) : Dos :=
  ∑ x ∈ (B i j).claves, fija ((B i j).peso x) * u^(β i j x).toNat

def sitio (i j : Linea) : Dos :=
  ∑ x ∈ (H i j).claves, fija ((H i j).peso x) * X^(δ i j x+1)

def paso (l : ℕ) (i j : Linea) : Dos :=
  ∑ x ∈ (camino S B H l i j).claves,
    fija ((camino S B H l i j).peso x) * cuenta (leeCamino S β δ l i j x)

theorem primerPaso (i j : Linea) : paso S β δ 0 i j = base β i j := by
  unfold paso base
  apply sum_congr rfl
  intro x _
  change fija ((B i j).peso x) * cuenta ⟨[],fun _ => β i j x⟩ = _
  cases he : β i j x <;> simp [cuenta,letra,gCamino,longitud]

theorem siguiente (l : ℕ) (i j : Linea) :
    paso S β δ (l+1) i j =
      ∑ k ∈ S, (∑ v ∈ S, paso S β δ l i v * sitio δ v k) * base β k j := by
  unfold paso sitio base
  simp only [camino,caminoProd,unePaq,cruzaPaq,sum_sigma,sum_product,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  change fija ((camino S B H l i v).peso x * (H v k).peso y * (B k j).peso w) *
    cuenta (prolonga (leeCamino S β δ l i v x) (δ v k y) (β k j w)) = _
  rw [cuentaPaso,map_mul,map_mul]
  ring

def matriz (f : Linea → Linea → Dos) : Matrix S S Dos := fun i j => f i j

theorem por (f h : Linea → Linea → Dos) :
    matriz S (fun i j => ∑ k ∈ S, f i k * h k j) = matriz S f * matriz S h := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,univ_eq_attach]
  exact (sum_attach S (fun k => f i k * h k j)).symm

theorem transferir (l : ℕ) :
    matriz S (paso S β δ l) =
      (matriz S (base β) * matriz S (sitio δ))^l * matriz S (base β) := by
  induction l with
  | zero =>
    rw [pow_zero,one_mul]
    exact congrArg (matriz S) (funext fun i => funext fun j => primerPaso S β δ i j)
  | succ l ih =>
    rw [funext fun i => funext fun j => siguiente S β δ l i j,
      por S (fun i k => ∑ v ∈ S, paso S β δ l i v * sitio δ v k) (base β),
      por S (paso S β δ l) (sitio δ),ih,pow_succ,Matrix.mul_assoc _ (matriz S (base β))]

def giro := (-1:Dos) • (matriz S (base β) * matriz S (sitio δ))

theorem positivo (i j : S) : (X:Dos) ∣ giro S β δ i j := by
  simp only [giro,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  apply dvd_mul_of_dvd_right
  refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
  change (X:Dos) ∣ sitio δ k j
  refine Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right ?_ _
  rw [pow_succ]
  exact dvd_mul_left _ _

theorem cierra (l : ℕ) :
    dos (porGrados (traza S B H l) (leeTraza S β δ l)) =
      fija (1/(2*((l:ℂ)+1))) * Matrix.trace ((giro S β δ)^(l+1)) := by
  have he : Matrix.trace ((matriz S (base β) * matriz S (sitio δ))^(l+1)) =
      ∑ i ∈ S, ∑ j ∈ S, paso S β δ l i j * sitio δ j i := by
    rw [pow_succ,← Matrix.mul_assoc,← transferir,← por,Matrix.trace,univ_eq_attach]
    exact sum_attach S (fun i => ∑ j ∈ S, paso S β δ l i j * sitio δ j i)
  have hc : fija (1/(2*((l:ℂ)+1))) * (-1:Dos)^(l+1) =
      fija ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) := by
    rw [show (-1:ℂ)^(l+1)/(2*((l:ℂ)+1)) =
      (1/(2*((l:ℂ)+1))) * (-1:ℂ)^(l+1) by ring,map_mul,map_pow,map_neg,map_one]
  rw [polinomio,giro,smul_pow,Matrix.trace_smul,he,smul_eq_mul,← mul_assoc,hc]
  simp only [traza,escalaPaq,caminoProd,unePaq,cruzaPaq,sum_sigma,sum_product,paso,sitio,
    mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have aux (a b c : ℕ) : a+1+b+c = (a+b)+(c+1) := by omega
  simp only [leeTraza,gradosTraza,aux,letra,cuenta,gCamino,map_mul]
  rw [pow_add (X:Dos) (longitud _ + _)]
  ring

/-- Cada traza de la tabla, con su signo y su divisor 2l, se obtiene
de una potencia de la misma matriz formal de aristas. -/
theorem abarca (N : ℕ) :
    dos (ciclosTraza S β δ N) = circulos (giro S β δ) N := by
  apply extDos
  intro a g
  rw [leeDos,sumaDeCiclos,circulos,leeFin]
  exact sum_congr rfl fun l _ => by rw [← cierra,leeDos]

end Matrices
end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasExtraccion ReinasRecorte
open ReinasUnion ReinasRamas ReinasRefina ReinasDiscos ReinasNexos
open ReinasMetas.Exterior ReinasOperador ReinasInserta
open ReinasCoste (sumasFinitas)
open ReinasEnlace.General (fondo sello)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def bucle := giro (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
  (Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
    (columnasGram (columna n) (viva L Y.x)))

def det := dilata s (1-bucle Y).det
def ciclo := dilata s (dos (Balance.motor Y).ciclos)

theorem constante : lee (det Y) 0 0 = 1 := by
  rw [det,leeDilata,pow_zero,one_mul]
  exact inicioDet _ (positivo _ _ _)

theorem traza :
    dos (Balance.motor Y).ciclos = circulos (bucle Y) (ordenInsercion J n) :=
  abarca (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))) (ordenInsercion J n)

/-- El producto de ciclos puros para toda rama, sin tope auxiliar. -/
theorem ciclos (G : ℕ) : Cerca (ordenInsercion J n) G
    (dz (det Y) + det Y * (2*dz (ciclo Y))) 0 := by
  rw [det,ciclo,traza]
  apply escalaProducto
  exact productoCiclos _ (positivo _ _ _) _ _

theorem entrada (g : ℕ) : (Balance.motor Y).ciclos 1 g = 0 := by
  match g with
  | 0 => exact Balance.diagonal Y
  | 1 => exact ReinasEmpareja.Bloque.fisico Y
  | g+2 =>
    by_contra hn
    have := (Balance.motor Y).gradoC 1 (g+2) hn
    omega

/-- Sólo las redes con vértices. Se conserva la excepción de la tabla
original en (1,1) y se le descuenta la traza ya contabilizada. -/
def vertices (a g : ℕ) : ℂ :=
  let M := Balance.motor Y
  if a = 0 then 0 else
  if a = 1 ∧ g = 1 then
    2*fondo Y 2 1 - 2*fondo Y 2 0*fondo Y 0 1 - 2*((s:ℂ)*M.ciclos 2 1)
  else ((a:ℂ)+1) * ((s:ℂ)^g * ∑ j ∈ range (a+1+3*g+1),
    redes M.X (ordenes M) (sumasFinitas j M.T).1.choose (a+1) g)

theorem separacion : dos (Identidad.libre Y) - dz (ciclo Y) = dos (vertices Y) := by
  apply extDos
  intro a g
  rw [leeResta,leeDos,leeD,ciclo,leeDilata,leeDos,leeDos,Identidad.libre,vertices]
  by_cases ha : a = 0
  · subst a
    simp [entrada]
  rw [if_neg ha,if_neg ha]
  by_cases e : a = 1 ∧ g = 1
  · obtain ⟨rfl,rfl⟩ := e
    norm_num
  rw [if_neg e,if_neg e,Identidad.ordinaria,serieU,leeDilata,ReinasUnica.tot,leeFin]
  simp only [leeDos,sinMarca,sum_add_distrib]
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_self,Nat.succ_pos,if_true]
  ring

end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica PowerSeries ReinasCorrespondencia
open ReinasExtraccion hiding prolonga lee
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800
variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
variable (p q : Bool → Dos)

/-- Los multiplicadores distinguen los dos tramos terminales. Pueden
ser los indicadores de una pareja de bits concreta. -/
def tramo (i j : Linea) : Dos :=
  ∑ x ∈ (B i j).claves, fija ((B i j).peso x) * u^(β i j x).toNat * p (β i j x)

def mon (v : Cadena) := cuenta v * p (v.usaCampo 0) * q (v.usaCampo (longitud v))

def cadena (l : ℕ) (i j : Linea) : Dos :=
  ∑ x ∈ (camino S B H l i j).claves,
    fija ((camino S B H l i j).peso x) * mon p q (leeCamino S β δ l i j x)

theorem terminal (v : Cadena) (r : ℕ) (t : Bool) :
    mon p q (prolonga v r t) =
      mon p 1 v * X^(r+1) * (u^t.toNat * q t) := by
  rw [mon,cuentaPaso,(prolongaCampos v r t).1,(prolongaCampos v r t).2.1,
    (prolongaCampos v r t).2.2 0 (Nat.zero_le _),mon,Pi.one_apply]
  ring

theorem primera (i j : Linea) : cadena S β δ p 1 0 i j = tramo β p i j := by
  unfold cadena tramo
  refine sum_congr rfl fun x _ => ?_
  change fija ((B i j).peso x) * mon p 1 ⟨[],fun _ => β i j x⟩ = _
  cases he : β i j x <;> simp [mon,cuenta,letra,gCamino,longitud,mul_assoc]

theorem anade (l : ℕ) (i j : Linea) :
    cadena S β δ p q (l+1) i j =
      ∑ k ∈ S, (∑ v ∈ S, cadena S β δ p 1 l i v * sitio δ v k) * tramo β q k j := by
  unfold cadena sitio tramo
  simp only [camino,caminoProd,unePaq,cruzaPaq,sum_sigma,sum_product,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  change fija ((camino S B H l i v).peso x * (H v k).peso y * (B k j).peso w) *
    mon p q (prolonga (leeCamino S β δ l i v x) (δ v k y) (β k j w)) = _
  rw [terminal,map_mul,map_mul]
  ring

theorem anadeMat (l : ℕ) :
    matriz S (cadena S β δ p q (l+1)) =
      matriz S (cadena S β δ p 1 l) * matriz S (sitio δ) * matriz S (tramo β q) := by
  rw [funext fun i => funext fun j => anade S β δ p q l i j,
    por S (fun i k => ∑ v ∈ S, cadena S β δ p 1 l i v * sitio δ v k) (tramo β q),
    por S (cadena S β δ p 1 l) (sitio δ)]

theorem enlace (l : ℕ) :
    matriz S (cadena S β δ p 1 l) * matriz S (sitio δ) =
      matriz S (tramo β p) * matriz S (sitio δ) *
        (matriz S (base β) * matriz S (sitio δ))^l := by
  induction l with
  | zero =>
    rw [pow_zero,mul_one,funext fun i => funext fun j => primera S β δ p i j]
  | succ l ih =>
    rw [anadeMat,ih,show tramo β 1 = base β by funext i j; simp [tramo,base],
      pow_succ]
    simp only [Matrix.mul_assoc]

def abierta (E : MatPaq) (N : ℕ) (i j : Linea) : Dos :=
  ∑ x ∈ (arista S E B H N i j).claves,
    fija ((arista S E B H N i j).peso x) * mon p q (leeArista S E β δ N i j x)

def directa (E : MatPaq) (i j : Linea) : Dos :=
  fija (totalPaq (E i j)) * mon p q elemental

theorem abre (E : MatPaq) (N : ℕ) (i j : Linea) :
    abierta S β δ p q E N i j =
      directa p q E i j + ∑ l ∈ range N, (-1:Dos)^l * cadena S β δ p q (l+1) i j := by
  unfold abierta
  simp only [arista,unePaq,sum_sigma,sum_range_succ']
  rw [add_comm]
  congr 1
  · change (∑ x ∈ (E i j).claves, fija ((E i j).peso x) * mon p q elemental) = _
    rw [directa,totalPaq,map_sum,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  change (∑ x ∈ (camino S B H (l+1) i j).claves,
    fija ((-1:ℂ)^l * (camino S B H (l+1) i j).peso x) *
    mon p q (leeCamino S β δ (l+1) i j x)) = _
  simp only [cadena,map_mul,map_pow,map_neg,map_one,mul_sum,mul_assoc]

theorem abiertas (E : MatPaq) (N : ℕ) :
    matriz S (abierta S β δ p q E N) - matriz S (directa p q E) =
      matriz S (tramo β p) * matriz S (sitio δ) *
        (∑ l ∈ range N, giro S β δ ^ l) * matriz S (tramo β q) := by
  rw [mul_sum,sum_mul]
  have hh (l : ℕ) :
      matriz S (tramo β p) * matriz S (sitio δ) * giro S β δ ^ l * matriz S (tramo β q) =
      (-1:Dos)^l • matriz S (cadena S β δ p q (l+1)) := by
    rw [anadeMat,enlace,giro,smul_pow,Matrix.mul_smul,Matrix.smul_mul]
  simp_rw [hh]
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply,Matrix.sum_apply]
  simp only [matriz,abre,add_sub_cancel_left,Matrix.smul_apply,smul_eq_mul]

section Geometrica
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finita (A P Q : Matrix ι ι Dos) (N : ℕ) :
    (1-A).det • (P * (∑ l ∈ range N, A^l) * Q) =
    P * (1-A).adjugate * Q - P * (1-A).adjugate * A^N * Q := by
  have h : (1-A).det • (∑ l ∈ range N, A^l) =
      (1-A).adjugate * (1-A^N) := by
    rw [← mul_neg_geom_sum A N,← Matrix.mul_assoc,Matrix.adjugate_mul,
      Matrix.smul_mul,one_mul]
  rw [← Matrix.smul_mul,← Matrix.mul_smul,h,← Matrix.mul_assoc,mul_sub,mul_one,sub_mul]

end Geometrica

theorem paga (i j : S) : (X:Dos) ∣ (matriz S (tramo β p) * matriz S (sitio δ)) i j := by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
  change (X:Dos) ∣ sitio δ k j
  refine Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right ?_ _
  rw [pow_succ]
  exact dvd_mul_left _ _

theorem restoAbierto {ι : Type} [Fintype ι] [DecidableEq ι] (A P Q : Matrix ι ι Dos)
    (hA : ∀ i j, (X:Dos) ∣ A i j) (hP : ∀ i j, (X:Dos) ∣ P i j) (N : ℕ) (i j : ι) :
    (X:Dos)^(N+1) ∣ (P * (1-A).adjugate * A^N * Q) i j := by
  choose W hW using hA
  choose Z hZ using hP
  have a : A = (X:Dos) • (show Matrix ι ι Dos from W) := Matrix.ext hW
  have b : P = (X:Dos) • (show Matrix ι ι Dos from Z) := Matrix.ext hZ
  rw [b,congrArg (fun M : Matrix ι ι Dos => M^N) a,smul_pow,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,smul_smul, Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,← pow_succ']
  exact dvd_mul_right _ _

/-- La misma matriz que contabiliza las trazas elimina el denominador de
una cadena abierta. El extremo inicial y el final se controlan por separado.
Se agrega un sitio al resto porque la cadena no vacía empieza por H. -/
theorem productoAbierto (E : MatPaq) (N G : ℕ) (i j : S) :
    Cerca (N+1) G
      ((1-giro S β δ).det * (abierta S β δ p q E N i j - directa p q E i j))
      ((matriz S (tramo β p) * matriz S (sitio δ) *
        (1-giro S β δ).adjugate * matriz S (tramo β q)) i j) := by
  let A := giro S β δ
  let P := matriz S (tramo β p) * matriz S (sitio δ)
  let Q := matriz S (tramo β q)
  have he := finita A P Q N
  have ha : matriz S (abierta S β δ p q E N) - matriz S (directa p q E) =
      P * (∑ l ∈ range N, A^l) * Q := abiertas S β δ p q E N
  rw [← ha] at he
  have hu := congrArg (fun M : Matrix S S Dos => M i j) he
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply] at hu
  have hd := restoAbierto A P Q (positivo S β δ) (paga S β δ p) N i j
  intro a h g _
  change lee ((1-A).det * (matriz S (abierta S β δ p q E N) i j -
      matriz S (directa p q E) i j)) a g = _
  rw [hu,leeResta,show lee ((P * (1-A).adjugate * A^N * Q) i j) a g = 0 by
    rw [lee, X_pow_dvd_iff.mp hd a h,map_zero],sub_zero]

end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasCoste
open ReinasExtraccion hiding prolonga lee
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

def punta (b t : Bool) : Dos := if t = b then 1 else 0

def perfil (v : Cadena) : Bool × Bool :=
  (decide (0 ∈ tramos v),decide (longitud v ∈ tramos v))

/-- Las dos decisiones de los extremos de cada enlace determinan las
correcciones al grado auxiliar, también en presencia de la marca. -/
theorem correcciones {D : Diagrama} (hv : D.Valido) (z z' : Ficha D)
    (hp : ∀ p ∈ enlaces D, perfil (z.cadena p) = perfil (z'.cadena p)) :
    libres z = libres z' ∧ marcaIdentidad z = marcaIdentidad z' := by
  have hb (p) (h : p ∈ enlaces D) :
      (0 ∈ tramos (z.cadena p) ↔ 0 ∈ tramos (z'.cadena p)) ∧
      (longitud (z.cadena p) ∈ tramos (z.cadena p) ↔
       longitud (z'.cadena p) ∈ tramos (z'.cadena p)) := by
    have hh := hp p h
    have hu (c : Cadena) : (perfil c).1 = true ↔ 0 ∈ tramos c := by simp [perfil]
    have hv' (c : Cadena) : (perfil c).2 = true ↔ longitud c ∈ tramos c := by simp [perfil]
    rw [← hu,← hu,← hv',← hv',hh]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have he (p) (h : p ∈ D.Puertos) : enCampo z p ↔ enCampo z' p := by
    unfold enCampo
    by_cases ht : D.tipo p = .campo
    · by_cases ho : p.orden < (D.par p).orden
      · rw [if_pos ho,if_pos ho,(hb p (mem_filter.mpr ⟨h,ht,ho⟩)).1]
      obtain ⟨hm,hi,hn,he⟩ := v_par hv h
      have hz : (D.par p).orden < (D.par (D.par p)).orden := by
        rw [hi]
        have : p.orden ≠ (D.par p).orden := fun t => hn (orden_inj t).symm
        omega
      rw [if_neg ho,if_neg ho,(hb (D.par p) (mem_filter.mpr ⟨hm,he.trans ht,hz⟩)).2]
    simp [ht]
  have hu : extremos z = extremos z' := filter_congr he
  refine ⟨?_,by rw [marcaIdentidad,marcaIdentidad,hu]⟩
  refine filter_congr fun k hk => ?_
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  exact or_congr (he _ ((nudo_mem D k t).mpr ⟨mem_range.mp hk,ht⟩)) Iff.rfl

section Paquetes
variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ)

theorem campos (i j : Linea) (x : (arista S E B H N i j).indice) :
    let v := leeArista S E β δ N i j x
    perfil v = (v.usaCampo 0, v.usaCampo (longitud v)) ∧ (tramos v).card = gCamino v := by
  dsimp only
  by_cases he : longitud (leeArista S E β δ N i j x) = 0
  · have hz : leeArista S E β δ N i j x = elemental := by
      rw [longitudArista] at he
      simp [leeArista,he]
    rw [hz]
    simp [perfil,elemental,tramos,gCamino,longitud]
  simp [perfil,tramos,gCamino,he]

def seleccion (t : Bool × Bool) (i j : Linea) : Paquete :=
  let F := arista S E B H N i j
  ⟨F.indice, F.claves.filter fun x => perfil (leeArista S E β δ N i j x) = t, F.peso⟩

def cuentaArista (t : Bool × Bool) (i j : Linea) (x : (seleccion S β δ E N t i j).indice) :=
  let v := leeArista S E β δ N i j x
  (longitud v + v.sitios.sum, (tramos v).card)

def tabla (t : Bool × Bool) (i j : Linea) :=
  porGrados (seleccion S β δ E N t i j) (cuentaArista S β δ E N t i j)

theorem leePerfil (t : Bool × Bool) (i j : Linea) :
    dos (tabla S β δ E N t i j) =
      abierta S β δ (punta t.1) (punta t.2) E N i j := by
  rw [tabla,polinomio,abierta]
  simp only [seleccion,sum_filter,cuentaArista]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨ha,hb⟩ := campos S β δ E N i j x
  rw [ha,hb]
  obtain ⟨v,w⟩ := t
  by_cases h : (leeArista S E β δ N i j x).usaCampo 0 = v <;>
    by_cases k : (leeArista S E β δ N i j x).usaCampo (longitud (leeArista S E β δ N i j x)) = w <;>
    simp [mon,cuenta,punta,h,k]

def numerador (t : Bool × Bool) (i j : S) : Dos :=
  (matriz S (tramo β (punta t.1)) * matriz S (sitio δ) *
      (1-giro S β δ).adjugate * matriz S (tramo β (punta t.2))) i j +
    (1-giro S β δ).det * directa (punta t.1) (punta t.2) E i j

theorem conExtremos (G : ℕ) (t : Bool × Bool) (i j : S) :
    Cerca (N+1) G ((1-giro S β δ).det * dos (tabla S β δ E N t i j))
      (numerador S β δ E t i j) := by
  have h := (productoAbierto S β δ (punta t.1) (punta t.2) E N G i j).mas
    (Cerca.refl ((1-giro S β δ).det * directa (punta t.1) (punta t.2) E i j))
  rw [mul_sub,sub_add_cancel] at h
  rw [leePerfil]
  exact h

end Paquetes

section Varias
variable {ι : Type} [Fintype ι]

def sumaGrados (P : ι → Paquete) (d : ∀ i, (P i).indice → ℕ × ℕ)
    (x : (prodPaq P).indice) : ℕ × ℕ :=
  (∑ i, (d i (x i)).1, ∑ i, (d i (x i)).2)

theorem porPaquetes (P : ι → Paquete) (d : ∀ i, (P i).indice → ℕ × ℕ) :
    dos (porGrados (prodPaq P) (sumaGrados P d)) =
      ∏ i, dos (porGrados (P i) (d i)) := by
  simp_rw [polinomio]
  rw [prod_univ_sum (fun i => (P i).claves)
    (fun i x => fija ((P i).peso x) * letra (d i x).1 (d i x).2)]
  refine sum_congr rfl fun x _ => ?_
  simp only [sumaGrados,prodPaq,letra,map_prod,prod_mul_distrib,prod_pow_eq_pow_sum]

theorem multiplica {N G : ℕ} (U V : ι → Dos) (h : ∀ i, Cerca N G (U i) (V i)) :
    Cerca N G (∏ i, U i) (∏ i, V i) := by
  suffices e : ∀ I : Finset ι, Cerca N G (∏ i ∈ I, U i) (∏ i ∈ I, V i) from e univ
  intro I
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact Cerca.refl _
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi]
    refine ((h i).por _).trans ?_
    rw [mul_comm (V i),mul_comm (V i)]
    exact ih.por _

variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ) (t : ι → Bool × Bool) (i j : ι → S)

def conjunto :=
  prodPaq fun k => seleccion S β δ E N (t k) (i k) (j k)

def cuentaConjunto : (conjunto S β δ E N t i j).indice → ℕ × ℕ :=
  sumaGrados (fun k => seleccion S β δ E N (t k) (i k) (j k))
    (fun k => cuentaArista S β δ E N (t k) (i k) (j k))

/-- Producto del paquete de aperturas con todos sus índices intermedios.
El exponente cuenta enlaces comprimidos, no campos elementales. -/
theorem muchas (G : ℕ) :
    Cerca (N+1) G
      ((1-giro S β δ).det ^ Fintype.card ι *
        dos (porGrados (conjunto S β δ E N t i j) (cuentaConjunto S β δ E N t i j)))
      (∏ k, numerador S β δ E (t k) (i k) (j k)) := by
  have h := multiplica _ _ (fun k => conExtremos S β δ E N G (t k) (i k) (j k))
  rw [prod_mul_distrib,prod_const,card_univ] at h
  unfold conjunto cuentaConjunto
  rw [porPaquetes]
  exact h

end Varias
end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasCoste
open ReinasExtraccion hiding prolonga lee
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2500

variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ) {D : Diagrama} (z : Ficha D) (i j : ↥(enlaces D) → S)

def perfiles (v : ↥(enlaces D)) := perfil (z.cadena v)

def inserciones := ∑ k, (z.orden k + 1)

def sustituye (x : (conjunto S β δ E N (perfiles z) i j).indice) : Ficha D :=
  ⟨z.orden,fun v => if hv : v ∈ enlaces D then
      leeArista S E β δ N (i ⟨v,hv⟩) (j ⟨v,hv⟩) (x ⟨v,hv⟩)
    else z.cadena v⟩

theorem miembro {κ : Type} [Fintype κ] (P : κ → Paquete) (x : (prodPaq P).indice)
    (hx : x ∈ (prodPaq P).claves) (k : κ) : x k ∈ (P k).claves :=
  Fintype.mem_piFinset.mp hx k

theorem respeta (hv : D.Valido)
    {x : (conjunto S β δ E N (perfiles z) i j).indice}
    (hx : x ∈ (conjunto S β δ E N (perfiles z) i j).claves) :
    let y := sustituye S β δ E N z i j x
    libres y = libres z ∧ marcaIdentidad y = marcaIdentidad z := by
  refine correcciones hv _ _ fun v h => ?_
  simp only [sustituye,dif_pos h]
  have ht := miembro (fun k => seleccion S β δ E N (perfiles z k) (i k) (j k)) x hx ⟨v,h⟩
  exact (mem_filter.mp ht).2

theorem gradosReales (hv : D.Valido)
    {x : (conjunto S β δ E N (perfiles z) i j).indice}
    (hx : x ∈ (conjunto S β δ E N (perfiles z) i j).claves) :
    let y := sustituye S β δ E N z i j x
    let ab := cuentaConjunto S β δ E N (perfiles z) i j x
    gradoSitios y = inserciones z + ab.1 ∧
      gradoAuxiliar y + (libres z).card = ab.2 + (marcaIdentidad z).card := by
  let y := sustituye S β δ E N z i j x
  have hs : ∀ v : ↥(enlaces D), y.cadena v = leeArista S E β δ N (i v) (j v) (x v) := by
    intro v
    simp only [y,sustituye,dif_pos v.property]
  have h := (gradoSinTruncar y hv).1
  obtain ⟨ha,hb⟩ := respeta S β δ E N z i j hv hx
  rw [show libres y = libres z from ha,show marcaIdentidad y = marcaIdentidad z from hb] at h
  change gradoSitios y = _ ∧ gradoAuxiliar y + (libres z).card = _
  rw [h,gradoSitios,paresElementales]
  constructor
  · rw [← sum_attach (enlaces D) (fun v => longitud (y.cadena v) + (y.cadena v).sitios.sum),
      ← univ_eq_attach]
    apply congrArg (inserciones z + ·)
    refine sum_congr rfl fun v _ => ?_
    rw [hs v]
    rfl
  · rw [← sum_attach (enlaces D) (fun v => (tramos (y.cadena v)).card),← univ_eq_attach]
    apply congrArg (· + (marcaIdentidad z).card)
    refine sum_congr rfl fun v _ => ?_
    rw [hs v]
    rfl

def pesos :=
  porGrados (conjunto S β δ E N (perfiles z) i j) (fun x =>
    let y := sustituye S β δ E N z i j x
    (gradoSitios y, gradoAuxiliar y))

theorem desliza {a b f k l t : ℕ} (W : Dos) (ha : a = k + l) (hb : b + f = t + (marcaIdentidad z).card) :
    u^f * (W * letra a b) = letra k (marcaIdentidad z).card * (W * letra l t) := by
  rw [ha,letra,letra,letra,pow_add]
  have h : u^b * u^f = u^t * u^(marcaIdentidad z).card := by rw [← pow_add,hb,pow_add]
  linear_combination (W * (PowerSeries.X:Dos)^k * (PowerSeries.X:Dos)^l) * h

/-- La potencia de u se despeja por multiplicación. Así se conserva la
lectura de grado cero incluso si una marca de identidad fija un extremo. -/
theorem desplaza (hv : D.Valido) :
    u^(libres z).card * dos (pesos S β δ E N z i j) =
    letra (inserciones z) (marcaIdentidad z).card *
      dos (porGrados (conjunto S β δ E N (perfiles z) i j)
        (cuentaConjunto S β δ E N (perfiles z) i j)) := by
  rw [pesos,polinomio,polinomio,mul_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,hb⟩ := gradosReales S β δ E N z i j hv hx
  exact desliza z _ ha hb

/-- Los sitios y la corrección del grado se toman de una ficha válida.
Cada apertura se suma una vez con su multiplicidad, para todos los enlaces
simultáneamente. Las entradas i,j siguen el orden de los puertos. -/
theorem productoFicha (hv : D.Valido) (G : ℕ) :
    Cerca (N+1) G
      ((1-giro S β δ).det ^ D.k * (u^(libres z).card * dos (pesos S β δ E N z i j)))
      (letra (inserciones z) (marcaIdentidad z).card *
        ∏ v, numerador S β δ E (perfiles z v) (i v) (j v)) := by
  have h := (muchas S β δ E N (perfiles z) i j G).por
    (letra (inserciones z) (marcaIdentidad z).card)
  have hk : Fintype.card ↥(enlaces D) = D.k := Fintype.card_coe _
  rw [hk,mul_comm _ (letra _ _),mul_comm _ (letra _ _)] at h
  rw [desplaza S β δ E N z i j hv,mul_left_comm]
  exact h

end
end ReinasCierreDos.Productos

/-! Paso del determinante a las dos convoluciones originales.
La serie de las redes ordinarias se lee sin ciclos puros. -/
namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasUnion ReinasRamas ReinasRefina ReinasDiscos ReinasNexos
open ReinasMetas.Exterior ReinasOperador ReinasInserta
open ReinasEnlace.General (fondo sello)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem porSerie (A B : Dos) (a g : ℕ) :
    lee (A*B) a g = prodZ (lee A) (lee B) a g := leePor A B a g

theorem lectura (A B : Serie2) (a g : ℕ) :
    lee (dos A * dos B) a g = prodZ A B a g := by
  rw [porSerie, show lee (dos A) = A from funext fun i => funext fun j => leeDos A i j,
    show lee (dos B) = B from funext fun i => funext fun j => leeDos B i j]

/-- Producto de las trazas del motor con el determinante físico, sin
pérdida de grado auxiliar. La derivación marca una inserción. -/
theorem leyCiclos (a : ℕ) (ha : a < ordenInsercion J n) (g : ℕ) :
    prodZ (fun i j => 2 * (((i:ℂ)+1) * ((s:ℂ)^j * (Balance.motor Y).ciclos (i+1) j)))
      (lee (det Y)) a g = -(((a:ℂ)+1) * lee (det Y) (a+1) g) := by
  have h := ciclos Y g a ha g le_rfl
  have he : lee (2*dz (ciclo Y)) =
      fun (i j : ℕ) => 2 * (((i:ℂ)+1) * ((s:ℂ)^j * (Balance.motor Y).ciclos (i+1) j)) := by
    funext i j
    rw [two_mul,leeSuma,leeD,ciclo,leeDilata,leeDos,two_mul]
  rw [leeSuma,leeD,mul_comm (det Y),porSerie,he,leeCero,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

def fondoDos := det Y * dos (fondo Y)^2
def selloDos := det Y * dos (fondo Y) * dos (sello Y)

def Redes : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  Cerca N G (2*dos (vertices Y)*fondoDos Y) (dz (fondoDos Y)) ∧
    Cerca (N+1) G (dos (Identidad.conMarcaU Y)*fondoDos Y) (selloDos Y)

theorem formal : Identidad.Leyes Y ↔
    let N := ordenInsercion J n
    let G := gradoAux N J
    Cerca N G (dos (Identidad.libre Y)*dos (fondo Y)) (dz (dos (fondo Y))) ∧
    Cerca (N+1) G (dos (Identidad.conMarcaU Y)*dos (fondo Y)) (dos (sello Y)) := by
  simp only [Identidad.Leyes,Cerca,lectura,leeD,leeDos,Nat.lt_succ_iff]

theorem sinCiclos : Identidad.Leyes Y ↔ Redes Y := by
  have hf : lee (dos (fondo Y)) 0 0 = 1 := (leeDos _ _ _).trans (Identidad.unidad Y)
  rw [formal,Redes]
  refine and_congr ?_ (derecho hf (constante Y))
  rw [← separacion]
  exact izquierdo hf (constante Y) (ciclos Y _)

end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasCoste
open ReinasExtraccion hiding prolonga lee leeSuma
open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos
open ReinasMetas.Exterior ReinasInserta
open ReinasEnlace.General (fondo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2700

theorem sube (A : Dos) (a g f : ℕ) : lee (u^f * A) a (g+f) = lee A a g := by
  rw [u,← map_pow,lee,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul]
  rfl

theorem gradoFicha (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ) {D : Diagrama} (z : Ficha D) (i j : ↥(enlaces D) → S)
    (hv : D.Valido) (s a : ℕ) (ha : a ≤ N) (g : ℕ) :
    prodZ (lee ((dilata s (1-giro S β δ).det)^D.k))
      (fun k m => (s:ℂ)^m * pesos S β δ E N z i j k m) a g =
    (s:ℂ)^g * lee (letra (inserciones z) (marcaIdentidad z).card *
        ∏ v, numerador S β δ E (perfiles z v) (i v) (j v)) a (g+(libres z).card) := by
  have h := productoFicha S β δ E N z i j hv (g+(libres z).card) a
    (Nat.lt_succ_of_le ha) (g+(libres z).card) le_rfl
  rw [mul_left_comm,sube] at h
  rw [← h,← leeDilata,map_mul,map_pow,porSerie]
  have he (P : Serie2) : lee (dilata s (dos P)) = fun k m => (s:ℂ)^m * P k m := by
    funext k m
    rw [leeDilata,leeDos]
  rw [he]

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- La salida contiene los tres contadores que se pierden al comprimir
un camino sin guardar sus extremos. Los grados de sitio y de campo se
extraen sólo al final del producto. -/
theorem leyFicha {d : Diagrama} (hv : d.Valido) (z : Ficha d)
    (i j : ↥(enlaces d) → ↥(soporte n L))
    (a : ℕ) (ha : a ≤ ordenInsercion J n) (g : ℕ) :
    let S := soporte n L
    let β := tramosTorres (soporte n R) (soporte n C) s
    let δ := Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))
    let E := eTorres (soporte n R) (soporte n C) s
    prodZ (lee ((det Y)^d.k))
      (fun k m => (s:ℂ)^m * pesos S β δ E (ordenInsercion J n) z i j k m) a g =
    (s:ℂ)^g * lee (letra (inserciones z) (marcaIdentidad z).card *
        ∏ v, numerador S β δ E (perfiles z v) (i v) (j v)) a (g+(libres z).card) :=
  gradoFicha (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))) (eTorres (soporte n R) (soporte n C) s)
    (ordenInsercion J n) z i j hv s a ha g

theorem excepcion (hn : 2 ≤ ordenInsercion J n) :
    vertices Y 1 1 = 2*fondo Y 2 1 - 2*fondo Y 2 0*fondo Y 0 1 +
      (((2*r)^2:ℝ):ℂ) * Pares.cuadrado (catalogo n D) L R
        (ReinasFibras.Insercion.dx (viva L Y.x) 0) := by
  simp only [vertices,one_ne_zero,if_false,eq_self_iff_true,and_self,if_true]
  rw [ReinasEmpareja.Pareja.trazaFisica Y hn]
  ring

end
end ReinasCierreDos.Productos

namespace ReinasCierreDos.Productos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasCoste
open ReinasExtraccion hiding prolonga lee leeSuma
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2700

variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ) {D : Diagrama} (o : Fin D.q → ℕ) (i j : ↥(enlaces D) → S)

def molde (t : ↥(enlaces D) → Bool × Bool) : Ficha D :=
  ⟨o,fun v => if hv : v ∈ enlaces D then
    ⟨[0],fun k => if k = 0 then (t ⟨v,hv⟩).1 else (t ⟨v,hv⟩).2⟩ else elemental⟩

theorem perfilMolde (t : ↥(enlaces D) → Bool × Bool) : perfiles (molde o t) = t := by
  funext v
  simp [perfiles,molde,v.property,perfil,tramos,longitud]

def familia :=
  prodPaq fun v : ↥(enlaces D) => arista S E B H N (i v) (j v)

def completa (x : (familia S (B:=B) (H:=H) E N i j).indice) : Ficha D :=
  ⟨o,fun v => if hv : v ∈ enlaces D then
      leeArista S E β δ N (i ⟨v,hv⟩) (j ⟨v,hv⟩) (x ⟨v,hv⟩) else elemental⟩

def lecturaTotal := porGrados (familia S (B:=B) (H:=H) E N i j) (fun x =>
  let z := completa S β δ E N o i j x
  (gradoSitios z,gradoAuxiliar z))

theorem pertenece {κ : Type} [Fintype κ] (P : κ → Paquete) (x : (prodPaq P).indice) :
    x ∈ (prodPaq P).claves ↔ ∀ k, x k ∈ (P k).claves := Fintype.mem_piFinset

theorem claves (t : ↥(enlaces D) → Bool × Bool) :
    (conjunto S β δ E N t i j).claves =
    (familia S (B:=B) (H:=H) E N i j).claves.filter fun x =>
      (fun v => perfil (leeArista S E β δ N (i v) (j v) (x v))) = t := by
  apply Finset.ext
  intro x
  have hl := pertenece (fun v : ↥(enlaces D) => seleccion S β δ E N (t v) (i v) (j v)) x
  have hr := pertenece (fun v : ↥(enlaces D) => arista S E B H N (i v) (j v)) x
  constructor
  · intro hx
    have h := hl.mp hx
    exact mem_filter.mpr ⟨hr.mpr (fun v => (mem_filter.mp (h v)).1),
      funext fun v => (mem_filter.mp (h v)).2⟩
  · intro hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact hl.mpr fun v => mem_filter.mpr ⟨hr.mp hx v,congrFun he v⟩

theorem parte (t : ↥(enlaces D) → Bool × Bool) (a g : ℕ) :
    pesos S β δ E N (molde o t) i j a g =
    ∑ x ∈ (familia S (B:=B) (H:=H) E N i j).claves with
      (let y := completa S β δ E N o i j x; (gradoSitios y,gradoAuxiliar y)) = (a,g),
      if (fun v => perfil (leeArista S E β δ N (i v) (j v) (x v))) = t then
        (familia S (B:=B) (H:=H) E N i j).peso x else 0 := by
  have he (x : (conjunto S β δ E N (perfiles (molde o t)) i j).indice) :
      sustituye S β δ E N (molde o t) i j x = completa S β δ E N o i j x := by
    unfold sustituye completa molde
    congr 1
    funext v
    by_cases h : v ∈ enlaces D <;> simp [h]
  rw [pesos,porGrados,← sum_filter]
  simp only [he]
  rw [claves,filter_filter,filter_filter]
  refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
  rw [perfilMolde,and_comm]

theorem sumaPartes (a g : ℕ) :
    lecturaTotal S β δ E N o i j a g =
      ∑ t : ↥(enlaces D) → Bool × Bool, pesos S β δ E N (molde o t) i j a g := by
  simp_rw [parte]
  rw [sum_comm]
  simp [lecturaTotal,porGrados]

/-- Suma sobre todas las aperturas de los enlaces de campo de una red,
con los órdenes de sitio y los extremos de línea fijados. No se descarta
ninguna de las cuatro opciones de extremos de cada arista. -/
theorem productoEnlaces (hv : D.Valido) (s a : ℕ) (ha : a ≤ N) (g : ℕ) :
    prodZ (lee ((dilata s (1-giro S β δ).det)^D.k))
      (fun k m => (s:ℂ)^m * lecturaTotal S β δ E N o i j k m) a g =
    ∑ t : ↥(enlaces D) → Bool × Bool,
      (s:ℂ)^g * lee (letra (inserciones (molde o t)) (marcaIdentidad (molde o t)).card *
        ∏ v, numerador S β δ E (perfiles (molde o t) v) (i v) (j v))
        a (g+(libres (molde o t)).card) := by
  have h (t : ↥(enlaces D) → Bool × Bool) :=
    gradoFicha S β δ E N (molde o t) i j hv s a ha g
  simp_rw [← h]
  simp only [prodZ,estrella,sumaPartes,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end
end ReinasCierreDos.Productos
