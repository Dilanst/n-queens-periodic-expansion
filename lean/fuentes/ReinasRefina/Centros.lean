import ReinasDoble
namespace ReinasRefina.Centros
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

variable {n p m : ℕ}

def divide (n p : ℕ) : Fin n × Fin p ≃ Fin (p*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n p))

def bloque (n p : ℕ) : PuntoV n × PuntoV p ≃ PuntoV (p*n) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (divide n p) (divide n p))

def indice (n i : ℕ) : ℕ :=
  if i%2=1 then i-1 else if i+1<n then i+1 else i

def vec (i : Fin n) : Fin n :=
  ⟨indice n i.val, by unfold indice; split_ifs <;> omega⟩

theorem dosVec (i : Fin n) : vec (vec i) = i := by
  apply Fin.ext
  change indice n (indice n i.val) = i.val
  unfold indice
  split_ifs <;> omega

def vuelta (n : ℕ) : Equiv.Perm (PuntoV n) :=
  Equiv.prodCongr (⟨vec,vec,dosVec,dosVec⟩ : Equiv.Perm (Fin n)) (Equiv.refl _)

def clase (x : PuntoV n) : ℕ := (x.1.val+x.2.val)%2

theorem nuevaClase {x : PuntoV n} (h : x.1.val+1<n) :
    clase (vuelta n x) ≠ clase x := by
  change (indice n x.1.val+x.2.val)%2 ≠ (x.1.val+x.2.val)%2
  unfold indice
  split_ifs <;> omega

theorem interior (_hp : 0<p) {x : PuntoV n} (h : x.1.val+1<n) (r : PuntoV p) :
    (bloque n p (x,r)).1.val+1 < p*n := by
  change r.1.val+p*x.1.val+1<p*n
  have a : p*(x.1.val+2) ≤ p*n := Nat.mul_le_mul_left p h
  rw [Nat.mul_add, Nat.mul_two] at a
  omega

theorem paso (i : Fin n) : |medio (vec i) - medio i| ≤ 1/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have e : (vec i).val ≤ i.val + 1 ∧ i.val ≤ (vec i).val+1 := by
    change indice n i.val ≤ i.val + 1 ∧ i.val ≤ indice n i.val+1
    unfold indice
    split_ifs <;> omega
  have a : ((vec i).val:ℝ) ≤ i.val + 1 := by exact_mod_cast e.1
  have b : (i.val:ℝ) ≤ (vec i).val+1 := by exact_mod_cast e.2
  rw [medio, medio, ← sub_div, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [abs_le]
  constructor <;> linarith

theorem centro (i : Fin n) (r : Fin p) :
    |medio (divide n p (i,r)) - medio i| ≤ 1/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p from Nat.zero_lt_of_lt r.isLt)
  have hp' : (0:ℝ) < p := by linarith
  have hr : (r.val:ℝ) < p := by exact_mod_cast r.isLt
  have hv : (divide n p (i,r)).val = r.val + p*i.val := rfl
  rw [medio, medio, hv, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, abs_le]
  rw [show ((r.val:ℝ)+p*i.val+1/2)/(p*(n:ℝ))-((i.val:ℝ)+1/2)/n =
      ((r.val:ℝ)+1/2-p/2)/(p*(n:ℝ)) by field_simp; ring,
      show (1:ℝ)/n = (p:ℝ)/(p*(n:ℝ)) by field_simp, ← neg_div]
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    linarith [Nat.cast_nonneg (α:=ℝ) r.val]

def cerca (x : PuntoV n) (y : PuntoV m) : Prop :=
  clase x = clase y ∧ |medio y.1 - medio x.1| ≤ 3/(n:ℝ) ∧ |medio y.2 - medio x.2| ≤ 3/(n:ℝ)

theorem empareja (hp : 0<p) {x : PuntoV n} (hx : x.1.val+1<n) (r : PuntoV p) :
    let y := bloque n p (x,r)
    (cerca x y ∧ cerca (vuelta n x) (vuelta (p*n) y)) ∨
    (cerca x (vuelta (p*n) y) ∧ cerca (vuelta n x) y) := by
  let y := bloque n p (x,r)
  have c : |medio y.1 - medio x.1| ≤ 1/(n:ℝ) := centro _ r.1
  have e : |medio y.2 - medio x.2| ≤ 1/(n:ℝ) := centro _ r.2
  have f : 0 ≤ 1/(n:ℝ) := by positivity
  have b : |medio (vuelta (p*n) y).1 - medio y.1| ≤ 1/(n:ℝ) :=
    (paso y.1).trans (one_div_le_one_div_of_le
      (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast Nat.le_mul_of_pos_left n hp))
  have a : |medio (vuelta n x).1 - medio x.1| ≤ 1/(n:ℝ) := paso x.1
  have e' : |medio y.2 - medio x.2| ≤ 3/(n:ℝ) :=
    e.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have c' := abs_le.mp c
  have b' := abs_le.mp b
  have a' := abs_le.mp a
  have v : 3/(n:ℝ) = 3*(1/(n:ℝ)) := by ring
  have j : clase (vuelta (p*n) y) ≠ clase y := nuevaClase (interior hp hx r)
  have i := nuevaClase hx
  have lim {k : ℕ} (z : PuntoV k) : clase z < 2 := Nat.mod_lt _ (by decide)
  have lx := lim x
  have ly := lim y
  have li := lim (vuelta n x)
  have lj := lim (vuelta (p*n) y)
  change (cerca x y ∧ cerca (vuelta n x) (vuelta (p*n) y)) ∨ _
  by_cases d : clase x = clase y
  · left
    have d' : clase (vuelta n x) = clase (vuelta (p*n) y) := by omega
    refine ⟨⟨d,?_,e'⟩,⟨d',?_,e'⟩⟩
    · exact c.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · change |medio (vuelta (p*n) y).1 - medio (vuelta n x).1| ≤ _
      rw [abs_le, v]; constructor <;> linarith
  · right
    have d' : clase x = clase (vuelta (p*n) y) := by omega
    have d'' : clase (vuelta n x) = clase y := by omega
    refine ⟨⟨d',?_,e'⟩,⟨d'',?_,e'⟩⟩
    · change |medio (vuelta (p*n) y).1 - medio x.1| ≤ _
      rw [abs_le, v]; constructor <;> linarith
    · change |medio y.1 - medio (vuelta n x).1| ≤ _
      rw [abs_le, v]; constructor <;> linarith

end
end ReinasRefina.Centros

