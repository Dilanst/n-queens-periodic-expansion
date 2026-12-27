import GaussR6B

/-! Entradas del motor en forma cerrada y ley de absorción. -/
namespace FilasR6.Gau
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

/-- Campo elemental de dos líneas, sin los extremos. -/
def campoE (i j : ReinasExtraccion.Linea) : Dos :=
  if i ∈ A.S ∧ j ∈ A.S then fija (totalPaq (A.E i j)) * u else 0

theorem elementalForma (t : Perfil) (i j : ReinasExtraccion.Linea) :
    FilasR6.elemental A t i j = if t = (true,true) then campoE A i j else 0 := by
  have hm (p q : Bool → Dos) : mon p q ReinasCorrespondencia.elemental = u * p true * q true := by
    rw [mon]
    congr 2
    simp [cuenta,letra,gCamino,longitud,ReinasCorrespondencia.elemental]
  unfold FilasR6.elemental campoE
  rw [directa,hm]
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;> simp [punta]

theorem extremoCampo (a : Modo) : extremo a true = 1 := by cases a <;> rfl

/-- La entrada elemental: identidad entre modos y campo con los dos signos. -/
theorem q0Forma (p q : Pto) : Q0 A p q = (if p.2 = q.2 then identidad p.1 q.1 else 0) +
    signoM p.1 * signoM q.1 * sube (campoE A p.2 q.2) := by
  unfold Q0 arista
  refine congrArg₂ (·+·) rfl (congrArg₂ (·*·) rfl ?_)
  rw [sum_eq_single (true,true)]
  · rw [extremoCampo,extremoCampo,elementalForma,if_pos rfl,one_mul,one_mul]
  · intro t _ h
    rw [elementalForma,if_neg h,map_zero,mul_zero]
  · exact fun h => absurd (mem_univ _) h

theorem campoSim (i j : ReinasExtraccion.Linea) : campoE A i j = campoE A j i := by
  unfold campoE
  by_cases h : i ∈ A.S ∧ j ∈ A.S
  · rw [if_pos h,if_pos h.symm,A.sim.1]
  · rw [if_neg h,if_neg (fun k => h k.symm)]

theorem q0Sim (p q : Pto) : Q0 A p q = Q0 A q p := by
  rw [q0Forma,q0Forma,campoSim A p.2,identidadSim p.1,mul_comm (signoM p.1)]
  congr 1
  by_cases h : p.2 = q.2
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h)]

variable (ht : Tramos A)
include ht

/-- Hacia un sitio, la entrada es el tramo con el precio de su extremo. -/
theorem q0Sitio (p : Pto) (hp : p.2 ∈ A.S) {k : ReinasExtraccion.Linea} (hk : k ∈ A.S) :
    Q0 A p (Modo.sitio,k) =
      signoM p.1 * ∑ b : Bool, extremo p.1 b * sube (tramo A.β (punta b) p.2 k) := by
  obtain ⟨m,i⟩ := p
  have hc : campoE A i k = fija (totalPaq (A.E i k)) * u := if_pos (And.intro hp hk)
  rw [q0Forma,Fintype.sum_bool,(ht i hp k hk).1,(ht i hp k hk).2,hc,map_neg]
  generalize sube (fija (totalPaq (A.E i k)) * u) = c
  by_cases h : i = k
  · simp only [h,if_true,map_one]
    cases m <;> simp only [identidad,signoM,extremo] <;> ring
  · simp only [h,if_false,map_zero]
    cases m <;> simp only [signoM,extremo] <;> ring

omit ht in
theorem q0Fuera (p : Pto) (hp : p.2 ∉ A.S) {k : ReinasExtraccion.Linea} (hk : k ∈ A.S) :
    Q0 A p (Modo.sitio,k) = 0 := by
  have hc : campoE A p.2 k = 0 := if_neg (fun h => hp h.1)
  have hi : (if p.2 = k then identidad p.1 .sitio else 0) = 0 := if_neg (fun h : p.2 = k => hp (h ▸ hk))
  rw [q0Forma,hc,hi,map_zero,mul_zero,add_zero]

theorem baseForma (i j : ReinasExtraccion.Linea) (hi : i ∈ A.S) (hj : j ∈ A.S) :
    base A.β i j = (if i = j then 1 else 0) - fija (totalPaq (A.E i j)) * u := by
  have e : base A.β i j = tramo A.β (punta false) i j + tramo A.β (punta true) i j := by
    unfold base tramo
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    cases A.β i j x <;> simp [punta]
  rw [e,(ht i hi j hj).1,(ht i hi j hj).2,sub_eq_add_neg]

theorem sitioSitio (i j : A.S) :
    Q0 A (Modo.sitio,i.1) (Modo.sitio,j.1) = sube (-matriz A.S (base A.β) i j) := by
  have hc : campoE A i.1 j.1 = fija (totalPaq (A.E i.1 j.1)) * u := if_pos (And.intro i.2 j.2)
  rw [q0Forma,hc]
  change _ = sube (-base A.β i.1 j.1)
  rw [baseForma A ht _ _ i.2 j.2,map_neg,map_sub]
  generalize sube (fija (totalPaq (A.E i.1 j.1)) * u) = c
  by_cases h : i.1 = j.1
  · simp only [h,if_true,map_one,identidad,signoM]; ring
  · simp only [h,if_false,map_zero,signoM]; ring

omit ht in
theorem caminosForma (t : Perfil) {i j : ReinasExtraccion.Linea} (h : i ∈ A.S ∧ j ∈ A.S) :
    caminos A t i j = FilasR6.elemental A t i j + ∑ a : A.S, ∑ k : A.S,
      tramo A.β (punta t.1) i a.1 * (matriz A.S (sitio A.δ) *
        ∑ l ∈ range A.N, giro A.S A.β A.δ ^ l) a k * tramo A.β (punta t.2) j k.1 := by
  set G := matriz A.S (sitio A.δ) * ∑ l ∈ range A.N, giro A.S A.β A.δ ^ l with hG
  rw [caminos,dif_pos h,matrizFinita,FilasR6.elemental,if_pos h]
  congr 1
  rw [Matrix.mul_assoc (matriz A.S (tramo A.β (punta t.1))),← hG,Matrix.mul_apply,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [A.sim.2.1 (punta t.2) j k.1]
  rfl

omit ht in
/-- Suma de los cuatro perfiles, puesta como producto de dos sumas de extremos. -/
theorem juntaExtremos {R ι : Type} [CommRing R] [Fintype ι] (a b : Bool → R) (x y : Bool → ι → R)
    (G : ι → ι → R) (c d : R) :
    c * d * ∑ t : Bool × Bool, a t.1 * b t.2 * ∑ i, ∑ k, x t.1 i * G i k * y t.2 k =
      ∑ i, ∑ k, (c * ∑ r, a r * x r i) * G i k * (d * ∑ r, b r * y r k) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

omit ht in
theorem sumaSube {ι : Type} (T : Finset ι) (f : ι → Dos) : sube (∑ i ∈ T, f i) = ∑ i ∈ T, sube (f i) :=
  map_sum sube f T

/-- Las dos entradas difieren en el vértice cuadrático vestido por la serie geométrica. -/
theorem qcForma (p q : Pto) : QC A p q = Q0 A p q + ∑ i : A.S, ∑ k : A.S,
    Q0 A p (Modo.sitio,i.1) * sube ((matriz A.S (sitio A.δ) *
      ∑ l ∈ range A.N, giro A.S A.β A.δ ^ l) i k) * Q0 A (Modo.sitio,k.1) q := by
  by_cases h : p.2 ∈ A.S ∧ q.2 ∈ A.S
  · have e := juntaExtremos (extremo p.1) (extremo q.1)
      (fun b (i : A.S) => sube (tramo A.β (punta b) p.2 i.1))
      (fun b (i : A.S) => sube (tramo A.β (punta b) q.2 i.1))
      (fun i k => sube ((matriz A.S (sitio A.δ) * ∑ l ∈ range A.N, giro A.S A.β A.δ ^ l) i k))
      (signoM p.1) (signoM q.1)
    have e' : (∑ i : A.S, ∑ k : A.S, Q0 A p (Modo.sitio,i.1) * sube ((matriz A.S (sitio A.δ) *
        ∑ l ∈ range A.N, giro A.S A.β A.δ ^ l) i k) * Q0 A (Modo.sitio,k.1) q) = _ :=
      (sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
        rw [q0Sim A (Modo.sitio,k.1) q,q0Sitio A ht p h.1 i.2,q0Sitio A ht q h.2 k.2]).trans e.symm
    rw [e']
    unfold QC Q0 arista
    rw [add_assoc,← mul_add,← sum_add_distrib]
    refine congrArg₂ (·+·) rfl (congrArg₂ (·*·) rfl ?_)
    refine sum_congr rfl fun t _ => ?_
    rw [caminosForma A t h,map_add,mul_add]
    refine congrArg₂ (·+·) rfl (congrArg₂ (·*·) rfl ?_)
    rw [sumaSube]
    refine sum_congr rfl fun i _ => ?_
    rw [sumaSube]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul,map_mul]
  · have h0 : (∑ i : A.S, ∑ k : A.S, Q0 A p (Modo.sitio,i.1) * sube ((matriz A.S (sitio A.δ) *
        ∑ l ∈ range A.N, giro A.S A.β A.δ ^ l) i k) * Q0 A (Modo.sitio,k.1) q) = 0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
      rcases not_and_or.mp h with h|h
      · rw [q0Fuera A p h i.2,zero_mul,zero_mul]
      · rw [q0Sim A _ q,q0Fuera A q h k.2,mul_zero]
    rw [h0,add_zero]
    unfold QC Q0 arista
    refine congrArg₂ (·+·) rfl (congrArg₂ (·*·) rfl ?_)
    refine sum_congr rfl fun t _ => ?_
    rw [caminos,dif_neg h,FilasR6.elemental,if_neg h]

end
end FilasR6.Gau
