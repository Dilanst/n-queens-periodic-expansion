import ReinasC2Respuesta.RedTres
import ReinasC2Respuesta.Compresion

/-! Contracción de la traza en los dos ejes y cancelación tras proyectar. -/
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

section Ejes

abbrev Ind (n : ℕ) (L : Finset ℕ) := ↥(soporte n L)

def eje (R C : Finset ℕ) (a : Bool) := if a then R else C

def U (n : ℕ) (L R C : Finset ℕ) : Matrix (Ind n L) Bool ℂ :=
  fun i a => if i.val ∈ soporte n (eje R C a) then 1 else 0

def nucleo (s : ℕ) : Matrix Bool Bool ℂ :=
  fun a b => if a = b then 3/(4*(s:ℂ)) else -(1/(4*(s:ℂ)))

def campo (n s : ℕ) (L R C : Finset ℕ) : Matrix (Ind n L) (Ind n L) ℂ :=
  fun i j => (dTorres (soporte n R) (soporte n C) s i j : ℂ)

def arista (n : ℕ) (L : Finset ℕ) (e : At) : Matrix (Ind n L) (Ind n L) ℂ :=
  fun i j => relacion n e i j

def giro : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1

def Puesto (R C : Finset ℕ) (e : At) (a : Bool) (i : Ind n L) : Prop :=
  i.val ∈ soporte n e ∧ i.val ∈ soporte n (eje R C a)

include Y in
theorem noCruce (i : Linea) (hr : i ∈ soporte n R) (hc : i ∈ soporte n C) : False := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
  exact disjoint_left.mp Y.H.separa hv ((pertenece n v C).mp hc)

include Y in
theorem rangoDos :
    campo n s L R C = U n L R C * nucleo s * (U n L R C).transpose := by
  have casos (i : Linea) :
      (i ∈ soporte n R ∧ i ∉ soporte n C) ∨
      (i ∉ soporte n R ∧ i ∈ soporte n C) ∨
      (i ∉ soporte n R ∧ i ∉ soporte n C) := by
    by_cases h : i ∈ soporte n R
    · exact Or.inl ⟨h,noCruce Y i h⟩
    by_cases k : i ∈ soporte n C
    · exact Or.inr (Or.inl ⟨h,k⟩)
    exact Or.inr (Or.inr ⟨h,k⟩)
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_bool]
  rcases casos i with ⟨hi,hi'⟩|⟨hi,hi'⟩|⟨hi,hi'⟩ <;>
    rcases casos j with ⟨hj,hj'⟩|⟨hj,hj'⟩|⟨hj,hj'⟩ <;>
      simp [campo,U,nucleo,eje,dTorres,filaT,hi,hi',hj,hj']

include Y in
theorem cuentaEje {e : At} (he : e ∈ activos n D L) (a : Bool) :
    (e ∩ eje R C a).card = Fuente.cuenta R e := by
  cases a
  · exact (Y.H.ejes e he).1.symm
  rfl

include Y in
theorem unicoPuesto {e : At} (he : e ∈ activos n D L) (ha : Fuente.cuenta R e = 1)
    (a : Bool) : ∃ i : Ind n L, ∀ j : Ind n L, Puesto R C e a j ↔ j = i := by
  obtain ⟨v,hv⟩ := card_eq_one.mp ((cuentaEje Y he a).trans ha)
  have hm : v ∈ e ∩ eje R C a := by rw [hv]; exact mem_singleton_self _
  have hs : eje R C a ⊆ L := by
    cases a
    · exact Y.H.cols
    exact Y.H.filas
  refine ⟨⟨nombre n v,(pertenece n v L).mpr (hs (mem_inter.mp hm).2)⟩,?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  rw [Subtype.ext_iff]
  change (nombre n u ∈ soporte n e ∧ nombre n u ∈ soporte n (eje R C a)) ↔
    nombre n u = nombre n v
  rw [ReinasMetas.Exterior.pertenece,ReinasMetas.Exterior.pertenece,
    ← mem_inter,hv,mem_singleton,(ReinasMetas.Exterior.inyectivo n).eq_iff]

include Y in
theorem vacioPuesto {e : At} (he : e ∈ activos n D L) (ha : Fuente.cuenta R e ≠ 1)
    (a : Bool) (i : Ind n L) : ¬ Puesto R C e a i := by
  rcases i with ⟨i,hi⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  rintro ⟨h₁,h₂⟩
  have hm : u ∈ e ∩ eje R C a := mem_inter.mpr
    ⟨(pertenece n u e).mp h₁,(pertenece n u _).mp h₂⟩
  have hp := card_pos.mpr (show (e ∩ eje R C a).Nonempty from ⟨u,hm⟩)
  rw [cuentaEje Y he] at hp
  have hq : Fuente.cuenta R e ≤ 1 := (Y.H.ejes e he).2
  omega

include Y in
theorem puestosDistintos {a b : Bool} {i : Ind n L} {e : At} (hi : Puesto R C e a i)
    (hj : Puesto R C e b i) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (noCruce Y i hj.2 hi.2).elim
  · exact (noCruce Y i hi.2 hj.2).elim
  rfl

theorem cruza (e : At) (a b : Bool) (i j : Ind n L) :
    U n L R C i a * arista n L e i j * U n L R C j b =
    if Puesto R C e a i ∧ Puesto R C e b j ∧ i ≠ j then 1 else 0 := by
  have hne : (i.val ≠ j.val) ↔ i ≠ j := by
    constructor
    · intro h he
      exact h (by rw [he])
    exact fun h he => h (Subtype.ext he)
  by_cases hi : i.val ∈ soporte n (eje R C a) <;>
    by_cases hj : j.val ∈ soporte n (eje R C b) <;>
      simp [U,arista,relacion,Puesto,hi,hj,hne,and_assoc,and_comm,and_left_comm]

include Y in
theorem alterna {e : At} (he : e ∈ activos n D L) :
    (U n L R C).transpose * arista n L e * U n L R C =
      if Fuente.cuenta R e = 1 then giro else 0 := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul,cruza]
  by_cases h : Fuente.cuenta R e = 1
  · obtain ⟨i,hi⟩ := unicoPuesto Y he h a
    obtain ⟨j,hj⟩ := unicoPuesto Y he h b
    have hij : i = j ↔ a = b := by
      constructor
      · intro h'
        exact puestosDistintos Y ((hi i).mpr rfl) ((hj i).mpr h')
      intro hab
      have hi' := (hi i).mpr rfl
      rw [hab] at hi'
      exact (hj i).mp hi'
    simp only [hi,hj,if_pos h]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · by_cases hab : a = b <;> simp [giro,Ne,hij,hab]
      intro k _ hk
      simp [hk]
    intro k _ hk
    simp [hk]
  simp [h,vacioPuesto Y he h]

end Ejes

section TrazaReducida

theorem ciclica {ι : Type} [Fintype ι] (A : Matrix ι Bool ℂ)
    (K : Matrix Bool Bool ℂ) (E F : Matrix ι ι ℂ) :
    Matrix.trace ((A * K * A.transpose * E) * (A * K * A.transpose * F)) =
    Matrix.trace ((K * (A.transpose * E * A)) * (K * (A.transpose * F * A))) := by
  let W := K * A.transpose * E * A * K * A.transpose * F
  calc
    _ = Matrix.trace (A * W) := by simp only [W,Matrix.mul_assoc]
    _ = Matrix.trace (W * A) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [W,Matrix.mul_assoc]

include Y in
theorem positivo : (s:ℂ) ≠ 0 := by
  have hs : 1 ≤ s := Y.hs
  exact_mod_cast (by omega : s ≠ 0)

theorem dosPorDos (hs : (s:ℂ) ≠ 0) :
    Matrix.trace ((nucleo s * giro) * (nucleo s * giro)) = 5/(4*(s:ℂ)^2) := by
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_bool,giro,nucleo]
  field_simp
  ring_nf
  rw [← mul_pow,mul_inv_cancel₀ hs,one_pow,one_mul]

include Y in
theorem huellaActiva {e z : At} (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    huella n s L R C e z =
      if Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1 then 5/(4*(s:ℂ)^2) else 0 := by
  have h : huella n s L R C e z =
      Matrix.trace ((campo n s L R C * arista n L e) * (campo n s L R C * arista n L z)) := by
    simp only [huella,pendiente,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,campo,arista]
  rw [h,rangoDos Y,ciclica,alterna Y he,alterna Y hz]
  by_cases ha : Fuente.cuenta R e = 1 <;> by_cases hb : Fuente.cuenta R z = 1 <;>
    simp [ha,hb,dosPorDos (positivo Y)]

include Y in
theorem aroActivo {e z : At} (he : e ∈ activos n D L) (hz : z ∈ activos n D L)
    {g : ℕ} (hg : 2 ≤ g) :
    (s:ℂ)^g * PowerSeries.coeff ℂ g (aro n s L R C e z) =
    if Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1 then
      (if g = 2 then (5/8:ℂ) else 0)
    else 0 := by
  rw [aroExplicito e z hg,huellaActiva Y he hz]
  by_cases h : g = 2
  · subst g
    by_cases h' : Fuente.cuenta R e = 1 ∧ Fuente.cuenta R z = 1
    · simp [h']
      have hs := positivo Y
      field_simp
      ring
    simp [h']
  simp [h]

theorem cancela (k i g : ℕ) (hg : 2 ≤ g) :
    proyecta Y k i (fun e z => (s:ℂ)^g * PowerSeries.coeff ℂ g (aro n s L R C e z)) = 0 := by
  rw [← Compresion.elimina Y k i (if g = 2 then 5/8 else 0)]
  unfold proyecta
  exact sum_congr rfl fun e he => sum_congr rfl fun z hz => by simp only [aroActivo Y he hz hg]

def planaU (g : ℕ) (e z : At) :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g * ∑ j ∈ range (1+1+3*g+1), parte Y (sumasFinitas j T).1.choose e z g

theorem sinAro (k i g : ℕ) (hg : 2 ≤ g) :
    proyecta Y k i (finU Y g) = proyecta Y k i (planaU Y g) := by
  have ht := cancela Y k i g hg
  unfold proyecta at ht
  simp only [proyecta,finU,planaU,mul_add,sum_add_distrib,ht,add_zero]

theorem proyeccionU (hn : 1 < ordenInsercion J n) (g : ℕ) (hg : 2 ≤ g) :
    Pares.red Y (redU Y 1 g) 0 1 g = proyecta Y 0 0 (planaU Y g) := by
  rw [paresU Y hn,show nucleoU Y g = finU Y g from
    funext fun e => funext fun z => nucleoReducidoU Y hn g e z,sinAro Y 0 0 g hg]

end TrazaReducida

end
end ReinasC2Respuesta.Red
