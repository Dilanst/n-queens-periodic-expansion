import ReinasUnica.Abiertos

/-! Contracción de caminos abiertos. Las etiquetas de línea se suman
sobre todas las funciones de los puertos, con repeticiones. La ranura
de índice cero solo fija las dos condiciones de frontera. -/
namespace ReinasUnica
noncomputable section
open Finset ReinasMarca ReinasCorrespondencia ReinasExtraccion
open scoped Classical
set_option maxHeartbeats 650000

section
variable {ι : Type} [DecidableEq ι] {k : ℕ}

def condicion (D : Matrix ι ι ℂ) (a b : ι) (v : Fin (k+1)) (y x : ι) :=
  if v = 0 then if x = a then if y = b then (1:ℂ) else 0 else 0 else D y x

def pesoAbierto (P D : Matrix ι ι ℂ) (a b : ι) (C : Abierto k) (u : PuertoDoble k → ι) :=
  let c := cierra k C
  let r := inicio k
  ∏ v, P (u (boca c r v)) (u (C.val (boca c r v))) *
    condicion D a b (sucesor c r v) (u (C.val (boca c r v))) (u (opuesto (C.val (boca c r v))))

theorem primeraBoca (c : CicloPuro k) : boca c (inicio k) 0 = inicio k := by
  have he : (lectura c (inicio k)).1 0 = 0 := rfl
  have h := bocaLeida c (inicio k) 0
  rw [he] at h
  exact h

/-- Al abrir el ciclo salen exactamente k factores D. En particular
no se divide por dos cuando las dos etiquetas de frontera coinciden. -/
theorem pesoDosExtremos (P D : Matrix ι ι ℂ) (a b : ι) (C : Abierto k) (u : PuertoDoble k → ι) :
    let c := cierra k C
    let r := inicio k
    pesoAbierto P D a b C u =
    if u r = a ∧ u (terminal k) = b then
      (∏ v, P (u (boca c r v)) (u (C.val (boca c r v)))) *
        ∏ i : Fin k, D (u (opuesto (boca c r i.succ))) (u (boca c r i.succ))
    else 0 := by
  let c := cierra k C
  let r := inicio k
  dsimp only [pesoAbierto]
  rw [prod_mul_distrib]
  have hs :
      (∏ v, condicion D a b (sucesor c r v) (u (C.val (boca c r v)))
          (u (opuesto (C.val (boca c r v))))) =
        ∏ j, condicion D a b j (u (opuesto (boca c r j))) (u (boca c r j)) := by
    let σ : Equiv.Perm (Fin (k+1)) :=
      Equiv.ofBijective (sucesor c r)
        ⟨Finite.injective_iff_surjective.mpr (recorreSitios c r), recorreSitios c r⟩
    rw [← Equiv.prod_comp σ (fun j => condicion D a b j
      (u (opuesto (boca c r j))) (u (boca c r j)))]
    apply prod_congr rfl
    intro i _
    change _ = condicion D a b (sucesor c r i) (u (opuesto (boca c r (sucesor c r i))))
      (u (boca c r (sucesor c r i)))
    rw [avanzaBoca,dosOpuestos]
    rfl
  rw [hs, Fin.prod_univ_succ (fun j => condicion D a b j
    (u (opuesto (boca c r j))) (u (boca c r j)))]
  have h0 : boca c r 0 = inicio k := primeraBoca c
  have he : opuesto (inicio k) = terminal k := rfl
  rw [h0, he]
  by_cases ha : u (inicio k) = a <;> by_cases hb : u (terminal k) = b <;>
    simp [condicion,ha,hb,Fin.succ_ne_zero,c,r]

variable [Fintype ι]

def sumaDosBocas (P D : Matrix ι ι ℂ) (a b : ι) (c : CicloPuro k) : ℂ :=
  ∑ x : Fin (k+1) → ι, ∑ y : Fin (k+1) → ι,
    ∏ v, P (x v) (y v) *
      condicion D a b (sucesor c (inicio k) v) (y v) (x (sucesor c (inicio k) v))

theorem asignaPuertos (P D : Matrix ι ι ℂ) (a b : ι) (C : Abierto k) :
    (∑ u : PuertoDoble k → ι, pesoAbierto P D a b C u) = sumaDosBocas P D a b (cierra k C) := by
  let c := cierra k C
  let r := inicio k
  refine Eq.trans (b := ∑ z : (Fin (k+1) → ι) × (Fin (k+1) → ι),
    ∏ v, P (z.1 v) (z.2 v) *
      condicion D a b (sucesor c r v) (z.2 v) (z.1 (sucesor c r v))) ?_ ?_
  swap
  · unfold sumaDosBocas
    rw [Fintype.sum_prod_type]
  apply Fintype.sum_equiv (reparte c r)
  intro u
  dsimp only [pesoAbierto]
  apply prod_congr rfl
  intro v _
  change _ = P (u (boca c r v)) (u (c.val (boca c r v))) *
    condicion D a b (sucesor c r v) (u (c.val (boca c r v)))
      (u (boca c r (sucesor c r v)))
  rw [avanzaBoca c r]
  rfl

def pasoAbierto (P D : Matrix ι ι ℂ) (a b : ι) (j : Fin (k+1)) (x x' : ι) :=
  if j = 0 then if x' = a then P x b else 0 else (P*D) x x'

theorem sumaPar (P D : Matrix ι ι ℂ) (a b : ι) (j : Fin (k+1)) (x x' : ι) :
    (∑ y, P x y * condicion D a b j y x') = pasoAbierto P D a b j x x' := by
  by_cases hj : j = 0
  · by_cases hx : x' = a <;> simp [condicion, pasoAbierto, hx, hj]
  · simp only [condicion, pasoAbierto, if_neg hj, Matrix.mul_apply]

theorem agrupaEntradas (P D : Matrix ι ι ℂ) (a b : ι) (c : CicloPuro k) :
    sumaDosBocas P D a b c = ∑ x : Fin (k+1) → ι,
      ∏ v, pasoAbierto P D a b (sucesor c (inicio k) v) (x v) (x (sucesor c (inicio k) v)) := by
  unfold sumaDosBocas
  apply sum_congr rfl
  intro x _
  rw [← Fintype.prod_sum (fun v y => P (x v) y *
    condicion D a b (sucesor c (inicio k) v) y (x (sucesor c (inicio k) v)))]
  exact prod_congr rfl fun _ _ => sumaPar _ _ _ _ _ _ _

theorem sigueOrden (P D : Matrix ι ι ℂ) (a b : ι) (c : CicloPuro k) :
    sumaDosBocas P D a b c = ∑ x : Fin (k+1) → ι,
      ∏ i, pasoAbierto P D a b (i+1) (x i) (x (i+1)) := by
  rw [agrupaEntradas]
  let τ := (lectura c (inicio k)).1
  let e : Equiv.Perm (Fin (k+1) → ι) := Equiv.arrowCongr τ.symm (Equiv.refl ι)
  apply Fintype.sum_equiv e
  intro x
  rw [← Equiv.prod_comp τ (fun v => pasoAbierto P D a b
    (sucesor c (inicio k) v) (x v) (x (sucesor c (inicio k) v)))]
  apply prod_congr rfl
  intro i _
  rw [show sucesor c (inicio k) (τ i) = τ (i+1) from sucesorSale c (inicio k) i]
  have he : τ (i+1) = 0 ↔ i+1 = 0 := vuelveACero c _
  simp only [pasoAbierto, he]
  rfl

theorem recogeUltimo (P D : Matrix ι ι ℂ) (a b : ι) (x : Fin (k+1) → ι) :
    (∏ i, pasoAbierto P D a b (i+1) (x i) (x (i+1))) =
    if x 0 = a then cadenaInterior (P*D) P x b else 0 := by
  have hl : Fin.last k + 1 = (0 : Fin (k+1)) := by
    rw [← Fin.natCast_eq_last, ← Nat.cast_succ, Fin.natCast_self]
  have hs (i : Fin k) : i.castSucc + 1 = i.succ := by
    rw [← natFin i.castSucc, ← Nat.cast_succ]
    exact natFin i.succ
  rw [Fin.prod_univ_castSucc]
  by_cases hx : x 0 = a <;> simp [pasoAbierto, hl, hs, hx, cadenaInterior]

theorem pesoPorRecorrido (P D : Matrix ι ι ℂ) (a b : ι) (C : Abierto k) :
    (∑ u : PuertoDoble k → ι, pesoAbierto P D a b C u) = ((P*D)^k * P) a b := by
  rw [asignaPuertos, sigueOrden, separaPrimero, potenciaAbierta]
  simp_rw [recogeUltimo, Fin.cons_zero]
  rw [sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem factorAbierto (P D : Matrix ι ι ℂ) (k : ℕ) (a b : ι) :
    (∑ C : Abierto k, ∑ u : PuertoDoble k → ι, pesoAbierto P D a b C u) /
      (2^k * (k.factorial:ℂ)) = ((P*D)^k * P) a b := by
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hq : (2:ℂ)^k * (k.factorial:ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hf
  simp_rw [pesoPorRecorrido]
  rw [sum_const,card_univ,nsmul_eq_mul, cuentaAbiertos]
  push_cast
  exact mul_div_cancel_left₀ _ hq

end

theorem aristaPorEmparejamientos (S : Finset Linea) (E : MatPaq) {B H : MatPaq}
    (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) (i j : S) :
    valorArista S E β δ L z t i j = totalPaq (E i j) * t +
    ∑ l ∈ range L, (-1:ℂ)^l * ((∑ C : Abierto (l+1), ∑ u : PuertoDoble (l+1) → S,
        pesoAbierto (matrizDe S (valorB β t)) (matrizDe S (valorH δ z)) i j C u) /
      (2^(l+1) * ((l+1).factorial:ℂ))) := by
  have h := congrArg (fun M : Matrix S S ℂ => M i j) (matrizArista S E β δ L z t)
  dsimp only [Matrix.add_apply] at h
  rw [Matrix.sum_apply] at h
  rw [show valorArista S E β δ L z t i j =
      (matrizDe S (valorArista S E β δ L z t)) i j from rfl, h]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [Matrix.smul_apply,smul_eq_mul,
    factorAbierto (ι := ↥S) (matrizDe S (valorB β t)) (matrizDe S (valorH δ z)) (l+1) i j]

end
end ReinasUnica
