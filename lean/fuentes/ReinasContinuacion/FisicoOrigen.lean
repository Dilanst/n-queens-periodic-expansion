import ReinasContinuacion.FisicoMeta
import ReinasOperador.Raiz
import ReinasTrayecto.Soporte
import ReinasFila.Origen

/-!
# Origen físico y predictor canónico

* C2i. `origenFisico : LeyOrigenFisico`, sin hipótesis adicionales.
* F3c. `predictorCanonicoCond : LeyAccionPoisson → LeyPredictorCanonico` (U3 como hipótesis).

Las casillas del tablero de lazos se identifican con los átomos de cuatro líneas de la máscara;
así la suma de los cuadrados de las masas de Poisson es `casillasDos`.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## C2i. Coherencia del origen -/

/-- Casillas distintas dan átomos distintos. -/
theorem fo_cuatroIny {n : ℕ} : Function.Injective (fun p : Fin n × Fin n => cuatro p.1 p.2) := by
  intro p p' h
  obtain ⟨h1, h2⟩ := cuatroIgual h
  exact Prod.ext h1 h2

/-- Las casillas contenidas en L son los átomos de cuatro líneas de L. -/
theorem fo_imagenCasillas (n : ℕ) (L : Finset ℕ) :
    (univ.filter (fun p : Fin n × Fin n => cuatro p.1 p.2 ⊆ L)).image (fun p => cuatro p.1 p.2) =
      (atomos n L).filter (fun S => ∃ u v : Fin n, S = cuatro u v) := by
  ext S
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists, memAtomo]
  constructor
  · rintro ⟨i, j, hL, rfl⟩
    exact ⟨⟨hL, .inl ⟨i, j, rfl⟩⟩, i, j, rfl⟩
  · rintro ⟨⟨hL, _⟩, i, j, rfl⟩
    exact ⟨i, j, hL, rfl⟩

/-- Σ de los cuadrados de las masas de las casillas vivas = `casillasDos` de la máscara. -/
theorem fo_sumaCasillas (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if cuatro i j ⊆ L then pesoAtomos n L q (cuatro i j) else 0) ^ 2 =
      casillasDos (inc n L) q := by
  set g : Finset ℕ → ℝ := fun S => (pesoAtomos n L q S) ^ 2 with hg
  set A := (atomos n L).filter (fun S => ∃ u v : Fin n, S = cuatro u v) with hA
  have hL : ∑ i : Fin n, ∑ j : Fin n,
      (if cuatro i j ⊆ L then pesoAtomos n L q (cuatro i j) else 0) ^ 2 = ∑ S ∈ A, g S := by
    rw [hA, ← fo_imagenCasillas, sum_image (fun p _ p' _ h => fo_cuatroIny h), sum_filter,
      ← Fintype.sum_prod_type']
    refine sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp [hg]
  have hR : casillasDos (inc n L) q = ∑ S ∈ A, g S := by
    rw [hA, sum_filter,
      ← sum_coe_sort (atomos n L) (fun S => if ∃ u v : Fin n, S = cuatro u v then g S else 0),
      casillasDos, ← Equiv.sum_comp (atomos n L).equivFin]
    refine sum_congr rfl (fun x _ => ?_)
    have h4 := (soporte n L ((atomos n L).equivFin x)).2.2
    have hx : enumera (atomos n L) ((atomos n L).equivFin x) = x.val := by simp [enumera]
    rw [hx] at h4
    have hp : pesoAtomos n L q x.val = q ((atomos n L).equivFin x) := by
      simp [pesoAtomos, x.2]
    by_cases hc : (inc n L ((atomos n L).equivFin x)).card = 4
    · rw [if_pos hc, if_pos (h4.mp hc), hg]
      simp only [hp]
    · rw [if_neg hc, if_neg (fun h => hc (h4.mpr h))]
  rw [hL, hR]

/-- C2i. El origen del proceso físico es `inicial` con los datos de F3: el fondo da `baseTorres`,
el término de coste cero del tablero de la raíz es −(3/2)·M₂ y el del fondo es nulo. -/
theorem origenFisico : LeyOrigenFisico := by
  intro Λ m J n hn hI hC
  obtain ⟨hT, hT0⟩ := hI
  obtain ⟨e, he⟩ := hT n (raiz n) (masaPoisson n (raiz n))
  obtain ⟨e₀, he₀⟩ := hT0 n
  have hB : Λ.F 0 (Tfis Λ n) =
      -(3/2) * casillasDos (inc n (raiz n)) (puntoEscala n (raiz n) 0) := by
    have h1 := trasladoFila hC (Tfis Λ n) e 1
      (fun i j => masaFila (lado := Λ.lado) Λ.x (Tfis Λ n) e i j) (fun i j => (one_mul _).symm)
    rw [h1, ← fo_sumaCasillas]
    simp only [one_mul]
    congr 1
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    exact congrArg (· ^ 2) (he i j)
  have hB0 : Λ.F 0 (Λ.torres n) = 0 := by
    have h1 := trasladoFila hC (Λ.torres n) e₀ 0 (fun _ _ => 0)
      (fun i j => by rw [he₀ i j, zero_mul])
    rw [h1]; ring
  simp only [procesoFisico, potencialMascara, ReinasOperador.inicial, Pfis, detFis]
  rw [ReinasOperador.logFondo hn, sum_range_succ', hB, hB0,
    Fin.sum_univ_eq_sum_range (fun i => Λ.F (i + 1) (Λ.residual n (raiz n) (masaPoisson n (raiz n))) -
      Λ.F (i + 1) (Λ.torres n)) J]
  simp only [Tfis, baseTorres]
  ring

/-! ## F3c. Predictor canónico, condicionado a U3 -/

/-- En t = 0 la respuesta g es la familia, que es el punto de Poisson. -/
theorem fo_respuestaCero (n : ℕ) : respuestaEscala n 0 = puntoEscala n (raiz n) 0 := by
  funext a
  simp [respuestaEscala, familiaRaiz]

theorem fo_detCero (n : ℕ) : detEscala n 0 = detFis n := by
  simp only [detEscala, detFis, detPoisson, fo_respuestaCero]

/-- En t = 0 el término de tres líneas es −3q. -/
theorem fo_entropiaCero (n : ℕ) : entropiaEscala n 0 =
    ∑ a, (-(puntoEscala n (raiz n) 0 a) * Real.log (puntoEscala n (raiz n) 0 a) -
      (if (inc n (raiz n) a).card = 4 then 3 * puntoEscala n (raiz n) 0 a else 0)) := by
  unfold entropiaEscala
  refine sum_congr rfl (fun a _ => ?_)
  simp only [familiaRaiz, mul_zero, tresLineas, if_true]
  split_ifs <;> ring

/-- F3c. Con U3, `Pfis n = entropiaEscala n 0`; además `detEscala n 0 = detFis n` y los dos
Σ log D(0) se cancelan, de modo que `logPredictor` es ℓ_n. -/
theorem predictorCanonicoCond (h : LeyAccionPoisson) : LeyPredictorCanonico := by
  intro n hn hq
  have hP : Pfis n = entropiaEscala n 0 := by
    rw [Pfis, h hq, fo_entropiaCero]
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [predictorFis, ReinasEnergia.logPredictor, ReinasEnergia.logBase, Efis, Lfis, bfis,
    campoDe, campoJ, campoL, campoB, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    predictorCanonico]
  rw [hP, ← fo_detCero n]
  field_simp
  ring

end
end ReinasFila.Fisico
