import ReinasMomentos.DiscoFijo
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

open scoped ComplexConjugate

theorem sumaResolventeDisco (hn : 0 < n) (y v w : Indice n → ℝ) (a b : ℝ) :
    resolvente y (fun i => a * v i + b * w i) =
      fun i => a * resolvente y v i + b * resolvente y w i := by
  have hv := gramResolvente hn y v
  have hw := gramResolvente hn y w
  refine (existeFirme hn (fun i => Real.exp_pos (y i))).unique
    (gramResolvente hn y _) ⟨?_,?_⟩
  · exact (espacioNewton n).add_mem ((espacioNewton n).smul_mem a hv.1)
        ((espacioNewton n).smul_mem b hw.1)
  intro t ht
  calc
    _ = a * (∑ i, masas n i * Real.exp (y i) * resolvente y v i * t i)
          + b * (∑ i, masas n i * Real.exp (y i) * resolvente y w i * t i) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [hv.2 t ht, hw.2 t ht, mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring

theorem escalarProyC (hn : 0 < n) (y : Indice n → ℝ) (z : Indice n → ℂ) (a : ℂ) :
    proyC y (fun i => a * z i) = fun i => a * proyC y z i := by
  funext i
  apply Complex.ext
  · simp only [proyC,Complex.mul_re,sub_eq_add_neg,← neg_mul]
    rw [sumaResolventeDisco hn]
  · simp only [proyC,Complex.mul_im]
    rw [sumaResolventeDisco hn]

theorem sumaProyC (hn : 0 < n) (y : Indice n → ℝ) (z w : Indice n → ℂ) :
    proyC y (fun i => z i + w i) = fun i => proyC y z i + proyC y w i := by
  have h (v w : Indice n → ℝ) : resolvente y (fun i => v i + w i) =
      fun i => resolvente y v i + resolvente y w i := by
    simpa only [one_mul] using sumaResolventeDisco hn y v w 1 1
  funext i
  apply Complex.ext <;> simp only [proyC,Complex.add_re,Complex.add_im] <;> rw [h]

theorem linealC : LeyLinealC := by
  intro n hn y z w a b
  rw [sumaProyC hn y (fun i => a * z i) (fun i => b * w i),
    escalarProyC hn y z a,escalarProyC hn y w b]

theorem conjProyC (hn : 0 < n) (y : Indice n → ℝ) (z : Indice n → ℂ) :
    proyC y (fun i => conj (z i)) = fun i => conj (proyC y z i) := by
  have h (v : Indice n → ℝ) : resolvente y (fun i => -v i) =
      fun i => -resolvente y v i := by
    simpa only [neg_mul,one_mul,zero_mul,add_zero] using sumaResolventeDisco hn y v v (-1) 0
  funext i
  apply Complex.ext
  · simp only [proyC,Complex.conj_re]
  · simp only [proyC,Complex.conj_im]
    rw [h]

theorem sumaProyFinC (hn : 0 < n) (y : Indice n → ℝ)
    (w : Indice n → Indice n → ℂ) (s : Finset (Indice n)) (i : Indice n) :
    proyC y (fun t => ∑ j ∈ s, w j t) i = ∑ j ∈ s, proyC y (w j) i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact proyNula y hn i
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    rw [sumaProyC hn y (w j) (fun t => ∑ r ∈ s, w r t)]
    exact congrArg (fun x => proyC y (w j) i + x) ih

theorem matrizC : LeyMatrizC := by
  intro n hn y
  let X (j t : Indice n) := if j = t then (1:ℂ) else 0
  refine ⟨fun i j => proyC y (X j) i,?_⟩
  intro z i
  have he : (fun t => ∑ j, z j * X j t) = z := by
    funext t
    simp [X]
  have h := sumaProyFinC hn y (fun j t => z j * X j t) univ i
  rw [he] at h
  refine h.trans ?_
  refine sum_congr rfl fun j _ => ?_
  rw [escalarProyC hn y (X j) (z j),mul_comm]

end
end ReinasMomentos
