import ReinasExistencia.EnunciadosFases
import ReinasExistencia.Compatibilidad

namespace ReinasExistencia
open ReinasAnaliticas Finset

theorem fase_entera : FaseEntera := by
  intro A b D m n
  unfold faseAfin
  rw [show A*(n+D*m)+b = (A*n+b) + A*(D*m) by ring, Int.add_mul_emod_self]

theorem fase_coordenadas : FaseCoordenadas := by
  intro ι s A b D m n t C x y
  have traslacion :
      A*(n+t*(D*m)) + (b + ∑ i ∈ s, C i * (x i + y i * (D*m))) =
      A*n + (b + ∑ i ∈ s, C i * x i) + (A*t + ∑ i ∈ s, C i * y i) * (D*m) := by
    simp only [mul_add, add_mul, sum_add_distrib, sum_mul, mul_assoc]
    ring
  unfold faseAfin
  rw [traslacion, Int.add_mul_emod_self]

theorem filtro_extremo : FiltroExtremo := by
  intro A b D m r n hD _hm
  have hd : (D:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hD)
  unfold EnClase faseAfin
  constructor
  · rintro ⟨k, hk⟩
    have h : A*n + b = (r + m*k)*D := by
      exact_mod_cast (div_eq_iff hd).mp hk
    apply Int.emod_eq_zero_of_dvd
    refine ⟨k, ?_⟩
    calc
      A*n + (b - D*r) = A*n + b - D*r := by ring
      _ = D*m*k := by rw [h]; ring
  · intro h
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    have he : A*n + b = (r + m*k)*D := by
      calc
        A*n + b = A*n + (b - D*r) + D*r := by ring
        _ = (r + m*k)*D := by rw [hk]; ring
    refine ⟨k, (div_eq_iff hd).mpr ?_⟩
    exact_mod_cast he

theorem periodo_lectura : PeriodoLectura := by
  intro A b D m cero leer hD hm n
  simp only [lecturaFase, Int.natCast_add, Int.toNat_of_nonneg (mul_pos hD hm).le,
    fase_entera A b D m n]

theorem lectura_ciclica : LecturaCiclica := by
  intro A b D m cero leer hD hm
  exact ⟨(D*m).toNat, Int.pos_iff_toNat_pos.mp (mul_pos hD hm),
    periodo_lectura A b D m cero leer hD hm⟩

theorem punto_ciclico : PuntoCiclico := by
  intro A b D m r w hD hm
  have eq : pesoPunto A b D m r w = lecturaFase A (b - D*r) D m w (fun _ => 0) := by
    funext n
    simp only [pesoPunto, lecturaFase, filtro_extremo A b D m r n hD hm]
  rw [eq]
  exact lectura_ciclica _ _ _ _ _ _ hD hm

/-- El corte hasta max j p es exacto. La truncación cubre el caso p < j
con la cota de una función periódica. -/
theorem arbol_monomio : ArbolMonomio := by
  intro f hf j p
  let g : ℕ → ℕ → ℝ := fun i => if i = j then f else fun _ => 0
  have ciclo (i : ℕ) : Ciclica (g i) := by
    by_cases hi : i = j
    · simpa only [g, if_pos hi] using hf
    · simp only [g, if_neg hi]
      exact ⟨1, Nat.zero_lt_one, fun _ => rfl⟩
  have exacto (n : ℕ) : sumaMalla g (max j p) n = f n / (n:ℝ)^j := by
    have hj : j ∈ range (max j p + 1) := mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
    unfold sumaMalla
    rw [sum_eq_single_of_mem j hj]
    · simp [g]
    · intro i _ hij
      simp [g, hij]
  have corte : Corte (fun n => f n / (n:ℝ)^j) g (max j p) := by
    refine ⟨fun i _ => ciclo i, 0, 0, le_rfl, ?_⟩
    intro n _ _
    simp [exacto]
  exact Arbol.paso g (truncacionCorte corte (le_max_right j p)).2
    (fun i _ => Arbol.hoja (ciclo i))

theorem arbol_lectura : ArbolLectura := by
  intro A b D m cero leer hD hm
  exact arbol_monomio (lectura_ciclica A b D m cero leer hD hm)

theorem arbol_punto : ArbolPunto := by
  intro A b D m r w hD hm p
  simpa only [pow_one] using arbol_monomio (punto_ciclico A b D m r w hD hm) 1 p

theorem arbol_par : ArbolPar := by
  intro p
  have par : Ciclica (fun n => if n % 2 = 0 then 1 else 0) := by
    refine ⟨2, by decide, ?_⟩
    intro n
    simp only [Nat.add_mod_right]
  simpa only [pow_one] using arbol_monomio par 1 p

end ReinasExistencia
