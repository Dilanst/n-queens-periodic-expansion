import ReinasFormulas.Meta
import ReinasTercero.Cierre3

/-! # De las filas planas a las constantes de c₃ -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTaylor ReinasGanancia
open ReinasEstabilidad ReinasMalla ReinasExistencia ReinasAnaliticas ReinasPuente
open ReinasEnergia (estacionarios)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

/-! ## 1. Los lazos -/

theorem fz_planoCasi {u : ℕ → ℝ} (h : Casi u) : ∃ t, Plano u t := by
  obtain ⟨t,C,N,hC,h⟩ := h
  refine ⟨t,(fc_plano_iff _ _).mpr ?_⟩
  have h0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hp : 0 < n := (le_of_max_le_right hn)
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have := h n (le_of_max_le_left hn) hp
  rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast]
  calc (n:ℝ) * |u n - t| ≤ n * (C/(n:ℝ)^2) := mul_le_mul_of_nonneg_left this hx.le
    _ = C/n := by field_simp; ring

/-- Los lazos de cada coste tienen límite con error o(1/n). -/
theorem fz_lazos {j : ℕ} (hj : 1 ≤ j) : ∃ t, Plano (filaLazos j) t := fz_planoCasi (casiB hj)

/-! ## 2. Las filas del desarrollo -/

theorem fz_saltos : salto 1 = 0 ∧ salto 2 = 0 := by
  obtain ⟨h1,h2⟩ := ReinasC2Articulo.Segundo.fondoIff.mp ReinasC2Filas.fondo
  exact ⟨sub_eq_zero.mpr h1.symm,sub_eq_zero.mpr h2.symm⟩

/-- La fila completa: estacionaria, lazos y la diferencia de los dos fondos. -/
theorem fz_fila {j : ℕ} (hj : 1 ≤ j) (n : ℕ) (hn : 0 < n) : filaN j n = filaU j n + salto j := filaSuma j hj n hn

theorem fz_plano (h : LeyFilasPlanas) {j : ℕ} (hj : 1 ≤ j) : ∃ d τ, Plano (estacionarios Efis Lfis bfis j) d ∧
    Plano (filaLazos j) τ ∧ Plano (filaN j) (d+τ+salto j) := by
  obtain ⟨d,hd⟩ := h j hj
  obtain ⟨τ,hτ⟩ := fz_lazos hj
  refine ⟨d,τ,hd,hτ,fc_plano_congr (fun n hn => (fz_fila hj n hn).symm) ?_⟩
  exact fc_plano_add (fc_plano_add hd hτ) (fc_plano_const _)

/-- Los coeficientes de una fila plana: el primero es constante y el segundo, cero. -/
theorem fz_coeficientes {u : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {t : ℝ} {p : ℕ} (ha : Corte u a p) (h : Plano u t) :
    (∀ n, a 0 n = t) ∧ (1 ≤ p → ∀ n, a 1 n = 0) := by
  constructor
  · obtain ⟨P,hP,hp⟩ := ha.1 0 (Nat.zero_le _)
    have h1 : Tendsto (a 0) atTop (𝓝 t) := by
      obtain ⟨C,N,hC,hN⟩ := (truncacionCorte ha (Nat.zero_le _)).2
      have h2 := fc_plano_tendsto h
      have h3 : Tendsto (fun n => u n - a 0 n) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [eventually_ge_atTop (max N 1)] with n hn
        have := hN n (le_of_max_le_left hn) (le_of_max_le_right hn)
        simpa [sumaMalla] using this
      have h4 := h2.sub h3
      simpa only [sub_sub_cancel,sub_zero] using h4
    intro r
    have ht : Tendsto (fun k : ℕ => r + k*P) atTop atTop :=
      tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hP).trans (Nat.le_add_left _ _)) tendsto_id
    have hc : (fun k : ℕ => a 0 (r + k*P)) = fun _ => a 0 r := by
      funext k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,hp,ih]
    have h' := h1.comp ht
    change Tendsto (fun k : ℕ => a 0 (r + k*P)) atTop (𝓝 t) at h'
    rw [hc] at h'
    exact tendsto_nhds_unique tendsto_const_nhds h'
  · exact fun hp => (mallaOnce hp ha h).2.1

theorem fz_natInt {g : ℤ → ℝ} {t : ℝ} (hg : ∃ p : ℕ, 0 < p ∧ PeriodoZ g p) (h : ∀ n : ℕ, g n = t) :
    ∀ z, g z = t := by
  obtain ⟨p,hp,hq⟩ := hg
  exact fun z => congrFun (identidadZ g (fun _ => t) p 1 hp one_pos hq (fun _ => rfl) h) z

/-! ## 3. La fórmula -/

theorem fz_formula (h : LeyFilasPlanas) (hs : LeyFondoTres) : FormulaTercero := by
  intro P hP hN
  obtain ⟨d₀,τ₂,h1,l1,f1⟩ := fz_plano h (j := 1) le_rfl
  obtain ⟨d₁,τ₃,h2,l2,f2⟩ := fz_plano h (j := 2) (by decide)
  obtain ⟨d₂,τ₄,h3,l3,f3⟩ := fz_plano h (j := 3) (by decide)
  rw [fz_saltos.1,add_zero] at f1
  rw [fz_saltos.2,add_zero] at f2
  rw [show salto 3 = 0 from hs,add_zero] at f3
  obtain ⟨c,hc,hu⟩ := serieUnica
  obtain ⟨A,hA,_,hd⟩ := todoOrden.2.2.2
  have hz := (RevisionMallas.esSerieIff c).mp hc
  have diag := (hd c hz).1
  obtain ⟨a10,a11⟩ := fz_coeficientes (hA 1 le_rfl 2) f1
  obtain ⟨a20,a21⟩ := fz_coeficientes (hA 2 (by decide) 1) f2
  obtain ⟨a30,_⟩ := fz_coeficientes (hA 3 (by decide) 0) f3
  have hd1 (n : ℕ) : c 1 n = A 1 0 n := by
    rw [(diag 1 le_rfl).1 n]; simp [ReinasExistencia.Diagonal]
  have hd2 (n : ℕ) : c 2 n = A 1 1 n + A 2 0 n := by
    rw [(diag 2 (by decide)).1 n]; simp [ReinasExistencia.Diagonal,sum_range_succ]
  have hd3 (n : ℕ) : c 3 n = A 1 2 n + A 2 1 n + A 3 0 n := by
    rw [(diag 3 (by decide)).1 n]; simp [ReinasExistencia.Diagonal,sum_range_succ]
  -- la parte de paridad de c₃
  let g : ℤ → ℝ := fun z => c 3 z - (d₂+τ₄) - b3 P * chi z
  have hg : ∃ p : ℕ, 0 < p ∧ PeriodoZ g p := by
    obtain ⟨p,hp,hq⟩ := hc.2.1 3 (by decide)
    refine ⟨p*3,by positivity,fun z => ?_⟩
    have e1 : c 3 (z+(p*3:ℕ)) = c 3 z := by
      rw [show z+((p*3:ℕ):ℤ) = z+p+p+p by push_cast; ring,hq,hq,hq]
    have e2 : chi (z+(p*3:ℕ)) = chi z := by
      unfold chi
      congr 2
      push_cast
      exact propext (Int.dvd_add_left (Dvd.intro_left _ rfl))
    simp only [g,e1,e2]
  have g1 := paresDos (primeraFila leyEstacionariasPares leyDiagramasPares leyDoce hP hN)
    (corteResta (hA 1 le_rfl 2) (b3 P)) le_rfl
  have ga (n : ℕ) : g n = A 1 2 n - b3 P * chi n := by
    simp only [g]
    rw [hd3,a21 le_rfl,a30]
    ring
  have h2' (n : ℕ) : g (n+2) = g n := by
    have a := g1 n
    simp only [if_true] at a
    have b := ga (n+2)
    push_cast at a b
    rw [b,ga,a]
  have hf := soloParidad hg h2'
  refine ⟨d₀,d₁,d₂,τ₂,τ₃,τ₄,(g 0+g 1)/2,(g 0-g 1)/2,⟨h1,h2,h3⟩,⟨l1,l2,l3⟩,?_,fun c' hc' z => ?_⟩
  · obtain ⟨C,N,hC,hN'⟩ := (hA 1 le_rfl 2).2
    refine ⟨C,N,hC,fun n hn hp => ?_⟩
    have hx : (0:ℝ) < n := by exact_mod_cast hp
    have k := hN' n hn hp
    have e : (n:ℝ)^2 * (filaU 1 n - (d₀+τ₂)) - ((g 0+g 1)/2 + (g 0-g 1)/2 * (-1)^n + b3 P * chi n) =
        (n:ℝ)^2 * (filaN 1 n - sumaMalla (A 1) 2 n) := by
      have hfn := hf n
      rw [zpow_natCast] at hfn
      have s : sumaMalla (A 1) 2 n = (d₀+τ₂) + A 1 2 n/(n:ℝ)^2 := by
        simp [sumaMalla,sum_range_succ,a10,a11 (by decide)]
      rw [s,fz_fila le_rfl n hp,fz_saltos.1,add_zero,← hfn,ga]
      field_simp; ring
    rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2)]
    calc _ ≤ (n:ℝ)^2 * (C/(n:ℝ)^(2+1)) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = C/n := by field_simp; ring
  · rw [hu c' hc']
    refine ⟨fz_natInt (hc.2.1 1 le_rfl) (fun n => by rw [hd1,a10]) z,
      fz_natInt (hc.2.1 2 (by decide)) (fun n => by rw [hd2,a11 (by decide),a20,zero_add]) z,?_⟩
    have := hf z
    simp only [g] at this
    linarith

/-! ## 4. Las mismas constantes como límites -/

theorem fz_seis (n : ℕ) : ∑ i ∈ range 6, (-1:ℝ)^(n+i) = 0 ∧ ∑ i ∈ range 6, chi ((n+i:ℕ):ℤ) = 0 := by
  constructor
  · simp only [sum_range_succ,sum_range_zero,pow_add]; ring
  · have h : ∃ k r, r < 3 ∧ n = 3*k+r := ⟨n/3,n%3,Nat.mod_lt _ (by decide),by omega⟩
    obtain ⟨k,r,hr,rfl⟩ := h
    simp only [sum_range_succ,sum_range_zero,chi]
    interval_cases r
    all_goals
      have d (m : ℕ) : ((3:ℤ) ∣ ((m:ℕ):ℤ)) ↔ m % 3 = 0 := by omega
      simp only [d]
      norm_num [Nat.add_mod,Nat.mul_mod]

theorem fz_limites : FormulaLimites := by
  intro P hP hN c₁ B₀ B₂ h
  obtain ⟨C,N,hC,h⟩ := h
  let r : ℕ → ℝ := fun n => (n:ℝ)^2 * (filaU 1 n - c₁) - (B₀ + B₂ * (-1)^n + b3 P * chi n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    exact h n (le_of_max_le_left hn) (le_of_max_le_right hn)
  have hchi (z : ℤ) : |chi z| ≤ 1 := by unfold chi; split_ifs <;> norm_num [abs_le]
  let M := |B₀| + |B₂| + |b3 P| + 1
  have cota : ∀ᶠ n : ℕ in atTop, |(n:ℝ)^2 * (filaU 1 n - c₁)| ≤ M := by
    filter_upwards [hr.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
    replace hn : |r n| < 1 := by simpa [Real.dist_eq] using hn
    have e : (n:ℝ)^2 * (filaU 1 n - c₁) = r n + (B₀ + B₂ * (-1)^n + b3 P * chi n) := by simp only [r]; ring
    have h1 : |B₂ * (-1)^n| ≤ |B₂| := by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
    have h2 : |b3 P * chi n| ≤ |b3 P| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hchi _)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := (abs_add_le (B₀ + B₂ * (-1)^n) (b3 P * chi n)).trans (add_le_add (abs_add_le _ _) h2)
    simp only [M]; linarith
  have pot (k : ℕ) (hk : 1 ≤ k) : Tendsto (fun n : ℕ => M/(n:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  -- el valor en n + i, con el factor n²
  have paso (i : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^2 * (filaU 1 (n+i) - c₁) -
      (B₀ + B₂ * (-1)^(n+i) + b3 P * chi ((n+i:ℕ):ℤ))) atTop (𝓝 0) := by
    have h1 := hr.comp (tendsto_add_atTop_nat i)
    have h2 : Tendsto (fun n : ℕ => ((n:ℝ)^2 - ((n+i:ℕ):ℝ)^2) * (filaU 1 (n+i) - c₁)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (2*(i:ℝ)*M)/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [(tendsto_add_atTop_nat i).eventually cota,eventually_ge_atTop 1] with n hn hp
      have hx : (0:ℝ) < n := by exact_mod_cast hp
      have hy : (0:ℝ) < ((n+i:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n+i)
      have hM : 0 ≤ M := (abs_nonneg _).trans hn
      have e : ((n:ℝ)^2 - ((n+i:ℕ):ℝ)^2) * (filaU 1 (n+i) - c₁) =
          -((i:ℝ)*(2*n+i)/((n+i:ℕ):ℝ)^2) * (((n+i:ℕ):ℝ)^2 * (filaU 1 (n+i) - c₁)) := by
        field_simp; push_cast; ring
      rw [Real.norm_eq_abs,e,abs_mul,abs_neg,abs_of_nonneg (by positivity)]
      have k : (i:ℝ)*(2*n+i)/((n+i:ℕ):ℝ)^2 ≤ 2*i/n := by
        rw [div_le_div_iff₀ (by positivity) hx]
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (Nat.cast_nonneg i : (0:ℝ) ≤ i),
          mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hx.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (Nat.cast_nonneg i : (0:ℝ) ≤ i)) hx.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (Nat.cast_nonneg i : (0:ℝ) ≤ i))
            (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      calc _ ≤ (2*i/n) * M := mul_le_mul k hn (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply,r]; ring
  refine ⟨?_,?_,?_⟩
  · have h1 : Tendsto (fun n : ℕ => filaU 1 n - c₁) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (pot 2 (by decide))
      filter_upwards [cota,eventually_ge_atTop 1] with n hn hp
      have hx : (0:ℝ) < n := by exact_mod_cast hp
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2)] at hn
      rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
      linarith
    simpa using h1.add_const c₁
  · have h1 : Tendsto (fun n : ℕ => ∑ i ∈ range 6, ((n:ℝ)^2 * (filaU 1 (n+i) - c₁) -
        (B₀ + B₂ * (-1)^(n+i) + b3 P * chi ((n+i:ℕ):ℤ)))) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum (range 6) fun i _ => paso i
    have h2 := (h1.const_mul (1/6)).add_const B₀
    rw [mul_zero,zero_add] at h2
    refine h2.congr fun n => ?_
    obtain ⟨s1,s2⟩ := fz_seis n
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,s1,s2]
    simp
    ring
  · have h1 := (paso 0).sub (paso 3)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun n : ℕ => ((-1:ℝ)^n/2) * (((n:ℝ)^2 * (filaU 1 (n+0) - c₁) -
        (B₀ + B₂ * (-1)^(n+0) + b3 P * chi ((n+0:ℕ):ℤ))) - ((n:ℝ)^2 * (filaU 1 (n+3) - c₁) -
        (B₀ + B₂ * (-1)^(n+3) + b3 P * chi ((n+3:ℕ):ℤ))))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using h1.norm)
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_one,one_pow]; norm_num
    have h3 := h2.add_const B₂
    rw [zero_add] at h3
    refine h3.congr fun n => ?_
    have c3 : chi ((n+3:ℕ):ℤ) = chi n := by
      unfold chi
      congr 2
      push_cast
      exact propext (by omega)
    have q : ((-1:ℝ)^n)*((-1:ℝ)^n) = 1 := by rw [← mul_pow]; norm_num
    rw [c3,pow_add (-1:ℝ) n 3]
    simp only [Nat.add_zero]
    linear_combination (-B₂) * q

theorem reduccionFormula : ReduccionFormula := fun h hs => ⟨fz_formula h hs,fz_limites⟩

end
end ReinasTercero
#print axioms ReinasTercero.reduccionFormula
