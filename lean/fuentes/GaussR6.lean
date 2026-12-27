import GaussR6D
import GaussR6I

/-! El funcional: absorción de los sitios cuadráticos e identidad local de los nudos, las dos
desde la integración por partes. -/
namespace FilasR6.Gau
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

theorem datoTorres {a : ℝ} {s : ℕ} (hs : (s:ℝ) * a^2 = 1) {RL CL : Finset Lin} (hD : Disjoint RL CL)
    (x y : Lin) : dato (ampT a RL CL) (pendT RL) x y = dTorres RL CL s x y := by
  have h0 : (s:ℝ) ≠ 0 := fun h => by rw [h,zero_mul] at hs; exact zero_ne_one hs
  have ha : a * a = 1/s := by
    rw [eq_div_iff h0,← hs]; ring
  have hc (z : Lin) (h : z ∈ CL) : z ∉ RL := Finset.disjoint_right.mp hD h
  have h3 (b : ℝ) : a * a * b = b / s := by rw [ha]; ring
  unfold dato dTorres filaT ampT pendT ReinasC2Radios.Wick.cruce
  by_cases x1 : x ∈ RL <;> by_cases x2 : x ∈ CL <;> by_cases y1 : y ∈ RL <;> by_cases y2 : y ∈ CL <;>
    first
      | exact absurd x1 (hc x x2)
      | exact absurd y1 (hc y y2)
      | (simp only [mem_union,x1,x2,y1,y2,if_true,if_false,true_or,or_true,or_self,h3,mul_zero,zero_mul]
         try field_simp
         try ring)

section Conteo
variable {L : Finset ℕ} {ν : ℕ → Lin} (hν : Set.InjOn ν L) {l : List ℕ} (hl : ∀ i ∈ l, i ∈ L)
include hν hl

theorem cuentaNodup {S : Finset Lin} (hS : S = L.image ν) :
    (∀ x ∈ S, ((l.map ν : List Lin) : Multiset Lin).count x ≤ 1) ↔ l.Nodup := by
  constructor
  · intro h
    refine List.Nodup.of_map ν (Multiset.coe_nodup.mp (Multiset.nodup_iff_count_le_one.mpr fun x => ?_))
    by_cases hx : x ∈ S
    · exact h x hx
    · rw [Multiset.count_eq_zero.mpr]
      · exact Nat.zero_le _
      · intro hm
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hm)
        exact hx (hS ▸ mem_image_of_mem ν (hl i hi))
  · intro h x _
    exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr
      (h.map_on fun i hi j hj e => hν (hl i hi) (hl j hj) e)) x

theorem cuentaEje {R : Finset ℕ} (hR : R ⊆ L) :
    ∑ x ∈ R.image ν, ((l.map ν : List Lin) : Multiset Lin).count x = (l.filter (· ∈ R)).length := by
  have e : ((l.filter (· ∈ R)).map ν) = (l.map ν).filter (· ∈ R.image ν) := by
    rw [List.filter_map]
    refine congrArg (List.map ν) (List.filter_congr fun i hi => ?_)
    refine decide_eq_decide.mpr ⟨fun h => mem_image_of_mem ν h,fun h => ?_⟩
    obtain ⟨j,hj,hij⟩ := mem_image.mp h
    exact hν (hR hj) (hl i hi) hij ▸ hj
  have h1 := Multiset.sum_count_eq_card (s:=R.image ν)
    (m:=((l.map ν : List Lin) : Multiset Lin).filter (· ∈ R.image ν))
    (fun a ha => (Multiset.mem_filter.mp ha).2)
  rw [← List.length_map (f:=ν) (as:=l.filter (· ∈ R)),e,← Multiset.coe_card,← Multiset.filter_coe,← h1]
  exact sum_congr rfl fun x hx => (Multiset.count_filter_of_pos hx).symm

omit hν in
theorem cuentaTodo {S : Finset Lin} (hS : S = L.image ν) :
    ∑ x ∈ S, ((l.map ν : List Lin) : Multiset Lin).count x = l.length := by
  rw [Multiset.sum_count_eq_card (fun a ha => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    exact hS ▸ mem_image_of_mem ν (hl i hi)),Multiset.coe_card,List.length_map]

end Conteo

theorem coefIgual {m n : ℕ} {f g : Tau} (h : tau^m ∣ f - g) (hn : n < m) :
    PowerSeries.coeff ℝ n f = PowerSeries.coeff ℝ n g := by
  have e := PowerSeries.X_pow_dvd_iff.mp h n hn
  rwa [map_sub,sub_eq_zero] at e

/-- Ley de los nudos. -/
theorem leyNudos (hp : LeyPaso) : LeyNudos := by
  intro s K M A U L R C x r ν H l hl hRC g B hB
  have hs1 : (1:ℝ) ≤ s := M.escala ▸ M.tam.1
  have hs0 : (0:ℝ) < s := zero_lt_one.trans_le hs1
  let a : ℝ := (Real.sqrt s)⁻¹
  have hs : (s:ℝ) * a^2 = 1 := by
    change (s:ℝ) * ((Real.sqrt s)⁻¹)^2 = 1
    rw [inv_pow,Real.sq_sqrt hs0.le,mul_inv_cancel₀ hs0.ne']
  have hsa : (s:ℝ)^g * a^(2*g) = 1 := by rw [pow_mul,← mul_pow,hs,one_pow]
  let S := A.S
  let RL := R.image ν
  let CL := C.image ν
  have hSf : S = L.image ν := H.soporte
  have hRS : RL ⊆ S := hSf ▸ image_subset_image H.fondo.filas
  have hCS : CL ⊆ S := hSf ▸ image_subset_image H.fondo.cols
  have hD : Disjoint RL CL := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
    obtain ⟨j,hj,e⟩ := mem_image.mp h2
    have := H.nombres (H.fondo.cols hj) (H.fondo.filas hi) e
    exact Finset.disjoint_left.mp H.fondo.separa hi (this ▸ hj)
  have nR : RL.card = s := by
    rw [card_image_of_injOn (H.nombres.mono (coe_subset.mpr H.fondo.filas)),H.fondo.nr]
  have nC : CL.card = s := by
    rw [card_image_of_injOn (H.nombres.mono (coe_subset.mpr H.fondo.cols)),H.fondo.nc]
  let d := dato (ampT a RL CL) (pendT RL)
  have hdS (z w : Lin) : d z w = d w z := by
    simp only [d,dato,ReinasC2Radios.Wick.cruce]; ring
  have hd (z w : Lin) : (if z ∈ A.S ∧ w ∈ A.S then totalPaq (A.E z w) else 0) = (d z w : ℂ) := by
    by_cases h : z ∈ A.S ∧ w ∈ A.S
    · rw [if_pos h]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hSf ▸ h.1 : z ∈ L.image ν)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (hSf ▸ h.2 : w ∈ L.image ν)
      rw [H.campo i hi j hj]
      exact congrArg Complex.ofReal (datoTorres hs hD _ _).symm
    · have h0 (z : Lin) (h : z ∉ A.S) : ampT a RL CL z = 0 :=
        if_neg fun hh => h (union_subset hRS hCS hh)
      rw [if_neg h]
      rcases not_and_or.mp h with h|h
      · simp only [d,dato,h0 _ h,zero_mul,Complex.ofReal_zero]
      · simp only [d,dato,h0 _ h,zero_mul,mul_zero,Complex.ofReal_zero]
  let k : Lin → ℕ := fun z => ((l.map ν : List Lin) : Multiset Lin).count z
  have hn : ∑ z ∈ S, k z = l.length := cuentaTodo hl hSf
  have kR : ∑ z ∈ RL, k z = (l.filter (· ∈ R)).length := cuentaEje H.nombres hl H.fondo.filas
  have kC : ∑ z ∈ CL, k z = (l.filter (· ∈ R)).length :=
    (cuentaEje H.nombres hl H.fondo.cols).trans hRC.symm
  have hN : (∀ z ∈ S, k z ≤ 1) ↔ l.Nodup := cuentaNodup H.nombres hl hSf
  have hT : lineasDe M.T = S := by ext i; exact H.lineas i
  have hBn : 2*g + ∑ z ∈ S, k z + 2 ≤ B := by rw [hn]; exact hB
  intro Y
  let E : MvPolynomial Pto DosL := ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * nudosM M B ^ n
  let G : MvPolynomial Pto Tau := exN cte tau S B * ∏ z ∈ S, yT tau z ^ k z
  have hY : MvPolynomial.C (tL^(∑ z ∈ S, k z)) * cambioP (E * Y) = lleva subeT 1 G := by
    have e1 : cambioP E = exN kL tL S B := by rw [cambioEx,hT]
    have e2 : MvPolynomial.C (tL^(∑ z ∈ S, k z)) * cambioP Y = ∏ z ∈ S, yT tL z ^ k z := by
      have := cambioLineas S (l.map ν) (fun z hz => by
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        exact hSf ▸ mem_image_of_mem ν (hl i hi))
      rw [List.length_map,List.map_map] at this
      rw [hn]
      exact this
    rw [map_mul,mul_left_comm,e1,e2,map_mul,subeEx,subeY]
  have hg (P : MvPolynomial Pto DosL) (Λ : MvPolynomial Pto DosL →ₗ[DosL] DosL) :
      ∑ n ∈ range (B+1), fac n * Λ (P * (nudosM M B ^ n * Y)) = Λ (P * (E * Y)) := by
    simp only [E]
    rw [sum_mul,mul_sum,map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← smul_eq_mul,← map_smul,MvPolynomial.smul_eq_C_mul]
    exact congrArg Λ (by ring)
  constructor
  · have h1 : (∑ n ∈ range (B+1), fac n * gauss (Q0 A) (nudosM M B ^ n * Y)) = gaussL (Q0 A) (E * Y) := by
      have := hg 1 (gaussL (Q0 A))
      simpa only [one_mul] using this
    rw [h1,leeCambio A d hd _ G _ hY g,
      coefIgual (sinMarcaT hp hdS (m:=2*g+∑ z ∈ S, k z+1) (by omega) S k) (Nat.lt_succ_self _)]
    by_cases h : l.Nodup
    · rw [if_pos h,if_pos (hN.mpr h),
        lecturaSin a RL CL hs hRS hCS hD nR nC k kR kC g hBn,ReinasComponentes.brutoW,← Complex.ofReal_natCast,
        ← Complex.ofReal_pow,← Complex.ofReal_mul,← mul_assoc,hsa,one_mul]
    · rw [if_neg h,if_neg (fun hh => h (hN.mp hh)),map_zero,Complex.ofReal_zero,mul_zero]
  · let c : Tau := cte (a^2/2) * tau
    let V : MvPolynomial Pto DosL := ∑ y ∈ lineasMarca M, (marcaEn M y).mono
    have h1 : (∑ n ∈ range (B+1), fac n * gauss (Q0 A) (V * (nudosM M B ^ n * Y))) =
        gaussL (Q0 A) (V * (E * Y)) := hg V (gaussL (Q0 A))
    have hV : cambioP V = lleva subeT 1 (MvPolynomial.C c * ∑ y ∈ RL ∪ CL, MvPolynomial.X (Modo.marca,y)) := by
      have he : lineasMarca M = RL ∪ CL := H.ejes.trans (image_union _ _)
      simp only [V]
      rw [he,map_sum,map_mul,llevaC,map_sum,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have h2 : (1/(2*M.T.s) : ℝ) = a^2/2 := by
        rw [M.escala,div_eq_div_iff (by positivity) two_ne_zero]
        linear_combination -2 * hs
      rw [equis,marcaEn,Vertice.mono,map_mul,cambioC,bajaNum,h2,List.map_singleton,List.prod_singleton,
        cambioX,show pesoPto (Modo.marca,y) = tL from rfl,map_mul subeT,subeTau,MvPolynomial.C_mul,mul_assoc]
      rfl
    have hVY : MvPolynomial.C (tL^(∑ z ∈ S, k z)) * cambioP (V * (E * Y)) =
        lleva subeT 1 (MvPolynomial.C c * (∑ y ∈ RL ∪ CL, MvPolynomial.X (Modo.marca,y)) * G) := by
      rw [map_mul,mul_left_comm,hY,hV,map_mul (lleva subeT 1) _ G]
    have h3 : tau^(2*g+∑ z ∈ S, k z+1) ∣ gaussL (qT cte tau d)
        (MvPolynomial.C c * (∑ y ∈ RL ∪ CL, MvPolynomial.X (Modo.marca,y)) * G) -
        if ∀ z ∈ S, k z ≤ 1 then gaussL (qT cte tau d) (exN cte tau S B * (MvPolynomial.C c *
          ∑ y ∈ RL ∪ CL, restoMarca tau (2*g+∑ z ∈ S, k z+1) S k y)) else 0 := by
      have e1 : gaussL (qT cte tau d) (MvPolynomial.C c *
          (∑ y ∈ RL ∪ CL, MvPolynomial.X (Modo.marca,y)) * G) =
          c * ∑ y ∈ RL ∪ CL, gaussL (qT cte tau d) (MvPolynomial.X (Modo.marca,y) * G) := by
        rw [mul_assoc,gaussC,sum_mul,map_sum]
      have e2 : (if ∀ z ∈ S, k z ≤ 1 then gaussL (qT cte tau d) (exN cte tau S B * (MvPolynomial.C c *
          ∑ y ∈ RL ∪ CL, restoMarca tau (2*g+∑ z ∈ S, k z+1) S k y)) else 0) =
          c * ∑ y ∈ RL ∪ CL, if ∀ z ∈ S, k z ≤ 1 then gaussL (qT cte tau d)
            (exN cte tau S B * restoMarca tau (2*g+∑ z ∈ S, k z+1) S k y) else 0 := by
        by_cases h : ∀ z ∈ S, k z ≤ 1
        · simp only [if_pos h]
          rw [mul_left_comm,gaussC,mul_sum,map_sum]
        · simp only [if_neg h,sum_const_zero,mul_zero]
      rw [e1,e2,← mul_sub,← sum_sub_distrib]
      exact Dvd.dvd.mul_left (Finset.dvd_sum fun y hy =>
        conMarcaT hp hdS (by omega) S k (union_subset hRS hCS hy)) _
    rw [h1,leeCambio A d hd _ _ _ hVY g,coefIgual h3 (Nat.lt_succ_self _)]
    by_cases h : l.Nodup
    · rw [if_pos h,if_pos (hN.mpr h),
        lecturaCon a RL CL hs hRS hCS hD nR nC k kR kC (hN.mpr h) g hBn,ReinasComponentes.diferenciaW,
        ReinasComponentes.brutoW,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,
        ← mul_assoc,hsa,one_mul,Complex.ofReal_sub]
    · rw [if_neg h,if_neg (fun hh => h (hN.mp hh)),map_zero,Complex.ofReal_zero,mul_zero]

/-- Las dos leyes del funcional desde la integración por partes. -/
theorem entrega : LeyPaso → LeyAbsorcion ∧ LeyNudos := fun h => ⟨leyAbsorcion h,leyNudos h⟩

end
end FilasR6.Gau

#print axioms FilasR6.Gau.leyAbsorcion
#print axioms FilasR6.Gau.leyNudos
#print axioms FilasR6.Gau.entrega
