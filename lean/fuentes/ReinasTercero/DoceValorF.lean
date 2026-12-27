import ReinasTercero.DoceValorE

/-! # La parte principal de las doce parejas, sexta parte: el peso corregido es chico en la esquina -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia
open ReinasEnergia (peso medio)
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}
variable {P : Perfil}

/-! ## 1. El producto de las cuatro masas en la línea de la esquina -/

theorem dv_enLinea (h : dv_Llena w a b) (hP : Fisico P) (hT : dv_Cerca T P) (M : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ n ≥ N₀, 0 < n → ∀ u v : ℕ, u ≤ M → v ≤ M → ∀ s : ℤ,
      3*s = n-1-u-v → 0 ≤ s → |(1/(n:ℝ)) * ∑ y ∈ range ((n:ℤ)-w*s).toNat,
        dv_peso T τ a b n ![(u:ℤ),(y:ℤ),s] - dv_J P w τ a b| ≤ C/n := by
  obtain ⟨B,q,hq,he⟩ := dv_envuelve hP τ
  obtain ⟨A,N₀,hA,hT⟩ := hT
  have hB : 0 ≤ B := zero_le_one.trans hq.uno
  have hw : 1 ≤ w ∧ w ≤ 2 := by rcases h.ancho with e | e <;> omega
  have w1 : (1:ℝ) ≤ w := by exact_mod_cast hw.1
  have w2 : (w:ℝ) ≤ 2 := by exact_mod_cast hw.2
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  let Φ : ℝ → ℝ := fun t => ∏ k, q ((a k:ℝ)/3) (t+(b k:ℝ)/3)
  have hΦl (t t' : ℝ) : |Φ t' - Φ t| ≤ 4*B^4*|t'-t| := by
    refine (dv_cuatro (fun k => hq.cota _ _) fun k => hq.cota _ _).trans ?_
    have k (k : Fin 4) : |q ((a k:ℝ)/3) (t'+(b k:ℝ)/3) - q ((a k:ℝ)/3) (t+(b k:ℝ)/3)| ≤ B*|t'-t| := by
      refine (hq.lip _ _ _ _).trans_eq ?_
      rw [sub_self,abs_zero,zero_add,add_sub_add_right_eq_sub]
    calc _ ≤ B^3 * ∑ _k : Fin 4, B*|t'-t| :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => k i) (by positivity)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring
  have hΦb (t : ℝ) : |Φ t| ≤ B^4 := dv_cuatroCota fun k => hq.cota _ _
  have hΦc : Continuous Φ := LipschitzWith.continuous (K := ⟨4*B^4,by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq,Real.dist_eq]; exact hΦl y x)
  have hJ : ∫ t in (0:ℝ)..(1-(w:ℝ)/3), Φ t = dv_J P w τ a b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    refine prod_congr rfl fun k _ => (he _ ⟨?_,?_⟩ _ ⟨?_,?_⟩).symm
    · have : (0:ℝ) ≤ a k := by exact_mod_cast h.a0 k
      positivity
    · have : (a k:ℝ) ≤ 3 := by exact_mod_cast h.a3 k
      linarith
    · have : (0:ℝ) ≤ b k := by exact_mod_cast h.b0 k
      have := ht.1
      positivity
    · have : (b k:ℝ) ≤ w := by exact_mod_cast h.bw k
      linarith [ht.2]
  let D : ℝ := (B+A)^3*(4*(A+B*(5*M+3)))
  have hD : 0 ≤ D := by positivity
  refine ⟨D+4*B^4+B^4*(2*M+1),N₀,by positivity,fun n hn hp u v hu hv s hs h0 => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hx1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8⟩ := dv_datos h hp hu hv hs h0
  let N : ℕ := ((n:ℤ)-w*s).toNat
  have hN : (N:ℤ) = n-w*s := by
    have : w*s ≤ 2*s := mul_le_mul_of_nonneg_right hw.2 h0
    exact Int.toNat_of_nonneg (by omega)
  -- cada término
  have key (y : ℕ) (hy : y ∈ range N) :
      |dv_peso T τ a b n ![(u:ℤ),(y:ℤ),s] - Φ (((y:ℝ)+1/2)/n)| ≤ D/n := by
    have hy' : (y:ℤ) < n-w*s := by rw [← hN]; exact_mod_cast mem_range.mp hy
    have z1 (k : Fin 4) : 0 ≤ (u:ℤ)+a k*s ∧ (u:ℤ)+a k*s < n := by
      have p1 := mul_nonneg (h.a0 k) h0
      have p2 := mul_le_mul_of_nonneg_right (h.a3 k) h0
      constructor <;> omega
    have z2 (k : Fin 4) : 0 ≤ (y:ℤ)+b k*s ∧ (y:ℤ)+b k*s < n := by
      have p1 := mul_nonneg (h.b0 k) h0
      have p2 := mul_le_mul_of_nonneg_right (h.bw k) h0
      constructor <;> omega
    have in1 (k : Fin 4) : (((u:ℝ)+a k*s+1/2)/n) ∈ Set.Icc (0:ℝ) 1 := by
      have r1 : (0:ℝ) ≤ (u:ℝ)+a k*s := by exact_mod_cast (z1 k).1
      have r2 : (u:ℝ)+a k*s+1 ≤ n := by exact_mod_cast (z1 k).2
      exact ⟨by positivity,by rw [div_le_one hx]; linarith⟩
    have in2 (k : Fin 4) : (((y:ℝ)+b k*s+1/2)/n) ∈ Set.Icc (0:ℝ) 1 := by
      have r1 : (0:ℝ) ≤ (y:ℝ)+b k*s := by exact_mod_cast (z2 k).1
      have r2 : (y:ℝ)+b k*s+1 ≤ n := by exact_mod_cast (z2 k).2
      exact ⟨by positivity,by rw [div_le_one hx]; linarith⟩
    have c (k : Fin 4) : |tablaZ T n (dv_ve τ (u+a k*s) (y+b k*s)) -
        q (((u:ℝ)+a k*s+1/2)/n) (((y:ℝ)+b k*s+1/2)/n)| ≤ A/(n:ℝ)^2 := by
      have := dv_cercaZ (T := T) (P := P) (τ := τ) (hT n hn hp) (z1 k) (z2 k)
      push_cast at this
      rwa [he _ (in1 k) _ (in2 k)] at this
    have An : A/(n:ℝ)^2 ≤ A/n := by
      refine div_le_div_of_nonneg_left hA hx ?_
      nlinarith
    have A1 : A/(n:ℝ) ≤ A := div_le_self hA hx1
    have e : dv_peso T τ a b n ![(u:ℤ),(y:ℤ),s] = ∏ k, tablaZ T n (dv_ve τ (u+a k*s) (y+b k*s)) := rfl
    rw [e]
    refine (dv_cuatro (B := B+A) (fun k => ?_) fun k => (hq.cota _ _).trans (by linarith)).trans ?_
    · have := abs_sub_abs_le_abs_sub (tablaZ T n (dv_ve τ (u+a k*s) (y+b k*s)))
        (q (((u:ℝ)+a k*s+1/2)/n) (((y:ℝ)+b k*s+1/2)/n))
      linarith [c k,hq.cota (((u:ℝ)+a k*s+1/2)/n) (((y:ℝ)+b k*s+1/2)/n)]
    have m (k : Fin 4) : |tablaZ T n (dv_ve τ (u+a k*s) (y+b k*s)) -
        q ((a k:ℝ)/3) (((y:ℝ)+1/2)/n+(b k:ℝ)/3)| ≤ (A+B*(5*M+3))/n := by
      have l := hq.lip ((a k:ℝ)/3) (((y:ℝ)+1/2)/n+(b k:ℝ)/3) (((u:ℝ)+a k*s+1/2)/n) (((y:ℝ)+b k*s+1/2)/n)
      have r : ((y:ℝ)+b k*s+1/2)/n - (((y:ℝ)+1/2)/n+(b k:ℝ)/3) = (b k:ℝ)*s/n - (b k:ℝ)/3 := by ring
      rw [r] at l
      have l2 : B*(|((u:ℝ)+a k*s+1/2)/n - (a k:ℝ)/3| + |(b k:ℝ)*s/n - (b k:ℝ)/3|) ≤ B*((5*M+3)/n) := by
        refine mul_le_mul_of_nonneg_left ((add_le_add (d7 k) (d8 k)).trans_eq ?_) hB
        rw [← add_div]; congr 1; ring
      calc _ ≤ |tablaZ T n (dv_ve τ (u+a k*s) (y+b k*s)) - q (((u:ℝ)+a k*s+1/2)/n) (((y:ℝ)+b k*s+1/2)/n)| +
            |q (((u:ℝ)+a k*s+1/2)/n) (((y:ℝ)+b k*s+1/2)/n) - q ((a k:ℝ)/3) (((y:ℝ)+1/2)/n+(b k:ℝ)/3)| :=
              abs_sub_le _ _ _
        _ ≤ A/n + B*((5*M+3)/n) := add_le_add ((c k).trans An) (l.trans l2)
        _ = _ := by ring
    calc _ ≤ (B+A)^3 * ∑ _k : Fin 4, (A+B*(5*M+3))/n :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => m k) (by positivity)
      _ = D/n := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          simp only [D]; push_cast; ring
  have e1 : |(1/(n:ℝ)) * ∑ y ∈ range N, dv_peso T τ a b n ![(u:ℤ),(y:ℤ),s] -
      (1/(n:ℝ)) * ∑ y ∈ range N, Φ (((y:ℝ)+1/2)/n)| ≤ D/n := by
    rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (one_div_pos.mpr hx)]
    calc _ ≤ 1/(n:ℝ) * ∑ _y ∈ range N, D/n := mul_le_mul_of_nonneg_left
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum key)) (by positivity)
      _ = 1/(n:ℝ) * (N*(D/n)) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ 1/(n:ℝ) * (n*(D/n)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact_mod_cast d1
      _ = D/n := by field_simp
  have e2 := dv_riemann (A := 4*B^4) (by positivity) hΦl hp d1
  have e3 : |(∫ t in (0:ℝ)..((N:ℝ)/n), Φ t) - ∫ t in (0:ℝ)..(1-(w:ℝ)/3), Φ t| ≤ B^4*(2*M+1)/n := by
    rw [intervalIntegral.integral_interval_sub_left (hΦc.intervalIntegrable _ _) (hΦc.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B^4) fun t _ => hΦb t).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (N:ℝ) = n-w*s := d2
    rw [this]; exact d3
  rw [← hJ]
  calc _ ≤ D/n + 4*B^4/n + B^4*(2*M+1)/n := by
        refine (abs_sub_le _ (∫ t in (0:ℝ)..((N:ℝ)/n), Φ t) _).trans (add_le_add ?_ e3)
        exact (abs_sub_le _ _ _).trans (add_le_add e1 e2)
    _ = _ := by ring

/-! ## 2. El cuadrado del paso en la misma línea -/

theorem dv_cuadLinea (h : dv_Llena w a b) (c : ℝ) {M n u v : ℕ} (hp : 0 < n) (hu : u ≤ M) (hv : v ≤ M) {s : ℤ}
    (hs : 3*s = n-1-u-v) (h0 : 0 ≤ s) :
    |(1/(n:ℝ)) * ∑ y ∈ range ((n:ℤ)-w*s).toNat, dv_cuad c n ![(u:ℤ),(y:ℤ),s] - c*(1-(w:ℝ)/3)| ≤
      |c| * (3*(2*M+1))/n := by
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hw : 1 ≤ w ∧ w ≤ 2 := by rcases h.ancho with e | e <;> omega
  have w1 : (1:ℝ) ≤ w := by exact_mod_cast hw.1
  have w2 : (w:ℝ) ≤ 2 := by exact_mod_cast hw.2
  obtain ⟨d1,d2,d3,d4,d5,d6,_,_⟩ := dv_datos h hp hu hv hs h0
  have e (y : ℕ) : dv_cuad c n ![(u:ℤ),(y:ℤ),s] = c*(3*(s:ℝ)/n)^2 := rfl
  simp only [e]
  rw [sum_const,card_range,nsmul_eq_mul,d2]
  generalize 3*(s:ℝ)/n = r at d4 d5 d6
  have q : 1/(n:ℝ)*(((n:ℝ)-w*s)*(c*r^2)) - c*(1-(w:ℝ)/3) =
      c*((((n:ℝ)-w*s)/n - (1-(w:ℝ)/3))*r^2 - (1-(w:ℝ)/3)*((1-r)*(1+r))) := by ring
  rw [q,abs_mul,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have r2 : r^2 ≤ 1 := pow_le_one₀ d4 d5
  have k1 : |(((n:ℝ)-w*s)/n - (1-(w:ℝ)/3))*r^2| ≤ (2*(M:ℝ)+1)/n := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_right (abs_nonneg _) r2).trans d3
  have k2 : |(1-(w:ℝ)/3)*((1-r)*(1+r))| ≤ 2*((2*(M:ℝ)+1)/n) := by
    have p1 : 0 ≤ (1-r)*(1+r) := mul_nonneg (by linarith) (by linarith)
    have p2 : (1-r)*(1+r) ≤ (1-r)*2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (by linarith) p1)]
    calc _ ≤ 1*((1-r)*(1+r)) := mul_le_mul_of_nonneg_right (by linarith) p1
      _ ≤ _ := by linarith
  calc _ ≤ (2*(M:ℝ)+1)/n + 2*((2*M+1)/n) := (abs_sub _ _).trans (add_le_add k1 k2)
    _ = _ := by ring

/-! ## 3. La esquina, como suma en la coordenada corta -/

theorem dv_bajaEn (n : ℕ) (x : Fin 3 → ℤ) : dv_baja.en n x = x 0 := by
  simp [dv_baja,Cara.en,ReinasMalla.afin,Fin.sum_univ_three]

theorem dv_altaEn (n : ℕ) (x : Fin 3 → ℤ) : dv_alta.en n x = n-1-x 0-3*x 2 := by
  simp only [dv_alta,Cara.en,ReinasMalla.afin,Fin.sum_univ_three]
  change -1*x 0+0*x 1+-3*x 2+1*(n:ℤ)+-1 = _
  ring

theorem dv_sumaEsquina (h : dv_Llena w a b) (hε : 0 ≤ ε) {n : ℕ} (g : (Fin 3 → ℤ) → ℝ) {u v : ℕ} {s : ℤ}
    (hs : 3*s = n-1-u-v) (h1 : ε ≤ s) :
    (∑ x ∈ cajaT (Fin 3) 1 n, if (dv_red w ε τ a b L).dentro n x ∧ dv_baja.en n x = u ∧ dv_alta.en n x = v then
      g x else 0) = ∑ y ∈ range ((n:ℤ)-w*s).toNat, g ![(u:ℤ),(y:ℤ),s] := by
  have eb := dv_bajaEn n
  have ea := dv_altaEn n
  rw [← sum_filter]
  refine sum_nbij' (fun x => (x 1).toNat) (fun y => ![(u:ℤ),(y:ℤ),s]) (fun x hx => ?_) (fun y hy => ?_)
    (fun x hx => ?_) (fun y _ => ?_) fun x hx => ?_
  · obtain ⟨_,hd,e1,e2⟩ := mem_filter.mp hx
    obtain ⟨_,⟨k1,k2⟩,_⟩ := (dv_dentro x).mp hd
    rw [eb] at e1
    rw [ea,e1] at e2
    have e3 : x 2 = s := by omega
    rw [e3] at k2
    refine mem_range.mpr ?_
    change (x 1).toNat < _
    omega
  · have hy : (y:ℤ) < n-w*s := by
      have := mem_range.mp hy
      omega
    have hd : (dv_red w ε τ a b L).dentro n ![(u:ℤ),(y:ℤ),s] := by
      refine (dv_dentro _).mpr ⟨⟨?_,?_⟩,⟨?_,?_⟩,h1⟩
      · exact Int.natCast_nonneg u
      · change (u:ℤ)+3*s < n; omega
      · exact Int.natCast_nonneg y
      · change (y:ℤ)+w*s < n; omega
    refine mem_filter.mpr ⟨enCajaT.mpr fun k => mem_Icc.mpr (abs_le.mp ?_),hd,?_,?_⟩
    · exact dv_caja h hε hd k
    · rw [eb]; rfl
    · rw [ea]; change (n:ℤ)-1-u-3*s = v; omega
  · obtain ⟨_,hd,e1,e2⟩ := mem_filter.mp hx
    obtain ⟨_,⟨k1,k2⟩,_⟩ := (dv_dentro x).mp hd
    rw [eb] at e1
    rw [ea,e1] at e2
    funext k
    fin_cases k
    · exact e1.symm
    · exact Int.toNat_of_nonneg k1
    · change s = x 2; omega
  · exact Int.toNat_natCast y
  · obtain ⟨_,hd,e1,e2⟩ := mem_filter.mp hx
    obtain ⟨_,⟨k1,k2⟩,_⟩ := (dv_dentro x).mp hd
    rw [eb] at e1
    rw [ea,e1] at e2
    congr 1
    funext k
    fin_cases k
    · exact e1
    · exact (Int.toNat_of_nonneg k1).symm
    · change x 2 = s; omega

/-- Con el c que iguala las integrales, la diferencia de los dos pesos es chica en la esquina. -/
theorem dv_esquinaChica (h : dv_Llena w a b) (hε : ε = 0 ∨ ε = 1) (hP : Fisico P) (hT : dv_Cerca T P) {c : ℝ}
    (hc : c*(1-(w:ℝ)/3) = dv_J P w τ a b) :
    EsquinaChica (dv_red w ε τ a b L) 1 (fun n x => dv_peso T τ a b n x - dv_cuad c n x) dv_baja dv_alta := by
  intro M
  obtain ⟨C,N₀,hC,hl⟩ := dv_enLinea (T := T) (τ := τ) h hP hT M
  refine ⟨C+|c| * (3*(2*M+1)),max N₀ (2*M+4),by positivity,fun n hn hp u v hu hv => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have n1 : N₀ ≤ n := le_of_max_le_left hn
  have n2 : 2*M+4 ≤ n := le_of_max_le_right hn
  have hε0 : 0 ≤ ε := by omega
  rw [Fintype.card_fin,show 3-2 = 1 from rfl,pow_one]
  by_cases hd : (3:ℤ) ∣ (n:ℤ)-1-u-v
  · obtain ⟨s,hs⟩ := hd
    have hs := hs.symm
    have h1 : 1 ≤ s := by omega
    rw [dv_sumaEsquina h hε0 _ hs (by omega),sum_sub_distrib,mul_sub]
    have k1 := hl n n1 hp u v hu hv s hs (by omega)
    have k2 := dv_cuadLinea h c hp hu hv hs (by omega : 0 ≤ s)
    rw [hc] at k2
    have k3 := abs_sub_le (1/(n:ℝ) * ∑ y ∈ range ((n:ℤ)-w*s).toNat, dv_peso T τ a b n ![(u:ℤ),(y:ℤ),s])
      (dv_J P w τ a b) (1/(n:ℝ) * ∑ y ∈ range ((n:ℤ)-w*s).toNat, dv_cuad c n ![(u:ℤ),(y:ℤ),s])
    rw [abs_sub_comm (dv_J P w τ a b)] at k3
    rw [add_div]
    linarith
  · rw [sum_eq_zero,mul_zero,abs_zero]
    · positivity
    · intro x _
      refine if_neg ?_
      rintro ⟨_,e1,e2⟩
      rw [dv_bajaEn] at e1
      rw [dv_altaEn,e1] at e2
      exact hd ⟨x 2,by omega⟩

end
end ReinasTercero
#print axioms ReinasTercero.dv_esquinaChica
