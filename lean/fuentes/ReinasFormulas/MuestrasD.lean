import ReinasFormulas.MuestrasC

/-! # Muestras, parte D: el lema central y la ganancia de una potencia

`mu_triple`: el margen de una tabla regular del tablero 3n en una línea hija, comparado con el de las casillas
centrales. `mu_gana`: si un vector de líneas casi no cambia al pasar de n a 3n, con error O(1/n²), y se acerca a
unas muestras con error O(1/n), se acerca con error O(1/n²). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

/-- Lema central. V regular: |margen₃ₙ(V₃ₙ)(ι l) − margenₙ(V₃ₙ∘ι)(l)| ≤ C/n², uniforme en la línea. -/
theorem mu_triple {V : ∀ n, Fin n → Fin n → ℝ} (hV : TablaRegular V) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n ≥ N, 0 < n → ∀ l : LinFis n, |ma_Mar (3*n) (V (3*n)) (mu_linea l).val -
      ma_Mar n (fun i j => V (3*n) (mu_hijo i) (mu_hijo j)) l.val| ≤ C/(n:ℝ)^2 := by
  obtain ⟨L,_,_,h⟩ := hV
  obtain ⟨C,M,N,hC,h⟩ := h 2
  let M₀ : ℤ := max M 0
  have hM0 : 0 ≤ M₀ := le_max_right _ _
  let Q : ℕ := (2*M₀+2).toNat
  let K : ℝ := 2*C + (6*(Q+1:ℕ):ℝ)*(4*C)
  have hK : 0 ≤ K := by positivity
  refine ⟨K,N+2,hK,fun n hn hp l => ?_⟩
  rw [mu_segunda]
  obtain ⟨⟨F,v⟩,hl⟩ := l
  change |(1/(3*(n:ℝ))) * ∑ t ∈ range n, mu_dos F (tablaZ V (3*n)) (mu_x F v t)| ≤ _
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  obtain ⟨m,hm⟩ : ∃ m, m + 2 = 3*n := ⟨3*n-2,by omega⟩
  have hmN : m ≥ N := by omega
  have hm0 : 0 < m := by omega
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
  let ok (t : ℕ) : Prop := ∀ b, 0 ≤ mu_x F v t b ∧ mu_x F v t b < m
  let S (W : Cara Bool) : Finset ℕ :=
    (range n).filter fun t => ok t ∧ |W.en m (mu_x F v t)| ≤ M₀ ∧ ¬ mu_sigue F W
  let A : Finset ℕ := (redCasilla L).muros.toFinset.biUnion S
  have hS (W : Cara Bool) (hW : W ∈ (redCasilla L).muros) : (S W).card ≤ Q+1 := by
    refine mu_pocos fun t ht t' ht' => ?_
    have a := (mem_filter.mp ht).2
    have a' := (mem_filter.mp ht').2
    have := ((mu_muros F hW hm (v := v) hM0).resolve_left a.2.2) t t' a.1 a'.1 a.2.1 a'.2.1
    simp only [Q]; omega
  have hA : A.card ≤ 6*(Q+1) := by
    refine (card_biUnion_le_card_mul _ _ (Q+1) fun W hW => hS W (List.mem_toFinset.mp hW)).trans ?_
    exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (le_of_eq rfl))
  have punto (t : ℕ) (ht : t ∈ range n) : |mu_dos F (tablaZ V (3*n)) (mu_x F v t)| ≤
      2*C/(n:ℝ)^2 + if t ∈ A then 4*C/n else 0 := by
    have p2 : 0 ≤ 2*C/(n:ℝ)^2 := by positivity
    by_cases o : ok t
    · obtain ⟨h0,h1,h2,_⟩ := h m hmN hm0 (mu_x F v t)
      have k := mu_punto F h1 h2 o
      rw [hm] at k
      by_cases ha : t ∈ A
      · rw [if_pos ha]
        have : 4*C/(m:ℝ) ≤ 4*C/n := div_le_div_of_nonneg_left (by positivity) hx hnm
        linarith [k.1]
      · rw [if_neg ha,add_zero]
        refine (k.2 fun W hW => ?_).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
        by_contra hc
        rw [not_or,not_lt] at hc
        exact ha (mem_biUnion.mpr ⟨W,List.mem_toFinset.mpr hW,
          mem_filter.mpr ⟨ht,o,hc.1.trans (le_max_left _ _),hc.2⟩⟩)
    · have z : mu_dos F (tablaZ V (3*n)) (mu_x F v t) = 0 := by
        obtain ⟨b,hb⟩ := not_forall.mp o
        have hb' : mu_x F v t b < 0 ∨ (m:ℤ) ≤ mu_x F v t b := by
          rw [not_and_or,not_le,not_lt] at hb; exact hb
        have hb3 : mu_x F v t b = 3 * ma_Casilla F v t b := rfl
        have e := mu_eCota F b
        unfold mu_dos
        rw [mu_fuera V ⟨b,by omega⟩,mu_fuera V ⟨b,by omega⟩,mu_fuera V ⟨b,by omega⟩]
        ring
      rw [z,abs_zero]
      split_ifs <;> positivity
  have suma : |∑ t ∈ range n, mu_dos F (tablaZ V (3*n)) (mu_x F v t)| ≤ K/n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum punto).trans ?_)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    have c1 : (((range n).filter fun t => t ∈ A).card:ℝ) ≤ (6*(Q+1:ℕ):ℝ) := by
      exact_mod_cast (card_le_card fun t ht => (mem_filter.mp ht).2).trans hA
    have c2 : (n:ℝ)*(2*C/(n:ℝ)^2) = 2*C/n := by field_simp; ring
    calc _ ≤ (n:ℝ)*(2*C/(n:ℝ)^2) + (6*(Q+1:ℕ):ℝ)*(4*C/n) := by gcongr
      _ = _ := by rw [c2]; simp only [K]; ring
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(3*(n:ℝ)))]
  calc _ ≤ 1/(3*(n:ℝ)) * (K/n) := mul_le_mul_of_nonneg_left suma (by positivity)
    _ = K/(n:ℝ)^2/3 := by ring
    _ ≤ K/(n:ℝ)^2 := div_le_self (by positivity) (by norm_num)

/-! ## 2. De O(1/n) a O(1/n²) -/

/-- Si u cambia O(1/n²) de una línea a su hija y sigue a υ con error O(1/n), sigue a υ con error O(1/n²). -/
theorem mu_gana {u : ∀ n, LinFis n → ℝ} {υ : Fam → ℝ → ℝ}
    (h3 : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l : LinFis n,
      |u (3*n) (mu_linea l) - u n l| ≤ C/(n:ℝ)^2)
    (h1 : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l : LinFis n,
      |u n l - υ l.val.1 (centroL l.val/n)| ≤ C/n) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l : LinFis n,
      |u n l - υ l.val.1 (centroL l.val/n)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨C,N,hC,h3⟩ := h3
  obtain ⟨D,N',hD,h1⟩ := h1
  refine ⟨9/8*C,max N N',by positivity,fun n hn hp l => ?_⟩
  have paso (k : ℕ) : ∀ n ≥ max N N', 0 < n → ∀ l : LinFis n,
      |u n l - υ l.val.1 (centroL l.val/n)| ≤ 9/8*C/(n:ℝ)^2 + D/n/3^k := by
    induction k with
    | zero =>
      intro n hn hp l
      have := h1 n (le_of_max_le_right hn) hp l
      have p2 : 0 ≤ 9/8*C/(n:ℝ)^2 := by positivity
      rw [pow_zero,div_one]; linarith
    | succ k ih =>
      intro n hn hp l
      have hx : (0:ℝ) < n := by exact_mod_cast hp
      have a := h3 n (le_of_max_le_left hn) hp l
      have b := ih (3*n) (by omega) (by omega) (mu_linea l)
      rw [mu_lineaCentro] at b
      change |u (3*n) (mu_linea l) - υ l.val.1 (centroL l.val/n)| ≤ _ at b
      rw [abs_sub_comm] at a
      refine (abs_sub_le _ (u (3*n) (mu_linea l)) _).trans ((add_le_add a b).trans (le_of_eq ?_))
      push_cast
      field_simp
      ring
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  refine ge_of_tendsto' (x := Filter.atTop) (f := fun k : ℕ => 9/8*C/(n:ℝ)^2 + D/n/3^k) ?_
    fun k => paso k n hn hp l
  have : Filter.Tendsto (fun k : ℕ => D/n/(3:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simpa using this.const_add (9/8*C/(n:ℝ)^2)

end
end ReinasTercero
#print axioms ReinasTercero.mu_triple
#print axioms ReinasTercero.mu_gana
