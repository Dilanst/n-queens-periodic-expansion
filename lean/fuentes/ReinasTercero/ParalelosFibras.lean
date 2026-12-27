import ReinasTercero.ParalelosLista

/-!
# Desplazamientos paralelos, 6: las esquinas chicas

La suma de la diferencia iterada en una fibra F = u, G = v es una suma alternada de sumas del peso en fibras de
la misma esquina, que son chicas. La unión de las fibras de varias esquinas se suma fibra a fibra: dos fibras
del mismo tablero son iguales, disjuntas o se cortan sólo donde hay tres formas independientes cerca.
-/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {R : Red V} {g : ℕ → (V → ℤ) → ℝ} {K : ℕ}

/-! ## 1. Soportes -/

theorem pa_soporte (hc : ∀ n x, 0 < n → R.dentro n x → EnCaja K n x) {n : ℕ} (hn : 0 < n) {x : V → ℤ}
    (h : pa_f R g n x ≠ 0) : x ∈ cajaT V K n := by
  have hd : R.dentro n x := by by_contra h'; exact h (pa_fFuera h')
  exact enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (hc n x hn hd v))

theorem pa_finF (hc : ∀ n x, 0 < n → R.dentro n x → EnCaja K n x) : pa_Fin (pa_f R g) := fun n hn =>
  (cajaT V K n).finite_toSet.subset fun _ hx => pa_soporte hc hn hx

/-- El soporte de la diferencia iterada también cabe en una caja. -/
theorem pa_soporteD (hc : ∀ n x, 0 < n → R.dentro n x → EnCaja K n x) (L : List (V → ℤ)) :
    ∃ K' : ℕ, ∀ n, 0 < n → ∀ x, pa_D L (pa_f R g) n x ≠ 0 → x ∈ cajaT V K' n := by
  obtain ⟨B,hB⟩ := pa_cotaPasos L
  refine ⟨K*(1+2*L.length)+L.length*B,fun n hn x h => ?_⟩
  by_contra hx
  refine h (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  have := pa_orbita L hB (pa_f R g) 0 n x fun i hi y hy => ?_
  · simpa using this
  · refine (abs_eq_zero.mpr ?_).le
    by_contra h0
    have h1 := enCajaT.mp (pa_soporte hc (by omega) h0)
    refine hx (enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp ?_))
    have h2 := abs_le.mpr (mem_Icc.mp (h1 v))
    have h3 := abs_sub_abs_le_abs_sub (x v) (y v)
    rw [abs_sub_comm] at h3
    have h4 : (i:ℤ) ≤ L.length := by exact_mod_cast hi
    have h5 : (1:ℤ) ≤ n := by exact_mod_cast hn
    have h6 : (i:ℤ)*B ≤ L.length*B*n := by
      calc (i:ℤ)*B ≤ L.length*B := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h5
    have h7 : (K:ℤ)*(2*i) ≤ K*(2*L.length)*n := by
      calc (K:ℤ)*(2*i) ≤ K*(2*L.length) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h5
    push_cast at h2 ⊢
    linarith [hy v]

/-! ## 2. La suma en una fibra -/

/-- Suma en la fibra F = u, G = v. -/
def pa_fib (F G : Cara V) (u v : ℤ) (φ : ℕ → (V → ℤ) → ℝ) (n : ℕ) : ℝ :=
  ∑ᶠ x, if F.en n x = u ∧ G.en n x = v then φ n x else 0

theorem pa_fibAvance (F G : Cara V) (u v : ℤ) {φ : ℕ → (V → ℤ) → ℝ} (h : pa_Fin φ) (s : V → ℤ) {n : ℕ}
    (hn : 0 < n) : pa_fib F G u v (avance s φ) n =
      pa_fib F G (u+F.sube s) (v+G.sube s) φ (n+2) - pa_fib F G u v φ n := by
  let ψ : (V → ℤ) → ℝ := fun y => if F.en (n+2) y = u+F.sube s ∧ G.en (n+2) y = v+G.sube s then φ (n+2) y else 0
  have hψ : (Function.support ψ).Finite := (h (n+2) (by omega)).subset fun y hy h0 => hy (by
    simp only [ψ]; rw [h0,ite_self])
  have e : pa_fib F G (u+F.sube s) (v+G.sube s) φ (n+2) = ∑ᶠ x, ψ (pa_mueve s x) :=
    (finsum_comp_equiv (pa_mueve s) (f := ψ)).symm
  rw [e]
  unfold pa_fib
  rw [← finsum_sub_distrib (hψ.preimage (pa_mueve s).injective.injOn)
    ((h n hn).subset fun y hy h0 => hy (by rw [h0,ite_self]))]
  refine finsum_congr fun x => ?_
  have hx : pa_mueve s x = fun v => x v + s v := rfl
  simp only [ψ,hx,pa_enPaso,add_left_inj,avance]
  split_ifs <;> simp

/-- En una esquina chica también es chica la suma de cualquier diferencia iterada, con valores acotados. -/
theorem pa_fibraD {F G : Cara V} (hF : F ∈ R.caras) (hG : G ∈ R.caras) (hl : Libres F G)
    (he : EsquinaChica R K g F G) (hc : ∀ n x, 0 < n → R.dentro n x → EnCaja K n x) (L : List (V → ℤ)) :
    ∀ M : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ u v : ℤ, |u| ≤ M → |v| ≤ M →
      |pa_fib F G u v (pa_D L (pa_f R g)) n| ≤ C*((n:ℝ)^Fintype.card V/(n:ℝ)^3) := by
  induction L with
  | nil =>
    intro M
    obtain ⟨C,N,hC,h⟩ := he M
    refine ⟨C,N,hC,fun n hn hp u v hu hv => ?_⟩
    have hx : (0:ℝ) < n := by exact_mod_cast hp
    have nada (h0 : ∀ x, R.dentro n x → ¬ (F.en n x = u ∧ G.en n x = v)) :
        |pa_fib F G u v (pa_D [] (pa_f R g)) n| ≤ C*((n:ℝ)^Fintype.card V/(n:ℝ)^3) := by
      have : pa_fib F G u v (pa_D [] (pa_f R g)) n = 0 := finsum_eq_zero_of_forall_eq_zero fun x => by
        by_cases hd : R.dentro n x
        · exact if_neg (h0 x hd)
        · show ite _ (pa_f R g n x) 0 = 0
          rw [pa_fFuera hd,ite_self]
      rw [this,abs_zero]; positivity
    rcases lt_or_le u 0 with h0 | h0
    · exact nada fun x hd hh => absurd (hd.1 F hF) (by rw [hh.1]; exact not_le.mpr h0)
    rcases lt_or_le v 0 with h1 | h1
    · exact nada fun x hd hh => absurd (hd.1 G hG) (by rw [hh.2]; exact not_le.mpr h1)
    lift u to ℕ using h0
    lift v to ℕ using h1
    have h2 := h n hn hp u v (by simpa using hu) (by simpa using hv)
    have e : pa_fib F G u v (pa_D [] (pa_f R g)) n =
        ∑ x ∈ cajaT V K n, if R.dentro n x ∧ F.en n x = u ∧ G.en n x = v then g n x else 0 := by
      unfold pa_fib
      rw [finsum_eq_sum_of_support_subset (s := cajaT V K n)]
      · refine sum_congr rfl fun x _ => ?_
        show ite _ (pa_f R g n x) 0 = _
        unfold pa_f
        by_cases hd : R.dentro n x <;> simp [hd]
      · intro x hx
        refine pa_soporte (R := R) (g := g) hc hp fun h0 => hx ?_
        show ite _ (pa_f R g n x) 0 = 0
        rw [h0,ite_self]
    have hd : 2 ≤ Fintype.card V := by
      obtain ⟨a,b,hab⟩ := hl
      have : a ≠ b := fun h => hab (by rw [h])
      exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨a,b,this⟩)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' hd
    rw [← e,hd,Nat.add_sub_cancel,abs_mul,abs_of_pos (by positivity),one_div,inv_pow,
      inv_mul_le_iff₀ (by positivity)] at h2
    rw [hd]
    refine h2.trans (le_of_eq ?_)
    rw [pow_add]; field_simp; ring
  | cons s L ih =>
    intro M
    obtain ⟨C,N,hC,h⟩ := ih (M+(F.sube s).natAbs+(G.sube s).natAbs)
    refine ⟨C*(3^Fintype.card V+1),N,by positivity,fun n hn hp u v hu hv => ?_⟩
    have hx : (0:ℝ) < n := by exact_mod_cast hp
    have h1 := h n hn hp u v (by push_cast; linarith [abs_nonneg (F.sube s),abs_nonneg (G.sube s)])
      (by push_cast; linarith [abs_nonneg (F.sube s),abs_nonneg (G.sube s)])
    have h2 := h (n+2) (by omega) (by omega) (u+F.sube s) (v+G.sube s)
      (by push_cast; linarith [abs_add_le u (F.sube s),abs_nonneg (G.sube s)])
      (by push_cast; linarith [abs_add_le v (G.sube s),abs_nonneg (F.sube s)])
    have h3 : ((n+2:ℕ):ℝ)^Fintype.card V/((n+2:ℕ):ℝ)^3 ≤ 3^Fintype.card V*((n:ℝ)^Fintype.card V/(n:ℝ)^3) := by
      have hu : (1:ℝ) ≤ n := by exact_mod_cast hp
      rw [← mul_div_assoc,← mul_pow]
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · gcongr; push_cast; linarith
      · gcongr; omega
    show |pa_fib F G u v (avance s (pa_D L (pa_f R g))) n| ≤ _
    rw [pa_fibAvance F G u v (pa_finD (pa_finF hc) L) s hp]
    refine (abs_sub _ _).trans ((add_le_add h2 h1).trans ?_)
    calc _ ≤ C*(3^Fintype.card V*((n:ℝ)^Fintype.card V/(n:ℝ)^3)) + C*((n:ℝ)^Fintype.card V/(n:ℝ)^3) :=
          add_le_add_right (mul_le_mul_of_nonneg_left h3 hC) _
      _ = _ := by ring

/-! ## 3. Unión de fibras -/

/-- Sumar en una unión finita de conjuntos que, dos a dos, se contienen o se cortan en un conjunto de suma
pequeña. -/
theorem pa_union {X ι : Type} (S : Finset X) (D : X → ℝ) (T : X → Prop) (Φ : ι → X → Prop) {E E₃ : ℝ}
    (h3 : ∑ x ∈ S, (if T x then |D x| else 0) ≤ E₃) (I : Finset ι)
    (h : ∀ p ∈ I, |∑ x ∈ S, if Φ p x then D x else 0| ≤ E)
    (hd : ∀ p ∈ I, ∀ q ∈ I, (∀ x, Φ p x → Φ q x) ∨ ∀ x, Φ p x → Φ q x → T x) :
    |∑ x ∈ S, if ∃ p ∈ I, Φ p x then D x else 0| ≤ #I*(E+E₃) := by
  have hE₃ : 0 ≤ E₃ := (sum_nonneg fun x _ => by split_ifs <;> positivity).trans h3
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hp ih =>
    have hE : 0 ≤ E := (abs_nonneg _).trans (h p (mem_insert_self p I))
    have ih' := ih (fun q hq => h q (mem_insert_of_mem hq))
      fun q hq r hr => hd q (mem_insert_of_mem hq) r (mem_insert_of_mem hr)
    rw [card_insert_of_not_mem hp]
    push_cast
    by_cases hq : ∃ q ∈ I, ∀ x, Φ p x → Φ q x
    · obtain ⟨q,hq,hpq⟩ := hq
      have e : (fun x => if ∃ r ∈ insert p I, Φ r x then D x else 0) =
          fun x => if ∃ r ∈ I, Φ r x then D x else 0 := by
        funext x
        refine if_congr ⟨fun ⟨r,hr,hx⟩ => ?_,fun ⟨r,hr,hx⟩ => ⟨r,mem_insert_of_mem hr,hx⟩⟩ rfl rfl
        rcases mem_insert.mp hr with rfl | hr
        · exact ⟨q,hq,hpq x hx⟩
        · exact ⟨r,hr,hx⟩
      rw [e]
      exact ih'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · push_neg at hq
      have hT (x : X) (h1 : Φ p x) (h2 : ∃ r ∈ I, Φ r x) : T x := by
        obtain ⟨r,hr,hx⟩ := h2
        rcases hd p (mem_insert_self p I) r (mem_insert_of_mem hr) with h | h
        · obtain ⟨y,hy,hn⟩ := hq r hr
          exact absurd (h y hy) hn
        · exact h x h1 hx
      have e : ∑ x ∈ S, (if ∃ r ∈ insert p I, Φ r x then D x else 0) =
          ∑ x ∈ S, (if ∃ r ∈ I, Φ r x then D x else 0) + ∑ x ∈ S, (if Φ p x then D x else 0) -
            ∑ x ∈ S, if Φ p x ∧ ∃ r ∈ I, Φ r x then D x else 0 := by
        rw [← sum_add_distrib,← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        have : (∃ r ∈ insert p I, Φ r x) ↔ Φ p x ∨ ∃ r ∈ I, Φ r x := by simp [mem_insert]
        rw [if_congr this rfl rfl]
        by_cases a : Φ p x <;> by_cases b : ∃ r ∈ I, Φ r x <;> simp [a,b]
      have c : |∑ x ∈ S, if Φ p x ∧ ∃ r ∈ I, Φ r x then D x else 0| ≤ E₃ := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ?_).trans h3)
        by_cases a : Φ p x ∧ ∃ r ∈ I, Φ r x
        · rw [if_pos a,if_pos (hT x a.1 a.2)]
        · rw [if_neg a,abs_zero]; split_ifs <;> positivity
      rw [e]
      have t := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ih' (h p
        (mem_insert_self p I)))) c)
      refine t.trans (le_of_eq ?_)
      ring

/-- Dos fibras del mismo tablero: la primera está en la segunda o se cortan en puntos con tres formas
independientes cerca. -/
theorem pa_dosFibras {L : List (Cara V)} {C₀ : ℤ} {n : ℕ} {F G F' G' : Cara V} {u v u' v' : ℤ} (hF : F ∈ L)
    (hG : G ∈ L) (hF' : F' ∈ L) (hG' : G' ∈ L) (hl : Libres F G) (hu : |u| ≤ C₀) (hv : |v| ≤ C₀)
    (hu' : |u'| ≤ C₀) (hv' : |v'| ≤ C₀) :
    (∀ x, F.en n x = u ∧ G.en n x = v → F'.en n x = u' ∧ G'.en n x = v') ∨
      ∀ x, F.en n x = u ∧ G.en n x = v → F'.en n x = u' ∧ G'.en n x = v' → pa_T 3 L C₀ n x := by
  by_cases h : ∃ y, (F.en n y = u ∧ G.en n y = v) ∧ (F'.en n y = u' ∧ G'.en n y = v') ∧ ¬ pa_T 3 L C₀ n y
  · obtain ⟨y,⟨h1,h2⟩,⟨h3,h4⟩,hT⟩ := h
    have dep {H : Cara V} (hH : H ∈ L) (hc : |H.en n y| ≤ C₀) : pa_Dep F G H :=
      pa_depDos hl fun hi => hT ⟨_,by
        intro i; fin_cases i
        exacts [hF,hG,hH],hi,by
        intro i; fin_cases i
        exacts [by rw [← h1] at hu; exact hu,by rw [← h2] at hv; exact hv,hc]⟩
    refine .inl fun x hx => ⟨?_,?_⟩
    · rw [← h3]
      exact pa_depValor (dep hF' (by rw [h3]; exact hu')) (hx.1.trans h1.symm) (hx.2.trans h2.symm)
    · rw [← h4]
      exact pa_depValor (dep hG' (by rw [h4]; exact hv')) (hx.1.trans h1.symm) (hx.2.trans h2.symm)
  · push_neg at h
    exact .inr h

end
end ReinasTercero
