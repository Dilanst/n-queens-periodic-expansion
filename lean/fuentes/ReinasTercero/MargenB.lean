import ReinasTercero.MargenA

/-! # Dividir por n

Si las diferencias de una suma U tienen el tamaño de las de un peso regular, con una n de más, U/n es regular.
El factor 1/n sólo depende del tablero, y gasta tres de los pasos con las etiquetas quietas. -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Las cotas de un peso regular, con una n de más. -/
def mg_Crece (R : Red V) (U : ℕ → (V → ℤ) → E) : Prop :=
  ∃ k : ℕ, ∀ B : ℕ, ∃ (C : ℝ) (M : ℤ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ x : V → ℤ,
    (R.dentro n x → ‖U n x‖ ≤ C*n) ∧
    (∀ s : V → ℤ, (∀ v, |s v| ≤ B) → R.licito s → R.dentro n x → R.dentro (n+2) (fun v => x v + s v) →
      ‖avance s U n x‖ ≤ C) ∧
    (∀ s t : V → ℤ, (∀ v, |s v| ≤ B) → (∀ v, |t v| ≤ B) → R.licito s → R.licito t → R.dentro n x →
      R.dentro (n+2) (fun v => x v + s v) → R.dentro (n+2) (fun v => x v + t v) →
      R.dentro (n+4) (fun v => x v + s v + t v) →
      (∀ W ∈ R.muros, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0)) →
      ‖avance t (avance s U) n x‖ ≤ C/n) ∧
    ((∀ i ≤ k, R.dentro (n+2*i) x) → (∀ W ∈ R.muros ++ R.mallas, M < |W.en n x|) →
      ‖(avance fun _ => 0)^[k] U n x‖ ≤ C/(n:ℝ)^2)

theorem mg_difEscala (c : ℝ) (b : ℕ → E) (k i : ℕ) : dif1^[k] (fun i => c • b i) i = c • dif1^[k] b i := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    refine congrArg (fun h => dif1^[k] h i) (funext fun j => ?_)
    simp only [dif1,smul_sub]

/-- Tercera diferencia de n/(n + 2 i). -/
theorem mg_tercera {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ‖dif1^[3] (fun i : ℕ => (n:ℝ)/((n+2*i:ℕ):ℝ)) i‖ ≤ 48/(n:ℝ)^3 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have e : dif1^[3] (fun i : ℕ => (n:ℝ)/((n+2*i:ℕ):ℝ)) i =
      -(48*n/((n+2*i)*(n+2*i+2)*(n+2*i+4)*(n+2*i+6))) := by
    simp only [Function.iterate_succ,Function.iterate_zero,Function.comp,id,dif1]
    push_cast
    field_simp
    ring
  rw [e,norm_neg,Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (n:ℝ)^4 ≤ (n+2*i)*(n+2*i+2)*(n+2*i+4)*(n+2*i+6) := by
    calc (n:ℝ)^4 = n*n*n*n := by ring
      _ ≤ _ := by gcongr <;> linarith
  nlinarith

theorem mg_pesos {n : ℕ} (hn : 0 < n) : ‖1/((n+2:ℕ):ℝ)‖ ≤ 1/n ∧ ‖1/((n+2+2:ℕ):ℝ)‖ ≤ 1/n ∧
    ‖1/(n:ℝ) - 1/((n+2:ℕ):ℝ)‖ ≤ 2/(n:ℝ)^2 ∧ ‖1/((n+2:ℕ):ℝ) - 1/((n+2+2:ℕ):ℝ)‖ ≤ 2/(n:ℝ)^2 ∧
    ‖1/(n:ℝ) - 2*(1/((n+2:ℕ):ℝ)) + 1/((n+2+2:ℕ):ℝ)‖ ≤ 8/(n:ℝ)^3 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  push_cast
  have e1 : 1/(n:ℝ) - 1/((n:ℝ)+2) = 2/(n*(n+2)) := by field_simp
  have e2 : 1/((n:ℝ)+2) - 1/((n:ℝ)+2+2) = 2/((n+2)*(n+2+2)) := by field_simp
  have e3 : 1/(n:ℝ) - 2*(1/((n:ℝ)+2)) + 1/((n:ℝ)+2+2) = 8/(n*(n+2)*(n+2+2)) := by field_simp; ring
  rw [e1,e2,e3]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [Real.norm_of_nonneg (by positivity)] <;>
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  · linarith
  · linarith
  · nlinarith
  · nlinarith
  · nlinarith [pow_pos hx 2,pow_pos hx 3]

theorem mg_Crece.regular {R : Red V} {U : ℕ → (V → ℤ) → E} (h : mg_Crece R U) :
    Regular R fun n x => (1/(n:ℝ)) • U n x := by
  obtain ⟨k,h⟩ := h
  refine ⟨3+k,fun B => ?_⟩
  obtain ⟨C,M,N,hC,h⟩ := h B
  obtain ⟨κ,hκ,hd⟩ := difPor (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) 3 k
  let L := R.muros ++ R.mallas
  let A : ℝ := 1 + C*(2*k+7)
  have hA : 0 ≤ A := by positivity
  have hL := derivaPos L
  refine ⟨13*C+κ*(A*(48+C)),max M (M + (3:ℕ)*deriva L),N,by positivity,fun n hn hp x => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hp
  have aux : 0 ≤ κ*(A*(48+C)) := by positivity
  obtain ⟨u0,u1,u2,u3⟩ := h n hn hp x
  obtain ⟨p1,p2,p3,p4,p5⟩ := mg_pesos hp
  refine ⟨fun hd0 => ?_,fun s hs hl ha hb => ?_,fun s t hs ht hl hl' ha hb hb' hc hW => ?_,fun hd0 hW => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
    calc _ ≤ 1/(n:ℝ)*(C*n) := mul_le_mul_of_nonneg_left (u0 hd0) (by positivity)
      _ = C := by field_simp
      _ ≤ _ := by linarith
  · have e : avance s (fun n x => (1/(n:ℝ)) • U n x) n x =
        (1/((n+2:ℕ):ℝ)) • avance s U n x - (1/(n:ℝ) - 1/((n+2:ℕ):ℝ)) • U n x := by
      simp only [avance,smul_sub,sub_smul]; abel
    rw [e]
    calc _ ≤ 1/(n:ℝ)*C + 2/(n:ℝ)^2*(C*n) := (norm_sub_le _ _).trans (by
          rw [norm_smul,norm_smul]
          exact add_le_add (mul_le_mul p1 (u1 s hs hl ha hb) (norm_nonneg _) (by positivity))
            (mul_le_mul p3 (u0 ha) (norm_nonneg _) (by positivity)))
      _ = 3*C/n := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
  · have e : avance t (avance s fun n x => (1/(n:ℝ)) • U n x) n x =
        (1/((n+2+2:ℕ):ℝ)) • avance t (avance s U) n x -
          (1/((n+2:ℕ):ℝ) - 1/((n+2+2:ℕ):ℝ)) • (avance t U n x + avance s U n x) +
          (1/(n:ℝ) - 2*(1/((n+2:ℕ):ℝ)) + 1/((n+2+2:ℕ):ℝ)) • U n x := by
      simp only [avance]; module
    rw [e]
    have q1 := u2 s t hs ht hl hl' ha hb hb' hc fun W h => (hW W h).imp (lt_of_le_of_lt (le_max_left _ _)) id
    have q2 := (norm_add_le _ _).trans (add_le_add (u1 t ht hl' ha hb') (u1 s hs hl ha hb))
    calc _ ≤ 1/(n:ℝ)*(C/n) + 2/(n:ℝ)^2*(C+C) + 8/(n:ℝ)^3*(C*n) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
            rw [norm_smul]
          · exact mul_le_mul p2 q1 (norm_nonneg _) (by positivity)
          · exact mul_le_mul p4 q2 (norm_nonneg _) (by positivity)
          · exact mul_le_mul p5 (u0 ha) (norm_nonneg _) (by positivity)
      _ = 13*C/(n:ℝ)^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have lej (i : ℕ) (hi : i ≤ 3) (W : Cara V) (h : W ∈ L) : M < |W.en (n+2*i) x| :=
      lejosQuieto h hi ((le_max_right _ _).trans_lt (hW W h))
    let a : ℕ → ℝ := fun i => (n:ℝ)/((n+2*i:ℕ):ℝ)
    let b : ℕ → E := fun i => (1/(n:ℝ)) • U (n+2*i) x
    have hab : (fun i => (1/((n+2*i:ℕ):ℝ)) • U (n+2*i) x) =
        fun i => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (a i) (b i) := by
      funext i
      have : ((n+2*i:ℕ):ℝ) ≠ 0 := by positivity
      simp only [a,b,ContinuousLinearMap.lsmul_apply,smul_smul]
      congr 1; field_simp
    rw [quietoCero]
    change ‖dif1^[3+k] (fun i => (1/((n+2*i:ℕ):ℝ)) • U (n+2*i) x) 0‖ ≤ _
    rw [hab]
    refine (hd (3+k) a b A ((48+C)/(n:ℝ)^3) hA (by positivity) (fun i _ => ?_) (fun i hi => ?_) (fun i _ => ?_)
      (fun i hi => ?_) 0 (by omega)).trans ?_
    · have h1 : a i ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.le_add_right n (2*i)
      rw [Real.norm_of_nonneg (by positivity)]
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have h1 := (h (n+2*i) (by omega) (by omega) x).1 (hd0 i hi)
      have h2 : ((n+2*i:ℕ):ℝ) ≤ n*(2*k+7) := by
        have : (i:ℝ) ≤ 3+k := by exact_mod_cast hi
        push_cast
        nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      simp only [b]
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
      calc _ ≤ 1/(n:ℝ)*(C*(n*(2*k+7))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) (by positivity)
        _ = C*(2*k+7) := by field_simp; ring
        _ ≤ _ := le_add_of_nonneg_left zero_le_one
    · exact (mg_tercera hp i).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · simp only [b]
      rw [mg_difEscala,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),← quietoSucesion]
      have h1 := ((h (n+2*i) (by omega) (by omega) x).2.2.2 (fun j hj => by
        have := hd0 (i+j) (by omega)
        rwa [show n+2*(i+j) = n+2*i+2*j by ring] at this) fun W h => lej i (by omega) W h).trans
          (masDiv hC hp _)
      calc _ ≤ 1/(n:ℝ)*(C/(n:ℝ)^2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C/(n:ℝ)^3 := by rw [div_mul_div_comm,one_mul,← pow_succ']
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    · calc κ*(A*((48+C)/(n:ℝ)^3)) = (κ*(A*(48+C)))/(n:ℝ)^3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end ReinasTercero
