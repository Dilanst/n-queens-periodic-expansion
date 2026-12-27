import ReinasRamas.ExtraeCiclo
import ReinasRamas.Promedio
import ReinasFibras.Mayorante

namespace ReinasRamas.Color
open Finset ReinasFibras.Hoja
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {j : ℕ} {σ : Orden j} {i : Fin j}

def solos (i : Fin j) : Finset (Orden j) := univ.filter fun σ => ∀ k, σ k = k ↔ k = i

theorem enSolos : σ ∈ solos i ↔ ∀ k, σ k = k ↔ k = i := by
  simp only [solos,mem_filter,mem_univ,true_and]

def J (t : ℝ) (i : Fin j) := ∑ σ ∈ solos i, t^σ.cycleType.card

theorem solosCero (σ : Orden j) : sube 0 σ ∈ solos 0 ↔ σ ∈ desorden j := by
  rw [enSolos,sinPuntos]
  constructor
  · intro h i hi
    apply Fin.succ_ne_zero i
    apply (h i.succ).mp
    simp [subeOtro,hi]
  · intro h k
    induction k using Fin.cases with
    | zero => simp [subeInicio]
    | succ i => simp [subeOtro,h i]

theorem sumaSolosCero (t : ℝ) (j : ℕ) : J t (0 : Fin (j+1)) = H t j := by
  symm
  unfold H J
  refine sum_bij (fun σ _ => sube 0 σ) (fun σ h => (solosCero σ).mpr h) ?_ ?_ ?_
  · intro σ _ τ _ he
    exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective
      (show Equiv.Perm.decomposeFin.symm (0,σ) = Equiv.Perm.decomposeFin.symm (0,τ) from he))
  · intro τ hτ
    obtain ⟨⟨a,σ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective τ
    change sube a σ ∈ solos 0 at hτ
    have ha := (subeInicio a σ).symm.trans ((enSolos.mp hτ 0).mpr rfl)
    subst a
    exact ⟨σ,(solosCero σ).mp hτ,rfl⟩
  · intro σ _
    rw [ciclosCero]

theorem conjSolos (e σ : Orden j) (i : Fin j) :
    σ ∈ solos i ↔ e * σ * e⁻¹ ∈ solos (e i) := by
  rw [enSolos,enSolos]
  constructor
  · intro h x
    obtain ⟨k,rfl⟩ := e.surjective x
    rw [conjuga,e.injective.eq_iff,e.injective.eq_iff,h]
  · intro h k
    have he := h (e k)
    rwa [conjuga,e.injective.eq_iff,e.injective.eq_iff] at he

theorem sumaSolos (t : ℝ) (i : Fin (j+1)) : J t i = H t j := by
  rw [← sumaSolosCero]
  let e := Equiv.swap i 0
  have he : e i = 0 := Equiv.swap_apply_left _ _
  unfold J
  refine sum_equiv (MulAut.conj e).toEquiv (fun σ => by
    change σ ∈ solos i ↔ e * σ * e⁻¹ ∈ solos 0
    rw [conjSolos e σ i,he]) ?_
  intro σ _
  change t^σ.cycleType.card = t^(e*σ*e⁻¹).cycleType.card
  rw [Equiv.Perm.cycleType_conj]

def valido (t : ℝ) (σ : Orden j) := if ∀ k, σ k ≠ k then t^σ.cycleType.card else 0

theorem sumaValida (t : ℝ) (j : ℕ) : H t j = ∑ σ : Orden j, valido t σ := by
  simp only [H,desorden,sum_filter,valido]

theorem validoCero (t : ℝ) (σ : Orden j) : valido t (sube 0 σ) = 0 := by
  exact if_neg (fun h : ∀ k, sube 0 σ k ≠ k => h 0 (subeInicio 0 σ))

theorem fijoUnico (i : Fin j) (σ : Orden j) (hi : σ i = i) :
    (∀ k, σ k = k → k = i) ↔ σ ∈ solos i := by
  rw [enSolos]
  exact ⟨fun h k => ⟨h k,fun e => e.symm ▸ hi⟩,fun h k => (h k).mp⟩

theorem fijoAusente (i : Fin j) (σ : Orden j) (hi : σ i ≠ i) :
    (∀ k, σ k = k → k = i) ↔ ∀ k, σ k ≠ k := by
  constructor
  · intro h k hk
    have he := h k hk
    subst k
    exact hi hk
  · exact fun h k hk => (h k hk).elim

/-- Al insertar una etiqueta nueva, o se prolonga una órbita no trivial
    o se forma una transposición con el único punto fijo. -/
theorem pesoSube (t : ℝ) (i : Fin j) (σ : Orden j) :
    valido t (sube i.succ σ) = valido t σ +
      t * (if σ ∈ solos i then t^σ.cycleType.card else 0) := by
  unfold valido
  simp only [legal,ciclosSube]
  by_cases hi : σ i = i
  · simp only [fijoUnico i σ hi,if_pos hi,if_neg (fun h : ∀ k, σ k ≠ k => h i hi),zero_add,pow_succ]
    by_cases hm : σ ∈ solos i <;> simp [hm,mul_comm]
  · have hn : σ ∉ solos i := fun h => hi ((enSolos.mp h i).mpr rfl)
    simp only [fijoAusente i σ hi,if_neg hi,add_zero,if_neg hn,mul_zero]

theorem sumaSube (t : ℝ) (i : Fin (j+1)) :
    (∑ σ : Orden (j+1), valido t (sube i.succ σ)) = H t (j+1) + t*H t j := by
  have hJ : (∑ σ : Orden (j+1), if σ ∈ solos i then t^σ.cycleType.card else 0) = J t i := by
    rw [← sum_filter]
    simp [J]
  simp_rw [pesoSube]
  rw [sum_add_distrib,← mul_sum,← sumaValida,hJ,sumaSolos]

theorem pasoH (t : ℝ) (j : ℕ) : H t (j+2) = ((j:ℝ)+1) * (H t (j+1) + t*H t j) := by
  rw [sumaValida,← Equiv.Perm.decomposeFin.symm.sum_comp (valido t),
    Fintype.sum_prod_type,Fin.sum_univ_succ]
  change (∑ σ : Orden (j+1), valido t (sube 0 σ)) +
    (∑ i : Fin (j+1), ∑ σ : Orden (j+1), valido t (sube i.succ σ)) = _
  simp only [validoCero,sum_const_zero,zero_add,sumaSube,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem sucesionH (t : ℝ) : ReinasFibras.Ramas.Sucesion t (H t) := by
  refine ⟨?_,?_,pasoH t⟩
  · have he : desorden 0 = {1} := by
      ext σ
      rw [sinPuntos,mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ i => Fin.elim0 i⟩
    rw [H,he,sum_singleton,Equiv.Perm.cycleType_one,Multiset.card_zero,pow_zero]
  · have he : desorden 1 = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro σ h
      exact sinPuntos.mp h 0 (Subsingleton.elim _ _)
    rw [H,he,sum_empty]

end
end ReinasRamas.Color
