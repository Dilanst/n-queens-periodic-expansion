import ReinasFibras.Cruces

namespace ReinasFibras.Hoja
open Finset ReinasComponentes.Llegada ReinasExtraccion ReinasFirmada.Fases
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {s j : ℕ} {D : Fin s → Fin s → ℝ}

abbrev Lista (s j : ℕ) := (Fin j → Fin s) × (Fin j → Fin s)
abbrev Orden (j : ℕ) := Equiv.Perm (Fin j)

def listas (s j : ℕ) : Finset (Lista s j) :=
  univ.filter (fun p => Function.Injective p.1 ∧ Function.Injective p.2)

def pares (p : Lista s j) (i : Fin j) := (p.1 i,p.2 i)
def imagen (p : Lista s j) := univ.image (pares p)

theorem inyectiva {p : Lista s j} (hp : p ∈ listas s j) : Function.Injective (pares p) :=
  fun _ _ h => (mem_filter.mp hp).2.1 (congrArg Prod.fst h)

theorem aNivel (p : Lista s j) (hp : p ∈ listas s j) : imagen p ∈ nivel s j := by
  obtain ⟨hf,hc⟩ := (mem_filter.mp hp).2
  refine enNivel.mpr ⟨⟨?_,?_⟩,?_⟩
  · intro e he f hF h
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨k,_,rfl⟩ := mem_image.mp hF
    exact congrArg (pares p) (hf h)
  · intro e he f hF h
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨k,_,rfl⟩ := mem_image.mp hF
    exact congrArg (pares p) (hc h)
  · rw [imagen,card_image_of_injective _ (inyectiva hp),card_univ,Fintype.card_fin]

def enumera {U : Finset (Fin s × Fin s)} (e : Fin j ≃ U) : Lista s j :=
  (fun i => (e i).val.1,fun i => (e i).val.2)

theorem fibraListas {U : Finset (Fin s × Fin s)} (hu : U ∈ nivel s j) :
    ((listas s j).filter (fun p => imagen p = U)).card = j.factorial := by
  obtain ⟨⟨hf,hc⟩,hj⟩ := enNivel.mp hu
  have he : Fintype.card (Fin j) = Fintype.card U := by
    rw [Fintype.card_fin,Fintype.card_coe,hj]
  have hn : (univ : Finset (Fin j ≃ U)).card = j.factorial := by
    rw [card_univ,Fintype.card_equiv (Fintype.equivOfCardEq he),Fintype.card_fin]
  rw [← hn]
  symm
  refine card_bij (fun e _ => enumera e) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
    · intro i k h
      exact e.injective (Subtype.ext (hf (e i).property (e k).property h))
    · intro i k h
      exact e.injective (Subtype.ext (hc (e i).property (e k).property h))
    · ext p
      rw [imagen,mem_image]
      constructor
      · rintro ⟨i,_,rfl⟩
        exact (e i).property
      · intro hp
        obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
        exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · intro e _ e' _ h
    apply Equiv.ext
    intro i
    exact Subtype.ext (congrArg (fun p : Lista s j => pares p i) h)
  · intro p hp
    obtain ⟨hl,hp'⟩ := mem_filter.mp hp
    have hm (i : Fin j) : pares p i ∈ U := by
      rw [← hp']
      exact mem_image_of_mem _ (mem_univ i)
    let f : Fin j → U := fun i => ⟨pares p i,hm i⟩
    have hb : Function.Bijective f := by
      refine ⟨fun _ _ h => inyectiva hl (congrArg Subtype.val h),?_⟩
      rintro ⟨q,hq⟩
      rw [← hp'] at hq
      obtain ⟨i,_,hi⟩ := mem_image.mp hq
      exact ⟨i,Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective f hb,mem_univ _,rfl⟩

def pesoLista (D : Fin s → Fin s → ℝ) (p : Lista s j) := ∏ i, centrada D (pares p i)

theorem cuentaEtiquetas (D : Fin s → Fin s → ℝ) (X : ℝ) (j : ℕ) :
    (j.factorial:ℝ)*grado D X j = X^j * ∑ p ∈ listas s j, pesoLista D p := by
  calc
    _ = ∑ p ∈ listas s j, aporte D X (imagen p) := by
      rw [← sum_fiberwise_of_maps_to' (aNivel (s:=s) (j:=j)) (aporte D X),grado,mul_sum]
      refine sum_congr rfl fun U hu => ?_
      rw [sum_const,nsmul_eq_mul,fibraListas hu]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [aporte,(enNivel.mp (aNivel p hp)).2,imagen,prod_image (inyectiva hp).injOn]
      rfl

/-- La matriz de igualdad vale la identidad si las etiquetas son
    distintas y presenta dos filas idénticas en caso contrario. -/
def igualdad (x : Fin j → Fin s) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of (fun i k => if x i = x k then 1 else 0)

theorem detector (x : Fin j → Fin s) :
    (igualdad x).det = if Function.Injective x then 1 else 0 := by
  by_cases h : Function.Injective x
  · have he : igualdad x = 1 := by
      ext i k
      simp only [igualdad,Matrix.of_apply,Matrix.one_apply,h.eq_iff]
    rw [he,Matrix.det_one,if_pos h]
  · rw [if_neg h]
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨i,k,he,hne⟩ := h
    apply Matrix.det_zero_of_row_eq hne
    funext a
    simp only [igualdad,Matrix.of_apply,he]

def respeta (x : Fin j → Fin s) (σ : Orden j) :=
  ∏ i, (if x (σ i) = x i then (1:ℝ) else 0)

def signo (σ : Orden j) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

theorem determinante (x : Fin j → Fin s) :
    (igualdad x).det = ∑ σ : Orden j, signo σ * respeta x σ := by
  rw [Matrix.det_apply']
  rfl

/-- La suma se hace sobre todos los índices de los ciclos.
    No se impone inyectividad a dos ciclos distintos. -/
def grafo (D : Fin s → Fin s → ℝ) (σ τ : Orden j) : ℝ :=
  ∑ p : Lista s j, respeta p.1 σ * respeta p.2 τ * pesoLista D p

theorem todosLosOrdenes (D : Fin s → Fin s → ℝ) (j : ℕ) :
    ∑ p ∈ listas s j, pesoLista D p =
      ∑ q : Orden j × Orden j, signo q.1 * signo q.2 * grafo D q.1 q.2 := by
  let f (p : Lista s j) (q : Orden j × Orden j) :=
    (signo q.1 * signo q.2) * (respeta p.1 q.1 * respeta p.2 q.2 * pesoLista D p)
  calc
    _ = ∑ p : Lista s j, ∑ q : Orden j × Orden j, f p q := by
      rw [listas,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      calc
        _ = (igualdad p.1).det * (igualdad p.2).det * pesoLista D p := by
          rw [detector,detector]
          by_cases h₁ : Function.Injective p.1 <;>
            by_cases h₂ : Function.Injective p.2 <;> simp [h₁,h₂]
        _ = _ := by
          rw [determinante,determinante,Fintype.sum_prod_type,sum_mul,sum_mul]
          refine sum_congr rfl fun σ _ => ?_
          rw [mul_sum,sum_mul]
          refine sum_congr rfl fun τ _ => ?_
          unfold f
          ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [grafo,mul_sum]

/-- Si el ciclo de k es un singleton, esa etiqueta es libre de variar.
    Su suma se anula al mantener fijas las otras j−1 etiquetas. -/
theorem fijo (hs : 0 < s) (σ : Orden j) (k : Fin j) (hk : σ k = k)
    (f : Fin j → Fin s → ℝ) (hf : ∑ a, f k a = 0) :
    ∑ x : Fin j → Fin s, respeta x σ * (∏ i, f i (x i)) = 0 := by
  let E := Equiv.funSplitAt k (Fin s)
  let F (x : Fin j → Fin s) (i : Fin j) :=
    (if x (σ i) = x i then (1:ℝ) else 0) * f i (x i)
  simp only [respeta,← prod_mul_distrib]
  change (∑ x, ∏ i, F x i) = 0
  rw [← E.symm.sum_comp (fun x => ∏ i, F x i),Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun w _ => ?_
  let x (a : Fin s) := E.symm (a,w)
  let a₀ : Fin s := ⟨0,hs⟩
  have hx (a) : x a k = a := congrArg Prod.fst (E.apply_symm_apply (a,w))
  have hv (a i) (hi : i ≠ k) : x a i = w ⟨i,hi⟩ :=
    congrFun (congrArg Prod.snd (E.apply_symm_apply (a,w))) ⟨i,hi⟩
  have he (a : Fin s) : (∏ i, F (x a) i) =
      f k a * ∏ i ∈ univ.erase k, F (x a₀) i := by
    rw [← mul_prod_erase _ (F (x a)) (mem_univ k)]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i hi => ?_)
    · simp [F,hk,hx]
    · have hn := (mem_erase.mp hi).1
      have ht : σ i ≠ k := fun h => hn (σ.injective (h.trans hk.symm))
      simp only [F,hv a i hn,hv a₀ i hn,hv a (σ i) ht,hv a₀ (σ i) ht]
  change (∑ a, ∏ i, F (x a) i) = 0
  simp_rw [he]
  rw [← sum_mul,hf,zero_mul]

theorem fijoFila (hs : 0 < s) (hc : ∀ j, ∑ i, D i j = 1)
    (σ τ : Orden j) {k : Fin j} (hk : σ k = k) : grafo D σ τ = 0 := by
  have hn : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [grafo,Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun y _ => ?_
  have he := fijo hs σ k hk (fun i a => centrada D (a,y i))
    (by simp only [centrada,sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_inv_cancel₀ hn,sub_self])
  calc
    _ = respeta y τ * ∑ x, respeta x σ * ∏ i, centrada D (x i,y i) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [pesoLista,pares]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem fijoColumna (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1)
    (σ τ : Orden j) {k : Fin j} (hk : τ k = k) : grafo D σ τ = 0 := by
  have hn : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [grafo,Fintype.sum_prod_type]
  refine sum_eq_zero fun x _ => ?_
  have he := fijo hs τ k hk (fun i b => centrada D (x i,b))
    (by simp only [centrada,sum_sub_distrib,hf,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_inv_cancel₀ hn,sub_self])
  calc
    _ = respeta x σ * ∑ y, respeta y τ * ∏ i, centrada D (x i,y i) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [pesoLista,pares,mul_assoc]
    _ = 0 := by rw [he,mul_zero]

def sinFijos (j : ℕ) : Finset (Orden j × Orden j) :=
  univ.filter fun q => (∀ i, q.1 i ≠ i) ∧ (∀ i, q.2 i ≠ i)

theorem expansionCiclos (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (X : ℝ) (j : ℕ) :
    (j.factorial:ℝ)*grado D X j =
      X^j * ∑ q ∈ sinFijos j, signo q.1 * signo q.2 * grafo D q.1 q.2 := by
  rw [cuentaEtiquetas,todosLosOrdenes]
  congr 1
  symm
  refine sum_subset (subset_univ _) fun q _ h => ?_
  simp only [sinFijos,mem_filter,mem_univ,true_and] at h
  rcases not_and_or.mp h with h|h
  · obtain ⟨k,hk⟩ := not_forall.mp h
    rw [fijoFila hs hc _ _ (not_not.mp hk),mul_zero]
  · obtain ⟨k,hk⟩ := not_forall.mp h
    rw [fijoColumna hs hf _ _ (not_not.mp hk),mul_zero]

theorem moduloSigno (σ : Orden j) : |signo σ| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [signo,h]

/-- Los módulos se toman tras sumar todos los índices de cada grafo.
    Los índices interiores de las cadenas siguen disponibles para la
    multiplicación matricial. -/
def gasto (D : Fin s → Fin s → ℝ) (X : ℝ) (j : ℕ) :=
  (|X|^j * ∑ q ∈ sinFijos j, |grafo D q.1 q.2|) / (j.factorial:ℝ)

theorem cotaGrafo (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (X : ℝ) (j : ℕ) :
    ‖coeficiente D X j‖ ≤ gasto D X j := by
  have hj : 0 < (j.factorial:ℝ) := by positivity
  rw [gradoReal,Complex.norm_real,Real.norm_eq_abs,gasto,le_div_iff₀ hj,mul_comm,
    ← abs_of_pos hj,← abs_mul,expansionCiclos hs hf hc,abs_mul,abs_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun q _ => ?_
  rw [abs_mul,abs_mul,moduloSigno,moduloSigno,one_mul,one_mul]

theorem prefijoDeGrafos (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) {C ρ Y X B : ℝ}
    (h : (∑ j ∈ (range (s+1)).filter (bajo s C ρ Y X), gasto D X j) ≤ B) :
    prefijo D C ρ Y X ≤ B^2 := by
  unfold prefijo
  refine (sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans ?_
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    ((sum_le_sum fun i _ => cotaGrafo hs hf hc X i).trans h) 2

end
end ReinasFibras.Hoja
