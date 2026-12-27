import ReinasC2Restos

/-! Artículo 6. Especialización de la correspondencia de inserciones a
la hoja de torres. La activación va del fondo uniforme a D en todo el
cuadrado, también en los pares que se anulan en el extremo físico. -/
namespace ReinasC2Pesos.Torres
open Finset ReinasRecorte ReinasInserta ReinasExtraccion ReinasCorrespondencia
open ReinasComponentes ReinasComponentes.Llegada ReinasC2Restos.Recorte
open ReinasSaldo.Torres (par atomos inyectiva situado)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2200

variable {s : ℕ} {K : ℝ} {D : Fin s → Fin s → ℝ}

def filas (s : ℕ) := univ.image (fun i : Fin s => i.val)
def cols (s : ℕ) := univ.image (fun j : Fin s => s + j.val)
def lineas (s : ℕ) := ReinasSaldo.Torres.lineas s s
def base (s : ℕ) := atomos s (univ : Finset (Fin s × Fin s))

theorem sep (s : ℕ) : Disjoint (filas s) (cols s) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,e⟩ := mem_image.mp hb
  omega

theorem interFilas (e : Fin s × Fin s) : par s e ∩ filas s = {e.1.val} := by
  have hf : e.1.val ∈ filas s := mem_image_of_mem _ (mem_univ e.1)
  have hc : s+e.2.val ∈ cols s := mem_image_of_mem _ (mem_univ e.2)
  have hn : s+e.2.val ∉ filas s := fun h => disjoint_left.mp (sep s) h hc
  ext a
  simp only [par,mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h|rfl,ha⟩
    · exact h
    · exact (hn ha).elim
  · rintro rfl
    exact ⟨Or.inl rfl,hf⟩

theorem interCols (e : Fin s × Fin s) : par s e ∩ cols s = {s+e.2.val} := by
  have hf : e.1.val ∈ filas s := mem_image_of_mem _ (mem_univ e.1)
  have hc : s+e.2.val ∈ cols s := mem_image_of_mem _ (mem_univ e.2)
  have hn : e.1.val ∉ cols s := disjoint_left.mp (sep s) hf
  ext a
  simp only [par,mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨rfl|h,ha⟩
    · exact (hn ha).elim
    · exact h
  · rintro rfl
    exact ⟨Or.inr rfl,hc⟩

theorem fondo (s : ℕ) : FondoAxial (base s) (lineas s) (filas s) (cols s) s := by
  refine ⟨subset_union_left,subset_union_right,sep s,?_,?_,?_,?_,?_⟩
  · rw [filas,card_image_of_injective _ (fun _ _ h => Fin.ext h),card_univ,Fintype.card_fin]
  · rw [cols,card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.add_left_cancel h)),
      card_univ,Fintype.card_fin]
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem (par s) (mem_univ (i,j))
  · intro v hv hf hc
    exact ((mem_union.mp hv).elim hf hc).elim
  · intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    simp [interFilas,interCols]

def camino (D : Fin s → Fin s → ℝ) : Finset ℕ → ℂ → ℂ :=
  Function.extend (par s)
    (fun e z => ((s:ℂ)⁻¹ + (centrada D e : ℂ)*z)) (fun _ _ => 0)

theorem valor (D : Fin s → Fin s → ℝ) (e : Fin s × Fin s) :
    camino D (par s e) = fun z => (s:ℂ)⁻¹ + (centrada D e : ℂ)*z :=
  (inyectiva (le_refl s)).extend_apply _ _ _

theorem origen (D : Fin s → Fin s → ℝ) :
    OrigenPlano (base s) (lineas s) (filas s) (cols s) s (camino D) := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hp : parOrigen (filas s) (cols s) (par s e) :=
    ⟨e.1.val,mem_image_of_mem _ (mem_univ e.1),s+e.2.val,
      mem_image_of_mem _ (mem_univ e.2),rfl⟩
  simp [valor,precioOrigen,hp]

theorem extremo (D : Fin s → Fin s → ℝ) (e : Fin s × Fin s) :
    camino D (par s e) 1 = (D e.1 e.2 : ℂ) := by
  rw [valor,centrada,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem analitica (D : Fin s → Fin s → ℝ) :
    ∀ e ∈ base s, AnalyticAt ℂ (camino D e) 0 := by
  intro e he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  rw [valor]
  exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)

theorem accionConstante (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (z : ℂ) :
    accion (base s) (camino D) z = accion (base s) (camino D) 0 := by
  have h0 : ∑ e, centrada D e = 0 := by
    have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun i _ => by
      simp [centrada,sum_sub_distrib,hf,nsmul_eq_mul,mul_inv_cancel₀ hs']
  simp only [accion,base,atomos,sum_image (inyectiva (le_refl s)).injOn,valor,
    sum_add_distrib,←sum_mul,←Complex.ofReal_sum,h0,Complex.ofReal_zero,zero_mul]

theorem sinCruces (U : Finset (Fin s × Fin s)) :
    cabe (base s) (lineas s) (atomos s U) ↔ ejesLibres U := by
  rw [cabeIff (fondo s)]
  have inj := inyectiva (le_refl s)
  have mem (e : Fin s × Fin s) (he : e ∈ U) : par s e ∈ atomos s U :=
    mem_image_of_mem _ he
  constructor
  · intro h
    constructor
    · intro e he f hf h1
      apply inj
      by_contra hne
      have hd : Disjoint (par s e) (par s f) := h.2 (mem e he) (mem f hf) hne
      have ht : e.1.val ∈ par s f := by rw [h1]; exact mem_insert_self _ _
      exact disjoint_left.mp hd (mem_insert_self _ _) ht
    · intro e he f hf h2
      apply inj
      by_contra hne
      have hd : Disjoint (par s e) (par s f) := h.2 (mem e he) (mem f hf) hne
      have ht : s+e.2.val ∈ par s f := by
        rw [h2]
        exact mem_insert_of_mem (mem_singleton_self _)
      exact disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) ht
  · intro h
    constructor
    · intro a ha
      obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ e),situado _⟩
    · intro a ha b hb hab
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
      refine disjoint_left.mpr ?_
      intro i hi hj
      have h1 : e.1 ≠ f.1 := fun heq => hab (congrArg (par s) (h.1 he hf heq))
      have h2 : e.2 ≠ f.2 := fun heq => hab (congrArg (par s) (h.2 he hf heq))
      change i ∈ par s e at hi
      change i ∈ par s f at hj
      simp only [par,mem_insert,mem_singleton] at hi hj
      omega

theorem cuenta (U : Finset (Fin s × Fin s)) : cuentaFila (filas s) (atomos s U) = U.card := by
  rw [cuentaFila,atomos,sum_image (inyectiva (le_refl s)).injOn]
  simp [interFilas]

theorem monomio (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (U : Finset (Fin s × Fin s)) :
    pieza (accion (base s) (camino D)) (camino D) (atomos s U) =
      fun z => ((∏ e ∈ U, centrada D e : ℝ) : ℂ) * z^U.card := by
  funext z
  rw [pieza,accionConstante hs hf z,sub_self,Complex.exp_zero,mul_one,cambio,atomos,
    prod_image (inyectiva (le_refl s)).injOn]
  simp only [valor,mul_zero,add_zero,add_sub_cancel_left,prod_mul_distrib,prod_const,
    Complex.ofReal_prod]

theorem subfamilias (s : ℕ) : (base s).powerset =
    (univ : Finset (Fin s × Fin s)).powerset.image (atomos s) := by
  ext Y
  simp only [base,atomos,mem_powerset,mem_image,Finset.subset_image_iff]

theorem brutaExacta (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (r : ℝ) :
    bruta (base s) (lineas s) (camino D) (accion (base s) (camino D))
      (cuentaFila (filas s)) r = brutaHoja D r := by
  funext k h
  have hi : Function.Injective (atomos (s:=s) s) :=
    Finset.image_injective (inyectiva (le_refl s))
  rw [bruta,subfamilias,sum_image hi.injOn,brutaHoja,nivel,parciales,Finset.sum_filter,
    Finset.sum_filter,Finset.smul_sum]
  have hp (a : ℕ) : AnalyticAt ℂ (fun z : ℂ => z^a) 0 := analyticAt_id.pow _
  split_ifs with hh
  · refine sum_congr rfl fun U _ => ?_
    rw [sinCruces,cuenta,monomio hs hf U,jetEscala _ (hp _),jetMonomio]
    by_cases ha : U.card = k <;> by_cases hb : ejesLibres U <;> simp [hh,ha,hb]
  · refine sum_eq_zero fun U _ => ?_
    rw [sinCruces,cuenta,monomio hs hf U,jetEscala _ (hp _),jetMonomio]
    by_cases ha : U.card = k
    · simp [ha,Ne.symm hh]
    · simp [ha]

/-- La misma correspondencia del artículo 6, con su marca y los mismos
grados, se especializa sin una hipótesis adicional de coeficientes. -/
theorem equivalencia (M : Motor s K) (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1)
    (r : ℝ) (N G : ℕ) :
    ReinasUnica.Canon.cotejo M (base s) (lineas s) (filas s) (cols s) (camino D) r N G ↔
      Primitivas M D r N G := by
  have hc := cotejoAislado M (fondo s) (analitica D) r N G
  dsimp only at hc
  rw [brutaExacta hs hf] at hc
  exact hc

end
end ReinasC2Pesos.Torres
