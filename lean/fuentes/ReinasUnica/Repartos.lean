import ReinasUnica.Caminos

/-! Reparto global de los nombres de Taylor entre puertos ordenados.
Los nombres son distintos. Las etiquetas matriciales, que se suman
después, pueden coincidir entre aristas y con los dos terminales. -/
namespace ReinasUnica
noncomputable section
open Finset ReinasMarca
open scoped Classical
set_option maxHeartbeats 500000

section
variable {E : Type} (m : E → ℕ)

abbrev Nombre := Σ e, Fin (m e)
abbrev Internas := ∀ e, Equiv.Perm (Fin (m e))

def reparteNombre (σ : Equiv.Perm (Nombre m)) : Nombre m → E :=
  fun x => (σ x).1

/-- Una permutación de los nombres que deja su arista de destino
invariante. No hay identificaciones adicionales de puertos. -/
abbrev Estables := {σ : Equiv.Perm (Nombre m) // ∀ x, (σ x).1 = x.1}

def interno (σ : Estables m) (e : E) (x : Fin (m e)) : Fin (m e) :=
  cast (congrArg (fun u => Fin (m u)) (σ.property ⟨e,x⟩)) (σ.val ⟨e,x⟩).2

theorem recupera (σ : Estables m) (e : E) (x : Fin (m e)) :
    (⟨e, interno m σ e x⟩ : Nombre m) = σ.val ⟨e,x⟩ :=
  Sigma.ext (σ.property ⟨e,x⟩).symm (cast_heq _ _)

theorem internoInyectivo (σ : Estables m) (e : E) : Function.Injective (interno m σ e) := by
  intro x y h
  have he := congrArg (@Sigma.mk E (fun e => Fin (m e)) e) h
  rw [recupera,recupera] at he
  exact eq_of_heq (Sigma.mk.inj (σ.val.injective he)).2

def renombra : Internas m ≃ Estables m where
  toFun F := ⟨Equiv.sigmaCongrRight F, fun _ => rfl⟩
  invFun σ e := Equiv.ofBijective (interno m σ e)
    ⟨internoInyectivo m σ e,Finite.surjective_of_injective (internoInyectivo m σ e)⟩
  left_inv F := by
    funext e
    apply Equiv.ext
    intro x
    rfl
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨e,x⟩
    exact recupera m σ e x

def fibraNombres (σ : Equiv.Perm (Nombre m)) :
    {τ : Equiv.Perm (Nombre m) // reparteNombre m τ = reparteNombre m σ} ≃ Estables m where
  toFun τ := ⟨σ.symm.trans τ.val, fun x => by
    change (τ.val (σ.symm x)).1 = _
    have hh : (τ.val (σ.symm x)).1 = (σ (σ.symm x)).1 := congrFun τ.property _
    rw [hh,Equiv.apply_symm_apply]⟩
  invFun γ := ⟨σ.trans γ.val, funext fun x => γ.property (σ x)⟩
  left_inv τ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change τ.val (σ.symm (σ x)) = τ.val x
    rw [Equiv.symm_apply_apply]
  right_inv γ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change γ.val (σ (σ.symm x)) = γ.val x
    rw [Equiv.apply_symm_apply]

variable [Fintype E] [DecidableEq E]

def repartos : Finset (Nombre m → E) := univ.image (reparteNombre m)

theorem fibraFactorial (p : Nombre m → E) (hp : p ∈ repartos m) :
    #{σ : Equiv.Perm (Nombre m) | reparteNombre m σ = p} = ∏ e, (m e).factorial := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hp
  rw [← Fintype.card_subtype, Fintype.card_congr (fibraNombres m σ),
    ← Fintype.card_congr (renombra m)]
  simp only [Internas,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin]

theorem cuentaRepartos :
    (repartos m).card * (∏ e, (m e).factorial) = (∑ e, m e).factorial := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := repartos m) (g := reparteNombre m)
    (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at h
  calc
    _ = ∑ _ ∈ repartos m, ∏ e, (m e).factorial := by simp
    _ = ∑ p ∈ repartos m, #{σ : Equiv.Perm (Nombre m) | reparteNombre m σ = p} :=
      sum_congr rfl fun p hp => (fibraFactorial m p hp).symm
    _ = _ := h.trans (by simp only [Fintype.card_perm,Nombre,Fintype.card_sigma,Fintype.card_fin])

theorem cuentaSimultanea :
    (repartos m).card * Fintype.card (∀ e, Abierto (m e)) =
      2^(∑ e, m e) * (∑ e, m e).factorial := by
  rw [Fintype.card_pi]
  simp_rw [cuentaAbiertos]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← cuentaRepartos]
  ring

/-- La etiqueta p expresa un reparto de nombres, no una asignación de
líneas. Los pesos dependen de las asignaciones de líneas u. -/
theorem aperturasSimultaneas {κ : E → Type} [∀ e, Fintype (κ e)]
    (w : ∀ e, Abierto (m e) → κ e → ℂ) (F : E → ℂ)
    (h : ∀ e C, (∑ u, w e C u) = F e) :
    (∑ _ ∈ repartos m, ∑ C : ∀ e, Abierto (m e), ∑ u : ∀ e, κ e, ∏ e, w e (C e) (u e)) /
      ((2:ℂ)^(∑ e, m e) * ((∑ e, m e).factorial:ℂ)) = ∏ e, F e := by
  have hc (C : ∀ e, Abierto (m e)) :
      (∑ u : ∀ e, κ e, ∏ e, w e (C e) (u e)) = ∏ e, F e := by
    rw [← Fintype.prod_sum (fun e u => w e (C e) u)]
    exact prod_congr rfl fun e _ => h e (C e)
  have hf : ((∑ e, m e).factorial:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (∑ e, m e)).ne'
  have hq : (2:ℂ)^(∑ e, m e) * ((∑ e, m e).factorial:ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hf
  simp_rw [hc]
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_assoc, ← Nat.cast_mul, cuentaSimultanea]
  push_cast
  exact mul_div_cancel_left₀ _ hq

/-- No hay restricción de inyectividad de los extremos a,b ni entre
dos nombres en distintas cadenas. Se incluyen las longitudes cero.
La parte elemental y el signo de una arista completa se encuentran en
aristaPorEmparejamientos. -/
theorem matrizSimultanea {ι : Type} [Fintype ι] [DecidableEq ι]
    (P D : Matrix ι ι ℂ) (a b : E → ι) :
    (∑ _ ∈ repartos m, ∑ C : ∀ e, Abierto (m e),
      ∑ u : ∀ e, PuertoDoble (m e) → ι, ∏ e, pesoAbierto P D (a e) (b e) (C e) (u e)) /
      ((2:ℂ)^(∑ e, m e) * ((∑ e, m e).factorial:ℂ)) =
      ∏ e, ((P*D)^(m e) * P) (a e) (b e) := by
  exact aperturasSimultaneas (κ := fun e => PuertoDoble (m e) → ι) m
    (fun e => pesoAbierto P D (a e) (b e)) _ (fun e => pesoPorRecorrido P D (a e) (b e))

end

section
open ReinasCorrespondencia ReinasExtraccion

/-- El caso cero de una arista de campo es el campo elemental.
No se le asigna otra etiqueta de línea. -/
def Etiqueta (ι : Type) : ℕ → Type
  | 0 => Unit
  | l+1 => PuertoDoble (l+1) → ι

instance tipoEtiqueta (ι : Type) [Fintype ι] : ∀ k, Fintype (Etiqueta ι k)
  | 0 => inferInstanceAs (Fintype Unit)
  | l+1 => inferInstanceAs (Fintype (PuertoDoble (l+1) → ι))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cargaL (P D : Matrix ι ι ℂ) (w : ℂ) (a b : ι) :
    ∀ k, Abierto k → Etiqueta ι k → ℂ
  | 0, _, _ => w
  | l+1, C, u => (-1:ℂ)^l * pesoAbierto P D a b C u

def terminoL (P D : Matrix ι ι ℂ) (w : ℂ) (a b : ι) : ℕ → ℂ
  | 0 => w
  | l+1 => (-1:ℂ)^l * ((P*D)^(l+1) * P) a b

theorem pasaLongitud (P D : Matrix ι ι ℂ) (w : ℂ) (a b : ι) (k : ℕ) (C : Abierto k) :
    (∑ u : Etiqueta ι k, cargaL P D w a b k C u) = terminoL P D w a b k := by
  cases k with
  | zero => exact show (∑ _ : Unit, w) = w by simp
  | succ l =>
    change (∑ u : PuertoDoble (l+1) → ι, (-1:ℂ)^l * pesoAbierto P D a b C u) =
      (-1:ℂ)^l * ((P*D)^(l+1) * P) a b
    rw [← mul_sum, pesoPorRecorrido]
end

theorem sumaLongitudes (S : Finset Linea) (F : MatPaq) {B H : MatPaq}
    (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) (i j : S) :
    valorArista S F β δ L z t i j =
      ∑ k : Fin (L+1), terminoL (matrizDe S (valorB β t)) (matrizDe S (valorH δ z))
        (totalPaq (F i j)*t) i j k.val := by
  rw [aristaPorEmparejamientos, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, terminoL]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  rw [factorAbierto (ι := ↥S) (matrizDe S (valorB β t)) (matrizDe S (valorH δ z)) (l.val+1) i j]

/-- Las aperturas de todas las aristas del producto se hacen a la vez,
sin hacer inyectivas las líneas ni los terminales. -/
theorem productoAristas {E : Type} [Fintype E] [DecidableEq E] (S : Finset Linea)
    (F : MatPaq) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (z t : ℂ) (a b : E → S) :
    (∏ e, valorArista S F β δ L z t (a e) (b e)) =
    ∑ m : E → Fin (L+1),
      (∑ _ ∈ repartos (fun e => (m e).val), ∑ C : ∀ e, Abierto (m e).val,
        ∑ u : ∀ e, Etiqueta (↥S) (m e).val, ∏ e,
          cargaL (matrizDe S (valorB β t)) (matrizDe S (valorH δ z))
          (totalPaq (F (a e) (b e))*t) (a e) (b e) (m e).val (C e) (u e)) /
      ((2:ℂ)^(∑ e, (m e).val) * ((∑ e, (m e).val).factorial:ℂ)) := by
  have h (e : E) := sumaLongitudes S F β δ L z t (a e) (b e)
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro m _
  symm
  exact aperturasSimultaneas (κ := fun e => Etiqueta (↥S) (m e).val) (fun e => (m e).val)
    (fun e => cargaL (matrizDe S (valorB β t)) (matrizDe S (valorH δ z))
      (totalPaq (F (a e) (b e))*t) (a e) (b e) (m e).val) _
    (fun e => pasaLongitud (ι := ↥S) (matrizDe S (valorB β t)) (matrizDe S (valorH δ z))
      (totalPaq (F (a e) (b e))*t) (a e) (b e) (m e).val)

end
end
end ReinasUnica
