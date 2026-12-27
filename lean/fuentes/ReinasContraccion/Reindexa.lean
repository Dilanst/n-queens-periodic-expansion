import ReinasContraccion.Vacio

/-! Cambio de las variables de exceso y longitud a grado por parejas.
Cada composición se toma con su peso original, aun en el grado cero. -/
namespace ReinasContraccion.Reindexa
open Finset ReinasCatalogo ReinasCatalogo.Piernas ReinasCatalogo.Masa
open ReinasTransferencias ReinasNudos
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 2600000
set_option maxRecDepth 2800

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

def aporte (j p : ℕ) (c : Composition (2*p)) :=
  ∑ f ∈ etiquetas (Lado k) c.length, Wick.pondera c.length p c f *
    Wick.cuenta Y (Wick.escalar Y) j (fun i => f (c.index i)) p univ

def grupo (j p v : ℕ) := ∑ c ∈ grados p v, aporte Y j p c

theorem inicial (j : ℕ) :
    Wick.finito Y (Wick.escalar Y) j = Wick.escalar Y j +
      ∑ a ∈ range (j-2), ∑ b ∈ range (2*(a+1)), grupo Y j (b+1+(a+1)) (b+1) := by
  unfold Wick.finito grupo aporte
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c hc => sum_congr rfl fun f _ => ?_
  rw [(mem_filter.mp hc).2.1]

theorem soporte {j p v : ℕ} (hv : 0 < v) (h : grupo Y j p v ≠ 0) :
    p ≤ j ∧ 3*v ≤ 2*p ∧ p+2 ≤ j+v := by
  by_contra he
  apply h
  refine sum_eq_zero fun c hc => ?_
  have hp := longitud hc
  refine sum_eq_zero fun f _ => ?_
  by_cases hj : j < p
  · rw [Vacio.ordinario Y _ hj,mul_zero]
  · have hx : j+v < p+2 := by omega
    rw [Vacio.exceso Y hv hx c hc f,mul_zero]

abbrev Par := Sigma (fun _ : ℕ => ℕ)

def cambio (x : Par) : Par := ⟨x.2+1+(x.1+1),x.2+1⟩

theorem inyectivo : Function.Injective cambio := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  have h₁ := congrArg (fun z : Par => z.1) h
  have h₂ := congrArg (fun z : Par => z.2) h
  dsimp [cambio] at h₁ h₂
  obtain ⟨rfl,rfl⟩ : a = a' ∧ b = b' := by omega
  rfl

/-- El cambio de variables es biyectivo en el soporte de la suma. -/
theorem rectangulo (j : ℕ) :
    (∑ a ∈ range (j-2), ∑ b ∈ range (2*(a+1)), grupo Y j (b+1+(a+1)) (b+1)) =
      ∑ p ∈ range (j+1), ∑ v ∈ Icc 1 p, grupo Y j p v := by
  rw [sum_sigma' (σ := fun _ => ℕ) (range (j-2)) (fun a => range (2*(a+1)))
      (fun a b => grupo Y j (b+1+(a+1)) (b+1)),
    sum_sigma' (σ := fun _ => ℕ) (range (j+1)) (fun p => Icc 1 p) (grupo Y j)]
  refine sum_bij_ne_zero (fun x _ _ => cambio x) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · rintro ⟨a,b⟩ _ hn
    change grupo Y j (b+1+(a+1)) (b+1) ≠ 0 at hn
    have hh := soporte Y (Nat.succ_pos b) hn
    simp only [cambio,mem_sigma,mem_range,mem_Icc]
    omega
  · exact fun _ _ _ _ _ _ h => inyectivo h
  · rintro ⟨p,v⟩ hu hn
    change grupo Y j p v ≠ 0 at hn
    have hv : 0 < v := (mem_Icc.mp (mem_sigma.mp hu).2).1
    obtain ⟨h₁,h₂,h₃⟩ := soporte Y hv hn
    let x : Par := ⟨p-v-1,v-1⟩
    have he : cambio x = ⟨p,v⟩ := by
      dsimp [cambio,x]
      rw [show v-1+1 = v by omega,show v+(p-v-1+1) = p by omega]
    refine ⟨x,?_,?_,he⟩
    · simp only [x,mem_sigma,mem_range]
      omega
    · change grupo Y j (cambio x).1 (cambio x).2 ≠ 0
      rw [he]
      exact hn

theorem parCorto {p : ℕ} (j : ℕ) (c : Composition (2*p))
    (h : ¬ ∀ i, 3 ≤ c.blocksFun i) : aporte Y j p c = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have ht := c.one_le_blocksFun i
  have hz : coef (c.blocksFun i) = 0 := by
    rcases (show c.blocksFun i = 1 ∨ c.blocksFun i = 2 by omega) with he|he <;>
      rw [he,coef]
  refine sum_eq_zero fun f _ => ?_
  have hw : vertice (fun _ : Lado k => (1:ℂ)) c f = 0 := by
    unfold vertice
    apply prod_eq_zero (mem_univ i)
    simp [hz]
  rw [Wick.pondera,hw,mul_zero,zero_mul]

def todas (j p : ℕ) := ∑ c : Composition (2*p), aporte Y j p c

theorem positivas (j : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ v ∈ Icc 1 p, grupo Y j p v = todas Y j p := by
  simp only [grupo,todas,grados,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : ∀ i, 3 ≤ c.blocksFun i
  · have hc : c ∈ grados p c.length := mem_filter.mpr ⟨mem_univ _,rfl,h⟩
    have h₁ := longitud hc
    have h₂ := c.length_pos_iff.mpr (by omega)
    have hm : c.length ∈ Icc 1 p := mem_Icc.mpr (by omega)
    have he : c.length = c.length ∧ ∀ i, 3 ≤ c.blocksFun i := ⟨rfl,h⟩
    rw [sum_eq_single_of_mem _ hm,if_pos he]
    exact fun v _ hv => if_neg (fun he => hv he.1.symm)
  · simp [parCorto Y j c h]

/-- En el grado cero sólo hay una composición y una aplicación de etiquetas.
El factorial vacío y los coeficientes vacíos valen uno. -/
theorem vacia (j : ℕ) : todas Y j 0 = Wick.escalar Y j := by
  have h (c : Composition (2*0)) : aporte Y j 0 c = Wick.escalar Y j := by
    have hc : c.length = 0 := c.length_eq_zero.mpr (by decide)
    have hw (f : Fin c.length → Lado k) : Wick.pondera c.length 0 c f = 1 := by
      have he : (univ : Finset (Fin c.length)) = ∅ := card_eq_zero.mp (by simp [hc])
      unfold Wick.pondera vertice
      rw [he,prod_empty,hc]
      simp
    have hg (f : Fin c.length → Lado k) :
        Wick.cuenta Y (Wick.escalar Y) j (fun i => f (c.index i)) 0 univ = Wick.escalar Y j := by
      cases j <;> rw [Wick.cuenta]
    have hi : etiquetas (Lado k) 0 = univ := by
      ext f
      rw [Wick.numeracion]
      exact iff_of_true (by intro i; exact Fin.elim0 i) (mem_univ _)
    unfold aporte
    simp_rw [hw,hg,one_mul]
    rw [sum_const,hc,hi,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_smul]
  unfold todas
  simp_rw [h]
  rw [sum_const,card_univ,composition_card]
  simp

/-- Suma uniforme en p, sin recorte por exceso y sin condiciones sobre
las composiciones. El grado cero ya incluye el vacío. -/
theorem uniforme (j : ℕ) :
    Wick.finito Y (Wick.escalar Y) j = ∑ p ∈ range (j+1), todas Y j p := by
  rw [inicial,rectangulo]
  have h0 : 0 ∈ range (j+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ h0,← add_sum_erase _ (todas Y j) h0,vacia]
  have hz : Icc 1 (0:ℕ) = ∅ := Icc_eq_empty_of_lt (by decide)
  rw [hz,sum_empty,zero_add]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  exact positivas Y j (Nat.pos_of_ne_zero (mem_erase.mp hp).1)

theorem precio (j : ℕ) :
    Matriz.precio Y j = ∑ p ∈ range (j+1), todas Y j p := by
  rw [Wick.algebraico,uniforme]

end Trabajo
end
end ReinasContraccion.Reindexa
