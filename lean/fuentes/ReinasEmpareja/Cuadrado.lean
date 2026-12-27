import ReinasEmpareja.Axial

/-! Contracción de los dos factores lineales del Gram en el ciclo de longitud
dos. Se trabaja con productos bilineales, sin conjugación. -/
namespace ReinasEmpareja.Cuadrado
open Finset ReinasInserta ReinasExtraccion ReinasCorrespondencia ReinasDiscos
open ReinasFibras.Insercion ReinasMetas.Exterior ReinasRefina ReinasRamas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2000

variable {n s J p : ℕ} {L R C D : Finset ℕ} {B b K r : ℝ}
    {w x : Finset ℕ → ℂ → ℂ} {U : Atomos}

def H (n : ℕ) (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (i j : Linea) : ℂ :=
  ∑ a ∈ fibrasFila U L, deriv (columnasGram (columna n) x i j a) 0

theorem simetria (n : ℕ) (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (i j : Linea) : H n U L x i j = H n U L x j i := by
  unfold H
  refine sum_congr rfl fun a _ => ?_
  have he : columnasGram (columna n) x i j a = columnasGram (columna n) x j i a := by
    funext z
    by_cases h : i = j
    · rw [h]
    · simp only [columnasGram,if_neg h,if_neg (Ne.symm h)]
      ring
  rw [he]

/-- Al reponer la diagonal eliminada en la construcción de paquetes,
la suma adicional es la derivada de un margen constante. -/
theorem entrada (n k j : ℕ) (hm : Pares.proyecta U L (dx x 0) k = 0) :
    H n U L x (nombre n k) (nombre n j) =
      ∑ a ∈ fibrasFila U L, if j ∈ a then (if k ∈ a then dx x 0 a else 0) else 0 := by
  have gram (a : Finset ℕ) :
      columnasGram (columna n) x (nombre n k) (nombre n j) a =
        (fun z => if nombre n k = nombre n j then 0
          else columna n a (nombre n k) * x a z * columna n a (nombre n j)) := rfl
  have cero : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
  unfold H
  by_cases e : k = j
  · subst j
    have g (a : Finset ℕ) :
        columnasGram (columna n) x (nombre n k) (nombre n k) a = fun _ => 0 := by
      funext z
      simp [columnasGram]
    simp only [g,cero,sum_const_zero]
    refine hm.symm.trans ?_
    unfold Pares.proyecta
    refine sum_congr rfl fun a _ => ?_
    by_cases h : k ∈ a <;> simp [h]
  refine sum_congr rfl fun a _ => ?_
  have hn : nombre n k ≠ nombre n j := (inyectivo n).ne e
  by_cases hk : k ∈ a <;> by_cases hj : j ∈ a <;>
    simp [gram,hn,ReinasMetas.Exterior.leeColumna,hk,hj,cero,dx]

theorem sobreEje (n k : ℕ) (R : Finset ℕ) (hm : Pares.proyecta U L (dx x 0) k = 0) :
    ∑ i ∈ soporte n R, H n U L x (nombre n k) i =
      Pares.proyecta U L (Pares.seleccion R (dx x 0)) k := by
  unfold soporte
  rw [sum_image (inyectivo n).injOn]
  simp only [entrada n k _ hm]
  rw [sum_comm]
  unfold Pares.proyecta
  refine sum_congr rfl fun a _ => ?_
  have hf : R.filter (fun j => j ∈ a) = a ∩ R := by ext j; simp [and_comm]
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul]
  by_cases h : k ∈ a <;> simp [Pares.seleccion,h]

section
variable {A E S : Finset Linea} {v : ℂ}

theorem separa (ha : A ⊆ S) (he : E ⊆ S) (hd : Disjoint A E)
    (z : Linea → ℂ) (a e : ℂ) :
    (∑ i ∈ S, (if i ∈ A then a else if i ∈ E then e else 0) * z i) =
      a * (∑ i ∈ A, z i) + e * (∑ i ∈ E, z i) := by
  have hA : S.filter (fun i => i ∈ A) = A := by
    ext i; exact mem_filter.trans (and_iff_right_of_imp (fun hi => ha hi))
  have hE : S.filter (fun i => i ∈ E) = E := by
    ext i; exact mem_filter.trans (and_iff_right_of_imp (fun hi => he hi))
  calc
    _ = ∑ i ∈ S, ((if i ∈ A then a * z i else 0) + (if i ∈ E then e * z i else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ A
      · simp [h,disjoint_left.mp hd h]
      by_cases h' : i ∈ E <;> simp [h,h']
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,← sum_filter,hA,hE,mul_sum,mul_sum]

/-- Los dos vectores constantes axiales tienen la misma proyección.
El núcleo de torres da entonces el cuadrado de esa proyección. -/
theorem contrae (hs : 0 < s) (ha : A ⊆ S) (he : E ⊆ S) (hd : Disjoint A E)
    (z : Linea → ℂ) (hA : ∑ i ∈ A, z i = v) (hE : ∑ i ∈ E, z i = v) :
    (s:ℂ) * (∑ i ∈ S, ∑ j ∈ S, (dTorres A E (s:ℝ) i j : ℂ) * z j * z i) = v^2 := by
  let y := ((3/(4*(s:ℝ)):ℝ):ℂ) * v + ((-(1/(4*(s:ℝ))):ℝ):ℂ) * v
  have fila (P Q : Finset Linea) (hp : P ⊆ S) (hq : Q ⊆ S) (ht : Disjoint P Q)
      (hP : ∑ i ∈ P, z i = v) (hQ : ∑ i ∈ Q, z i = v) :
      (∑ j ∈ S, (filaT P Q (s:ℝ) j : ℂ) * z j) = y := by
    simp only [filaT,apply_ite Complex.ofReal,Complex.ofReal_zero]
    rw [separa hp hq ht,hP,hQ]
  have h (i : Linea) :
      (∑ j ∈ S, (dTorres A E (s:ℝ) i j : ℂ) * z j * z i) =
      (if i ∈ A then y else if i ∈ E then y else 0) * z i := by
    rw [← sum_mul]
    by_cases h₁ : i ∈ A
    · simp only [dTorres,if_pos h₁,fila A E ha he hd hA hE]
    by_cases h₂ : i ∈ E
    · simp only [dTorres,if_neg h₁,if_pos h₂,fila E A he ha hd.symm hE hA]
    simp [dTorres,h₁,h₂]
  rw [sum_congr rfl (fun i _ => h i),separa ha he hd,hA,hE]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold y
  push_cast
  field_simp
  ring

end

theorem fisico (Y : DatosRama n s J p b B K r D L R C w) :
    let U := catalogo n D
    let G := H n U L (viva L Y.x)
    (s:ℂ) * (∑ i ∈ soporte n L, ∑ j ∈ soporte n L, ∑ k ∈ soporte n L,
      (dTorres (soporte n R) (soporte n C) (s:ℝ) i j : ℂ) * G j k * G k i) =
      Pares.cuadrado U L R (dx (viva L Y.x) 0) := by
  intro U G
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  let F (i j k : Linea) := (dTorres A E (s:ℝ) i j : ℂ) * G j k * G k i
  have cambia (i : Linea) :
      (∑ j ∈ S, ∑ k ∈ S, F i j k) = ∑ k ∈ S, ∑ j ∈ S, F i j k := sum_comm
  change (s:ℂ) * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k) = _
  rw [sum_congr rfl (fun i _ => cambia i),sum_comm,mul_sum]
  unfold S soporte Pares.cuadrado
  rw [sum_image (inyectivo n).injOn]
  refine sum_congr rfl fun k hk => ?_
  let u := dx (viva L Y.x) 0
  have hm : Pares.proyecta U L u k = 0 := Margenes.derivada Y hk
  have hr := sobreEje (x:=viva L Y.x) n k R hm
  have hc := sobreEje (x:=viva L Y.x) n k C hm
  have hv : Pares.proyecta U L (Pares.seleccion C u) k =
      Pares.proyecta U L (Pares.seleccion R u) k := by
    unfold Pares.proyecta Pares.seleccion
    refine sum_congr rfl fun a ha => ?_
    rw [(Y.H.ejes a ha).1]
  refine Eq.trans ?_ (contrae Y.hs (ReinasMetas.Exterior.restringe n Y.H.filas)
    (ReinasMetas.Exterior.restringe n Y.H.cols)
    (separadas n Y.H.separa) (G (nombre n k)) hr (hc.trans hv))
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold F A E G
  rw [simetria n U L (viva L Y.x) j (nombre n k)]

/-! Normalización del segundo miembro en (2,1). Los sumandos que siguen
son una expresión en contactos entre dos átomos. La identificación de
las aperturas de las redes con estos sumandos requiere una biyección
adicional que respete las multiplicidades y los signos. -/

def contactos (a e : Finset ℕ) :=
  (a ∩ e).powerset.filter (fun M => 2 ≤ M.card)

def axiales (R C M : Finset ℕ) := (M ∩ R).card + (M ∩ C).card

/-- Los tres sumandos corresponden a cero, uno y dos extremos axiales
adicionales. Las correcciones cruzadas distinguen las dos familias. -/
def pesoVacio (m : ℕ) : ℂ :=
  ((m:ℂ) * (3*(3/4) - 2*(3/8)) - (if m = 2 then 1 else 0)) +
  2*(2-(m:ℂ)) * (3/4 - 3/8 - (m:ℂ)/2) +
  ((2-(m:ℂ))*(3/4) - (if m = 0 then 1 else 0))

/-- Las dos posiciones de la marca distinguen una dirección exterior
al contacto y una dirección ya presente entre los dos átomos. -/
def pesoMarca (m : ℕ) : ℂ :=
  2*(2-(m:ℂ)) * (-(1/2) + 1/4) - (m:ℂ)*2 * (1/2 - 1/4)

theorem pesos (m : ℕ) (hm : m ≤ 2) : pesoVacio m = 2 ∧ pesoMarca m = -1 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h|h|h <;>
    subst m <;> norm_num [pesoVacio,pesoMarca]

theorem binomio (a e : Finset ℕ) :
    (∑ M ∈ contactos a e, (-1:ℂ)^M.card) = (((a ∩ e).card - 1 : ℕ) : ℂ) := by
  let S := a ∩ e
  change (∑ M ∈ S.powerset with 2 ≤ M.card, (-1:ℂ)^M.card) = ((S.card - 1 : ℕ) : ℂ)
  by_cases hs : S.card = 0
  · rw [sum_filter,card_eq_zero.mp hs]
    simp
  have ht : (∑ M ∈ S.powerset, (-1:ℂ)^M.card) = 0 := by
    simpa only [one_pow,mul_one,neg_add_cancel,zero_pow hs] using
      sum_pow_mul_eq_add_pow (-1:ℂ) 1 S
  have h₀ : (∑ M ∈ S.powerset, if M.card = 0 then (1:ℂ) else 0) = 1 := by
    rw [← sum_filter,← powersetCard_eq_filter,sum_const,card_powersetCard]
    simp
  have h₁ : (∑ M ∈ S.powerset, if M.card = 1 then (1:ℂ) else 0) = (S.card:ℂ) := by
    rw [← sum_filter,← powersetCard_eq_filter,sum_const,card_powersetCard]
    simp
  rw [sum_filter]
  calc
    _ = ∑ M ∈ S.powerset, ((-1:ℂ)^M.card + (if M.card = 1 then 1 else 0) -
        (if M.card = 0 then 1 else 0)) := by
      refine sum_congr rfl fun M _ => ?_
      rcases (show M.card = 0 ∨ M.card = 1 ∨ 2 ≤ M.card by omega) with h|h|h
      · simp [h]
      · simp [h]
      · rw [if_pos h,if_neg (by omega : M.card ≠ 1),if_neg (by omega : M.card ≠ 0),
          add_zero,sub_zero]
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,ht,h₁,h₀,Nat.cast_sub (by omega : 1 ≤ S.card)]
      simp

def suma (U : Atomos) (L R C : Finset ℕ) (u : Finset ℕ → ℂ) (P : ℕ → ℂ) :=
  ∑ a ∈ fibrasFila U L, ∑ e ∈ fibrasFila U L,
    (∑ M ∈ contactos a e, (-1:ℂ)^M.card * P (axiales R C M)) * u a * u e

theorem sumaFija (h : FondoAxial U L R C s) (u : Finset ℕ → ℂ)
    (P : ℕ → ℂ) (z : ℂ) (hp : ∀ m ≤ 2, P m = z) :
    suma U L R C u P = z * Pares.sobrante U L u := by
  unfold suma Pares.sobrante
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨heq,hle⟩ := h.ejes a ha
  have lim (M) (hM : M ∈ contactos a e) : axiales R C M ≤ 2 := by
    have hsub : M ⊆ a := (mem_powerset.mp (mem_filter.mp hM).1).trans inter_subset_left
    have hr : (M ∩ R).card ≤ (a ∩ R).card :=
      card_le_card (inter_subset_inter hsub (Subset.refl _))
    have hc : (M ∩ C).card ≤ (a ∩ C).card :=
      card_le_card (inter_subset_inter hsub (Subset.refl _))
    unfold axiales
    omega
  have he : (∑ M ∈ contactos a e, (-1:ℂ)^M.card * P (axiales R C M)) =
      (∑ M ∈ contactos a e, (-1:ℂ)^M.card) * z := by
    rw [sum_mul]
    refine sum_congr rfl fun M hM => ?_
    rw [hp _ (lim M hM)]
  rw [he,binomio]
  ring

theorem normaliza (h : FondoAxial U L R C s) (u : Finset ℕ → ℂ) :
    suma U L R C u pesoVacio = 2 * Pares.sobrante U L u ∧
    suma U L R C u pesoMarca = -Pares.sobrante U L u := by
  refine ⟨sumaFija h u pesoVacio 2 (fun m hm => (pesos m hm).1),?_⟩
  rw [sumaFija h u pesoMarca (-1) (fun m hm => (pesos m hm).2),neg_one_mul]

end
end ReinasEmpareja.Cuadrado
