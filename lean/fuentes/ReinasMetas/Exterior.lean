import ReinasDiscos

/-! En el soporte físico se distinguen las cuatro familias por su
índice geométrico. Las columnas sólo se toman sobre las fibras vivas,
incluidas las vacantes. -/
namespace ReinasMetas.Exterior
open Finset Filter Topology ReinasDiscos ReinasCorrespondencia ReinasExtraccion
open ReinasCoste (Fam Tablero idx)
open ReinasUnica ReinasComponentes ReinasRecorte ReinasInserta
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 1550


variable {U : Atomos} {L R C e : Finset ℕ} {s n k l : ℕ}
  {x : Finset ℕ → ℂ → ℂ}

def nombre (n t : ℕ) : Linea :=
  if t < n then (.R,t)
  else if t < 2*n then (.C,(t:ℤ)-n)
  else if t < 4*n then (.D,(t:ℤ)-3*n)
  else (.A,(t:ℤ)-4*n-1)

def indice (n : ℕ) (i : Linea) : ℤ :=
  match i.1 with
  | .R => i.2
  | .C => i.2+n
  | .D => i.2+3*n
  | .A => i.2+4*n+1

theorem recuperaNombre (n t : ℕ) : indice n (nombre n t) = t := by
  unfold nombre
  split_ifs <;> simp only [indice] <;> omega

theorem inyectivo (n : ℕ) : Function.Injective (nombre n) := by
  intro i j h
  have he := congrArg (indice n) h
  rw [recuperaNombre,recuperaNombre] at he
  exact_mod_cast he

def soporte (n : ℕ) (L : Finset ℕ) := L.image (nombre n)

theorem pertenece (n k : ℕ) (L : Finset ℕ) : nombre n k ∈ soporte n L ↔ k ∈ L :=
  by
    unfold soporte
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,h⟩
      exact inyectivo n h ▸ hj
    · exact fun hk => ⟨k,hk,rfl⟩

theorem cardinal (n : ℕ) (L : Finset ℕ) : (soporte n L).card = L.card :=
  card_image_of_injective _ (inyectivo n)

theorem restringe (n : ℕ) (h : R ⊆ L) : soporte n R ⊆ soporte n L :=
  image_mono (nombre n) h

theorem separadas (n : ℕ) (h : Disjoint R C) : Disjoint (soporte n R) (soporte n C) := by
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact disjoint_left.mp h hk ((pertenece _ _ _).mp hi')

def columna (n : ℕ) (e : Finset ℕ) (i : Linea) : ℂ :=
  if i ∈ soporte n e then 1 else 0

theorem leeColumna (n k : ℕ) (e : Finset ℕ) :
    columna n e (nombre n k) = if k ∈ e then 1 else 0 := by
  simp only [columna,pertenece]

theorem fondoActivo (H : FondoAxial U L R C s) :
    FondoAxial (fibrasFila U L) L R C s := by
  refine ⟨H.filas,H.cols,H.separa,H.nr,H.nc,?_,?_,?_⟩
  · intro i hi j hj
    exact mem_filter.mpr ⟨H.pares i hi j hj,insert_subset (H.filas hi)
      (singleton_subset_iff.mpr (H.cols hj))⟩
  · intro i hi hr hc
    exact mem_filter.mpr ⟨H.vac i hi hr hc,singleton_subset_iff.mpr hi⟩
  · intro a ha
    exact H.ejes _ (mem_filter.mp ha).1

theorem sumaFirmada (n : ℕ) (H : FondoAxial U L R C s) (he : e ∈ fibrasFila U L) :
    ∑ i : soporte n L, signoEjes (soporte n L) (soporte n R) (soporte n C) i *
      columna n e i = 0 := by
  let f : Linea → ℂ := fun i =>
    (if i ∈ soporte n R then 1 else if i ∈ soporte n C then -1 else 0) * columna n e i
  change ∑ i : soporte n L, f i = 0
  rw [univ_eq_attach,sum_attach _ f]
  unfold soporte
  rw [sum_image (inyectivo n).injOn]
  have hr (k) (hk : k ∈ R) : k ∉ C := disjoint_left.mp H.separa hk
  have h (k) : f (nombre n k) = (if k ∈ e ∩ R then 1 else 0) -
      (if k ∈ e ∩ C then 1 else 0) := by
    simp only [f,pertenece,leeColumna,mem_inter]
    by_cases h₁ : k ∈ e
    · by_cases h₂ : k ∈ R
      · simp [h₁,h₂,hr k h₂]
      · by_cases h₃ : k ∈ C <;> simp [h₁,h₂,h₃]
    · simp [h₁]
  have hh (B : Finset ℕ) : L.filter (fun k => k ∈ e ∩ B) = e ∩ B := by
    ext k
    exact mem_filter.trans (and_iff_right_of_imp fun hk =>
      (mem_filter.mp he).2 (mem_inter.mp hk).1)
  simp only [h,sum_sub_distrib,← sum_filter,hh,sum_const,(H.ejes _ he).1,sub_self]

def Margen (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) :=
  ∀ k ∈ L, ∑ a ∈ ramaFila U L k, x a z = 1

theorem margenColumnas (n : ℕ) {z : ℂ} (h : Margen U L x z) (i : soporte n L) :
    ∑ a ∈ fibrasFila U L, columna n a i * x a z * columna n a i = 1 := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have hu := h k hk
  rw [ramaFila,sum_filter] at hu
  refine Eq.trans (sum_congr rfl fun a _ => ?_) hu
  by_cases ha : k ∈ a <;> simp [leeColumna,ha]

theorem margenEnCero (H : FondoAxial U L R C s) (hx : OrigenPlano U L R C s x) :
    Margen U L x 0 := by
  intro k hk
  rw [ramaFila,sum_congr rfl (fun a ha => hx a (mem_filter.mp ha).1),
    ← Complex.ofReal_sum,margenOrigen (fondoActivo H) hk,Complex.ofReal_one]

theorem parUnico (hne : k ≠ l) (hk : k ∈ e) (hl : l ∈ e)
    (h : precioOrigen R C s e ≠ 0) :
    e = {k,l} ∧ ((k ∈ R ∧ l ∈ C) ∨ (k ∈ C ∧ l ∈ R)) := by
  rcases precioNoCero h with ⟨i,hi,j,hj,rfl⟩|⟨i,_,_,rfl⟩
  · simp only [mem_insert,mem_singleton] at hk hl
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
    · exact (hne rfl).elim
    · exact ⟨rfl,Or.inl ⟨hi,hj⟩⟩
    · exact ⟨pair_comm _ _,Or.inr ⟨hj,hi⟩⟩
    · exact (hne rfl).elim
  · exact (hne ((mem_singleton.mp hk).trans (mem_singleton.mp hl).symm)).elim

theorem entradaInicial (n : ℕ) (H : FondoAxial U L R C s)
    (hx : OrigenPlano U L R C s x) (hk : k ∈ L) (hl : l ∈ L) :
    (∑ a ∈ fibrasFila U L, columna n a (nombre n k) * x a 0 * columna n a (nombre n l)) =
      (if k = l then 1 else 0) +
      (if (k ∈ R ∧ l ∈ C) ∨ (k ∈ C ∧ l ∈ R) then (s:ℂ)⁻¹ else 0) := by
  by_cases hkl : k = l
  · subst l
    have hd : ¬ ((k ∈ R ∧ k ∈ C) ∨ (k ∈ C ∧ k ∈ R)) := by
      rintro (⟨hr,hc⟩|⟨hc,hr⟩) <;> exact disjoint_left.mp H.separa hr hc
    rw [if_pos rfl,if_neg hd,add_zero]
    exact margenColumnas n (margenEnCero H hx) ⟨nombre n k,(pertenece n k L).mpr hk⟩
  rw [if_neg hkl,zero_add]
  by_cases h : (k ∈ R ∧ l ∈ C) ∨ (k ∈ C ∧ l ∈ R)
  · have ha : ({k,l} : Finset ℕ) ∈ fibrasFila U L ∧ parOrigen R C {k,l} := by
      rcases h with ⟨hr,hc⟩|⟨hc,hr⟩
      · exact ⟨(fondoActivo H).pares k hr l hc,k,hr,l,hc,rfl⟩
      · rw [pair_comm]
        exact ⟨(fondoActivo H).pares l hr k hc,l,hr,k,hc,rfl⟩
    rw [if_pos h,sum_eq_single_of_mem {k,l} ha.1]
    · simp [leeColumna,hx _ ha.1,precioOrigen,ha.2]
    intro a ha he
    by_cases h₁ : k ∈ a
    · by_cases h₂ : l ∈ a
      · have hz : precioOrigen R C s a = 0 := by
          by_contra hh
          exact he (parUnico hkl h₁ h₂ hh).1
        simp [hx _ ha,hz]
      · simp [leeColumna,h₂]
    · simp [leeColumna,h₁]
  · rw [if_neg h]
    apply sum_eq_zero
    intro a ha
    by_cases h₁ : k ∈ a
    · by_cases h₂ : l ∈ a
      · have hz : precioOrigen R C s a = 0 := by
          by_contra hh
          exact h (parUnico hkl h₁ h₂ hh).2
        simp [hx _ ha,hz]
      · simp [leeColumna,h₂]
    · simp [leeColumna,h₁]

theorem fondoGram (n : ℕ) (H : FondoAxial U L R C s) (hx : OrigenPlano U L R C s x) :
    gramCorregida (soporte n L) (soporte n R) (soporte n C) s
      (fibrasFila U L) (columna n) x 0 =
    matrizBase (soporte n L) (soporte n R) (soporte n C) s := by
  apply Matrix.ext
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  have h₀ (t) (h : t ∈ R) (h' : t ∈ C) := disjoint_left.mp H.separa h h'
  simp only [gramCorregida,matrizBase,Matrix.add_apply,Matrix.one_apply,
    proyeccion,proyUno,unidadEjes,signoEjes,mem_union,pertenece,Subtype.mk.injEq,
    (inyectivo n).eq_iff,entradaInicial n H hx hk hl,Complex.ofReal_natCast]
  by_cases h₁ : k ∈ R <;> by_cases h₂ : k ∈ C <;>
    by_cases h₃ : l ∈ R <;> by_cases h₄ : l ∈ C <;>
    first | exact (h₀ k h₁ h₂).elim | exact (h₀ l h₃ h₄).elim |
      simp [h₁,h₂,h₃,h₄,div_eq_mul_inv] <;> ring

section geometria
open ReinasMascara ReinasTrayecto

theorem nombresCasilla (i j : Fin n) :
    soporte n (cuatro i j) =
      {(.R, (i.val:ℤ)), (.C, (j.val:ℤ)), (.D, (i.val:ℤ) - j.val),
        (.A, (i.val:ℤ) + j.val)} := by
  have e₁ : nombre n i.val = (.R, (i.val:ℤ)) := by simp [nombre,i.isLt]
  have e₂ : nombre n (n+j.val) = (.C, (j.val:ℤ)) := by
    simp only [nombre,if_neg (by omega : ¬ n+j.val < n),if_pos (by omega : n+j.val < 2*n)]
    exact Prod.ext rfl (by dsimp; omega)
  have e₃ : nombre n (2*n+(ReinasEnergia.idD i j).val) = (.D, (i.val:ℤ)-j.val) := by
    simp only [nombre,ReinasEnergia.idD]
    split_ifs <;> first | omega | exact Prod.ext rfl (by dsimp; omega)
  have e₄ : nombre n (4*n+(ReinasEnergia.idA i j).val) = (.A, (i.val:ℤ)+j.val) := by
    simp only [nombre,ReinasEnergia.idA]
    split_ifs <;> first | omega | exact Prod.ext rfl (by dsimp; omega)
  simp only [soporte,cuatro,image_insert,image_singleton,e₁,e₂,e₃,e₄]

def paresEn (I : Atomos) (n : ℕ) (i j : Linea) :=
  I.filter (fun a => i ∈ soporte n a ∧ j ∈ soporte n a)

theorem comun {i j : Linea} {a b : Finset ℕ} (hne : i ≠ j)
    (ha : i ∈ soporte n a ∧ j ∈ soporte n a)
    (hb : i ∈ soporte n b ∧ j ∈ soporte n b) : 1 < (a ∩ b).card := by
  have e : soporte n (a ∩ b) = soporte n a ∩ soporte n b := image_inter _ _ (inyectivo n)
  apply lt_of_not_ge
  intro h
  rw [← cardinal n,e] at h
  exact hne (card_le_one.mp h i (mem_inter.mpr ⟨ha.1,hb.1⟩) j (mem_inter.mpr ⟨ha.2,hb.2⟩))

theorem pocas {i j : Linea} {D : Finset ℕ}
    (hU : U ⊆ catalogo n D) (hne : i ≠ j) :
    (paresEn U n i j).card ≤ 2 := by
  let P := paresEn U n i j
  have h₁ : (P.filter (fun a => a.card ≤ 2)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have h := comun (n:=n) (a:=a) (b:=b) hne (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact (eq_of_subset_of_card_le inter_subset_left (by omega : a.card ≤ (a ∩ b).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega))
  have hq (a : Finset ℕ) (ha : a ∈ P) (hc : ¬ a.card ≤ 2) :
      ∃ u v : Fin n, a = cuatro u v := by
    rcases enCatalogo.mp (hU (mem_filter.mp ha).1) with h|⟨u,_,v,_,rfl⟩
    · rcases (memAtomo.mp h).2 with h|⟨_,_,_,rfl⟩
      · exact h
      · simp at hc
    · exact (hc ((card_insert_le _ _).trans (by simp))).elim
  have h₂ : (P.filter (fun a => ¬ a.card ≤ 2)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have h := comun (n:=n) (a:=a) (b:=b) hne (mem_filter.mp ha).2 (mem_filter.mp hb).2
    obtain ⟨u,v,rfl⟩ := hq _ ha ha'
    obtain ⟨u',v',rfl⟩ := hq _ hb hb'
    have e : (u,v) = (u',v') := by
      by_contra hne'
      exact not_le_of_gt h (encuentro _ _ _ _ hne')
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  change P.card ≤ 2
  rw [← filter_card_add_filter_neg_card_eq_card (fun a : Finset ℕ => a.card ≤ 2)]
  exact Nat.add_le_add h₁ h₂

end geometria

end
end ReinasMetas.Exterior
