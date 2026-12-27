import ReinasNexos.Cola

/-! Las piezas conexas para las oblicuas se estiman con la ley exacta
de prescripciones y la cuenta de árboles ya verificada para la máscara. -/
namespace ReinasNexos.Conexas
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Local (Sitio Cotas)
open ReinasRamas.Perdidas (diferenciaInserta)
open Factores (valor lista)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {s : ℕ} {C K α : ℝ} {A U : Finset (Sitio s)} {Γ : Finset (Finset (Sitio s))}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P v : Finset (Sitio s) → ℝ}

theorem amplia (hc : Bosque.conexa D U) : Bosque.conexa (Vecinos.incompatible D) U := by
  intro T ht hn he
  obtain ⟨a,ha,b,hb,h⟩ := hc T ht hn he
  exact ⟨a,ha,b,hb,Or.inr (Or.inr h)⟩

theorem exacta (h : Cotas A D M P C K α)
    (hf : ∀ S ⊆ A, valor (Vecinos.incompatible D) v (lista A) S =
      activaMenor M (Oblicuas.legal D) S)
    (hu : U ⊆ A) (hn : U.Nonempty) (hc : Bosque.conexa D U) :
    v U = diferenciaActiva (Oblicuas.legal D) U * P U :=
  (Factores.conexa hf hu hn (amplia hc)).trans
    ((h.activacion (Oblicuas.legal D) (Oblicuas.vacio D)).2 U)

theorem mayorante (h : Cotas A D M P C K α)
    (hf : ∀ S ⊆ A, valor (Vecinos.incompatible D) v (lista A) S =
      activaMenor M (Oblicuas.legal D) S)
    (hu : U ⊆ A) (hn : U.Nonempty) (hc : Bosque.conexa D U) :
    Cola.cargo v U ≤ (Polimeros.escala K 1/s)^U.card := by
  rw [Cola.cargo,exacta h hf hu hn hc,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Oblicuas.cota D U) (h.todas U)
    (abs_nonneg _) (by positivity)) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow]
  apply le_of_eq
  congr 1
  unfold Polimeros.escala
  ring

theorem unitaria {κ : Type} (R : κ → κ → Prop) (i : κ) :
    diferenciaActiva (Oblicuas.legal R) {i} = 0 := by
  rw [show ({i} : Finset κ) = insert i ∅ by rfl,diferenciaInserta (not_mem_empty i)]
  simp [diferenciaActiva,Oblicuas.sola,Oblicuas.vacio]

theorem sola (h : Cotas A D M P C K α)
    (hf : ∀ S ⊆ A, valor (Vecinos.incompatible D) v (lista A) S =
      activaMenor M (Oblicuas.legal D) S)
    (hu : U ⊆ A) (hn : U.Nonempty) (hc : Bosque.conexa D U)
    (h1 : U.card = 1) : Cola.cargo v U = 0 := by
  rw [Cola.cargo,exacta h hf hu hn hc]
  obtain ⟨i,rfl⟩ := card_eq_one.mp h1
  rw [unitaria,zero_mul,abs_zero,mul_zero]

theorem piezas (h : Cotas A D M P C K α) {t : ℝ} (ht : 0 ≤ t)
    (he : Real.exp (4*α*t) ≤ 2) {j : Sitio s} (hj : j ∈ A) :
    (∑ T ∈ (Bosque.piezas D A).filter (fun T => j ∈ T), (t/s)^T.card) ≤ 8*α*t^2/s := by
  have hp : (0:ℝ) < s := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) j.1.isLt)
  have hb (a : Sitio s) (ha : a ∈ A) :
      Real.exp (((Oblicuas.toca D a A).card:ℝ)*(2*(t/s))) ≤ 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans he
    refine (mul_le_mul_of_nonneg_right (h.grado a ha) (by positivity : 0 ≤ 2*(t/s))).trans ?_
    change 2*α*s*(2*(t/s)) ≤ 4*α*t
    apply le_of_eq
    field_simp
    ring
  refine le_trans ?_ ((Bosque.raiz (by positivity : 0 ≤ t/s) hb hj).trans ?_)
  · apply le_of_eq
    refine sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [mem_filter]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.grado j hj)
    (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)).trans ?_
  change 4*(2*α*s)*(t/s)^2 ≤ 8*α*t^2/s
  apply le_of_eq
  field_simp
  ring

theorem porRaiz (h : Cotas A D M P C K α)
    (hf : ∀ S ⊆ A, valor (Vecinos.incompatible D) v (lista A) S =
      activaMenor M (Oblicuas.legal D) S)
    (hΓ : Γ ⊆ lista A) (he : Real.exp (4*α*Polimeros.escala K 1) ≤ 2)
    {j : Sitio s} (hj : j ∈ A) :
    (∑ T ∈ Γ with j ∈ T ∧ Bosque.conexa D T, Cola.cargo v T) ≤
      8*α*(Polimeros.escala K 1)^2/s := by
  have hp : (0:ℝ) < s := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) j.1.isLt)
  have hK : 0 ≤ K := by
    have hk : 0 ≤ K/s := by
      simpa only [card_singleton,pow_one] using ((abs_nonneg _).trans (h.todas {j}))
    simpa only [zero_mul] using (le_div_iff₀ hp).mp hk
  let t := Polimeros.escala K 1
  have ht : 0 ≤ t := by unfold t Polimeros.escala; positivity
  let H := Γ.filter fun T => j ∈ T ∧ Bosque.conexa D T
  let G := H.filter fun T => 2 ≤ T.card
  have hz : ∑ T ∈ G, Cola.cargo v T = ∑ T ∈ H, Cola.cargo v T := by
    refine sum_subset (filter_subset _ _) fun T hT hG => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hT
    obtain ⟨hn,hu⟩ := Factores.pertenece.mp (hΓ h₁)
    have hlt : ¬2 ≤ T.card := fun hh => hG (mem_filter.mpr ⟨hT,hh⟩)
    exact sola h hf hu hn h₂.2 (by have := card_pos.mpr hn; omega)
  have hsub : G ⊆ (Bosque.piezas D A).filter (fun T => j ∈ T) := by
    intro T hT
    obtain ⟨hH,hs⟩ := mem_filter.mp hT
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hH
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (Factores.pertenece.mp (hΓ h₁)).2,hs,h₂.2⟩,h₂.1⟩
  have hsum : (∑ T ∈ G, Cola.cargo v T) ≤
      ∑ T ∈ (Bosque.piezas D A).filter (fun T => j ∈ T), (t/s)^T.card := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine sum_le_sum fun T hT => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hT).1
      obtain ⟨hn,hu⟩ := Factores.pertenece.mp (hΓ h₁)
      exact mayorante h hf hu hn h₂.2
    · intro T _ _
      positivity
  exact (hz.symm.trans_le hsum).trans (piezas h ht he hj)

end
end ReinasNexos.Conexas

/-! Suma de familias de componentes conexas. Una marca en una pieza
elimina el factorial de las ordenaciones, salvo el de la familia restante. -/
namespace ReinasNexos.Familias
open Finset ReinasEmpareja
open Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {ι : Type} {G H : Finset ι} {q : ι → ℝ} {i : ι}

def coste (q : ι → ℝ) (H : Finset ι) := (H.card.factorial : ℝ) * ∏ i ∈ H, q i

theorem noNeg (hq : ∀ i, 0 ≤ q i) (H : Finset ι) : 0 ≤ coste q H :=
  mul_nonneg (by positivity) (prod_nonneg fun i _ => hq i)

variable [DecidableEq ι]

theorem marca (q : ι → ℝ) (hi : i ∈ H) :
    coste q H = H.card * (q i * coste q (H.erase i)) := by
  unfold coste
  have he : (H.erase i).card + 1 = H.card := card_erase_add_one hi
  have hf : H.card.factorial = H.card * (H.erase i).card.factorial := by
    rw [← he,Nat.factorial_succ]
  rw [hf,Nat.cast_mul,← mul_prod_erase H q hi]
  ring

theorem quita (hq : ∀ i, 0 ≤ q i) (i : ι) {X Y : Finset (Finset ι)}
    (he : ∀ H ∈ X, i ∈ H ∧ H.erase i ∈ Y) :
    (∑ H ∈ X, coste q (H.erase i)) ≤ ∑ H ∈ Y, coste q H := by
  have hinj : Set.InjOn (fun H : Finset ι => H.erase i) X := by
    intro U hU V hV huv
    have hu := (he _ hU).1
    have hv := (he _ hV).1
    exact (insert_erase hu).symm.trans ((congrArg (insert i) huv).trans (insert_erase hv))
  calc
    _ = ∑ T ∈ X.image (fun H => H.erase i), coste q T := by rw [sum_image hinj]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun T _ _ => noNeg hq T
      intro T hT
      obtain ⟨H,hH,rfl⟩ := mem_image.mp hT
      exact (he H hH).2

/-- Se marca un elemento de cada familia no vacía. La marca extrae
el factor que falta para pasar de k! a (k-1)! en el resto. -/
theorem acota (hq : ∀ i, 0 ≤ q i) (hl : (∑ i ∈ G, q i) ≤ 1/2) :
    (∑ H ∈ G.powerset.erase ∅, coste q H) ≤ 1 := by
  let R := ∑ H ∈ G.powerset.erase ∅, coste q H
  have hR : (∑ H ∈ G.powerset, coste q H) = R+1 := by
    rw [← sum_erase_add _ _ (mem_powerset.mpr (empty_subset G))]
    simp only [R,coste,card_empty,Nat.factorial_zero,Nat.cast_one,prod_empty,mul_one]
  have hr : 0 ≤ R := sum_nonneg fun H _ => noNeg hq H
  have hh : R ≤ (∑ i ∈ G, q i) * (R+1) := by
    calc
      R ≤ ∑ H ∈ G.powerset, ∑ i ∈ G, if i ∈ H then q i * coste q (H.erase i) else 0 := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ G.powerset) ?_)
        · refine sum_le_sum fun H hH => ?_
          obtain ⟨hn,hs⟩ := mem_erase.mp hH
          have hu : G.filter (fun i => i ∈ H) = H := by
            ext i
            rw [mem_filter]
            exact ⟨And.right, fun h => ⟨mem_powerset.mp hs h,h⟩⟩
          rw [← sum_filter,hu]
          have he : H.card * coste q H =
              (H.card:ℝ) * ∑ i ∈ H, q i * coste q (H.erase i) := by
            rw [mul_sum]
            calc
              _ = ∑ _i ∈ H, coste q H := by rw [sum_const,nsmul_eq_mul]
              _ = _ := sum_congr rfl (fun i hi => marca q hi)
          have hp : 0 < (H.card:ℝ) := by
            exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
          exact le_of_eq (mul_left_cancel₀ hp.ne' he)
        · intro H _ _
          refine sum_nonneg fun i _ => ?_
          by_cases hi : i ∈ H
          · rw [if_pos hi]
            exact mul_nonneg (hq i) (noNeg hq _)
          simp only [if_neg hi,le_refl]
      _ ≤ _ := by
        rw [sum_comm,sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter,← mul_sum,← hR]
        refine mul_le_mul_of_nonneg_left (quita hq i ?_) (hq i)
        intro H hH
        obtain ⟨hs,hi⟩ := mem_filter.mp hH
        exact ⟨hi,mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs))⟩
  change R ≤ 1
  linarith only [hh,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ R+1)]

variable {s : ℕ} {C K α t L : ℝ} {A U : Finset (Sitio s)}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P z : Finset (Sitio s) → ℝ} {Γ : Finset (Finset (Sitio s))}

def precio (t L : ℝ) (H : Finset (Finset (Sitio s))) :=
  (((H.card-1).factorial : ℕ) : ℝ) * (L/s)^(H.card-1) * ∏ V ∈ H, (t/s)^V.card

theorem separa {H : Finset (Finset (Sitio s))} (h : U ∈ H) (t L : ℝ) :
    precio t L H = (t/s)^U.card * coste (fun V : Finset (Sitio s) =>
      L/s*(t/s)^V.card) (H.erase U) := by
  unfold precio coste
  rw [prod_mul_distrib,prod_const,card_erase_of_mem h,← mul_prod_erase H
    (fun V => (t/s)^V.card) h]
  ring

theorem pesoTotal (h : Cotas A D M P C K α) (ha : 0 ≤ α) (ht : 0 ≤ t)
    (he : Real.exp (4*α*t) ≤ 2) (hs : 0 < (s:ℝ)) :
    (∑ U ∈ Bosque.piezas D A, (t/s)^U.card) ≤ (8*α*t^2)*s := by
  calc
    _ ≤ ∑ U ∈ Bosque.piezas D A, ∑ j ∈ A, if j ∈ U then (t/s)^U.card else 0 := by
      refine sum_le_sum fun U hU => ?_
      obtain ⟨hu,hc,_⟩ := mem_filter.mp hU
      obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < U.card)
      simpa only [if_pos hj] using single_le_sum
        (f:=fun i => if i ∈ U then (t/s)^U.card else 0)
        (fun i _ => by dsimp only; split <;> positivity) (mem_powerset.mp hu hj)
    _ ≤ ∑ _j ∈ A, 8*α*t^2/s := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter]
      exact Conexas.piezas h ht he hj
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.tam : (A.card:ℝ) ≤ ↑(s^2))
        (by positivity : 0 ≤ 8*α*t^2/s)).trans ?_
      push_cast
      apply le_of_eq
      field_simp
      ring

/-- Cada soporte cobrado es una unión de al menos dos componentes
y tiene una representación que satisface la cota puntual. -/
theorem porRaiz (h : Cotas A D M P C K α) (ha : 0 ≤ α) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (he : Real.exp (4*α*t) ≤ 2) (hl : L*(8*α*t^2) ≤ 1/2)
    {j : Sitio s} (hj : j ∈ A)
    (hu : ∀ U ∈ Γ, j ∈ U ∧ ∃ H ⊆ Bosque.piezas D A,
      2 ≤ H.card ∧ H.biUnion id = U ∧ z U ≤ precio t L H) :
    (∑ U ∈ Γ, z U) ≤ 8*α*t^2/s := by
  have hs : (0:ℝ) < s := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) j.1.isLt)
  let B := Bosque.piezas D A
  let J := B.filter fun V => j ∈ V
  let q := fun V : Finset (Sitio s) => L/s*(t/s)^V.card
  have hq (V) : 0 ≤ q V := by unfold q; positivity
  have hsum : (∑ V ∈ B, q V) ≤ 1/2 := by
    unfold q B
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (pesoTotal h ha ht he hs) (by positivity : 0 ≤ L/s)).trans ?_
    refine le_trans (le_of_eq ?_) hl
    rw [div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ hs.ne']
  have hcost := acota hq hsum
  let W := fun U => if hU : U ∈ Γ then Classical.choose (hu U hU).2 else ∅
  have hw (U) (hU : U ∈ Γ) : W U ⊆ B ∧ 2 ≤ (W U).card ∧
      (W U).biUnion id = U ∧ z U ≤ precio t L (W U) := by
    dsimp only [W]
    rw [dif_pos hU]
    exact Classical.choose_spec (hu U hU).2
  have hi : Set.InjOn W Γ := by
    intro U hU V hV huv
    exact (hw U hU).2.2.1.symm.trans
      ((congrArg (fun H : Finset (Finset (Sitio s)) => H.biUnion id) huv).trans (hw V hV).2.2.1)
  let F := fun (H : Finset (Finset (Sitio s))) (V : Finset (Sitio s)) =>
    if V ∈ H then (t/s)^V.card * coste q (H.erase V) else 0
  calc
    _ ≤ ∑ U ∈ Γ, ∑ V ∈ J, F (W U) V := by
      refine sum_le_sum fun U hU => ?_
      obtain ⟨hh,_,hEq,hz⟩ := hw U hU
      obtain ⟨V,hV,hj'⟩ := mem_biUnion.mp (show j ∈ (W U).biUnion id from hEq.symm ▸ (hu U hU).1)
      have hJ : V ∈ J := mem_filter.mpr ⟨hh hV,hj'⟩
      have hF : F (W U) V = precio t L (W U) := by
        unfold F
        rw [if_pos hV]
        exact (separa hV t L).symm
      refine (hz.trans_eq hF.symm).trans (single_le_sum (f:=F (W U)) ?_ hJ)
      intro X _
      unfold F
      split
      · exact mul_nonneg (by positivity) (noNeg hq _)
      exact le_rfl
    _ = ∑ H ∈ Γ.image W, ∑ V ∈ J, F H V := by rw [sum_image hi]
    _ ≤ ∑ V ∈ J, (t/s)^V.card := by
      rw [sum_comm]
      refine sum_le_sum fun V _ => ?_
      unfold F
      rw [← sum_filter,← mul_sum]
      refine mul_le_of_le_one_right (by positivity) ((quita hq V ?_).trans hcost)
      intro H hH
      obtain ⟨hi',hv⟩ := mem_filter.mp hH
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi'
      obtain ⟨hh,hc,_⟩ := hw U hU
      have hx := card_erase_add_one hv
      exact ⟨hv,mem_erase.mpr ⟨(card_pos.mp (by omega : 0 < ((W U).erase V).card)).ne_empty,
        mem_powerset.mpr ((erase_subset _ _).trans hh)⟩⟩
    _ ≤ _ := Conexas.piezas h ht he hj


def Separadas {κ : Type} (D : κ → κ → Prop) (H : Finset (Finset κ)) : Prop :=
  ∀ V ∈ H, ∀ W ∈ H, V ≠ W → ∀ i ∈ V, ∀ j ∈ W, i ≠ j ∧ ¬D i j

theorem precio_union {H : Finset (Finset (Sitio s))}
    (hS : Separadas D H) (hU : H.biUnion id = U) (t L : ℝ) :
    precio t L H =
      (((H.card-1).factorial : ℕ) : ℝ) * (L/s)^(H.card-1) * (t/s)^U.card := by
  have hd : H.toSet.PairwiseDisjoint id := by
    intro V hV W hW hvw
    exact Finset.disjoint_left.mpr fun i hi hj => (hS V hV W hW hvw i hi i hj).1 rfl
  have hsum : (∑ V ∈ H, V.card) = U.card := by
    rw [← hU]
    exact (card_biUnion hd).symm
  unfold precio
  rw [prod_pow_eq_pow_sum,hsum]

theorem corte {κ : Type} {D : κ → κ → Prop} {U : Finset κ}
    (he : ¬Bosque.conexa D U) :
    ∃ S ⊆ U, S.Nonempty ∧ S ≠ U ∧ ∀ a ∈ U, a ∉ S → ∀ b ∈ S, ¬D a b := by
  unfold Bosque.conexa at he
  push_neg at he
  obtain ⟨S,hS,hb,hne,hsep⟩ := he
  exact ⟨S,hS,hb,hne,fun a ha hn => hsep a (mem_sdiff.mpr ⟨ha,hn⟩)⟩

variable {κ : Type} [DecidableEq κ]

/-- Cada corte sin aristas separa dos máscaras en las que se conserva
la ausencia de puntos aislados. -/
theorem particion {D : κ → κ → Prop} {A U : Finset κ}
    (hs : Symmetric D) (hu : U ⊆ A) (hc : ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ D i j) :
    ∃ H ⊆ Bosque.piezas D A, H.biUnion id = U ∧ Separadas D H := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hz : U = ∅
    · exact ⟨∅,empty_subset _,by simp [hz],by simp [Separadas]⟩
    by_cases he : Bosque.conexa D U
    · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hz
      obtain ⟨j,hj,hij,_⟩ := hc i hi
      have h2 : 2 ≤ U.card := one_lt_card.mpr ⟨j,hj,i,hi,hij⟩
      refine ⟨{U},singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_powerset.mpr hu,h2,he⟩),
        by simp,?_⟩
      intro V hV W hW hvw
      exact (hvw ((mem_singleton.mp hV).trans (mem_singleton.mp hW).symm)).elim
    obtain ⟨S,hS,⟨b,hb⟩,hne,hcut⟩ := corte he
    have hsep (a) (ha : a ∈ U \ S) : ∀ b ∈ S, ¬D a b :=
      hcut a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
    have ht : U \ S ⊆ U := sdiff_subset
    have ht' : U \ S ≠ U := by
      intro hh
      have hh' : b ∈ U \ S := hh.symm ▸ hS hb
      exact (mem_sdiff.mp hh').2 hb
    have h₁ (i) (hi : i ∈ S) : ∃ j ∈ S, j ≠ i ∧ D i j := by
      obtain ⟨j,hj,hji,hij⟩ := hc i (hS hi)
      refine ⟨j,?_,hji,hij⟩
      exact Classical.byContradiction fun hn => hsep j (mem_sdiff.mpr ⟨hj,hn⟩) i hi (hs hij)
    have h₂ (i) (hi : i ∈ U \ S) : ∃ j ∈ U \ S, j ≠ i ∧ D i j := by
      obtain ⟨j,hj,hji,hij⟩ := hc i (ht hi)
      exact ⟨j,mem_sdiff.mpr ⟨hj,fun hn => hsep i hi j hn hij⟩,hji,hij⟩
    obtain ⟨X,hX,hx,hx'⟩ :=
      ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hS,hne⟩) (hS.trans hu) h₁
    obtain ⟨Y,hY,hy,hy'⟩ :=
      ih (U \ S) (Finset.ssubset_iff_subset_ne.mpr ⟨ht,ht'⟩) (ht.trans hu) h₂
    have subX (V) (hv : V ∈ X) : V ⊆ S := by
      rw [← hx]
      exact fun _ hi => mem_biUnion.mpr ⟨V,hv,hi⟩
    have subY (V) (hv : V ∈ Y) : V ⊆ U \ S := by
      rw [← hy]
      exact fun _ hi => mem_biUnion.mpr ⟨V,hv,hi⟩
    refine ⟨X ∪ Y,union_subset hX hY,?_,?_⟩
    · have hall : (X ∪ Y).biUnion id = X.biUnion id ∪ Y.biUnion id := by
        ext i
        simp only [mem_biUnion,mem_union,or_and_right,exists_or]
      rw [hall,hx,hy,union_sdiff_of_subset hS]
    intro V hV W hW hne i hi j hj
    rcases mem_union.mp hV with hv|hv <;> rcases mem_union.mp hW with hw|hw
    · exact hx' V hv W hw hne i hi j hj
    · have hj' := subY W hw hj
      have hi' := subX V hv hi
      exact ⟨fun e => (mem_sdiff.mp hj').2 (e ▸ hi'),fun h => hsep j hj' i hi' (hs h)⟩
    · have hj' := subX W hw hj
      have hi' := subY V hv hi
      exact ⟨fun e => (mem_sdiff.mp hi').2 (e.symm ▸ hj'),hsep i hi' j hj'⟩
    · exact hy' V hv W hw hne i hi j hj

theorem descompone {D : κ → κ → Prop} {A U : Finset κ}
    (hs : Symmetric D) (hu : U ⊆ A) (hc : ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ D i j)
    (hn : ¬Bosque.conexa D U) :
    ∃ H ⊆ Bosque.piezas D A, 2 ≤ H.card ∧ H.biUnion id = U ∧ Separadas D H := by
  obtain ⟨H,hH,he,hsep⟩ := particion hs hu hc
  refine ⟨H,hH,?_,he,hsep⟩
  by_contra! h
  have he' : H.card = 0 ∨ H.card = 1 := by omega
  rcases he' with hz|ho
  · rw [card_eq_zero.mp hz] at he
    have hem : U = ∅ := by simpa using he.symm
    apply hn
    rw [hem]
    intro T ht _ hne
    exact (hne (Finset.Subset.antisymm ht (empty_subset _))).elim
  obtain ⟨V,rfl⟩ := card_eq_one.mp ho
  have hV : Bosque.conexa D V := (mem_filter.mp (hH (mem_singleton_self _))).2.2
  have hEq : V = U := by simpa using he
  exact hn (hEq ▸ hV)

end
end ReinasNexos.Familias
