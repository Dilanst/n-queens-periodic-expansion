import ReinasEnlace.Disco

/-! B6. Activar una fila sin cambiar el fondo de torres.
Las fibras conservan toda la masa de las terminaciones de la prescripción. -/
namespace ReinasEnlace.Filas
open Finset Filter ReinasEmpareja ReinasEmpareja.Llegada ReinasExtraccion ReinasRecorte
open ReinasNexos.Escala (Equilibrio)
open Filter
open ReinasTriple.Activas (escala permuta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {s n L : ℕ} {M : Fin s → Fin s → ℝ} {A : Finset (Fin s × Fin s)}
  {u v : Fin s → ℝ} {C σ : ℝ} {Y : Finset (Fin s)} {i : Fin s}
  {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop}

abbrev Perm (s : ℕ) := Equiv.Perm (Fin s)

def limpia (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (Y : Finset (Fin s)) (τ : Perm s) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ¬ D (i,τ i) (j,τ j)

def traza (Y : Finset (Fin s)) (τ : Perm s) := Y.image fun i => (i,τ i)

def buenas (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (Y : Finset (Fin s)) :=
  (univ.filter (limpia D Y)).image (traza Y)

theorem misma (τ π : Perm s) : enPerm (traza Y τ) π ↔ ∀ j ∈ Y, π j = τ j := by
  simp [traza,enPerm]

theorem soloUna {T : Finset (Fin s × Fin s)} (ht : T ∈ buenas D Y)
    (τ : Perm s) : enPerm T τ ↔ traza Y τ = T := by
  obtain ⟨π,_,rfl⟩ := mem_image.mp ht
  rw [misma]
  constructor
  · intro h
    exact image_congr fun i hi => Prod.ext rfl (h i hi)
  · intro h j hj
    have hπ : enPerm (traza Y π) τ := by rw [← h,misma]; exact fun _ _ => rfl
    exact (misma π τ).mp hπ j hj

theorem pertenece (τ : Perm s) : traza Y τ ∈ buenas D Y ↔ limpia D Y τ := by
  refine ⟨fun h => ?_,fun h => mem_image.mpr ⟨τ,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
  obtain ⟨π,hπ,he⟩ := mem_image.mp h
  have hh := (mem_filter.mp hπ).2
  have e := (misma π τ (Y:=Y)).mp (by rw [he,misma]; exact fun _ _ => rfl)
  intro a ha b hb hab
  rw [e a ha,e b hb]
  exact hh a ha b hb hab

def peso (M : Fin s → Fin s → ℝ)
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (Y : Finset (Fin s)) :=
  ∑ τ : Perm s, if limpia D Y τ then ∏ j, M j (τ j) else 0

theorem suma : (∑ T ∈ buenas D Y, masaPrescrita M T) = peso M D Y := by
  unfold masaPrescrita peso
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  have he (T : Finset (Fin s × Fin s)) (h : T ∈ buenas D Y) :
      (if enPerm T τ then ∏ i, M i (τ i) else 0) =
      if traza Y τ = T then ∏ i, M i (τ i) else 0 := by simp only [soloUna h τ]
  rw [sum_congr rfl he,sum_ite_eq]
  simp only [pertenece]

theorem cuenta (he : Equilibrio A C σ M u v) :
    Campo.masa A D Y = escala u v * peso M D Y := by
  have h : Campo.masa A D Y =
      ∑ τ : Perm s, if Campo.parcial A D Y τ then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [h,peso,mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_ite,permuta he,mul_zero]
  have e : Campo.parcial A D Y τ ↔ (∀ j, (j,τ j) ∈ A) ∧ limpia D Y τ := Iff.rfl
  simp only [e]
  split_ifs <;> first | rfl | tauto

theorem normaliza (he : Equilibrio A C σ M u v) (hp : 0 < perHoja M) :
    activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y) =
      peso M D Y / perHoja M := by
  have e := Caras.normaliza he hp D Y
  rw [cuenta he,mul_left_comm] at e
  exact (eq_div_iff hp.ne').mpr
    (mul_left_cancel₀ (show escala u v ≠ 0 from he.2.2.2.2.ne') e.symm)

def malos (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (i : Fin s) (T : Finset (Fin s × Fin s)) : Finset (Fin s) :=
  T.biUnion (fun e => univ.filter fun j => D e (i,j) ∧ j ∉ T.image Prod.snd)

theorem dos (R G : Fin s → Fin n) (hG : Function.Injective G)
    (T : Finset (Fin s × Fin s)) :
    (malos (Precios.original R G) i T).card ≤ T.card*2 := by
  unfold malos
  refine card_biUnion_le.trans ?_
  rw [show T.card*2 = ∑ _e ∈ T, 2 by simp]
  refine sum_le_sum fun e _ => ?_
  let f (j : Fin s) := if (R e.1).val + (G j).val = (R i).val + (G e.2).val
    then true else false
  have hf : Set.InjOn f (↑(univ.filter fun j =>
      Precios.original R G e (i,j) ∧ j ∉ T.image Prod.snd) : Set (Fin s)) := by
    intro j hj k hk h
    have hj' := (mem_filter.mp hj).2.1
    have hk' := (mem_filter.mp hk).2.1
    simp only [Precios.original,Precios.atacan] at hj' hk'
    apply hG
    apply Fin.ext
    simp only [f] at h
    split_ifs at h <;> first | contradiction | omega
  rw [← card_image_of_injOn hf]
  exact (card_le_univ _).trans (by simp)

def pierde (M : Fin s → Fin s → ℝ)
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (i : Fin s) (T : Finset (Fin s × Fin s)) :=
  ∑ j ∈ malos D i T, masaPrescrita M (insert (i,j) T)

theorem perdida (he : Equilibrio A C σ M u v) (R G : Fin s → Fin n)
    (hG : Function.Injective G) (m : Prescribe.Margen C σ L)
    {T : Finset (Fin s × Fin s)} (ht : 4*(L:ℝ)*(L+(T.card:ℝ))*C^2 ≤ s) :
    pierde M (Precios.original R G) i T ≤ 4*(T.card:ℝ)*C^2/s * masaPrescrita M T := by
  unfold pierde
  refine (sum_le_card_nsmul _ _ (2*C^2/s * masaPrescrita M T) ?_).trans ?_
  · intro j hj
    obtain ⟨e,_,h⟩ := mem_biUnion.mp hj
    exact Prescribe.agrega he.1 he.2.1 he.2.2.1 m ht (mem_filter.mp h).2.2 i
  rw [nsmul_eq_mul]
  have hh := Prescribe.masaPos he.1 T
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dos (i:=i) R G hG T))
    (by positivity : 0 ≤ 2*C^2/s * masaPrescrita M T)).trans_eq ?_
  push_cast
  ring


theorem fuera (hi : i ∉ Y) (τ : Perm s) : τ i ∉ (traza Y τ).image Prod.snd := by
  intro h
  obtain ⟨p,hp,hq⟩ := mem_image.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact hi (τ.injective hq ▸ ha)

theorem evita (hi : i ∉ Y) (hD : Symmetric D) (τ : Perm s) :
    limpia D (insert i Y) τ ↔ limpia D Y τ ∧ τ i ∉ malos D i (traza Y τ) := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb),?_⟩
    intro hh
    obtain ⟨e,he,hj⟩ := mem_biUnion.mp hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact h a (mem_insert_of_mem ha) i (mem_insert_self _ _) (ne_of_mem_of_not_mem ha hi)
      (mem_filter.mp hj).2.1
  rintro ⟨h,hn⟩
  have hu (a : Fin s) (ha : a ∈ Y) : ¬D (a,τ a) (i,τ i) :=
    fun hh => hn (mem_biUnion.mpr ⟨(a,τ a),mem_image.mpr ⟨a,ha,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,hh,fuera hi τ⟩⟩)
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | haY
  · rcases mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact fun e => hu b hb (hD e)
  rcases mem_insert.mp hb with rfl | hb
  · exact hu a haY
  exact h a haY b hb hab

theorem descuenta {T : Finset (Fin s × Fin s)} (ht : T ∈ buenas D Y) (i : Fin s) (τ : Perm s) :
    (∑ j ∈ malos D i T, if enPerm (insert (i,j) T) τ then ∏ k, M k (τ k) else 0) =
    if traza Y τ = T then
      (if τ i ∈ malos D i (traza Y τ) then ∏ k, M k (τ k) else 0) else 0 := by
  have hh (j : Fin s) : enPerm (insert (i,j) T) τ ↔ τ i = j ∧ traza Y τ = T := by
    rw [← soloUna ht τ]
    simp only [enPerm,forall_mem_insert]
  simp_rw [hh]
  by_cases he : traza Y τ = T
  · subst T
    simp
  simp [he]

theorem exacta (hi : i ∉ Y) (hD : Symmetric D) :
    peso M D Y - peso M D (insert i Y) = ∑ T ∈ buenas D Y, pierde M D i T := by
  unfold peso pierde masaPrescrita
  rw [← sum_sub_distrib]
  conv_rhs =>
    enter [2,T]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_congr (rfl : buenas D Y = buenas D Y) (fun T ht => descuenta (M:=M) ht i τ),sum_ite_eq]
  simp only [pertenece,evita hi hD]
  by_cases h : limpia D Y τ <;> by_cases e : τ i ∈ malos D i (traza Y τ) <;> simp [h,e]

theorem paso (he : Equilibrio A C σ M u v) (R G : Fin s → Fin n)
    (hG : Function.Injective G) (m : Prescribe.Margen C σ L) (hi : i ∉ Y)
    (ht : 4*(L:ℝ)*(L+(Y.card:ℝ))*C^2 ≤ s) :
    let D := Precios.original R G
    peso M D Y - peso M D (insert i Y) ≤ 4*(Y.card:ℝ)*C^2/s * peso M D Y := by
  dsimp only
  rw [exacta (D:=Precios.original R G) hi (Precios.simetria _ _),← suma,mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨τ,_,rfl⟩ := mem_image.mp hT
  have hc : (traza Y τ).card = Y.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  conv_rhs => rw [← hc]
  exact perdida he R G hG m (by rw [hc]; exact ht)




def estable (M : Fin s → Fin s → ℝ)
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (η : ℝ) : Prop :=
  ∀ Y : Finset (Fin s), (Y.card:ℝ) ≤ η*s → ∀ i ∉ Y,
    peso M D Y / 2 ≤ peso M D (insert i Y) ∧ peso M D (insert i Y) ≤ peso M D Y

theorem uniforme (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ s : ℕ in atTop, ∀ (A : Finset (Fin s × Fin s))
      (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ), Equilibrio A C σ M u v →
      ∀ {n : ℕ} (R G : Fin s → Fin n), Function.Injective G →
        estable M (Precios.original R G) η := by
  obtain ⟨l,m⟩ := Prescribe.existeMargen C hσ
  have hl : (1:ℝ) ≤ l := by exact_mod_cast m.largo
  have hl' : (0:ℝ) < l := by linarith
  have hc := zero_lt_one.trans_le hC
  let η := 1 / (8*(l:ℝ)*C^2)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_,?_⟩
  · refine (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ?_).trans (by norm_num : (1:ℝ)/1 ≤ 1)
    calc
      (1:ℝ) ≤ 8*1*1^2 := by norm_num
      _ ≤ _ := by gcongr
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (8*(l:ℝ)*l*C^2)] with s hs
  intro A M u v he n R G hG Y hy i hi
  have hsp := Prescribe.tam he.1
  have ha : 8*(l:ℝ)*Y.card*C^2 ≤ s := by
    calc
      _ = (Y.card:ℝ) * (8*(l:ℝ)*C^2) := by ring
      _ ≤ (η*s) * (8*(l:ℝ)*C^2) := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = s := by unfold η; field_simp
  have hb : 4*(Y.card:ℝ)*C^2/s ≤ 1/2 := by
    apply (div_le_iff₀ hsp).mpr
    have hm : 8*1*(Y.card:ℝ)*C^2 ≤ 8*(l:ℝ)*Y.card*C^2 := by gcongr
    linarith
  have hp : 0 ≤ peso M (Precios.original R G) Y := by
    rw [← suma]
    exact sum_nonneg fun T _ => Prescribe.masaPos he.1 T
  constructor
  · have ht := paso he R G hG m hi (by linarith only [ha,hs])
    linarith only [ht,mul_le_mul_of_nonneg_right hb hp]
  apply sub_nonneg.mp
  rw [exacta (D:=Precios.original R G) hi (Precios.simetria _ _)]
  exact sum_nonneg fun T _ => sum_nonneg fun j _ => Prescribe.masaPos he.1 _

variable {η : ℝ}

theorem vacio : peso M D ∅ = perHoja M := by
  simp [peso,limpia,perHoja]

theorem piso (e : estable M D η) (hp : 0 < perHoja M)
    (hy : (Y.card:ℝ) ≤ η*s) : 0 < peso M D Y := by
  induction Y using Finset.induction_on with
  | empty => rwa [vacio]
  | @insert i Y hi ih =>
    have hy' : (Y.card:ℝ) ≤ η*s := (Nat.cast_le.mpr (card_le_card (subset_insert i Y))).trans hy
    exact (half_pos (ih hy')).trans_le (e Y hy' i hi).1

def fraccion (M : Fin s → Fin s → ℝ)
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (Y : Finset (Fin s)) (i : Fin s) :=
  peso M D (insert i Y) / peso M D Y

theorem rango (e : estable M D η) (hp : 0 < perHoja M) (hi : i ∉ Y)
    (hy : (Y.card:ℝ) ≤ η*s) : |1 - fraccion M D Y i| ≤ 1/2 := by
  have hh := piso e hp hy
  have hr := (div_le_iff₀ hh).mpr ((e Y hy i hi).2.trans_eq (one_mul _).symm)
  have hl : (1:ℝ)/2 ≤ fraccion M D Y i := (le_div_iff₀ hh).mpr
    ((by ring : (1:ℝ)/2 * peso M D Y = peso M D Y / 2).le.trans (e Y hy i hi).1)
  have hu : fraccion M D Y i ≤ 1 := hr
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

end
end ReinasEnlace.Filas

namespace ReinasEnlace.Filas
open ReinasInserta ReinasEmpareja Finset Filter ReinasExtraccion ReinasRecorte
open ReinasNexos.Escala (Equilibrio)
open Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

variable {s n : ℕ} {M : Fin s → Fin s → ℝ} {A : Finset (Fin s × Fin s)}
  {u v : Fin s → ℝ} {C σ η ε : ℝ} {Y : Finset (Fin s)}
  {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop}

/-- Pago por una cadena de activaciones. El cociente usa las mismas
terminaciones que el numerador y denominador físicos de la máscara. -/
def cadena (M : Fin s → Fin s → ℝ) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (k : ℕ) : ℕ → Finset (Fin s) → ℝ
  | 0, _ => 0
  | l+1, Y =>
    if h : Y.Nonempty then
      let i := Y.min' h
      cadena M D k l (Y.erase i) + ReinasTriple.Activas.taylor k (fraccion M D (Y.erase i) i)
    else 0

theorem errorPaso {z : ℝ} (k : ℕ) (hz : |1-z| ≤ 1/2) :
    |Real.log z - ReinasTriple.Activas.taylor k z| ≤ (1/2:ℝ)^(2*k) := by
  have ht := Real.abs_log_sub_add_sum_range_le (hz.trans_lt (by norm_num : (1:ℝ)/2 < 1)) (2*k+1)
  rw [sub_sub_cancel] at ht
  rw [ReinasTriple.Activas.taylor,sub_neg_eq_add,add_comm (Real.log z)]
  refine ht.trans ?_
  have hn : (1:ℝ)/2 ≤ 1-|1-z| := by linarith
  apply (div_le_iff₀ (by linarith only [hn] : 0 < 1-|1-z|)).mpr
  refine (pow_le_pow_left₀ (abs_nonneg _) hz _).trans ?_
  rw [pow_succ,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)

theorem error (e : estable M D η) (hp : 0 < perHoja M) (k : ℕ)
    (hy : (Y.card:ℝ) ≤ η*s) :
    |Real.log (peso M D Y / perHoja M) - cadena M D k Y.card Y| ≤
      Y.card * (1/2:ℝ)^(2*k) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases h : Y.Nonempty
    · let i := Y.min' h
      have hi : i ∈ Y := min'_mem _ h
      have hi' : i ∉ Y.erase i := by simp
      have hs := erase_ssubset hi
      have hY : ((Y.erase i).card:ℝ) ≤ η*s :=
        (Nat.cast_le.mpr (card_le_card hs.1)).trans hy
      have hrec := ih (Y.erase i) hs hY
      have hc := errorPaso k (rango e hp hi' hY)
      have hm := piso e hp hY
      have hv := piso e hp hy
      have hd : Real.log (peso M D Y / perHoja M) =
          Real.log (peso M D (Y.erase i) / perHoja M) +
          Real.log (fraccion M D (Y.erase i) i) := by
        rw [fraccion,insert_erase hi,Real.log_div hv.ne' hp.ne',
          Real.log_div hm.ne' hp.ne',Real.log_div hv.ne' hm.ne']
        ring
      have hl : Y.card = (Y.erase i).card + 1 := by
        conv_lhs => rw [← insert_erase hi]
        rw [card_insert_of_not_mem hi']
      rw [hd,hl,cadena,dif_pos h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (by
        rw [add_sub_add_comm]
        exact (abs_add_le _ _).trans (add_le_add hrec hc))
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [vacio,div_self hp.ne',cadena]

theorem longitud (s : ℕ) (hε : 0 < ε) :
    ∃ k : ℕ, s * (1/2:ℝ)^(2*k) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < ε / (s+1:ℝ))
    (by norm_num : ((1/2:ℝ)^2)<1)
  refine ⟨k,?_⟩
  rw [pow_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ s+1 by linarith) (by positivity)).trans
    ((lt_div_iff₀ (by positivity : (0:ℝ)<s+1)).mp hk).le

theorem aproxima (he : Equilibrio A C σ M u v) (e : estable M D η)
    (hp : 0 < perHoja M) {k : ℕ} (hk : s * (1/2:ℝ)^(2*k) ≤ ε)
    (hy : (Y.card:ℝ) ≤ η*s) :
    Encierra (activaMenor M (Oblicuas.legal D) (A.filter fun a => a.1 ∈ Y))
      (cadena M D k Y.card Y) ε := by
  rw [normaliza he hp]
  have hc : Y.card ≤ s := by simpa using card_le_univ Y
  exact encierraIff.mpr ⟨div_pos (piso e hp hy) hp,
    (error e hp k hy).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(2*k))).trans hk)⟩

end
end ReinasEnlace.Filas


namespace ReinasEnlace.Filas
open ReinasInserta ReinasEmpareja ReinasExtraccion ReinasRecorte Finset
open ReinasNexos.Escala (Equilibrio)
open Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {s n : ℕ} {M : Fin s → Fin s → ℝ} {A : Finset (Fin s × Fin s)}
  {u v : Fin s → ℝ} {C σ η ε : ℝ}

def tabla (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (M : Fin s → Fin s → ℝ) (k : ℕ) (Y : Finset (Fin s)) :=
  if Y.card ≤ 2 then ReinasTriple.Hoja.lectura A D M Y else cadena M D k Y.card Y

theorem control (he : Equilibrio A C σ M u v)
    {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop} (e : estable M D η)
    (hp : 0 < perHoja M) {k : ℕ} (hk : s * (1/2:ℝ)^(2*k) ≤ ε) :
    ReinasEnlace.Llegada.Control A D M η ε (tabla A D M k) := by
  constructor
  · intro Y hy
    rw [tabla,if_pos hy,sub_self,abs_zero]
    exact le_trans (by positivity) hk
  intro Y hy h
  rw [tabla,if_neg (by omega : ¬Y.card ≤ 2)]
  exact aproxima he e hp hk h

/-- La tolerancia se puede fijar después del tamaño y de J. En particular,
no se pide al coste de las caras un exponente dependiente de la máscara. -/
theorem fisica (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ s : ℕ in Filter.atTop, ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, ∀ (A : Finset (Fin s × Fin s)) (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ),
      Equilibrio A C σ M u v → 0 < perHoja M →
      ∀ {n : ℕ} (R G : Fin s → Fin n), Function.Injective G →
      ReinasEnlace.Llegada.Control A (Precios.original R G) M η ε
        (tabla A (Precios.original R G) M k) := by
  obtain ⟨a,ha,ha',hs⟩ := uniforme hC hσ
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [hs] with s h
  intro ε hε
  obtain ⟨k,hk⟩ := longitud s hε
  exact ⟨k,fun A M u v he hp _ R G hG => control he (h A M u v he R G hG) hp hk⟩

end
end ReinasEnlace.Filas

namespace ReinasEnlace.Corte
open Finset Filter ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasSaldo.Signo (nivel coste)
open ReinasContraccion.Filas (cuenta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {s : ℕ} (q f : Finset (Fin s) → ℝ) (η : ℝ)

/-- El coeficiente de orden j tiene soporte de cardinal exactamente j.
Se conserva la suma dentro del grado para estimar su coste. -/
theorem grado (j : ℕ) : gradoActivo univ (fun Y => nivel q Y j) j := by
  refine ⟨fun T => if T.card = j then q T else 0, fun Y hy => ?_⟩
  simp only [nivel,sum_filter]
  rw [extiendeActiva hy]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T.card = j
  · simp [h]
  simp [h]

theorem datos (hs : 0 < s) {B : ℝ} (h : ∀ Y, coste q Y ≤ B) : Disco.Datos (cuenta q) B := by
  let p := fun j Y => nivel q Y j
  have e (Y : Finset (Fin s)) :
      cuenta q Y = (∑ j ∈ range s, p j Y) + p s Y := by
    rw [← sum_range_succ]
    exact (ReinasSaldo.Signo.porGrado Y q).symm
  refine ⟨p,fun j _ => grado q j,?_,?_,?_⟩
  · intro j _ hj
    simp [p,nivel,sum_filter,hj,Ne.symm hj]
  · rw [e]
    simp [p,nivel,sum_filter,hs.ne',Ne.symm (Nat.ne_of_gt hs)]
  intro Y
  have hh := h Y
  rw [coste,sum_range_succ] at hh
  rw [Disco.coste,e,add_sub_cancel_left]
  exact hh

def corta (U : Finset (Fin s)) :=
  if U.card ≤ 2 ∨ (U.card:ℝ) ≤ η*s then diferenciaActiva f U else 0

def ajusta (δ : ℝ) (U : Finset (Fin s)) := q U + if U = ∅ then δ else 0

theorem constante (δ : ℝ) (Y : Finset (Fin s)) :
    cuenta (ajusta q δ) Y = cuenta q Y + δ := by
  simp [cuenta,ajusta,sum_add_distrib]

theorem recupera (Y : Finset (Fin s)) (h : Y.card ≤ 2 ∨ (Y.card:ℝ) ≤ η*s) :
    cuenta (corta f η) Y = f Y := by
  refine Eq.trans ?_ (invierteActiva f Y)
  refine sum_congr rfl fun U hu => ?_
  have hc := card_le_card (mem_powerset.mp hu)
  exact if_pos (h.imp (le_trans hc) (le_trans (Nat.cast_le.mpr hc)))

end
end ReinasEnlace.Corte

namespace ReinasEnlace.Corte
open ReinasSaldo
open ReinasContraccion
open ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}

open ReinasContraccion.Filas (cuenta)
open ReinasEnlace.Llegada (Control Mascara)

/-- Valor físico exacto sólo para las caras cortas. Las ramas vacía,
simple y de pareja se evalúan como en la entrega anterior. -/
def muestra (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (M : Fin s → Fin s → ℝ) (Y : Finset (Fin s)) :=
  if Y.card ≤ 2 then ReinasTriple.Hoja.lectura A D M Y
  else Real.log (ReinasEnlace.Filas.peso M D Y / perHoja M)

theorem positivo (hC : 1 ≤ C) {σ : ℝ} (hσ : σ < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ (A : Finset (Fin s × Fin s)) (M : Fin s → Fin s → ℝ)
      (u v : Fin s → ℝ), ReinasNexos.Escala.Equilibrio A C σ M u v → 0 < perHoja M := by
  obtain ⟨t,H,r,_,_,hr,h⟩ := Junta.gamma hC hσ
  filter_upwards [h,ReinasRetorno.Menores.umbral H hr] with s hs ht
  intro A M u v he
  have hp := Torres.pisoFisico he hσ (hs A M u v t le_rfl he).1 ht (le_refl (H+2))
  have ha : perHoja M = Real.exp (logUnif s) * Hhoja M := by
    simpa using normalizaHoja he.1.tam M 0
  rw [ha]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hp)

theorem localiza {A : Finset (Fin s × Fin s)} {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop}
    {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {δ ε η₁ η₂ σ : ℝ}
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hp : 0 < perHoja M)
    (e : ReinasEnlace.Filas.estable M D η₁) (hc : |δ| ≤ ε) :
    Control A D M (min η₁ η₂) ε
      (cuenta (ajusta (corta (muestra A D M) η₂) δ)) := by
  constructor
  · intro Y hy
    rw [constante,recupera _ _ _ (Or.inl hy),muestra,if_pos hy,add_sub_cancel_left]
    exact hc
  intro Y hy ht
  have ht₁ := ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg s))
  have ht₂ := ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg s))
  rw [ReinasEnlace.Filas.normaliza he hp,constante,recupera _ _ _ (Or.inr ht₂),muestra,
    if_neg (by omega : ¬ Y.card ≤ 2)]
  refine encierraIff.mpr ⟨div_pos (ReinasEnlace.Filas.piso e hp ht₁) hp,?_⟩
  rw [← sub_sub,sub_self,zero_sub,abs_neg]
  exact hc

/-- Se puede evaluar a partir de la restricción a las caras cortas.
La desviación constante se paga también en la cara vacía. -/
def BalanceLocal (C σ θ η B : ℝ) (J : ℕ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let q := corta (muestra (Precios.mascara π t z R G) (Precios.original R G) M) η
    let δ := V - ReinasEmpareja.Llegada.origen u v M - cuenta q univ
    |δ| ≤ B*pesoOrden n J θ ∧
      ∀ Y, Signo.coste (ajusta q δ) Y ≤ B*(n:ℝ)^2

def DosCotas : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ η : ℝ,
      0 < θ ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        BalanceLocal C σ θ η B J π (parada b n) z (P J m b ρ π (parada b n) z)

theorem suficiente (h : DosCotas) : ReinasEnlace.Llegada.Pendiente := by
  intro C σ hC hσ
  obtain ⟨η₁,hη₁,_,hest⟩ := ReinasEnlace.Filas.uniforme hC hσ
  obtain ⟨u,hu,hα⟩ := h C σ hC hσ
  refine ⟨u,hu,?_⟩
  intro α ha ha' b hb hb'
  obtain ⟨θ,η₂,hθ,hη₂,hη₂',hJ⟩ := hα α ha ha' b hb hb'
  refine ⟨θ,min η₁ η₂,hθ,lt_min hη₁ hη₂,(min_le_right _ _).trans hη₂',?_⟩
  intro J hj
  obtain ⟨r,hr,hρ⟩ := hJ J hj
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ₁ hρ₂
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ₁ hρ₂
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨B,hB,?_⟩
  filter_upwards [hn,(ReinasTransferencias.Llegada.tamano hb hb').eventually
    (hest.and (positivo hC hσ))] with n hn' hs
  intro hnpos π z hz hdev hco R G hRG M a c he
  obtain ⟨hδ,hcost⟩ := hn' hnpos π z hz hdev hco R G hRG M a c he
  have ht := hs.1 _ M a c he R G hRG.2.1
  have hp := hs.2 _ M a c he
  refine ⟨_,?_,datos _ he.1.tam hcost,localiza he hp ht hδ⟩
  rw [constante]
  ring

theorem transferencia (h : DosCotas) : ReinasFisica.Hoja.B6 :=
  ReinasEnlace.Llegada.transferencia (suficiente h)

end
end ReinasEnlace.Corte

