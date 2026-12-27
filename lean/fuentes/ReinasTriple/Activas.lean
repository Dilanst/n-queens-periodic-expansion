import ReinasSaldo

/-! B6. Las caras sin parejas vetadas tienen la masa de las torres.
Con dos filas distintas el descuento se calcula por sumas de menores
de la misma matriz, pues cada permutación fija un único par de columnas. -/
namespace ReinasTriple.Activas
open Finset Filter ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasEmpareja ReinasEmpareja.Llegada ReinasContraccion ReinasSaldo
open ReinasFibras.Hoja
open ReinasRamas.Llegada (Corta Ramas)
open ReinasNexos.Escala (Equilibrio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2900

variable {n s J p d : ℕ} {lam C σ δ z : ℝ} {a : Escala lam}
    {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {A : Finset (Fin s × Fin s)}
    {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop} {Y : Finset (Fin s)}
    {i j : Fin s}

/-- Sólo importa un veto si ambas casillas pertenecen a la máscara y
pueden ocupar columnas distintas. -/
def libre (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (Y : Finset (Fin s)) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ∀ x y, (i,x) ∈ A → (j,y) ∈ A → x ≠ y → ¬D (i,x) (j,y)

theorem simple (h : Y.card ≤ 1) : libre A D Y := by
  intro i hi j hj hij
  exact (hij (Finset.card_le_one.mp h _ hi _ hj)).elim

theorem masaLibre (h : libre A D Y) : Campo.masa A D Y = Campo.masa A D ∅ := by
  have e : Campo.parcial A D Y = Campo.parcial A D ∅ := by
    funext τ
    apply propext
    exact ⟨fun hτ => ⟨hτ.1,by simp⟩,fun hτ => ⟨hτ.1,fun i hi j hj hij =>
      h i hi j hj hij _ _ (hτ.1 i) (hτ.1 j) (τ.injective.ne hij)⟩⟩
  rw [Campo.masa,Campo.masa,e]

theorem amplia {U : Atomos} {w T : Finset ℕ → ℝ} {L : Finset ℕ}
    {b c : ℕ} (h : Ramas a d n J p U w T L b) (hc : b ≤ c) :
    Ramas a d n J p U w T L c := by
  obtain ⟨X,hX,hT,hR⟩ := h
  exact ⟨X,hX.trans hc,hT,hR⟩

theorem fisica (a : Escala lam) (d : ℕ) (C σ ζ B r : ℝ)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) (hr : 0 < r) (hW : B+2 ≤ a.W)
    (hc' : C ≤ a.C) (hσ : σ ≤ a.ρ) (hσ' : σ < 1) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {s : ℕ} {A : Finset (Fin s × Fin s)}
      {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
      (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
      (Y : Finset (Fin s)) (δ : ℝ) (p J : ℕ),
      Equilibrio A C σ M u v → s ≤ n → a.c*(n:ℝ) ≤ s →
      ReinasFisica.Enlace.Fisica A M C σ ζ B r → libre A D Y →
      |δ| ≤ pesoOrden n J lam →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = Campo.masa A D Y ∧ T L = origen u v M + δ ∧
        Ramas a d n J p U w T L Y.card := by
  filter_upwards [Torres.fisica a d C σ ζ B r hC hd hr hW hc' hσ hσ'] with n hn
  intro s A M u v D Y δ p J he hs hc hh hl hδ
  obtain ⟨U,w,T,L,hm,ht,hR⟩ := hn D δ p J he hs hc hh hδ
  exact ⟨U,w,T,L,hm.trans (masaLibre hl).symm,ht,amplia hR (Nat.zero_le _)⟩

def vetos (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (i j : Fin s) : Finset (Fin s × Fin s) :=
  univ.filter fun x => (i,x.1) ∈ A ∧ (j,x.2) ∈ A ∧ x.1 ≠ x.2 ∧ D (i,x.1) (j,x.2)

def par (i j : Fin s) (x : Fin s × Fin s) : Finset (Fin s × Fin s) :=
  {(i,x.1),(j,x.2)}

theorem dos (hij : i ≠ j) (x : Fin s × Fin s) : (par i j x).card = 2 :=
  card_pair (fun h => hij (congrArg Prod.fst h))

theorem ejes (hij : i ≠ j) {x : Fin s × Fin s} (hx : x ∈ vetos A D i j) :
    ejesLibres (par i j x) := by
  have hxy := (mem_filter.mp hx).2.2.2.1
  constructor <;> intro a ha b hb he <;>
    simp only [par,Finset.mem_coe,mem_insert,mem_singleton] at ha hb <;>
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | rfl | exact (hij he).elim | exact (hij he.symm).elim |
      exact (hxy he).elim | exact (hxy he.symm).elim

theorem asigna (τ : Equiv.Perm (Fin s)) (x : Fin s × Fin s) :
    enPerm (par i j x) τ ↔ x = (τ i,τ j) := by
  constructor
  · intro h
    exact Prod.ext (h (i,x.1) (mem_insert_self _ _)).symm
      (h (j,x.2) (mem_insert_of_mem (mem_singleton_self _))).symm
  · rintro rfl e he
    simp only [par,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> rfl

theorem parIff (hD : Symmetric D) (hij : i ≠ j) (τ : Equiv.Perm (Fin s))
    (hτ : ∀ k, (k,τ k) ∈ A) :
    Campo.parcial A D {i,j} τ ↔ (τ i,τ j) ∉ vetos A D i j := by
  have hv : (τ i,τ j) ∈ vetos A D i j ↔ D (i,τ i) (j,τ j) := by
    simp [vetos,hτ,τ.injective.ne hij]
  rw [hv]
  constructor
  · exact fun h => h.2 i (by simp) j (by simp) hij
  · intro h
    refine ⟨hτ,?_⟩
    intro k hk l hl hkl
    simp only [mem_insert,mem_singleton] at hk hl
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
    · exact (hkl rfl).elim
    · exact h
    · exact fun e => h (hD e)
    · exact (hkl rfl).elim

def escala (u v : Fin s → ℝ) := (∏ i, u i) * ∏ j, v j

theorem permuta (he : Equilibrio A C σ M u v) (τ : Equiv.Perm (Fin s)) :
    escala u v * ∏ k, M k (τ k) = if ∀ k, (k,τ k) ∈ A then (1:ℝ) else 0 := by
  have h : (∏ k, if (k,τ k) ∈ A then (1:ℝ) else 0) = escala u v * ∏ k, M k (τ k) := by
    simp_rw [he.2.2.2.1]
    rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp τ v]
    rfl
  rw [← h]
  by_cases hτ : ∀ k, (k,τ k) ∈ A
  · simp [hτ]
  · rw [if_neg hτ]
    push_neg at hτ
    obtain ⟨k,hk⟩ := hτ
    exact prod_eq_zero (mem_univ k) (if_neg hk)

theorem descuenta (he : Equilibrio A C σ M u v) (hD : Symmetric D) (hij : i ≠ j)
    (τ : Equiv.Perm (Fin s)) :
    (if Campo.parcial A D {i,j} τ then (1:ℝ) else 0) =
      escala u v * ((∏ k, M k (τ k)) - ∑ x ∈ vetos A D i j,
        if enPerm (par i j x) τ then ∏ k, M k (τ k) else 0) := by
  simp_rw [asigna]
  rw [sum_ite_eq',mul_sub,mul_ite,mul_zero,permuta he]
  by_cases ht : ∀ k, (k,τ k) ∈ A
  · rw [if_pos ht]
    by_cases hx : (τ i,τ j) ∈ vetos A D i j <;> simp [parIff hD hij τ ht,hx]
  · simp [ht,show ¬Campo.parcial A D {i,j} τ from fun h => ht h.1]

theorem masaDos (he : Equilibrio A C σ M u v) (hD : Symmetric D) (hij : i ≠ j) :
    Campo.masa A D {i,j} = escala u v *
      (perHoja M - ∑ x ∈ vetos A D i j, masaPrescrita M (par i j x)) := by
  have ht : Campo.masa A D {i,j} =
      ∑ τ : Equiv.Perm (Fin s), if Campo.parcial A D {i,j} τ then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [ht,sum_congr rfl (fun τ _ => descuenta he hD hij τ),← mul_sum,sum_sub_distrib]
  unfold perHoja masaPrescrita
  conv => rhs; rhs; rhs; rw [sum_comm]

theorem menores (he : Equilibrio A C σ M u v) (hD : Symmetric D) (hij : i ≠ j) :
    Campo.masa A D {i,j} = escala u v * (perHoja M -
      ∑ x ∈ vetos A D i j, if h : ejesLibres (par i j x) then
        M i x.1 * M j x.2 * perHoja (menor ((par i j x).image Prod.fst) (prolonga h) M)
      else 0) := by
  rw [masaDos he hD hij]
  refine congrArg (fun t => escala u v * (perHoja M - t)) (sum_congr rfl ?_)
  intro x hx
  have hl := ejes hij hx
  have hne : (i,x.1) ≠ (j,x.2) := fun h => hij (congrArg Prod.fst h)
  rw [dif_pos hl,masaConMenor M hl]
  have hp : (∏ e ∈ par i j x, M e.1 e.2) = M i x.1 * M j x.2 := by
    rw [par,prod_insert (by simp [hne]),prod_singleton]
  rw [hp]

def saldo (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (M : Fin s → Fin s → ℝ) (i j : Fin s) : ℝ :=
  1 - ∑ x ∈ vetos A D i j, pIncluye M (par i j x)

theorem normaliza (he : Equilibrio A C σ M u v) (hD : Symmetric D) (hij : i ≠ j)
    (hp : 0 < perHoja M) :
    Campo.masa A D {i,j} = saldo A D M i j * (escala u v * perHoja M) := by
  rw [masaDos he hD hij,saldo]
  simp only [pIncluye,← sum_div]
  field_simp
  ring

theorem legal (he : Equilibrio A C σ M u v) (hD : Symmetric D) (hij : i ≠ j)
    (hp : 0 < perHoja M) :
    saldo A D M i j = activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ ({i,j} : Finset (Fin s))) := by
  have hn := Campo.normaliza D he.2.2.2.1 hp he.2.2.2.2 {i,j}
  rw [normaliza he hD hij hp,Real.exp_add,Real.exp_log he.2.2.2.2,Real.exp_log hp,
      mul_comm (saldo A D M i j)] at hn
  exact mul_left_cancel₀ (mul_pos he.2.2.2.2 hp).ne' hn

theorem simetria (he : Equilibrio A C σ M u v) (hD : Symmetric D) (hij : i ≠ j)
    (hp : 0 < perHoja M) : saldo A D M i j = saldo A D M j i := by
  rw [legal he hD hij hp,legal he hD hij.symm hp]
  exact congrArg (fun Y : Finset (Fin s) =>
    activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y)) (pair_comm i j)

theorem simetrica (he : Equilibrio A C σ M u v) (hD : Symmetric D) (i j : Fin s) :
    saldo A D M i j = saldo A D M j i := by
  by_cases hij : i = j
  · rw [hij]
  rcases (Prescribe.perPos he.1).eq_or_lt with hp|hp
  · simp [saldo,pIncluye,← hp]
  exact simetria he hD hij hp

theorem techo (he : Equilibrio A C σ M u v) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (i j : Fin s) : saldo A D M i j ≤ 1 := by
  unfold saldo
  apply sub_le_self
  exact sum_nonneg fun _ _ => div_nonneg (Prescribe.masaPos he.1 _) (Prescribe.perPos he.1)

/-- Se multiplica una única fila por el factor restante tras retirar los
vetos. La máscara, sus etiquetas y la matriz de equilibrio se conservan. -/
def peso (i : Fin s) (z : ℝ) (e : Finset ℕ) := if i.val ∈ e then z else 1

def plano (hs : s ≤ n) (A : Finset (Fin s × Fin s)) (i : Fin s) (z : ℝ) :
    PlanoTorres s (Torres.atomos n A) (Torres.lineas n s) (peso i z) where
  fila := (Torres.plano hs A).fila
  col := (Torres.plano hs A).col
  V := (Torres.plano hs A).V
  hf := (Torres.plano hs A).hf
  hc := (Torres.plano hs A).hc
  hfc := (Torres.plano hs A).hfc
  hfv := (Torres.plano hs A).hfv
  hcv := (Torres.plano hs A).hcv
  particion := (Torres.plano hs A).particion
  vacantes := (Torres.plano hs A).vacantes
  noVacio e he _ := (Torres.plano hs A).noVacio e he one_ne_zero
  enFila e he _ := (Torres.plano hs A).enFila e he one_ne_zero
  enV e he _ := (Torres.plano hs A).enV e he one_ne_zero

theorem tipos (hs : s ≤ n) (A : Finset (Fin s × Fin s)) (i : Fin s) (hz : 0 < z) :
    Tipos (∅ : Finset (Fin n)) (Torres.atomos n A) (peso i z) (Torres.lineas n s) := by
  refine ⟨by simp,?_⟩
  intro e he
  refine ⟨?_,fun _ => ((Torres.tipos hs A).2 e he).2 zero_lt_one⟩
  unfold peso
  split
  · exact hz.le
  · exact zero_le_one

theorem entrada (hs : s ≤ n) (A : Finset (Fin s × Fin s)) (i : Fin s) (z : ℝ) (k l : Fin s) :
    (plano hs A i z).entrada k l =
      (if k = i then z else 1) * (if (k,l) ∈ A then (1:ℝ) else 0) := by
  rw [← Torres.entrada hs A k l]
  have hi : i.val ∈ Torres.par n (k,l) ↔ k = i := by
    simp only [Torres.par,mem_insert,mem_singleton]
    omega
  change (if Torres.par n (k,l) ∈ fibrasFila (Torres.atomos n A) (Torres.lineas n s)
    then peso i z (Torres.par n (k,l)) else 0) = (if k = i then z else 1) *
      (if Torres.par n (k,l) ∈ fibrasFila (Torres.atomos n A) (Torres.lineas n s)
        then (1:ℝ) else 0)
  simp [peso,hi,mul_ite]

theorem pondera (he : Equilibrio A C σ M u v) (hs : s ≤ n) (hc : a.c*(n:ℝ) ≤ s)
    (hC : C ≤ a.C) (hσ : σ ≤ a.ρ) (hz : 0 < z) (i : Fin s) (p : ℕ)
    (h : Torres.Cola a d n J M (δ - Real.log z)) :
    ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = z * (escala u v * perHoja M) ∧ T L = origen u v M + δ ∧
      Ramas a d n J p U w T L 0 := by
  let f : Fin s → ℝ := fun k => (if k = i then z else 1) * u k
  let q := Real.log z + Real.log (escala u v)
  have hq : Real.exp q = z * escala u v := by
    unfold q
    rw [Real.exp_add,Real.exp_log hz,
      Real.exp_log (show 0 < escala u v from he.2.2.2.2)]
  let H := plano hs A i z
  have hE (k l) : H.entrada k l = f k * v l * M k l := by
    rw [show H = plano hs A i z from rfl,entrada,he.2.2.2.1]
    unfold f
    ring
  have hQ : (∏ x ∈ H.V, peso i z {x}) * ((∏ k, f k) * ∏ l, v l) = Real.exp q := by
    rw [hq,show H.V = ∅ from rfl,prod_empty,one_mul]
    simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,if_true,escala,mul_assoc]
  refine ⟨Torres.atomos n A,peso i z,fun _ => origen u v M + δ,Torres.lineas n s,
    ?_,rfl,Torres.ramas (tipos hs A i hz) (P:=fun _ => origen u v M + δ) ?_ p⟩
  · rw [masaDeFibras (H.enlaza M f v q hE hQ),hq,mul_assoc]
  · refine ⟨s,H,M,f,v,q,hc,Torres.clase he hC hσ,he.2.1,he.2.2.1,hE,hQ,?_⟩
    have hx : origen u v M + δ - q = Real.log (perHoja M) + (δ - Real.log z) := by
      unfold origen q escala
      ring
    simp only [hx]
    exact h

/-- Para cada primera columna hay a lo sumo una segunda por sentido
diagonal. Basta inyectividad de la lista original de columnas. -/
theorem numero (R G : Fin s → Fin n) (hG : Function.Injective G)
    (A : Finset (Fin s × Fin s)) (i j : Fin s) :
    (vetos A (Precios.original R G) i j).card ≤ 2*s := by
  let f (x : Fin s × Fin s) := (x.1,if (R i).val + (G x.2).val =
    (R j).val + (G x.1).val then true else false)
  have hf : Set.InjOn f (vetos A (Precios.original R G) i j) := by
    rintro ⟨k,l⟩ hx ⟨k',l'⟩ hy he
    have e : k = k' := congrArg Prod.fst he
    subst k'
    have hb := congrArg Prod.snd he
    have hv := (mem_filter.mp hx).2.2.2.2
    have hw := (mem_filter.mp hy).2.2.2.2
    simp only [f] at hb
    simp only [Precios.original,Precios.atacan] at hv hw
    refine Prod.ext rfl (hG (Fin.ext ?_))
    change (G l).val = (G l').val
    split_ifs at hb <;> first | contradiction | omega
  rw [← card_image_of_injOn hf]
  exact (card_le_univ _).trans (by simp [mul_comm])

theorem desviacion (R G : Fin s → Fin n) (hG : Function.Injective G)
    (A : Finset (Fin s × Fin s)) {K : ℝ} (hij : i ≠ j)
    (h : ∀ T, |pIncluye M T| ≤ (K/s)^T.card) :
    |1 - saldo A (Precios.original R G) M i j| ≤ 2*K^2/s := by
  have hs : (0:ℝ) < s := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [saldo,sub_sub_cancel]
  let V := vetos A (Precios.original R G) i j
  calc
    _ ≤ ∑ _x ∈ V, (K/s)^2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      simpa only [dos hij] using h (par i j x)
    _ = V.card * (K/s)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(s:ℝ)) * (K/s)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast numero R G hG A i j
    _ = 2*K^2/s := by field_simp; ring

theorem positiva (hC : 1 ≤ C) (hσ : σ < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ (A : Finset (Fin s × Fin s))
      (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ), Equilibrio A C σ M u v →
      ∀ {n : ℕ} (R G : Fin s → Fin n), Function.Injective G →
      ∀ i j : Fin s, i ≠ j → 0 < saldo A (Precios.original R G) M i j := by
  obtain ⟨K,_,hk⟩ := Prescribe.uniforme hC hσ
  filter_upwards [hk,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (2*K^2)]
    with s hs hs'
  intro A M u v he n R G hG i j hij
  have h : (0:ℝ) < s := by exact_mod_cast he.1.tam
  have h₁ := desviacion R G hG A hij (hs M he.1 he.2.1 he.2.2.1)
  have h₂ := h₁.trans_lt ((div_lt_one h).mpr hs')
  exact (sub_lt_self_iff _).mp ((le_abs_self _).trans_lt h₂)

/-- Criterio de pago en la máscara original. La cota local de γ de la
base aporta la positividad de la permanente y la estimación de la cola. -/
theorem pareja (a : Escala lam) (d : ℕ) (C σ ζ B r : ℝ)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) (hr : 0 < r) (hW : B+2 ≤ a.W)
    (hc' : C ≤ a.C) (hσ : σ ≤ a.ρ) (hσ' : σ < 1) (h₁ : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {s : ℕ} {A : Finset (Fin s × Fin s)}
      {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
      (R G : Fin s → Fin n) (i j : Fin s) (δ : ℝ) (p J : ℕ),
      Equilibrio A C σ M u v → s ≤ n → a.c*(n:ℝ) ≤ s →
      ReinasFisica.Enlace.Fisica A M C σ ζ B r → Function.Injective G → i ≠ j →
      |δ - Real.log (saldo A (Precios.original R G) M i j)| ≤ pesoOrden n J lam →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = Campo.masa A (Precios.original R G) {i,j} ∧
        T L = origen u v M + δ ∧ Ramas a d n J p U w T L ({i,j} : Finset (Fin s)).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ReinasRetorno.Menores.umbral B hr).and (positiva h₁ hσ'))
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [Torres.estable a hC hd,(hNat.const_mul_atTop a.hc).eventually_ge_atTop (N:ℝ)]
    with n hn hn'
  intro s A M u v R G i j δ p J he hs hc hh hG hij hδ
  have hNs : N ≤ s := by exact_mod_cast hn'.trans hc
  obtain ⟨ht,hpos⟩ := hN s hNs
  have hz := hpos A M u v he R G hG i j hij
  have hp := Torres.pisoFisico he hσ' hh ht hW
  have hm : 0 < perHoja M := by
    have ha : perHoja M = Real.exp (logUnif s) * Hhoja M := by
      simpa using normalizaHoja he.1.tam M 0
    rw [ha]
    exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hp)
  obtain ⟨U,w,T,L,hz',ht',hR⟩ := pondera he hs hc hc' hσ hz i p
    (hn M hc (Torres.clase he hc' hσ) he.2.1 he.2.2.1 hp J _ hδ)
  have hD : Symmetric (Precios.original R G) := Precios.simetria _ _
  exact ⟨U,w,T,L,hz'.trans (normaliza he hD hij hm).symm,ht',amplia hR (Nat.zero_le _)⟩

theorem logUniforme (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℕ in atTop, ∀ (A : Finset (Fin s × Fin s))
      (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ), Equilibrio A C σ M u v →
      ∀ {n : ℕ} (R G : Fin s → Fin n), Function.Injective G →
      ∀ i j : Fin s, i ≠ j → |Real.log (saldo A (Precios.original R G) M i j)| ≤ 4*K^2/s := by
  obtain ⟨K,hK,hk⟩ := Prescribe.uniforme hC hσ
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*K^2)]
    with s hs hs'
  intro A M u v he n R G hG i j hij
  have h : (0:ℝ) < s := by exact_mod_cast he.1.tam
  have h₁ := desviacion R G hG A hij (hs M he.1 he.2.1 he.2.2.1)
  have h₂ : 2*K^2/s ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith only [hs'])
  have hlo : 1 - 2*K^2/s ≤ saldo A (Precios.original R G) M i j := by
    linarith only [(le_abs_self _).trans h₁]
  refine (ReinasNexos.Escala.logCerca (by positivity) h₂ hlo (techo he _ i j)).trans_eq ?_
  ring

/-- Se conservan 2J+1 términos, de manera que el umbral no dependa de J. -/
def taylor (J : ℕ) (z : ℝ) : ℝ :=
  -(∑ k ∈ range (2*J+1), (1-z)^(k+1) / ((k:ℝ)+1))

theorem resto (a : Escala lam) (hn : 0 < n) (J : ℕ)
    (hs : |1-z| ≤ 1/2) (hq : |1-z|^2 ≤ 1/(4*(n:ℝ))) :
    |taylor J z - Real.log z| ≤ pesoOrden n J lam / 2 := by
  have he := Real.abs_log_sub_add_sum_range_le (hs.trans_lt (by norm_num : (1:ℝ)/2 < 1)) (2*J+1)
  rw [sub_sub_cancel] at he
  have ht : |taylor J z - Real.log z| ≤ |1-z|^(2*J+1+1)/(1-|1-z|) := by
    unfold taylor
    rw [sub_eq_add_neg,← neg_add,abs_neg]
    exact he
  have hp : |1-z|^(2*J+1+1) ≤ 1/(4*(n:ℝ)^(J+1)) := by
    rw [show 2*J+1+1 = 2*(J+1) by omega,pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hq (J+1)).trans ?_
    rw [div_pow,one_pow,mul_pow]
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ J+1 by omega))
  calc
    _ ≤ 1/(4*(n:ℝ)^(J+1))/(1/2) := ht.trans (div_le_div₀ (by positivity) hp
      (by norm_num) (by linarith only [hs]))
    _ = 1/(n:ℝ)^(J+1)/2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (Torres.potencias a hn J).1 (by norm_num)

theorem taylorUniforme (a : Escala lam) (hC : 1 ≤ C) (hσ : σ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (A : Finset (Fin s × Fin s))
      (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ), Equilibrio A C σ M u v →
      a.c*(n:ℝ) ≤ s → ∀ R G : Fin s → Fin n, Function.Injective G →
      ∀ i j : Fin s, i ≠ j → ∀ J : ℕ,
      let z := saldo A (Precios.original R G) M i j;
      |taylor J z - Real.log z| ≤ pesoOrden n J lam / 2 := by
  obtain ⟨K,_,hk⟩ := Prescribe.uniforme hC hσ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  let B := 2*K^2/a.c
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [(hNat.const_mul_atTop a.hc).eventually_ge_atTop (N:ℝ),
    hNat.eventually_ge_atTop (2*B),hNat.eventually_ge_atTop (4*B^2),eventually_gt_atTop 0]
      with n h₀ h₁ h₂ hn
  intro s A M u v he hs R G hG i j hij J z
  have hNs : N ≤ s := by exact_mod_cast h₀.trans hs
  have hc := a.hc
  have hx : |1-z| ≤ B/n := by
    refine (desviacion R G hG A hij (hN s hNs M he.1 he.2.1 he.2.2.1)).trans ?_
    unfold B
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs
  refine resto a hn J (hx.trans ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by linarith only [h₁]))) ?_
  refine (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ?_
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end
end ReinasTriple.Activas
