import ReinasContraccion

/-! Cara vacía. Las columnas se codifican desde n, aunque la máscara
sólo tenga s filas. Cada casilla permitida aporta un átomo de peso uno. -/
namespace ReinasSaldo.Torres
open Finset Filter ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasEmpareja ReinasEmpareja.Llegada ReinasContraccion
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Corta Ramas uniformeRelativa)
open ReinasDiscos.Ancla (Clase)
open ReinasNexos.Escala (Equilibrio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

variable {n s J p d : ℕ} {lam C σ δ : ℝ} {a : Escala lam}
    {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {A : Finset (Fin s × Fin s)}

def par (n : ℕ) (x : Fin s × Fin s) : Finset ℕ := {x.1.val,n+x.2.val}

def atomos (n : ℕ) (A : Finset (Fin s × Fin s)) : Atomos := A.image (par n)

def lineas (n s : ℕ) : Finset ℕ :=
  (univ.image (fun i : Fin s => i.val)) ∪ (univ.image (fun j : Fin s => n+j.val))

theorem ejes (n s k : ℕ) : k ∈ lineas n s ↔
    (∃ i : Fin s, k = i.val) ∨ (∃ j : Fin s, k = n+j.val) := by
  simp [lineas,eq_comm]

theorem inyectiva (hs : s ≤ n) : Function.Injective (par (s:=s) n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have hi : i.val ∈ par n (k,l) := by rw [← h]; exact mem_insert_self _ _
  have hj : n+j.val ∈ par n (k,l) := by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _)
  simp only [par,mem_insert,mem_singleton] at hi hj
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem situado (x : Fin s × Fin s) : par n x ⊆ lineas n s := by
  intro k hk
  rw [ejes]
  rcases mem_insert.mp hk with h|h
  · exact .inl ⟨x.1,h⟩
  · exact .inr ⟨x.2,mem_singleton.mp h⟩

def plano (hs : s ≤ n) (A : Finset (Fin s × Fin s)) :
    PlanoTorres s (atomos n A) (lineas n s) (fun _ => 1) where
  fila i := i.val
  col j := n+j.val
  V := ∅
  hf := fun _ _ h => Fin.ext h
  hc := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  hfc := by intro i j; omega
  hfv := by simp
  hcv := by simp
  particion := by intro k; simp [ejes]
  vacantes := by simp
  noVacio := by
    intro e he _
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    exact ⟨_,mem_insert_self _ _⟩
  enFila := by
    intro e he _ i hi
    obtain ⟨⟨k,l⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    simp only [par,mem_insert,mem_singleton] at hi
    have h : i = k := Fin.ext (by omega)
    subst k
    exact ⟨l,rfl⟩
  enV := by simp

theorem entrada (hs : s ≤ n) (A : Finset (Fin s × Fin s)) (i j : Fin s) :
    (plano hs A).entrada i j = if (i,j) ∈ A then 1 else 0 := by
  have he : par n (i,j) ∈ fibrasFila (atomos n A) (lineas n s) ↔ (i,j) ∈ A := by
    constructor
    · intro h
      obtain ⟨x,hx,hij⟩ := mem_image.mp (mem_filter.mp h).1
      exact (inyectiva hs hij) ▸ hx
    · intro h
      exact mem_filter.mpr ⟨mem_image_of_mem _ h,situado _⟩
  change (if par n (i,j) ∈ fibrasFila (atomos n A) (lineas n s) then (1:ℝ) else 0) = _
  simp only [he]

theorem tipos (hs : s ≤ n) (A : Finset (Fin s × Fin s)) :
    Tipos (∅ : Finset (Fin n)) (atomos n A) (fun _ => 1) (lineas n s) := by
  refine ⟨by simp,?_⟩
  intro e he
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  exact ⟨zero_le_one,fun _ => .inr (.inl ⟨i.castLE hs,j.castLE hs,rfl⟩)⟩

theorem solo (hs : s ≤ n) (A : Finset (Fin s × Fin s)) :
    SoloTorres (atomos n A) (fun _ => 1) (lineas n s) :=
  vaciaDeTorres (tipos hs A) .inicio

/-- La identidad de masa no exige la existencia de un equilibrio. -/
theorem masa (hs : s ≤ n) (A : Finset (Fin s × Fin s))
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) :
    masaActiva (atomos n A) (fun _ => 1) (lineas n s) = Campo.masa A D ∅ := by
  let I (i j : Fin s) : ℝ := if (i,j) ∈ A then 1 else 0
  have h := (plano hs A).enlaza I (fun _ => 1) (fun _ => 1) 0
    (by intro i j; simp [entrada,I]) (by simp)
  rw [masaDeFibras h,Real.exp_zero,one_mul,perHoja]
  have ht : Campo.masa A D ∅ =
      ∑ τ : Equiv.Perm (Fin s), if Campo.parcial A D ∅ τ then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [ht]
  refine sum_congr rfl fun τ _ => ?_
  by_cases hτ : ∀ i, (i,τ i) ∈ A
  · simp [Campo.parcial,I,hτ]
  · have ht' := hτ
    push_neg at ht'
    obtain ⟨i,hi⟩ := ht'
    rw [prod_eq_zero (mem_univ i) (by simp [I,hi]),if_neg (fun h => hτ h.1)]

theorem unico {U : Atomos} {w : Finset ℕ → ℝ} {L B : Finset ℕ}
    {T : Finset (Fin n)} (h : Alcance U w L (∅ : Finset (Fin n)) B T) :
    B = L ∧ T = ∅ := by
  induction h with
  | inicio => exact ⟨rfl,rfl⟩
  | hijo _ hj _ _ ih =>
    rw [ih.2] at hj
    simp at hj

theorem ramas {U : Atomos} {w P : Finset ℕ → ℝ} {L : Finset ℕ}
    (ht : Tipos (∅ : Finset (Fin n)) U w L) (hc : Corta a d n J U w L (P L)) (p : ℕ) :
    Ramas a d n J p U w P L 0 := by
  refine ⟨∅,le_rfl,ht,?_⟩
  intro B T h
  obtain ⟨rfl,rfl⟩ := unico h
  exact ⟨fun _ => hc,fun hn => (hn (vaciaDeTorres ht .inicio)).elim⟩

theorem clase (he : Equilibrio A C σ M u v) (hC : C ≤ a.C) (hσ : σ ≤ a.ρ) :
    Clase M a.C a.ρ :=
  ⟨he.1.tam,he.1.uno.trans hC,fun i j => ⟨(he.1.entrada i j).1,
    (he.1.entrada i j).2.trans hC⟩,he.1.operador.trans hσ⟩

/-- Los únicos datos que requiere la parte escalar de Corta. -/
def Cola (a : Escala lam) (d n J : ℕ) (M : Fin s → Fin s → ℝ) (δ : ℝ) : Prop :=
  let g := Real.log (perHoja M) + δ - logUnif s;
  -g ≤ a.W ∧ 2*(|corta M (largo d J n)*Real.exp (-g)-1| + 1/(n:ℝ)^(J+1)) ≤
    caja (comun a J)*pesoOrden n J lam

theorem hoja (he : Equilibrio A C σ M u v) (hs : s ≤ n) (hc : a.c*(n:ℝ) ≤ s)
    (hC : C ≤ a.C) (hσ : σ ≤ a.ρ) (h : Cola a d n J M δ) :
    Corta a d n J (atomos n A) (fun _ => 1) (lineas n s) (origen u v M + δ) := by
  refine ⟨s,plano hs A,M,u,v,Real.log ((∏ i, u i) * ∏ j, v j),hc,clase he hC hσ,
    he.2.1,he.2.2.1,?_,?_,?_⟩
  · intro i j
    rw [entrada]
    exact he.2.2.2.1 i j
  · rw [Real.exp_log he.2.2.2.2]
    simp
  · have hx : origen u v M + δ - Real.log ((∏ i, u i) * ∏ j, v j) =
        Real.log (perHoja M) + δ := by unfold origen; ring
    simp only [hx]
    exact h

theorem vacia (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (q : Finset (Fin s) → ℝ) (p : ℕ)
    (he : Equilibrio A C σ M u v) (hs : s ≤ n) (hc : a.c*(n:ℝ) ≤ s)
    (hC : C ≤ a.C) (hσ : σ ≤ a.ρ) (h : Cola a d n J M (q ∅)) :
    ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D ∅ ∧ T L = origen u v M + Filas.cuenta q ∅ ∧
      Ramas a d n J p U w T L 0 := by
  refine ⟨atomos n A,fun _ => 1,fun _ => origen u v M + q ∅,lineas n s,
    masa hs A D,by simp [Filas.cuenta],?_⟩
  exact ramas (tipos hs A) (P:=fun _ => origen u v M + q ∅) (hoja he hs hc hC hσ h) p

/-- Margen entre el presupuesto común y la pérdida por perturbación. -/
theorem margen (a : Escala lam) (J : ℕ) : 8 ≤ caja (comun a J) := by
  have ht : 1 ≤ tope a J := (le_max_left _ _).trans (recorte a J)
  have h : 2 ≤ comun a J := by unfold comun; linarith
  have hp : 0 ≤ comun a J := by linarith
  have h' : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  calc
    (8:ℝ) ≤ 2 + (3*2*1+1)*2 := by norm_num
    _ ≤ caja (comun a J) := by unfold caja; gcongr

theorem potencias (a : Escala lam) (hn : 0 < n) (J : ℕ) :
    1/(n:ℝ)^(J+1) ≤ pesoOrden n J lam ∧ pesoOrden n J lam ≤ 1 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  unfold pesoOrden
  constructor
  · rw [← Real.rpow_natCast,one_div,← Real.rpow_neg (by positivity : 0 ≤ (n:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le h
    push_cast
    exact neg_le_neg (mul_le_of_le_one_left (by positivity) a.hl1)
  · exact Real.rpow_le_one_of_one_le_of_nonpos h
      (neg_nonpos.mpr (mul_nonneg a.hl.le (by positivity)))

theorem factor (hs : 0 < s) (hH : 0 < Hhoja M) :
    Real.log (perHoja M) = logUnif s + Real.log (Hhoja M) := by
  have h : perHoja M = Real.exp (logUnif s) * Hhoja M := by
    simpa using normalizaHoja hs M 0
  rw [h,Real.log_mul (Real.exp_pos _).ne' hH.ne',Real.log_exp]

theorem estable (a : Escala lam) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (M : Fin s → Fin s → ℝ), a.c*(n:ℝ) ≤ s →
      Clase M a.C a.ρ → (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
      Real.exp (1-a.W) ≤ Hhoja M → ∀ J : ℕ, ∀ δ : ℝ,
      |δ| ≤ pesoOrden n J lam → Cola a d n J M δ := by
  filter_upwards [uniformeRelativa a hC hd,eventually_gt_atTop 0] with n h hn
  intro s M hc hM hf hg hH J δ hδ
  have hp := (Real.exp_pos _).trans_le hH
  obtain ⟨h₁,h₂⟩ := potencias a hn J
  have hb := hδ.trans h₂
  let g := Real.log (perHoja M) + δ - logUnif s
  have he : g = Real.log (Hhoja M) + δ := by
    unfold g
    rw [factor hM.tam hp]
    ring
  have hw : -g ≤ a.W := by
    have hh := Real.log_le_log (Real.exp_pos _) hH
    rw [Real.log_exp] at hh
    linarith only [hh,he,(abs_le.mp hb).1]
  have hrel := h M hc hM hf hg g hw J
  have hv : Hhoja M * Real.exp (-g) = Real.exp (-δ) := by
    rw [he,neg_add,Real.exp_add,← mul_assoc,Real.exp_neg,Real.exp_log hp,
      mul_inv_cancel₀ hp.ne',one_mul]
  rw [hv,abs_sub_comm] at hrel
  have he' := Real.abs_exp_sub_one_le (show |-δ| ≤ 1 by rwa [abs_neg])
  rw [abs_neg] at he'
  have htri := abs_sub_le (corta M (largo d J n) * Real.exp (-g)) (Real.exp (-δ)) 1
  refine ⟨hw,?_⟩
  change 2*(|corta M (largo d J n)*Real.exp (-g)-1| + 1/(n:ℝ)^(J+1)) ≤ _
  have hbox := mul_le_mul_of_nonneg_right (margen a J) ((abs_nonneg _).trans hδ)
  linarith only [htri,hrel,he',hδ,h₁,hbox]

/-- Un único corte, anterior al número de filas y al orden, basta para
obtener una cota inferior relativa a partir de capas finitas. -/
theorem fijo (a : Escala lam) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (M : Fin s → Fin s → ℝ),
      a.c*(n:ℝ) ≤ s → Clase M a.C a.ρ →
      (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
      |Hhoja M - corta M l| ≤ ε := by
  obtain ⟨B,hB,h⟩ := ReinasRamas.Llegada.sinPrefijo a hC hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨k,hk⟩ := exists_nat_gt (B/ε+1)
  have hk' : 1 ≤ (k:ℝ) := by linarith [div_nonneg hB hε.le]
  have hk0 : 0 < k := by exact_mod_cast (zero_lt_one.trans_le hk' : (0:ℝ) < k)
  have hε' : B / (k:ℝ)^(0+2) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)^(0+2))).mpr
    have h' : B ≤ (k:ℝ)*ε := (div_le_iff₀ hε).mp (by linarith)
    rw [mul_comm ε]
    exact h'.trans (mul_le_mul_of_nonneg_right
      (by norm_num; nlinarith : (k:ℝ) ≤ (k:ℝ)^(0+2)) hε.le)
  refine ⟨largo d 0 k,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [(hNat.const_mul_atTop a.hc).eventually_ge_atTop (N:ℝ)] with n hn
  intro s M hs hM hf hg
  have hNs : N ≤ s := by exact_mod_cast hn.trans hs
  exact (hN s hNs M hM hf hg k hk0 0).trans hε'

theorem prefijo (a : Escala lam) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∃ l : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (M : Fin s → Fin s → ℝ),
      a.c*(n:ℝ) ≤ s → Clase M a.C a.ρ →
      (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
      Real.exp (1-a.W) + 1/2 ≤ corta M l → ∀ J : ℕ, ∀ δ : ℝ,
      |δ| ≤ pesoOrden n J lam → Cola a d n J M δ := by
  obtain ⟨l,h⟩ := fijo a hC hd (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨l,?_⟩
  filter_upwards [h,estable a hC hd] with n h₁ h₂
  intro s M hs hM hf hg hh
  apply h₂ M hs hM hf hg
  linarith only [hh,(abs_le.mp (h₁ M hs hM hf hg)).1]

theorem uniforme (a : Escala lam) (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∃ l : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ {s : ℕ} {A : Finset (Fin s × Fin s)}
      {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
      (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
      (q : Finset (Fin s) → ℝ) (p J : ℕ),
      Equilibrio A C σ M u v → s ≤ n → a.c*(n:ℝ) ≤ s → C ≤ a.C → σ ≤ a.ρ →
      Real.exp (1-a.W) + 1/2 ≤ corta M l → |q ∅| ≤ pesoOrden n J lam →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = Campo.masa A D ∅ ∧ T L = origen u v M + Filas.cuenta q ∅ ∧
        Ramas a d n J p U w T L 0 := by
  obtain ⟨l,h⟩ := prefijo a hC hd
  refine ⟨l,?_⟩
  filter_upwards [h] with n hn
  intro s A C σ M u v D q p J he hs hc hc' hσ hh hq
  exact vacia D q p he hs hc hc' hσ
    (hn M hc (clase he hc' hσ) he.2.1 he.2.2.1 hh J _ hq)

/-- La carta física ya contiene una cota inferior uniforme en la base.
Se usa el techo constante de Gamma.campo antes de escalarlo por s. -/
theorem pisoFisico {ζ B r W : ℝ} (he : Equilibrio A C σ M u v) (hσ : σ < 1)
    (h : ReinasFisica.Enlace.Fisica A M C σ ζ B r)
    (ht : ReinasRetorno.Menores.apta B r s) (hW : B+2 ≤ W) :
    Real.exp (1-W) ≤ Hhoja M := by
  obtain ⟨c,δ,L,α,b,R,N,β,hr,_,_,_,_,hL,plan,hh⟩ := h
  obtain ⟨x,y,hxy⟩ := ReinasFisica.Fisico.construccion (ReinasFisica.Fisico.deClase he hσ) hr
  obtain ⟨H,F,hg,h0,_⟩ := hh x y hxy
  have hs := he.1.tam
  have hc := hr.c0
  have hball : 0 ∈ Metric.ball (0 : ReinasFisica.Coordenadas.E s) (c*s) :=
    Metric.mem_ball_self (by positivity)
  have hu : Clase M (2*C) (1-(1-σ)/2) := by
    refine ⟨hs,by linarith [he.1.uno],fun i j => ⟨(he.1.entrada i j).1,?_⟩,
      he.1.operador.trans (by linarith)⟩
    linarith [(he.1.entrada i j).2,he.1.uno]
  have ha := ReinasFisica.Enlace.aplica (k:=s) plan hg hball (by omega) le_rfl hu h0
  obtain ⟨ε,hε,heq⟩ := ReinasFisica.Gamma.relativo hg hball
    (ReinasFisica.Gamma.noNeg (fun i j => (he.1.entrada i j).1)) ha
  let g := ReinasFisica.Gamma.campo H F 0
  have hnorm : ‖g‖ ≤ B := (ReinasFisica.Gamma.cota hg hball).trans hL
  have hlo : -(g.re) ≤ B := by
    have hneg := Complex.re_le_norm (-g)
    rw [Complex.neg_re,norm_neg] at hneg
    exact hneg.trans hnorm
  have hε' : 1/2 ≤ 1+ε := by linarith only [ht.2,hε,(abs_le.mp hε).1]
  rw [heq]
  calc
    _ ≤ Real.exp (g.re-1) := Real.exp_le_exp.mpr (by linarith only [hW,hlo])
    _ = Real.exp g.re * (Real.exp 1)⁻¹ := by rw [Real.exp_sub,div_eq_mul_inv]
    _ ≤ Real.exp g.re * (1+ε) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ hε'
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])

theorem fisica (a : Escala lam) (d : ℕ) (C σ ζ B r : ℝ)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) (hr : 0 < r) (hW : B+2 ≤ a.W)
    (hc' : C ≤ a.C) (hσ : σ ≤ a.ρ) (hσ' : σ < 1) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {s : ℕ} {A : Finset (Fin s × Fin s)}
      {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
      (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
      (δ : ℝ) (p J : ℕ),
      Equilibrio A C σ M u v → s ≤ n → a.c*(n:ℝ) ≤ s →
      ReinasFisica.Enlace.Fisica A M C σ ζ B r → |δ| ≤ pesoOrden n J lam →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = Campo.masa A D ∅ ∧ T L = origen u v M + δ ∧
        Ramas a d n J p U w T L 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ReinasRetorno.Menores.umbral B hr)
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [estable a hC hd,(hNat.const_mul_atTop a.hc).eventually_ge_atTop (N:ℝ)]
    with n hn hn'
  intro s A M u v D δ p J he hs hc hh hq
  have hNs : N ≤ s := by exact_mod_cast hn'.trans hc
  have hp := pisoFisico he hσ' hh (hN s hNs) hW
  simpa only [Filas.cuenta,powerset_empty,sum_singleton] using
    vacia D (fun _ => δ) p he hs hc hc' hσ
      (hn M hc (clase he hc' hσ) he.2.1 he.2.2.1 hp J _ hq)

end
end ReinasSaldo.Torres
