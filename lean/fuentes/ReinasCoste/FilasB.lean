import ReinasCoste.FilasMeta
import ReinasCoste.Red
import ReinasCoste.Conteo

/-!
# Pruebas: las aristas del campo en casillas (`LeyCampoEnCasillas`) y su tamaño (`LeyTamCasillas`)

Se demuestran sin hipótesis `tamCasillas : LeyTamCasillas` y `campoEnCasillas : LeyCampoEnCasillas`.

`LeyTamCasillas` sigue el recuento de lem:cost (`conteo`): las configuraciones de una red bien formada son
vectores enteros del ortogonal de sus formas, de dimensión d, y a lo sumo d coordenadas las determinan.

Para `LeyCampoEnCasillas` se usan redes generales (`fb_Red`): casillas, variables de línea con su familia,
ecuaciones «dos casillas en una línea» y «una casilla en la línea de una variable», y dos casillas de borde
opcionales. Las cuentas de dimensiones se llevan por rangos de las formas lineales.

1. H es la suma de un núcleo de cruce (una casilla en dos líneas de familias distintas) y del proyector
   (sin casillas). Cada producto de matrices compone núcleos por una variable intermedia; R^s se abre por el
   binomio y el campo truncado es una lista finita de núcleos con peso constante (`fb_campoTrunc`). Cada
   núcleo cumple un invariante: formas de ecuaciones y bordes independientes, 2c + a = d + ecuaciones +
   bordes, y bordes vacíos o variables sin incidencia sólo en familias axiales.
2. La red base de un diagrama tiene los sitios, las líneas de los nudos libres y la de la marca del campo,
   con las identidades entre sitios; su rango es el del diagrama (`fb_base_rango`). Los índices del valor
   que cumplen las identidades están en biyección con los de la red base (`fb_suma_SD`), y n^j por el valor
   es la suma sobre ellos con n veces el campo en cada par (`fb_valor_base`).
3. Se pega un núcleo en cada par del campo (`fb_Red.pega`); el rango crece en las ecuaciones y bordes de los
   núcleos (`rango_pega`). Al final se eliminan las variables con incidencia y las demás quedan como
   etiquetas libres axiales (`fb_Red.aRC`): sale una red de casillas bien formada con el mismo valor.
-/

namespace ReinasCoste

open Finset

/-! ## 1. Álgebra lineal de los rangos -/

/-- Si las formas de S se anulan en las coordenadas nuevas y las restricciones de ψ a ellas son
independientes, el rango crece en el número de formas de ψ. -/
theorem fb_rango_union {Z Y ι : Type} [Finite Z] [Fintype ι] (j : Y → Z) (S : Set (Z → ℝ))
    (hS : ∀ f ∈ S, ∀ y, f (j y) = 0) (ψ : ι → Z → ℝ)
    (hψ : LinearIndependent ℝ (fun i y => ψ i (j y))) :
    Module.finrank ℝ (Submodule.span ℝ (S ∪ Set.range ψ)) =
      Module.finrank ℝ (Submodule.span ℝ S) + Fintype.card ι := by
  let r : (Z → ℝ) →ₗ[ℝ] (Y → ℝ) := LinearMap.funLeft ℝ ℝ j
  have hr : ∀ i, r (ψ i) = fun y => ψ i (j y) := fun i => rfl
  have hli : LinearIndependent ℝ ψ := LinearIndependent.of_comp r hψ
  have hker : Submodule.span ℝ S ≤ LinearMap.ker r := by
    rw [Submodule.span_le]
    intro f hf
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext y
    exact hS f hf y
  have hinf : Submodule.span ℝ S ⊓ Submodule.span ℝ (Set.range ψ) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv.2
    have h0 : r (∑ i, c i • ψ i) = 0 := hker hv.1
    rw [map_sum] at h0
    simp only [map_smul, hr] at h0
    have hc := (Fintype.linearIndependent_iff.1 hψ) c h0
    rw [Submodule.mem_bot]
    simp [hc]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ S) (Submodule.span ℝ (Set.range ψ))
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hli, ← Submodule.span_union] at h
  exact h

/-- Una aplicación lineal inyectiva conserva el rango de un conjunto. -/
theorem fb_rango_imagen {M M' : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']
    (f : M →ₗ[ℝ] M') (hf : Function.Injective f) (S : Set M) :
    Module.finrank ℝ (Submodule.span ℝ (f '' S)) = Module.finrank ℝ (Submodule.span ℝ S) := by
  rw [Submodule.span_image]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf _)).symm

/-! ## 2. Redes generales -/

/-- Índice de la línea de familia F de una casilla. -/
def fb_lin {n : ℕ} (F : Fam) (e : Fin n × Fin n) : ℤ := idx F (e.1 : ℤ) (e.2 : ℤ)

/-- La línea de una casilla es física. -/
theorem fb_lin_mem {n : ℕ} (F : Fam) (e : Fin n × Fin n) : fb_lin F e ∈ lineasFis n F := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  cases F <;> simp only [fb_lin, idx, lineasFis, mem_Ico, mem_Ioo] <;> omega

/-- Ecuación de una red general: dos casillas en la misma línea de F, o una casilla en la línea de una
variable. -/
inductive fb_Ec (γ τ : Type)
  | cc (F : Fam) (α β : γ)
  | cl (α : γ) (u : τ)

/-- Las coordenadas reales de una red general: dos por casilla y una por variable. -/
abbrev fb_V (γ τ : Type) := (γ × Fin 2) ⊕ τ

/-- La forma de la línea de familia F de la casilla α. -/
def fb_cas {γ τ : Type} [DecidableEq γ] (F : Fam) (α : γ) : fb_V γ τ → ℝ :=
  Sum.elim (fun v => if v.1 = α then cf F v.2 else 0) (fun _ => 0)

/-- La coordenada de una variable. -/
def fb_var {γ τ : Type} [DecidableEq τ] (u : τ) : fb_V γ τ → ℝ :=
  Sum.elim (fun _ => 0) (fun w => if w = u then 1 else 0)

namespace fb_Ec

variable {γ τ : Type}

/-- La ecuación se cumple en las casillas z y las líneas w. -/
def cumple {n : ℕ} (fam : τ → Fam) : fb_Ec γ τ → (γ → Fin n × Fin n) → (τ → ℤ) → Prop
  | cc F α β, z, _ => fb_lin F (z α) = fb_lin F (z β)
  | cl α u, z, w => fb_lin (fam u) (z α) = w u

/-- La forma lineal de la ecuación. -/
def forma [DecidableEq γ] [DecidableEq τ] (fam : τ → Fam) : fb_Ec γ τ → fb_V γ τ → ℝ
  | cc F α β => fb_cas F α - fb_cas F β
  | cl α u => fb_cas (fam u) α - fb_var u

end fb_Ec

/-- Red general con dos bordes opcionales: casillas γ, variables de línea τ con su familia, ecuaciones
indexadas por ι, casillas de borde con sus familias, peso y exponente. -/
structure fb_Red where
  γ : Type
  τ : Type
  ι : Type
  [fγ : Fintype γ]
  [dγ : DecidableEq γ]
  [fτ : Fintype τ]
  [dτ : DecidableEq τ]
  [fι : Fintype ι]
  fam : τ → Fam
  ec : ι → fb_Ec γ τ
  bd : Bool → Option γ
  fb : Bool → Fam
  peso : ℝ
  d : ℕ

attribute [instance] fb_Red.fγ fb_Red.dγ fb_Red.fτ fb_Red.dτ fb_Red.fι

namespace fb_Red

variable (N : fb_Red)

open Classical in
/-- Los índices con los bordes en las líneas zs. -/
noncomputable def idx (n : ℕ) (zs : Bool → ℤ) : Finset ((N.γ → Fin n × Fin n) × (N.τ → ℤ)) :=
  (univ ×ˢ Fintype.piFinset fun u => lineasFis n (N.fam u)).filter fun p =>
    (∀ i, (N.ec i).cumple N.fam p.1 p.2) ∧ ∀ s β, N.bd s = some β → fb_lin (N.fb s) (p.1 β) = zs s

/-- Pertenencia a los índices. -/
theorem mem_idx {n : ℕ} {zs : Bool → ℤ} {p : (N.γ → Fin n × Fin n) × (N.τ → ℤ)} :
    p ∈ N.idx n zs ↔ (∀ u, p.2 u ∈ lineasFis n (N.fam u)) ∧ (∀ i, (N.ec i).cumple N.fam p.1 p.2) ∧
      ∀ s β, N.bd s = some β → fb_lin (N.fb s) (p.1 β) = zs s := by
  classical
  unfold idx
  rw [mem_filter, mem_product, Fintype.mem_piFinset]
  simp only [mem_univ, true_and]

/-- La suma sin normalizar. -/
noncomputable def suma (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (zs : Bool → ℤ) : ℝ :=
  ∑ p ∈ N.idx n zs, N.peso * ∏ α, P n (p.1 α).1 (p.1 α).2

/-- Las formas de las ecuaciones. -/
def formas : N.ι → fb_V N.γ N.τ → ℝ := fun i => (N.ec i).forma N.fam

/-- El rango de las ecuaciones. -/
noncomputable def rango : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range N.formas))

end fb_Red

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 3. El tamaño de una red de casillas (`LeyTamCasillas`) -/

/-- La coordenada entera de una configuración de una red de casillas. -/
def fb_coRC {c a n : ℕ} (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n)) :
    (Fin c × Fin 2) ⊕ Fin a → Fin n
  | .inl v => if v.2 = 0 then (z.1 v.1).1 else (z.1 v.1).2
  | .inr t => z.2 t

/-- El vector real de la configuración. -/
noncomputable def fb_YRC {c a n : ℕ} (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n)) :
    (Fin c × Fin 2) ⊕ Fin a → ℝ := fun v => ((fb_coRC z v : ℕ) : ℝ)

/-- La forma lineal de una familia en los índices reales de fila y columna. -/
theorem fb_idx_real (F : Fam) (i j : ℕ) :
    cf F 0 * (i : ℝ) + cf F 1 * (j : ℝ) = ((idx F (i : ℤ) (j : ℤ) : ℤ) : ℝ) := by
  cases F <;> simp [cf, idx]; ring

/-- Sumar contra la forma de una casilla. -/
theorem fb_suma_casRC {c a n : ℕ} (F : Fam) (α : Fin c) (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n)) :
    ∑ v : Fin c × Fin 2, (if v.1 = α then cf F v.2 else 0) * fb_YRC z (.inl v) =
      ((idx F ((z.1 α).1 : ℤ) ((z.1 α).2 : ℤ) : ℤ) : ℝ) := by
  rw [ct_suma_sitio α (cf F) (fun v => fb_YRC z (.inl v))]
  simp only [fb_YRC, fb_coRC, if_pos rfl, show (1 : Fin 2) ≠ 0 from by decide, if_false]
  exact fb_idx_real F _ _

/-- Una igualdad que se cumple anula su forma en el vector de la configuración. -/
theorem fb_forma_YRC {c a n : ℕ} (E : IgualdadRC c a) (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n))
    (h : E.cumple z) : ∑ v, E.forma v * fb_YRC z v = 0 := by
  rw [Fintype.sum_sum_type]
  cases E with
  | cc F α β =>
    simp only [IgualdadRC.forma, sub_mul, sum_sub_distrib, zero_mul, sum_const_zero, add_zero]
    rw [fb_suma_casRC, fb_suma_casRC]
    simp only [IgualdadRC.cumple] at h
    rw [h, sub_self]
  | ce F α t =>
    simp only [IgualdadRC.forma]
    rw [fb_suma_casRC]
    simp only [IgualdadRC.cumple] at h
    simp only [ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [h]
    simp [fb_YRC, fb_coRC]
  | ee t u =>
    simp only [IgualdadRC.forma, zero_mul, sum_const_zero, zero_add, sub_mul, sum_sub_distrib,
      ite_mul, one_mul, sum_ite_eq', mem_univ, if_true]
    simp only [IgualdadRC.cumple] at h
    simp [fb_YRC, fb_coRC, h]

/-- `LeyTamCasillas`: una red de casillas bien formada tiene a lo sumo n^d índices. -/
theorem tamCasillas : LeyTamCasillas := by
  classical
  intro ρ hρ n
  have hB := hρ.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos ρ.c with hc | hc
    · rcases Nat.eq_zero_or_pos ρ.a with ha | ha
      · have hd : ρ.d = 0 := by omega
        refine le_trans (Nat.cast_le.mpr (card_le_univ _)) ?_
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hc, ha, hd]
        simp
      · have h0 : (ρ.indices 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
          intro z _
          exact (z.2 ⟨0, ha⟩).elim0
        rw [h0, Nat.cast_zero]
        positivity
    · have h0 : (ρ.indices 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
        intro z _
        exact (z.1 ⟨0, hc⟩).1.elim0
      rw [h0, Nat.cast_zero]
      positivity
  set U := Submodule.span ℝ (Set.range fun i : Fin ρ.ecs.length => (ρ.ecs.get i).forma) with hU
  obtain ⟨κ, hκ, a, hcard, hsep⟩ := ct_coord (ct_W U)
  have hdim := ct_W_dim U
  have hc : Fintype.card ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a) = 2 * ρ.c + ρ.a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hc] at hdim
  have hmem : ∀ z ∈ ρ.indices n, fb_YRC z ∈ ct_W U := by
    intro z hz v hv
    simp only [RedCasillas.indices, mem_filter, mem_univ, true_and] at hz
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fb_forma_YRC _ z (hz _ (List.get_mem _ _))
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, sum_add_distrib, hx, hy, add_zero]
    | smul r x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hx, mul_zero]
  let g : (Fin ρ.c → Fin n × Fin n) × (Fin ρ.a → Fin n) → (κ → Fin n) := fun z t => fb_coRC z (a t)
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (t := univ) g (fun _ _ => mem_univ _) ?_)) ?_
  · intro z hz z' hz' heq
    have hy : fb_YRC z - fb_YRC z' ∈ ct_W U := Submodule.sub_mem _ (hmem z hz) (hmem z' hz')
    have h0 : ∀ t, (fb_YRC z - fb_YRC z') (a t) = 0 := by
      intro t
      have ht := congrFun heq t
      simp only [g] at ht
      simp only [Pi.sub_apply, fb_YRC, ht, sub_self]
    have hY := sub_eq_zero.mp (hsep _ hy h0)
    have hco : ∀ v, fb_coRC z v = fb_coRC z' v := by
      intro v
      have := congrFun hY v
      simp only [fb_YRC, Nat.cast_inj] at this
      exact Fin.ext this
    refine Prod.ext (funext fun α => Prod.ext ?_ ?_) (funext fun t => ?_)
    · have := hco (.inl (α, 0))
      simpa [fb_coRC] using this
    · have := hco (.inl (α, 1))
      simpa [fb_coRC] using this
    · have := hco (.inr t)
      simpa [fb_coRC] using this
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    have hle : Fintype.card κ ≤ ρ.d := by
      have : Module.finrank ℝ U = ρ.rango := rfl
      omega
    exact_mod_cast Nat.pow_le_pow_right hn hle

end ReinasCoste

namespace ReinasCoste

open Finset ReinasExistencia ReinasOperador

/-! ## 4. De una red general cerrada a una red de casillas -/

/-- El rango de una lista leída por posiciones es el de sus elementos. -/
theorem fb_range_get {α β : Type} (l : List α) (g : α → β) :
    Set.range (fun i : Fin l.length => g (l.get i)) = g '' {x | x ∈ l} := by
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨l.get i, List.get_mem l i, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact ⟨i, rfl⟩

/-- Extensión por cero a las variables. -/
def fb_ext (A B : Type) : (A → ℝ) →ₗ[ℝ] (A ⊕ B → ℝ) where
  toFun f := Sum.elim f 0
  map_add' f g := by funext x; cases x <;> simp
  map_smul' c f := by funext x; cases x <;> simp

theorem fb_ext_inj (A B : Type) : Function.Injective (fb_ext A B) := by
  intro f g h
  funext x
  exact congrFun h (.inl x)

/-- Una entera en [0, n) como elemento de `Fin n`. -/
def fb_aFin {n : ℕ} (hn : 0 < n) (x : ℤ) : Fin n := ⟨x.toNat % n, Nat.mod_lt _ hn⟩

theorem fb_aFin_val {n : ℕ} (hn : 0 < n) {x : ℤ} (hx : x ∈ Finset.Ico (0 : ℤ) n) :
    (((fb_aFin hn x : ℕ) : ℤ)) = x := by
  rw [Finset.mem_Ico] at hx
  simp only [fb_aFin]
  have h1 : x.toNat < n := by omega
  rw [Nat.mod_eq_of_lt h1]
  omega

theorem fb_aFin_fin {n : ℕ} (hn : 0 < n) (t : Fin n) : fb_aFin hn ((t : ℕ) : ℤ) = t := by
  ext
  simp only [fb_aFin, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt t.isLt

namespace fb_Red

variable (N : fb_Red)

/-- La variable u tiene una incidencia. -/
def Inc (u : N.τ) : Prop := ∃ α i, N.ec i = .cl α u

/-- La casilla de una incidencia elegida. -/
noncomputable def ancla {u : N.τ} (h : N.Inc u) : N.γ := h.choose

theorem ancla_spec {u : N.τ} (h : N.Inc u) : ∃ i, N.ec i = .cl (N.ancla h) u := h.choose_spec

open Classical in
/-- La casilla elegida de u, o α si u no tiene incidencias. -/
noncomputable def prim (u : N.τ) (α : N.γ) : N.γ := if h : N.Inc u then N.ancla h else α

theorem prim_inc {u : N.τ} (h : N.Inc u) (α : N.γ) : N.prim u α = N.ancla h := by
  unfold prim
  rw [dif_pos h]

/-- Las etiquetas. -/
abbrev Et := {u : N.τ // ¬ N.Inc u}

open Classical in
/-- La ecuación de casillas que sustituye a cada ecuación. -/
noncomputable def conv : fb_Ec N.γ N.τ → IgualdadRC (Fintype.card N.γ) (Fintype.card N.Et)
  | .cc F α β => .cc F (Fintype.equivFin N.γ α) (Fintype.equivFin N.γ β)
  | .cl α u => .cc (N.fam u) (Fintype.equivFin N.γ (N.prim u α)) (Fintype.equivFin N.γ α)

open Classical in
/-- La red de casillas de una red general cerrada: se eliminan las variables con incidencia y las demás
son etiquetas libres. -/
noncomputable def aRC : RedCasillas where
  c := Fintype.card N.γ
  a := Fintype.card N.Et
  ecs := List.ofFn fun k : Fin (Fintype.card N.ι) => N.conv (N.ec ((Fintype.equivFin N.ι).symm k))
  r := Fintype.card N.γ
  lee := id
  peso := N.peso
  d := N.d

open Classical in
theorem mem_ecs_aRC {E : IgualdadRC N.aRC.c N.aRC.a} :
    E ∈ N.aRC.ecs ↔ ∃ i, N.conv (N.ec i) = E := by
  simp only [aRC, List.mem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fintype.equivFin N.ι i, by simp⟩

open Classical in
/-- Las ecuaciones de casillas sustitutas, en una configuración de la red de casillas. -/
theorem cumple_conv_cc {n : ℕ} (F : Fam) (α β : N.γ) (z : (Fin (Fintype.card N.γ) → Fin n × Fin n) ×
    (Fin (Fintype.card N.Et) → Fin n)) :
    (N.conv (.cc F α β)).cumple z ↔
      fb_lin F (z.1 (Fintype.equivFin N.γ α)) = fb_lin F (z.1 (Fintype.equivFin N.γ β)) := Iff.rfl

open Classical in
theorem cumple_conv_cl {n : ℕ} (α : N.γ) (u : N.τ) (z : (Fin (Fintype.card N.γ) → Fin n × Fin n) ×
    (Fin (Fintype.card N.Et) → Fin n)) :
    (N.conv (.cl α u)).cumple z ↔ fb_lin (N.fam u) (z.1 (Fintype.equivFin N.γ (N.prim u α))) =
      fb_lin (N.fam u) (z.1 (Fintype.equivFin N.γ α)) := Iff.rfl

open Classical in
/-- El valor de la red de casillas es el de la red general. -/
theorem valor_aRC (hbd : ∀ s, N.bd s = none) (hinc : ∀ u, N.Inc u ∨ N.fam u = .R ∨ N.fam u = .C)
    (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (hn : 0 < n) (zs : Bool → ℤ) :
    N.aRC.valorRC P n = N.suma P n zs / (n : ℝ) ^ N.d := by
  classical
  unfold RedCasillas.valorRC normalizada red suma
  simp only [aRC, id]
  congr 1
  symm
  have hlin : ∀ u, ¬ N.Inc u → ∀ x ∈ lineasFis n (N.fam u), x ∈ Finset.Ico (0 : ℤ) n := by
    intro u hu x hx
    rcases (hinc u).resolve_left hu with h | h <;> rw [h] at hx <;> exact hx
  refine Finset.sum_nbij'
    (fun p => (fun k => p.1 ((Fintype.equivFin N.γ).symm k),
      fun j => fb_aFin hn (p.2 ((Fintype.equivFin N.Et).symm j).1)))
    (fun z => (fun α => z.1 (Fintype.equivFin N.γ α), fun u => if h : N.Inc u then
        fb_lin (N.fam u) (z.1 (Fintype.equivFin N.γ (N.ancla h)))
      else (((z.2 (Fintype.equivFin N.Et ⟨u, h⟩) : ℕ) : ℤ)))) ?_ ?_ ?_ ?_ ?_
  · -- de la red general a la de casillas
    intro p hp
    rw [mem_idx] at hp
    obtain ⟨hw, hc, -⟩ := hp
    simp only [RedCasillas.indices, mem_filter, mem_univ, true_and]
    intro E hE
    obtain ⟨i, rfl⟩ := (N.mem_ecs_aRC).1 hE
    have hci := hc i
    cases hE' : N.ec i with
    | cc F α β =>
      rw [hE'] at hci
      rw [cumple_conv_cc]
      simpa [fb_Ec.cumple] using hci
    | cl α u =>
      rw [hE'] at hci
      have hu : N.Inc u := ⟨α, i, hE'⟩
      obtain ⟨i', hi'⟩ := N.ancla_spec hu
      have h2 := hc i'
      rw [hi'] at h2
      simp only [fb_Ec.cumple] at hci h2
      rw [cumple_conv_cl]
      simp only [Equiv.symm_apply_apply, prim_inc N hu]
      rw [h2, hci]
  · -- de la red de casillas a la general
    intro z hz
    simp only [RedCasillas.indices, mem_filter, mem_univ, true_and] at hz
    rw [mem_idx]
    refine ⟨fun u => ?_, fun i => ?_, fun s β hs => by rw [hbd s] at hs; cases hs⟩
    · dsimp only
      split_ifs with h
      · exact fb_lin_mem _ _
      · rcases (hinc u).resolve_left h with hf | hf <;>
        · rw [hf]
          simp only [lineasFis, Finset.mem_Ico]
          exact ⟨by positivity, by exact_mod_cast (z.2 (Fintype.equivFin N.Et ⟨u, h⟩)).isLt⟩
    · have hE := hz _ ((N.mem_ecs_aRC).2 ⟨i, rfl⟩)
      cases hE' : N.ec i with
      | cc F α β =>
        rw [hE', cumple_conv_cc] at hE
        exact hE
      | cl α u =>
        rw [hE', cumple_conv_cl] at hE
        have hu : N.Inc u := ⟨α, i, hE'⟩
        simp only [fb_Ec.cumple, dif_pos hu]
        rw [prim_inc N hu] at hE
        exact hE.symm
  · -- ida y vuelta en la red general
    intro p hp
    rw [mem_idx] at hp
    obtain ⟨hw, hc, -⟩ := hp
    refine Prod.ext (funext fun α => by simp) (funext fun u => ?_)
    dsimp only
    split_ifs with h
    · obtain ⟨i', hi'⟩ := N.ancla_spec h
      have h2 := hc i'
      rw [hi'] at h2
      simpa [fb_Ec.cumple] using h2
    · simp only [Equiv.symm_apply_apply]
      exact fb_aFin_val hn (hlin u h _ (hw u))
  · -- ida y vuelta en la red de casillas
    intro z _
    refine Prod.ext (funext fun k => by simp) (funext fun j => ?_)
    dsimp only
    have h := ((Fintype.equivFin N.Et).symm j).2
    rw [dif_neg h]
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    exact fb_aFin_fin hn _
  · -- los sumandos
    intro p _
    congr 1
    exact (Equiv.prod_comp (Fintype.equivFin N.γ).symm (fun α => P n (p.1 α).1 (p.1 α).2)).symm

/-- La parte de casillas de cada ecuación tras eliminar las variables. -/
noncomputable def cp : fb_Ec N.γ N.τ → (N.γ × Fin 2 → ℝ)
  | .cc F α β => fun v => (if v.1 = α then cf F v.2 else 0) - (if v.1 = β then cf F v.2 else 0)
  | .cl α u => fun v => (if v.1 = N.prim u α then cf (N.fam u) v.2 else 0) -
      (if v.1 = α then cf (N.fam u) v.2 else 0)

open Classical in
/-- La forma de una ecuación sustituta: la parte de casillas reindexada y extendida por cero. -/
theorem forma_conv (E : fb_Ec N.γ N.τ) :
    (N.conv E).forma = fb_ext _ _ (LinearEquiv.funCongrLeft ℝ ℝ
      ((Fintype.equivFin N.γ).symm.prodCongr (Equiv.refl (Fin 2))) (N.cp E)) := by
  funext v
  rcases v with ⟨k, s⟩ | t
  · cases E with
    | cc F α β =>
      simp only [conv, IgualdadRC.forma, fb_ext, cp, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.symm_apply_eq]
    | cl α u =>
      simp only [conv, IgualdadRC.forma, fb_ext, cp, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.symm_apply_eq]
  · cases E <;> simp [conv, IgualdadRC.forma, fb_ext]

/-- La forma de una ecuación de casillas es su parte de casillas extendida. -/
theorem forma_cc (F : Fam) (α β : N.γ) :
    (fb_Ec.cc F α β : fb_Ec N.γ N.τ).forma N.fam = fb_ext _ _ (N.cp (.cc F α β)) := by
  funext v
  rcases v with ⟨k, s⟩ | t <;> simp [fb_Ec.forma, fb_cas, fb_ext, cp]

/-- La forma de una incidencia: la de la incidencia elegida menos la parte de casillas. -/
theorem forma_cl {α : N.γ} {u : N.τ} (hu : N.Inc u) :
    (fb_Ec.cl α u : fb_Ec N.γ N.τ).forma N.fam =
      (fb_Ec.cl (N.ancla hu) u : fb_Ec N.γ N.τ).forma N.fam - fb_ext _ _ (N.cp (.cl α u)) := by
  funext v
  rcases v with ⟨k, s⟩ | t
  · simp only [fb_Ec.forma, fb_cas, fb_var, fb_ext, cp, prim_inc N hu, Pi.sub_apply, Sum.elim_inl,
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · simp [fb_Ec.forma, fb_cas, fb_var, fb_ext]

open Classical in
/-- Las incidencias elegidas. -/
noncomputable def primeras : {u : N.τ // N.Inc u} → fb_V N.γ N.τ → ℝ :=
  fun u => (fb_Ec.cl (N.ancla u.2) u.1 : fb_Ec N.γ N.τ).forma N.fam

open Classical in
/-- El rango de la red general: el de las partes de casillas más el número de variables eliminadas. -/
theorem rango_elim : N.rango = Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun i => N.cp (N.ec i))) + Fintype.card {u : N.τ // N.Inc u} := by
  have hspan : Submodule.span ℝ (Set.range N.formas) = Submodule.span ℝ
      (fb_ext _ _ '' Set.range (fun i => N.cp (N.ec i)) ∪ Set.range N.primeras) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [formas]
      cases hE : N.ec i with
      | cc F α β =>
        rw [forma_cc]
        exact Submodule.subset_span (Or.inl ⟨_, ⟨i, by simp only [hE]⟩, rfl⟩)
      | cl α u =>
        have hu : N.Inc u := ⟨α, i, hE⟩
        rw [forma_cl N hu]
        refine Submodule.sub_mem _ (Submodule.subset_span (Or.inr ⟨⟨u, hu⟩, rfl⟩))
          (Submodule.subset_span (Or.inl ⟨_, ⟨i, by simp only [hE]⟩, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨⟨u, hu⟩, rfl⟩)
      · cases hE : N.ec i with
        | cc F α β =>
          have : fb_ext _ _ (N.cp (.cc F α β)) = N.formas i := by
            simp only [formas, hE, forma_cc]
          simp only [hE]
          rw [this]
          exact Submodule.subset_span ⟨i, rfl⟩
        | cl α u =>
          have hu : N.Inc u := ⟨α, i, hE⟩
          obtain ⟨i', hi'⟩ := N.ancla_spec hu
          have : fb_ext _ _ (N.cp (.cl α u)) = N.formas i' - N.formas i := by
            simp only [formas]
            rw [hE, hi', forma_cl N hu (α := α)]
            abel
          simp only [hE]
          rw [this]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨i', rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
      · obtain ⟨i', hi'⟩ := N.ancla_spec hu
        exact Submodule.subset_span ⟨i', by simp only [formas, primeras, hi']⟩
  unfold rango
  rw [hspan, fb_rango_union (fun y : {u : N.τ // N.Inc u} => (Sum.inr y.1 : fb_V N.γ N.τ)), fb_rango_imagen
    _ (fb_ext_inj _ _)]
  · rintro _ ⟨_, _, rfl⟩ y
    rfl
  · rw [Fintype.linearIndependent_iff]
    intro g hg u
    have h1 := congrFun hg u
    have h2 : ∀ u' : {u : N.τ // N.Inc u}, N.primeras u' (Sum.inr u.1) = -(if u' = u then 1 else 0) := by
      intro u'
      simp only [primeras, fb_Ec.forma, fb_cas, fb_var, Pi.sub_apply, Sum.elim_inr, zero_sub, neg_inj]
      by_cases h : u' = u
      · subst h; simp
      · rw [if_neg h, if_neg]
        exact fun h' => h (Subtype.ext h'.symm)
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, h2, mul_neg, mul_ite, mul_one, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', mem_univ, if_true, Pi.zero_apply, neg_eq_zero] at h1
    exact h1

open Classical in
/-- Las variables con incidencia y las etiquetas reparten las variables. -/
theorem card_inc_Et : Fintype.card {u : N.τ // N.Inc u} + Fintype.card N.Et = Fintype.card N.τ := by
  have h := Fintype.card_subtype_compl N.Inc
  have h' := Fintype.card_subtype_le N.Inc
  show _ + Fintype.card {u // ¬ N.Inc u} = _
  omega

open Classical in
/-- La red de casillas está bien formada si la red general lo está. -/
theorem bien_aRC (hrk : N.d + N.rango = 2 * Fintype.card N.γ + Fintype.card N.τ) : N.aRC.Bien := by
  have h2 := N.rango_elim
  have h3 := N.card_inc_Et
  unfold aRC RedCasillas.Bien RedCasillas.rango
  simp only
  refine ⟨?_, ?_⟩
  · rw [fb_range_get _ IgualdadRC.forma]
    have : (IgualdadRC.forma '' {x | x ∈ List.ofFn fun k : Fin (Fintype.card N.ι) =>
          N.conv (N.ec ((Fintype.equivFin N.ι).symm k))}) =
        (fb_ext _ _ ∘ₗ (LinearEquiv.funCongrLeft ℝ ℝ
          ((Fintype.equivFin N.γ).symm.prodCongr (Equiv.refl (Fin 2)))).toLinearMap) ''
          Set.range (fun i => N.cp (N.ec i)) := by
      ext f
      simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
      constructor
      · rintro ⟨E, ⟨k, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, by rw [forma_conv]; rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨_, ⟨Fintype.equivFin N.ι i, rfl⟩, by simp only [Equiv.symm_apply_apply]; rw [forma_conv]; rfl⟩
    have hinj : Function.Injective (fb_ext (Fin (Fintype.card N.γ) × Fin 2) (Fin (Fintype.card N.Et)) ∘ₗ
        (LinearEquiv.funCongrLeft ℝ ℝ
          ((Fintype.equivFin N.γ).symm.prodCongr (Equiv.refl (Fin 2)))).toLinearMap) := by
      rw [LinearMap.coe_comp]
      exact (fb_ext_inj _ _).comp (LinearEquiv.injective _)
    rw [this, fb_rango_imagen _ hinj]
    omega
  · intro E hE F α t hEq
    rw [List.mem_ofFn] at hE
    obtain ⟨k, rfl⟩ := hE
    cases h : N.ec ((Fintype.equivFin N.ι).symm k) <;> rw [h] at hEq <;> simp [conv] at hEq

end fb_Red

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 5. Núcleos: cruces, proyector y composición -/

/-- El par (izquierda, derecha) como función de `Bool`. -/
def fb_dos {X : Type} (a b : X) : Bool → X := fun s => cond s b a

@[simp] theorem fb_dos_false {X : Type} (a b : X) : fb_dos a b false = a := rfl
@[simp] theorem fb_dos_true {X : Type} (a b : X) : fb_dos a b true = b := rfl

namespace fb_Ec

variable {γ τ γ' τ' : Type}

/-- Reindexado de una ecuación. -/
def map (f : γ → γ') (g : τ → τ') : fb_Ec γ τ → fb_Ec γ' τ'
  | cc F α β => cc F (f α) (f β)
  | cl α u => cl (f α) (g u)

theorem cumple_map {n : ℕ} (f : γ → γ') (g : τ → τ') (fam : τ → Fam) (fam' : τ' → Fam)
    (hfam : ∀ u, fam' (g u) = fam u) (E : fb_Ec γ τ) (z : γ' → Fin n × Fin n) (w : τ' → ℤ) :
    (E.map f g).cumple fam' z w ↔ E.cumple fam (z ∘ f) (w ∘ g) := by
  cases E with
  | cc F α β => rfl
  | cl α u => simp only [map, cumple, Function.comp, hfam]

end fb_Ec

/-- Encaje de coordenadas reales por reindexado de casillas y variables. -/
def fb_J {γ τ γ' τ' : Type} (f : γ → γ') (g : τ → τ') : fb_V γ τ → fb_V γ' τ' :=
  Sum.map (Prod.map f id) g

section Restricciones

variable {γ τ γ' τ' : Type}

theorem fb_cas_J [DecidableEq γ] [DecidableEq γ'] {f : γ → γ'} (hf : Function.Injective f) (g : τ → τ')
    (F : Fam) (α : γ) (v : fb_V γ τ) :
    (fb_cas F (f α) : fb_V γ' τ' → ℝ) (fb_J f g v) = fb_cas F α v := by
  rcases v with ⟨k, s⟩ | t
  · simp only [fb_J, fb_cas, Sum.map_inl, Prod.map_fst, Prod.map_snd, id, Sum.elim_inl, hf.eq_iff]
  · simp [fb_J, fb_cas]

theorem fb_cas_J_cero [DecidableEq γ'] (f : γ → γ') (g : τ → τ') (F : Fam) {β : γ'}
    (hβ : ∀ α, f α ≠ β) (v : fb_V γ τ) : (fb_cas F β : fb_V γ' τ' → ℝ) (fb_J f g v) = 0 := by
  rcases v with ⟨k, s⟩ | t
  · simp [fb_J, fb_cas, hβ k]
  · simp [fb_J, fb_cas]

theorem fb_var_J [DecidableEq τ] [DecidableEq τ'] (f : γ → γ') {g : τ → τ'} (hg : Function.Injective g)
    (u : τ) (v : fb_V γ τ) : (fb_var (g u) : fb_V γ' τ' → ℝ) (fb_J f g v) = fb_var u v := by
  rcases v with ⟨k, s⟩ | t
  · simp [fb_J, fb_var]
  · simp only [fb_J, fb_var, Sum.map_inr, Sum.elim_inr, hg.eq_iff]

theorem fb_var_J_cero [DecidableEq τ'] (f : γ → γ') (g : τ → τ') {w : τ'} (hw : ∀ u, g u ≠ w)
    (v : fb_V γ τ) : (fb_var w : fb_V γ' τ' → ℝ) (fb_J f g v) = 0 := by
  rcases v with ⟨k, s⟩ | t
  · simp [fb_J, fb_var]
  · simp [fb_J, fb_var, hw t]

/-- La forma de una ecuación reindexada, restringida a las coordenadas de su bloque. -/
theorem fb_forma_map_J [DecidableEq γ] [DecidableEq τ] [DecidableEq γ'] [DecidableEq τ'] {f : γ → γ'}
    {g : τ → τ'} (hf : Function.Injective f) (hg : Function.Injective g)
    (fam : τ → Fam) (fam' : τ' → Fam) (hfam : ∀ u, fam' (g u) = fam u) (E : fb_Ec γ τ) (v : fb_V γ τ) :
    (E.map f g).forma fam' (fb_J f g v) = E.forma fam v := by
  cases E with
  | cc F α β =>
    simp only [fb_Ec.map, fb_Ec.forma, Pi.sub_apply, fb_cas_J hf]
  | cl α u =>
    simp only [fb_Ec.map, fb_Ec.forma, Pi.sub_apply, hfam, fb_cas_J hf, fb_var_J f hg]

/-- La forma de una ecuación de otro bloque se anula en las coordenadas del bloque. -/
theorem fb_forma_map_J_cero [DecidableEq γ'] [DecidableEq τ'] {γ'' τ'' : Type} {f : γ → γ'} {g : τ → τ'}
    (f' : γ'' → γ') (g' : τ'' → τ') (hf : ∀ a b, f a ≠ f' b) (hg : ∀ a b, g a ≠ g' b)
    (fam' : τ' → Fam) (E : fb_Ec γ'' τ'') (v : fb_V γ τ) :
    (E.map f' g').forma fam' (fb_J f g v) = 0 := by
  cases E with
  | cc F α β =>
    simp only [fb_Ec.map, fb_Ec.forma, Pi.sub_apply, fb_cas_J_cero f g F (fun a => hf a _), sub_self]
  | cl α u =>
    simp only [fb_Ec.map, fb_Ec.forma, Pi.sub_apply, fb_cas_J_cero f g _ (fun a => hf a _),
      fb_var_J_cero f g (fun a => hg a u), sub_self]

end Restricciones

namespace fb_Red

variable (N : fb_Red)

/-- Los bordes presentes. -/
abbrev BdI := {s : Bool // (N.bd s).isSome}

/-- La forma del borde s (cero si no hay borde). -/
def bdF (s : Bool) : fb_V N.γ N.τ → ℝ := (N.bd s).elim 0 (fun β => fb_cas (N.fb s) β)

/-- Invariante de los núcleos: ecuaciones y bordes independientes, cuenta de dimensiones, bordes vacíos y
variables sin incidencia sólo en familias axiales. -/
def InvN : Prop :=
  (∀ (c : N.ι → ℝ) (e : Bool → ℝ), ∑ i, c i • N.formas i + ∑ s, e s • N.bdF s = 0 →
      (∀ i, c i = 0) ∧ ∀ s, (N.bd s).isSome → e s = 0) ∧
    2 * Fintype.card N.γ + Fintype.card N.τ = N.d + Fintype.card N.ι + Fintype.card N.BdI ∧
    (∀ s, N.bd s = none → N.fb s = .R ∨ N.fb s = .C) ∧
    ∀ u, (∀ i α, N.ec i ≠ .cl α u) → N.fam u = .R ∨ N.fam u = .C

/-- El núcleo multiplicado por una constante. -/
def escala (c : ℝ) : fb_Red where
  γ := N.γ
  τ := N.τ
  ι := N.ι
  fγ := N.fγ
  dγ := N.dγ
  fτ := N.fτ
  dτ := N.dτ
  fι := N.fι
  fam := N.fam
  ec := N.ec
  bd := N.bd
  fb := N.fb
  peso := c * N.peso
  d := N.d

theorem suma_escala (c : ℝ) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (zs : Bool → ℤ) :
    (N.escala c).suma P n zs = c * N.suma P n zs := by
  unfold suma escala
  simp only [mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem inv_escala (c : ℝ) (h : N.InvN) : (N.escala c).InvN := h

end fb_Red

/-- El núcleo de un cruce: una casilla en la línea F a la izquierda y en la G a la derecha. -/
def fb_cruce (F G : Fam) : fb_Red where
  γ := Unit
  τ := Empty
  ι := Empty
  fam := Empty.elim
  ec := Empty.elim
  bd := fun _ => some ()
  fb := fb_dos F G
  peso := 1
  d := 0

/-- El núcleo del proyector: sin casillas, peso ±1/2. -/
noncomputable def fb_proy (F G : Fam) : fb_Red where
  γ := Empty
  τ := Empty
  ι := Empty
  fam := Empty.elim
  ec := Empty.elim
  bd := fun _ => none
  fb := fb_dos F G
  peso := signoAx F * signoAx G / 2
  d := 0

namespace fb_Red

/-- Composición de dos núcleos por una línea intermedia, que es una variable nueva. -/
def comp (A B : fb_Red) : fb_Red where
  γ := A.γ ⊕ B.γ
  τ := (A.τ ⊕ B.τ) ⊕ Unit
  ι := (A.ι ⊕ B.ι) ⊕ ({α // A.bd true = some α} ⊕ {β // B.bd false = some β})
  fam := Sum.elim (Sum.elim A.fam B.fam) (fun _ => A.fb true)
  ec := Sum.elim
    (Sum.elim (fun i => (A.ec i).map .inl (.inl ∘ .inl)) (fun i => (B.ec i).map .inr (.inl ∘ .inr)))
    (Sum.elim (fun α => .cl (.inl α.1) (.inr ())) (fun β => .cl (.inr β.1) (.inr ())))
  bd := fun s => cond s ((B.bd true).map .inr) ((A.bd false).map .inl)
  fb := fb_dos (A.fb false) (B.fb true)
  peso := A.peso * B.peso
  d := A.d + B.d + 1

end fb_Red

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 6. Valores de los núcleos -/

namespace fb_Red

/-- Pertenencia a los índices de una composición. -/
theorem mem_idx_comp (A B : fb_Red) (hK : A.fb true = B.fb false) {n : ℕ} (zs : Bool → ℤ)
    (p : ((A.comp B).γ → Fin n × Fin n) × ((A.comp B).τ → ℤ)) :
    p ∈ (A.comp B).idx n zs ↔ p.2 (.inr ()) ∈ lineasFis n (A.fb true) ∧
      (p.1 ∘ .inl, p.2 ∘ .inl ∘ .inl) ∈ A.idx n (fb_dos (zs false) (p.2 (.inr ()))) ∧
      (p.1 ∘ .inr, p.2 ∘ .inl ∘ .inr) ∈ B.idx n (fb_dos (p.2 (.inr ())) (zs true)) := by
  simp only [mem_idx]
  constructor
  · rintro ⟨hw, hc, hb⟩
    refine ⟨hw (.inr ()), ⟨fun u => hw (.inl (.inl u)), fun i => ?_, fun s β hs => ?_⟩,
      ⟨fun u => hw (.inl (.inr u)), fun i => ?_, fun s β hs => ?_⟩⟩
    · exact (fb_Ec.cumple_map _ _ A.fam (A.comp B).fam (fun _ => rfl) _ _ _).1 (hc (.inl (.inl i)))
    · cases s
      · have := hb false (.inl β) (by simp [comp, hs])
        exact this
      · have := hc (.inr (.inl ⟨β, hs⟩))
        exact this
    · exact (fb_Ec.cumple_map _ _ B.fam (A.comp B).fam (fun _ => rfl) _ _ _).1 (hc (.inl (.inr i)))
    · cases s
      · have := hc (.inr (.inr ⟨β, hs⟩))
        simp only [fb_dos_false]
        rw [← hK]
        exact this
      · have := hb true (.inr β) (by simp [comp, hs])
        exact this
  · rintro ⟨hw0, ⟨hwA, hcA, hbA⟩, ⟨hwB, hcB, hbB⟩⟩
    refine ⟨fun u => ?_, fun i => ?_, fun s β hs => ?_⟩
    · rcases u with (u | u) | u
      · exact hwA u
      · exact hwB u
      · exact hw0
    · rcases i with (i | i) | (⟨α, hα⟩ | ⟨β, hβ⟩)
      · exact (fb_Ec.cumple_map _ _ A.fam (A.comp B).fam (fun _ => rfl) _ _ _).2 (hcA i)
      · exact (fb_Ec.cumple_map _ _ B.fam (A.comp B).fam (fun _ => rfl) _ _ _).2 (hcB i)
      · exact hbA true α hα
      · have := hbB false β hβ
        simp only [fb_dos_false] at this
        show fb_lin (A.fb true) (p.1 (.inr β)) = p.2 (.inr ())
        rw [hK]
        exact this
    · cases s
      · simp only [comp, cond_false, Option.map_eq_some'] at hs
        obtain ⟨β', h1, rfl⟩ := hs
        exact hbA false β' h1
      · simp only [comp, cond_true, Option.map_eq_some'] at hs
        obtain ⟨β', h1, rfl⟩ := hs
        exact hbB true β' h1

/-- La suma de una composición es la suma, sobre la línea intermedia, del producto de las sumas. -/
theorem suma_comp (A B : fb_Red) (hK : A.fb true = B.fb false) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ)
    (zs : Bool → ℤ) :
    (A.comp B).suma P n zs = ∑ w ∈ lineasFis n (A.fb true),
      A.suma P n (fb_dos (zs false) w) * B.suma P n (fb_dos w (zs true)) := by
  unfold suma
  simp only [Finset.sum_mul_sum]
  rw [eq_comm]
  calc _ = ∑ y ∈ (lineasFis n (A.fb true)).sigma (fun x => A.idx n (fb_dos (zs false) x) ×ˢ
          B.idx n (fb_dos x (zs true))),
        (A.peso * ∏ α, P n (y.2.1.1 α).1 (y.2.1.1 α).2) * (B.peso * ∏ α, P n (y.2.2.1 α).1 (y.2.2.1 α).2) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_product]
    _ = _ := by
          refine Finset.sum_nbij'
            (fun y => (Sum.elim y.2.1.1 y.2.2.1, Sum.elim (Sum.elim y.2.1.2 y.2.2.2) (fun _ => y.1)))
            (fun p => ⟨p.2 (.inr ()), ((p.1 ∘ .inl, p.2 ∘ .inl ∘ .inl), (p.1 ∘ .inr, p.2 ∘ .inl ∘ .inr))⟩)
            ?_ ?_ ?_ ?_ ?_
          · rintro ⟨w, ⟨a, b⟩⟩ hy
            rw [Finset.mem_sigma, Finset.mem_product] at hy
            rw [mem_idx_comp A B hK]
            exact ⟨hy.1, hy.2.1, hy.2.2⟩
          · intro p hp
            rw [mem_idx_comp A B hK] at hp
            rw [Finset.mem_sigma, Finset.mem_product]
            exact ⟨hp.1, hp.2.1, hp.2.2⟩
          · rintro ⟨w, ⟨⟨zA, wA⟩, ⟨zB, wB⟩⟩⟩ _
            rfl
          · rintro ⟨z, w⟩ _
            refine Prod.ext (funext fun x => ?_) (funext fun u => ?_)
            · rcases x with x | x <;> rfl
            · rcases u with (u | u) | u <;> rfl
          · rintro ⟨w, ⟨⟨zA, wA⟩, ⟨zB, wB⟩⟩⟩ _
            simp only [comp, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
            ring

/-- Cuántas casillas da un borde opcional. -/
theorem card_some {X : Type} [DecidableEq X] [Fintype X] (o : Option X) :
    Fintype.card {x // o = some x} = if o.isSome then 1 else 0 := by
  cases o with
  | none => simp
  | some a =>
    simp only [Option.isSome_some, if_true, Option.some.injEq]
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨a, rfl⟩, fun x => Subtype.ext x.2.symm⟩

/-- Cuántos bordes hay. -/
theorem card_BdI (N : fb_Red) :
    Fintype.card N.BdI = (if (N.bd false).isSome then 1 else 0) + (if (N.bd true).isSome then 1 else 0) := by
  rw [Fintype.card_subtype]
  have : (univ : Finset Bool) = {false, true} := by decide
  rw [this, Finset.filter_insert, Finset.filter_singleton]
  cases hf : (N.bd false).isSome <;> cases ht : (N.bd true).isSome <;> simp [hf, ht]

/-- La suma sobre un tipo con un solo elemento. -/
theorem suma_sub {X : Type} [DecidableEq X] [Fintype X] {o : Option X} {a : X} (h : o = some a)
    (f : {x // o = some x} → ℝ) : ∑ x, f x = f ⟨a, h⟩ := by
  haveI : Subsingleton {x // o = some x} := ⟨fun x y => Subtype.ext (Option.some_injective _
    (x.2.symm.trans y.2))⟩
  exact Fintype.sum_subsingleton f ⟨a, h⟩

/-- La forma del borde de un núcleo con borde β. -/
theorem bdF_some (N : fb_Red) {s : Bool} {β : N.γ} (h : N.bd s = some β) :
    N.bdF s = fb_cas (N.fb s) β := by
  unfold bdF
  rw [h]
  rfl

theorem bdF_none (N : fb_Red) {s : Bool} (h : N.bd s = none) : N.bdF s = 0 := by
  unfold bdF
  rw [h]
  rfl

/-- Dos familias distintas dan formas de casilla independientes. -/
theorem cf_indep {F G : Fam} (h : F ≠ G) {a b : ℝ} (h0 : a * cf F 0 + b * cf G 0 = 0)
    (h1 : a * cf F 1 + b * cf G 1 = 0) : a = 0 ∧ b = 0 := by
  have hd := rg_det h
  have ha : a * (cf F 0 * cf G 1 - cf F 1 * cf G 0) = 0 := by
    have : a * (cf F 0 * cf G 1 - cf F 1 * cf G 0) =
        (a * cf F 0 + b * cf G 0) * cf G 1 - (a * cf F 1 + b * cf G 1) * cf G 0 := by ring
    rw [this, h0, h1]; ring
  have hb : b * (cf F 0 * cf G 1 - cf F 1 * cf G 0) = 0 := by
    have : b * (cf F 0 * cf G 1 - cf F 1 * cf G 0) =
        (a * cf F 1 + b * cf G 1) * cf F 0 - (a * cf F 0 + b * cf G 0) * cf F 1 := by ring
    rw [this, h0, h1]; ring
  exact ⟨(mul_eq_zero.1 ha).resolve_right hd, (mul_eq_zero.1 hb).resolve_right hd⟩

end fb_Red

open fb_Red in
/-- El núcleo de un cruce cumple el invariante si las familias son distintas. -/
theorem fb_inv_cruce {F G : Fam} (h : F ≠ G) : (fb_cruce F G).InvN := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c e he
    refine ⟨fun i => i.elim, fun s _ => ?_⟩
    have hb : ∀ s, (fb_cruce F G).bdF s = fb_cas (fb_dos F G s) () := fun s =>
      bdF_some (fb_cruce F G) (s := s) (β := ()) rfl
    have hz : ∑ i : (fb_cruce F G).ι, c i • (fb_cruce F G).formas i = 0 :=
      Finset.sum_eq_zero (fun i _ => i.elim)
    rw [hz, zero_add, Fintype.sum_bool, hb, hb] at he
    have h0 := congrFun he (.inl ((), 0))
    have h1 := congrFun he (.inl ((), 1))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fb_cas, Sum.elim_inl, if_true,
      fb_dos_true, fb_dos_false, Pi.zero_apply] at h0 h1
    obtain ⟨hF, hG⟩ := cf_indep h (a := e false) (b := e true) (by linarith) (by linarith)
    cases s
    · exact hF
    · exact hG
  · rw [card_BdI]
    simp [fb_cruce]
  · intro s hs
    cases hs
  · intro u
    exact u.elim

open fb_Red in
/-- El núcleo del proyector cumple el invariante si las familias son axiales. -/
theorem fb_inv_proy {F G : Fam} (hF : F = .R ∨ F = .C) (hG : G = .R ∨ G = .C) : (fb_proy F G).InvN := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c e _
    exact ⟨fun i => i.elim, fun s hs => by simp [fb_proy] at hs⟩
  · rw [card_BdI]
    simp [fb_proy]
  · intro s _
    cases s
    · exact hF
    · exact hG
  · intro u
    exact u.elim

/-- La suma del núcleo de un cruce. -/
theorem fb_suma_cruce (F G : Fam) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (zs : Bool → ℤ) :
    (fb_cruce F G).suma P n zs =
      ∑ e : Fin n × Fin n, if fb_lin F e = zs false ∧ fb_lin G e = zs true then P n e.1 e.2 else 0 := by
  classical
  unfold fb_Red.suma
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p => p.1 ()) (fun e => (fun _ => e, fun u => u.elim)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [fb_Red.mem_idx] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.2 false () rfl, hp.2.2 true () rfl⟩
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [fb_Red.mem_idx]
    refine ⟨fun u => u.elim, fun i => i.elim, fun s β _ => ?_⟩
    cases s
    · exact he.1
    · exact he.2
  · intro p _
    exact Prod.ext rfl (funext fun u => u.elim)
  · intro e _
    rfl
  · intro p _
    simp [fb_cruce]

/-- La suma del núcleo del proyector. -/
theorem fb_suma_proy (F G : Fam) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (zs : Bool → ℤ) :
    (fb_proy F G).suma P n zs = signoAx F * signoAx G / 2 := by
  classical
  unfold fb_Red.suma
  have : (fb_proy F G).idx n zs = {(fun u => u.elim, fun u => u.elim)} := by
    ext p
    rw [Finset.mem_singleton, fb_Red.mem_idx]
    constructor
    · intro _
      exact Prod.ext (funext fun u => u.elim) (funext fun u => u.elim)
    · intro _
      exact ⟨fun u => u.elim, fun i => i.elim, fun s β hs => by simp [fb_proy] at hs⟩
  rw [this, Finset.sum_singleton]
  simp [fb_proy]



end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 7. El invariante de la composición -/

namespace fb_Red

variable (A B : fb_Red)

/-- Encaje de las coordenadas de A en las de la composición. -/
abbrev JA : fb_V A.γ A.τ → fb_V (A.comp B).γ (A.comp B).τ :=
  fb_J (Sum.inl : A.γ → A.γ ⊕ B.γ) (Sum.inl ∘ Sum.inl : A.τ → (A.τ ⊕ B.τ) ⊕ Unit)

/-- Encaje de las coordenadas de B en las de la composición. -/
abbrev JB : fb_V B.γ B.τ → fb_V (A.comp B).γ (A.comp B).τ :=
  fb_J (Sum.inr : B.γ → A.γ ⊕ B.γ) (Sum.inl ∘ Sum.inr : B.τ → (A.τ ⊕ B.τ) ⊕ Unit)

theorem inl_inl_inj {X Y Z : Type} : Function.Injective (Sum.inl ∘ Sum.inl : X → (X ⊕ Y) ⊕ Z) :=
  Sum.inl_injective.comp Sum.inl_injective

theorem inl_inr_inj {X Y Z : Type} : Function.Injective (Sum.inl ∘ Sum.inr : Y → (X ⊕ Y) ⊕ Z) :=
  Sum.inl_injective.comp Sum.inr_injective

theorem fA_A (i : A.ι) (v : fb_V A.γ A.τ) :
    (A.comp B).formas (.inl (.inl i)) (JA A B v) = A.formas i v :=
  fb_forma_map_J Sum.inl_injective inl_inl_inj A.fam (A.comp B).fam (fun _ => rfl) (A.ec i) v

theorem fA_B (i : B.ι) (v : fb_V A.γ A.τ) : (A.comp B).formas (.inl (.inr i)) (JA A B v) = 0 :=
  fb_forma_map_J_cero Sum.inr (Sum.inl ∘ Sum.inr) (fun _ _ => Sum.inl_ne_inr)
    (fun _ _ h => Sum.inl_ne_inr (Sum.inl.inj h)) _ (B.ec i) v

theorem fB_A (i : A.ι) (v : fb_V B.γ B.τ) : (A.comp B).formas (.inl (.inl i)) (JB A B v) = 0 :=
  fb_forma_map_J_cero Sum.inl (Sum.inl ∘ Sum.inl) (fun _ _ => Sum.inr_ne_inl)
    (fun _ _ h => Sum.inr_ne_inl (Sum.inl.inj h)) _ (A.ec i) v

theorem fB_B (i : B.ι) (v : fb_V B.γ B.τ) :
    (A.comp B).formas (.inl (.inr i)) (JB A B v) = B.formas i v :=
  fb_forma_map_J Sum.inr_injective inl_inr_inj B.fam (A.comp B).fam (fun _ => rfl) (B.ec i) v

theorem fA_mA (x : {α // A.bd true = some α}) (v : fb_V A.γ A.τ) :
    (A.comp B).formas (.inr (.inl x)) (JA A B v) = fb_cas (A.fb true) x.1 v := by
  show ((fb_cas (γ := (A.comp B).γ) (τ := (A.comp B).τ) (A.fb true) (Sum.inl x.1) -
    fb_var (γ := (A.comp B).γ) (τ := (A.comp B).τ) (Sum.inr ()))) (JA A B v) = _
  rw [Pi.sub_apply, fb_cas_J Sum.inl_injective, fb_var_J_cero _ _ (fun _ => by simp), sub_zero]

theorem fA_mB (x : {β // B.bd false = some β}) (v : fb_V A.γ A.τ) :
    (A.comp B).formas (.inr (.inr x)) (JA A B v) = 0 := by
  show ((fb_cas (γ := (A.comp B).γ) (τ := (A.comp B).τ) (A.fb true) (Sum.inr x.1) -
    fb_var (γ := (A.comp B).γ) (τ := (A.comp B).τ) (Sum.inr ()))) (JA A B v) = _
  rw [Pi.sub_apply, fb_cas_J_cero _ _ _ (fun _ => Sum.inl_ne_inr), fb_var_J_cero _ _ (fun _ => by simp),
    sub_zero]

theorem fB_mA (x : {α // A.bd true = some α}) (v : fb_V B.γ B.τ) :
    (A.comp B).formas (.inr (.inl x)) (JB A B v) = 0 := by
  show ((fb_cas (γ := (A.comp B).γ) (τ := (A.comp B).τ) (A.fb true) (Sum.inl x.1) -
    fb_var (γ := (A.comp B).γ) (τ := (A.comp B).τ) (Sum.inr ()))) (JB A B v) = _
  rw [Pi.sub_apply, fb_cas_J_cero _ _ _ (fun _ => Sum.inr_ne_inl), fb_var_J_cero _ _ (fun _ => by simp),
    sub_zero]

theorem fB_mB (x : {β // B.bd false = some β}) (v : fb_V B.γ B.τ) :
    (A.comp B).formas (.inr (.inr x)) (JB A B v) = fb_cas (A.fb true) x.1 v := by
  show ((fb_cas (γ := (A.comp B).γ) (τ := (A.comp B).τ) (A.fb true) (Sum.inr x.1) -
    fb_var (γ := (A.comp B).γ) (τ := (A.comp B).τ) (Sum.inr ()))) (JB A B v) = _
  rw [Pi.sub_apply, fb_cas_J Sum.inr_injective, fb_var_J_cero _ _ (fun _ => by simp), sub_zero]

theorem bA_f (v : fb_V A.γ A.τ) : (A.comp B).bdF false (JA A B v) = A.bdF false v := by
  cases h : A.bd false with
  | none =>
    rw [bdF_none _ h, bdF_none (A.comp B) (by simp [comp, h])]
    rfl
  | some β =>
    rw [bdF_some _ h, bdF_some (A.comp B) (β := .inl β) (by simp [comp, h])]
    exact fb_cas_J Sum.inl_injective _ _ _ v

theorem bA_t (v : fb_V A.γ A.τ) : (A.comp B).bdF true (JA A B v) = 0 := by
  cases h : B.bd true with
  | none =>
    rw [bdF_none (A.comp B) (by simp [comp, h])]
    rfl
  | some β =>
    rw [bdF_some (A.comp B) (β := .inr β) (by simp [comp, h])]
    exact fb_cas_J_cero _ _ _ (fun _ => Sum.inl_ne_inr) v

theorem bB_f (v : fb_V B.γ B.τ) : (A.comp B).bdF false (JB A B v) = 0 := by
  cases h : A.bd false with
  | none =>
    rw [bdF_none (A.comp B) (by simp [comp, h])]
    rfl
  | some β =>
    rw [bdF_some (A.comp B) (β := .inl β) (by simp [comp, h])]
    exact fb_cas_J_cero _ _ _ (fun _ => Sum.inr_ne_inl) v

theorem bB_t (v : fb_V B.γ B.τ) : (A.comp B).bdF true (JB A B v) = B.bdF true v := by
  cases h : B.bd true with
  | none =>
    rw [bdF_none _ h, bdF_none (A.comp B) (by simp [comp, h])]
    rfl
  | some β =>
    rw [bdF_some _ h, bdF_some (A.comp B) (β := .inr β) (by simp [comp, h])]
    exact fb_cas_J Sum.inr_injective _ _ _ v

/-- Suma sobre las casillas de un borde opcional. -/
theorem suma_borde {X : Type} [DecidableEq X] [Fintype X] (o : Option X) (f : {x // o = some x} → ℝ)
    (g : X → ℝ) : ∑ x, f x * g x.1 = (∑ x, f x) * o.elim 0 g := by
  cases o with
  | none =>
    haveI : IsEmpty {x : X // (none : Option X) = some x} := ⟨fun x => by cases x.2⟩
    simp
  | some a =>
    rw [suma_sub rfl, suma_sub rfl]
    rfl

end fb_Red

namespace fb_Red

theorem suma_ι_comp (A B : fb_Red) (f : (A.comp B).ι → ℝ) :
    ∑ i, f i = ∑ i, f (.inl (.inl i)) + ∑ i, f (.inl (.inr i)) +
      (∑ x, f (.inr (.inl x)) + ∑ x, f (.inr (.inr x))) := by
  show ∑ i : (A.ι ⊕ B.ι) ⊕ ({α // A.bd true = some α} ⊕ {β // B.bd false = some β}), f i = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]

theorem card_comp_γ (A B : fb_Red) :
    Fintype.card (A.comp B).γ = Fintype.card A.γ + Fintype.card B.γ := Fintype.card_sum

theorem card_comp_τ (A B : fb_Red) :
    Fintype.card (A.comp B).τ = Fintype.card A.τ + Fintype.card B.τ + 1 := by
  show Fintype.card ((A.τ ⊕ B.τ) ⊕ Unit) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]

theorem card_comp_ι (A B : fb_Red) :
    Fintype.card (A.comp B).ι = Fintype.card A.ι + Fintype.card B.ι +
      ((if (A.bd true).isSome then 1 else 0) + (if (B.bd false).isSome then 1 else 0)) := by
  show Fintype.card ((A.ι ⊕ B.ι) ⊕ ({α // A.bd true = some α} ⊕ {β // B.bd false = some β})) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, card_some, card_some]

theorem comp_bd_false (A B : fb_Red) : (A.comp B).bd false = (A.bd false).map .inl := rfl
theorem comp_bd_true (A B : fb_Red) : (A.comp B).bd true = (B.bd true).map .inr := rfl

end fb_Red

open fb_Red in
/-- La composición conserva el invariante. -/
theorem fb_inv_comp {A B : fb_Red} (hK : A.fb true = B.fb false) (hA : A.InvN) (hB : B.InvN) :
    (A.comp B).InvN := by
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hA
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c e he
    have hEA : ∑ i, c (.inl (.inl i)) • A.formas i +
        ∑ s, (fb_dos (e false) (∑ x, c (.inr (.inl x))) s) • A.bdF s = 0 := by
      funext v
      have h := congrFun he (JA A B v)
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
      rw [suma_ι_comp A B (fun x => c x * (A.comp B).formas x (JA A B v)), Fintype.sum_bool] at h
      simp only [fA_A, fA_B, fA_mA, fA_mB, mul_zero, sum_const_zero, add_zero, bA_f, bA_t] at h
      rw [suma_borde (A.bd true) (fun x => c (.inr (.inl x))) (fun α => fb_cas (A.fb true) α v)] at h
      have hbt : A.bdF true v = (A.bd true).elim 0 (fun α => fb_cas (A.fb true) α v) := by
        unfold bdF; cases A.bd true <;> rfl
      rw [Fintype.sum_bool, fb_dos_true, fb_dos_false, hbt]
      linarith
    have hEB : ∑ i, c (.inl (.inr i)) • B.formas i +
        ∑ s, (fb_dos (∑ x, c (.inr (.inr x))) (e true) s) • B.bdF s = 0 := by
      funext v
      have h := congrFun he (JB A B v)
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
      rw [suma_ι_comp A B (fun x => c x * (A.comp B).formas x (JB A B v)), Fintype.sum_bool] at h
      simp only [fB_A, fB_B, fB_mA, fB_mB, mul_zero, sum_const_zero, zero_add, add_zero, bB_f, bB_t] at h
      rw [suma_borde (B.bd false) (fun x => c (.inr (.inr x))) (fun α => fb_cas (A.fb true) α v)] at h
      have hbf : B.bdF false v = (B.bd false).elim 0 (fun α => fb_cas (A.fb true) α v) := by
        unfold bdF; rw [← hK]; cases B.bd false <;> rfl
      rw [Fintype.sum_bool, fb_dos_true, fb_dos_false, hbf]
      linarith
    obtain ⟨hcA, heA⟩ := hA1 _ _ hEA
    obtain ⟨hcB, heB⟩ := hB1 _ _ hEB
    refine ⟨fun i => ?_, fun s hs => ?_⟩
    · rcases i with (i | i) | (x | x)
      · exact hcA i
      · exact hcB i
      · have h1 : (A.bd true).isSome := by rw [x.2]; rfl
        have h2 := heA true h1
        rw [fb_dos_true, suma_sub x.2] at h2
        exact h2
      · have h1 : (B.bd false).isSome := by rw [x.2]; rfl
        have h2 := heB false h1
        rw [fb_dos_false, suma_sub x.2] at h2
        exact h2
    · cases s
      · have h1 : (A.bd false).isSome := by simpa [comp] using hs
        simpa using heA false h1
      · have h1 : (B.bd true).isSome := by simpa [comp] using hs
        simpa using heB true h1
  · rw [card_BdI] at hA2 hB2 ⊢
    rw [card_comp_γ, card_comp_τ, card_comp_ι, comp_bd_false, comp_bd_true]
    simp only [Option.isSome_map']
    show _ = A.d + B.d + 1 + _ + _
    revert hA2 hB2
    split_ifs <;> intro hA2 hB2 <;> omega
  · intro s hs
    cases s
    · simp only [comp, cond_false, Option.map_eq_none'] at hs
      exact hA3 false hs
    · simp only [comp, cond_true, Option.map_eq_none'] at hs
      exact hB3 true hs
  · intro u hu
    rcases u with (u | u) | ⟨⟩
    · apply hA4 u
      intro i α h
      exact hu (.inl (.inl i)) (.inl α) (by simp only [comp, Sum.elim_inl, h]; rfl)
    · apply hB4 u
      intro i α h
      exact hu (.inl (.inr i)) (.inr α) (by simp only [comp, Sum.elim_inl, Sum.elim_inr, h]; rfl)
    · cases h : A.bd true with
      | none => exact hA3 true h
      | some α => exact absurd rfl (hu (.inr (.inl ⟨α, h⟩)) (.inl α))

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 8. Potencias de H y campo truncado como listas de núcleos -/

/-- Suma de una lista concatenada. -/
theorem fb_sum_flatMap {α : Type*} {X : Type*} (l : List X) (f : X → List α) (g : α → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Suma sobre las líneas físicas, familia a familia. -/
theorem fb_suma_lineas (n : ℕ) (f : Fam × ℤ → ℝ) :
    ∑ c : LinFis n, f c.1 = ∑ K : Fam, ∑ z ∈ lineasFis n K, f (K, z) := by
  classical
  rw [Finset.sum_coe_sort (todasFis n) f]
  unfold todasFis
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ h
    exact (Prod.mk.inj h).2
  · intro K _ K' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).1.symm

/-- Una línea de familia F e índice z es física. -/
theorem fb_mem_todas {n : ℕ} {F : Fam} {z : ℤ} (hz : z ∈ lineasFis n F) : (F, z) ∈ todasFis n := by
  unfold todasFis
  rw [Finset.mem_biUnion]
  exact ⟨F, Finset.mem_univ _, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩

/-- El núcleo de una matriz en dos líneas físicas. -/
theorem fb_nucleo {n : ℕ} (M : Matrix (LinFis n) (LinFis n) ℝ) {F G : Fam} {z₁ z₂ : ℤ}
    (h₁ : z₁ ∈ lineasFis n F) (h₂ : z₂ ∈ lineasFis n G) :
    nucleoDe M (F, z₁) (G, z₂) = M ⟨(F, z₁), fb_mem_todas h₁⟩ ⟨(G, z₂), fb_mem_todas h₂⟩ := by
  unfold nucleoDe
  rw [dif_pos ⟨fb_mem_todas h₁, fb_mem_todas h₂⟩]

/-- El núcleo de una matriz en dos líneas físicas dadas como elementos del tipo. -/
theorem fb_nucleo' {n : ℕ} (M : Matrix (LinFis n) (LinFis n) ℝ) (a b : LinFis n) :
    nucleoDe M a.1 b.1 = M a b := by
  unfold nucleoDe
  rw [dif_pos ⟨a.2, b.2⟩]

/-- El núcleo de un producto de matrices. -/
theorem fb_nucleo_mul {n : ℕ} (M N : Matrix (LinFis n) (LinFis n) ℝ) {F G : Fam} {z₁ z₂ : ℤ}
    (h₁ : z₁ ∈ lineasFis n F) (h₂ : z₂ ∈ lineasFis n G) :
    nucleoDe (M * N) (F, z₁) (G, z₂) =
      ∑ K : Fam, ∑ z ∈ lineasFis n K, nucleoDe M (F, z₁) (K, z) * nucleoDe N (K, z) (G, z₂) := by
  rw [fb_nucleo _ h₁ h₂, Matrix.mul_apply]
  rw [← fb_suma_lineas n (fun l => nucleoDe M (F, z₁) l * nucleoDe N l (G, z₂))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 := fb_nucleo' M ⟨(F, z₁), fb_mem_todas h₁⟩ c
  have e2 := fb_nucleo' N c ⟨(G, z₂), fb_mem_todas h₂⟩
  simp only at e1 e2
  rw [e1, e2]

/-- El núcleo de una red: su suma dividida por n^(d+1). -/
noncomputable def fb_Red.nucleo (O : fb_Red) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (z₁ z₂ : ℤ) : ℝ :=
  O.suma P n (fb_dos z₁ z₂) / (n : ℝ) ^ (O.d + 1)

/-- Familia axial. -/
def fb_ax (F : Fam) : Prop := F = .R ∨ F = .C

instance fb_decAx : DecidablePred fb_ax := fun F => inferInstanceAs (Decidable (F = .R ∨ F = .C))

/-- Los núcleos de H entre las familias F y G: el cruce y el proyector. -/
noncomputable def fb_lH (F G : Fam) : List fb_Red :=
  (if F = G then [] else [fb_cruce F G]) ++ (if fb_ax F ∧ fb_ax G then [fb_proy F G] else [])

/-- Los núcleos de H^(m+1) entre las familias F y G. -/
noncomputable def fb_lHp : ℕ → Fam → Fam → List fb_Red
  | 0, F, G => fb_lH F G
  | m + 1, F, G => [Fam.R, .C, .D, .A].flatMap fun K =>
      (fb_lHp m F K).flatMap fun A => (fb_lH K G).map fun B => A.comp B

theorem fb_lH_spec {F G : Fam} : ∀ O ∈ fb_lH F G, O.fb = fb_dos F G ∧ O.InvN := by
  intro O hO
  unfold fb_lH at hO
  rw [List.mem_append] at hO
  rcases hO with h | h
  · split_ifs at h with hFG
    · simp at h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨rfl, fb_inv_cruce hFG⟩
  · split_ifs at h with hax
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨rfl, fb_inv_proy hax.1 hax.2⟩
    · simp at h

theorem fb_lHp_spec : ∀ (m : ℕ) {F G : Fam}, ∀ O ∈ fb_lHp m F G, O.fb = fb_dos F G ∧ O.InvN
  | 0, F, G => fb_lH_spec
  | m + 1, F, G => by
    intro O hO
    simp only [fb_lHp, List.mem_flatMap, List.mem_map] at hO
    obtain ⟨K, -, A, hA, B, hB, rfl⟩ := hO
    obtain ⟨hAf, hAi⟩ := fb_lHp_spec m A hA
    obtain ⟨hBf, hBi⟩ := fb_lH_spec B hB
    refine ⟨?_, fb_inv_comp (by rw [hAf, hBf]; rfl) hAi hBi⟩
    funext s
    cases s
    · show A.fb false = F
      rw [hAf]; rfl
    · show B.fb true = G
      rw [hBf]; rfl

/-- Intercambio de una suma finita y una suma de lista. -/
theorem fb_sum_list_comm {X : Type*} {Y : Type} (s : Finset Y) (l : List X) (g : X → Y → ℝ) :
    ∑ z ∈ s, (l.map fun a => g a z).sum = (l.map fun a => ∑ z ∈ s, g a z).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- Suma sobre las cuatro familias. -/
theorem fb_sum_fam (f : Fam → ℝ) : ∑ K : Fam, f K = ([Fam.R, .C, .D, .A].map f).sum := by
  have : (univ : Finset Fam) = {Fam.R, .C, .D, .A} := by decide
  rw [this]
  simp [Finset.sum_insert]

/-- El núcleo de H es la suma de los núcleos de su lista. -/
theorem fb_nucleo_H (P : ∀ n, Fin n → Fin n → ℝ) {n : ℕ} {F G : Fam} {z₁ z₂ : ℤ}
    (h₁ : z₁ ∈ lineasFis n F) (h₂ : z₂ ∈ lineasFis n G) :
    nucleoDe (matH n fun i j => P n i j / n) (F, z₁) (G, z₂) =
      ((fb_lH F G).map fun O => O.nucleo P n z₁ z₂).sum := by
  rw [fb_nucleo _ h₁ h₂]
  simp only [matH, Matrix.of_apply, HFis]
  unfold fb_lH
  rw [List.map_append, List.sum_append]
  congr 1
  · unfold cruceFis
    split_ifs with hFG
    · simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fb_Red.nucleo,
        fb_suma_cruce, fb_dos_false, fb_dos_true, show (fb_cruce F G).d = 0 from rfl, zero_add, pow_one]
      rw [rd_sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [delta, lineaC, Prod.mk.injEq, true_and, fb_lin]
      by_cases h1 : z₁ = idx F (e.1 : ℤ) (e.2 : ℤ) <;> by_cases h2 : z₂ = idx G (e.1 : ℤ) (e.2 : ℤ)
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · unfold proyFis
    split_ifs with hax
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fb_Red.nucleo,
        fb_suma_proy, show (fb_proy F G).d = 0 from rfl, zero_add, pow_one]
      ring
    · have h0 : signoAx F * signoAx G = 0 := by
        unfold fb_ax at hax
        cases F <;> cases G <;> simp_all [signoAx]
      simp [h0]

/-- El núcleo de H^(m+1) es la suma de los núcleos de su lista. -/
theorem fb_nucleo_Hp (P : ∀ n, Fin n → Fin n → ℝ) {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) {F G : Fam} {z₁ z₂ : ℤ}, z₁ ∈ lineasFis n F → z₂ ∈ lineasFis n G →
    nucleoDe ((matH n fun i j => P n i j / n) ^ (m + 1)) (F, z₁) (G, z₂) =
      ((fb_lHp m F G).map fun O => O.nucleo P n z₁ z₂).sum
  | 0, F, G, z₁, z₂, h₁, h₂ => by
    rw [zero_add, pow_one]
    exact fb_nucleo_H P h₁ h₂
  | m + 1, F, G, z₁, z₂, h₁, h₂ => by
    rw [pow_succ, fb_nucleo_mul _ _ h₁ h₂]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have step : ∀ K : Fam, ∑ z ∈ lineasFis n K,
        nucleoDe ((matH n fun i j => P n i j / n) ^ (m + 1)) (F, z₁) (K, z) *
          nucleoDe (matH n fun i j => P n i j / n) (K, z) (G, z₂) =
        (List.map (fun O : fb_Red => O.nucleo P n z₁ z₂)
          ((fb_lHp m F K).flatMap fun A : fb_Red => (fb_lH K G).map fun B : fb_Red => A.comp B)).sum := by
      intro K
      rw [fb_sum_flatMap]
      have e : ∀ z ∈ lineasFis n K,
          nucleoDe ((matH n fun i j => P n i j / n) ^ (m + 1)) (F, z₁) (K, z) *
            nucleoDe (matH n fun i j => P n i j / n) (K, z) (G, z₂) =
          ((fb_lHp m F K).map fun A => ((fb_lH K G).map fun B =>
            A.nucleo P n z₁ z * B.nucleo P n z z₂).sum).sum := by
        intro z hz
        rw [fb_nucleo_Hp P hn m h₁ hz, fb_nucleo_H P hz h₂]
        simp only [List.sum_map_mul_left, List.sum_map_mul_right]
      rw [Finset.sum_congr rfl e, fb_sum_list_comm]
      congr 1
      apply List.map_congr_left
      intro A hA
      rw [List.map_map, fb_sum_list_comm]
      congr 1
      apply List.map_congr_left
      intro B hB
      have hAf := (fb_lHp_spec m A hA).1
      have hBf := (fb_lH_spec B hB).1
      have hK : A.fb true = B.fb false := by rw [hAf, hBf]; rfl
      simp only [Function.comp, fb_Red.nucleo]
      rw [fb_Red.suma_comp A B hK, rd_sum_div]
      have hKA : A.fb true = K := by rw [hAf]; rfl
      rw [hKA]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [fb_dos_false, fb_dos_true]
      rw [div_mul_div_comm, ← pow_add]
      congr 2
      show A.d + 1 + (B.d + 1) = A.d + B.d + 1 + 1
      ring
    simp only [fb_lHp]
    rw [fb_sum_flatMap, fb_sum_fam]
    congr 1
    apply List.map_congr_left
    intro K _
    exact step K

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 9. El campo truncado como lista de núcleos -/

/-- R = (−θ) H + (1 − θ) I. -/
theorem fb_matR (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) :
    matR n x θ = (-θ) • matH n x + (1 - θ) • (1 : Matrix (LinFis n) (LinFis n) ℝ) := by
  unfold matR
  rw [smul_add, sub_smul, one_smul, neg_smul]
  abel

/-- Binomio de R^s en potencias de H. -/
theorem fb_matR_pow (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) (s : ℕ) :
    matR n x θ ^ s = ∑ k ∈ range (s + 1),
      ((s.choose k : ℝ) * (-θ) ^ k * (1 - θ) ^ (s - k)) • matH n x ^ k := by
  have hc : Commute ((-θ) • matH n x) ((1 - θ) • (1 : Matrix (LinFis n) (LinFis n) ℝ)) :=
    ((Commute.one_right _).smul_right _).smul_left _
  rw [fb_matR, hc.add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_pow, one_pow, smul_mul_smul, mul_one, ← nsmul_eq_mul',
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  ring

/-- H R^s H en potencias de H. -/
theorem fb_HRH (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) (s : ℕ) :
    matH n x * matR n x θ ^ s * matH n x = ∑ k ∈ range (s + 1),
      ((s.choose k : ℝ) * (-θ) ^ k * (1 - θ) ^ (s - k)) • matH n x ^ (k + 1 + 1) := by
  rw [fb_matR_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]

/-- Suma sobre `List.range` como suma sobre `Finset.range`. -/
theorem fb_sum_range_list (f : ℕ → ℝ) (S : ℕ) : ((List.range S).map f).sum = ∑ s ∈ range S, f s := by
  induction S with
  | zero => simp
  | succ S ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- El coeficiente del término de grado k en el término s de la serie. -/
noncomputable def fb_cst (θ : ℝ) (s k : ℕ) : ℝ :=
  -θ * ((s.choose k : ℝ) * (-θ) ^ k * (1 - θ) ^ (s - k))

/-- Los núcleos de E. -/
noncomputable def fb_lE (F G : Fam) : List fb_Red := if fb_ax F ∧ fb_ax G then [fb_proy F G] else []

/-- Los núcleos del campo truncado entre las familias F y G. -/
noncomputable def fb_lCT (θ : ℝ) (S : ℕ) (F G : Fam) : List fb_Red :=
  fb_lE F G ++ fb_lH F G ++ (List.range S).flatMap fun s => (List.range (s + 1)).flatMap fun k =>
    (fb_lHp (k + 1) F G).map fun O => O.escala (fb_cst θ s k)

theorem fb_lCT_spec (θ : ℝ) (S : ℕ) {F G : Fam} : ∀ O ∈ fb_lCT θ S F G, O.fb = fb_dos F G ∧ O.InvN := by
  intro O hO
  unfold fb_lCT at hO
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hO
  rcases hO with (h | h) | ⟨s, -, k, -, O', hO', rfl⟩
  · unfold fb_lE at h
    split_ifs at h with hax
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨rfl, fb_inv_proy hax.1 hax.2⟩
    · simp at h
  · exact fb_lH_spec O h
  · obtain ⟨h1, h2⟩ := fb_lHp_spec (k + 1) O' hO'
    exact ⟨h1, fb_Red.inv_escala O' _ h2⟩

theorem fb_nucleo_escala (O : fb_Red) (c : ℝ) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (z₁ z₂ : ℤ) :
    (O.escala c).nucleo P n z₁ z₂ = c * O.nucleo P n z₁ z₂ := by
  unfold fb_Red.nucleo
  rw [fb_Red.suma_escala, mul_div_assoc]
  rfl

/-- El campo truncado entre dos líneas físicas es la suma de los núcleos de su lista. -/
theorem fb_campoTrunc (P : ∀ n, Fin n → Fin n → ℝ) {n : ℕ} (hn : 0 < n) (θ : ℝ) (S : ℕ) {F G : Fam}
    {z₁ z₂ : ℤ} (h₁ : z₁ ∈ lineasFis n F) (h₂ : z₂ ∈ lineasFis n G) :
    campoTrunc n (fun i j => P n i j / n) θ S (F, z₁) (G, z₂) =
      ((fb_lCT θ S F G).map fun O => O.nucleo P n z₁ z₂).sum := by
  unfold campoTrunc
  rw [fb_nucleo _ h₁ h₂]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  unfold fb_lCT
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sub_eq_add_neg]
  congr 1
  congr 1
  · unfold fb_lE matE
    simp only [Matrix.of_apply, proyFis]
    split_ifs with hax
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fb_Red.nucleo,
        fb_suma_proy, show (fb_proy F G).d = 0 from rfl, zero_add, pow_one]
      ring
    · have h0 : signoAx F * signoAx G = 0 := by
        unfold fb_ax at hax
        cases F <;> cases G <;> simp_all [signoAx]
      simp [h0]
  · rw [← fb_nucleo (matH n fun i j => P n i j / n) h₁ h₂]
    exact fb_nucleo_H P h₁ h₂
  · rw [fb_sum_flatMap, fb_sum_range_list, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fb_HRH, Matrix.sum_apply, fb_sum_flatMap, fb_sum_range_list, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul,
      ← fb_nucleo ((matH n fun i j => P n i j / n) ^ (k + 1 + 1)) h₁ h₂, fb_nucleo_Hp P hn (k + 1) h₁ h₂,
      List.map_map]
    simp only [Function.comp_def, fb_nucleo_escala, List.sum_map_mul_left, fb_cst]
    ring

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 10. Núcleos pegados a una red base -/

/-- Extensión por cero de las formas de la base a una red con casillas y variables nuevas. -/
def fb_extB (γ τ Γ T : Type) : (fb_V γ τ → ℝ) →ₗ[ℝ] (fb_V (γ ⊕ Γ) (τ ⊕ T) → ℝ) where
  toFun f := Sum.elim (fun v => Sum.elim (fun α => f (.inl (α, v.2))) (fun _ => 0) v.1)
    (Sum.elim (fun u => f (.inr u)) (fun _ => 0))
  map_add' f g := by
    funext x
    rcases x with ⟨a | a, s⟩ | (u | u) <;> simp
  map_smul' c f := by
    funext x
    rcases x with ⟨a | a, s⟩ | (u | u) <;> simp

theorem fb_extB_inj (γ τ Γ T : Type) : Function.Injective (fb_extB γ τ Γ T) := by
  intro f g h
  funext x
  rcases x with ⟨a, s⟩ | u
  · exact congrFun h (.inl (.inl a, s))
  · exact congrFun h (.inr (.inl u))

theorem fb_forma_inl {γ τ Γ T : Type} [DecidableEq γ] [DecidableEq τ] [DecidableEq Γ] [DecidableEq T]
    (fam : τ → Fam) (fam' : τ ⊕ T → Fam) (hfam : ∀ u, fam' (.inl u) = fam u) (E : fb_Ec γ τ) :
    (E.map Sum.inl Sum.inl : fb_Ec (γ ⊕ Γ) (τ ⊕ T)).forma fam' = fb_extB γ τ Γ T (E.forma fam) := by
  funext x
  rcases x with ⟨a | a, s⟩ | (u | u) <;> cases E <;>
    simp [fb_extB, fb_Ec.map, fb_Ec.forma, fb_cas, fb_var, hfam]

namespace fb_Red

variable (N : fb_Red) {Q : Type} [Fintype Q] [DecidableEq Q] (O : Q → fb_Red)
  (sl : Q → Bool → N.γ ⊕ N.τ)

/-- La ecuación de borde: la casilla de borde β del núcleo q en la línea de su ranura. -/
def ecBorde (q : Q) (b : Bool) (β : (O q).γ) : fb_Ec (N.γ ⊕ Σ q, (O q).γ) (N.τ ⊕ Σ q, (O q).τ) :=
  Sum.elim (fun α₀ => .cc ((O q).fb b) (.inr ⟨q, β⟩) (.inl α₀)) (fun u => .cl (.inr ⟨q, β⟩) (.inl u))
    (sl q b)

/-- La red base con un núcleo pegado en cada ranura. -/
def pega : fb_Red where
  γ := N.γ ⊕ Σ q, (O q).γ
  τ := N.τ ⊕ Σ q, (O q).τ
  ι := N.ι ⊕ ((Σ q, (O q).ι) ⊕ (Σ q, Σ b : Bool, {β // (O q).bd b = some β}))
  fam := Sum.elim N.fam (fun u => (O u.1).fam u.2)
  ec := Sum.elim (fun i => (N.ec i).map .inl .inl)
    (Sum.elim (fun j => ((O j.1).ec j.2).map (fun α => .inr ⟨j.1, α⟩) (fun u => .inr ⟨j.1, u⟩))
      (fun k => N.ecBorde O sl k.1 k.2.1 k.2.2.1))
  bd := fun _ => none
  fb := fun _ => .R
  peso := N.peso * ∏ q, (O q).peso
  d := N.d + ∑ q, (O q).d

/-- El valor de la línea de una ranura. -/
def valR {n : ℕ} (p : (N.γ → Fin n × Fin n) × (N.τ → ℤ)) (F : Fam) : N.γ ⊕ N.τ → ℤ :=
  Sum.elim (fun α₀ => fb_lin F (p.1 α₀)) p.2

variable {N O sl}

/-- La ecuación de borde se cumple cuando la casilla de borde está en la línea de la ranura. -/
theorem cumple_ecBorde (hfam : ∀ q b u, sl q b = .inr u → N.fam u = (O q).fb b) {n : ℕ} (q : Q) (b : Bool)
    (β : (O q).γ) (p : ((N.pega O sl).γ → Fin n × Fin n) × ((N.pega O sl).τ → ℤ)) :
    (N.ecBorde O sl q b β).cumple (N.pega O sl).fam p.1 p.2 ↔
      fb_lin ((O q).fb b) (p.1 (.inr ⟨q, β⟩)) = N.valR (p.1 ∘ .inl, p.2 ∘ .inl) ((O q).fb b) (sl q b) := by
  unfold ecBorde valR
  cases h : sl q b with
  | inl α₀ => rfl
  | inr u =>
    simp only [Sum.elim_inr, fb_Ec.cumple, Function.comp]
    rw [show (N.pega O sl).fam (.inl u) = (O q).fb b from hfam q b u h]

/-- Pertenencia a los índices de la red con los núcleos pegados. -/
theorem mem_idx_pega (hbd : ∀ s, N.bd s = none)
    (hfam : ∀ q b u, sl q b = .inr u → N.fam u = (O q).fb b) {n : ℕ} (zs zs₀ : Bool → ℤ)
    (p : ((N.pega O sl).γ → Fin n × Fin n) × ((N.pega O sl).τ → ℤ)) :
    p ∈ (N.pega O sl).idx n zs ↔
      (p.1 ∘ .inl, p.2 ∘ .inl) ∈ N.idx n zs₀ ∧ ∀ q,
        ((fun α => p.1 (.inr ⟨q, α⟩)), (fun u => p.2 (.inr ⟨q, u⟩))) ∈
          (O q).idx n (fun b => N.valR (p.1 ∘ .inl, p.2 ∘ .inl) ((O q).fb b) (sl q b)) := by
  simp only [mem_idx]
  constructor
  · rintro ⟨hw, hc, -⟩
    refine ⟨⟨fun u => hw (.inl u), fun i => ?_, fun s β hs => by rw [hbd s] at hs; cases hs⟩,
      fun q => ⟨fun u => hw (.inr ⟨q, u⟩), fun j => ?_, fun b β hβ => ?_⟩⟩
    · exact (fb_Ec.cumple_map _ _ N.fam (N.pega O sl).fam (fun _ => rfl) _ _ _).1 (hc (.inl i))
    · exact (fb_Ec.cumple_map _ _ (O q).fam (N.pega O sl).fam (fun _ => rfl) _ _ _).1
        (hc (.inr (.inl ⟨q, j⟩)))
    · exact (cumple_ecBorde hfam q b β p).1 (hc (.inr (.inr ⟨q, b, β, hβ⟩)))
  · rintro ⟨⟨hwN, hcN, -⟩, hO⟩
    refine ⟨fun u => ?_, fun i => ?_, fun s β hs => by cases hs⟩
    · rcases u with u | ⟨q, u⟩
      · exact hwN u
      · exact (hO q).1 u
    · rcases i with i | (⟨q, j⟩ | ⟨q, b, β, hβ⟩)
      · exact (fb_Ec.cumple_map _ _ N.fam (N.pega O sl).fam (fun _ => rfl) _ _ _).2 (hcN i)
      · exact (fb_Ec.cumple_map _ _ (O q).fam (N.pega O sl).fam (fun _ => rfl) _ _ _).2 ((hO q).2.1 j)
      · exact (cumple_ecBorde hfam q b β p).2 ((hO q).2.2 b β hβ)

/-- La suma de la red con los núcleos pegados: suma de la base por el producto de los núcleos en sus
ranuras. -/
theorem suma_pega (hbd : ∀ s, N.bd s = none)
    (hfam : ∀ q b u, sl q b = .inr u → N.fam u = (O q).fb b) (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ)
    (zs zs₀ : Bool → ℤ) :
    (N.pega O sl).suma P n zs = ∑ p ∈ N.idx n zs₀, N.peso * (∏ α, P n (p.1 α).1 (p.1 α).2) *
      ∏ q, (O q).suma P n (fun b => N.valR p ((O q).fb b) (sl q b)) := by
  unfold suma
  simp only [Finset.prod_univ_sum, Finset.mul_sum]
  rw [eq_comm]
  calc _ = ∑ x ∈ (N.idx n zs₀).sigma (fun p => Fintype.piFinset fun q =>
          (O q).idx n (fun b => N.valR p ((O q).fb b) (sl q b))),
        (N.peso * ∏ α, P n (x.1.1 α).1 (x.1.1 α).2) *
          ∏ q, ((O q).peso * ∏ α, P n ((x.2 q).1 α).1 ((x.2 q).1 α).2) := by
          rw [Finset.sum_sigma]
    _ = _ := ?_
  refine Finset.sum_nbij'
    (fun x => (Sum.elim x.1.1 (fun a => (x.2 a.1).1 a.2), Sum.elim x.1.2 (fun u => (x.2 u.1).2 u.2)))
    (fun p => ⟨(p.1 ∘ .inl, p.2 ∘ .inl), fun q => ((fun α => p.1 (.inr ⟨q, α⟩)),
      (fun u => p.2 (.inr ⟨q, u⟩)))⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, Y⟩ hx
    rw [Finset.mem_sigma, Fintype.mem_piFinset] at hx
    rw [mem_idx_pega hbd hfam zs zs₀]
    exact ⟨hx.1, hx.2⟩
  · intro p hp
    rw [mem_idx_pega hbd hfam zs zs₀] at hp
    rw [Finset.mem_sigma, Fintype.mem_piFinset]
    exact ⟨hp.1, hp.2⟩
  · rintro ⟨⟨z, w⟩, Y⟩ _
    rfl
  · rintro ⟨z, w⟩ _
    refine Prod.ext (funext fun x => ?_) (funext fun u => ?_)
    · rcases x with x | ⟨q, x⟩ <;> rfl
    · rcases u with u | ⟨q, u⟩ <;> rfl
  · rintro ⟨⟨z, w⟩, Y⟩ _
    simp only [pega, Fintype.prod_sum_type, Fintype.prod_sigma, Sum.elim_inl, Sum.elim_inr,
      Finset.prod_mul_distrib]
    ring

/-- Encaje de las coordenadas del núcleo q. -/
abbrev jq (q : Q) : fb_V (O q).γ (O q).τ → fb_V (N.pega O sl).γ (N.pega O sl).τ :=
  fb_J (fun α => (Sum.inr ⟨q, α⟩ : N.γ ⊕ Σ q, (O q).γ)) (fun u => (Sum.inr ⟨q, u⟩ : N.τ ⊕ Σ q, (O q).τ))

omit [Fintype Q] [DecidableEq Q] in
theorem inj_q (q : Q) {X : Type} {Y : Q → Type} :
    Function.Injective (fun a : Y q => (Sum.inr ⟨q, a⟩ : X ⊕ Σ q, Y q)) := by
  intro a b h
  simpa using h

omit [Fintype Q] [DecidableEq Q] in
theorem ne_q {q q' : Q} (h : q' ≠ q) {X : Type} {Y : Q → Type} (a : Y q) (b : Y q') :
    (Sum.inr ⟨q, a⟩ : X ⊕ Σ q, Y q) ≠ Sum.inr ⟨q', b⟩ := by
  intro e
  simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at e
  exact h e.1.symm

theorem fP_base (i : N.ι) (q : Q) (v : fb_V (O q).γ (O q).τ) :
    (N.pega O sl).formas (.inl i) (jq q v) = 0 :=
  fb_forma_map_J_cero Sum.inl Sum.inl (fun _ _ => Sum.inr_ne_inl) (fun _ _ => Sum.inr_ne_inl) _ (N.ec i) v

theorem fP_int (q : Q) (i : (O q).ι) (v : fb_V (O q).γ (O q).τ) :
    (N.pega O sl).formas (.inr (.inl ⟨q, i⟩)) (jq q v) = (O q).formas i v :=
  fb_forma_map_J (inj_q (X := N.γ) (Y := fun q => (O q).γ) q) (inj_q (X := N.τ) (Y := fun q => (O q).τ) q)
    (O q).fam (N.pega O sl).fam (fun _ => rfl) ((O q).ec i) v

theorem fP_int_ne {q q' : Q} (h : q' ≠ q) (i : (O q').ι) (v : fb_V (O q).γ (O q).τ) :
    (N.pega O sl).formas (.inr (.inl ⟨q', i⟩)) (jq q v) = 0 :=
  fb_forma_map_J_cero (fun b => (Sum.inr ⟨q', b⟩ : N.γ ⊕ Σ q, (O q).γ))
    (fun b => (Sum.inr ⟨q', b⟩ : N.τ ⊕ Σ q, (O q).τ))
    (fun a b => ne_q (X := N.γ) (Y := fun q => (O q).γ) h a b)
    (fun a b => ne_q (X := N.τ) (Y := fun q => (O q).τ) h a b) _ ((O q').ec i) v

theorem fP_bd (hfam : ∀ q b u, sl q b = .inr u → N.fam u = (O q).fb b) (q : Q) (b : Bool)
    (x : {β // (O q).bd b = some β}) (v : fb_V (O q).γ (O q).τ) :
    (N.pega O sl).formas (.inr (.inr ⟨q, b, x⟩)) (jq q v) = fb_cas ((O q).fb b) x.1 v := by
  show (N.ecBorde O sl q b x.1).forma (N.pega O sl).fam (jq q v) = _
  unfold ecBorde
  cases h : sl q b with
  | inl α₀ =>
    simp only [Sum.elim_inl, fb_Ec.forma, Pi.sub_apply]
    rw [fb_cas_J (inj_q (X := N.γ) (Y := fun q => (O q).γ) q),
      fb_cas_J_cero _ _ _ (fun _ => Sum.inr_ne_inl), sub_zero]
  | inr u =>
    simp only [Sum.elim_inr, fb_Ec.forma, Pi.sub_apply]
    rw [fb_cas_J (inj_q (X := N.γ) (Y := fun q => (O q).γ) q), fb_var_J_cero _ _ (fun _ => Sum.inr_ne_inl),
      sub_zero]
    rw [show (N.pega O sl).fam (.inl u) = (O q).fb b from hfam q b u h]

theorem fP_bd_ne {q q' : Q} (hq : q' ≠ q) (b : Bool) (x : {β // (O q').bd b = some β})
    (v : fb_V (O q).γ (O q).τ) : (N.pega O sl).formas (.inr (.inr ⟨q', b, x⟩)) (jq q v) = 0 := by
  show (N.ecBorde O sl q' b x.1).forma (N.pega O sl).fam (jq q v) = _
  unfold ecBorde
  cases sl q' b with
  | inl α₀ =>
    simp only [Sum.elim_inl, fb_Ec.forma, Pi.sub_apply]
    rw [fb_cas_J_cero _ _ _ (fun a => ne_q (X := N.γ) (Y := fun q => (O q).γ) hq a x.1),
      fb_cas_J_cero _ _ _ (fun _ => Sum.inr_ne_inl), sub_zero]
  | inr u =>
    simp only [Sum.elim_inr, fb_Ec.forma, Pi.sub_apply]
    rw [fb_cas_J_cero _ _ _ (fun a => ne_q (X := N.γ) (Y := fun q => (O q).γ) hq a x.1),
      fb_var_J_cero _ _ (fun _ => Sum.inr_ne_inl), sub_zero]

/-- El rango de la red con los núcleos pegados: el de la base más ecuaciones y bordes de los núcleos. -/
theorem rango_pega (hfam : ∀ q b u, sl q b = .inr u → N.fam u = (O q).fb b) (hO : ∀ q, (O q).InvN) :
    (N.pega O sl).rango = N.rango + ∑ q, (Fintype.card (O q).ι + Fintype.card (O q).BdI) := by
  have hR : Set.range (N.pega O sl).formas = Set.range (fun i => (N.pega O sl).formas (.inl i)) ∪
      Set.range (fun k => (N.pega O sl).formas (.inr k)) := by
    ext f
    constructor
    · rintro ⟨i | k, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨k, rfl⟩) <;> exact ⟨_, rfl⟩
  have hB : Set.range (fun i => (N.pega O sl).formas (.inl i)) =
      fb_extB N.γ N.τ (Σ q, (O q).γ) (Σ q, (O q).τ) '' Set.range N.formas := by
    ext f
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (fb_forma_inl N.fam (N.pega O sl).fam (fun _ => rfl) (N.ec i)).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, fb_forma_inl N.fam (N.pega O sl).fam (fun _ => rfl) (N.ec i)⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (N.pega O sl).formas (.inl i))) =
      N.rango := by
    rw [hB]
    exact fb_rango_imagen _ (fb_extB_inj _ _ _ _) _
  unfold rango
  rw [hR, fb_rango_union (fun y : Σ q, fb_V (O q).γ (O q).τ => jq y.1 y.2), h1]
  · congr 1
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.card_sigma, Fintype.sum_bool, card_some, card_some, card_BdI]
    ring
  · rintro _ ⟨i, rfl⟩ ⟨q, v⟩
    exact fP_base i q v
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ q, (∀ i, g (.inl ⟨q, i⟩) = 0) ∧ ∀ b (x : {β // (O q).bd b = some β}),
        g (.inr ⟨q, b, x⟩) = 0 := by
      intro q
      have hE : ∑ i, (fun i => g (.inl ⟨q, i⟩)) i • (O q).formas i +
          ∑ b, (fun b => ∑ x : {β // (O q).bd b = some β}, g (.inr ⟨q, b, x⟩)) b • (O q).bdF b = 0 := by
        funext v
        have h := congrFun hg ⟨q, v⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.add_apply] at h ⊢
        rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma] at h
        rw [Finset.sum_eq_single q (fun q' _ hq' => Finset.sum_eq_zero fun i _ => by
            rw [fP_int_ne hq', mul_zero]) (by simp)] at h
        rw [Finset.sum_eq_single q (fun q' _ hq' => Finset.sum_eq_zero fun x _ => by
            rw [fP_bd_ne hq', mul_zero]) (by simp)] at h
        simp only [fP_int, fP_bd hfam] at h
        rw [Fintype.sum_sigma] at h
        convert h using 2
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [suma_borde ((O q).bd b) (fun x => g (.inr ⟨q, b, x⟩)) (fun β => fb_cas ((O q).fb b) β v)]
        congr 1
        unfold bdF
        cases (O q).bd b <;> rfl
      obtain ⟨hc, he⟩ := (hO q).1 _ _ hE
      refine ⟨hc, fun b x => ?_⟩
      have h1 : ((O q).bd b).isSome := by rw [x.2]; rfl
      have h2 := he b h1
      simp only at h2
      rw [suma_sub x.2] at h2
      exact h2
    rintro (⟨q, i⟩ | ⟨q, b, x⟩)
    · exact (key q).1 i
    · exact (key q).2 b x

end fb_Red

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 11. La red base de un diagrama -/

section Base

variable (D : Diagrama)

open Classical in
/-- La red base de un diagrama: los sitios, las líneas de los nudos libres y la de la marca del campo, con
las identidades entre sitios. -/
noncomputable def fb_base (c : ℝ) : fb_Red where
  γ := Fin D.q
  τ := {κ : Fin D.m // rd_libre D κ} ⊕ {_u : Unit // D.marca.isSome = true ∧ D.tipo .marca = .campo}
  ι := {t : Fam × Fin D.q × Fin D.q // D.Unido t.1 t.2.1 t.2.2}
  fam := Sum.elim (fun κ => D.fam κ.1) (fun _ => D.marca.getD .R)
  ec := fun t => .cc t.1.1 t.1.2.1 t.1.2.2
  bd := fun _ => none
  fb := fun _ => .R
  peso := c
  d := 2 * D.q - D.rango + D.f + D.xd

/-- La forma de una identidad entre sitios en la red base es la ecuación del diagrama extendida. -/
theorem fb_base_forma (c : ℝ) (t : (fb_base D c).ι) :
    (fb_base D c).formas t = fb_ext _ _ (ecu D t.1.1 t.1.2.1 t.1.2.2) := by
  funext v
  rcases v with ⟨k, s⟩ | u
  · simp [fb_Red.formas, fb_base, fb_Ec.forma, fb_cas, fb_ext, ecu]
  · simp [fb_Red.formas, fb_base, fb_Ec.forma, fb_cas, fb_ext]

/-- El rango de la red base es el rango del diagrama. -/
theorem fb_base_rango (c : ℝ) : (fb_base D c).rango = D.rango := by
  unfold fb_Red.rango Diagrama.rango
  have : Set.range (fb_base D c).formas = fb_ext _ _ '' D.Ecu := by
    ext f
    simp only [Set.mem_range, Set.mem_image, Diagrama.Ecu, Set.mem_setOf_eq]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t.1.1, t.1.2.1, t.1.2.2, t.2, rfl⟩, (fb_base_forma D c t).symm⟩
    · rintro ⟨_, ⟨F, i, i', hu, rfl⟩, rfl⟩
      exact ⟨⟨(F, i, i'), hu⟩, fb_base_forma D c _⟩
  rw [this]
  exact fb_rango_imagen _ (fb_ext_inj _ _) _

open Classical in
/-- Las variables de la red base son f + x_d. -/
theorem fb_base_card_τ (c : ℝ) : Fintype.card (fb_base D c).τ = D.f + D.xd := by
  show Fintype.card ({κ : Fin D.m // rd_libre D κ} ⊕
    {_u : Unit // D.marca.isSome = true ∧ D.tipo .marca = .campo}) = _
  rw [Fintype.card_sum]
  congr 1
  · rw [← rd_f D, Fintype.card_subtype]
    refine Finset.card_nbij (fun κ : Fin D.m => (κ : ℕ)) ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨κ.isLt, hκ⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact hk.2
  · rw [Fintype.card_subtype]
    unfold Diagrama.xd
    split_ifs with h
    · simp [h]
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_const]
      exact h

/-- La red base cumple la cuenta de dimensiones. -/
theorem fb_base_bien (c : ℝ) :
    (fb_base D c).d + (fb_base D c).rango =
      2 * Fintype.card (fb_base D c).γ + Fintype.card (fb_base D c).τ := by
  rw [fb_base_rango, fb_base_card_τ]
  have h1 := rd_rango_le D
  show 2 * D.q - D.rango + D.f + D.xd + D.rango = 2 * Fintype.card (Fin D.q) + (D.f + D.xd)
  rw [Fintype.card_fin]
  omega

end Base

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 12. Ranuras de los puertos del campo -/

section Ranuras

variable (D : Diagrama)

/-- Los pares del campo, cada uno una vez. -/
def fb_FP : Finset Puerto := D.primeros.filter fun p => D.tipo p = .campo

/-- El puerto cuya línea va primero en el campo de `entrada`. -/
def fb_p1 (p : Puerto) : Puerto := if p.esNudo = true ∧ (D.par p).esNudo = false then D.par p else p

/-- El puerto cuya línea va segundo en el campo de `entrada`. -/
def fb_p2 (p : Puerto) : Puerto := if p.esNudo = true ∧ (D.par p).esNudo = false then p else D.par p

/-- El signo de un par del campo en `entrada`. -/
def fb_eps (p : Puerto) : ℝ := if p.esNudo = (D.par p).esNudo then 1 else -1

/-- El signo de un par de identidad en `entrada`. -/
def fb_sgn (p : Puerto) : ℝ := if p.esNudo = false ∧ (D.par p).esNudo = false then -1 else 1

/-- El sitio elegido de un nudo pegado a algún sitio. -/
noncomputable def fb_sit {κ : ℕ} (h : ¬ rd_libre D κ) : Fin D.q :=
  ⟨(not_not.1 h).choose, (not_not.1 h).choose_spec.choose_spec.choose_spec.1⟩

theorem fb_sit_peg {κ : ℕ} (h : ¬ rd_libre D κ) : cb_pegado D κ (fb_sit D h) :=
  (not_not.1 h).choose_spec

/-- El tipo de las ranuras: casillas de sitios o variables de la base. -/
abbrev fb_Ran := Fin D.q ⊕
  ({κ : Fin D.m // rd_libre D κ} ⊕ {_u : Unit // D.marca.isSome = true ∧ D.tipo .marca = .campo})

open Classical in
/-- La ranura de un puerto del campo: la casilla de su sitio, la del sitio pegado a su nudo, o la variable del
nudo libre o de la marca. -/
noncomputable def fb_ran : (p : Puerto) → p ∈ D.Puertos → D.tipo p = .campo → fb_Ran D
  | .sitio i F, hp, _ => .inl ⟨i, ((sitio_mem D i F).1 hp).1⟩
  | .nudo κ t, hp, _ =>
    if hl : rd_libre D κ then .inr (.inl ⟨⟨κ, ((nudo_mem D κ t).1 hp).1⟩, hl⟩) else .inl (fb_sit D hl)
  | .marca, hp, hc => .inr (.inr ⟨(), (marca_mem D).1 hp, hc⟩)

variable {D}

theorem fb_FP_mem {q : Puerto} (hq : q ∈ fb_FP D) : q ∈ D.Puertos ∧ D.tipo q = .campo := by
  unfold fb_FP primeros at hq
  rw [mem_filter, mem_filter] at hq
  exact ⟨hq.1.1, hq.2⟩

theorem fb_par_mem (hv : D.Valido) {q : Puerto} (hq : q ∈ fb_FP D) :
    D.par q ∈ D.Puertos ∧ D.tipo (D.par q) = .campo := by
  obtain ⟨h1, h2⟩ := fb_FP_mem hq
  obtain ⟨h3, -, -, h4⟩ := v_par hv h1
  exact ⟨h3, h4.trans h2⟩

theorem fb_p1_mem (hv : D.Valido) {q : Puerto} (hq : q ∈ fb_FP D) :
    fb_p1 D q ∈ D.Puertos ∧ D.tipo (fb_p1 D q) = .campo := by
  unfold fb_p1
  split_ifs
  · exact fb_par_mem hv hq
  · exact fb_FP_mem hq

theorem fb_p2_mem (hv : D.Valido) {q : Puerto} (hq : q ∈ fb_FP D) :
    fb_p2 D q ∈ D.Puertos ∧ D.tipo (fb_p2 D q) = .campo := by
  unfold fb_p2
  split_ifs
  · exact fb_FP_mem hq
  · exact fb_par_mem hv hq

variable (D)

/-- El puerto b de un par del campo. -/
def fb_pb (q : Puerto) (b : Bool) : Puerto := cond b (fb_p2 D q) (fb_p1 D q)

variable {D}

theorem fb_pb_mem (hv : D.Valido) {q : Puerto} (hq : q ∈ fb_FP D) (b : Bool) :
    fb_pb D q b ∈ D.Puertos ∧ D.tipo (fb_pb D q b) = .campo := by
  cases b
  · exact fb_p1_mem hv hq
  · exact fb_p2_mem hv hq

variable (D)

/-- Las ranuras de los pares del campo. -/
noncomputable def fb_sl (hv : D.Valido) (q : {p // p ∈ fb_FP D}) (b : Bool) : fb_Ran D :=
  fb_ran D (fb_pb D q.1 b) (fb_pb_mem hv q.2 b).1 (fb_pb_mem hv q.2 b).2

/-- Las familias de los dos puertos de un par del campo. -/
def fb_fq (q : Puerto) : Bool → Fam := fun b => D.famP (fb_pb D q b)

end Ranuras

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 13. Líneas y entradas del diagrama en los índices de la red base -/

section Lineas

variable {D : Diagrama} {n : ℕ} {P : Fin n → Fin n → ℝ} {dd : Fam × ℤ → Fam × ℤ → ℝ}

/-- El índice de la red base de una posición y unas líneas de nudos y marca. -/
def fb_phi (t : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) :
    (Fin D.q → Fin n × Fin n) × (({κ : Fin D.m // rd_libre D κ} ⊕
      {_u : Unit // D.marca.isSome = true ∧ D.tipo .marca = .campo}) → ℤ) :=
  (t.1, Sum.elim (fun κ => t.2.1 κ.1) (fun _ => t.2.2))

/-- El valor de una ranura en un índice de la red base. -/
def fb_val (p : (Fin D.q → Fin n × Fin n) × (({κ : Fin D.m // rd_libre D κ} ⊕
      {_u : Unit // D.marca.isSome = true ∧ D.tipo .marca = .campo}) → ℤ)) (F : Fam) :
    fb_Ran D → ℤ :=
  Sum.elim (fun i => fb_lin F (p.1 i)) p.2

/-- Con las identidades, la línea de un puerto del campo es la de su ranura. -/
theorem fb_lineaP_ran (hv : D.Valido) {pos : Fin D.q → Fin n × Fin n} {lam : Fin D.m → ℤ} {mu : ℤ}
    (hid : rd_Id D (tableroDe n (lineasFis n) P dd n) pos lam mu) (p : Puerto) (hp : p ∈ D.Puertos)
    (hc : D.tipo p = .campo) :
    D.lineaP (tableroDe n (lineasFis n) P dd n) pos lam mu p =
      (D.famP p, fb_val (fb_phi (pos, lam, mu)) (D.famP p) (fb_ran D p hp hc)) := by
  classical
  cases p with
  | sitio i F =>
    have hi := ((sitio_mem D i F).1 hp).1
    rw [rd_lineaP_sitio D (tableroDe n (lineasFis n) P dd n) pos lam mu hi]
    rfl
  | nudo κ t =>
    have hκ := ((nudo_mem D κ t).1 hp).1
    rw [rd_lineaP_nudo D (tableroDe n (lineasFis n) P dd n) pos lam mu hκ]
    simp only [famP, fb_ran]
    split_ifs with hl
    · rfl
    · simp only [fb_val, Sum.elim_inl, Prod.mk.injEq, true_and]
      obtain ⟨t', hs, hF, ht, hpar⟩ := cb_pegado_fam hv (fb_sit_peg D hl)
      have hps : Puerto.sitio (fb_sit D hl) (D.fam κ) ∈ D.Puertos := (sitio_mem D _ _).2 ⟨hs, hF⟩
      have h1 := hid _ hps ht
      rw [hpar, rd_lineaP_sitio D (tableroDe n (lineasFis n) P dd n) pos lam mu hs,
        rd_lineaP_nudo D (tableroDe n (lineasFis n) P dd n) pos lam mu hκ] at h1
      have h2 := (Prod.mk.inj h1).2
      simp only [Fin.eta] at h2
      exact h2.symm.trans (by rfl)
  | marca => rfl

/-- La entrada de un par del campo. -/
theorem fb_entrada_campo {pos : Fin D.q → Fin n × Fin n} {lam : Fin D.m → ℤ} {mu : ℤ}
    {pp : Puerto} (hc : D.tipo pp = .campo) :
    D.entrada (tableroDe n (lineasFis n) P dd n) pos lam mu pp =
      fb_eps D pp * dd (D.lineaP (tableroDe n (lineasFis n) P dd n) pos lam mu (fb_p1 D pp))
        (D.lineaP (tableroDe n (lineasFis n) P dd n) pos lam mu (fb_p2 D pp)) := by
  unfold entrada fb_eps fb_p1 fb_p2
  simp only [hc]
  cases h1 : pp.esNudo <;> cases h2 : (D.par pp).esNudo <;> simp [tableroDe]

/-- La entrada de un par de identidad que se cumple. -/
theorem fb_entrada_id (hv : D.Valido) {pos : Fin D.q → Fin n × Fin n} {lam : Fin D.m → ℤ} {mu : ℤ}
    (hid : rd_Id D (tableroDe n (lineasFis n) P dd n) pos lam mu) {pp : Puerto} (hp : pp ∈ D.Puertos)
    (hc : D.tipo pp = .identidad) :
    D.entrada (tableroDe n (lineasFis n) P dd n) pos lam mu pp = fb_sgn D pp := by
  have he := hid pp hp hc
  have hnn := (v_ident hv hp hc).2
  unfold entrada fb_sgn
  simp only [hc, he, delta, if_true]
  cases h1 : pp.esNudo <;> cases h2 : (D.par pp).esNudo <;> simp_all

end Lineas

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 14. Biyección entre los índices del diagrama y los de la red base -/

section Biyeccion

variable (D : Diagrama) {n : ℕ}

/-- Las variables de la red base. -/
abbrev fb_Tb := {κ : Fin D.m // rd_libre D κ} ⊕ {_u : Unit // D.marca.isSome = true ∧ D.tipo .marca = .campo}

open Classical in
/-- Las líneas de los nudos a partir de un índice de la red base. -/
noncomputable def fb_lam (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) (κ : Fin D.m) : ℤ :=
  if hl : rd_libre D κ then p.2 (.inl ⟨κ, hl⟩) else fb_lin (D.fam κ) (p.1 (fb_sit D hl))

/-- La línea de la marca en una identidad. -/
noncomputable def fb_muId (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) : ℤ :=
  match D.par .marca with
  | .sitio i F => if h : i < D.q then fb_lin F (p.1 ⟨i, h⟩) else 0
  | .nudo κ _ => if h : κ < D.m then fb_lam D p ⟨κ, h⟩ else 0
  | .marca => 0

open Classical in
/-- La línea de la marca. -/
noncomputable def fb_mu (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) : ℤ :=
  if h : D.marca.isSome = true ∧ D.tipo .marca = .campo then p.2 (.inr ⟨(), h⟩)
  else if D.marca.isSome = true then fb_muId D p else 0

/-- Posiciones y líneas de nudos y marca a partir de un índice de la red base. -/
noncomputable def fb_psi (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) :
    (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ :=
  (p.1, fb_lam D p, fb_mu D p)

variable {D}

/-- Las identidades entre sitios de un índice de la red base. -/
theorem fb_unido_idx {c : ℝ} {zs : Bool → ℤ} {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)}
    (hp : p ∈ (fb_base D c).idx n zs) {F : Fam} {i i' : Fin D.q} (h : D.Unido F i i') :
    fb_lin F (p.1 i) = fb_lin F (p.1 i') :=
  ((fb_Red.mem_idx _).1 hp).2.1 ⟨(F, i, i'), h⟩

/-- La línea de un nudo pegado a un sitio es la del sitio. -/
theorem fb_lam_peg (hv : D.Valido) {c : ℝ} {zs : Bool → ℤ} {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)}
    (hp : p ∈ (fb_base D c).idx n zs) {i : ℕ} {F : Fam} {κ t : ℕ} (hi : i < D.q) (hF : F ∈ D.dirs i)
    (ht : D.tipo (.sitio i F) = .identidad) (hpar : D.par (.sitio i F) = .nudo κ t) (hκ : κ < D.m) :
    fb_lam D p ⟨κ, hκ⟩ = fb_lin F (p.1 ⟨i, hi⟩) := by
  classical
  have hpeg : cb_pegado D κ i := ⟨F, t, hi, hF, ht, hpar⟩
  have hl : ¬ rd_libre D κ := fun h => h ⟨i, F, t, hi, hF, ht, hpar⟩
  obtain ⟨t', hi', hF', ht', hpar'⟩ := cb_pegado_fam hv hpeg
  have hfam : D.fam κ = F := by
    have hp1 : Puerto.sitio i F ∈ D.Puertos := (sitio_mem D i F).2 ⟨hi, hF⟩
    have := (v_ident hv hp1 ht).1
    rw [hpar] at this
    exact this
  unfold fb_lam
  rw [dif_neg hl]
  obtain ⟨t'', hs, hFs, hts, hpars⟩ := cb_pegado_fam hv (fb_sit_peg D hl)
  rw [hfam] at hFs hts hpars ⊢
  refine fb_unido_idx hp ⟨(fb_sit D hl).2, hi, hFs, hF, hts, ht, Or.inr ⟨κ, t'', t, hpars, hpar⟩⟩

end Biyeccion

section Psi

variable {D : Diagrama} {n : ℕ} {P : Fin n → Fin n → ℝ} {dd : Fam × ℤ → Fam × ℤ → ℝ}

/-- La línea de un puerto de sitio en las líneas reconstruidas. -/
theorem fb_lP_sitio (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) {i : ℕ} (hi : i < D.q) (F : Fam) :
    D.lineaP (tableroDe n (lineasFis n) P dd n) (fb_psi D p).1 (fb_psi D p).2.1 (fb_psi D p).2.2
      (.sitio i F) = (F, fb_lin F (p.1 ⟨i, hi⟩)) :=
  rd_lineaP_sitio D (tableroDe n (lineasFis n) P dd n) _ _ _ hi F

theorem fb_lP_nudo (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) {κ : ℕ} (hκ : κ < D.m) (t : ℕ) :
    D.lineaP (tableroDe n (lineasFis n) P dd n) (fb_psi D p).1 (fb_psi D p).2.1 (fb_psi D p).2.2
      (.nudo κ t) = (D.fam κ, fb_lam D p ⟨κ, hκ⟩) :=
  rd_lineaP_nudo D (tableroDe n (lineasFis n) P dd n) _ _ _ hκ t

theorem fb_lP_marca (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)) :
    D.lineaP (tableroDe n (lineasFis n) P dd n) (fb_psi D p).1 (fb_psi D p).2.1 (fb_psi D p).2.2
      .marca = (D.marca.getD .R, fb_mu D p) := rfl

/-- Con la marca en una identidad, su línea es la de su compañero. -/
theorem fb_mu_id {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)} (hs : D.marca.isSome = true)
    (ht : D.tipo .marca = .identidad) : fb_mu D p = fb_muId D p := by
  classical
  unfold fb_mu
  rw [dif_neg (fun h => by rw [ht] at h; cases h.2), if_pos hs]

/-- Las líneas reconstruidas cumplen todas las identidades del diagrama. -/
theorem fb_psi_id (hv : D.Valido) {c : ℝ} {zs : Bool → ℤ} {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)}
    (hp : p ∈ (fb_base D c).idx n zs) :
    rd_Id D (tableroDe n (lineasFis n) P dd n) (fb_psi D p).1 (fb_psi D p).2.1 (fb_psi D p).2.2 := by
  intro pp hpp ht
  obtain ⟨hpar, hparpar, hne, htt⟩ := v_par hv hpp
  have hfam := (v_ident hv hpp ht).1
  cases pp with
  | sitio i F =>
    have hi := ((sitio_mem D i F).1 hpp).1
    have hF := ((sitio_mem D i F).1 hpp).2
    rw [fb_lP_sitio p hi]
    rcases cb_parSitio hv hpp ht with ⟨i', -, hq, hu⟩ | ⟨κ, t, hq, hfk⟩ | hq
    · rw [hq] at hpar ⊢
      have hi' := ((sitio_mem D i' F).1 hpar).1
      rw [fb_lP_sitio p hi']
      congr 1
      exact fb_unido_idx (D := D) (i := ⟨i, hi⟩) (i' := ⟨i', hi'⟩) hp hu
    · rw [hq] at hpar ⊢
      have hκ := ((nudo_mem D κ t).1 hpar).1
      rw [fb_lP_nudo p hκ, fb_lam_peg hv hp hi hF ht hq hκ, hfk]
    · rw [hq] at hpar hparpar hfam htt ⊢
      have hs : D.marca.isSome = true := (marca_mem D).1 hpar
      rw [fb_lP_marca, fb_mu_id hs (htt.trans ht)]
      simp only [famP] at hfam
      rw [hfam]
      unfold fb_muId
      rw [hparpar]
      dsimp only
      rw [dif_pos hi]
  | nudo κ t =>
    have hκ := ((nudo_mem D κ t).1 hpp).1
    rw [fb_lP_nudo p hκ]
    rcases cb_parNudo hv hpp ht with ⟨i, hq, hq', hi, hF, hti⟩ | hq
    · rw [hq, fb_lP_sitio p hi, fb_lam_peg hv hp hi hF hti hq' hκ]
    · rw [hq] at hpar hparpar hfam htt ⊢
      have hs : D.marca.isSome = true := (marca_mem D).1 hpar
      rw [fb_lP_marca, fb_mu_id hs (htt.trans ht)]
      simp only [famP] at hfam
      rw [hfam]
      unfold fb_muId
      rw [hparpar]
      dsimp only
      rw [dif_pos hκ]
  | marca =>
    have hs : D.marca.isSome = true := (marca_mem D).1 hpp
    rw [fb_lP_marca, fb_mu_id hs ht]
    unfold fb_muId
    cases hq : D.par .marca with
    | sitio i F =>
      rw [hq] at hpar hfam
      have hi := ((sitio_mem D i F).1 hpar).1
      rw [fb_lP_sitio p hi]
      dsimp only
      rw [dif_pos hi]
      simp only [famP] at hfam
      rw [hfam]
    | nudo κ t =>
      rw [hq] at hpar hfam
      have hκ := ((nudo_mem D κ t).1 hpar).1
      rw [fb_lP_nudo p hκ]
      dsimp only
      rw [dif_pos hκ]
      simp only [famP] at hfam
      rw [hfam]
    | marca => exact absurd hq hne

end Psi



end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 15. La biyección y la suma del diagrama -/

section Suma

variable {D : Diagrama} {n : ℕ} {P : Fin n → Fin n → ℝ} {dd : Fam × ℤ → Fam × ℤ → ℝ}

open Classical in
/-- Los índices del diagrama que cumplen las identidades. -/
noncomputable def fb_SD (D : Diagrama) (n : ℕ) (P : Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ) :
    Finset ((Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) :=
  (univ ×ˢ (Fintype.piFinset fun κ : Fin D.m => lineasFis n (D.fam κ)) ×ˢ
    D.lineasMarca (tableroDe n (lineasFis n) P dd n)).filter
    (fun t => rd_Id D (tableroDe n (lineasFis n) P dd n) t.1 t.2.1 t.2.2)

theorem fb_mem_SD {t : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ} :
    t ∈ fb_SD D n P dd ↔ (∀ κ : Fin D.m, t.2.1 κ ∈ lineasFis n (D.fam κ)) ∧
      t.2.2 ∈ D.lineasMarca (tableroDe n (lineasFis n) P dd n) ∧
      rd_Id D (tableroDe n (lineasFis n) P dd n) t.1 t.2.1 t.2.2 := by
  classical
  unfold fb_SD
  rw [mem_filter, mem_product, mem_product, Fintype.mem_piFinset]
  simp only [mem_univ, true_and, and_assoc]

/-- Las líneas de marca. -/
theorem fb_lineasMarca (T : Tablero) {F : Fam} (h : D.marca = some F) : D.lineasMarca T = T.lineas F := by
  simp [lineasMarca, h]

theorem fb_lineasMarca_none (T : Tablero) (h : D.marca = none) : D.lineasMarca T = {0} := by
  simp [lineasMarca, h]

/-- El índice de la red base de un índice del diagrama. -/
theorem fb_phi_mem {c : ℝ} {zs : Bool → ℤ} {t : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ}
    (ht : t ∈ fb_SD D n P dd) : fb_phi t ∈ (fb_base D c).idx n zs := by
  obtain ⟨hlam, hmu, hid⟩ := fb_mem_SD.1 ht
  rw [fb_Red.mem_idx]
  refine ⟨fun u => ?_, fun i => ?_, fun s β hs => by cases hs⟩
  · rcases u with ⟨κ, hl⟩ | ⟨u, h⟩
    · exact hlam κ
    · obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 h.1
      rw [fb_lineasMarca _ hF] at hmu
      show t.2.2 ∈ lineasFis n (D.marca.getD .R)
      rw [hF]
      exact hmu
  · exact rd_conteo hid i.1.1 i.1.2.1 i.1.2.2 i.2

open Classical in
/-- Las líneas reconstruidas de un índice de la red base forman un índice del diagrama. -/
theorem fb_psi_mem (hv : D.Valido) {c : ℝ} {zs : Bool → ℤ} {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)}
    (hp : p ∈ (fb_base D c).idx n zs) : fb_psi D p ∈ fb_SD D n P dd := by
  have hw := ((fb_Red.mem_idx _).1 hp).1
  have hlam : ∀ κ : Fin D.m, fb_lam D p κ ∈ lineasFis n (D.fam κ) := by
    intro κ
    unfold fb_lam
    split_ifs with hl
    · exact hw (.inl ⟨κ, hl⟩)
    · exact fb_lin_mem _ _
  rw [fb_mem_SD]
  refine ⟨hlam, ?_, fb_psi_id hv hp⟩
  cases hm : D.marca with
  | none =>
    rw [fb_lineasMarca_none _ hm, mem_singleton]
    show fb_mu D p = 0
    unfold fb_mu
    rw [dif_neg (by rw [hm]; simp), if_neg (by rw [hm]; simp)]
  | some F =>
    rw [fb_lineasMarca _ hm]
    show fb_mu D p ∈ lineasFis n F
    have hs : D.marca.isSome = true := by rw [hm]; rfl
    unfold fb_mu
    split_ifs with h
    · have := hw (.inr ⟨(), h⟩)
      simp only [fb_base, Sum.elim_inr, hm, Option.getD_some] at this
      exact this
    · have hmk : Puerto.marca ∈ D.Puertos := (marca_mem D).2 hs
      have ht : D.tipo .marca = .identidad := by
        cases h' : D.tipo .marca
        · rfl
        · exact absurd ⟨hs, h'⟩ h
      obtain ⟨hpar, -, hne, -⟩ := v_par hv hmk
      have hfam := (v_ident hv hmk ht).1
      simp only [famP, hm, Option.getD_some] at hfam
      unfold fb_muId
      cases hq : D.par .marca with
      | sitio i F' =>
        rw [hq] at hpar hfam
        have hi := ((sitio_mem D i F').1 hpar).1
        simp only [famP] at hfam
        dsimp only
        rw [dif_pos hi, ← hfam]
        exact fb_lin_mem _ _
      | nudo κ t =>
        rw [hq] at hpar hfam
        have hκ := ((nudo_mem D κ t).1 hpar).1
        simp only [famP] at hfam
        dsimp only
        rw [dif_pos hκ, ← hfam]
        exact hlam ⟨κ, hκ⟩
      | marca => exact absurd hq hne

open Classical in
/-- Ida y vuelta desde un índice del diagrama. -/
theorem fb_psi_phi (hv : D.Valido) {t : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ}
    (ht : t ∈ fb_SD D n P dd) : fb_psi D (fb_phi t) = t := by
  obtain ⟨hlamm, hmu, hid⟩ := fb_mem_SD.1 ht
  have hlam : fb_lam D (fb_phi t) = t.2.1 := by
    funext κ
    unfold fb_lam
    split_ifs with hl
    · rfl
    · obtain ⟨t', hs, hF, hts, hpar⟩ := cb_pegado_fam hv (fb_sit_peg D hl)
      have hps : Puerto.sitio (fb_sit D hl) (D.fam κ) ∈ D.Puertos := (sitio_mem D _ _).2 ⟨hs, hF⟩
      have h1 := hid _ hps hts
      rw [hpar, rd_lineaP_sitio D (tableroDe n (lineasFis n) P dd n) _ _ _ hs,
        rd_lineaP_nudo D (tableroDe n (lineasFis n) P dd n) _ _ _ κ.2] at h1
      have h2 := (Prod.mk.inj h1).2
      simp only [Fin.eta] at h2
      exact h2
  refine Prod.ext rfl (Prod.ext hlam ?_)
  show fb_mu D (fb_phi t) = t.2.2
  unfold fb_mu
  split_ifs with h hs
  · rfl
  · have hmk : Puerto.marca ∈ D.Puertos := (marca_mem D).2 hs
    have htm : D.tipo .marca = .identidad := by
      cases h' : D.tipo .marca
      · rfl
      · exact absurd ⟨hs, h'⟩ h
    obtain ⟨hpar, -, hne, -⟩ := v_par hv hmk
    have h1 := hid _ hmk htm
    unfold fb_muId
    cases hq : D.par .marca with
    | sitio i F =>
      rw [hq] at hpar h1
      have hi := ((sitio_mem D i F).1 hpar).1
      rw [rd_lineaP_sitio D (tableroDe n (lineasFis n) P dd n) _ _ _ hi] at h1
      dsimp only
      rw [dif_pos hi]
      exact ((Prod.mk.inj h1).2).symm
    | nudo κ t' =>
      rw [hq] at hpar h1
      have hκ := ((nudo_mem D κ t').1 hpar).1
      rw [rd_lineaP_nudo D (tableroDe n (lineasFis n) P dd n) _ _ _ hκ] at h1
      dsimp only
      rw [dif_pos hκ, hlam]
      exact ((Prod.mk.inj h1).2).symm
    | marca => exact absurd hq hne
  · have hm : D.marca = none := by
      cases hm : D.marca
      · rfl
      · rw [hm] at hs; exact absurd rfl hs
    rw [fb_lineasMarca_none _ hm, mem_singleton] at hmu
    exact hmu.symm

open Classical in
/-- Ida y vuelta desde un índice de la red base. -/
theorem fb_phi_psi {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)} : fb_phi (fb_psi D p) = p := by
  refine Prod.ext rfl (funext fun u => ?_)
  rcases u with ⟨κ, hl⟩ | ⟨u, h⟩
  · show fb_lam D p κ = _
    unfold fb_lam
    rw [dif_pos hl]
  · show fb_mu D p = _
    unfold fb_mu
    rw [dif_pos h]

/-- La suma sobre los índices del diagrama es la suma sobre los de la red base. -/
theorem fb_suma_SD (hv : D.Valido) (c : ℝ) (zs : Bool → ℤ)
    (G : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ → ℝ) :
    ∑ t ∈ fb_SD D n P dd, G t = ∑ p ∈ (fb_base D c).idx n zs, G (fb_psi D p) := by
  refine Finset.sum_nbij' fb_phi (fb_psi D) (fun t ht => fb_phi_mem ht) (fun p hp => fb_psi_mem hv hp)
    (fun t ht => fb_psi_phi hv ht) (fun p _ => fb_phi_psi) (fun t ht => ?_)
  rw [fb_psi_phi hv ht]

end Suma

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 16. El valor del diagrama como suma sobre la red base -/

/-- El peso constante de la red base: factores de simetría, nudos, mitad de la marca y signos. -/
noncomputable def fb_cD (D : Diagrama) : ℝ :=
  (1 / ((D.q.factorial : ℝ) * D.m.factorial)) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
    (if D.marca.isSome then 1 / 2 else 1) *
    (∏ pp ∈ D.primeros.filter (fun p => D.tipo p = .identidad), fb_sgn D pp) * ∏ pp ∈ fb_FP D, fb_eps D pp

section Valor

variable {D : Diagrama}

/-- Hay k pares del campo. -/
theorem fb_card_FP : Fintype.card {p // p ∈ fb_FP D} = D.k := by
  rw [Fintype.card_coe]
  unfold fb_FP primeros Diagrama.k
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact and_comm

/-- Los pares que no son de identidad son los del campo. -/
theorem fb_FP_eq : D.primeros.filter (fun p => ¬ D.tipo p = .identidad) = fb_FP D := by
  unfold fb_FP
  apply Finset.filter_congr
  intro x _
  cases D.tipo x <;> simp

/-- El producto de las entradas en las líneas reconstruidas. -/
theorem fb_prod_entrada (hv : D.Valido) {c : ℝ} {zs : Bool → ℤ} {n : ℕ} {P : Fin n → Fin n → ℝ}
    {dd : Fam × ℤ → Fam × ℤ → ℝ} {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)}
    (hp : p ∈ (fb_base D c).idx n zs) :
    ∏ pp ∈ D.primeros, D.entrada (tableroDe n (lineasFis n) P dd n) (fb_psi D p).1 (fb_psi D p).2.1
        (fb_psi D p).2.2 pp =
      (∏ pp ∈ D.primeros.filter (fun p => D.tipo p = .identidad), fb_sgn D pp) *
        ((∏ pp ∈ fb_FP D, fb_eps D pp) * ∏ q : {p // p ∈ fb_FP D},
          dd (fb_fq D q.1 false, fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
            (fb_fq D q.1 true, fb_val p (fb_fq D q.1 true) (fb_sl D hv q true))) := by
  classical
  have hid := fb_psi_id (P := P) (dd := dd) hv hp
  rw [← Finset.prod_filter_mul_prod_filter_not D.primeros (fun p => D.tipo p = .identidad), fb_FP_eq]
  congr 1
  · refine Finset.prod_congr rfl fun pp hpp => ?_
    rw [mem_filter] at hpp
    have hpp' : pp ∈ D.Puertos := (mem_filter.1 hpp.1).1
    exact fb_entrada_id hv hid hpp' hpp.2
  · rw [← Finset.prod_coe_sort (fb_FP D), ← Finset.prod_coe_sort (fb_FP D), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hc := (fb_FP_mem q.2).2
    rw [fb_entrada_campo hc]
    congr 1
    have e1 := fb_lineaP_ran (P := P) (dd := dd) hv hid (fb_p1 D q.1) (fb_p1_mem hv q.2).1
      (fb_p1_mem hv q.2).2
    have e2 := fb_lineaP_ran (P := P) (dd := dd) hv hid (fb_p2 D q.1) (fb_p2_mem hv q.2).1
      (fb_p2_mem hv q.2).2
    have hφ : fb_phi ((fb_psi D p).1, (fb_psi D p).2.1, (fb_psi D p).2.2) = p := fb_phi_psi
    rw [hφ] at e1 e2
    rw [e1, e2]
    rfl

end Valor

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 17. n^j por el valor del diagrama -/

section Formula

variable {D : Diagrama}

/-- Álgebra de la normalización. -/
theorem fb_alg {x A B N h S E Q : ℝ} {J q a k d : ℕ} (hpow : x ^ J / (x ^ q * x ^ a) = x ^ k / x ^ d) :
    x ^ J * (A * ((B / x ^ q) * N * (h / x ^ a) * (S * (E * Q)))) =
      A * N * h * S * E * B * (x ^ k * Q) / x ^ d := by
  calc _ = A * N * h * S * E * B * Q * (x ^ J / (x ^ q * x ^ a)) := by ring
    _ = A * N * h * S * E * B * Q * (x ^ k / x ^ d) := by rw [hpow]
    _ = _ := by ring

/-- La marca pesa la mitad por n^(x_b + x_d). -/
theorem fb_pesoMarca {n : ℕ} (P : Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ) :
    D.pesoMarca (tableroDe n (lineasFis n) P dd n) =
      (if D.marca.isSome then 1 / 2 else 1) / (n : ℝ) ^ (D.xb + D.xd) := by
  have hx := xb_xd D
  unfold pesoMarca
  split_ifs with hm
  · have h1 : D.xb + D.xd = 1 := by rw [if_pos hm] at hx; omega
    rw [h1, pow_one]
    simp only [tableroDe]
    field_simp
  · have h1 : D.xb + D.xd = 0 := by rw [if_neg hm] at hx; omega
    rw [h1, pow_zero, div_one]

/-- n^j por el valor de un diagrama válido y conexo, en cualquier campo, es una suma sobre la red base con
el campo multiplicado por n en cada par. -/
theorem fb_valor_base (hv : D.Valido) (hcx : D.Conexo) (c : ℝ) {n : ℕ} (hn : 0 < n)
    (P : Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ) (zs : Bool → ℤ) :
    (n : ℝ) ^ D.coste.toNat * valor (tableroDe n (lineasFis n) P dd n) D =
      (∑ p ∈ (fb_base D c).idx n zs, fb_cD D * (∏ i, P (p.1 i).1 (p.1 i).2) *
        ∏ q : {p // p ∈ fb_FP D}, ((n : ℝ) *
          dd (fb_fq D q.1 false, fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
            (fb_fq D q.1 true, fb_val p (fb_fq D q.1 true) (fb_sl D hv q true)))) /
        (n : ℝ) ^ (fb_base D c).d := by
  classical
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨J, hJ⟩ : ∃ J, D.coste.toNat = J := ⟨_, rfl⟩
  have hjd : J + (2 * D.q - D.rango + D.f + D.xd) = D.q + (D.k + D.xb + D.xd) := by
    have h0 := (costeCeroFinal D hv hcx).1
    have h1 : (J : ℤ) = D.coste := by rw [← hJ]; exact Int.toNat_of_nonneg h0
    have h2 : D.coste = (D.rango : ℤ) - D.q - D.f + D.k + D.xb := rfl
    have hr := rd_rango_le D
    omega
  rw [hJ]
  set T := tableroDe n (lineasFis n) P dd n with hT
  let G : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ → ℝ := fun t =>
    (∏ i, T.x (t.1 i).1 (t.1 i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T *
      ∏ pp ∈ D.primeros, D.entrada T t.1 t.2.1 t.2.2 pp
  have hval : valor T D = (1 / ((D.q.factorial : ℝ) * D.m.factorial)) * ∑ t ∈ fb_SD D n P dd, G t := by
    unfold valor
    congr 1
    unfold fb_SD
    rw [Finset.sum_filter_of_ne, rd_suma_triple]
    · rfl
    · intro t _ hne
      by_contra hid
      apply hne
      show _ * ∏ pp ∈ D.primeros, D.entrada T t.1 t.2.1 t.2.2 pp = 0
      rw [rd_prod_cero D hv hid, mul_zero]
  rw [hval, fb_suma_SD hv c zs G, Finset.mul_sum, Finset.mul_sum, rd_sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hE := fb_prod_entrada (P := P) (dd := dd) hv hp
  have hx : ∏ i, T.x ((fb_psi D p).1 i).1 ((fb_psi D p).1 i).2 =
      (∏ i, P (p.1 i).1 (p.1 i).2) / (n : ℝ) ^ D.q := by
    show ∏ i, P (p.1 i).1 (p.1 i).2 / (n : ℝ) = _
    rw [Finset.prod_div_distrib, prod_const, card_univ,
      show Fintype.card (fb_base D c).γ = D.q from Fintype.card_fin D.q]
  have hk : ∏ q : {p // p ∈ fb_FP D}, ((n : ℝ) *
      dd (fb_fq D q.1 false, fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
        (fb_fq D q.1 true, fb_val p (fb_fq D q.1 true) (fb_sl D hv q true))) =
      (n : ℝ) ^ D.k * ∏ q : {p // p ∈ fb_FP D},
        dd (fb_fq D q.1 false, fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
          (fb_fq D q.1 true, fb_val p (fb_fq D q.1 true) (fb_sl D hv q true)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, fb_card_FP]
  have hpow : (n : ℝ) ^ J / ((n : ℝ) ^ D.q * (n : ℝ) ^ (D.xb + D.xd)) =
      (n : ℝ) ^ D.k / (n : ℝ) ^ (fb_base D c).d := by
    rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add, ← pow_add]
    congr 1
    show J + (2 * D.q - D.rango + D.f + D.xd) = D.k + (D.q + (D.xb + D.xd))
    omega
  dsimp only [G]
  rw [hx, fb_pesoMarca, hE, hk]
  unfold fb_cD
  exact fb_alg hpow

end Formula

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 18. Ranuras, familias e incidencias -/

namespace fb_Red

variable {N : fb_Red} {Q : Type} [Fintype Q] [DecidableEq Q] {O : Q → fb_Red}
  {sl : Q → Bool → N.γ ⊕ N.τ}

/-- La cuenta de dimensiones de la red con los núcleos pegados. -/
theorem bien_pega (hfam : ∀ q b u, sl q b = .inr u → N.fam u = (O q).fb b) (hO : ∀ q, (O q).InvN)
    (hN : N.d + N.rango = 2 * Fintype.card N.γ + Fintype.card N.τ) :
    (N.pega O sl).d + (N.pega O sl).rango =
      2 * Fintype.card (N.pega O sl).γ + Fintype.card (N.pega O sl).τ := by
  rw [rango_pega hfam hO]
  have hγ : Fintype.card (N.pega O sl).γ = Fintype.card N.γ + ∑ q, Fintype.card (O q).γ := by
    show Fintype.card (N.γ ⊕ Σ q, (O q).γ) = _
    rw [Fintype.card_sum, Fintype.card_sigma]
  have hτ : Fintype.card (N.pega O sl).τ = Fintype.card N.τ + ∑ q, Fintype.card (O q).τ := by
    show Fintype.card (N.τ ⊕ Σ q, (O q).τ) = _
    rw [Fintype.card_sum, Fintype.card_sigma]
  have hd : (N.pega O sl).d = N.d + ∑ q, (O q).d := rfl
  have hs : ∑ q, (2 * Fintype.card (O q).γ + Fintype.card (O q).τ) =
      ∑ q, ((O q).d + Fintype.card (O q).ι + Fintype.card (O q).BdI) :=
    Finset.sum_congr rfl fun q _ => (hO q).2.1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [hγ, hτ, hd, Finset.sum_add_distrib]
  omega

/-- Las variables de la red con los núcleos pegados tienen incidencia o son axiales. -/
theorem inc_pega (hO : ∀ q, (O q).InvN)
    (hbase : ∀ u : N.τ, fb_ax (N.fam u) ∨ ∃ q b β, (O q).bd b = some β ∧ sl q b = .inr u) :
    ∀ u, (N.pega O sl).Inc u ∨ (N.pega O sl).fam u = .R ∨ (N.pega O sl).fam u = .C := by
  intro u
  rcases u with u | ⟨q, u⟩
  · rcases hbase u with h | ⟨q, b, β, hβ, hs⟩
    · exact Or.inr h
    · refine Or.inl ⟨.inr ⟨q, β⟩, .inr (.inr ⟨q, b, β, hβ⟩), ?_⟩
      show N.ecBorde O sl q b β = _
      unfold ecBorde
      rw [hs]
      rfl
  · by_cases h : ∀ i α, (O q).ec i ≠ .cl α u
    · exact Or.inr ((hO q).2.2.2 u h)
    · push_neg at h
      obtain ⟨i, α, hi⟩ := h
      refine Or.inl ⟨.inr ⟨q, α⟩, .inr (.inl ⟨q, i⟩), ?_⟩
      show ((O q).ec i).map _ _ = _
      rw [hi]
      rfl

end fb_Red

section Diag

variable {D : Diagrama}

/-- La familia de la variable de una ranura es la del puerto. -/
theorem fb_ran_fam (c : ℝ) {p : Puerto} (hp : p ∈ D.Puertos) (hc : D.tipo p = .campo)
    {u : (fb_base D c).τ} (h : fb_ran D p hp hc = .inr u) : (fb_base D c).fam u = D.famP p := by
  classical
  cases p with
  | sitio i F => simp [fb_ran] at h
  | nudo κ t =>
    unfold fb_ran at h
    dsimp only at h
    split_ifs at h with hl
    · simp only [Sum.inr.injEq] at h
      subst h
      rfl
  | marca =>
    simp only [fb_ran, Sum.inr.injEq] at h
    subst h
    rfl

/-- Las ranuras son congruentes en el puerto. -/
theorem fb_ran_congr {p p' : Puerto} (h : p = p') (hp : p ∈ D.Puertos) (hc : D.tipo p = .campo)
    (hp' : p' ∈ D.Puertos) (hc' : D.tipo p' = .campo) : fb_ran D p hp hc = fb_ran D p' hp' hc' := by
  subst h
  rfl

/-- La familia de la variable de la ranura de un par. -/
theorem fb_sl_fam (hv : D.Valido) (c : ℝ) (q : {p // p ∈ fb_FP D}) (b : Bool) {u : (fb_base D c).τ}
    (h : fb_sl D hv q b = .inr u) : (fb_base D c).fam u = fb_fq D q.1 b :=
  fb_ran_fam c _ _ h

/-- El valor de una ranura es una línea física. -/
theorem fb_val_mem (hv : D.Valido) {c : ℝ} {n : ℕ} {zs : Bool → ℤ}
    {p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)} (hp : p ∈ (fb_base D c).idx n zs)
    (q : {p // p ∈ fb_FP D}) (b : Bool) :
    fb_val p (fb_fq D q.1 b) (fb_sl D hv q b) ∈ lineasFis n (fb_fq D q.1 b) := by
  cases h : fb_sl D hv q b with
  | inl i => exact fb_lin_mem _ _
  | inr u =>
    have hw := ((fb_Red.mem_idx _).1 hp).1 u
    rw [fb_sl_fam hv c q b h] at hw
    exact hw

/-- Un nudo libre de familia oblicua tiene un puerto en un par del campo. -/
theorem fb_libre_campo (hv : D.Valido) {κ : Fin D.m} (hl : rd_libre D κ) (hob : ¬ fb_ax (D.fam κ)) :
    ∃ (q : {p // p ∈ fb_FP D}) (b : Bool), fb_pb D q.1 b = .nudo κ 0 := by
  have hp0 : Puerto.nudo κ 0 ∈ D.Puertos := by
    rw [nudo_mem]
    have := v_puertos hv κ.2
    exact ⟨κ.2, by omega⟩
  have hc0 : D.tipo (.nudo κ 0) = .campo := by
    cases ht : D.tipo (.nudo κ 0)
    · exfalso
      rcases cb_parNudo hv hp0 ht with ⟨i, -, hq', hi, hF, hti⟩ | hq
      · exact hl ⟨i, D.fam κ, 0, hi, hF, hti, hq'⟩
      · have hfam := (v_ident hv hp0 ht).1
        rw [hq] at hfam
        obtain ⟨hpar, -, -, -⟩ := v_par hv hp0
        rw [hq] at hpar
        obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 ((marca_mem D).1 hpar)
        simp only [famP, hF, Option.getD_some] at hfam
        exact hob (hfam ▸ hv.2.2.2.2.1 F hF)
    · rfl
  obtain ⟨hpar, hparpar, hne, htt⟩ := v_par hv hp0
  have hord : (Puerto.nudo κ 0).orden ≠ (D.par (.nudo κ 0)).orden := fun h => hne (orden_inj h).symm
  obtain ⟨pp, hpp, hcases⟩ : ∃ pp, pp ∈ fb_FP D ∧ (pp = .nudo κ 0 ∨ D.par pp = .nudo κ 0) := by
    rcases Nat.lt_or_gt_of_ne hord with h | h
    · refine ⟨_, ?_, Or.inl rfl⟩
      unfold fb_FP primeros
      rw [mem_filter, mem_filter]
      exact ⟨⟨hp0, h⟩, hc0⟩
    · refine ⟨D.par (.nudo κ 0), ?_, Or.inr hparpar⟩
      unfold fb_FP primeros
      rw [mem_filter, mem_filter, hparpar]
      exact ⟨⟨hpar, h⟩, htt.trans hc0⟩
  refine ⟨⟨pp, hpp⟩, ?_⟩
  unfold fb_pb fb_p1 fb_p2
  by_cases hc : pp.esNudo = true ∧ (D.par pp).esNudo = false
  · rcases hcases with h | h
    · exact ⟨true, by rw [cond_true, if_pos hc]; exact h⟩
    · exact ⟨false, by rw [cond_false, if_pos hc]; exact h⟩
  · rcases hcases with h | h
    · exact ⟨false, by rw [cond_false, if_neg hc]; exact h⟩
    · exact ⟨true, by rw [cond_true, if_neg hc]; exact h⟩

end Diag

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 19. Las aristas del campo en casillas (`LeyCampoEnCasillas`) -/

/-- Suma sobre las posiciones de una lista. -/
theorem fb_sum_get {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

/-- `LeyCampoEnCasillas`: con el campo truncado, n^j por el valor de cada diagrama válido y conexo es una
suma finita de redes de casillas bien formadas. -/
theorem campoEnCasillas : LeyCampoEnCasillas := by
  intro D hv hcx θ S
  classical
  let L : {p // p ∈ fb_FP D} → List fb_Red := fun q => fb_lCT θ S (fb_fq D q.1 false) (fb_fq D q.1 true)
  let Ch := ∀ q : {p // p ∈ fb_FP D}, Fin (L q).length
  let O : Ch → {p // p ∈ fb_FP D} → fb_Red := fun ch q => (L q).get (ch q)
  let N := fb_base D (fb_cD D)
  let R : Ch → fb_Red := fun ch => N.pega (O ch) (fb_sl D hv)
  have hspec : ∀ ch q, (O ch q).fb = fb_dos (fb_fq D q.1 false) (fb_fq D q.1 true) ∧ (O ch q).InvN :=
    fun ch q => fb_lCT_spec θ S _ (List.get_mem _ _)
  have hfb : ∀ ch q b, (O ch q).fb b = fb_fq D q.1 b := by
    intro ch q b
    rw [(hspec ch q).1]
    cases b <;> rfl
  have hfam : ∀ ch q b u, fb_sl D hv q b = .inr u → N.fam u = (O ch q).fb b := by
    intro ch q b u h
    rw [hfb]
    exact fb_sl_fam hv _ q b h
  have hinc : ∀ ch, ∀ u, (R ch).Inc u ∨ (R ch).fam u = .R ∨ (R ch).fam u = .C := by
    intro ch
    apply fb_Red.inc_pega (fun q => (hspec ch q).2)
    intro u
    rcases u with ⟨κ, hl⟩ | ⟨u, hu⟩
    · by_cases hax : fb_ax (D.fam κ)
      · exact Or.inl hax
      · right
        obtain ⟨q, b, hqb⟩ := fb_libre_campo hv hl hax
        have hsl : fb_sl D hv q b = .inr (.inl ⟨κ, hl⟩) := by
          unfold fb_sl
          rw [fb_ran_congr hqb _ _ (by rw [← hqb]; exact (fb_pb_mem hv q.2 b).1)
            (by rw [← hqb]; exact (fb_pb_mem hv q.2 b).2)]
          unfold fb_ran
          dsimp only
          rw [dif_pos hl]
        cases hb : (O ch q).bd b with
        | none =>
          exfalso
          have h1 := (hspec ch q).2.2.2.1 b hb
          rw [hfb] at h1
          unfold fb_fq at h1
          rw [hqb] at h1
          exact hax h1
        | some β => exact ⟨q, b, β, hb, hsl⟩
    · left
      obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 hu.1
      show fb_ax (D.marca.getD .R)
      rw [hF]
      exact hv.2.2.2.2.1 F hF
  refine ⟨Fintype.card Ch, fun t => (R ((Fintype.equivFin Ch).symm t)).aRC, fun t => ?_, fun P n hn => ?_⟩
  · exact fb_Red.bien_aRC _ (fb_Red.bien_pega (hfam _) (fun q => (hspec _ q).2) (fb_base_bien D _))
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    set zs : Bool → ℤ := fun _ => 0 with hzs
    -- cada núcleo de la lista, en las líneas de sus ranuras
    have hq : ∀ (q : {p // p ∈ fb_FP D}) (p : (Fin D.q → Fin n × Fin n) × (fb_Tb D → ℤ)),
        p ∈ N.idx n zs →
        ∑ i : Fin (L q).length, ((L q).get i).suma P n
            (fun b => N.valR p (((L q).get i).fb b) (fb_sl D hv q b)) / (n : ℝ) ^ ((L q).get i).d =
          (n : ℝ) * campoTrunc n (fun i j => P n i j / n) θ S
            (fb_fq D q.1 false, fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
            (fb_fq D q.1 true, fb_val p (fb_fq D q.1 true) (fb_sl D hv q true)) := by
      intro q p hp
      rw [fb_campoTrunc P hn θ S (fb_val_mem hv hp q false) (fb_val_mem hv hp q true),
        ← List.sum_map_mul_left, ← fb_sum_get]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfi : ((L q).get i).fb = fb_dos (fb_fq D q.1 false) (fb_fq D q.1 true) :=
        (fb_lCT_spec θ S _ (List.get_mem _ _)).1
      have hz : (fun b => N.valR p (((L q).get i).fb b) (fb_sl D hv q b)) =
          fb_dos (fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
            (fb_val p (fb_fq D q.1 true) (fb_sl D hv q true)) := by
        funext b
        rw [hfi]
        cases b <;> rfl
      rw [hz]
      unfold fb_Red.nucleo
      rw [pow_succ, mul_div_assoc', mul_comm (n : ℝ), mul_div_mul_right _ _ hn']
    rw [Equiv.sum_comp (Fintype.equivFin Ch).symm (fun ch => (R ch).aRC.valorRC P n)]
    rw [show tableroTrunc n (P n) θ S = tableroDe n (lineasFis n) (P n)
      (campoTrunc n (fun i j => P n i j / n) θ S) n from rfl,
      fb_valor_base hv hcx (fb_cD D) hn (P n) _ zs]
    have hR : ∀ ch, (R ch).aRC.valorRC P n = (∑ p ∈ N.idx n zs, fb_cD D * (∏ i, P n (p.1 i).1 (p.1 i).2) *
        ∏ q, ((O ch q).suma P n (fun b => N.valR p ((O ch q).fb b) (fb_sl D hv q b)) /
          (n : ℝ) ^ (O ch q).d)) / (n : ℝ) ^ N.d := by
      intro ch
      rw [fb_Red.valor_aRC (R ch) (fun _ => rfl) (hinc ch) P n hn zs,
        fb_Red.suma_pega (fun _ => rfl) (hfam ch) P n zs zs, rd_sum_div, rd_sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      show _ / (n : ℝ) ^ (N.d + ∑ q, (O ch q).d) = _
      rw [pow_add, show N.peso = fb_cD D from rfl]
      ring
    simp only [hR]
    rw [← rd_sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.prod_congr rfl fun q _ => (hq q p hp).symm, Finset.prod_univ_sum, Fintype.piFinset_univ]

end ReinasCoste
