import ReinasEnlace.Filas
import Mathlib.Data.Nat.Log

namespace ReinasRealiza.Empalme
open ReinasSaldo
open ReinasContraccion
open ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasContraccion.Filas (cuenta)
open ReinasSaldo.Signo (nivel coste porGrado)
open ReinasEnlace.Corte (ajusta corta constante muestra)
open ReinasEnlace.Llegada (Control)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

variable {s n J : ℕ} {θ B : ℝ}

/-- Con J y θ fijos sólo se cobran en radio cuatro los grados hasta
esta longitud. En el resto basta el radio dos del artículo 6. -/
def largo (n J : ℕ) (θ : ℝ) :=
  Nat.clog 2 n * (2 + ⌈θ * ((J:ℝ) + 1)⌉₊)

theorem reserva (hn : 0 < n) (J : ℕ) (θ : ℝ) :
    (n:ℝ)^2 ≤ (2:ℝ)^largo n J θ * pesoOrden n J θ := by
  let e := θ*((J:ℝ)+1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  have h : (n:ℝ) ≤ (2:ℝ)^Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have ha : (n:ℝ)^e ≤ (n:ℝ)^⌈e⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil e)
  change _ ≤ (2:ℝ)^(Nat.clog 2 n * (2+⌈e⌉₊)) * (n:ℝ)^(-e)
  rw [Real.rpow_neg h₀.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),pow_mul]
  calc
    _ ≤ (n:ℝ)^2 * (n:ℝ)^⌈e⌉₊ := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := by rw [← pow_add]; gcongr

def prefijo (q : Finset (Fin s) → ℝ) (d : ℕ) (U : Finset (Fin s)) :=
  if U.card ≤ d then q U else 0

def colaDos (q : Finset (Fin s) → ℝ) (d : ℕ) (Y : Finset (Fin s)) :=
  ∑ j ∈ range (s+1), if j ≤ d then 0 else |nivel q Y j| * 2^j

variable (q : Finset (Fin s) → ℝ) (d : ℕ) (Y : Finset (Fin s))

theorem grado (j : ℕ) : nivel (prefijo q d) Y j = if j ≤ d then nivel q Y j else 0 := by
  unfold ReinasSaldo.Signo.nivel
  by_cases h : j ≤ d
  · rw [if_pos h]
    exact sum_congr rfl fun U hU => if_pos ((mem_filter.mp hU).2.trans_le h)
  rw [if_neg h]
  exact sum_eq_zero fun U hU => if_neg (fun hu => h ((mem_filter.mp hU).2.symm.trans_le hu))

theorem porNivel : cuenta q Y = ∑ j ∈ range (s+1), nivel q Y j :=
  (porGrado Y q).symm

theorem cola :
    2^d * |cuenta (prefijo q d) Y - cuenta q Y| ≤ colaDos q d Y := by
  rw [porNivel,porNivel q,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  rw [mul_sum,colaDos]
  refine sum_le_sum fun j _ => ?_
  rw [grado]
  by_cases hj : j ≤ d
  · simp [hj]
  simp only [if_neg hj,zero_sub,abs_neg]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge hj)) (abs_nonneg _)

theorem acorta (hn : 0 < n) (hB : 0 ≤ B)
    (h : colaDos q (largo n J θ) Y ≤ B*(n:ℝ)^2) :
    |cuenta (prefijo q (largo n J θ)) Y - cuenta q Y| ≤ B*pesoOrden n J θ := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^largo n J θ)
  exact (cola q _ Y).trans (h.trans ((mul_le_mul_of_nonneg_left (reserva hn J θ) hB).trans_eq (by ring)))

theorem nivelAjustado (δ : ℝ) (j : ℕ) :
    nivel (ajusta q δ) Y j = nivel q Y j + if j = 0 then δ else 0 := by
  simp [ReinasSaldo.Signo.nivel,ReinasEnlace.Corte.ajusta,sum_add_distrib,eq_comm]

theorem costeAjustado (δ : ℝ) : coste (ajusta q δ) Y ≤ coste q Y + |δ| := by
  unfold coste
  have ha : |δ| = ∑ j ∈ range (s+1), if j = 0 then |δ| else 0 := by simp
  rw [ha,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [nivelAjustado]
  by_cases hj : j = 0
  · simpa [hj] using abs_add_le (nivel q Y 0) δ
  simp [hj]

theorem ambas (hn : 0 < n) (hθ : 0 < θ) (hB : 0 ≤ B)
    {δ : ℝ} (hδ : |δ| ≤ B*pesoOrden n J θ)
    (hc : coste (prefijo q (largo n J θ)) Y ≤ B*(n:ℝ)^2) :
    coste (ajusta (prefijo q (largo n J θ)) δ) Y ≤ (2*B)*(n:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : pesoOrden n J θ ≤ (n:ℝ)^2 := by
    unfold ReinasInserta.pesoOrden
    rw [← Real.rpow_natCast (n:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith [show 0 ≤ θ*((J:ℝ)+1) by positivity])
  have h3 := hδ.trans (mul_le_mul_of_nonneg_left h2 hB)
  exact (costeAjustado _ Y δ).trans (by linarith only [hc,h3])

variable {η₁ η₂ : ℝ} {A : Finset (Fin s × Fin s)}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ : ℝ}
  {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop}

/-- La cabeza y la cola se comparan con la misma cara, sin cambiar los
pesos de sus terminaciones. La cola sólo se necesita en caras cortas. -/
theorem corrige (hn : 0 < n) (hB : 0 ≤ B) {δ : ℝ}
    (hδ : |δ| ≤ B*pesoOrden n J θ)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hp : 0 < perHoja M)
    (e : ReinasEnlace.Filas.estable M D η₁)
    (hq : q = corta (muestra A D M) η₂)
    (h : ∀ Y : Finset (Fin s), Y.card ≤ 2 ∨ (Y.card:ℝ) ≤ η₂*s →
      colaDos q (largo n J θ) Y ≤ B*(n:ℝ)^2) :
    Control A D M (min η₁ η₂) (2*B*pesoOrden n J θ)
      (cuenta (ajusta (prefijo q (largo n J θ)) δ)) := by
  have h0 : Control A D M (min η₁ η₂) (B*pesoOrden n J θ) (cuenta (ajusta q δ)) := by
    rw [hq]
    exact ReinasEnlace.Corte.localiza he hp e hδ
  have ha (Y : Finset (Fin s)) (hy : Y.card ≤ 2 ∨ (Y.card:ℝ) ≤ η₂*s) :
      |cuenta (ajusta (prefijo q (largo n J θ)) δ) Y - cuenta (ajusta q δ) Y| ≤
        B*pesoOrden n J θ := by
    rw [ReinasEnlace.Corte.constante,ReinasEnlace.Corte.constante,add_sub_add_right_eq_sub]
    exact acorta q Y hn hB (h Y hy)
  constructor
  · intro Y hy
    exact (abs_sub_le _ (cuenta (ajusta q δ) Y) _).trans
      ((add_le_add (ha Y (Or.inl hy)) (h0.1 Y hy)).trans_eq (by ring))
  intro Y hy ht
  have ht₂ := ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg s))
  obtain ⟨hpos,hlog⟩ := encierraIff.mp (h0.2 Y hy ht)
  refine encierraIff.mpr ⟨hpos,?_⟩
  have ha' := ha Y (Or.inr ht₂)
  rw [abs_sub_comm] at ha'
  exact (abs_sub_le _ (cuenta (ajusta q δ) Y) _).trans
    ((add_le_add hlog ha').trans_eq (by ring))

variable {t : ℕ} {π : OrdenFila n} {z : Posicion n}

def Tramo (C σ θ η B : ℝ) (J : ℕ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let q := corta (muestra (Precios.mascara π t z R G) (Precios.original R G) M) η
    let d := largo n J θ
    let δ := V - ReinasEmpareja.Llegada.origen u v M - cuenta (prefijo q d) univ
    |δ| ≤ B*pesoOrden n J θ ∧
      (∀ Y, coste (prefijo q d) Y ≤ B*(n:ℝ)^2) ∧
      (∀ Y : Finset (Fin (n-t)), Y.card ≤ 2 ∨ (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        colaDos q d Y ≤ B*(n:ℝ)^2)

def Requisito : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ η : ℝ,
      0 < θ ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Tramo C σ θ η B J π (parada b n) z (P J m b ρ π (parada b n) z)

theorem suficiente (h : Requisito) : ReinasEnlace.Llegada.Pendiente := by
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
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hn,(ReinasTransferencias.Llegada.tamano hb hb').eventually
    (hest.and (ReinasEnlace.Corte.positivo hC hσ))] with n hn' hs
  intro hnpos π z hz hdev hco R G hRG M a c he
  obtain ⟨hδ,hcost,hcola⟩ := hn' hnpos π z hz hdev hco R G hRG M a c he
  have ht := hs.1 _ M a c he R G hRG.2.1
  have hp := hs.2 _ M a c he
  have hc := corrige _ hnpos hB hδ he hp ht (η₂:=η₂) rfl hcola
  refine ⟨_,?_,ReinasEnlace.Corte.datos _ he.1.tam (fun Y =>
    ambas _ Y hnpos hθ hB hδ (hcost Y)),hc⟩
  rw [ReinasEnlace.Corte.constante]
  ring

theorem transferencia (h : Requisito) : ReinasFisica.Hoja.B6 :=
  ReinasEnlace.Llegada.transferencia (suficiente h)

end
end ReinasRealiza.Empalme

namespace ReinasRealiza.Sitios
open ReinasSaldo
open ReinasContraccion
open ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasContraccion.Filas (cuenta)
open ReinasSaldo.Signo (nivel coste porGrado)
open ReinasEnlace.Corte (ajusta corta constante muestra)
open ReinasEnlace.Llegada (Control)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

variable {s n : ℕ} {κ : Type} (A : Finset κ) (r : κ → Fin s) (g : Finset κ → ℝ)

/-- La proyección puede identificar muchas casillas en una misma fila.
Las fibras se suman antes de tomar el valor absoluto. -/
def junta (T : Finset (Fin s)) :=
  ∑ U ∈ A.powerset, if U.image r = T then diferenciaActiva g U else 0

theorem recompone : cuenta (junta A r g) = porFilas A r g := by
  funext Y
  have hπ := porFilasEq A r g Y
  rw [Subsingleton.elim (α:=DecidableEq (Fin s))
    (fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq (Fin s))] at hπ
  rw [ReinasContraccion.Filas.cuenta,hπ]
  unfold junta
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_ite_eq]
  simp only [mem_powerset]

theorem proyecta (T : Finset (Fin s)) :
    diferenciaActiva (porFilas A r g) T = junta A r g T := by
  rw [← recompone,ReinasContraccion.Corte.unica]

theorem pesoDos (U : Finset κ) :
    (2:ℝ)^(U.image r).card ≤ 2^U.card :=
  pow_le_pow_right₀ (by norm_num) card_image_le

theorem pesoCuatro (U : Finset κ) (h : 2*(U.image r).card ≤ U.card) :
    (4:ℝ)^(U.image r).card ≤ 2^U.card := by
  have h₄ : (4:ℝ) = 2^2 := by norm_num
  rw [h₄,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

def extras (d : ℕ) (U : Finset κ) : ℝ :=
  if (U.image r).card ≤ d ∧ U.card < 2*(U.image r).card
  then 4^(U.image r).card - 2^U.card else 0

theorem extrasPos (d : ℕ) (U : Finset κ) : 0 ≤ extras r d U := by
  unfold extras
  split
  · rename_i h
    rw [sub_nonneg,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) h.2.le
  exact le_rfl

theorem bajo (d : ℕ) (U : Finset κ) (h : (U.image r).card ≤ d) :
    (4:ℝ)^(U.image r).card ≤ 2^U.card + extras r d U := by
  by_cases he : U.card < 2*(U.image r).card
  · rw [extras,if_pos ⟨h,he⟩]; exact le_of_eq (by ring)
  exact (pesoCuatro r U (not_lt.mp he)).trans (le_add_of_nonneg_right (extrasPos r d U))

def baseDos := ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva g U|

def suplemento (d : ℕ) := ∑ U ∈ A.powerset, extras r d U * |diferenciaActiva g U|

theorem sumaPos (d : ℕ) : 0 ≤ suplemento A r g d :=
  sum_nonneg fun U _ => mul_nonneg (extrasPos r d U) (abs_nonneg _)

theorem apoyo (η : ℝ) (Y : Finset (Fin s)) (j : ℕ) :
    nivel (corta (porFilas A r g) η) Y j =
      ∑ U ∈ A.powerset,
        if (U.image r ⊆ Y ∧ (U.image r).card = j) ∧ (j ≤ 2 ∨ (j:ℝ) ≤ η*s)
        then diferenciaActiva g U else 0 := by
  have hf (T : Finset (Fin s)) :
      corta (porFilas A r g) η T =
        ∑ U ∈ A.powerset, if U.image r = T then
          (if T.card ≤ 2 ∨ (T.card:ℝ) ≤ η*s then diferenciaActiva g U else 0)
          else 0 := by
    rw [ReinasEnlace.Corte.corta,proyecta,junta]
    by_cases h : T.card ≤ 2 ∨ (T.card:ℝ) ≤ η*s <;> simp [h]
  unfold ReinasSaldo.Signo.nivel
  simp_rw [hf]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_ite_eq]
  by_cases he : (U.image r).card = j
  · simp [mem_filter,mem_powerset,he,ite_and]
  simp [mem_filter,mem_powerset,he]

/-- El precio por grado en toda cara se compara con la masa de sitios
original, con un coste adicional elegido sobre esa misma masa. -/
theorem compara (η : ℝ) (Y : Finset (Fin s))
    (w : ℕ → ℝ) (h : ∀ j, 0 ≤ w j) :
    (∑ j ∈ range (s+1), |nivel (corta (porFilas A r g) η) Y j| * w j) ≤
      ∑ U ∈ A.powerset, w (U.image r).card * |diferenciaActiva g U| := by
  let pago := fun (j : ℕ) (U : Finset κ) =>
    if (U.image r).card = j then w j * |diferenciaActiva g U| else 0
  have aux (j : ℕ) :
      |nivel (corta (porFilas A r g) η) Y j| * w j ≤ ∑ U ∈ A.powerset, pago j U := by
    rw [apoyo,mul_comm]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (h j)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun U _ => ?_
    unfold pago
    split
    · rename_i ha
      rw [if_pos ha.1.2]
    rw [abs_zero,mul_zero]
    split
    · exact mul_nonneg (h _) (abs_nonneg _)
    exact le_rfl
  refine (sum_le_sum (s:=range (s+1)) (fun j _ => aux j)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  have hm : (U.image r).card ∈ range (s+1) := mem_range.mpr
    (Nat.lt_succ_of_le (by simpa using card_le_univ (U.image r)))
  unfold pago
  rw [sum_ite_eq,if_pos hm]

theorem radioDos (η : ℝ) (Y : Finset (Fin s)) :
    (∑ j ∈ range (s+1), |nivel (corta (porFilas A r g) η) Y j| * 2^j) ≤ baseDos A g := by
  refine (compara A r g η Y (fun j => 2^j) (fun _ => by positivity)).trans ?_
  exact sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (pesoDos r U) (abs_nonneg _)

theorem radioCuatro (η : ℝ) (Y : Finset (Fin s)) (d : ℕ) :
    (∑ j ∈ range (s+1), |nivel (corta (porFilas A r g) η) Y j| *
      (if j ≤ d then 4^j else 0)) ≤ baseDos A g + suplemento A r g d := by
  refine (compara A r g η Y (fun j => if j ≤ d then 4^j else 0)
    (by intro j; dsimp only; split <;> positivity)).trans ?_
  rw [baseDos,suplemento,← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  split
  · exact bajo r d U ‹_›
  exact add_nonneg (by positivity) (extrasPos _ _ _)

section Fisica
variable {T : Finset (Fin s × Fin s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ : ℝ}
  {Y : Finset (Fin s)} {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop}

theorem sinPares (M : Fin s → Fin s → ℝ) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (hy : Y.card ≤ 1) : ReinasEnlace.Filas.peso M D Y = perHoja M := by
  have ht (τ : ReinasEnlace.Filas.Perm s) : ReinasEnlace.Filas.limpia D Y τ :=
    fun i hi j hj hij => (hij (card_le_one.mp hy i hi j hj)).elim
  simp [ReinasEnlace.Filas.peso,ht,perHoja]

def fisica (M : Fin s → Fin s → ℝ)
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (U : Finset (Fin s × Fin s)) :=
  Real.log (activaMenor M (Oblicuas.legal D) U)

theorem lector (he : ReinasNexos.Escala.Equilibrio T C σ M u v) (hp : 0 < perHoja M)
    (R G : Fin s → Fin n) :
    muestra T (Precios.original R G) M =
      porFilas T Prod.fst (fisica M (Precios.original R G)) := by
  funext Y
  have et : porFilas T Prod.fst (fisica M (Precios.original R G)) Y =
      fisica M (Precios.original R G) (T.filter fun a => a.1 ∈ Y) := by
    unfold porFilas
    apply congrArg (fisica M (Precios.original R G))
    ext a
    simp only [mem_filter]
  rw [et]
  unfold fisica ReinasEnlace.Corte.muestra
  by_cases hy : Y.card ≤ 1
  · rw [if_pos (by omega : Y.card ≤ 2),ReinasEnlace.Llegada.cero _ _ _ hy]
    have h := ReinasEnlace.Filas.normaliza (D:=Precios.original R G) (Y:=Y) he hp
    rw [sinPares _ _ hy,div_self hp.ne'] at h
    exact Real.log_one.symm.trans (congrArg Real.log h.symm)
  by_cases hv : Y.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hv
    rw [if_pos (card_pair hij).le,ReinasTriple.Hoja.lee he R G hij]
    exact congrArg Real.log (ReinasTriple.Activas.legal (D:=Precios.original R G) he
      (Precios.simetria (fun i => (R i).val) (fun i => (G i).val)) hij hp)
  rw [if_neg (by omega : ¬ Y.card ≤ 2)]
  exact congrArg Real.log (ReinasEnlace.Filas.normaliza
    (D:=Precios.original R G) (Y:=Y) he hp).symm

/-- La cancelación ocurre en el logaritmo físico, no sólo en el
indicador de conflicto. No se supone independencia de las torres. -/
theorem sinVecina {U : Finset (Fin s × Fin s)} {i : Fin s × Fin s} (hs : Symmetric D)
    (ha : ∀ j ∈ U, ¬ D i j) :
    fisica M D (insert i U) = fisica M D U := by
  unfold fisica activaMenor
  congr 2
  refine sum_congr rfl fun τ _ => ?_
  rw [filter_insert]
  split
  · have he := Oblicuas.misma
      (i:=i) (S:=U.filter fun e => τ e.1 = e.2) hs (fun j hj => ha j (mem_filter.mp hj).1)
    rw [Subsingleton.elim (α:=DecidableEq (Fin s × Fin s))
      (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin s × Fin s))] at he
    rw [he]
  rfl

theorem cubierta (hs : Symmetric D)
    {U : Finset (Fin s × Fin s)} (hn : diferenciaActiva (fisica M D) U ≠ 0) :
    ReinasNexos.Aisladas.cubierta D U := by
  intro i hi
  by_contra hx
  push_neg at hx
  have h : diferenciaActiva (fisica M D) (insert i (U.erase i)) = 0 := by
    have hi' := ReinasRamas.Perdidas.diferenciaInserta (not_mem_erase i U) (fisica M D)
    rw [Subsingleton.elim (α:=DecidableEq (Fin s × Fin s))
      (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin s × Fin s))] at hi'
    rw [hi',diferenciaActiva]
    refine sum_eq_zero fun V hV => ?_
    have ha (j) (hj : j ∈ V) := mem_erase.mp (mem_powerset.mp hV hj)
    have hx' := sinVecina (M:=M) (i:=i) (U:=V) hs (fun j hj => hx j (ha j hj).2 (ha j hj).1)
    exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr hx'))
  rw [insert_erase hi] at h
  exact hn h

def franja (T : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (d : ℕ) := T.powerset.filter fun U => ReinasNexos.Aisladas.cubierta D U ∧
      (U.image Prod.fst).card ≤ d ∧ U.card < 2*(U.image Prod.fst).card

theorem restringe (T : Finset (Fin s × Fin s)) (hs : Symmetric D) (d : ℕ) :
    suplemento T Prod.fst (fisica M D) d = ∑ U ∈ franja T D d,
      (4^(U.image Prod.fst).card - 2^U.card) * |diferenciaActiva (fisica M D) U| := by
  rw [suplemento,franja,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  by_cases hz : diferenciaActiva (fisica M D) U = 0
  · simp [hz]
  simp only [extras, cubierta hs hz, true_and,ite_mul,zero_mul]

theorem tamano {T : Finset (Fin s × Fin s)} {d : ℕ}
    {U : Finset (Fin s × Fin s)} (h : U ∈ franja T D d) : U.card < 2*d := by
  obtain ⟨_,_,hi,hj⟩ := mem_filter.mp h
  omega

end Fisica
end
end ReinasRealiza.Sitios

namespace ReinasRealiza.Puente
open ReinasSaldo
open ReinasContraccion
open ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasContraccion.Filas (cuenta)
open ReinasSaldo.Signo (nivel coste porGrado)
open ReinasEnlace.Corte (ajusta corta constante muestra)
open ReinasEnlace.Llegada (Control)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

open ReinasRealiza.Empalme (prefijo largo colaDos reserva)
open ReinasRealiza.Sitios (junta baseDos suplemento)

section Corto
variable {s n J : ℕ} {κ : Type} (A : Finset κ) (r : κ → Fin s) (g : Finset κ → ℝ)
  (d : ℕ) {θ B : ℝ}

/-- La aproximación del extremo requiere sólo sumas de sitios de
cardinal a lo sumo d, independientemente de cómo ocupen las filas. -/
def extremo (d : ℕ) :=
  ∑ U ∈ A.powerset, if U.card ≤ d then diferenciaActiva g U else 0

def porImagen :=
  ∑ U ∈ A.powerset, if (U.image r).card ≤ d then diferenciaActiva g U else 0

theorem total (q : Finset (Fin s) → ℝ) :
    corta q 1 = diferenciaActiva q := by
  funext T
  refine if_pos (Or.inr ?_)
  rw [one_mul]
  exact Nat.cast_le.mpr (by simpa using card_le_univ T)

theorem proyectada :
    cuenta (prefijo (corta (porFilas A r g) 1) d) univ = porImagen A r g d := by
  have hf (T : Finset (Fin s)) :
      prefijo (corta (porFilas A r g) 1) d T =
        ∑ U ∈ A.powerset, if U.image r = T then
          (if T.card ≤ d then diferenciaActiva g U else 0) else 0 := by
    rw [ReinasRealiza.Empalme.prefijo,total,Sitios.proyecta,Sitios.junta]
    by_cases h : T.card ≤ d <;> simp [h]
  rw [ReinasContraccion.Filas.cuenta]
  simp_rw [hf]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_ite_eq,if_pos (mem_powerset.mpr (subset_univ _))]

theorem mueve :
    2^d * |porImagen A r g d - extremo A g d| ≤ baseDos A g := by
  rw [porImagen,extremo,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  rw [mul_sum,baseDos]
  refine sum_le_sum fun U _ => ?_
  by_cases hu : U.card ≤ d
  · have hv : (U.image r).card ≤ d := card_image_le.trans hu
    rw [if_pos hv,if_pos hu,sub_self,abs_zero,mul_zero]
    positivity
  rw [if_neg hu,sub_zero]
  split
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hu)) (abs_nonneg _)
  rw [abs_zero,mul_zero]
  positivity

theorem cabeza (Y : Finset (Fin s)) :
    coste (prefijo (corta (porFilas A r g) 1) d) Y ≤
      baseDos A g + suplemento A r g d := by
  refine le_trans (le_of_eq ?_) (Sitios.radioCuatro A r g 1 Y d)
  rw [ReinasSaldo.Signo.coste]
  refine sum_congr rfl fun j _ => ?_
  rw [Empalme.grado]
  by_cases hj : j ≤ d <;> simp [hj]

theorem cola (Y : Finset (Fin s)) :
    colaDos (corta (porFilas A r g) 1) d Y ≤ baseDos A g := by
  refine le_trans ?_ (Sitios.radioDos A r g 1 Y)
  unfold colaDos
  refine sum_le_sum fun j _ => ?_
  split
  · positivity
  exact le_rfl

theorem cerca (hn : 0 < n) (hB : 0 ≤ B)
    (h : baseDos A g ≤ B*(n:ℝ)^2) :
    |cuenta (prefijo (corta (porFilas A r g) 1) (largo n J θ)) univ -
      extremo A g (largo n J θ)| ≤ B*pesoOrden n J θ := by
  rw [proyectada]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^largo n J θ)
  exact (mueve A r g _).trans (h.trans
    ((mul_le_mul_of_nonneg_left (reserva hn J θ) hB).trans_eq (by ring)))

end Corto

variable {n s J t : ℕ} {C σ B θ : ℝ} {π : OrdenFila n} {z : Posicion n}

def DosEstimaciones (C σ θ B : ℝ) (J : ℕ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let T := Precios.mascara π t z R G
    let g := Sitios.fisica M (Precios.original R G)
    let d := largo n J θ
    let δ := V - ReinasEmpareja.Llegada.origen u v M - extremo T g d
    |δ| ≤ B*pesoOrden n J θ ∧
      baseDos T g + suplemento T Prod.fst g d ≤ B*(n:ℝ)^2

theorem localiza (hn : 0 < n) (hB : 0 ≤ B)
    (hp : ∀ (A : Finset (Fin (n-t) × Fin (n-t))) M u v,
      ReinasNexos.Escala.Equilibrio A C σ M u v → 0 < perHoja M)
    {V : ℝ} (h : DosEstimaciones C σ θ B J π t z V) :
    Empalme.Tramo C σ θ 1 (2*B) J π t z V := by
  intro R G hRG M u v he
  let T := Precios.mascara π t z R G
  let g := Sitios.fisica M (Precios.original R G)
  let d := largo n J θ
  obtain ⟨hδ,hc⟩ := h R G hRG M u v he
  have hb : baseDos T g ≤ B*(n:ℝ)^2 :=
    (le_add_of_nonneg_right (Sitios.sumaPos T Prod.fst g d)).trans hc
  have hl := Sitios.lector he (hp _ M u v he) R G
  have hlt : B*(n:ℝ)^2 ≤ 2*B*(n:ℝ)^2 := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  dsimp only
  rw [hl]
  refine ⟨?_,fun Y => (cabeza T Prod.fst g d Y).trans (hc.trans hlt),
    fun Y _ => (cola T Prod.fst g d Y).trans (hb.trans hlt)⟩
  have hm := cerca T Prod.fst g (J:=J) (θ:=θ) hn hB hb
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ (extremo T g d) _).trans ((add_le_add hδ hm).trans_eq (by ring))

def Condicion : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        DosEstimaciones C σ θ B J π (parada b n) z (P J m b ρ π (parada b n) z)

theorem suficiente (h : Condicion) : Empalme.Requisito := by
  intro C σ hC hσ
  obtain ⟨u,hu,hα⟩ := h C σ hC hσ
  refine ⟨u,hu,?_⟩
  intro α ha ha' b hb hb'
  obtain ⟨θ,hθ,hJ⟩ := hα α ha ha' b hb hb'
  refine ⟨θ,1,hθ,one_pos,le_rfl,?_⟩
  intro J hj
  obtain ⟨r,hr,hρ⟩ := hJ J hj
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ₁ hρ₂
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ₁ hρ₂
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hn,(ReinasTransferencias.Llegada.tamano hb hb').eventually
    (ReinasEnlace.Corte.positivo hC hσ)] with n hn' hs
  intro hnpos π z hz hdev hco
  exact localiza hnpos hB hs (hn' hnpos π z hz hdev hco)

theorem transferencia (h : Condicion) : ReinasFisica.Hoja.B6 :=
  Empalme.transferencia (suficiente h)

end
end ReinasRealiza.Puente

