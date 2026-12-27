import ReinasMetas.Exterior

/-! De estimaciones de átomos a los dos discos del motor. La diagonal
ya está cancelada por los márgenes. En un par fuera de ella intervienen
a lo sumo una torre y una reina. -/
namespace ReinasMetas.Exterior
open Finset Filter Topology ReinasDiscos ReinasCorrespondencia ReinasExtraccion
open ReinasCoste (Fam Tablero idx)
open ReinasUnica ReinasComponentes ReinasRecorte ReinasInserta
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 1550

variable {U : Atomos} {L R C D : Finset ℕ} {s n : ℕ}
  {ρ B K : ℝ} {x w : Finset ℕ → ℂ → ℂ}

def viva (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (e : Finset ℕ) (z : ℂ) :=
  if e ⊆ L then x e z else 0

theorem activa {e : Finset ℕ} (he : e ∈ fibrasFila U L) :
    viva L x e = x e := by
  funext z
  exact if_pos (mem_filter.mp he).2

theorem origenVivo (ho : OrigenPlano U L R C s x) : OrigenPlano U L R C s (viva L x) := by
  intro a ha
  rw [activa ha,ho a ha]

theorem calibreVivo {v : ℕ → ℂ → ℂ} (h : Calibre U L w x v) :
    Calibre U L w (viva L x) v := by
  intro e he z
  rw [activa he,h e he z]

theorem margenVivo {z : ℂ} (h : Margen U L x z) : Margen U L (viva L x) z := by
  intro i hi
  refine Eq.trans (sum_congr rfl ?_) (h i hi)
  intro e he
  exact congrFun (activa (x:=x) (mem_filter.mp he).1) z

structure Borde (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (s : ℕ) (ρ B : ℝ) :
    Prop where
  radio : 0 < ρ
  cota : 0 ≤ B
  regular : ∀ a ∈ fibrasFila U L, DifferentiableOn ℂ (x a) (Metric.closedBall 0 ρ)
  vacante : ∀ k, {k} ∈ fibrasFila U L → ∀ z : ℂ, ‖z‖ = ρ → ‖x {k} z - x {k} 0‖ ≤ B
  varios : ∀ a ∈ fibrasFila U L, 1 < a.card → ∀ z : ℂ, ‖z‖ = ρ →
    ‖x a z - x a 0‖ ≤ B/s

theorem bordeVivo (h : Borde U L x s ρ B) : Borde U L (viva L x) s ρ B := by
  refine ⟨h.radio,h.cota,?_,?_,?_⟩
  · intro a ha
    rw [activa ha]
    exact h.regular a ha
  · intro k hk
    rw [activa hk]
    exact h.vacante k hk
  · intro a ha
    rw [activa ha]
    exact h.varios a ha

def coste (n : ℕ) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) (i j : Linea) (a : Finset ℕ) :=
  ‖columnasGram (columna n) x i j a z - columnasGram (columna n) x i j a 0‖

theorem costePar {i j : Linea} {z : ℂ} (hne : i ≠ j) {a : Finset ℕ}
    (hi : i ∈ soporte n a) (hj : j ∈ soporte n a) :
    coste n x z i j a = ‖x a z - x a 0‖ := by
  simp [coste,columnasGram,columna,hne,hi,hj]

theorem desdePares (hc : U ⊆ catalogo n D) (h : Borde U L x s ρ B)
    (i j : Linea) (z : ℂ) (hz : ‖z‖ = ρ) :
    ∑ a ∈ fibrasFila U L, coste n x z i j a ≤ 2*B/s := by
  have hp := h.cota
  by_cases he : i = j
  · subst j
    have he' (a : Finset ℕ) : coste n x z i i a = 0 := by
      simp [coste,columnasGram]
    simp only [he',sum_const_zero]
    positivity
  let I := paresEn (fibrasFila U L) n i j
  have hs : I ⊆ fibrasFila U L := filter_subset _ _
  have hh : I.card ≤ 2 := pocas (U:=fibrasFila U L) (Subset.trans (filter_subset _ _) hc) he
  have hz' (a) (h₀ : a ∈ fibrasFila U L) (ha : a ∉ I) : coste n x z i j a = 0 := by
    by_cases hi : i ∈ soporte n a
    · have hj : j ∉ soporte n a := fun hj => ha (mem_filter.mpr ⟨h₀,hi,hj⟩)
      simp [coste,columnasGram,columna,hj,he]
    · simp [coste,columnasGram,columna,hi,he]
  rw [← sum_subset hs hz']
  calc
    _ ≤ ∑ _a ∈ I, B/s := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha,hi,hj⟩ := mem_filter.mp ha
      have hcard := comun (n:=n) (a:=a) (b:=a) he ⟨hi,hj⟩ ⟨hi,hj⟩
      rw [inter_self] at hcard
      rw [costePar he hi hj]
      exact h.varios _ ha hcard _ hz
    _ ≤ 2*B/s := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hp) (by positivity)

theorem incidencias (hs : 0 < s) (hk : 1 ≤ K) (ht : (L.card:ℝ) ≤ K*s)
    (hc : U ⊆ catalogo n D) (h : Borde U L x s ρ B) :
    Incidencias (soporte n L) (fibrasFila U L) (columnasGram (columna n) x)
      ρ (K*(2*B)) s := by
  have hb := h.cota
  refine ⟨?_,?_,?_⟩
  · intro i j a ha
    change DifferentiableOn ℂ (fun z => if i = j then 0 else
      columna n a i * x a z * columna n a j) (Metric.closedBall 0 ρ)
    by_cases he : i = j
    · simp only [if_pos he]
      exact differentiableOn_const _
    · simp only [if_neg he]
      exact ((differentiableOn_const (columna n a i)).mul
        (h.regular _ ha)).mul (differentiableOn_const (columna n a j))
  · intro i z hz
    refine (sum_le_sum fun j _ => desdePares hc h i j z hz).trans ?_
    rw [sum_const,nsmul_eq_mul,cardinal]
    calc
      _ ≤ K*s * (2*B/s) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = K*(2*B) := by field_simp; ring
  · intro i j z hz
    exact (desdePares hc h i j z hz).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hk) (by positivity))

/-- En una fila, cada átomo no unario activo aporta a otro índice.
Sólo se reserva por separado el gasto de la vacante. -/
theorem costeLinea (h : Borde U L x s ρ B) (k : ℕ) (n : ℕ) (z : ℂ)
    (hz : ‖z‖ = ρ) :
    ∑ a ∈ U with k ∈ a, ‖viva L x a z - viva L x a 0‖ ≤
    B + ∑ j ∈ soporte n L, ∑ a ∈ fibrasFila U L, coste n x z (nombre n k) j a := by
  have hb := h.cota
  have e : (∑ a ∈ U with k ∈ a, ‖viva L x a z - viva L x a 0‖) =
      ∑ a ∈ fibrasFila U L, if k ∈ a then ‖x a z - x a 0‖ else 0 := by
    rw [sum_filter,fibrasFila,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ⊆ L <;> simp [viva,ha]
  rw [e,sum_comm (s:=soporte n L)]
  let f := fun a : Finset ℕ => if a = {k} then B else 0
  have hf : ∑ a ∈ fibrasFila U L, f a ≤ B := by
    by_cases h₁ : ({k} : Finset ℕ) ∈ fibrasFila U L <;> simp [f,h₁,hb]
  refine le_trans ?_ (add_le_add hf le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have hp (j : Linea) (_ : j ∈ soporte n L) : 0 ≤ coste n x z (nombre n k) j a := norm_nonneg _
  have h₀ : 0 ≤ f a := by unfold f; split <;> simp [hb]
  by_cases hk : k ∈ a
  · rw [if_pos hk]
    by_cases h₁ : a = {k}
    · subst a
      exact le_add_of_le_of_nonneg (by simpa [f] using h.vacante k ha _ hz) (sum_nonneg hp)
    have hh : ∃ l ∈ a, l ≠ k := by
      by_contra! hn
      exact h₁ (Finset.ext fun i => by
        rw [mem_singleton]; exact ⟨hn i,fun eq => eq.symm ▸ hk⟩)
    obtain ⟨l,hl,he⟩ := hh
    have hi : nombre n l ∈ soporte n L := (pertenece _ _ _).mpr ((mem_filter.mp ha).2 hl)
    refine le_add_of_nonneg_of_le h₀ (le_trans ?_ (single_le_sum hp hi))
    rw [costePar (fun eq => he (inyectivo n eq).symm)
      ((pertenece n k a).mpr hk) ((pertenece n l a).mpr hl)]
  · rw [if_neg hk]
    exact add_nonneg h₀ (sum_nonneg hp)

theorem discoVivo (hs : 0 < s) (hk : 1 ≤ K) (ht : (L.card:ℝ) ≤ K*s)
    (hc : U ⊆ catalogo n D) (h : Borde U L x s ρ B) :
    Disco U L (viva L x) s ρ (K*(B + K*(2*B))) := by
  have hb := h.cota
  refine ⟨h.radio,by positivity,?_,?_,?_⟩
  · intro a ha
    by_cases he : a ⊆ L
    · rw [activa (U:=U) (L:=L) (e:=a) (mem_filter.mpr ⟨ha,he⟩)]
      exact h.regular a (mem_filter.mpr ⟨ha,he⟩)
    · have e : viva L x a = fun _ => 0 := by funext z; exact if_neg he
      rw [e]
      exact differentiableOn_const _
  · intro a _ he z _
    simp [viva,he]
  · intro z hz
    have hi := incidencias hs hk ht hc h
    refine (sum_le_sum fun k _ => (costeLinea h k n z hz).trans
      (add_le_add (le_refl B) (hi.fila (nombre n k) z hz))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

open ReinasMascara (cuatro cardCuatro)
open ReinasOperador

def tablero (n s : ℕ) (L : Finset ℕ) : Tablero :=
  ⟨n,fun F => ((soporte n L).filter (fun i => i.1 = F)).image Prod.snd,
    fun _ _ => 0,fun _ _ => 0,s⟩

theorem pocasLineas (n : ℕ) (ht : (L.card:ℝ) ≤ K*s) (F : Fam) :
    (((tablero n s L).lineas F).card:ℝ) ≤ K*s := by
  apply le_trans _ ht
  have h : ((tablero n s L).lineas F).card ≤ (soporte n L).card :=
    card_image_le.trans (card_filter_le _ _)
  rw [cardinal] at h
  exact_mod_cast h

def sitio (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (_ : Finset Fam) (i j : Fin n) (_ : Unit) : ℂ → ℂ :=
  if cuatro i j ∈ fibrasFila U L then x (cuatro i j) else fun _ => 0

theorem regularSitio (h : Borde U L x s ρ B) (F : Finset Fam) (i j : Fin n)
    (a : Unit) (_ : a ∈ (univ : Finset Unit)) :
    DifferentiableOn ℂ (sitio U L x F i j a) (Metric.closedBall 0 ρ) := by
  unfold sitio
  split
  · rename_i he
    exact h.regular _ he
  · exact differentiableOn_const _

theorem cotaSitio (hk : 1 ≤ K) (h : Borde U L x s ρ B) (F : Finset Fam)
    (i j : Fin n) (z : ℂ) (hz : ‖z‖ = ρ) :
    ∑ a : Unit, ‖sitio U L x F i j a z - sitio U L x F i j a 0‖ ≤ K*(2*B)/s := by
  have hb := h.cota
  rw [Fintype.sum_unique]
  unfold sitio
  split
  · rename_i he
    refine (h.varios _ he (by rw [cardCuatro]; decide) _ hz).trans ?_
    exact div_le_div_of_nonneg_right
      ((show B ≤ 2*B by linarith).trans (le_mul_of_one_le_left (by positivity) hk)) (by positivity)
  · rw [sub_self,norm_zero]
    positivity

/-- El mismo motor para el padre y las hijas. Las coordenadas del tablero
vienen de L, el único sitio posible en (i,j) es su átomo de cuatro líneas.
El calibre se aplica sólo a fibras vivas. -/
theorem realizaFisica {J : ℕ} {r b : ℝ} {v : ℕ → ℂ → ℂ}
    (hs : 0 < s) (hb : b*(n:ℝ) ≤ s) (hor : ordenInsercion J n ≤ s)
    (hk : 1 ≤ K) (hn : (n:ℝ) ≤ K*s) (ht : (L.card:ℝ) ≤ K*s)
    (hc : U ⊆ catalogo n D) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), Margen U L x z)
    (h : Borde U L x s ρ B) (hr : 0 ≤ r) (hp : 2*r/ρ ≤ 1/2)
    (hu : 2*(2*(2*r/ρ)*(K*(2*B))) ≤ 1/2)
    (hk' : 1 + 8*(2*(2*r/ρ)*(K*(2*B))) ≤ K)
    (hd : 32*r*baseDisco ρ (K*(B + K*(2*B))) ≤ 1) :
    let N := ordenInsercion J n
    let T := tablero n s L
    let S := soporte n L
    let A := soporte n R
    let E := soporte n C
    let I := fibrasFila U L
    let y := viva L x
    let X := sitio (n:=n) U L y
    let ht₀ : 1 ≤ T.s := by change 1 ≤ (s:ℝ); exact_mod_cast (show 1 ≤ s from hs)
    let ha : (A.card:ℝ) = T.s := by change ((soporte n R).card:ℝ) = s; rw [cardinal,H.nr]
    let he : (E.card:ℝ) = T.s := by change ((soporte n C).card:ℝ) = s; rw [cardinal,H.nc]
    let M := desdeCampos T (s:=s) rfl ht₀ hn (pocasLineas n ht) hk
      (separadas n H.separa) ha.le he.le h.radio hr hp
      (mul_nonneg (zero_le_one.trans hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.cota)) hu hk'
      I (columnasGram (columna n) y) (incidencias hs hk ht hc (bordeVivo h))
      (univ : Finset Unit) X (regularSitio (bordeVivo h)) (cotaSitio hk (bordeVivo h)) N
    let a : SitiosZ M.T := fun F i j z => ∑ u : Unit, (X F i j u z - X F i j u 0)
    let W := gramCorregida S A E T.s I (columna n) y
    let d : AristasZ := fun i j z => extiendeCero S (1 - (W z)⁻¹ + proyeccion S A E T.s) i j
    let c : ℂ → ℂ := fun z => -Complex.log ((W z).det / 2) / 2
    PendienteFisico M (bruta U L y (accion U y) (cuentaFila R) r) N (gradoAux N J) →
    Realiza U L w (fun z => potencialZ s J (accion U y) c a d z - sumaCampo L v z) r b K J n := by
  intro N T S A E I y X ht₀ ha he M a W d c hpe
  have hm' : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S, ∑ u ∈ I, columna n u i * y u z * columna n u i = 1 :=
    hm.mono fun _ hz => margenColumnas n (margenVivo hz)
  exact redGram T (s:=s) rfl ht₀ hn (pocasLineas n ht) hk
    (separadas n H.separa) ha he (restringe n H.filas) (restringe n H.cols)
    h.radio hr hp (mul_nonneg (zero_le_one.trans hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.cota)) hu hk'
    I (columna n) y (fun _ hu => sumaFirmada n H hu) hm'
    (fondoGram n H (origenVivo ho)) (incidencias hs hk ht hc (bordeVivo h))
    (univ : Finset Unit) X (regularSitio (bordeVivo h)) (cotaSitio hk (bordeVivo h))
    hs hb hor H (origenVivo ho) hv (calibreVivo hcal) (discoVivo hs hk ht hc h) hd hpe

open ReinasTrayecto (atomos memAtomo)

/-- En la interpolación del padre basta la cota a la derecha sobre
los átomos de varias líneas. El control de vacantes sale del margen. -/
theorem equilibrioPadre {A : Atomos} {q : Finset ℕ → ℝ}
    (H : FondoAxial U L R C s) (ha : A ⊆ fibrasFila U L)
    (hq : ∀ a ∈ A, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ A with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hc : ∀ a ∈ A, 1 < a.card → q a ≤ B/s) :
    let w := recorrido A R C s q
    OrigenPlano U L R C s w ∧ Calibre U L w w (fun _ _ => 0) ∧
    (∀ z, Margen U L w z) ∧ Borde U L w s 1 B := by
  intro w
  let p := fun a => if a ∈ A then q a else 0
  have hb' : 0 ≤ B := zero_le_one.trans hb
  have he (e : Finset ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
      ‖w e z - w e 0‖ = |p e - precioOrigen R C s e| := by
    have hu : w e z - w e 0 = z * ((p e - precioOrigen R C s e : ℝ) : ℂ) := by
      by_cases hh : e ∈ A <;> simp [w,recorrido,p,hh] <;> ring
    rw [hu,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hp (a) : 0 ≤ p a := by
    by_cases ha' : a ∈ A
    · simpa [p,ha'] using hq a ha'
    · simp [p,ha']
  refine ⟨origenRecorrido _ _ _ _ _ _ _,?_,?_,zero_lt_one,hb',?_,?_,?_⟩
  · intro a _ z
    simp
  · intro z i hi
    exact margenSegmento (fondoActivo H) hi ha q (hm i hi) z
  · intro a _ z _
    exact (analiticoRecorrido A R C s q a z).differentiableAt.differentiableWithinAt
  · intro k hk z hz
    rw [he _ _ hz]
    have hi := (mem_filter.mp hk).2 (mem_singleton_self k)
    have h₀ : p {k} ≤ 1 := by
      unfold p
      split
      · rename_i he'
        rw [← hm k hi]
        exact single_le_sum (fun a h => hq a (mem_filter.mp h).1)
          (mem_filter.mpr ⟨he',mem_singleton_self k⟩)
      · exact zero_le_one
    have h₁ : ¬parOrigen R C {k} := by
      rintro ⟨a,h₁,b,h₂,e⟩
      have h₃ : a ∈ ({k} : Finset ℕ) := by rw [e]; exact mem_insert_self _ _
      have h₄ : b ∈ ({k} : Finset ℕ) := by rw [e]; exact mem_insert_of_mem (mem_singleton_self _)
      exact disjoint_left.mp H.separa ((mem_singleton.mp h₃) ▸ h₁) ((mem_singleton.mp h₄) ▸ h₂)
    have h₂ := hp {k}
    rw [precioOrigen,if_neg h₁]
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  · intro a _ hcard z hz
    rw [he _ _ hz]
    have h₁ : p a ≤ B/s := by
      unfold p
      split
      · rename_i h₆
        exact hc a h₆ hcard
      · positivity
    have h₂ : ¬vacOrigen R C a := by
      rintro ⟨k,_,_,rfl⟩
      simp at hcard
    have h₃ := hp a
    have h₄ : (s:ℝ)⁻¹ ≤ B/s := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hb (by positivity)
    have h₅ : 0 ≤ (s:ℝ)⁻¹ := by positivity
    simp only [precioOrigen,if_neg h₂]
    split <;> apply abs_le.mpr <;> constructor <;> linarith

theorem soportePadre (n : ℕ) (L : Finset ℕ) :
    atomos n L ⊆ fibrasFila (catalogo n L) L :=
  fun _ he => mem_filter.mpr ⟨enCatalogo.mpr (Or.inl he),(memAtomo.mp he).1⟩

/-- Una sola escala de corte cubre el paso de t a t+1. -/
theorem umbralComun {b : ℝ} (hb : 0 < b) (hb' : b < 1) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t < ReinasTrayecto.parada b n, ∀ s : ℕ, n-t-1 ≤ s →
      0 < s ∧ b*(n:ℝ) ≤ (s:ℝ) ∧ ordenInsercion J n ≤ s ∧
        (n:ℝ) ≤ (6/b)*s ∧ ((6*n:ℕ):ℝ) ≤ (6/b)*s := by
  obtain ⟨N,hN⟩ := ReinasTrayecto.corte hb hb'
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    umbralOrdenInsercion hb (le_refl 0) J] with n hn hn' hu
  intro t ht s hs
  have he : b*(n:ℝ) ≤ (s:ℝ) := by
    refine ((hN n hn hn').2.2 (t+1) ht).trans ?_
    exact_mod_cast (show n-(t+1) ≤ s by omega)
  obtain ⟨h₁,h₂,_⟩ := hu _ he
  have h₃ : (ordenInsercion J n:ℝ) ≤ s := by
    nlinarith [sq_nonneg ((ordenInsercion J n:ℝ)-1/2)]
  have h₄ : 6*(n:ℝ) ≤ (6/b)*s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith
  exact ⟨by exact_mod_cast h₁,he,by exact_mod_cast h₃,by linarith,by simpa using h₄⟩

/-- Pérdida de margen sin equilibrar. Cada índice retirado comparte
a lo sumo dos átomos con el índice que sobrevive. La cota sirve para
las hijas ficticias igual que para las de peso final positivo. -/
theorem perdidaMargen {d : Finset ℕ} {f : Finset ℕ → ℂ} {k : ℕ}
    (hc : U ⊆ catalogo n D) (hk : k ∈ L \ d)
    (hm : ∑ a ∈ ramaFila U L k, f a = 1) (hb : 0 ≤ B)
    (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖f a‖ ≤ B/s) :
    ‖(∑ a ∈ ramaFila U (L \ d) k, f a) - 1‖ ≤ (d.card:ℝ)*(2*B/s) := by
  let I := (ramaFila U L k).filter (fun a => ¬Disjoint a d)
  have hi : (∑ a ∈ ramaFila U (L \ d) k, f a) - 1 = -(∑ a ∈ I, f a) := by
    have h := (perdidaEnHija U L d k f).trans hm
    change _ + (∑ a ∈ I, f a) = 1 at h
    rw [← h]
    abel
  let g := fun (l : ℕ) (a : Finset ℕ) => if l ∈ a then ‖f a‖ else 0
  have hg (l : ℕ) (a : Finset ℕ) : 0 ≤ g l a := by
    unfold g
    split <;> simp
  rw [hi,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ I, ∑ l ∈ d, g l a := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨l,hl,hd⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp ha).2
      have h₀ := single_le_sum (f:=fun l => g l a) (fun l _ => hg l a) hd
      simpa [g,hl] using h₀
    _ ≤ ∑ _l ∈ d, 2*B/s := by
      rw [sum_comm]
      refine sum_le_sum fun l hl => ?_
      have hne : nombre n k ≠ nombre n l := fun e =>
        (mem_sdiff.mp hk).2 ((inyectivo n e).symm ▸ hl)
      let J := I.filter (fun a => l ∈ a)
      have hs : J ⊆ paresEn U n (nombre n k) (nombre n l) := by
        intro a ha
        obtain ⟨ha,hl⟩ := mem_filter.mp ha
        obtain ⟨ha,hk⟩ := mem_filter.mp (mem_filter.mp ha).1
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(pertenece _ _ _).mpr hk,(pertenece _ _ _).mpr hl⟩
      have hj : J.card ≤ 2 := (card_le_card hs).trans (pocas hc hne)
      unfold g
      rw [← sum_filter]
      calc
        _ ≤ ∑ _a ∈ J, B/s := by
          apply sum_le_sum
          intro a ha
          have hpair := (mem_filter.mp (hs ha)).2
          have hm' := comun (n:=n) (a:=a) (b:=a) hne hpair hpair
          rw [inter_self] at hm'
          exact hf a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1 hm'
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem perdidaHija {d : Finset ℕ} {j k : ℕ} {z : ℂ}
    (hc : U ⊆ catalogo n D) (hd : d ∈ ramaFila U L j) (hk : k ∈ L \ d)
    (hm : Margen U L x z) (hb : 0 ≤ B)
    (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖x a z‖ ≤ B/s) :
    ‖(∑ a ∈ ramaFila U (L \ d) k, x a z) - 1‖ ≤ 8*B/s := by
  have h₄ : d.card ≤ 4 := by
    rcases enCatalogo.mp (hc (mem_filter.mp (mem_filter.mp hd).1).1) with h|⟨_,_,_,_,rfl⟩
    · rcases (memAtomo.mp h).2 with ⟨u,v,rfl⟩|⟨_,_,_,rfl⟩
      · rw [cardCuatro]
      · simp
    · exact (card_insert_le _ _).trans (by simp)
  refine (perdidaMargen (f:=fun a => x a z) hc hk (hm _ (mem_sdiff.mp hk).1) hb hf).trans ?_
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₄ : (d.card:ℝ) ≤ 4)
    (by positivity : 0 ≤ 2*B/s)).trans_eq (by ring)

/-- La escala local y el número de pasos no dependen del orden J. -/
theorem radioComun (hρ : 0 < ρ) (hb : 0 ≤ B) (hk : 2 ≤ K) :
    ∃ (r : ℝ) (p : ℕ), 0 < r ∧ 1 ≤ (p:ℝ)*r ∧ 2*r/ρ ≤ 1/2 ∧
      2*(2*(2*r/ρ)*(K*(2*B))) ≤ 1/2 ∧
      1 + 8*(2*(2*r/ρ)*(K*(2*B))) ≤ K ∧
      32*r*baseDisco ρ (K*(B + K*(2*B))) ≤ 1 := by
  let G := K*(2*B)
  let A := K*(B + G)
  have hg : 0 ≤ G := by unfold G; positivity
  have ha : G ≤ A := by
    unfold A
    exact (le_add_of_nonneg_left hb).trans
      (le_mul_of_one_le_left (add_nonneg hb hg) (show 1 ≤ K by linarith))
  have hn : 0 ≤ A := hg.trans ha
  let r := ρ / (32*(1+2*A))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨p,hp⟩ := exists_nat_ge (1/r)
  have he : 2*r/ρ = 1/(16*(1+2*A)) := by
    unfold r
    field_simp <;> ring
  refine ⟨r,p,hr,(div_le_iff₀ hr).mp hp,?_,?_,?_,?_⟩
  · rw [he,div_le_iff₀ (by positivity : 0 < 16*(1+2*A))]
    linarith
  · change 2*(2*(2*r/ρ)*G) ≤ 1/2
    rw [he,show 2*(2*(1/(16*(1+2*A)))*G) = (4*G)/(16*(1+2*A)) by ring,
      div_le_iff₀ (by positivity : 0 < 16*(1+2*A))]
    linarith
  · refine le_trans ?_ hk
    change 1 + 8*(2*(2*r/ρ)*G) ≤ 2
    rw [he,show 8*(2*(1/(16*(1+2*A)))*G) = (16*G)/(16*(1+2*A)) by ring,
      add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < 16*(1+2*A))]
    linarith
  · change 32*r*((1+2*A)/ρ) ≤ 1
    unfold r
    apply le_of_eq
    field_simp <;> ring

end
end ReinasMetas.Exterior
