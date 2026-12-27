import ReinasDoble.Equilibrio

namespace ReinasDoble.Equilibrio
open Finset Filter Topology ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1650

variable {D : Set ℂ} {U : Atomos} {L P Q : Finset ℕ} {s : ℕ}
  {w : Finset ℕ → ℂ → ℂ} {K : ℝ}

def entrada (U : Atomos) (L P Q : Finset ℕ) (s : ℕ)
    (w : Finset ℕ → ℂ → ℂ) (z : ℂ) (i k : ℕ) :=
  (∑ a ∈ ramaFila U L i, if k ∈ a then w a z else 0) +
    signo P Q i * signo P Q k / (2*(s:ℂ))

def gramAxial (U : Atomos) (L P Q : Finset ℕ) (s : ℕ)
    (w : Finset ℕ → ℂ → ℂ) (z : ℂ) : Matrix L L ℂ :=
  fun i k => entrada U L P Q s w z i k

def completa (L : Finset ℕ) (N : Matrix L L ℂ) (i k : ℕ) :=
  if hi : i ∈ L then if hk : k ∈ L then N ⟨i,hi⟩ ⟨k,hk⟩ else 0 else 0

theorem sumaL {α : Type} [AddCommMonoid α] (L : Finset ℕ) (f : ℕ → α) :
    ∑ i ∈ L, f i = ∑ i : L, f i := by
  rw [univ_eq_attach,sum_attach]

theorem accion (U : Atomos) (L P Q : Finset ℕ) (s : ℕ) (w : Finset ℕ → ℂ → ℂ)
    (z : ℂ) (v : Vector) (i : ℕ) : jacobiano U L P Q s w z v i =
      ∑ k ∈ L, entrada U L P Q s w z i k * v k := by
  simp only [jacobiano,entrada,add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=L) (t:=ramaFila U L i)]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro a ha
    have he : L.filter (fun k => k ∈ a) = a := by
      ext k
      exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp (mem_filter.mp ha).1).2 h)
    rw [← sum_filter,he,lee,mul_sum]
  · rw [gauge,← mul_div_assoc,mul_sum,sum_div]
    exact sum_congr rfl fun _ _ => by ring

theorem ampliaAccion (L : Finset ℕ) (N : Matrix L L ℂ) (v : Vector) :
    (fun i : L => aplica L (completa L N) v i) = N.mulVec (fun j => v j) := by
  funext i
  rw [aplica,sumaL]
  change _ = ∑ j : L, N i j * v j
  refine sum_congr rfl fun j _ => ?_
  simp only [completa,dif_pos i.property,dif_pos j.property,Subtype.coe_eta]

theorem gramResuelve (U : Atomos) (L P Q : Finset ℕ) (s : ℕ) (w : Finset ℕ → ℂ → ℂ)
    (z : ℂ) (hn : (gramAxial U L P Q s w z).det ≠ 0) (v : Vector) (i : ℕ) (hi : i ∈ L) :
    jacobiano U L P Q s w z
      (aplica L (completa L (gramAxial U L P Q s w z)⁻¹) v) i = v i := by
  let G := gramAxial U L P Q s w z
  rw [accion,sumaL]
  change G.mulVec (fun j : L => aplica L (completa L G⁻¹) v j) ⟨i,hi⟩ = v i
  rw [ampliaAccion,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hn),
    Matrix.one_mulVec]

theorem detHolomorfo {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun z => G z i j) D) :
    DifferentiableOn ℂ (fun z => (G z).det) D := by
  simp only [Matrix.det_apply']
  apply DifferentiableOn.sum
  intro σ _
  apply DifferentiableOn.const_mul
  exact DifferentiableOn.finset_prod fun i _ => h (σ i) i

theorem inversaHolomorfa {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun z => G z i j) D)
    (hn : ∀ z ∈ D, (G z).det ≠ 0) (i j) :
    DifferentiableOn ℂ (fun z => (G z)⁻¹ i j) D := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine ((detHolomorfo h).inv hn).mul ?_
  apply detHolomorfo (G:=fun z => (G z).updateRow j (Pi.single i 1))
  intro a b
  by_cases ha : a = j
  · simp only [ha,Matrix.updateRow_self]
    exact differentiableOn_const _
  · simpa only [Matrix.updateRow_ne ha] using h a b

theorem gramHolomorfa (P Q : Finset ℕ) (s : ℕ)
    (hw : ∀ a ∈ fibrasFila U L, DifferentiableOn ℂ (w a) D) (i j : L) :
    DifferentiableOn ℂ (fun z => gramAxial U L P Q s w z i j) D := by
  unfold gramAxial entrada
  refine DifferentiableOn.add ?_ (differentiableOn_const _)
  apply DifferentiableOn.sum
  intro a ha
  by_cases hj : j.val ∈ a
  · simp only [if_pos hj]
    exact hw a (mem_filter.mp ha).1
  · simp only [if_neg hj]
    exact differentiableOn_const _

theorem inversaAmpliada {G : ℂ → Matrix L L ℂ} (hK : 0 ≤ K)
    (h : ∀ i j, DifferentiableOn ℂ (fun z => G z i j) D)
    (hn : ∀ z ∈ D, (G z).det ≠ 0)
    (hk : ∀ z ∈ D, ∀ i, ∑ k, ‖(G z)⁻¹ i k‖ ≤ K) :
    (∀ i, ∀ k ∈ L, DifferentiableOn ℂ (fun z => completa L (G z)⁻¹ i k) D) ∧
    (∀ z ∈ D, ∀ i, ∑ k ∈ L, ‖completa L (G z)⁻¹ i k‖ ≤ K) := by
  constructor
  · intro i k hk'
    by_cases hi : i ∈ L
    · simp only [completa,dif_pos hi,dif_pos hk']
      exact inversaHolomorfa h hn _ _
    · simp only [completa,dif_neg hi]
      exact differentiableOn_const _
  · intro z hz i
    by_cases hi : i ∈ L
    · rw [sumaL]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hk z hz ⟨i,hi⟩)
      intro j _
      simp only [completa,dif_pos hi,dif_pos j.property,Subtype.coe_eta]
    · simpa [completa,hi] using hK

variable {T d : Finset ℕ} {n j : ℕ} {B : ℝ}

/-- La verificación lineal se hace directamente en las líneas
supervivientes, antes de modificar los pesos. -/
theorem equilibrioGram {Y : Atomos} {q : Finset ℕ → ℝ}
    (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    (hy : Y ⊆ fibrasFila U L) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ Y with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hj : j ∈ P) (hd : d ∈ ramaFila U L j) (hs : 1 < s)
    (hD : IsOpen D) (hz : ∀ z ∈ D, ‖z‖ ≤ 2) (hK : 1 ≤ K)
    (ht : 76800*K^2*B ≤ s)
    (hn : ∀ z ∈ D, (gramAxial U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1)
      (recorrido Y P Q s q) z).det ≠ 0)
    (hk : ∀ z ∈ D, ∀ i, ∑ k, ‖(gramAxial U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d))
      (s-1) (recorrido Y P Q s q) z)⁻¹ i k‖ ≤ K) :
    let x := recorrido Y P Q s q
    ∃ v : ℂ → Vector, (∀ i, DifferentiableOn ℂ (fun z => v z i) D) ∧
      Calibre U (L \ d) x (corrige x v) (fun i z => v z i) ∧
      ∀ z ∈ D, acotado (80*K*B/s) (v z) ∧
        gauge (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1) (v z) = 0 ∧
        Margen U (L \ d) (corrige x v) z := by
  let x := recorrido Y P Q s q
  let G := gramAxial U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1) x
  have hw : ∀ a ∈ fibrasFila U (L \ d), DifferentiableOn ℂ (x a) D := by
    intro a _ z _
    exact (analiticoRecorrido Y P Q s q a z).differentiableAt.differentiableWithinAt
  obtain ⟨hA,hk'⟩ := inversaAmpliada (G:=G) (zero_le_one.trans hK)
    (gramHolomorfa _ _ _ hw) hn hk
  exact equilibraHija (A:=fun z => completa (L \ d) (G z)⁻¹)
    H hc hy hq hm hb hf hj hd hs hD hz hK ht hA hk'
    (fun z h => gramResuelve _ _ _ _ _ _ z (hn z h))

/-- Suma de una fila de torres en el origen, tras el cambio de calibre. -/
theorem torres (hd : Disjoint P Q) (hi : j ∈ P) (s : ℕ)
    (ht : ∀ k ∈ Q, ({j,k} : Finset ℕ) ∈ U) (v : Vector) :
    (∑ a ∈ U.filter (fun a => j ∈ a),
      (precioOrigen P Q s a : ℂ) * Complex.exp (lee v a)) =
    Complex.exp (v j) * ((s:ℂ)⁻¹ * ∑ k ∈ Q, Complex.exp (v k)) := by
  let f := fun k => ({j,k} : Finset ℕ)
  have hn (k) (hk : k ∈ Q) : k ≠ j := fun h => disjoint_left.mp hd hi (h ▸ hk)
  have hu : Set.InjOn f (↑Q : Set ℕ) := by
    intro a ha b _ he
    have he' : a ∈ f b := he ▸ (show a ∈ f a from mem_insert_of_mem (mem_singleton_self a))
    exact mem_singleton.mp ((mem_insert.mp he').resolve_left (hn a ha))
  have hs : Q.image f ⊆ U.filter (fun a => j ∈ a) := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨ht k hk,mem_insert_self _ _⟩
  have hz (a) (ha : a ∈ U.filter (fun a => j ∈ a)) (hm : a ∉ Q.image f) :
      (precioOrigen P Q s a : ℂ) * Complex.exp (lee v a) = 0 := by
    suffices h : precioOrigen P Q s a = 0 by simp [h]
    have hj := (mem_filter.mp ha).2
    by_contra h
    rcases precioNoCero h with ⟨i,_,k,hk,rfl⟩|⟨l,hl,_,rfl⟩
    · have hi' := (mem_insert.mp hj).resolve_right (fun h => hn k hk (mem_singleton.mp h).symm)
      exact hm (mem_image.mpr ⟨k,hk,by dsimp [f]; rw [hi']⟩)
    · exact hl ((mem_singleton.mp hj) ▸ hi)
  rw [← sum_subset hs hz,sum_image hu,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hp : parOrigen P Q (f k) := ⟨j,hi,k,hk,rfl⟩
  rw [precioOrigen,if_pos hp]
  simp only [lee,f,sum_insert (show j ∉ ({k} : Finset ℕ) by simp [(hn k hk).symm]),
    sum_singleton,Complex.exp_add,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

/-- Los márgenes a cero fuerzan el precio plano. No hay que fijar una
rama del logaritmo ni imponer un valor inicial al campo construido. -/
theorem precioForzado {t : ℕ} (H : FondoAxial U L P Q t)
    (ho : OrigenPlano U L P Q s w) {v : ℂ → Vector}
    (hm : Margen U L (corrige w v) 0) :
    OrigenPlano U L P Q t (corrige w v) := by
  let b := fun k => Complex.exp (v 0 k)
  have he (i) (hi : i ∈ L) :
      (∑ a ∈ ramaFila U L i, (precioOrigen P Q s a : ℂ) * Complex.exp (lee (v 0) a)) = 1 := by
    refine Eq.trans (sum_congr rfl ?_) (hm i hi)
    intro a ha
    rw [corrige,ho a (mem_filter.mp ha).1]
  have hf (i) (hi : i ∈ P) : b i * ((s:ℂ)⁻¹ * ∑ k ∈ Q, b k) = 1 :=
    (torres H.separa hi s ((fondoActivo H).pares i hi) (v 0)).symm.trans (he i (H.filas hi))
  have hg (k) (hk : k ∈ Q) : b k * ((s:ℂ)⁻¹ * ∑ i ∈ P, b i) = 1 := by
    have hu (i) (hi : i ∈ P) : ({k,i} : Finset ℕ) ∈ fibrasFila U L := by
      rw [pair_comm]; exact (fondoActivo H).pares i hi k hk
    refine (torres H.separa.symm hk s hu (v 0)).symm.trans ?_
    refine Eq.trans (sum_congr rfl ?_) (he k (H.cols hk))
    intro a _
    rw [precioEspejo Q P]
  intro a ha
  rw [corrige,ho a ha]
  by_cases hp : parOrigen P Q a
  · obtain ⟨i,hi,k,hk,rfl⟩ := hp
    have hp : parOrigen P Q {i,k} := ⟨i,hi,k,hk,rfl⟩
    have hn : i ≠ k := fun e => disjoint_left.mp H.separa hi (e.symm ▸ hk)
    have hb : ∀ l ∈ P, b l = b i := by
      intro l hl
      have hu : (s:ℂ)⁻¹ * ∑ k ∈ Q, b k ≠ 0 := by
        intro e
        have hh := hf i hi
        rw [e,mul_zero] at hh
        exact zero_ne_one hh
      exact mul_right_cancel₀ hu ((hf l hl).trans (hf i hi).symm)
    have hh := hg k hk
    rw [sum_congr (g:=fun _ => b i) rfl hb,sum_const,H.nr,nsmul_eq_mul] at hh
    simp only [precioOrigen,if_pos hp,lee,sum_insert (show i ∉ ({k} : Finset ℕ) by simp [hn]),
      sum_singleton,Complex.exp_add,Complex.ofReal_inv,Complex.ofReal_natCast]
    change (s:ℂ)⁻¹ * (b i * b k) = (t:ℂ)⁻¹
    apply eq_inv_of_mul_eq_one_left
    exact (by ring : (s:ℂ)⁻¹ * (b i * b k) * t = b k * ((s:ℂ)⁻¹ * (t*b i))).trans hh
  by_cases hv : vacOrigen P Q a
  · obtain ⟨l,hl,hk,rfl⟩ := hv
    have hm' := he l ((mem_filter.mp ha).2 (mem_singleton_self l))
    have hll : {l} ∈ ramaFila U L l := mem_filter.mpr ⟨ha,mem_singleton_self l⟩
    rw [sum_eq_single_of_mem {l} hll] at hm'
    · rw [hm',precioOrigen,if_neg hp,if_pos (show vacOrigen P Q {l} from ⟨l,hl,hk,rfl⟩),
        Complex.ofReal_one]
    intro e he' hne
    suffices h : precioOrigen P Q s e = 0 by simp [h]
    have hj := (mem_filter.mp he').2
    by_contra h
    rcases precioNoCero h with ⟨i,hi,j,hj',rfl⟩|⟨j,_,_,rfl⟩
    · rcases mem_insert.mp hj with rfl|h
      · exact hl hi
      · exact hk ((mem_singleton.mp h).symm ▸ hj')
    · exact hne (by rw [mem_singleton.mp hj])
  simp [precioOrigen,hp,hv]

theorem origenHija {v : ℂ → Vector}
    (H : FondoAxial U L P Q s) (hj : j ∈ P) (hd : d ∈ ramaFila U L j)
    (ho : OrigenPlano U L P Q s w) (hm : Margen U (L \ d) (corrige w v) 0) :
    OrigenPlano U (L \ d) P Q (s-1) (corrige w v) := by
  have hw : OrigenPlano U (L \ d) P Q s w := fun a h => ho a (restriccion U L d h)
  have hf := precioForzado (fondoHija H hj hd) (origenReducido hw) hm
  have he : OrigenPlano U (L \ d) P Q (s-1)
      (fun a _ => (precioOrigen P Q (s-1) a : ℂ)) := fun _ _ => rfl
  exact fun a ha => (hf a ha).trans (origenReducido he a ha).symm

theorem cotaCorreccion {a : Finset ℕ} {v : ℂ → Vector} {z : ℂ} {R : ℝ}
    (hr : 8*R ≤ 1) (hv : acotado R (v z)) (ha : a.card ≤ 4) :
    ‖corrige w v a z‖ ≤ 2 * ‖w a z‖ := by
  have h := cotaLee ((norm_nonneg _).trans (hv 0)) hv ha
  have hh := Complex.norm_exp_sub_one_le (show ‖lee (v z) a‖ ≤ 1 by linarith)
  have ht := norm_add_le (Complex.exp (lee (v z) a) - 1) 1
  rw [sub_add_cancel,norm_one] at ht
  rw [corrige,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem bordeHija {Y : Atomos} {q : Finset ℕ → ℝ} {ρ : ℝ} {v : ℂ → Vector}
    (hc : U ⊆ catalogo n T) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hm : ∀ z, Margen U L (recorrido Y P Q s q) z)
    (hs : 1 < s) (hK : 1 ≤ K) (ht : 76800*K^2*B ≤ s)
    (hz : ∀ z ∈ D, ‖z‖ ≤ 2) (hρ : 0 < ρ) (he : Metric.closedBall 0 ρ ⊆ D)
    (hv : ∀ i, DifferentiableOn ℂ (fun z => v z i) D)
    (hu : ∀ z ∈ D, acotado (80*K*B/s) (v z)) :
    Borde U (L \ d) (corrige (recorrido Y P Q s q) v) (s-1) ρ (20*B) := by
  let x := recorrido Y P Q s q
  have hb' := zero_le_one.trans hb
  have h₀ : (0:ℂ) ∈ D := he (Metric.mem_closedBall_self hρ.le)
  have hρ' (z : ℂ) (h : ‖z‖ = ρ) : z ∈ D := he (by simp [Metric.mem_closedBall,h])
  have ht' := (umbralHija hs hb hK ht).1
  have hc' (a) (ha : a ∈ fibrasFila U (L \ d)) (z) (h : z ∈ D) :
      ‖corrige x v a z‖ ≤ 2 * ‖x a z‖ :=
    cotaCorreccion ht' (hu z h) (tamanio hc (mem_filter.mp ha).1)
  refine ⟨hρ,by positivity,?_,?_,?_⟩
  · intro a _
    have hd : DifferentiableOn ℂ (fun z => lee (v z) a) D :=
      DifferentiableOn.sum fun i _ => hv i
    have hx : DifferentiableOn ℂ (x a) D :=
      fun z _ => (analiticoRecorrido Y P Q s q a z).differentiableAt.differentiableWithinAt
    exact (hx.mul hd.cexp).mono he
  · intro i hi z h
    have hi' := restriccion U L d hi
    have hg (u) (h : u ∈ D) : ‖corrige x v {i} u‖ ≤ 2*5 := by
      refine (hc' _ hi u h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hl := (mem_filter.mp hi').2 (mem_singleton_self i)
      have ha : {i} ∈ ramaFila U L i := mem_filter.mpr ⟨hi',mem_singleton_self i⟩
      exact (single_le_sum (f:=fun a => ‖x a u‖) (fun _ _ => norm_nonneg _) ha).trans
        ((cotasFisicas hq hb hf hm (hz u h)).2 i hl)
    exact (norm_sub_le _ _).trans ((add_le_add (hg z (hρ' z h)) (hg 0 h₀)).trans (by linarith))
  · intro a ha hcard z h
    have hg (u) (h : u ∈ D) : ‖corrige x v a u‖ ≤ 2*(5*B/s) :=
      (hc' _ ha u h).trans (mul_le_mul_of_nonneg_left
        ((cotasFisicas hq hb hf hm (hz u h)).1 a (restriccion U L d ha) hcard) (by norm_num))
    refine (norm_sub_le _ _).trans ((add_le_add (hg z (hρ' z h)) (hg 0 h₀)).trans ?_)
    rw [show 2*(5*B/s) + 2*(5*B/s) = 20*B/s by ring]
    have hs' : 0 < s-1 := by omega
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.sub_le s 1)

/-- Datos de la hija en la forma requerida por realizaFisica.
La matriz se calcula directamente con las masas del padre. -/
theorem datosHija {ρ : ℝ} {Y : Atomos} {q : Finset ℕ → ℝ}
    (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    (hy : Y ⊆ fibrasFila U L) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ Y with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hj : j ∈ P) (hd : d ∈ ramaFila U L j) (hs : 1 < s)
    (hD : IsOpen D) (hz : ∀ z ∈ D, ‖z‖ ≤ 2) (hK : 1 ≤ K)
    (ht : 76800*K^2*B ≤ s)
    (hρ : 0 < ρ) (he : Metric.closedBall 0 ρ ⊆ D)
    (hn : ∀ z ∈ D, (gramAxial U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1)
      (recorrido Y P Q s q) z).det ≠ 0)
    (hk : ∀ z ∈ D, ∀ i, ∑ k, ‖(gramAxial U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d))
      (s-1) (recorrido Y P Q s q) z)⁻¹ i k‖ ≤ K) :
    let x := recorrido Y P Q s q
    let M := L \ d
    ∃ (v : ℕ → ℂ → ℂ) (y : Finset ℕ → ℂ → ℂ),
      OrigenPlano U M (P ∩ M) (Q ∩ M) (s-1) y ∧
      (∀ i ∈ M, AnalyticAt ℂ (v i) 0) ∧ Calibre U M x y v ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Margen U M y z) ∧ Borde U M y (s-1) ρ (20*B) ∧
      (∀ z ∈ D, Margen U M y z ∧ ∀ i, ‖v i z‖ ≤ 80*K*B/s) := by
  intro x M
  obtain ⟨v,hv,ha,hb'⟩ := equilibrioGram H hc hy hq hm hb hf hj hd hs hD hz hK ht hn hk
  have h₀ : (0:ℂ) ∈ D := he (Metric.mem_closedBall_self hρ.le)
  have hm' : ∀ z, Margen U L x z := (equilibrioPadre H hy hq hm hb hf).2.2.1
  refine ⟨fun i z => v z i,corrige x v,?_,fun i _ => (hv i).analyticAt (hD.mem_nhds h₀),ha,
    ?_,?_,fun z h => ⟨(hb' z h).2.2,(hb' z h).1⟩⟩
  · exact origenReducido (origenHija H hj hd (origenRecorrido Y U L P Q s q) (hb' 0 h₀).2.2)
  · exact (eventually_mem_set.mpr (hD.mem_nhds h₀)).mono (fun z h => (hb' z h).2.2)
  · exact bordeHija (d:=d) hc hq hb hf hm' hs hK ht hz hρ he hv (fun z h => (hb' z h).1)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Basta una inversa aproximada a la izquierda en cada punto. No se
exige que las aproximaciones varíen con continuidad entre puntos. -/
theorem inversaPorResiduo {ι : Type} [Fintype ι] [DecidableEq ι]
    {G N : Matrix ι ι ℂ} (hK : 0 ≤ K)
    (hn : ∀ i, ∑ j, ‖N i j‖ ≤ K/2)
    (hr : ∀ i, ∑ j, ‖(1-N*G) i j‖ ≤ 1/2) :
    G.det ≠ 0 ∧ ∀ i, ∑ j, ‖G⁻¹ i j‖ ≤ K := by
  have he := normaPorFilas N (by positivity : 0 ≤ K/2) hn
  have hf := normaPorFilas (1-N*G) (by norm_num : (0:ℝ) ≤ 1/2) hr
  have hu : IsUnit (1-(1-N*G)) :=
    isUnit_one_sub_of_norm_lt_one (hf.trans_lt (by norm_num))
  rw [sub_sub_cancel] at hu
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [Matrix.det_mul] at hd
  have hg := (mul_ne_zero_iff.mp hd).2
  have h : N + (1-N*G)*G⁻¹ = G⁻¹ := by
    rw [sub_mul,one_mul,mul_assoc,Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hg),
      mul_one,add_sub_cancel]
  have hc : ‖G⁻¹‖ ≤ K := by
    have ha := norm_add_le N ((1-N*G)*G⁻¹)
    rw [h] at ha
    have hb := (norm_mul_le (1-N*G) G⁻¹).trans
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    linarith
  refine ⟨hg,fun i => le_trans ?_ hc⟩
  rw [Matrix.linfty_opNorm_def]
  have hh := Finset.le_sup (f:=fun a => ∑ j, ‖G⁻¹ a j‖₊) (mem_univ i)
  rw [← NNReal.coe_le_coe,NNReal.coe_sum] at hh
  exact hh

end
end ReinasDoble.Equilibrio
