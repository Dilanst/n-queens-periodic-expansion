import ReinasEnlace.Caras

/-! B6. Una continuación finita en las filas. Se conservan las sumas con signo
en cada cara y grado, y se concentra en grado s toda la cola en el punto uno. -/
namespace ReinasEnlace.Disco
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasSaldo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

variable {s a : ℕ} {f : Finset (Fin s) → ℝ}

/-- Repetir una fila ya presente da un monomio homogéneo sin cambiar
el indicador del conjunto. No se introduce una variable independiente. -/
def monomio (U : Finset (Fin s)) (a : ℕ) (x : Fin s → ℂ) :=
  if h : U.Nonempty then (∏ i ∈ U, x i) * x (U.min' h) ^ (a-U.card)
  else 1

theorem regular (U : Finset (Fin s)) (a : ℕ) :
    AnalyticAt ℂ (monomio U a) 0 := by
  have e (i : Fin s) : AnalyticAt ℂ (fun x : Fin s → ℂ => x i) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s => ℂ) i).analyticAt _
  unfold monomio
  by_cases h : U.Nonempty
  · simp only [dif_pos h]
    exact (Finset.analyticAt_prod (f:=fun i (x : Fin s → ℂ) => x i) U fun i _ => e i).fun_mul
      ((e (U.min' h)).pow (a-U.card))
  · simp only [dif_neg h]
    exact analyticAt_const

theorem seleccion (U Y : Finset (Fin s)) (z : ℂ) (h : U.Nonempty) (ha : U.card ≤ a) :
    monomio U a (z • bandera Y) = if U ⊆ Y then z^a else 0 := by
  rw [monomio,dif_pos h]
  split
  · next hsub =>
      have e (i) (hi : i ∈ U) : (z • bandera Y) i = z := by
        simp [bandera,hsub hi]
      rw [prod_congr rfl e,prod_const,e _ (min'_mem U h),← pow_add,Nat.add_sub_of_le ha]
  · next hsub =>
      obtain ⟨i,hi,hy⟩ := Set.not_subset.mp (show ¬ (↑U : Set (Fin s)) ⊆ ↑Y from hsub)
      have ht : i ∉ Y := hy
      rw [prod_eq_zero (show i ∈ U from hi) (by simp [bandera,ht]), zero_mul]

theorem levanta (h : gradoActivo univ f a) (hc : a ≠ 0 → f ∅ = 0) :
    ∃ W : (Fin s → ℂ) → ℂ, AnalyticAt ℂ W 0 ∧
      ∀ Y z, W (z • bandera Y) = (f Y:ℂ) * z^a := by
  obtain ⟨c,hf⟩ := h
  let D := (univ : Finset (Fin s)).powerset.filter (fun U => U.card ≤ a)
  have he : f ∅ = c ∅ := by
    rw [hf _ (subset_univ _),sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro U _ hne
      simp [hne]
  refine ⟨fun x => ∑ U ∈ D, (c U:ℂ) * monomio U a x, ?_, ?_⟩
  · exact Finset.analyticAt_sum (f:=fun U x => (c U:ℂ) * monomio U a x) D fun U _ =>
      AnalyticAt.fun_mul analyticAt_const (regular U a)
  intro Y z
  rw [hf Y (subset_univ _),Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun U hU => ?_
  by_cases hu : U.Nonempty
  · rw [seleccion U Y z hu (mem_filter.mp hU).2]
    by_cases h : U ⊆ Y <;> simp [h]
  · rw [not_nonempty_iff_eq_empty.mp hu]
    by_cases ha : a = 0
    · simp [monomio,ha]
    · simp [← he,hc ha]

theorem completo (f : Finset (Fin s) → ℝ) : gradoActivo univ f s := by
  refine ⟨diferenciaActiva f, fun Y hY => ?_⟩
  have e : (univ : Finset (Fin s)).powerset.filter (fun T => T.card ≤ s) =
      (univ : Finset (Fin s)).powerset := by
    exact filter_true_of_mem fun U _ => by simpa using card_le_univ U
  rw [e,← extiendeActiva hY,invierteActiva]

variable (p : ℕ → Finset (Fin s) → ℝ) (d : ℕ)

def disco (Y : Finset (Fin s)) (z : ℂ) := ∑ j ∈ range d, (p j Y : ℂ) * z^j

theorem comun (hg : ∀ j < d, gradoActivo univ (p j) j)
    (hc : ∀ j < d, j ≠ 0 → p j ∅ = 0) : GermenComun (disco p d) := by
  have hw (j : ℕ) (hj : j ∈ range d) := levanta (hg j (mem_range.mp hj)) (hc j (mem_range.mp hj))
  choose! W hW he using hw
  refine ⟨fun x => ∑ j ∈ range d, W j x, Finset.analyticAt_sum _ hW,fun Y => ?_⟩
  exact Eventually.of_forall fun z => sum_congr rfl fun j hj => (he j hj Y z).symm

theorem diferencia (Y : Finset (Fin s)) : DifferentiableOn ℂ (disco p d Y) (closedBall 0 4) := by
  intro x _
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  exact Finset.analyticAt_sum (f:=fun j (z : ℂ) => (p j Y:ℂ) * z^j) (range d)
    fun j _ => analyticAt_const.mul (analyticAt_id.pow j)

theorem extremo (Y : Finset (Fin s)) : (disco p d Y 1).re = ∑ j ∈ range d, p j Y := by
  simp [disco, Complex.re_sum]

theorem frontera (Y : Finset (Fin s)) (z : ℂ) (hz : ‖z‖ = 4) :
    ‖disco p d Y z‖ ≤ ∑ j ∈ range d, |p j Y| * 4^j := by
  unfold disco
  exact (norm_sum_le _ _).trans_eq (by simp [norm_mul,norm_pow,hz,Complex.norm_real,Real.norm_eq_abs])

end
end ReinasEnlace.Disco

namespace ReinasEnlace.Disco
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasSaldo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

variable {s : ℕ} (p : ℕ → Finset (Fin s) → ℝ) (v : Finset (Fin s) → ℝ)

/-- El único dato por encima del grado s-1 es el pago final de cada cara. -/
def cierra (j : ℕ) (Y : Finset (Fin s)) :=
  if j < s then p j Y else v Y - ∑ k ∈ range s, p k Y

def coste (Y : Finset (Fin s)) :=
  (∑ k ∈ range s, |p k Y| * 4^k) + |v Y - ∑ k ∈ range s, p k Y| * 4^s

theorem punto (Y : Finset (Fin s)) :
    (disco (cierra p v) (s+1) Y 1).re = v Y := by
  have h : (∑ j ∈ range s, cierra p v j Y) = ∑ j ∈ range s, p j Y := by
    refine sum_congr rfl fun j hj => ?_
    simp only [cierra, if_pos (mem_range.mp hj)]
  rw [extremo,sum_range_succ,h]
  simp [cierra]

theorem precio (Y : Finset (Fin s)) (z : ℂ) (hz : ‖z‖ = 4) :
    ‖disco (cierra p v) (s+1) Y z‖ ≤ coste p v Y := by
  refine (frontera _ _ _ z hz).trans_eq ?_
  rw [sum_range_succ,coste]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) ?_
  · simp only [cierra,if_pos (mem_range.mp hj)]
  · simp [cierra]

theorem extiende (hg : ∀ j < s, gradoActivo univ (p j) j)
    (hc : ∀ j < s, j ≠ 0 → p j ∅ = 0)
    (he : v ∅ = ∑ k ∈ range s, p k ∅) :
    GermenComun (disco (cierra p v) (s+1)) := by
  apply comun
  · intro j hj
    by_cases h : j < s
    · rw [show cierra p v j = p j by funext Y; simp [cierra,h]]
      exact hg j h
    · obtain rfl : j = s := by omega
      exact completo _
  · intro j _ hj
    unfold cierra
    split
    · next h => exact hc j h hj
    · exact sub_eq_zero.mpr he

/-- Para una fuente en el disco de radio cinco se paga a lo sumo 5B,
independientemente del número de filas. Se usa la cola sólo en z=1. -/
theorem cinco {f : ℂ → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 5))
    (hb : ∀ z : ℂ, ‖z‖ = 5 → ‖f z‖ ≤ B) (hB : 0 ≤ B) (s : ℕ) :
    (∑ k ∈ range s, |(jet f k).re| * 4^k) +
      |(f 1).re - ∑ k ∈ range s, (jet f k).re| * 4^s ≤ 5 * B := by
  have hu (k : ℕ) :
      |(jet f k).re| * 4^k ≤ B*(4/5:ℝ)^k := by
    refine (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (cauchyDeJet (by norm_num : (0:ℝ)<5) hf hb k)) (by positivity : (0:ℝ) ≤ 4^k)).trans_eq ?_
    rw [div_pow]
    ring
  have hrest := (Complex.abs_re_le_norm _).trans
    (Rayo.resto (by norm_num : (1:ℝ)<5) hf hb s)
  rw [Complex.sub_re,Complex.re_sum] at hrest
  refine (add_le_add (sum_le_sum fun k _ => hu k)
    (mul_le_mul_of_nonneg_right hrest (by positivity : (0:ℝ) ≤ 4^s))).trans ?_
  rw [← mul_sum,geom_sum_eq (by norm_num : (4/5:ℝ) ≠ 1)]
  rw [show B * (5:ℝ)⁻¹^s / (1-5⁻¹)*4^s = B * (4/5:ℝ)^s * (5/4) by
    rw [div_pow, inv_pow]; ring]
  apply sub_nonneg.mp
  rw [show 5 * B - (B * (((4/5:ℝ)^s-1)/(4/5-1)) + B*(4/5:ℝ)^s*(5/4)) =
       15/4 * B * (4/5:ℝ)^s by ring]
  positivity

/-- La misma construcción cuando sólo se tiene el radio cuatro. -/
theorem cuatro {f : ℂ → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 4))
    (hb : ∀ z : ℂ, ‖z‖ = 4 → ‖f z‖ ≤ B) (s : ℕ) :
    (∑ k ∈ range s, |(jet f k).re| * 4^k) +
      |(f 1).re - ∑ k ∈ range s, (jet f k).re| * 4^s ≤ (s + 4/3:ℝ) * B := by
  have hu (k : ℕ) : |(jet f k).re| * 4^k ≤ B :=
    (le_div_iff₀ (by positivity : (0:ℝ)<4^k)).mp ((Complex.abs_re_le_norm _).trans
      (cauchyDeJet (by norm_num : (0:ℝ)<4) hf hb k))
  have hrest := (Complex.abs_re_le_norm _).trans
    (Rayo.resto (by norm_num : (1:ℝ)<4) hf hb s)
  rw [Complex.sub_re,Complex.re_sum] at hrest
  refine (add_le_add (sum_le_sum fun k _ => hu k)
    (mul_le_mul_of_nonneg_right hrest (by positivity : (0:ℝ) ≤ 4^s))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,inv_pow]
  field_simp
  ring

end
end ReinasEnlace.Disco

namespace ReinasEnlace.Disco
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {s : ℕ} {v : Finset (Fin s) → ℝ} {B : ℝ}

/-- Un único presupuesto sobre polinomios reales de las caras. -/
def Datos (v : Finset (Fin s) → ℝ) (B : ℝ) : Prop :=
  ∃ p : ℕ → Finset (Fin s) → ℝ,
    (∀ j < s, gradoActivo univ (p j) j) ∧ (∀ j < s, j ≠ 0 → p j ∅ = 0) ∧
    v ∅ = ∑ k ∈ range s, p k ∅ ∧ ∀ Y, coste p v Y ≤ B

theorem aplica (h : Datos v B) :
    ∃ F : Finset (Fin s) → ℂ → ℂ,
      (∀ Y, (F Y 1).re = v Y) ∧
      (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
      (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) ∧ GermenComun F := by
  obtain ⟨p,hg,hc,he,hb⟩ := h
  exact ⟨disco (cierra p v) (s+1), punto p v, diferencia _ _,
    fun Y z hz => (precio p v Y z hz).trans (hb Y), extiende p v hg hc he⟩

theorem deRayos {F : Finset (Fin s) → ℂ → ℂ} (hs : 0 < s)
    (hg : ∀ j < s, gradoActivo univ (fun Y => (jet (F Y) j).re) j)
    (hc : ∀ z, F ∅ z = F ∅ 0)
    (h : ∀ Y, coste (fun j X => (jet (F X) j).re) (fun X => (F X 1).re) Y ≤ B) :
    Datos (fun Y => (F Y 1).re) B := by
  have hu (j : ℕ) (hj : j ≠ 0) : jet (F ∅) j = 0 := by
    have ht : F ∅ = (fun _ => F ∅ 0) := funext hc
    rw [ht]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact jetConstante _ k
  refine ⟨_,hg,fun j _ hj => by simp [hu j hj],?_,h⟩
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hs) (fun j _ hj => by simp [hu j hj]),jetCero]
  exact congrArg Complex.re (hc 1)

theorem cincoRayos {F : Finset (Fin s) → ℂ → ℂ} (hs : 0 < s)
    (hg : ∀ j < s, gradoActivo univ (fun Y => (jet (F Y) j).re) j)
    (hc : ∀ z, F ∅ z = F ∅ 0)
    (hf : ∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 5))
    (hb : ∀ Y, ∀ z : ℂ, ‖z‖ = 5 → ‖F Y z‖ ≤ B) (hB : 0 ≤ B) :
    Datos (fun Y => (F Y 1).re) (5*B) :=
  deRayos hs hg hc (fun Y => cinco (hf Y) (hb Y) hB s)

theorem cuatroRayos {F : Finset (Fin s) → ℂ → ℂ} (hs : 0 < s)
    (hg : ∀ j < s, gradoActivo univ (fun Y => (jet (F Y) j).re) j)
    (hc : ∀ z, F ∅ z = F ∅ 0)
    (hf : ∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4))
    (hb : ∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) :
    Datos (fun Y => (F Y 1).re) ((s + 4/3:ℝ)*B) :=
  deRayos hs hg hc (fun Y => cuatro (hf Y) (hb Y) s)

end
end ReinasEnlace.Disco

/-! Elección uniforme de la escala de torres. El exponente se elige antes
de J, del tamaño de la máscara y de la constante de las caras. -/
namespace ReinasEnlace.Radios
open Filter Finset ReinasInserta ReinasFibras.Hoja
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

variable {C σ b θ lam ζ B : ℝ} {s n J : ℕ}

theorem interior {R : ℝ} (hR : 1 < R) (hθ : 0 < θ) :
    ∃ r l : ℝ, 0 < r ∧ r ≤ 1/288 ∧ 2*r ≤ R ∧ 0 < l ∧ l ≤ 1 ∧ l ≤ θ ∧
      Real.log R = l * (Real.log R - Real.log r) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (288:ℝ) hR
  obtain ⟨m,hm⟩ := exists_nat_gt (1/θ)
  let j := k+m
  have hu : (288:ℝ) < R^j := hk.trans_le (pow_le_pow_right₀ hR.le (Nat.le_add_right k m))
  have hj : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast (Nat.le_add_left m k)
  have hp : 0 < R^j := by linarith
  have hq : 0 < (j:ℝ)+1 := by positivity
  have hr : (R^j)⁻¹ ≤ 1/288 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hu.le
  refine ⟨(R^j)⁻¹, 1/((j:ℝ)+1), by positivity,hr, by linarith only [hR,hr],
    by positivity,div_le_one_of_le₀ (by simp) hq.le,?_,?_⟩
  · rw [div_le_iff₀ hq,mul_comm,← div_le_iff₀ hθ]
    linarith only [hm,hj]
  · rw [Real.log_inv,Real.log_pow]
    field_simp
    <;> ring

/-- La brecha axial fija los radios. Una reserva dependiente de la
constante de integración no cambia esos radios ni el exponente. -/
theorem construye (hC : 1 ≤ C) (hσ : σ < 1) (hb : 0 < b) (hθ : 0 < θ) (W : ℝ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ θ ∧ ∀ rsv : ℝ, ∃ (a : Escala l) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ C ≤ a.C ∧ σ ≤ a.ρ ∧ W+2 ≤ a.W ∧
      a.c ≤ b ∧ rsv ≤ a.reserva := by
  let q := max σ 0
  have hq : 0 ≤ q := le_max_right _ _
  have ht : q < 1 := max_lt hσ zero_lt_one
  let R := 1 + (1-q)/8
  have hR : 1 < R := by unfold R; linarith
  obtain ⟨r,l,hr,hr',hrR,hl,hl',hlθ,he⟩ := interior hR hθ
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2:ℝ) hR
  refine ⟨l,hl,hlθ,fun x => ?_⟩
  have hq' : (1+(1-q)/2)*q < 1 := by nlinarith only [ht,sq_nonneg (1-q)]
  let a : Escala l := ⟨b,1,r,R,1+(1-q)/4,1+3*(1-q)/8,1+(1-q)/2,q,C,W+2,0,x,
    hb,le_rfl,hr,hr',hrR,by unfold R; linarith,by linarith,by linarith,hq,hq',
    hl,hl',he,le_rfl⟩
  exact ⟨a,d,zero_le_one.trans hC, hd.le,le_rfl,le_max_left _ _,le_rfl,le_rfl,le_rfl⟩

theorem presupuesto (a : Escala lam) (hζ : 0 ≤ ζ) (hB : 0 ≤ B)
    (hs : s ≤ n) (hn : 0 < n) (ha : ζ + 1 + 24*B ≤ a.reserva) :
    ζ*(s:ℝ)/4+1+24*(B*(n:ℝ)^2) ≤ caja (comun a J)*(n:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := one_le_pow₀ h1 (n:=2)
  have h3 : (s:ℝ) ≤ (n:ℝ)^2 := (Nat.cast_le.mpr hs).trans (by nlinarith only [h1])
  have h4 : ζ + 1 + 24*B ≤ tope a J := ha.trans (le_max_left _ _)
  have h5 : ζ + 1 + 24*B ≤ comun a J := by unfold comun; linarith
  have hu : ζ + 1 + 24*B ≤ caja (comun a J) := by
    have hc : 0 ≤ comun a J := by linarith
    unfold caja
    exact h5.trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  linarith only [h2,mul_le_mul_of_nonneg_left h3 hζ,show 0 ≤ ζ*(n:ℝ)^2 by positivity]

theorem reduce {Z δ : ℝ} (hn : 0 < n) (hl : lam ≤ θ) (hB : 0 ≤ B)
    (h : Encierra Z δ (B*pesoOrden n J θ)) : Encierra Z δ (B*pesoOrden n J lam) := by
  obtain ⟨hZ,he⟩ := encierraIff.mp h
  refine encierraIff.mpr ⟨hZ, he.trans (mul_le_mul_of_nonneg_left ?_ hB)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
    (neg_le_neg (mul_le_mul_of_nonneg_right hl (by positivity)))

end
end ReinasEnlace.Radios

namespace ReinasEnlace.Llegada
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





/-- Un único pago real en todas las caras. Los tamaños cero, uno y dos
se contrastan sólo con la lectura ya calculada. -/
def Control (A : Finset (Fin s × Fin s))
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (M : Fin s → Fin s → ℝ) (η ε : ℝ) (v : Finset (Fin s) → ℝ) : Prop :=
  (∀ Y : Finset (Fin s), Y.card ≤ 2 → |v Y - ReinasTriple.Hoja.lectura A D M Y| ≤ ε) ∧
  (∀ Y : Finset (Fin s), 3 ≤ Y.card → (Y.card:ℝ) ≤ η*(s:ℝ) →
    Encierra (activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y)) (v Y) ε)

def Mascara (C σ θ η B : ℝ) (J : ℕ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    ∃ pago : Finset (Fin (n-t)) → ℝ,
      V = ReinasEmpareja.Llegada.origen u v M + pago univ ∧
      Disco.Datos pago (B*(n:ℝ)^2) ∧
      Control (Precios.mascara π t z R G) (Precios.original R G) M η
        (B*pesoOrden n J θ) pago

/-- No se postulan auxiliares de la continuación, radios de torres,
testigos de árboles ni un coste absoluto de Möbius. -/
def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ η : ℝ,
      0 < θ ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Mascara C σ θ η B J π (parada b n) z (P J m b ρ π (parada b n) z)

theorem cero (A : Finset (Fin s × Fin s))
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (M : Fin s → Fin s → ℝ) {Y : Finset (Fin s)} (h : Y.card ≤ 1) :
    ReinasTriple.Hoja.lectura A D M Y = 0 := by
  unfold ReinasTriple.Hoja.lectura
  apply div_eq_zero_iff.mpr
  exact Or.inl (sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
    if_pos (card_le_one.mp h i hi j hj))

theorem transferencia (h : Pendiente) : ReinasFisica.Hoja.B6 := by
  intro C σ K B hC hσ _ hB
  obtain ⟨t,B₁,d₁,ht,hB₁,hd₁,hf⟩ := Junta.gamma hC hσ
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hf
  obtain ⟨L,hL,hL₁,hr₁,hL₄,hr₄⟩ : ∃ L : ℝ, B ≤ L ∧ d₁ ≤ L ∧ ReinasTerna.Borrado.radio d₁ ≤ L ∧
      4 ≤ L ∧ ReinasTerna.Borrado.radio 4 ≤ L :=
    ⟨B + d₁ + |ReinasTerna.Borrado.radio d₁| + 4 + |ReinasTerna.Borrado.radio 4|, by
      have hD := abs_nonneg (ReinasTerna.Borrado.radio d₁)
      have hQ := abs_nonneg (ReinasTerna.Borrado.radio 4)
      have hu := le_abs_self (ReinasTerna.Borrado.radio d₁)
      have hv := le_abs_self (ReinasTerna.Borrado.radio 4)
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hB,hd₁,hD,hQ,hu,hv]⟩
  have hpos := hB.trans_le hL

  obtain ⟨u,hu,ha⟩ := h C σ hC hσ
  let ζ := min t (1/(2*L))
  have hζ : 0 < ζ := lt_min ht (by positivity : 0 < 1/(2*L))
  have hz₁ : 2*L*ζ ≤ 1 := (le_div_iff₀' (by positivity : 0 < 2*L)).mp (min_le_right _ _)
  refine ⟨L,ζ,B₁,d₁,u,hL,hζ,hB₁.le,hd₁,hL₁,hr₁,hL₄,hr₄,hz₁,hu,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨θ,η,hθ,hη,hη',hi⟩ := ha α hα hα' b hb hb'
  obtain ⟨l,hl,hlθ,hesc⟩ := Radios.construye hC hσ hb hθ B₁
  refine ⟨0,l/2,η,9/8,half_pos hl,hη,hη',by norm_num,by norm_num,?_⟩
  intro J hJ
  obtain ⟨r,hr,hj⟩ := hi J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hcut
  obtain ⟨m₀,hm⟩ := hj ρ hρ hρ' hcut
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨H,hH,hn⟩ := hm m hm'
  obtain ⟨a,d,hc,hd,hCa,hσa,hW,hb₀,hres⟩ := hesc (ζ+1+24*H)
  let a' := Caras.mitad a
  refine ⟨a',d,hc,hd,?_⟩
  have he₁ := ReinasTriple.Activas.fisica a' d C σ ζ B₁ d₁ hc hd hd₁ hW hCa hσa hσ
  have he₂ := ReinasTriple.Activas.pareja a' d C σ ζ B₁ d₁ hc hd hd₁ hW hCa hσa hσ hC
  have he₃ := Caras.fisica a' d C σ ζ B₁ d₁ hc hd hd₁ hW hCa hσa hσ
  filter_upwards [hn, (ReinasTransferencias.Llegada.tamano hb hb').eventually
    (eventually_ge_atTop s₀), he₁,he₂,he₃,Caras.absorbe a H] with n hn' hs hem hpar hmas hab
  intro hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  obtain ⟨pago,hV,hdatos,hbaja,halta⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  have hp := (hs₀ _ hs _ _ _ _ ζ (min_le_left _ _) he).1
  obtain ⟨F,huno,ha',hf',hg⟩ := Disco.aplica hdatos
  have hpre := Radios.presupuesto (J:=J) a' hζ.le hH (Nat.sub_le n (parada b n)) hnpos hres
  refine ⟨hp,F,H*(n:ℝ)^2,?_,by norm_num,by positivity,hpre,ha',hf',hg,?_⟩
  · rw [huno]; exact hV
  intro Y hy
  rw [huno]
  have ht : a.c * (n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) := by
    have hu : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
      (mul_le_of_le_one_left (by positivity) hb'.le)
    change a.c * (n:ℝ) ≤ ((n-(n-⌈b*(n:ℝ)⌉₊):ℕ):ℝ)
    rw [Nat.sub_sub_self hu]
    exact (mul_le_mul_of_nonneg_right hb₀ (Nat.cast_nonneg n)).trans (Nat.le_ceil _)

  have htasa : H*pesoOrden n J θ ≤ pesoOrden n J (l/2) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hH) (hab J)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos : (1:ℝ) ≤ n)
      (neg_le_neg (mul_le_mul_of_nonneg_right hlθ (by positivity)))
  by_cases h₁ : Y.card ≤ 1
  · refine hem (Precios.original R' G) Y (pago Y) 0 J he (Nat.sub_le _ _) ht hp
      (ReinasTriple.Activas.simple h₁) ?_
    have hδ := (hbaja Y (by omega)).trans htasa
    rw [cero _ _ _ h₁,sub_zero] at hδ
    exact hδ
  by_cases h₂ : Y.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h₂
    refine hpar R' G i j (pago {i,j}) 0 J he (Nat.sub_le _ _) ht hp hRG.2.1 hij ?_
    have hδ := (hbaja {i,j} (card_pair hij).le).trans htasa
    rw [ReinasTriple.Hoja.lee he R' G hij] at hδ
    exact hδ
  obtain ⟨hzp,he'⟩ := encierraIff.mp (halta Y (by omega) hy)
  exact hmas (Precios.original R' G) Y (pago Y) 0 J he (Nat.sub_le _ _) ht hp
    (encierraIff.mpr ⟨hzp,he'.trans htasa⟩)

end
end ReinasEnlace.Llegada
