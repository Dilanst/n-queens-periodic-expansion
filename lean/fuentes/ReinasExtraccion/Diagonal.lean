import ReinasExtraccion.Listas
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000


/-- Cambio de orden dentro del triángulo de Cauchy. -/
theorem gira (k : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k-i+1), F i j) =
    ∑ j ∈ range (k+1), ∑ i ∈ range (k-j+1), F i j := by
  have hh (i) (hi : i ∈ range (k+1)) :
      range (k-i+1) = (range (k+1)).filter fun j => i+j ≤ k := by
    have := mem_range.mp hi
    ext; simp only [mem_range,mem_filter]; omega
  calc
    _ = ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), if i+j ≤ k then F i j else 0 := by
      exact sum_congr rfl fun i hi => by rw [hh i hi,sum_filter]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j hj => by
        rw [hh j hj,sum_filter]
        exact sum_congr rfl fun i _ => by rw [add_comm i j]

theorem adjunta (x z : ℂ) (t : List ℕ) (h k : ℕ) :
    serieIns (z*x) (t ++ [h]) k =
      ∑ j ∈ range (k+1), (coefIns h j:ℂ)*z*serieIns x t (k-j) := by
  induction t generalizing k with
  | nil =>
    simp only [List.nil_append,serieIns,Complex.real_smul]
    rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k)),
      sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
    · simp; ring
    · intro j hj hne
      have := mem_range.mp hj
      rw [if_neg (by omega),mul_zero]
    · intro j hj hne
      have := mem_range.mp hj
      rw [if_neg (by omega),mul_zero]
  | cons a t ih =>
    simp only [List.cons_append,serieIns,Complex.real_smul]
    simp_rw [ih,mul_sum]
    rw [gira k (fun i j => (coefIns a i:ℂ) * ((coefIns h j:ℂ)*z*serieIns x t (k-i-j)))]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [Nat.sub_right_comm k i j]
    ring

def evaluaG (g : ℕ) (e : Termino) := serieIns e.2 e.1 g

theorem leeSuma {ι : Type} (s : Finset ι) (F : ι → Termino → ℂ) (t : List Termino) :
    lee (fun e => ∑ i ∈ s, F i e) t = ∑ i ∈ s, lee (F i) t := by
  simp only [← leeRango]
  exact sum_comm

def brutaG (b : ℕ → ℕ → ℂ) (k g : ℕ) :=
  ∑ h ∈ range (k+1), (coefIns h g:ℂ)*b k h

theorem adjuntaLetra (z : ℂ) (e : Termino) (b : ℕ → ℕ → ℂ) (k g : ℕ) :
    lee (fun e' => evaluaG g (junta z e e')) (letra b k) =
    ∑ j ∈ range (g+1), (z*brutaG b k j)*evaluaG (g-j) e := by
  rw [letra,leeBloque]
  simp only [lee,List.map_singleton,List.sum_singleton,evaluaG,junta]
  unfold brutaG
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm (s:=range (g+1)) (t:=range (k+1))]
  apply sum_congr rfl
  intro h _
  rw [show z * e.2 * b k h = (z*b k h)*e.2 by ring, adjunta]
  exact sum_congr rfl fun j _ => by ring

theorem productoG (z : ℂ) (t : List Termino) (b : ℕ → ℕ → ℂ) (k g : ℕ) :
    lee (evaluaG g) (tensor z t (letra b k)) =
    ∑ j ∈ range (g+1), (z*brutaG b k j)*lee (evaluaG (g-j)) t := by
  rw [leeTensor]
  simp_rw [adjuntaLetra]
  rw [leeSuma (range (g+1)) (fun j e => (z*brutaG b k j)*evaluaG (g-j) e)]
  exact sum_congr rfl fun j _ => leeFactor _ _ _

theorem leeG (g : ℕ) (t : List Termino) :
    tablaIns (cargaPal t) g = lee (evaluaG g) t := leeRango (evaluaG g) t

theorem leeLetraG (b : ℕ → ℕ → ℂ) (k g : ℕ) :
    lee (evaluaG g) (letra b k) = brutaG b k g := by
  rw [letra,leeBloque]
  unfold brutaG
  refine sum_congr rfl fun h _ => ?_
  simp only [lee,List.map_singleton,List.sum_singleton,evaluaG,serieIns,Complex.real_smul]
  rw [sum_eq_single_of_mem g (mem_range.mpr (Nat.lt_succ_self g))]
  · simp
  intro j hj hne
  have := mem_range.mp hj
  rw [if_neg (by omega),mul_zero]

/-- La identidad que se tiene que probar en el catálogo sólo usa los
    coeficientes sin logaritmo y la fila de grados anteriores en z. -/
def Recurre (b R : Serie2) (N G : ℕ) : Prop :=
  ∀ a < N, ∀ g ≤ G, R a g = brutaG b (a+1) g +
    ∑ i ∈ range a, ∑ j ∈ range (g+1), (razon a i * brutaG b (a-i) j) * R i (g-j)

theorem diagonalUnica {b R : Serie2} {N G : ℕ} (h : Recurre b R N G)
    (a : ℕ) (ha : a < N) (g : ℕ) (hg : g ≤ G) :
    tablaIns (cargaPal (palabrasLog b a)) g = R a g := by
  induction a using Nat.strong_induction_on generalizing g with
  | h a ih =>
    rw [leeG,palabrasLog,leeConcat,leeLetraG,leeBloque,h a ha g hg]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hia := mem_range.mp hi
    rw [dif_pos hia,productoG]
    refine sum_congr rfl fun j _ => ?_
    rw [← leeG,ih i hia (by omega) (g-j) (by omega)]


end
end ReinasExtraccion
