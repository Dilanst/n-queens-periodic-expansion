import ReinasExistencia.EnunciadosDiagonal

namespace ReinasExistencia
open ReinasAnaliticas Finset

theorem sumarError {r : ℕ} {f g : ℕ → ℝ} (hf : ErrorO r f) (hg : ErrorO r g) :
    ErrorO r (fun n => f n + g n) := by
  obtain ⟨C,N,hC,hf'⟩ := hf
  obtain ⟨D,L,hD,hg'⟩ := hg
  refine ⟨C+D, max N L, add_nonneg hC hD, ?_⟩
  intro n hn hp
  rw [add_div]
  exact (abs_add_le _ _).trans
    (add_le_add (hf' n (le_trans (le_max_left _ _) hn) hp)
                (hg' n (le_trans (le_max_right _ _) hn) hp))

theorem finitosErrores {r : ℕ} (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ s, ErrorO r (f i)) :
    ErrorO r (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact sumarError (hf i (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem desplazar {f : ℕ → ℝ} {r : ℕ} (hf : ErrorO r f) (i : ℕ) :
    ErrorO (r+i) (fun n => f n / (n:ℝ)^i) := by
  obtain ⟨C,N,hC,hf'⟩ := hf
  refine ⟨C,N,hC,?_⟩
  intro n hn hp
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^i), pow_add, ← div_div]
  exact div_le_div_of_nonneg_right (hf' n hn hp) (by positivity)

private theorem periodoMultiplo {f : ℕ → ℝ} {p : ℕ} (h : Periodo f p) (t : ℕ) :
    Periodo f (t*p) := by
  intro n
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

theorem sumaCiclica (s : Finset ℕ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ i ∈ s, Ciclica (a i)) :
    Ciclica (fun n => ∑ i ∈ s, a i n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by intro n; simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,h⟩ := ha i (mem_insert_self _ _)
    obtain ⟨q,hq,h'⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    refine ⟨q*p,Nat.mul_pos hq hp,?_⟩
    intro n
    have ht := periodoMultiplo h' p n
    rw [Nat.mul_comm p q] at ht
    simp only [sum_insert hi, periodoMultiplo h q n, ht]

/-- Aumentar el orden en una unidad añade exactamente una diagonal del triángulo,
incluido su último vértice. La igualdad también vale en cero por la convención
de división de Lean. Las estimaciones solo usan tamaños positivos. -/
theorem identidadDiagonal : IdentidadDiagonal := by
  intro A k n
  induction k with
  | zero => simp [Triangulo, parcial]
  | succ k ih =>
    have inc (i : ℕ) (hi : i ∈ range k) :
        sumaMalla (A (i+1)) (k+1-1-i) n / (n:ℝ)^(i+1) =
        sumaMalla (A (i+1)) (k-1-i) n / (n:ℝ)^(i+1) +
        A (i+1) (k-i) n / (n:ℝ)^(k+1) := by
      have hh := mem_range.mp hi
      rw [show k+1-1-i = k-1-i+1 by omega]
      unfold sumaMalla
      rw [sum_range_succ, add_div, div_div, ← pow_add,
        show k-1-i+1 = k-i by omega, show k-i+(i+1) = k+1 by omega]
    change Triangulo A (k+1) n = ∑ i ∈ range (k+1), Diagonal A (i+1) n / (n:ℝ)^(i+1)
    rw [sum_range_succ, ← show Triangulo A k n = ∑ i ∈ range k,
      Diagonal A (i+1) n / (n:ℝ)^(i+1) from ih]
    unfold Triangulo
    rw [sum_range_succ, sum_congr rfl inc, sum_add_distrib]
    unfold Diagonal
    rw [sum_range_succ, add_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    simp [sumaMalla, add_assoc]

theorem teoremaDiagonal : TeoremaDiagonal := by
  intro R u A ht hm
  constructor
  · intro j hj
    unfold Diagonal
    apply sumaCiclica (range j) (fun i => A (i+1) (j-1-i))
    exact fun i _ => (hm (i+1) (by omega) (j-1-i)).1 _ le_rfl
  · intro k hk
    let f := fun i n => (u (i+1) n - sumaMalla (A (i+1)) (k-1-i) n) / (n:ℝ)^(i+1)
    have he : ∀ i ∈ range k, ErrorO (k+1) (f i) := by
      intro i hi
      have h := mem_range.mp hi
      have hd := desplazar (hm (i+1) (by omega) (k-1-i)).2 (i+1)
      rw [show k-1-i+1+(i+1) = k+1 by omega] at hd
      exact hd
    change ErrorO (k+1) (fun n => R n - parcial (Diagonal A) k n)
    have e := sumarError (ht k hk) (finitosErrores (range k) f he)
    have eq : (fun n => R n - parcial (Diagonal A) k n) =
        (fun n => (R n - parcial u k n) + ∑ i ∈ range k, f i n) := by
      funext n
      rw [← identidadDiagonal A k n]
      simp only [f, sub_div, sum_sub_distrib, parcial, Triangulo]
      ring
    rw [eq]
    exact e

theorem primeras : Primeras := by
  intro A t h0 h1 n
  norm_num [Diagonal, Finset.sum_range_succ, h0 1 (by decide), h0 2 (by decide),
    h0 3 (by decide), h1 1 (by decide), h1 2 (by decide)]

end ReinasExistencia
