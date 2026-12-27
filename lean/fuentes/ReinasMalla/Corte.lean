import ReinasMalla.Sustituye
import ReinasPuente.Diagramas
import Mathlib.Analysis.Calculus.Taylor

/-! # De la clase a los cortes: base de la inducción y sucesiones acotadas. Demostrado. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasExistencia ReinasPuente ReinasNewton
noncomputable section
open scoped Classical

/-! ## Regiones sin etiquetas: la condición acaba siendo periódica en n -/

theorem afinVacia (c : Empty → ℤ) (a b : ℤ) (n : ℕ) (x : Empty → ℤ) : afin c a b n x = a*n+b := by
  simp [afin]

theorem atomoVacio (A : Atomo Empty) : ∃ (χ : ℕ → Prop) (M N : ℕ), 0 < M ∧ (∀ n, χ (n+M) ↔ χ n) ∧
    ∀ n ≥ N, ∀ x, A.vale n x ↔ χ n := by
  cases A with
  | positivo c a b =>
    simp only [Atomo.vale,afinVacia]
    rcases lt_trichotomy a 0 with h | h | h
    · refine ⟨fun _ => False,1,b.natAbs+1,one_pos,fun _ => Iff.rfl,fun n hn x => ?_⟩
      have h1 : a*n ≤ -1*n := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      constructor
      · intro h2; omega
      · exact False.elim
    · exact ⟨fun _ => 0 ≤ b,1,0,one_pos,fun _ => Iff.rfl,fun n _ x => by simp [h]⟩
    · refine ⟨fun _ => True,1,b.natAbs,one_pos,fun _ => Iff.rfl,fun n hn x => ?_⟩
      have h1 : 1*(n:ℤ) ≤ a*n := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      constructor
      · exact fun _ => trivial
      · intro _; omega
  | divide m c a b =>
    refine ⟨fun n => ((m:ℤ)+1) ∣ a*n+b,m+1,0,Nat.succ_pos _,fun n => ?_,fun n _ x => by
      simp only [Atomo.vale,afinVacia]⟩
    have e : a*((n+(m+1):ℕ):ℤ)+b = (a*n+b) + ((m:ℤ)+1)*a := by push_cast; ring
    dsimp only
    rw [e]
    exact dvd_add_left (dvd_mul_right _ _)

theorem periodoMultiplo {χ : ℕ → Prop} {M : ℕ} (h : ∀ n, χ (n+M) ↔ χ n) (k n : ℕ) : χ (n+k*M) ↔ χ n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]

theorem regionVacia (R : List (Atomo Empty)) : ∃ (χ : ℕ → Prop) (M N : ℕ), 0 < M ∧ (∀ n, χ (n+M) ↔ χ n) ∧
    ∀ n ≥ N, ∀ x, (∀ a ∈ R, a.vale n x) ↔ χ n := by
  induction R with
  | nil => exact ⟨fun _ => True,1,0,one_pos,fun _ => Iff.rfl,fun n _ x => by simp⟩
  | cons A R ih =>
    obtain ⟨χ,M,N,hM,h1,h2⟩ := atomoVacio A
    obtain ⟨ψ,P,Q,hP,h3,h4⟩ := ih
    refine ⟨fun n => χ n ∧ ψ n,P*M,max N Q,Nat.mul_pos hP hM,fun n => ?_,fun n hn x => ?_⟩
    · have a := periodoMultiplo h1 P n
      have b := periodoMultiplo h3 M n
      rw [Nat.mul_comm M P] at b
      exact and_congr a b
    · rw [List.forall_mem_cons,h2 n (le_of_max_le_left hn) x,h4 n (le_of_max_le_right hn) x]

/-! ## Taylor en h = 0 -/

theorem taylorCero {r : ℕ} {g : ℝ → ℝ} (h : ContDiff ℝ ((r+1:ℕ):ℕ∞) g) : ∃ (c : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, |g t - ∑ k ∈ range (r+1), c k * t^k| ≤ C*t^(r+1) := by
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (f := g) (a := 0) (b := 1) (n := r) zero_le_one
    (by exact_mod_cast h.contDiffOn)
  refine ⟨fun k => ((k.factorial:ℝ))⁻¹ * iteratedDerivWithin k g (Set.Icc 0 1) 0,max C 0,le_max_right _ _,
    fun t ht => ?_⟩
  have h1 := hC t ht
  rw [taylor_within_apply,sub_zero,Real.norm_eq_abs] at h1
  have e : ∑ k ∈ range (r+1), ((k.factorial:ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc 0 1) 0) * t^k =
      ∑ k ∈ range (r+1), ((k.factorial:ℝ)⁻¹ * t^k) • iteratedDerivWithin k g (Set.Icc 0 1) 0 :=
    sum_congr rfl fun k _ => by rw [smul_eq_mul]; ring
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 _))

theorem corteCero (p : ℕ) {u : ℕ → ℝ} (h : ErrorO (p+1) u) : ∃ a, Corte u a p :=
  ⟨fun _ _ => 0,fun _ _ => ⟨1,one_pos,fun _ => rfl⟩,by simpa [sumaMalla] using h⟩

theorem corteSuma {p : ℕ} {u v : ℕ → ℝ} (hu : ∃ a, Corte u a p) (hv : ∃ a, Corte v a p) :
    ∃ a, Corte (fun n => u n + v n) a p := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨fun i n => a i n + b i n,fun i hi => juntaCiclica (ha.1 i hi) (hb.1 i hi),?_⟩
  convert sumarError ha.2 hb.2 using 1
  funext n
  simp only [sumaMalla,add_div,sum_add_distrib]
  ring

/-- La única asignación de cero etiquetas. -/
def nada : Empty → ℤ := fun v => v.elim

theorem cajaNada (K n : ℕ) : EnCaja K n nada := fun v => v.elim

theorem errorChico {p : ℕ} {u : ℕ → ℝ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n ≥ N, 0 < n → |u n| ≤ C*(1/(n:ℝ))^(p+1)) : ErrorO (p+1) u :=
  ⟨C,N,hC,fun n hn hp => by simpa [one_div,inv_pow,div_eq_mul_inv] using h n hn hp⟩

theorem cortePieza {p : ℕ} (π : Pieza Empty) (h : π.Lisa (p+1)) : ∃ a, Corte (fun n => π.valor n nada) a p := by
  obtain ⟨χ,M,N,hM,hχ,hR⟩ := regionVacia π.region
  by_cases hg : p < π.grado
  · obtain ⟨C,hC,hb⟩ := cotaPieza 0 h
    refine corteCero p (errorChico (N := 0) hC fun n _ hp => (hb n hp nada (cajaNada 0 n)).1.trans ?_)
    obtain ⟨h0,h1⟩ := uno_sobre hp
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 hg) hC
  obtain ⟨r,hr⟩ : ∃ r, π.grado + r = p := ⟨p-π.grado,by omega⟩
  have e : p+1-π.grado = r+1 := by omega
  let g : ℝ → ℝ := fun t => π.peso (t,fun v => v.elim)
  have hgs : ContDiff ℝ ((r+1:ℕ):ℕ∞) g := by
    unfold Pieza.Lisa at h
    rw [e] at h
    exact h.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨c,C,hC,ht⟩ := taylorCero hgs
  refine ⟨fun k n => if χ n then (if π.grado ≤ k then c (k-π.grado) else 0) else 0,fun i _ => ⟨M,hM,fun n => by
    simp only [hχ n]⟩,errorChico (N := N) hC fun n hn hp => ?_⟩
  obtain ⟨h0,h1⟩ := uno_sobre hp
  have hs : sumaMalla (fun k n => if χ n then (if π.grado ≤ k then c (k-π.grado) else 0) else 0) p n =
      if χ n then (1/(n:ℝ))^π.grado * ∑ k ∈ range (r+1), c k * (1/(n:ℝ))^k else 0 := by
    simp only [sumaMalla]
    by_cases hx : χ n
    · simp only [if_pos hx]
      rw [show p+1 = π.grado+(r+1) by omega,sum_range_add,mul_sum]
      rw [sum_eq_zero fun k hk => by rw [if_neg (by have := mem_range.mp hk; omega),zero_div],zero_add]
      refine sum_congr rfl fun k _ => ?_
      rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add,one_div,inv_pow,inv_pow]
      field_simp
    · simp [hx]
  have hv : π.valor n nada = if χ n then (1/(n:ℝ))^π.grado * g (1/(n:ℝ)) else 0 := by
    unfold Pieza.valor
    simp only [hR n hn nada]
    split_ifs
    · refine congrArg _ (congrArg π.peso (Prod.ext rfl ?_))
      funext v; exact v.elim
    · rfl
  dsimp only
  rw [hs,hv]
  split_ifs
  · rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg h0 _),show p+1 = π.grado+(r+1) by omega,pow_add]
    calc _ ≤ (1/(n:ℝ))^π.grado * (C*(1/(n:ℝ))^(r+1)) :=
          mul_le_mul_of_nonneg_left (ht _ ⟨h0,h1⟩) (pow_nonneg h0 _)
      _ = _ := by ring
  · simpa using mul_nonneg hC (pow_nonneg h0 _)

theorem corteLista {p : ℕ} (L : List (Pieza Empty)) (h : ∀ π ∈ L, π.Lisa (p+1)) :
    ∃ a, Corte (fun n => (L.map fun π => π.valor n nada).sum) a p := by
  induction L with
  | nil => exact corteCero p ⟨0,0,le_rfl,fun n _ _ => by simp⟩
  | cons π L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact corteSuma (cortePieza π (h π List.mem_cons_self)) (ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ))

/-- Base de la inducción: sin etiquetas, nivel p+1 da el corte de precisión p. -/
theorem corteNivel {p : ℕ} {u : ℕ → ℝ} (h : MansaS (p+1) fun n (_ : Empty → ℤ) => u n) :
    ∃ a, Corte u a p := by
  obtain ⟨L,C,N,hL,hC,hf⟩ := h 0
  obtain ⟨a,ha⟩ := corteSuma (corteLista L hL) (corteCero p (u := fun n =>
    u n - (L.map fun π => π.valor n nada).sum) ⟨C,N,hC,fun n hn hp => hf n hn hp nada (cajaNada 0 n)⟩)
  exact ⟨a,by simpa using ha⟩

/-- Una cota O(1) borra los grados que sobran: no hace falta conocer la dimensión de la red. -/
theorem corteDeMansa : LeyCorte := by
  rintro u ⟨E,h⟩ ⟨C,N,hC,hu⟩ p
  obtain ⟨a,ha⟩ := corteNivel (p := E+p) (h (E+p+1))
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · exact ⟨a,by simpa using ha⟩
  have hz : ∃ b, Corte (fun n => u n/(n:ℝ)^E) b (E-1) ∧ ∀ i, b i = fun _ => 0 := by
    refine ⟨fun _ _ => 0,⟨fun _ _ => ⟨1,one_pos,fun _ => rfl⟩,C,N,hC,fun n hn hp => ?_⟩,fun _ => rfl⟩
    rw [Nat.sub_add_cancel hE]
    simp only [sumaMalla,zero_div,sum_const_zero,sub_zero,abs_div,abs_pow,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hu n hn hp) (by positivity)
  obtain ⟨b,hb,hb0⟩ := hz
  have h0 (i : ℕ) (hi : i < E) : a i = fun _ => 0 :=
    (unicidadCorte ha hb i (by omega) (by omega)).trans (hb0 i)
  obtain ⟨D,M,hD,hM⟩ := ha.2
  refine ⟨fun k => a (E+k),fun i hi => ha.1 _ (by omega),D,M,hD,fun n hn hp => ?_⟩
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  have h1 := hM n hn hp
  have e : u n - sumaMalla (fun k => a (E+k)) p n = (n:ℝ)^E * (u n/(n:ℝ)^E - sumaMalla a (E+p) n) := by
    have : sumaMalla a (E+p) n = sumaMalla (fun k => a (E+k)) p n / (n:ℝ)^E := by
      unfold sumaMalla
      rw [show E+p+1 = E+(p+1) by omega,sum_range_add,sum_eq_zero fun k hk => by
        rw [h0 k (mem_range.mp hk),zero_div],zero_add,sum_div]
      exact sum_congr rfl fun k _ => by rw [pow_add,mul_comm ((n:ℝ)^E),div_div]
    rw [this,← sub_div,mul_div_cancel₀ _ (by positivity)]
  dsimp only
  rw [e,abs_mul,abs_of_pos (pow_pos hp' _)]
  calc _ ≤ (n:ℝ)^E * (D/(n:ℝ)^(E+p+1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by
      rw [show E+p+1 = E+(p+1) by omega,pow_add,← mul_div_assoc]
      exact mul_div_mul_left _ _ (pow_pos hp' _).ne'

end
end ReinasMalla
#print axioms ReinasMalla.corteDeMansa
