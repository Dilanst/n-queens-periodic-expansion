import ReinasTercero.TerceroMeta

/-! # Criterio de las diferencias iteradas: si una sucesión con corte es `Pares m`, sus coeficientes de orden
menor
que m se repiten al sumar dos. -/
namespace ReinasTercero
open Finset ReinasExistencia ReinasAnaliticas
noncomputable section
open scoped Classical

variable {u v : ℕ → ℝ} {m p : ℕ}

theorem errorMas (hu : ErrorO m u) (hv : ErrorO m v) : ErrorO m fun n => u n + v n := by
  obtain ⟨C,N,hC,h⟩ := hu
  obtain ⟨D,M,hD,g⟩ := hv
  refine ⟨C+D,max N M,add_nonneg hC hD,fun n hn hp => ?_⟩
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add (h n (le_of_max_le_left hn) hp) (g n (le_of_max_le_right hn) hp))

theorem errorPor {f : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |f n| ≤ B) (hu : ErrorO m u) : ErrorO m fun n => f n * u n := by
  obtain ⟨C,N,hC,h⟩ := hu
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨B*C,N,mul_nonneg hB0 hC,fun n hn hp => ?_⟩
  dsimp only
  rw [abs_mul,mul_div_assoc]
  exact mul_le_mul (hB n) (h n hn hp) (abs_nonneg _) hB0

theorem errorMenos (hu : ErrorO m u) (hv : ErrorO m v) : ErrorO m fun n => u n - v n := by
  have h := errorMas hu (errorPor (f := fun _ => -1) (B := 1) (fun _ => by simp) hv)
  simpa only [neg_one_mul,← sub_eq_add_neg] using h

theorem errorBaja {k : ℕ} (hk : k ≤ m) (hu : ErrorO m u) : ErrorO k u := by
  obtain ⟨C,N,hC,h⟩ := hu
  refine ⟨C,N,hC,fun n hn hp => (h n hn hp).trans ?_⟩
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ h1 hk)

theorem errorDif (hu : ErrorO m u) : ErrorO m (dif2 u) := by
  obtain ⟨C,N,hC,h⟩ := hu
  refine errorMenos ⟨C,N,hC,fun n hn hp => (h (n+2) (by omega) (by omega)).trans ?_⟩ ⟨C,N,hC,h⟩
  have h1 : (0:ℝ) < n := by exact_mod_cast hp
  exact div_le_div_of_nonneg_left hC (by positivity) (by gcongr; omega)

theorem errorIter (K : ℕ) (hu : ErrorO m u) : ErrorO m (dif2^[K] u) := by
  induction K generalizing u with
  | zero => exact hu
  | succ K ih => rw [Function.iterate_succ_apply]; exact ih (errorDif hu)

theorem iterMas (K : ℕ) (u v : ℕ → ℝ) :
    dif2^[K] (fun n => u n + v n) = fun n => dif2^[K] u n + dif2^[K] v n := by
  induction K generalizing u v with
  | zero => rfl
  | succ K ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    congr 1; funext n; simp only [dif2]; ring

/-- Un factor que se repite al sumar dos sale fuera. -/
theorem iterPor {a : ℕ → ℝ} (ha : ∀ n, a (n+2) = a n) (K : ℕ) (u : ℕ → ℝ) :
    dif2^[K] (fun n => a n * u n) = fun n => a n * dif2^[K] u n := by
  induction K generalizing u with
  | zero => rfl
  | succ K ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    congr 1; funext n; simp only [dif2,ha]; ring

theorem iterMenos (K : ℕ) (u v : ℕ → ℝ) :
    dif2^[K] (fun n => u n - v n) = fun n => dif2^[K] u n - dif2^[K] v n := by
  have h := iterMas K u fun n => (-1) * v n
  rw [iterPor (a := fun _ => -1) (fun _ => rfl) K v] at h
  simpa only [neg_one_mul,← sub_eq_add_neg] using h

theorem Pares.sube (h : Pares m u) (L : ℕ) : ∃ K, L ≤ K ∧ ErrorO m (dif2^[K] u) := by
  obtain ⟨K,hK⟩ := h
  exact ⟨L+K,Nat.le_add_right _ _,by rw [Function.iterate_add_apply]; exact errorIter L hK⟩

theorem ErrorO.pares (h : ErrorO m u) : Pares m u := ⟨0,h⟩

theorem Pares.baja {k : ℕ} (h : Pares m u) (hk : k ≤ m) : Pares k u := h.imp fun _ g => errorBaja hk g

theorem Pares.mas (hu : Pares m u) (hv : Pares m v) : Pares m fun n => u n + v n := by
  obtain ⟨K,hK⟩ := hu
  obtain ⟨L,hL⟩ := hv
  refine ⟨L+K,?_⟩
  rw [iterMas]
  refine errorMas ?_ ?_
  · rw [Function.iterate_add_apply]; exact errorIter L hK
  · rw [Nat.add_comm,Function.iterate_add_apply]; exact errorIter K hL

theorem Pares.escala (h : Pares m u) (c : ℝ) : Pares m fun n => c * u n := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  rw [iterPor (a := fun _ => c) (fun _ => rfl)]
  exact errorPor (fun _ => le_rfl) hK

theorem paresCte (m : ℕ) (c : ℝ) : Pares m fun _ => c := by
  refine ⟨1,0,0,le_rfl,fun n _ _ => ?_⟩
  simp [dif2]

theorem paresSuma {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Pares m (f i)) :
    Pares m fun n => ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simpa using paresCte m 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

/-! ## Sucesiones periódicas -/

theorem ciclicaCero {f : ℕ → ℝ} (hf : Ciclica f) (h : ErrorO 1 f) : ∀ n, f n = 0 := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨C,N,hC,hN⟩ := h
  intro n
  by_contra hne
  have ha : 0 < |f n| := abs_pos.mpr hne
  obtain ⟨M,hM⟩ := exists_nat_gt (C/|f n|)
  let k := N+M+1
  have hr : f (n+k*P) = f n := by
    generalize k = k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,hp,ih]
  have hk : k ≤ n+k*P := (Nat.le_mul_of_pos_right k hP).trans (Nat.le_add_left _ _)
  have h1 := hN (n+k*P) (by omega) (by omega)
  rw [hr,pow_one] at h1
  have h2 : (0:ℝ) < ((n+k*P:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n+k*P)
  rw [le_div_iff₀ h2] at h1
  have h3 : (M:ℝ) ≤ ((n+k*P:ℕ):ℝ) := by exact_mod_cast (by omega : M ≤ n+k*P)
  rw [div_lt_iff₀ ha] at hM
  nlinarith

theorem ciclicaDif {f : ℕ → ℝ} (hf : Ciclica f) : Ciclica (dif2 f) := by
  obtain ⟨P,hP,hp⟩ := hf
  refine ⟨P,hP,fun n => ?_⟩
  simp only [dif2]
  rw [show n+P+2 = n+2+P by omega,hp,hp]

theorem ciclicaIter {f : ℕ → ℝ} (hf : Ciclica f) (K : ℕ) : Ciclica (dif2^[K] f) := by
  induction K generalizing f with
  | zero => exact hf
  | succ K ih => rw [Function.iterate_succ_apply]; exact ih (ciclicaDif hf)

/-- Telescopio en una órbita finita: si dos diferencias son nulas, lo es la primera. -/
theorem ciclicaDos {f : ℕ → ℝ} (hf : Ciclica f) (h : ∀ n, dif2 (dif2 f) n = 0) : ∀ n, dif2 f n = 0 := by
  obtain ⟨P,hP,hp⟩ := hf
  intro n
  have h1 (k : ℕ) : dif2 f (n+2*k) = dif2 f n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih]; exact sub_eq_zero.mp (h (n+2*k))
  have h2 (k : ℕ) : f (n+2*k) = f n + k * dif2 f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h1 k
      have e : f (n+2*(k+1)) = f (n+2*k) + dif2 f (n+2*k) := by
        rw [dif2,show n+2*(k+1) = n+2*k+2 by ring]; ring
      rw [e,this,ih]; push_cast; ring
  have h3 : f (n+2*P) = f n := by rw [Nat.two_mul,← Nat.add_assoc,hp,hp]
  have h4 := h2 P
  rw [h3] at h4
  have h5 : (P:ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  exact (mul_eq_zero.mp (by linarith : (P:ℝ) * dif2 f n = 0)).resolve_left h5

theorem ciclicaPares {f : ℕ → ℝ} (hf : Ciclica f) {K : ℕ} (h : ErrorO 1 (dif2^[K] f)) :
    ∀ n, f (n+2) = f n := by
  have hz : ∀ n, dif2^[K+1] f n = 0 := ciclicaCero (ciclicaIter hf _) (by
    rw [Function.iterate_succ_apply']; exact errorDif h)
  suffices H : ∀ n, dif2 f n = 0 from fun n => sub_eq_zero.mp (H n)
  clear h
  induction K with
  | zero => exact hz
  | succ K ih =>
    refine ih fun n => ?_
    have := ciclicaDos (ciclicaIter hf K) (fun n => by
      have := hz n
      rwa [Function.iterate_succ_apply',Function.iterate_succ_apply'] at this) n
    rwa [Function.iterate_succ_apply']

/-! ## Potencias de 1/n -/

theorem acotaCiclica {f : ℕ → ℝ} (hf : Ciclica f) : ∃ B, ∀ n, |f n| ≤ B := by
  obtain ⟨P,hP,hp⟩ := hf
  refine ⟨∑ i ∈ range P, |f i|,fun n => ?_⟩
  have h (k r : ℕ) : f (r+k*P) = f r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,hp,ih]
  have e : f n = f (n%P) := by
    conv_lhs => rw [← Nat.mod_add_div n P,Nat.mul_comm]
    exact h _ _
  rw [e]
  exact single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt _ hP))

/-- Entre una función acotada y 1/n^i, las diferencias iteradas conmutan salvo un orden. -/
theorem iterDiv (i K : ℕ) {f : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |f n| ≤ B) :
    ErrorO (i+1) fun n => dif2^[K] (fun n => f n/(n:ℝ)^i) n - dif2^[K] f n/(n:ℝ)^i := by
  induction K generalizing f B with
  | zero => exact ⟨0,0,le_rfl,fun n _ _ => by simp⟩
  | succ K ih =>
    let g : ℕ → ℝ := fun n => f (n+2) * (1/((n+2:ℕ):ℝ)^i - 1/(n:ℝ)^i)
    have hg : ErrorO (i+1) g := by
      refine errorPor (f := fun n => f (n+2)) (fun n => hB _) ⟨2*i,1,by positivity,fun n _ hn => ?_⟩
      have h1 : (0:ℝ) < n := by exact_mod_cast hn
      have h2 : (0:ℝ) < ((n+2:ℕ):ℝ) := by positivity
      have h3 : (n:ℝ) ≤ ((n+2:ℕ):ℝ) := by push_cast; linarith
      have h4 : (n:ℝ)^i ≤ ((n+2:ℕ):ℝ)^i := by gcongr
      have hb : ((n+2:ℕ):ℝ)^i * (1 - i*(2/((n+2:ℕ):ℝ))) ≤ (n:ℝ)^i := by
        have hx : (n:ℝ) = ((n+2:ℕ):ℝ) * (1 + -(2/((n+2:ℕ):ℝ))) := by
          rw [mul_add,mul_one,mul_neg,mul_div_cancel₀ _ h2.ne']; push_cast; ring
        have := one_add_mul_le_pow (a := -(2/((n+2:ℕ):ℝ))) (by
          have : 2/((n+2:ℕ):ℝ) ≤ 2 := div_le_self (by norm_num) (by push_cast; linarith)
          linarith) i
        calc _ = ((n+2:ℕ):ℝ)^i * (1 + i*(-(2/((n+2:ℕ):ℝ)))) := by ring
          _ ≤ ((n+2:ℕ):ℝ)^i * (1 + -(2/((n+2:ℕ):ℝ)))^i := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by rw [← mul_pow,← hx]
      dsimp only
      have h5 : 1/((n+2:ℕ):ℝ)^i ≤ 1/(n:ℝ)^i := one_div_le_one_div_of_le (by positivity) h4
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h5),div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : ((n+2:ℕ):ℝ)^i - (n:ℝ)^i ≤ ((n+2:ℕ):ℝ)^i * (i*(2/((n+2:ℕ):ℝ))) := by linarith
      have h7 : ((n+2:ℕ):ℝ)^i * (i*(2/((n+2:ℕ):ℝ))) * n ≤ ((n+2:ℕ):ℝ)^i * (2*i) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc,div_mul_eq_mul_div,mul_div_assoc']
        rw [div_le_iff₀ h2]
        nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (sub_nonneg.mpr h3)]
      calc _ = (((n+2:ℕ):ℝ)^i - (n:ℝ)^i) * n * (n:ℝ)^i := by rw [pow_succ]; ring
        _ ≤ ((n+2:ℕ):ℝ)^i * (2*i) * (n:ℝ)^i := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_right h6 h1.le).trans h7
        _ = _ := by ring
    have e : dif2 (fun n => f n/(n:ℝ)^i) = fun n => dif2 f n/(n:ℝ)^i + g n := by
      funext n; simp only [dif2,g]; ring
    have h2 : ∀ n, |dif2 f n| ≤ B+B := fun n => (abs_sub _ _).trans (add_le_add (hB _) (hB _))
    have := errorMas (ih h2) (errorIter K hg)
    simp only [Function.iterate_succ_apply]
    rw [e,iterMas]
    convert this using 1
    funext n; ring

theorem inversoDos {K : ℕ} (hK : 2 ≤ K) : ErrorO 3 (dif2^[K] fun n : ℕ => 1/(n:ℝ)) := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Function.iterate_add_apply]
  refine errorIter L ⟨8,1,by norm_num,fun n _ hn => ?_⟩
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have e : (dif2^[2] fun n : ℕ => 1/(n:ℝ)) n = 8/((n:ℝ)*(n+2)*(n+4)) := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,dif2]
    push_cast; field_simp; ring
  rw [e,abs_of_pos (by positivity)]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  nlinarith [mul_pos h1 h1]

/-! ## El criterio -/

/-- La cola de un corte. -/
theorem colaCorte {a : ℕ → ℕ → ℝ} (ha : Corte u a p) {i : ℕ} (hi : i ≤ p) :
    ErrorO (i+1) fun n => u n - sumaMalla a i n := (truncacionCorte ha hi).2

theorem paresCero {a : ℕ → ℕ → ℝ} (h : Pares 1 u) (ha : Corte u a p) : ∀ n, a 0 (n+2) = a 0 n := by
  obtain ⟨K,hK⟩ := h
  refine ciclicaPares (ha.1 0 (Nat.zero_le _)) (K := K) ?_
  have h1 := errorIter K (colaCorte ha (Nat.zero_le _))
  rw [iterMenos] at h1
  have h2 := errorMenos hK h1
  have e : sumaMalla a 0 = a 0 := by funext n; simp [sumaMalla]
  simpa only [sub_sub_cancel,e] using h2

theorem paresUno {a : ℕ → ℕ → ℝ} (h : Pares 2 u) (ha : Corte u a p) (hp : 1 ≤ p) :
    ∀ n, a 1 (n+2) = a 1 n := by
  have h0 := paresCero (h.baja one_le_two) ha
  obtain ⟨K,hK1,hK⟩ := h.sube 1
  refine ciclicaPares (ha.1 1 hp) (K := K) ?_
  obtain ⟨B,hB⟩ := acotaCiclica (ha.1 1 hp)
  have h1 := errorIter K (colaCorte ha hp)
  rw [iterMenos] at h1
  have h2 := errorMenos hK h1
  have z : ErrorO 2 (dif2^[K] (a 0)) := by
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hK1
    rw [Function.iterate_add_apply]
    refine errorIter L ⟨0,0,le_rfl,fun n _ _ => ?_⟩
    simp [dif2,h0]
  have e : sumaMalla a 1 = fun n => a 0 n + a 1 n/(n:ℝ)^1 := by
    funext n; simp [sumaMalla,sum_range_succ]
  simp only [sub_sub_cancel] at h2
  rw [e,iterMas] at h2
  have h3 := errorMenos (errorMenos h2 z) (iterDiv 1 K hB)
  obtain ⟨C,N,hC,hN⟩ := h3
  refine ⟨C,N,hC,fun n hn hq => ?_⟩
  have h4 := hN n hn hq
  dsimp only at h4
  have hx : (0:ℝ) < n := by exact_mod_cast hq
  rw [show dif2^[K] (a 0) n + dif2^[K] (fun n => a 1 n/(n:ℝ)^1) n - dif2^[K] (a 0) n -
    (dif2^[K] (fun n => a 1 n/(n:ℝ)^1) n - dif2^[K] (a 1) n/(n:ℝ)^1) = dif2^[K] (a 1) n/(n:ℝ)^1 by ring,
    abs_div,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^1),div_le_div_iff₀ (by positivity) (by positivity)] at h4
  rw [le_div_iff₀ (by positivity)]
  have : |dif2^[K] (a 1) n| * (n:ℝ)^1 * n ≤ C * n := by calc _ = |dif2^[K] (a 1) n| * (n:ℝ)^2 := by ring
    _ ≤ C * (n:ℝ)^1 := h4
    _ = _ := by ring
  exact le_of_mul_le_mul_right this hx

theorem paresDos {a : ℕ → ℕ → ℝ} (h : Pares 3 u) (ha : Corte u a p) (hp : 2 ≤ p) :
    ∀ n, a 2 (n+2) = a 2 n := by
  have h0 := paresCero (h.baja (by decide)) ha
  have h01 := paresUno (h.baja (by decide)) ha (by omega)
  obtain ⟨K,hK1,hK⟩ := h.sube 2
  refine ciclicaPares (ha.1 2 hp) (K := K) ?_
  obtain ⟨B,hB⟩ := acotaCiclica (ha.1 2 hp)
  obtain ⟨B1,hB1⟩ := acotaCiclica (ha.1 1 (by omega))
  have h1 := errorIter K (colaCorte ha hp)
  rw [iterMenos] at h1
  have h2 := errorMenos hK h1
  have z : ErrorO 3 (dif2^[K] (a 0)) := by
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ K by omega)
    rw [Function.iterate_add_apply]
    refine errorIter L ⟨0,0,le_rfl,fun n _ _ => ?_⟩
    simp [dif2,h0]
  have z1 : ErrorO 3 (dif2^[K] fun n => a 1 n * (1/(n:ℝ))) := by
    rw [iterPor h01]
    exact errorPor hB1 (inversoDos hK1)
  have e : sumaMalla a 2 = fun n => (a 0 n + a 1 n * (1/(n:ℝ))) + a 2 n/(n:ℝ)^2 := by
    funext n; simp [sumaMalla,sum_range_succ]; ring
  simp only [sub_sub_cancel] at h2
  rw [e,iterMas,iterMas] at h2
  have h3 := errorMenos (errorMenos h2 (errorMas z z1)) (iterDiv 2 K hB)
  obtain ⟨C,N,hC,hN⟩ := h3
  refine ⟨C,N,hC,fun n hn hq => ?_⟩
  have h4 := hN n hn hq
  dsimp only at h4
  have hx : (0:ℝ) < n := by exact_mod_cast hq
  rw [show ∀ x y z w : ℝ, x + y + z - (x + y) - (z - w) = w by intros; ring,
    abs_div,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2),div_le_div_iff₀ (by positivity) (by positivity)] at h4
  rw [le_div_iff₀ (by positivity)]
  have : |dif2^[K] (a 2) n| * (n:ℝ)^1 * (n:ℝ)^2 ≤ C * (n:ℝ)^2 := by
    calc _ = |dif2^[K] (a 2) n| * (n:ℝ)^3 := by ring
      _ ≤ _ := h4
  exact le_of_mul_le_mul_right this (by positivity)

end
end ReinasTercero
