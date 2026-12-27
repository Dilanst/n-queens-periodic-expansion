import ReinasNewton.ProductoLocal

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section
set_option maxHeartbeats 900000

/-- Se considera el producto completo como un solo factor de la red. Así
la comparación admite pesos de cualquier signo y conserva los cortes. -/
theorem producto : LeyProducto := by
  intro F hf hg ι β Y S d w datos s e K r U V
  obtain ⟨M,L,A,hL,hA,hM⟩ := datos
  obtain ⟨N,_,B,_,hB,h⟩ := productoLocal hf hg s
  obtain ⟨C,hC,hN⟩ := h r
  let f : ∀ n, ι n → Unit → ℝ := fun n i _ => productoRed s e Y K n i
  let g : ∀ n, ι n → Unit → ℝ := fun n i _ => productoTaylor s e Y K r n i
  have hr (q : ℕ) (hq : q ≤ 2*r+1) :
      RedAcotada S {()} w f g d q (max M N) L A (max 1 (B+C)) C := by
    refine ⟨hL,hA,le_max_left _ _,hC,fun n hn hp =>
      (hM n (le_of_max_le_left hn) hp).2.1,?_⟩
    intro n hn hp i hi
    obtain ⟨hy,_,hw⟩ := hM n (le_of_max_le_left hn) hp
    obtain ⟨_,hb,hc⟩ := hN e Y K n (le_of_max_le_right hn) hp hy i
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
    have he : |f n i () - g n i ()| ≤ C/(n:ℝ)^(q+1) :=
      hc.trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ h1 (by omega)))
    have hv : |g n i ()| ≤ B+C := by
      rw [← sub_sub_cancel (f n i ()) (g n i ())]
      exact (abs_sub _ _).trans (add_le_add hb (he.trans (div_le_self hC (one_le_pow₀ h1))))
    exact ⟨hw i hi,fun _ _ => ⟨hb.trans ((le_add_of_nonneg_right hC).trans
      (le_max_right _ _)),hv.trans (le_max_right _ _),he⟩⟩
  have paso (q : ℕ) (hq : q ≤ 2*r+1) :
      ErrorO (q+1) (fun n => U n - V n) ∧
      (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q := by
    have hu : normalizada S d (red {()} w f) = U := by
      funext n
      simp only [U,normalizada,red,prod_singleton,f,productoRed]
    have hv : normalizada S d (red {()} w g) = V := by
      funext n
      simp only [V,normalizada,red,prod_singleton,g]
    simpa only [hu,hv] using redEquivalente F (hr q hq)
  refine ⟨?_,fun q hq => (paso q hq).2⟩
  rw [show 2*(r+1) = 2*r+1+1 by omega]
  exact (paso _ le_rfl).1

theorem sumaPares (V : ℕ → ℕ → ℝ) (q n : ℕ) :
    sumaMalla (enPares V) q n = ∑ j ∈ range (q/2+1), V j n / (n:ℝ)^(2*j) := by
  induction q with
  | zero => simp [sumaMalla,enPares]
  | succ q ih =>
    have hs : sumaMalla (enPares V) (q+1) n = sumaMalla (enPares V) q n +
        enPares V (q+1) n / (n:ℝ)^(q+1) := sum_range_succ _ _
    rw [hs,ih]
    by_cases he : (q+1)%2 = 0
    · rw [show (q.succ)/2+1 = q/2+1+1 by omega,sum_range_succ _ (q/2+1)]
      simp only [enPares,if_pos he,show (q+1)/2 = q/2+1 by omega,
        show 2*(q/2+1) = q+1 by omega]
    · rw [show (q.succ)/2 = q/2 by omega]
      simp only [enPares,if_neg he,Pi.zero_apply,zero_div,add_zero]

theorem momentosTaylor {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n)) (d : ℕ)
    (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (q n : ℕ) (hn : 0 < n) :
    sumaMalla (enPares (momentoProducto S d s w e Y K)) q n =
      normalizada S d (fun n i => w n i * productoTaylor s e Y K (q/2) n i) n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj (j : ℕ) : momentoProducto S d s w e Y K j n / (n:ℝ)^(2*j) =
      (∑ i ∈ S n, w n i * (productoRed s e Y 0 n i *
        (incrementoRed s e Y K n i ^j / (j.factorial:ℝ)))) / (n:ℝ)^d := by
    unfold momentoProducto normalizada
    rw [div_right_comm,Finset.sum_div]
    refine congrArg (· / (n:ℝ)^d) (sum_congr rfl (fun i _ => ?_))
    dsimp only
    rw [mul_pow,pow_mul]
    field_simp
    ring
  rw [sumaPares]
  simp_rw [hj]
  rw [← Finset.sum_div,sum_comm]
  simp only [normalizada,productoTaylor,taylorExp,mul_sum]

/-- La suma de los desarrollos de los momentos agrupa las contribuciones
de igual grado mediante la identidad diagonal. -/
theorem pliegueProducto (a : ℕ → ℕ → ℕ → ℝ) (q n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range (q+1), sumaMalla (a i) (q-i) n / (n:ℝ)^i) =
      sumaMalla (pliegue a) q n := by
  let b := fun j : ℕ => a (j-1)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have eq := congrArg (fun t : ℝ => t * (n:ℝ)) (identidadDiagonal b (q+1) n)
  have cancelar (y : ℝ) (i : ℕ) : y / (n:ℝ)^(i+1) * n = y / (n:ℝ)^i := by
    rw [pow_succ,← div_div,div_mul_cancel₀ _ hn'.ne']
  simp only [Triangulo,ReinasAnaliticas.parcial,sum_mul,cancelar,b,Nat.add_sub_cancel] at eq
  simpa only [sumaMalla,pliegue,Diagonal,b,Nat.add_sub_cancel] using eq

theorem corteProductoPorMomentos {U : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {q : ℕ}
    (he : ErrorO (q+1) (fun n => U n - sumaMalla G q n))
    {a : ℕ → ℕ → ℕ → ℝ} (ha : ∀ i, i ≤ q → Corte (G i) (a i) (q-i)) :
    Corte U (pliegue a) q := by
  constructor
  · intro j hj
    exact sumaCiclica (range (j+1)) (fun i => a i (j-i)) (fun i hi =>
      (ha i (by have := mem_range.mp hi; omega)).1 _ (by omega))
  · let e := fun i n => (G i n - sumaMalla (a i) (q-i) n) / (n:ℝ)^i
    have h (i : ℕ) (hi : i ∈ range (q+1)) : ErrorO (q+1) (e i) := by
      have hq := mem_range.mp hi
      have h' := desplazar (ha i (by omega)).2 i
      rw [show q-i+1+i=q+1 by omega] at h'
      exact h'
    obtain ⟨C,N,hC,hN⟩ := sumarError he (finitosErrores (range (q+1)) e h)
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    have hn' := hN n hn hp
    simp only [e,sub_div,sum_sub_distrib,pliegueProducto a q n hp] at hn'
    change |U n - sumaMalla G q n + (sumaMalla G q n - sumaMalla (pliegue a) q n)| ≤ _ at hn'
    rwa [sub_add_sub_cancel] at hn'

theorem momentosProducto : LeyMomentosProducto := by
  intro F hf hg ι β Y S d w datos s e K q U V
  have he : ErrorO (q+1) (fun n => U n - sumaMalla (enPares V) q n) := by
    obtain ⟨C,N,hC,hN⟩ := (producto hf hg datos s e K (q/2)).1
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
    dsimp only [V]
    rw [momentosTaylor S d s w e Y K q n hp]
    exact (hN n hn hp).trans (div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_right₀ h1 (by omega)))
  refine ⟨he,?_,?_⟩
  · intro h
    apply Rama.paso (enPares V) he
    intro i hi
    unfold enPares
    split
    · simpa only [show 2*(i/2) = i by omega] using h (i/2) (by omega)
    · simpa using (Rama.suma (P:=F) (p:=q-i) ∅ (fun _ _ => 0) (by simp))
  · intro a ha
    apply corteProductoPorMomentos he
    intro i hi
    unfold enPares
    split
    · simpa only [show 2*(i/2) = i by omega] using ha (i/2) (by omega)
    · exact ⟨fun _ _ => ⟨1,one_pos,fun _ => rfl⟩,0,0,le_rfl,by simp [sumaMalla]⟩

end
end ReinasNewton
