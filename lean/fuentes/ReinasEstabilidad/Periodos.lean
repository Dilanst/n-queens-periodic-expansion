import ReinasEstabilidad.PeriodosMeta

namespace ReinasEstabilidad
open ReinasAnaliticas ReinasExistencia ReinasTaylor ReinasGanancia ReinasEnergia ReinasOperador
noncomputable section

theorem mallaOnce : LeyMallaOnce := by
  intro u a p t hp ha ht
  exact inicio (truncacionCorte ha hp) ht

theorem mallaRama : LeyMallaRama := by
  intro F u t hf hr ht
  have cortes (p : ℕ) : ∃ a, Corte u a p := ReinasOperador.rama hf (hr p)
  obtain ⟨b,hb⟩ := cortes 1
  obtain ⟨h0,h1,he⟩ := mallaOnce le_rfl hb ht
  refine ⟨he,cortes,?_⟩
  intro p a ha
  constructor
  · rw [unicidadCorte ha hb 0 (Nat.zero_le _) (Nat.zero_le _)]
    exact h0
  · intro hp
    rw [unicidadCorte ha hb 1 hp le_rfl]
    exact h1

theorem juntaPlana : LeyJuntaPlana := by
  intro a B j x y hx hy ε he
  obtain ⟨N,hN⟩ := hx (ε/2) (half_pos he)
  obtain ⟨M,hM⟩ := hy (ε/2) (half_pos he)
  refine ⟨max N M,?_⟩
  intro n hn hp
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  rw [junta, add_sub_add_comm, mul_add]
  exact (abs_add_le _ _).trans
    ((add_le_add (hN n h1 hp) (hM n h2 hp)).trans_eq (add_halves ε))

/-- Una traslación que conserva todos los valores en ℕ conserva también
la prolongación periódica a ℤ, sin requerir que sea el período mínimo. -/
theorem traslacionZ {f : ℤ → ℝ} {p m : ℕ} (hp : 0 < p) (hf : PeriodoZ f p)
    (h : Periodo (fun n : ℕ => f n) m) : PeriodoZ f m := by
  have he : (fun z : ℤ => f (z+m)) = f := by
    refine identidadZ _ _ p p hp hp ?_ hf ?_
    · intro z
      change f (z + p + m) = f (z + m)
      rw [add_right_comm]
      exact hf (z + m)
    · intro n
      simpa only [Nat.cast_add] using h n
  exact congrFun he

theorem constanteZ {f : ℤ → ℝ} {x : ℝ}
    (h : ∃ p : ℕ, 0 < p ∧ PeriodoZ f p) (he : ∀ n : ℕ, f n = x) :
    f = fun _ => x := by
  obtain ⟨p,hp,hf⟩ := h
  exact identidadZ _ _ p 1 hp one_pos hf (fun _ => rfl) he

theorem periodoDiagonalZ {A : ℕ → ℕ → ℕ → ℝ} {s : ℕ} {f : ℤ → ℝ}
    (hf : ∃ p : ℕ, 0 < p ∧ PeriodoZ f p)
    (he : ∀ n : ℕ, f n = Diagonal A s n)
    (m : ℕ) (hm : ∀ i < s, ∃ p, 0 < p ∧ Periodo (A (i+1) (s-1-i)) p ∧ p ∣ m) :
    PeriodoZ f m := by
  obtain ⟨p,hp,hf'⟩ := hf
  apply traslacionZ hp hf'
  intro n
  dsimp only
  rw [he,he]
  unfold Diagonal
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨q,_,hq,k,hk⟩ := hm i (Finset.mem_range.mp hi)
  rw [hk,Nat.mul_comm q k]
  exact repeticionMalla hq k n

theorem trianguloZ : LeyTrianguloZ := by
  intro R u ht hm
  obtain ⟨A,hA,dev,hu⟩ := existenciaLocal R u ht hm
  have unicos (j : ℕ) (hj : 1 ≤ j) (p : ℕ) (a : ℕ → ℕ → ℝ)
      (ha : Corte (u j) a p) (i : ℕ) (hi : i ≤ p) : a i = A j i :=
    unicidadCorte ha (hA j hj p) i hi hi
  refine ⟨serieZ R (Diagonal A) dev,A,hA,unicos,?_⟩
  intro c hc
  have diagonal (s : ℕ) (hs : 1 ≤ s) (n : ℕ) : c s n = Diagonal A s n :=
    congrFun (hu _ hc.2.2 s hs) n
  constructor
  · intro s hs
    exact ⟨diagonal s hs,periodoDiagonalZ (hc.2.1 s hs) (diagonal s hs)⟩
  intro x y hx hy
  obtain ⟨h10,h11,_⟩ := mallaOnce le_rfl (hA 1 le_rfl 1) hx
  obtain ⟨h20,h21,_⟩ := mallaOnce le_rfl (hA 2 (by decide) 1) hy
  have h1 : c 1 = fun _ => x := by
    apply constanteZ (hc.2.1 1 le_rfl)
    intro n
    rw [diagonal 1 le_rfl]
    norm_num [Diagonal, Finset.sum_range_succ,h10]
  have h2 : c 2 = fun _ => y := by
    apply constanteZ (hc.2.1 2 (by decide))
    intro n
    rw [diagonal 2 (by decide)]
    norm_num [Diagonal, Finset.sum_range_succ,h11,h20]
  refine ⟨fun z => ⟨congrFun h1 z,congrFun h2 z⟩,?_,?_⟩
  · have err : ErrorO 3 (fun n => R n - parcial (fun j m => c j m) 2 n) :=
      hc.2.2.2 2 (by decide)
    norm_num [parcial, Finset.sum_range_succ,h1,h2] at err
    exact err
  · intro t ht' a ha n
    have h30 := (mallaOnce le_rfl (hA 3 (by decide) 1) ht').1
    rw [diagonal 3 (by decide),unicos 1 le_rfl 2 a ha 2 le_rfl]
    norm_num [Diagonal, Finset.sum_range_succ,h21,h30]

theorem coeficientesPredictor : LeyCoeficientesPredictor := by
  intro F D P det M₂ B T J L b hf hw hr h hJ hL hb hg
  let ℓ := logPredictor P det J L b
  let u := junta (estacionarios J L b) B
  have raiz : OrdenRaiz D ℓ u := raizOperador D P det principalExacto coefStirling ℓ
    (estacionarios J L b) B T hr stirlingPi
    (fun k _ => origen (P:=P) (arranque h) hJ hL hb k)
  have hm : Mallas u := fun j hj p => ReinasOperador.rama hf (hg j hj p)
  obtain ⟨_,hq,tr⟩ := transferenciaPerdidas D ℓ u raiz (paquetesDeFila D hw) hm
  have tri := trianguloZ _ u tr hm
  refine ⟨hq,tri,?_⟩
  intro d τ hd hτ
  have plana (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) : Plano (u j) (d (j-1) + τ (j+1)) :=
    juntaPlana (hd j hj hj') (hτ j hj hj')
  obtain ⟨⟨c,hc,_⟩,_,_,_,hcoef⟩ := tri
  have dos (a) (ha : SerieZ (residuoLog Q ℓ) a) :=
    (hcoef a ha).2 _ _ (plana 1 le_rfl (by decide)) (plana 2 (by decide) le_rfl)
  exact ⟨fun a ha => (dos a ha).1,(dos c hc).2.1⟩

end
end ReinasEstabilidad
