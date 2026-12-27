import ReinasLimites.Secantes
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open Set
variable {B : ℝ} {l n m : ℕ} {f : ℝ → ℝ → ℝ → ℝ}

theorem costeNN (B : ℝ) : 0 ≤ costeU B := by unfold costeU; positivity

theorem precioNN (B : ℝ) (n m : ℕ) : 0 ≤ precioD B n m := by
  unfold precioD
  exact mul_nonneg (costeNN B) (by positivity)

theorem encoge (h : ℕ) (hh : h < n) (hm : 0 < m) (B : ℝ) :
    (1-(h:ℝ)/n)^2 * precioD B (n-h) m ≤ precioD B n m := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (0:ℝ) < ((n-h:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hh
  have hi : (h:ℝ) / n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hh.le)
  have hs : (1-(h:ℝ)/n)^2 ≤ 1 := by nlinarith [show (0:ℝ) ≤ (h:ℝ)/n by positivity]
  have he : (1-(h:ℝ)/n)^2 * (1/((n-h:ℕ):ℝ)^2) = 1/(n:ℝ)^2 := by
    rw [show 1-(h:ℝ)/n = ((n-h:ℕ):ℝ)/n by rw [Nat.cast_sub hh.le]; field_simp]
    field_simp
    ring
  rw [precioD,precioD,mul_left_comm,mul_add,he]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hs)) (costeNN B)

theorem cambiaInterior (hc : LeyCentroU) (hf : cubo B f) (hn : 0<n) (hm : 0<m) (l : ℕ) :
    |EnPasos l f n - partida l (fun z => (1-z)^2 * cuadradoS (f z) m) n| ≤
      4 * precioD B n m := by
  unfold EnPasos partida
  refine restaF (f:=fun i : Fin n => if l*i.val < n then
    (if i.val=0 then (1:ℝ) else 2)*((1-((l*i.val:ℕ):ℝ)/n)^2 *
      cuadradoS (f (((l*i.val:ℕ):ℝ)/n)) (n-l*i.val)) else 0)
    (g:=fun i : Fin n => if l*i.val < n then
      (if i.val=0 then (1:ℝ) else 2)*((1-((l*i.val:ℕ):ℝ)/n)^2 *
        cuadradoS (f (((l*i.val:ℕ):ℝ)/n)) m) else 0) hn ?_
  intro i
  by_cases h : l*i.val < n
  · simp only [if_pos h]
    let z := ((l*i.val : ℕ):ℝ)/n
    have hz : z ∈ Icc (0:ℝ) 1 := by
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      exact ⟨by unfold z; positivity, (div_le_one hp).mpr (by exact_mod_cast h.le)⟩
    have ht := secanteQ hc hf (Nat.sub_pos_of_lt h) hm hz
    have he : (1-z)^2 * precioD B (n-l*i.val) m ≤ precioD B n m := encoge _ h hm B
    have hw : |(1-z)^2 * cuadradoS (f z) (n-l*i.val) - (1-z)^2 * cuadradoS (f z) m| ≤
        2 * precioD B n m := by
      rw [←mul_sub, abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans (by linarith only [he])
    rw [←mul_sub,abs_mul]
    apply le_trans (mul_le_mul (b:=2) (by split <;> norm_num) hw (abs_nonneg _) (by norm_num))
    exact le_of_eq (by ring)
  · simpa [h] using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (precioNN B n m)

theorem tensorDe (hc : LeyCentroU) (hp : LeyPartidaU) (hx : LeyTramoMul)
    (hy : LeyTramoLado) : LeyTensor := by
  intro B f _ hf
  refine ⟨celdasPlanas hc costeNN hf,?_⟩
  intro l hl
  let D := combina (combina 2 2) B
  refine (cerca (A:=12*costeU B+costeU D) (f:=EnPasos l f)
    (by linarith [costeNN B,costeNN D]) ?_).2
  intro n m hn hm
  let g := fun z => (1-z)^2 * cuadradoS (f z) m
  have hu : |partida l g n - partida l g m| ≤ precioD D n m := by
    unfold g
    rw [giraPC f l n m, giraPC f l m m]
    apply restaQ hm
    intro u hu v hv
    have ht : tramo D (fun z => (1-z)^2*f z u v) := by
      simpa only [pow_two] using hx (hx hy hy) (hf u hu v hv).1
    obtain ⟨t,he⟩ := hp hl ht (by simp)
    apply (abs_sub_le _ t _).trans
    rw [abs_sub_comm t,precioD,mul_add,mul_one_div,mul_one_div]
    exact add_le_add (he n hn) (he m hm)
  have ha : |EnPasos l f n - partida l g n| ≤ 4*precioD B n m := cambiaInterior hc hf hn hm l
  have hb : |EnPasos l f m - partida l g m| ≤ 4*precioD B m m := cambiaInterior hc hf hm hm l
  rw [abs_sub_comm] at hb
  apply (abs_sub_le _ (partida l g n) _).trans
  apply (add_le_add ha ((abs_sub_le _ (partida l g m) _).trans (add_le_add hu hb))).trans
  unfold precioD
  linarith only [mul_nonneg (costeNN B) (show (0:ℝ) ≤ 1/(n:ℝ)^2 by positivity)]

end
end ReinasLimites
