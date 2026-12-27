import ReinasLimites.Cerca
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n m : ℕ}
open Set

def mediaF {k : ℕ} (f : Fin k → ℝ) := (∑ i, f i)/(k:ℝ)

theorem restaF {f g : Fin n → ℝ} {a : ℝ} (hn : 0 < n)
    (h : ∀ i, |f i - g i| ≤ a) : |mediaF f - mediaF g| ≤ a := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [mediaF,mediaF,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp]
  refine (div_le_iff₀ hp).mpr ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => h i)).trans_eq ?_))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_comm]

theorem giraF (f : Fin n → Fin m → ℝ) :
    mediaF (fun i => mediaF (f i)) = mediaF (fun j => mediaF (fun i => f i j)) := by
  simp only [mediaF,← sum_div]
  rw [sum_comm, div_right_comm]

theorem restaS {f g : ℝ → ℝ} {a : ℝ} (hn : 0 < n)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ a) :
    |centroS f n - centroS g n| ≤ a :=
  restaF (f:=fun i => f (medio i)) (g:=fun i => g (medio i)) hn
    (fun i => h _ (Ioo_subset_Icc_self (limitesS i)))

theorem restaQ {f g : ℝ → ℝ → ℝ} {a : ℝ} (hn : 0 < n)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x y - g x y| ≤ a) :
    |cuadradoS f n - cuadradoS g n| ≤ a :=
  restaS hn fun x hx => restaS hn (h x hx)

theorem giraS (f : ℝ → ℝ → ℝ) (n m : ℕ) :
    centroS (fun i => centroS (f i) m) n = centroS (fun j => centroS (fun i => f i j) n) m :=
  giraF (fun i j => f (medio i) (medio j))

theorem giraPartida (f : ℝ → ℝ → ℝ) (l n m : ℕ) :
    partida l (fun i => centroS (f i) m) n = centroS (fun j => partida l (fun i => f i j) n) m := by
  simp only [partida,centroS,←sum_div]
  conv_rhs => rw [sum_comm, div_right_comm]
  congr 2
  conv_rhs => rw [sum_div]
  apply sum_congr rfl
  intro i _
  by_cases hi : l*i.val < n
  · simp [hi,←mul_div_assoc,mul_sum]
  · simp [hi]

theorem giraSC (f : ℝ → ℝ → ℝ → ℝ) (n m : ℕ) :
    centroS (fun z => cuadradoS (f z) m) n =
      cuadradoS (fun u v => centroS (fun z => f z u v) n) m := by
  unfold cuadradoS
  rw [giraS (fun z u => centroS (f z u) m) n m]
  exact congrArg (fun g => centroS g m) (funext fun u => giraS (fun z => f z u) n m)

theorem giraPC (f : ℝ → ℝ → ℝ → ℝ) (l n m : ℕ) :
    partida l (fun z => (1-z)^2 * cuadradoS (f z) m) n =
      cuadradoS (fun u v => partida l (fun z => (1-z)^2*f z u v) n) m := by
  have h (z : ℝ) : (1-z)^2 * cuadradoS (f z) m =
      centroS (fun u => centroS (fun v => (1-z)^2 * f z u v) m) m := by
    simp only [cuadradoS,centroS,←mul_div_assoc,mul_sum]
  simp_rw [h]
  rw [giraPartida (fun z u => centroS (fun v => (1-z)^2 * f z u v) m) l n m]
  exact congrArg (fun g => centroS g m)
    (funext fun u => giraPartida (fun z v => (1-z)^2 * f z u v) l n m)

def precioD (B : ℝ) (n m : ℕ) := costeU B * (1/(n:ℝ)^2 + 1/(m:ℝ)^2)

theorem secante (hc : LeyCentroU) {f B} (hf : tramo B f) (hn : 0 < n) (hm : 0 < m) :
    |centroS f n - centroS f m| ≤ precioD B n m := by
  obtain ⟨t,_,ht⟩ := hc hf
  apply (abs_sub_le (centroS f n) t (centroS f m)).trans
  rw [abs_sub_comm t,precioD,mul_add,mul_one_div,mul_one_div]
  exact add_le_add (ht n hn) (ht m hm)

theorem secanteQ (hc : LeyCentroU) {f B} (hf : cubo B f) (hn : 0 < n) (hm : 0 < m)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |cuadradoS (f z) n - cuadradoS (f z) m| ≤ 2*precioD B n m := by
  rw [two_mul]
  apply (abs_sub_le _ (centroS (fun u => centroS (f z u) m) n) _).trans
  refine add_le_add (restaS hn fun u hu => secante hc (hf z hz u hu).2.2 hn hm) ?_
  unfold cuadradoS
  rw [giraS (f z) n m,giraS (f z) m m]
  exact restaS hm fun v hv => secante hc (hf z hz v hv).2.1 hn hm

theorem celdasPlanas (hc : LeyCentroU) (hnn : ∀ B, 0 ≤ costeU B) {f B} (hf : cubo B f) :
    plano2 (Celdas f) := by
  refine (cerca (show 0 ≤ 3 * costeU B from mul_nonneg (by norm_num) (hnn B))
    (f:=Celdas f) ?_).2
  intro n m hn hm
  rw [mul_assoc, show 3 * (costeU B * (1/(n:ℝ)^2+1/(m:ℝ)^2)) =
    2 * precioD B n m + precioD B n m by unfold precioD;ring]
  apply (abs_sub_le _ (centroS (fun z => cuadradoS (f z) m) n) _).trans
  refine add_le_add (restaS hn fun z hz => secanteQ hc hf hn hm hz) ?_
  unfold Celdas
  rw [giraSC f n m,giraSC f m m]
  exact restaQ hm fun u hu v hv => secante hc (hf u hu v hv).1 hn hm

end
end ReinasLimites
