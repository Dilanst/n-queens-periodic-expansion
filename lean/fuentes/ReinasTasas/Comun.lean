import ReinasTasas.Firma


namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


variable {n : ℕ}

/-- El mismo P₂ de la llegada. Sólo entra la deriva de P₃ − P₂. -/
def tercerTermino (m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) : ℝ :=
  P 3 m b ρ π t z - P 2 m b ρ π t z

def compensada (m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (h : t < n)
    (z : Posicion n) : ℝ :=
  firmadoPaso 4 2 m b ρ π t h z +
    (∑ k ∈ columnas π t h z, qPaso π t h z k *
      tercerTermino m b ρ π (t+1) (coloca π t h z k)) - tercerTermino m b ρ π t z

theorem deriva (m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (h : t < n)
    (z : Posicion n) (hq : ∑ k ∈ columnas π t h z, qPaso π t h z k = 1) :
    firmadoPaso 4 3 m b ρ π t h z - compensada m b ρ π t h z =
    ∑ k ∈ columnas π t h z, qPaso π t h z k *
      (truncPaso 4 (rPaso 3 m b ρ π t h z k) - truncPaso 4 (rPaso 2 m b ρ π t h z k) -
        (rPaso 3 m b ρ π t h z k - rPaso 2 m b ρ π t h z k)) := by
  have hs : (∑ k ∈ columnas π t h z, qPaso π t h z k * tercerTermino m b ρ π t z) =
      tercerTermino m b ρ π t z := by rw [← sum_mul,hq,one_mul]
  unfold compensada firmadoPaso
  rw [← hs, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold rPaso tercerTermino
  ring

theorem restoDeriva {x y u A B : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : |x| ≤ A*u) (hy : |y| ≤ A*u) (hz : |x-y| ≤ B*u^3) :
    |truncPaso 4 x - truncPaso 4 y - (x-y)| ≤ B * (A + A^2/2) * u^4 := by
  have hi : |x+y| ≤ A*u+A*u := (abs_add_le _ _).trans (add_le_add hx hy)
  have hj : |x*x + x*y + y*y| ≤ A*u*(A*u)+A*u*(A*u)+A*u*(A*u) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    all_goals rw [abs_mul]; gcongr
  rw [cubicoPaso,cubicoPaso, show x+x^2/2+x^3/6-(y+y^2/2+y^3/6)-(x-y) =
    (x-y)*((x+y)/2 + (x*x+x*y+y*y)/6) by ring,abs_mul]
  have hl : |(x+y)/2 + (x*x+x*y+y*y)/6| ≤ (A + A^2/2)*u := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<6)]
    have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu hu') (sq_nonneg A)
    linarith only [hi,hj,h2]
  calc
    _ ≤ B*u^3 * ((A + A^2/2)*u) := mul_le_mul hz hl (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem errorDeriva (hL : VariacionLocal) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      |firmadoPaso 4 3 m b ρ π t h z - compensada m b ρ π t h z| ≤ C/(n:ℝ)^4 := by
  obtain ⟨K,_,ρ₁,hK,hρ₁,h₁⟩ := insercionPaso 2 hb hb1
  obtain ⟨A,ρ₂,hA,hρ₂,h₂⟩ := cola hb hb1 (show 2 ≤ (3:ℕ) by decide)
  obtain ⟨D,ρ₃,hD,hρ₃,h₃⟩ := hL b hb hb1
  let R := K+D+(A+A)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨(A+A)*(R+R^2/2),min ρ₁ (min ρ₂ ρ₃),by positivity,lt_min hρ₁ (lt_min hρ₂ hρ₃),?_⟩
  intro ρ hρ hρ'
  obtain ⟨hp₁,hp₂,hp₃⟩ := (show ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ by simpa only [le_min_iff] using hρ')
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ hp₁
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ hp₂
  obtain ⟨m₃,hm₃⟩ := h₃ ρ hρ hp₃
  refine ⟨m₁+m₂+m₃,fun m hm => ?_⟩
  obtain ⟨N₁,hN₁⟩ := hm₁ m (by omega)
  obtain ⟨N₂,hN₂⟩ := hm₂ m (by omega)
  obtain ⟨N₃,hN₃⟩ := hm₃ m (by omega)
  obtain ⟨N₄,hN₄⟩ := saltoPequeno hρ
  refine ⟨N₁+N₂+N₃+N₄,?_⟩
  intro n hn hp π t ht hs z hz hd
  obtain ⟨he,hi⟩ := hN₁ n (by omega) hp π t ht hs z hz hd
  have hv := hN₃ n (by omega) hp π t ht hs z hz hd
  have hc := hN₂ n (by omega) hp π
  have hc₀ := hc t hs.le z hz (by linarith only [hd,hρ])
  let u := (n:ℝ)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp : (1:ℝ) ≤ n)
  rw [deriva m b ρ π t ht z he,div_eq_mul_inv,← inv_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul ((A+A)* _ * _), ← he, sum_mul]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hq,_,hi'⟩ := hi k hk
  obtain ⟨hy,hy'⟩ := hija ht hz hd (hN₄ n (by omega) hp) hk
  have hc₁ := hc _ hs _ hy hy'
  have h2 : |rPaso 2 m b ρ π t ht z k| ≤ (K+D)*u := by
    unfold u
    rw [← div_eq_mul_inv,add_div]
    have ha := abs_sub_le (rPaso 2 m b ρ π t ht z k) (dPaso π t ht z k) 0
    simp only [sub_zero] at ha
    exact ha.trans (add_le_add hi' (hv k hk))
  have hz' : |rPaso 3 m b ρ π t ht z k - rPaso 2 m b ρ π t ht z k| ≤ (A+A)*u^3 := by
    unfold rPaso u
    rw [sub_sub_sub_cancel_right,sub_sub_sub_comm,inv_pow,← div_eq_mul_inv,add_div]
    exact (abs_sub _ _).trans (add_le_add hc₁ hc₀)
  have h3 : |rPaso 3 m b ρ π t ht z k| ≤ R*u := by
    have hq₃ : (A+A)*u^3 ≤ (A+A)*u :=
      mul_le_mul_of_nonneg_left (show u^3 ≤ u by
        calc
          u^3 = u^2*u := by ring
          _ ≤ 1*u := mul_le_mul_of_nonneg_right (pow_le_one₀ hu hu') hu
          _ = u := one_mul _) (by positivity)
    rw [show R*u = (A+A)*u+(K+D)*u by unfold R; ring]
    have ha := abs_sub_le (rPaso 3 m b ρ π t ht z k) (rPaso 2 m b ρ π t ht z k) 0
    simp only [sub_zero] at ha
    exact ha.trans (add_le_add (hz'.trans hq₃) h2)
  rw [abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left (restoDeriva hu hu' hR (by positivity) h3
    (h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hu)) hz') hq.le

def lecturaComun {n : ℕ} (u : Bool) (m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ)
    (h : t < n) (z : Posicion n) :=
  if u then compensada m b ρ π t h z else firmadoPaso 4 3 m b ρ π t h z

def PruebaComun (u : Bool) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m 3 n) b ρ).F π) t z →
        (procesoFisico Λlazos m 3 n).desvio π t z < ρ →
        |lecturaComun u m b ρ π t h z| ≤ C / (n:ℝ)^4


def FilaComun := PruebaComun true

theorem cambiaComun (hL : VariacionLocal) {u : Bool}
    (h : PruebaComun u) : PruebaComun (!u) := by
  intro b hb hb1
  obtain ⟨K,ρ₁,hK,hρ₁,h₁⟩ := errorDeriva hL hb hb1
  obtain ⟨ρ₂,hρ₂,h₂⟩ := h b hb hb1
  refine ⟨min ρ₁ ρ₂,lt_min hρ₁ hρ₂,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ (hρ'.trans (min_le_right _ _))
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₁ m (le_of_max_le_left hm)
  obtain ⟨C,hC,N₂,hN₂⟩ := hm₂ m (le_of_max_le_right hm)
  refine ⟨K+C,by positivity,N₁+N₂,?_⟩
  intro n hn hp π t ht hs z hz hh hd
  have hr := hN₁ n (by omega) hp π t ht hs z hz hd
  have hf := hN₂ n (by omega) hp π t ht hs z hz hh hd
  rw [add_div]
  rw [abs_le] at hr hf ⊢
  cases u <;> simp only [lecturaComun,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false] at hf ⊢ <;> constructor <;> linarith only [hr.1,hr.2,hf.1,hf.2]


theorem comunIff (hL : VariacionLocal) : FilaFirmada 3 ↔ FilaComun :=
  ⟨cambiaComun hL (u:=false),cambiaComun hL (u:=true)⟩

end
end ReinasTasas
