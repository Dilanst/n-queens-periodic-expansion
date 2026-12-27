import ReinasMomentos.EquilibrioMeta
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


/-- La misma fuente del continuo se resuelve sobre la métrica de la tabla exacta. -/
def pasoReal (X : ∀ n, Tabla n) (Y : Caminos) (n : ℕ) :=
  adjunta (quieta X) n (fuente (inicial Y n))

def campoReal (X : ∀ n, Tabla n) (Y : Caminos) (n : ℕ) (i : Indice n) :=
  (n:ℝ)^2 * pasoReal X Y n i

theorem moverGram {u v f w z : Indice n → ℝ}
    (hu : GramFirme w f u) (hv : GramFirme z f v) :
    GramFirme z (fun i => (z i - w i)*u i) (u-v) := by
  refine ⟨(espacioNewton n).sub_mem hu.1 hv.1,?_⟩
  intro t ht
  simp only [Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib,← mul_assoc]
  rw [hv.2 t ht,hu.2 t ht]

theorem uniformeMovimiento {F : Perfil} (hf : Fisico F) (hg : Normal F) :
    ∃ N : ℕ, ∃ B D : ℝ, 1 ≤ B ∧ 0 ≤ D ∧
    ∀ n ≥ N, 0 < n → ∀ (X : ∀ n, Tabla n) (Y : Caminos),
    Exacta (X n) → (X n).r = (X n).c → Trayecto F n (Y n) →
    ∀ i, |inicial Y n i| ≤ B ∧ |inicial (quieta X) n i| ≤ B ∧
      |inicial Y n i - inicial (quieta X) n i| ≤ D / (n:ℝ)^2 ∧
      |campoEscalado Y n i| ≤ B ∧ |campoReal X Y n i| ≤ B ∧
      |campoEscalado Y n i - campoReal X Y n i| ≤ D / (n:ℝ)^2 := by
  obtain ⟨N,_,h⟩ := fuerte hf hg
  obtain ⟨C,hC,hN⟩ := h 0
  obtain ⟨L,U,A,hl,hu,ha,hF⟩ := fuenteFisica hf hg
  let I := 8*tasa L U*A
  let J := 8*tasa bajo alto*A
  let D := alto*Real.exp 1*C
  let E := 8*tasa bajo alto*(D*I)
  have hlo := bajoPos
  have hhi := altoPos
  have hi : 0 ≤ I := by unfold I tasa; positivity
  have hj : 0 ≤ J := by unfold J tasa; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have he : 0 ≤ E := by unfold E tasa; positivity
  refine ⟨N,1+U+alto+I+J,D+E,by linarith,by positivity,?_⟩
  intro n hn hp X Y hx hr hy i
  have hn' : 0 < (n:ℝ)^2 := by positivity
  let z := inicial (quieta X) n
  let w := inicial Y n
  let u := Y n 1 - Y n 0
  let v := pasoReal X Y n
  have hz : ∀ j, z j ∈ Set.Icc bajo alto := bandaLevanta hx
  obtain ⟨gu,hb⟩ := hF n hp (Y n) hy
  have gv : GramFirme z (fuente w) v := gramAdjunta hp (quieta X) _
  have hz' (j) : |z j - w j| ≤ D/(n:ℝ)^2 := by
    obtain ⟨h₁,h₂⟩ := hN n hn (Y n) hy (X n) hx hr j
    simpa only [← mul_div_assoc,D, Nat.zero_add, pow_one, z,w,inicial,quieta] using
      amplio (bandaLevanta hx j) h₁ (h₂.trans (by norm_num))
  have hu' (j) : |u j| ≤ I/(n:ℝ)^2 := (hb j).2.2
  have hv' : |v i| ≤ J/(n:ℝ)^2 := by
    simpa only [J,mul_div_assoc] using
      firme hp hlo hhi (div_nonneg ha hn'.le) hz (fun j => (hb j).2.1) gv i
  have hrem (j) : |(z j - w j) * u j| ≤ D/(n:ℝ)^2*(I/(n:ℝ)^2) := by
    rw [abs_mul]
    exact mul_le_mul (hz' j) (hu' j) (abs_nonneg _) (by positivity)
  have hdiff := firme hp hlo hhi (by positivity) hz hrem (moverGram gu gv) i
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [inicial,abs_of_pos (Real.exp_pos _)]
    exact (hb i).1.2.trans (by linarith)
  · rw [inicial,abs_of_pos (Real.exp_pos _)]
    exact (hz i).2.trans (by linarith)
  · rw [abs_sub_comm]
    exact (hz' i).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right he) hn'.le)
  · change |(n:ℝ)^2*u i| ≤ _
    rw [abs_mul,abs_of_pos hn']
    exact ((le_div_iff₀' hn').mp (hu' i)).trans (by linarith)
  · change |(n:ℝ)^2*v i| ≤ _
    rw [abs_mul,abs_of_pos hn']
    exact ((le_div_iff₀' hn').mp hv').trans (by linarith)
  · change |(n:ℝ)^2*u i-(n:ℝ)^2*v i| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos hn']
    refine (mul_le_mul_of_nonneg_left hdiff hn'.le).trans ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_add_of_nonneg_left hd) hn'.le)
    unfold E
    field_simp
    ring

end
end ReinasMomentos
