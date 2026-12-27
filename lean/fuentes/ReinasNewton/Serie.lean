import ReinasNewton.ColaFija
import ReinasNewton.Congelada
import ReinasNewton.FirmeTasa
import ReinasNewton.Fuente
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem inicioFijo : LeyInicioFijo := by
  intro n hn Y
  have h := restaResolvente hn (Y 0) 0 0
  rw [sub_self,sub_self] at h
  have he : (fun j => taylorExp 1 (ramaFija Y 0 j) - 1 - ramaFija Y 0 j) = 0 := by
    ext j
    simp [ramaFija,taylorExp,sum_range_succ]
  funext i
  rw [ramaFija,he,← h]
  simp only [Pi.zero_apply,sub_zero,Pi.sub_apply]

theorem serieFija : LeySerieFija := by
  intro F hf hg r
  obtain ⟨N,hN,h⟩ := fuerte hf hg
  obtain ⟨A,hA,ha⟩ := h 0
  have hu (n : ℕ) (hn : N ≤ n) (Y) (hy : Trayecto F n Y)
      (x : Tabla n) (hx : Exacta x) (he : x.r = x.c) (i : Indice n) :
      |levanta x i - Y 0 i| ≤ A/(n:ℝ)^2 := by
    rw [abs_sub_comm]
    exact (ha n hn Y hy x hx he i).1
  induction r with
  | zero =>
    refine ⟨A,N,hA,hN,?_⟩
    intro n hn Y hy x hx he i
    rw [ramaFija,Pi.zero_apply,sub_zero]
    exact hu n hn Y hy x hx he i
  | succ r ih =>
    obtain ⟨C,m,hC,_,hc⟩ := ih
    obtain ⟨B,l,hB,hb⟩ := siguienteCola r hA hC
    obtain ⟨L,U,_,hl,ht,_,hw⟩ := fuenteFisica hf hg
    refine ⟨8*tasa L U*(U*B),max N (max m l),by unfold tasa; positivity,
      hN.trans (le_max_left _ _),?_⟩
    intro n hn Y hy x hx he i
    obtain ⟨h₁,h₂,h₃⟩ := (show N ≤ n ∧ m ≤ n ∧ l ≤ n by simpa only [max_le_iff] using hn)
    have hp : 0 < n := by omega
    have hband := (hw n hp Y hy).2
    let f (j : Indice n) := colaExp (levanta x j - Y 0 j)
    let g (j : Indice n) := taylorExp (r+1) (ramaFija Y r j) - 1 - ramaFija Y r j
    have hfg (j : Indice n) : |f j - g j| ≤ B/(n:ℝ)^(2*(r+1+1)) :=
      hb n h₃ hp _ _ (hu n h₁ Y hy x hx he j) (hc n h₂ Y hy x hx he j)
    have heq : levanta x i - Y 0 i = Y 1 i - Y 0 i - resolvente (Y 0) f i :=
      identidadCongelada hp hy hx i
    have hrest := diferenciaResolvente (y:=Y 0) hp hl ht (by positivity)
      (fun j => (hband j).1) hfg i
    rw [heq,ramaFija,sub_sub_sub_cancel_left,abs_sub_comm]
    rw [← mul_div_assoc,← mul_div_assoc] at hrest
    exact hrest

end
end ReinasNewton
