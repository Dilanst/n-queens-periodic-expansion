import ReinasTaylor.EnunciadosCentro
import ReinasTaylor.Borde
import ReinasTaylor.DosLados
import ReinasTaylor.Red

namespace ReinasTaylor
open ReinasExistencia Set Finset

theorem borde : LeyBorde := bordeCon dosLados
theorem evalBorde : LeyEvalExt := evalCon borde
theorem cierreExtremos : LeyCierreExtremos := cierreCon evalBorde

/-- m es el número de muestras. El punto t+m/n es virtual, puede quedar
fuera del intervalo. El único campo que se evalúa allí es un polinomio. -/
theorem recintoCon (hmov : LeyMueve) (hs : LeySalto) : LeyRecinto := by
  intro p n m a b M F w hF hw hp hn hab t hat hta hbt htb
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ carga p w := sum_nonneg (fun _ _ => abs_nonneg _)
  have hM := hF.1.noNeg
  have hh : 0 ≤ carga p w * M / (n:ℝ)^(p+1) := by positivity
  cases m with
  | zero =>
    simp only [Nat.cast_zero,zero_div,add_zero] at hbt htb ⊢
    rw [range_zero,sum_empty,zero_div,zero_sub,abs_neg]
    apply (hmov hF hn w a b t le_rfl hab le_rfl (by linarith) hbt hta).trans
    have tmp := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ b-a+2 by linarith only [hab]) hh
    rw [one_mul] at tmp
    exact tmp.trans_eq (by ring)
  | succ m =>
    have fin : t+((m+1:ℕ):ℝ)/n = t+(m:ℝ)/n + 1/n := by
      rw [Nat.cast_add,Nat.cast_one,add_div,add_assoc]
    rw [fin] at hbt htb ⊢
    have hle : t + (m:ℝ)/n ≤ b := by linarith only [htb]
    have ht : t ≤ t+(m:ℝ)/n := le_add_of_nonneg_right (by positivity)
    have iz := evalBorde hF hn w a ⟨le_rfl,hab⟩ t ⟨hat,ht.trans hle⟩
      (by rw [abs_of_nonneg (sub_nonneg.mpr hat)]; exact hta)
    have dr := hmov hF hn w (t+(m:ℝ)/n) b (t+(m:ℝ)/n+1/n)
      (hat.trans ht) hle le_rfl (by linarith only [hbt]) hbt (by linarith)
    rw [hs hw hp hn] at dr
    have medio := eulerFinita (muestras F t n) hw hn (taylorLocal hF.1 hn t hat hle)
    simp only [muestras,Nat.cast_zero,zero_div,add_zero] at medio
    have id : aplica p n w (fun j => F j (t+(m:ℝ)/n) - F j t) =
        aplica p n w (fun j => F j (t+(m:ℝ)/n)) - aplica p n w (fun j => F j t) := by
      simp only [aplica,mul_sub,sub_div,sum_sub_distrib]
    rw [id] at medio
    have htam := mul_le_mul_of_nonneg_right
      (show (m:ℝ)/n ≤ b-a by linarith only [hat,hle]) hh
    have combina {A B C X Y Z R : ℝ} (h₁ : |A - (B-C)| ≤ (b-a)*R)
        (h₂ : |Y - (B+X)| ≤ R) (h₃ : |C-Z| ≤ R) :
        |A+X - (Y-Z)| ≤ (b-a+2)*R := by
      rw [abs_le] at h₁ h₂ h₃ ⊢
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
    rw [sum_range_succ,add_div]
    exact (combina (medio.trans htam) dr iz).trans_eq (by ring)

end ReinasTaylor
