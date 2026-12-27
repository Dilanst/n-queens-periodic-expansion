import ReinasTaylor.Cadenas
import ReinasTaylor.Afin
import ReinasTaylor.Suave

namespace ReinasTaylor
open Set

theorem constante (a b e : ℝ) (p : ℕ) : Suave a b p |e| (fun _ => e) := by
  have hh (z : ℝ) : Cero a b |z| (fun _ => z) := by
    refine ⟨abs_nonneg _, fun _ _ => le_rfl, ?_⟩
    intro x _ y _
    simp only [sub_self, abs_zero]
    positivity
  induction p generalizing e with
  | zero => exact hh e
  | succ p ih =>
    have h : |(0:ℝ)| ≤ |e| := by rw [abs_zero]; exact abs_nonneg _
    exact ⟨hh e, fun _ => 0, fun x _ => fija a b e x, aumenta (ih 0) h⟩

theorem sobreRama {a b B S s t : ℝ} {p : ℕ} {f : ℝ → ℝ}
    (h : Rama a b p B S f s t) (hS : 1 ≤ S) :
    Suave a b p (S^(p+1)*B) (fun z => f (s*z+t)) := by
  obtain ⟨hs,l,r,hf,hi⟩ := h
  exact afinSuave (traza hf) hS hs hi

theorem pesoFisico : LeyDensidad := by
  intro p a b B S P L h
  have ax := productoSuave (sobreRama h.fila h.escala) (sobreRama h.columna h.escala)
  have ob := productoSuave (sobreRama h.resta h.escala) (sobreRama h.suma h.escala)
  have h₁ : ∀ z : ℝ, L.sx*z+L.tx-(L.sy*z+L.ty) = (L.sx-L.sy)*z+(L.tx-L.ty) := by
    intro z
    ring
  have h₂ : ∀ z : ℝ, L.sx*z+L.tx+(L.sy*z+L.ty) = (L.sx+L.sy)*z+(L.tx+L.ty) := by
    intro z
    ring
  unfold densidad
  simp only [h₁,h₂]
  exact productoSuave ax ob

theorem kernelFisico : LeyCruce := by
  intro p a b B S P L h activo e
  cases activo with
  | true => exact sumaSuave (pesoFisico h) (constante a b e p)
  | false =>
    have hn : |(0:ℝ)| ≤ precio p B S := by
      rw [abs_zero]
      exact (baseSuave (pesoFisico h)).1
    exact sumaSuave (aumenta (constante a b 0 p) hn) (constante a b e p)

theorem uniforme {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : Suave a b p B f) : Uniforme p a b B f := by
  obtain ⟨F,h0,h1,ha⟩ := construccion hab h
  exact ⟨F,h0,h1,ha,fun _ _ hn => taylorLocal ha.1 hn⟩

theorem fisica : LeyFisica := by
  intro p a b B S P L h
  exact ⟨uniforme h.intervalo (pesoFisico h),
    fun activo e => uniforme h.intervalo (kernelFisico h activo e)⟩

end ReinasTaylor
