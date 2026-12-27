import ReinasTaylor.EnunciadosMargenes
import ReinasTaylor.Fisica

namespace ReinasTaylor
open Set

/-- En cada pieza se usa la identidad de margen únicamente en su intervalo.
El mismo coste cubre el desplazamiento cero de los ejes y el uno de las diagonales. -/
theorem margenesCon (h : LeyInv) : LeyMargenes := by
  have transferir {l r C : ℝ} (k : ℕ) :
      ∀ {f g : ℝ → ℝ}, Suave l r k C g → (∀ x ∈ Icc l r, f x = g x) →
        Trazas l r k C f := by
    induction k with
    | zero =>
      intro f g hg he
      rw [Suave] at hg
      rw [Trazas]
      refine ⟨hg.1, ?_, ?_⟩
      · intro x hx
        rw [he x hx]
        exact hg.2.1 x hx
      · intro x hx y hy
        rw [he y hy, he x hx]
        exact hg.2.2 x hx y hy
    | succ k ih =>
      intro f g hg he
      rw [Suave] at hg
      rw [Trazas]
      obtain ⟨hg0, d, hd, hs⟩ := hg
      refine ⟨?_, d, ?_, ih hs (fun _ _ => rfl)⟩
      · intro x hx
        rw [he x hx]
        exact hg0.2.1 x hx
      · intro x hx ε hε
        obtain ⟨δ, hδ, hab⟩ := hd x hx ε hε
        refine ⟨δ, hδ, ?_⟩
        intro y hy hxy
        rw [he y hy, he x hx]
        exact hab y hy hxy
  intro p a b B S U P I L hm
  have rama {f J : ℝ → ℝ} {s t σ : ℝ} (m : Margen a b p B S U f J s t σ)
      (hσ : |σ| ≤ 1) :
      0 ≤ costeInv (B+1) U p ∧ Rama a b p (costeInv (B+1) U p) S f s t := by
    obtain ⟨hs, l, r, hJ, hsep, he, him⟩ := m
    have den := sumaSuave (traza hJ) (constante l r σ p)
    have hinv := h (aumenta den (add_le_add (le_refl B) hσ)) hsep
    exact ⟨(baseSuave hinv).1, hs, l, r, transferir p hinv he, him⟩
  obtain ⟨hc, hf⟩ := rama hm.fila (by simp)
  exact ⟨hm.intervalo, hc, hm.escala, hf, (rama hm.columna (by simp)).2,
    (rama hm.resta (by simp)).2, (rama hm.suma (by simp)).2⟩

end ReinasTaylor
