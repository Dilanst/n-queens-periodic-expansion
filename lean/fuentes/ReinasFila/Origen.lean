import ReinasFila.OrigenMeta

namespace ReinasFila
open Filter Finset ReinasEnergia ReinasDiscrepancia
noncomputable section

/-- La especialización a un tamaño preserva el mismo coeficiente de F. -/
theorem trasladoFila : LeyTrasladoFila := by
  intro α lado x F hF U n h
  subst n
  exact hF U

/-- Las dos aplicaciones usan literalmente la misma ley, incluso si los
tableros se identificaron con Fin n por dos pruebas de tamaño distintas. -/
theorem origenEnTableros : LeyOrigenFila := by
  intro α lado x F T T₀ det M₂ J L hF h
  filter_upwards [h] with n hn
  obtain ⟨u,e,e₀,hd,hm,hx,hy,hj,h₀,h₁,h₂⟩ := hn
  exact ⟨u,masaFila (lado := lado) x (T n) e,masaFila (lado := lado) x (T₀ n) e₀,
    hd,hm,hx,hy,trasladoFila hF _ e,trasladoFila hF _ e₀,hj,h₀,h₁,h₂⟩

theorem arranqueFila : LeyArranqueFila := by
  intro α lado x F T T₀ det M₂ J L hF h
  exact origenTC (origenEnTableros hF h)

/-- Control de uso con la firma desarrollada de la biblioteca de grafos.
No se requiere importar esa biblioteca para comprobar este paso. -/
example {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α} {det M₂ : ℕ → ℝ} {J L : CampoRaiz}
    (hp : ∀ (U : α) (s : ℝ) (p : Fin (lado U) → Fin (lado U) → ℝ),
      (∀ i j, x U i j = s * p i j) →
      F 0 U = -(3 / 2) * (s * ∑ i, s * ∑ j, (p i j) ^ 2))
    (h : OrigenFisicoFila lado x T T₀ det M₂ J L) :
    InicioTC det M₂ (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J L :=
  origenEnTableros (lado := lado) (x := x) (F := F) hp h

end
end ReinasFila
