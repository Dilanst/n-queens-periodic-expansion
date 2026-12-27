import ReinasTaylor.EnunciadosCierre
import ReinasTaylor.Fijo
import ReinasTaylor.Paso
import ReinasTaylor.Seleccion
import ReinasTaylor.Transversal

namespace ReinasTaylor
open Set

theorem gana : LeyGana := by
  intro a b B f h
  exact paso h.1 (fun x hx => seleccion (toca h x hx))

theorem aporte : LeyAporte := by
  intro a b B f h
  induction h with
  | extremo h => exact h
  | interior hb hu hv hs hw us vs an cw cg lg dg =>
    exact fijo hb hu hv hs hw us vs an cw cg lg dg
  | suma hf hg ih jh =>
    exact sumaSuave (p := 0) ih jh
  | mayor hf h ih =>
    exact aumenta (p := 0) ih h

/-- La constante nueva no usa derivadas del factor de orden máximo,
ni la derivada de una extensión por fuera de la pieza. -/
theorem anterior : LeyAnterior := by
  intro a b B p
  have subir : B ≤ 2*B → ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 2*B :=
    fun h _ hx => hx.trans h
  induction p with
  | zero =>
    intro f hB h
    rw [Anterior] at h
    have hA : Aproxima a b B f := by
      refine ⟨hB,?_⟩
      intro ε he
      obtain ⟨F,G,hF,hG,hc⟩ := h.2 ε he
      exact ⟨F,G,hF,aporte hG,hc⟩
    obtain ⟨g,dg,cg⟩ := gana hA
    rw [Trazas]
    exact ⟨fun x hx => subir (by linarith) (h.1 x hx),g,dg,cg⟩
  | succ p ih =>
    intro f hB h
    rw [Anterior] at h
    obtain ⟨hf,g,hg,hr⟩ := h
    rw [Trazas]
    exact ⟨fun x hx => subir (by linarith) (hf x hx),g,hg,ih hB hr⟩

theorem anteriorMargen : LeyAnteriorMargen := by
  intro a b B S U p f I s t σ hb hs h
  obtain ⟨l,r,hI,hsep,he,hmap⟩ := h
  exact ⟨hs,l,r,anterior hb hI,hsep,he,hmap⟩

end ReinasTaylor
