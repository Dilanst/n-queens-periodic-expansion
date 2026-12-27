import ReinasEnergia.MapaMeta
import Mathlib.Topology.UniformSpace.HeineCantor

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia ReinasOperador Set MeasureTheory
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

theorem mapaCota : LeyMapaCota := by
  intro B P h
  obtain ⟨K,hK⟩ := cotaMGeneral h.1 h.2.1 h.2.2.1 h.2.2.2
  have hc : ∀ t ∈ Icc (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 := fun _ h => h
  have hl : Lip 0 1 1 (fun t => t) := by intro x _ y _; rw [one_mul]
  exact ⟨K,(hK 0 1 (fun t => t) (fun t => t) hc hc hl hl).1,hK⟩

theorem mapaCont {l r B : ℝ} {f : ℝ → ℝ} (h : Cero l r B f) : ContinuousOn f (Icc l r) := by
  have hc : LipschitzOnWith ⟨B,h.1⟩ f (Icc l r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    exact h.2.2 y hy x hx
  exact hc.continuousOn

theorem mapaCampo {P : Perfil} {B : ℝ} (h : ControlPerfil B P) :
    ContinuousOn (fun z : ℝ × ℝ => campoM P z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hx : ContinuousOn Prod.fst S := continuous_fst.continuousOn
  have hy : ContinuousOn Prod.snd S := continuous_snd.continuousOn
  have hd : MapsTo (fun z : ℝ × ℝ => z.1 - z.2) S (Icc (-1) 1) := by
    rintro ⟨x,y⟩ ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
    dsimp at *
    exact ⟨by linarith,by linarith⟩
  have hs : MapsTo (fun z : ℝ × ℝ => z.1 + z.2) S (Icc 0 2) := by
    rintro ⟨x,y⟩ ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
    dsimp at *
    exact ⟨by linarith,by linarith⟩
  exact (((mapaCont h.1).comp hx (fun _ ht => ht.1)).mul
    ((mapaCont h.2.1).comp hy (fun _ ht => ht.2))).mul
    (((mapaCont h.2.2.1).comp (hx.sub hy) hd).mul ((mapaCont h.2.2.2).comp (hx.add hy) hs))

/-- Continuidad de las áreas sin dividir por la longitud del intervalo
móvil. El cambio a la variable normalizada mantiene el factor de longitud
incluso en las fibras reducidas a un punto. -/
theorem mapaContinua {a b : ℝ} {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hc : ContinuousOn G (Icc a b ×ˢ Icc 0 1))
    (hi : ∀ x ∈ Icc a b, ReinasTaylor.Integral (fun t => G (x,t)) (g x)) :
    ContinuousOn g (Icc a b) := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro y hy hyx
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply intCota (intResta (hi y hy) (hi x hx))
  intro t ht
  have hd : dist (y,t) (x,t) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hyx (by simpa using hδ)
  have := h (y,t) ⟨hy,ht⟩ (x,t) ⟨hx,ht⟩ hd
  rw [Real.dist_eq] at this
  exact this.le

/-- X e Y parametrizan sobre la casilla una cadena a lo largo de la
fibra. En cada parámetro fijo las pendientes tienen módulo a lo sumo uno. -/
theorem mapaTramo {P : Perfil} {B a b : ℝ} (hp : ControlPerfil B P)
    (u v : ℝ → ℝ) (X Y : ℝ → ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hx : Continuous (fun z : ℝ × ℝ => X z.1 z.2))
    (hy : Continuous (fun z : ℝ × ℝ => Y z.1 z.2))
    (orden : ∀ x ∈ Icc a b, u x ≤ v x)
    (dom : ∀ x ∈ Icc a b, ∀ y ∈ Icc (u x) (v x),
      X x y ∈ Icc (0:ℝ) 1 ∧ Y x y ∈ Icc (0:ℝ) 1)
    (lx : ∀ x, Lip (u x) (v x) 1 (X x))
    (ly : ∀ x, Lip (u x) (v x) 1 (Y x)) :
    ∃ g, (∀ x ∈ Icc a b, Area (u x) (v x) (fun y => campoM P (X x y) (Y x y)) (g x)) ∧
      ContinuousOn g (Icc a b) := by
  obtain ⟨K,hK,hm⟩ := mapaCota hp
  have h : ∀ x, ∃ z, x ∈ Icc a b →
      Area (u x) (v x) (fun y => campoM P (X x y) (Y x y)) z := by
    intro x
    by_cases hx' : x ∈ Icc a b
    · have h₀ := orden x hx'
      obtain ⟨F,_,dF⟩ := primitiva h₀ hK (hm _ _ (X x) (Y x)
        (fun y h => (dom x hx' y h).1) (fun y h => (dom x hx' y h).2) (lx x) (ly x)).2.2
      exact ⟨_,fun _ => primitivaArea dF ⟨le_rfl,h₀⟩ ⟨h₀,le_rfl⟩⟩
    · exact ⟨0,fun h' => (hx' h').elim⟩
  choose g hg using h
  let s (z : ℝ × ℝ) := u z.1 + (v z.1 - u z.1)*z.2
  let w (z : ℝ × ℝ) := (X z.1 (s z),Y z.1 (s z))
  have hs : Continuous s := (hu.comp continuous_fst).add
    (((hv.comp continuous_fst).sub (hu.comp continuous_fst)).mul continuous_snd)
  have hw : Continuous w := (hx.comp (continuous_fst.prodMk hs)).prodMk
    (hy.comp (continuous_fst.prodMk hs))
  have hw' : MapsTo w (Icc a b ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨x,t⟩ ⟨h₁,h₂⟩
    have ho := orden x h₁
    apply dom x h₁
    dsimp only [s]
    rw [add_comm]
    exact segmento ⟨le_rfl,ho⟩ ⟨ho,le_rfl⟩ t h₂
  exact ⟨g,hg,mapaContinua
      (((hv.comp continuous_fst).sub (hu.comp continuous_fst)).continuousOn.mul
         ((mapaCampo hp).comp hw.continuousOn hw')) hg⟩

end
end ReinasEnergia
