import ReinasNudos.Ensamble
import ReinasNudos.Centro
import ReinasNudos.Unicidad

/-! Especialización de la transferencia gamma a la rama física de Newton. -/
namespace ReinasNudos.Fisica
open ReinasFisica ReinasFisica.Newton ReinasFisica.Fisico ReinasFisica.Coordenadas
open ReinasCatalogo ReinasCatalogo.Masa ReinasExtraccion
open Finset Filter Metric
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 2700

variable {s : ℕ} {C γ δ ρ c : ℝ} {T : Finset (Sit s)}
    {M : Fin s → Fin s → ℝ} {ζ b a R : ℝ}

/-- Dos obligaciones espectrales sobre el bloque explícito. -/
def Pendiente (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
    (C γ ζ c δ b a R ρ : ℝ) : Prop :=
  ∀ (hM : Newton.Datos M C γ) (hr : Radios C γ c δ) (hc : c ≤ 1/2)
      (u v : Campo s) (h : Centro.Campos M u v c δ),
    ∃ (ho : ∀ x ∈ ball (0:E s) (c*s), ‖Disco.sim x (Centro.bloque M u v x)‖ ≤ ρ)
      (L : Paso.Logaritmo (Centro.paquete hM hr hc h ho) b a R),
      (fun z => Complex.exp (L.F 0 z)) = ReinasDiscos.Ancla.raiz M ∧
      ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
        (fun z => Complex.exp (L.F (borra U) z)) =
          ReinasDiscos.Ancla.raiz (Vivos.matriz M u v hu)

/-- Se pueden contraer a la vez la bola de prescripciones y la de los
campos, aunque la transferencia anterior sólo reduzca la primera. -/
theorem radios {w : ℝ} (hr : Radios C γ c δ) (hw : 0 < w) (hw' : w ≤ 1) :
    Radios C γ (w*c) (w*δ) := by
  refine ⟨mul_pos hw hr.c0,(mul_le_of_le_one_left hr.c0.le hw').trans hr.c1,
    mul_pos hw hr.d0,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.d0.le hw') (by norm_num :
      (0 : ℝ) ≤ 4)).trans hr.d1
  · convert mul_le_mul_of_nonneg_left hr.mueve hw.le using 1 <;> ring
  · have h := (mul_le_mul_of_nonneg_left hr.contrae hw.le).trans
      (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 1/2) hw')
    convert h using 1
    ring

theorem identifica {δ₀ : ℝ} (hM : Newton.Datos M C γ) (hr : Radios C γ c δ)
    (hc : c ≤ 1/2) (hz : ζ ≤ c) (hp : Pendiente T M C γ ζ c δ b a R ρ) :
    Paso.Datos T M ζ c δ₀ b a R (Centro.coste C) ρ := by
  obtain ⟨u,v,h⟩ := Centro.elige hM hr
  obtain ⟨ho,L,h0,hU⟩ := hp hM hr hc u v h
  intro u' v' h'
  refine ⟨Centro.paquete hM hr hc h ho,L,⟨h0,Centro.inicio hM.pos h⟩,?_⟩
  intro U ht hu hh
  have hlt := hh.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
  obtain ⟨hf,hg⟩ := h.balance U hu hlt
  obtain ⟨hp',hq⟩ := h'.balance U hu hlt
  have hij := Unicidad.menor hu (fun i j => (hM.entrada i j).1) hf hg hp' hq
  rw [← hij]
  exact ⟨hU U ht hu hh,Centro.menor h hu hlt⟩

theorem transferencia {C₀ σ : ℝ} (hC : 1 ≤ C₀) (hs : σ < 1) :
    ∃ b a R c δ : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧ a < R ∧ 1-b ≤ R-1 ∧
      R * (1-(1-σ)/2) < 1 ∧ Radios C₀ (1-σ) c δ ∧ c ≤ 1/2 ∧
    ∀ w : ℝ, 0 < w → w ≤ 1 → Radios C₀ (1-σ) (w*c) (w*δ) ∧
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ) (ζ : ℝ), ζ ≤ w*c → ReinasNexos.Escala.Equilibrio T C₀ σ M u v →
        Pendiente T M C₀ (1-σ) ζ (w*c) (w*δ) b a R (1-(1-σ)/2) → Matriz.DesdeCuatro →
          ReinasFisica.Enlace.Fisica T M C₀ σ ζ B d ∧ ReinasRetorno.Menores.HayCarta T M ζ B d := by
  obtain ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,h⟩ := Paso.transferencia hC hs
  refine ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,?_⟩
  intro w hw hw'
  have hr' := radios hr hw hw'
  have htc := mul_le_of_le_one_left hr.c0.le hw'
  obtain ⟨_,hp⟩ := h _ hr'.c0 htc
  have hc' : 1 ≤ Centro.coste C₀ := by
    unfold Centro.coste
    have hC' := zero_lt_one.trans_le hC
    linarith [mul_pos hC' (Real.exp_pos 1)]
  obtain ⟨B,d,hB,hd,hf⟩ := hp (Centro.coste C₀) (1-(1-σ)/2) hc' hg
  refine ⟨hr',B,d,hB,hd,?_⟩
  filter_upwards [hf] with s hv
  intro T M u v ζ hz he h1 h2
  exact hv T M u v ζ hz he (identifica (Fisico.deClase he hs) hr' (htc.trans hc) hz h1) h2

end
end ReinasNudos.Fisica
