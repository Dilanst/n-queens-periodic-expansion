import ReinasRecorte.Rectangulo
import ReinasRecorte.Interior
import ReinasRecorte.Malla

namespace ReinasRecorte
open Filter Topology ReinasInserta
open ReinasL2 ReinasOperador ReinasGanancia ReinasTaylor
noncomputable section
open scoped Classical
set_option maxHeartbeats 3800000

/-- Se fija un solo perfil y un solo paso de la serie antes de tomar los
    límites en n. La prueba de cuadratura se pide en núcleos Lipschitz
    simétricos, sin suponer el paso de la suma infinita al límite. -/
def MallaPerfil : Prop :=
  ∃ (P : Perfil) (hp : Fisico P) (K θ δ M C K₁ D v w : ℝ)
    (T : ℕ → Espacio →L[ℝ] Espacio) (y : ∀ n, LineasD n → Espacio)
    (z : ∀ n, LineasD n → Linea) (L : (Linea → Linea → ℝ) → ℝ) (b : ℕ → ℝ),
    ControlH P K ∧ 0 < δ ∧ δ ≤ 1 ∧ Piso P δ ∧ 0 < θ ∧ θ ≤ 1 ∧ θ*(1+6*K)^2 ≤ δ ∧
    0 ≤ M ∧ 0 ≤ C ∧
    (∀ᶠ n in atTop, ComparacionD n θ (1-θ) (1-θ*δ/2) M C K₁ (T n)
      (pasoD hp (1-θ) θ) (y n) (fun i => columnas P (z n i))) ∧
    (∀ᶠ n in atTop, ∀ f u v, PruebaD f u v →
       |muestreaD θ n (z n) f - (n:ℝ)*L f| ≤ D*(u+v)) ∧
    (∀ s, Tendsto (fun n => terminoD θ n s - (n:ℝ)*L (continuoD hp (1-θ) θ s))
       atTop (𝓝 (b s))) ∧ Tendsto (fun n => localD n - (n:ℝ)*v) atTop (𝓝 w)

theorem mallaLista (h : MallaPerfil) : MallaPares := by
  obtain ⟨P,hp,K,θ,δ,M,C,K₁,D,v,w,T,y,z,L,b,hk,hδ,hδ',hd,hθ,hθ',hc,hM,hC,ht,hq,hs,hl⟩ := h
  obtain ⟨ha,hρ,hu⟩ := pasoConBrecha hp hk hδ hδ' hd hθ hθ' hc
  have h₀ : 0 ≤ 1-θ := sub_nonneg.mpr hθ'
  have hf := cuadraturaContinua hp hk hθ.le hθ' h₀ ha hu z L hq
  exact mallaDesdeColumnas (p := fun s => L (continuoD hp (1-θ) θ s))
    hθ.le h₀ ha hρ hM hC ht hf hs hl

theorem transferenciaAbierta (hf : ExteriorAbierto) (hi : InteriorAbierto) :
    ReinasTasas.FilaComun ∧ ReinasTasas.IntegralTres :=
  ⟨antesDelCorte (exteriorListo hf), despuesDelCorte (interiorListo hi)⟩

/-- Reducción formal, con las tres hipótesis visibles en la firma. -/
theorem c2PorRecorte (hf : ExteriorAbierto) (hi : InteriorAbierto)
    (hm : MallaPerfil) : ReinasFila.Fisico.ObjetivoFinal :=
  c2PorInserciones (exteriorListo hf) (interiorListo hi) (mallaLista hm)

end
end ReinasRecorte
