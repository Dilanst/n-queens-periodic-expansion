import ReinasLimites.TramosCuboMeta
import ReinasLimites.Tramos
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem regularMul {f g : ℝ → ℝ → ℝ → ℝ} (hf : regular f) (hg : regular g) :
    regular (fun z u v => f z u v * g z u v) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨combina B D,combinaNoNeg hB hD,?_⟩
  intro u hu v hv
  obtain ⟨a,b,c⟩ := hf u hu v hv
  obtain ⟨d,e,i⟩ := hg u hu v hv
  exact ⟨tramoMul a d,tramoMul b e,tramoMul c i⟩

theorem ladoQuieto {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : lado 0 t :=
  fun x _ => by simpa only [zero_mul,zero_add] using h

theorem ladoIdentidad : lado 1 0 :=
  fun x hx => by simpa only [one_mul,add_zero] using hx

theorem interpolaPunto {z u a : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (1-z)*u+a*z ∈ Set.Icc (0:ℝ) 1 := by
  have h := sub_nonneg.mpr hz.2
  refine ⟨add_nonneg (mul_nonneg h hu.1) (mul_nonneg ha.1 hz.1),?_⟩
  have h₁ := mul_le_of_le_one_right h hu.2
  have h₂ := mul_le_of_le_one_left hz.1 ha.2
  linarith only [h₁,h₂]

theorem ladoHacia {u a : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : lado (a-u) u := by
  intro z hz
  rw [show (a-u)*z+u=(1-z)*u+a*z by ring]
  exact interpolaPunto hz hu ha

theorem ladoDentro {z a : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : lado (1-z) (a*z) :=
  fun _ hu => interpolaPunto hz hu ha

theorem puntoRegular {P : Perfil} (hp : Fisico P) {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) : regular (punto P a b) := by
  obtain ⟨B,hB,h⟩ := fisicoTramo hp
  refine ⟨B,hB,?_⟩
  intro u hu v hv
  refine ⟨?_,?_,?_⟩
  · have eq (x c w : ℝ) : (c-w)*x+w = (1-x)*w+c*x := by ring
    simpa only [punto,eq] using h (ladoHacia hu ha) (ladoHacia hv hb)
  · simpa only [punto,zero_mul,zero_add] using
      h (ladoDentro hu ha) (ladoQuieto (interpolaPunto hu hv hb))
  · simpa only [punto,zero_mul,zero_add] using
      h (ladoQuieto (interpolaPunto hu hv ha)) (ladoDentro hu hb)

theorem axialRegular {P : Perfil} (hp : Fisico P) :
    regular (fun z u _ => pesoR P z u) ∧ regular (fun z _ v => pesoR P z v) ∧
    regular (fun _ u v => pesoR P v u) := by
  obtain ⟨B,hB,h⟩ := fisicoTramo hp
  have hL (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      tramo B (fun x => pesoR P x u) := by
    simpa only [one_mul,add_zero,zero_mul,zero_add] using h ladoIdentidad (ladoQuieto hu)
  have hR (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      tramo B (fun x => pesoR P u x) := by
    simpa only [one_mul,add_zero,zero_mul,zero_add] using h (ladoQuieto hu) ladoIdentidad
  have hC (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      tramo B (fun _ => pesoR P u v) := by
    simpa only [zero_mul,zero_add] using h (ladoQuieto hu) (ladoQuieto hv)
  refine ⟨⟨B,hB,?_⟩,⟨B,hB,?_⟩,⟨B,hB,?_⟩⟩
  · intro u hu v hv
    exact ⟨hL u hu,hR u hu,hC u v hu hv⟩
  · intro u hu v hv
    exact ⟨hL v hv,hC u v hu hv,hR u hu⟩
  · intro u hu v hv
    exact ⟨hC v u hv hu,hR v hv,hL v hv⟩

end
end ReinasLimites
