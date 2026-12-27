import ReinasMomentos.BandasFisicaMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000

open ReinasEquilibrio ReinasAnaliticas

theorem saltoMitad : LeySaltoMitad := by
  intro L R
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro n
    simp only [precioMitad,Nat.add_mod_right]
  · intro h
    have he := h 0
    norm_num [precioMitad] at he
    linarith
  · intro h n
    simp only [precioMitad,h,sub_self,zero_mul]
  · intro y C
    constructor
    · simp [areaTres,areaPartida]
    · unfold bordeTres bordePartido
      ring

theorem cruzCompleta : LeyCruzCompleta := by
  intro P X Y hf hg hx I J M h A L R hi hj
  obtain ⟨t,ha,hm,h₂,h₃⟩ :=
    parCruz hf hg (Y:=Y) (fun n hn => (hx n hn).2.2) h hi hj
  have hv (n : ℕ) (hn : 128 ≤ n) :
      GramFirme (inicial (quieta X) n) (fuenteDos X n) (respuestaDos X n) :=
    gramAdjunta (by omega) (quieta X) _
  refine ⟨t,ha,?_⟩
  intro b h₀ h₁ c
  refine ⟨corteCuadrado hf hg hx hv _ b hm h₀ h₁,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro n
    exact congrArg (fun x => x + b 0 n) (h₂ n)
  · intro n
    change dosTerminos (mitadCoef L R) (coefS t 0) 3 n + b 1 n = _
    rw [h₃,zero_add]

end
end ReinasMomentos
