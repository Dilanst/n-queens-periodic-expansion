import ReinasTramo.PerfilDisco

namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {n : ℕ}

/-- Cada átomo de cuatro líneas aporta su peso a una sola fila.
Las vacantes oblicuas no cuentan en esa suma. -/
theorem masaCelda (hn : 128 ≤ n) (t : ℝ) (ht : |t| ≤ radioT bajo alto) :
    (∑ a : Ind n (raiz n), if (inc n (raiz n) a).card = 4 then
      familiaRaiz n t a else 0) = (n:ℝ) := by
  let S (a : Ind n (raiz n)) := enumera (atomos n (raiz n)) a
  have hf (i : Fin n) :
      (∑ a : Ind n (raiz n), if i.val ∈ S a then familiaRaiz n t a else 0) = 1 := by
    have hi : i.val ∈ raiz n := memRaiz.mpr (by omega)
    obtain ⟨j,hj⟩ := enum_ex hi
    have h := (existeEscalaDisco hn t ht).1.eq j (mem_univ _)
    rw [sum_filter] at h
    simpa only [reduce_mem,hj,S] using h
  have ha (a : Ind n (raiz n)) :
      (if (inc n (raiz n) a).card = 4 then familiaRaiz n t a else 0) =
        ∑ i : Fin n, if i.val ∈ S a then familiaRaiz n t a else 0 := by
    have hcard : (inc n (raiz n) a).card = (S a).card := by
      have he := congrArg card (original n (raiz n) a)
      rw [card_image_of_injective _ (enum_iny _)] at he
      exact he
    rw [hcard]
    have hs : S a ∈ atomos n (raiz n) := enum_mem _ a
    rcases (memAtomo.mp hs).2 with ⟨u,v,he⟩ | ⟨k,hk,_,he⟩
    · rw [he,cardCuatro,if_pos rfl]
      simp only [filasOriginales,sum_ite_eq',mem_univ,if_true]
    · rw [he,card_singleton,if_neg (by decide)]
      symm
      apply sum_eq_zero
      intro i _
      exact if_neg (fun h => by have h' := mem_singleton.mp h; omega)
  rw [sum_congr rfl (fun a _ => ha a),sum_comm,sum_congr rfl (fun i _ => hf i)]
  simp

end
end ReinasTramo
