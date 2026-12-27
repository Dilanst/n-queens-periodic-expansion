import ReinasTrayecto.RayleighMeta

namespace ReinasTrayecto
open ReinasMascara Finset
set_option maxHeartbeats 1800000

theorem rayleigh : LeyRayleigh := by
  intro r s a p g v
  have hcruce (i j : Fin r) : cruce a univ p i j =
      margen a (univ.filter (fun k => i ∈ a k)) p j := by
    rw [cruce,margen,filter_filter]
  have hfila (i : Fin r) : (∑ j, cruce a univ p i j * v j) =
      margen a univ (fun k => p k * lectura a v k) i := by
    simp_rw [hcruce]
    exact (parMargen (a:=a) (I:=univ.filter (fun k => i ∈ a k)) (J:=univ)
      (fun k _ => subset_univ (a k)) p v).symm
  have hforma : (∑ i, (∑ j, cruce a univ p i j * v j) * v i) = energia a univ p v := by
    simp_rw [hfila]
    rw [←parMargen (a:=a) (I:=univ) (J:=univ) (fun k _ => subset_univ (a k))
      (fun k => p k * lectura a v k) v]
    simp only [energia,pow_two,mul_assoc]
  let q := ∑ k, g k ^ 2
  have hproy : (∑ i, (∑ j, g i * g j / q * v j) * v i) = (∑ i, g i * v i)^2 / q := by
    calc
      _ = ∑ i, (g i * v i) * (∑ j, g j * v j) / q := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul,mul_sum,sum_div]
        refine sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by rw [←sum_div,←sum_mul,pow_two]
  simp only [add_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) hforma hproy

end ReinasTrayecto
