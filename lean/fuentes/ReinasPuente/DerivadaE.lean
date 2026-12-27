import ReinasPuente.SuaveMeta

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {n : ℕ}

/-- En el origen, el coeficiente de la tangente del átomo, cambiado de
signo, es la lectura del potencial de Poisson más uno en cada línea.
Una casilla lee cuatro unos, una vacante sólo uno. -/
theorem potencialDerivadaE (h : RegularEnRaiz n) :
    ∃ w : Fin (raiz n).card → ℝ, ∀ a : Ind n (raiz n),
      Real.log (familiaRaiz n 0 a) + ((inc n (raiz n) a).card : ℝ) =
        ReinasMascara.lectura (inc n (raiz n)) w a := by
  obtain ⟨w,hw⟩ := h.punto.self_of_nhds.estacion
  refine ⟨fun j => w j + 1,fun a => ?_⟩
  have ha : familiaRaiz n 0 a = Real.exp (ReinasMascara.lectura (inc n (raiz n)) w a) := by
    simpa using hw a
  rw [ha,Real.log_exp]
  simp [ReinasMascara.lectura,sum_add_distrib]

/-- El potencial se congela en cero. Su emparejamiento con la familia
completa es constante en un entorno, por intercambio de los dos sumatorios
y equilibrio de cada línea. -/
theorem constanteDerivadaE (h : RegularEnRaiz n) (w : Fin (raiz n).card → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ∑ a, familiaRaiz n t a * ReinasMascara.lectura (inc n (raiz n)) w a = ∑ j, w j := by
  filter_upwards [h.punto] with t ht
  rw [ReinasMascara.parMargen (J := univ) (fun _ _ => subset_univ _)]
  refine sum_congr rfl (fun j hj => ?_)
  rw [ReinasMascara.margen,ht.eq j hj,one_mul]

/-- Cancelación local exacta. Al compensar la lectura lineal, la
única derivada que queda es la explícita de las tres líneas. -/
theorem ramaDerivadaE (ht : LeyDerivadaTres) (hn : 0 < n)
    {q : ℝ → ℝ} {v : ℝ} (hq : HasDerivAt q v 0) (hp : 0 < q 0)
    {m : ℕ} (hm : m = 1 ∨ m = 4) :
    HasDerivAt (fun t => (if m = 4 then -q t * Real.log (q t) + tresLineas n t (q t)
                            else -q t * Real.log (q t)) + q t * (Real.log (q 0) + (m:ℝ)))
      ((3/2)*(n:ℝ) * (if m = 4 then q 0 ^ 2 else 0)) 0 := by
  have hd := hq.neg.mul (hq.log hp.ne')
  have hc := hq.mul_const (Real.log (q 0) + (m:ℝ))
  rcases hm with rfl|rfl
  · simp only [show ¬(1:ℕ) = 4 by decide,if_false]
    convert hd.add hc using 1
    norm_num
    field_simp
    ring
  · simp only [if_true]
    convert (hd.add (ht hn hq)).add hc using 1
    norm_num
    field_simp
    ring

theorem derivadaE (ht : LeyDerivadaTres) {n : ℕ} (hn : 0 < n) (h : RegularEnRaiz n) :
    HasDerivAt (entropiaEscala n) ((3/2)*(n:ℝ)*M₂fis n) 0 := by
  obtain ⟨w,hw⟩ := potencialDerivadaE h
  let A (a : Ind n (raiz n)) (t : ℝ) :=
    (if (inc n (raiz n) a).card = 4 then
      -familiaRaiz n t a * Real.log (familiaRaiz n t a) + tresLineas n t (familiaRaiz n t a)
     else -familiaRaiz n t a * Real.log (familiaRaiz n t a)) +
      familiaRaiz n t a * ReinasMascara.lectura (inc n (raiz n)) w a
  let B (a : Ind n (raiz n)) :=
    (3/2)*(n:ℝ) * (if (inc n (raiz n) a).card = 4 then familiaRaiz n 0 a ^ 2 else 0)
  have hA (a : Ind n (raiz n)) : HasDerivAt (A a) (B a) 0 := by
    have hd := ((h.suave a).differentiableAt (by norm_num)).hasDerivAt
    unfold A B
    rw [← hw a]
    exact ramaDerivadaE ht hn hd (h.punto.self_of_nhds.pos a) (soporte n (raiz n) a).2.1
  have hs : HasDerivAt (fun t => ∑ a, A a t) (∑ a, B a) 0 :=
    HasDerivAt.sum (A := A) (A' := B) fun a _ => hA a
  have he : ∑ a, B a = (3/2)*(n:ℝ)*M₂fis n := by
    simp only [B,M₂fis,casillasDos,familiaRaiz,mul_zero,mul_sum]
  rw [he] at hs
  refine (hs.sub_const (∑ j, w j)).congr_of_eventuallyEq ?_
  filter_upwards [constanteDerivadaE h w] with t ht'
  simp only [A,sum_add_distrib,ht',add_sub_cancel_right,entropiaEscala]

theorem leyDerivadaE : LeyDerivadaE := fun ht _ hn h => derivadaE ht hn h


end
end ReinasPuente
