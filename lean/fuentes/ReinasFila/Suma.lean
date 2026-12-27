import ReinasFila.SumaMeta
import ReinasFila.Prefijo
import ReinasFila.Hijos
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

theorem deMascara : LeyDeMascara := by
  intro n X h t ht π σ hp z
  apply h t ht
  unfold vivas libres
  rw [filasIguales hp]

/-- Por cada orden se puede sumar primero la descendencia, sin suponer
que todos los órdenes paguen lo mismo. -/
theorem conservaOrden : LeyConservaOrden := by
  intro n J t X b ρ C c γ U hr hz ht v φ
  let L := tablero X b ρ
  rw [fibraOrden,sum_sigma]
  refine sum_congr rfl ?_
  intro π _
  let F := (para X b ρ).F π
  have hp := (ReinasPaso.salida π F t).2.2.1 t
  rw [origenFila]
  by_cases h : v.1 ∈ tramoReal π F t ∧ vista π v.1 = v
  · rw [if_pos h]
    have he := filtroHijos π F t v h.2
    change (∑ y ∈ (tramoReal π F (t+1)).filter (fun y => vista π (prevReal π t y) = v),
      (L.peso ⟨π,y⟩ : ℝ) * φ π) = (L.peso ⟨π,v.1⟩ : ℝ) * φ π
    rw [he,← sum_mul,← NNReal.coe_sum]
    exact congrArg (fun q : ℝ≥0 => (q : ℝ) * φ π) (pagaPadre hr hz π ht v.1 h.1)
  rw [if_neg h,zero_mul]
  refine sum_eq_zero fun y hy => ?_
  obtain ⟨hy',eq⟩ := mem_filter.mp hy
  have he : prevReal π t y = v.1 := congrArg Prod.fst eq
  exact (h ⟨he ▸ hp y hy',by rw [← he]; exact eq⟩).elim

theorem caudal : LeyCaudal := by
  intro n J t X b ρ C c γ U hr hz ht v
  unfold caudalHC
  rw [NNReal.coe_sum]
  simpa only [mul_one] using conservaOrden hr hz ht v (fun _ => 1)

theorem prefijoVista {π σ : OrdenFila n} {a : Historia n}
    (ha : a.1 = t) (hv : vista σ a = vista π a) :
    ∀ i : Fin n, i.val < t → σ i = π i := by
  intro i hi
  have h := congrArg (fun v : Vista n => v.2 i) hv
  simpa only [vista,ha,if_pos hi,Option.some.injEq] using h

theorem cambiaFila {D : DatosTC n} (hd : X.desvio = totalTC D) (hx : Previsible X)
    (hn : t < n) (π : OrdenFila n) (a : Historia n) (ha : a.1 = t)
    (G : OrdenFila n → Fin n → ℝ) (hg : Revelado t G) :
    ((n-t : ℕ) : ℝ) * (∑ σ, origenFila X b ρ t (vista π a) σ * G σ (σ ⟨t,hn⟩)) =
      (∑ σ, origenFila X b ρ t (vista π a) σ) * ∑ r ∈ (filasRuta π t)ᶜ, G π r := by
  let H := fun σ r => origenFila X b ρ t (vista π a) σ * G σ r
  have hr : Revelado t H := by
    intro σ τ hp r
    unfold H
    rw [origenIgual hd hx hn (vista π a) ha hp,hg σ τ hp r]
  refine (siguienteTC hn H hr).trans ?_
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro σ _
  unfold H
  rw [← mul_sum]
  by_cases he : vista σ a = vista π a
  · have hp := prefijoVista ha he
    rw [filasIguales hp]
    exact congrArg (fun q => origenFila X b ρ t (vista π a) σ * q)
      (sum_congr rfl fun r _ => hg σ π hp r)
  have h0 : origenFila X b ρ t (vista π a) σ = 0 :=
    if_neg (fun h => he h.2)
  rw [h0,zero_mul,zero_mul]

theorem uniforme : LeyUniforme := by
  intro n J t D X b ρ C c γ U hd hx hr hz ht hn π a ha φ
  rw [conservaOrden hr hz ht (vista π a) (fun σ => φ (σ ⟨t,hn⟩)),caudal hr hz ht]
  exact cambiaFila hd hx hn π a ha (fun _ => φ) (fun _ _ _ _ => rfl)

theorem mediaFila : LeyMediaFila := by
  intro n J t D X b ρ C c γ U hd hx hr hz ht π a ha hρ f
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hr' : radioVista D (vista π a) < ρ := by rw [leyRadioVista,ha]; exact hρ
  rw [desintegra hd hr hz ht hn (vista π a) ha hr' f,caudal hr hz ht]
  exact cambiaFila hd hx hn π a ha (fun σ => fila X σ t a.2 f)
    (fun _ _ hp => filaIgual hx hn a.2 f hp)

theorem mediaCondicional : LeyMediaCondicional := by
  intro n J t D X b ρ C c γ U hd hx hr hz ht π a ha hρ hv f
  let R := tablero X b ρ
  let v := vista π a
  have hp : 0 < (caudalHC R t v : ℝ) := by
    exact_mod_cast caudalPos (leyTablero hr hz) ht hv
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hb : (0:ℝ) < (↑(n-t) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have he := mediaFila hd hx hr hz ht π a ha hρ f
  rw [carga,← leyMediaReal] at he
  apply (eq_div_iff hb.ne').mpr
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc,mul_comm _ ((↑(n-t) : ℝ))]
  exact he

end
end ReinasFila
