import ReinasFibras.Fuentes
import ReinasFibras.Cruces
namespace ReinasFibras.Insercion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {s : ℕ} {U Y : Atomos} {L R C e : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {z : ℂ} {u : Finset ℕ → ℂ}


open ReinasComponentes.Llegada ReinasMetas.Hojas ReinasFibras.Hoja
open ReinasDiscos.Ancla (trazaModos modo)

variable {w : Finset ℕ → ℝ} (H : PlanoTorres s U L w)
  {D : Fin s → Fin s → ℝ}

theorem cambiaPar (D : Fin s → Fin s → ℝ) (i j : Fin s) :
    dx (curva H D) 0 (H.par i j) = (centrada D (i,j):ℂ) := by
  have e : curva H D (H.par i j) = fun z => (s:ℂ)⁻¹ + z * (centrada D (i,j):ℂ) :=
    funext (curvaPar H D i j)
  have h := ((hasDerivAt_id' (0:ℂ)).mul_const (centrada D (i,j):ℂ)).const_add (s:ℂ)⁻¹
  rw [dx,e,h.deriv,one_mul]

theorem noCambia (D : Fin s → Fin s → ℝ) {v : ℕ} (hv : v ∈ H.V) :
    dx (curva H D) 0 {v} = 0 := by
  rw [dx,show curva H D {v} = (fun _ => 1) from funext (curvaVacante H D hv)]
  exact deriv_const _ _

theorem incompatibles (i j a b : Fin s) :
    H.par a b ∈ vetos (auxiliar H) L {H.par i j} ↔ a = i ∨ b = j := by
  rw [vetoEsChoque (fondo H) (uno (fondo H) (cadaPar H i j)) (cadaPar H a b)]
  simp only [mem_singleton,exists_eq_left, ReinasMetas.Hojas.parUnico,Finset.not_disjoint_iff]
  constructor
  · rintro (⟨h,_⟩|⟨v,hv,hv'⟩)
    · exact Or.inl h
    change v ∈ ({H.fila a,H.col b} : Finset ℕ) at hv
    rcases mem_insert.mp hv with rfl|h
    · exact Or.inl ((H.enParFila _ _ _).mp hv')
    rw [mem_singleton] at h
    subst v
    exact Or.inr ((H.enParCol _ _ _).mp hv')
  · rintro (rfl|rfl)
    · exact Or.inr ⟨_,(H.enParFila _ _ _).mpr rfl,(H.enParFila _ _ _).mpr rfl⟩
    · exact Or.inr ⟨_,(H.enParCol _ _ _).mpr rfl,(H.enParCol _ _ _).mpr rfl⟩

theorem sumaCruz (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (i j : Fin s) :
    (∑ a, ∑ b, if a=i ∨ b=j then (centrada D (a,b):ℂ) else 0) =
      -(centrada D (i,j):ℂ) := by
  have hz (a : Fin s) : ∑ b, centrada D (a,b) = 0 := by
    simp only [centrada,sum_sub_distrib,hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0),sub_self]
  have hq : ∑ a, centrada D (a,j) = 0 := by
    simp only [centrada,sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0),sub_self]
  have unidad (a : Fin s) :
      (∑ b, if a=i ∨ b=j then (centrada D (a,b):ℂ) else 0) =
        (centrada D (a,j):ℂ) - (if a=i then (centrada D (a,j):ℂ) else 0) := by
    by_cases e : a=i
    · simp [e,← Complex.ofReal_sum,hz]
    · simp [e]
  simp only [unidad,sum_sub_distrib,← Complex.ofReal_sum,hq,Complex.ofReal_zero]
  simp

theorem unaCruz (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (F : ℕ → ℂ) (i j : Fin s) :
    (∑ e ∈ vetos (auxiliar H) L {H.par i j},
      F ((H.par i j ∩ filasDe H).card + (e ∩ filasDe H).card) * dx (curva H D) 0 e) =
        F 2 * (-(centrada D (i,j):ℂ)) := by
  let q := fun e => F ((H.par i j ∩ filasDe H).card + (e ∩ filasDe H).card) * dx (curva H D) 0 e
  let V := vetos (auxiliar H) L {H.par i j}
  have hs' : V ⊆ auxiliar H := (sdiff_subset.trans (filter_subset _ _))
  have eq : (auxiliar H).filter (· ∈ V) = V := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs']
  change (∑ e ∈ V, q e) = _
  rw [← eq,sum_filter,sumaEnPares H (fun e => if e ∈ V then q e else 0)
      (fun v hv => by simp [q,noCambia H D hv]),
    ← sumaCruz hs hf hc i j,mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  simp only [V,incompatibles,q,unaEnPar,cambiaPar,mul_ite,mul_zero,one_add_one_eq_two]

theorem signoDeTorres (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (F : ℕ → ℂ) :
    parOrdenado (auxiliar H) L (filasDe H) (dx (curva H D) 0) F =
      -(F 2 * ((∑ i, modo D i : ℝ):ℂ)) := by
  have he : fibrasFila (auxiliar H) L = auxiliar H := filter_true_of_mem (todosDentro H)
  rw [parOrdenado,he,sumaEnPares H,trazaModos]
  swap
  · intro v hv; simp [noCambia H D hv]
  conv_rhs => rw [sum_comm]
  simp only [unaCruz H hs hf hc,cambiaPar,Complex.ofReal_sum,Complex.ofReal_pow,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem coincideSegundo (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (r : ℝ) (h : ℕ) :
    bruta (auxiliar H) L (curva H D) (fun _ => accion (auxiliar H) (curva H D) 0)
      (cuentaFila (filasDe H)) r 2 h = indicador h 2 * (grado D (2*r) 2:ℂ) := by
  have he := segundoExacto (fondo H) (caminoTorres H D hs hf) r h
  rw [signoDeTorres H hs hf hc,neg_neg] at he
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [he,segundo hs hf hc]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

end
end ReinasFibras.Insercion
