import ReinasEnergia.CierreMeta
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas
open scoped Topology
set_option maxHeartbeats 900000

variable {n : ℕ}

theorem oblicuaCeldas (s : ℝ) (p : Fin n → Fin n → ℝ)
    (D : Fin n → Fin n → Fin (2*n)) (z : Fin (2*n) → ℝ) :
    oblicua s p D z = mediaCelda s (fun i j => p i j * z (D i j)) := by
  unfold oblicua mediaCelda mediaLinea
  simp only [mul_assoc, ← mul_sum]
  congr 1
  congr 1
  simp only [sum_mul,ite_mul, zero_mul]
  rw [sum_comm (s:=Finset.univ (α:=Fin (2*n))) (t:=Finset.univ (α:=Fin n))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=Finset.univ (α:=Fin (2*n))) (t:=Finset.univ (α:=Fin n))]
  simp

theorem mediaEscala (s a : ℝ) (f : Fin n → Fin n → ℝ) :
    mediaCelda s (fun i j => a*f i j) = a*mediaCelda s f := by
  unfold mediaCelda mediaLinea
  simp only [← mul_sum]
  ring

theorem mediaAdicion (s : ℝ) (f g : Fin n → Fin n → ℝ) :
    mediaCelda s (fun i j => f i j + g i j) = mediaCelda s f + mediaCelda s g := by
  simp only [mediaCelda,mediaLinea,sum_add_distrib,mul_add]

theorem axialCero (s : ℝ) (u : Variacion n) (r c : Fin n → ℝ) :
    mediaCelda s (fun i j => r i*u.v i j) + mediaCelda s (fun i j => c j*u.v i j) = 0 := by
  rw [mediaCambio s (fun i j => c j*u.v i j)]
  simp only [mediaCelda,mediaLinea,← mul_sum,u.filas,u.columnas,mul_zero,sum_const_zero,add_zero]

theorem pendienteAccion (s : ℝ) (u : Variacion n) :
    accionPrima s u = (3/2)*segundoFisico s u := by
  let f := fun (i j : Fin n) => (-Real.log (u.p i j)-4)*u.v i j + 3/2*(u.p i j)^2
  let g := fun (i j : Fin n) => u.v i j * (u.d (idD i j)+1)
  let l := fun (i j : Fin n) => u.v i j * (u.a (idA i j)+1)
  let r := fun (i j : Fin n) => (-u.r i-1)*u.v i j
  let c := fun (i j : Fin n) => (-u.c j-1)*u.v i j
  have H : (fun i j => f i j + g i j + l i j) =
      (fun i j => (r i j + c i j) + 3/2*(u.p i j)^2) := by
    funext i j
    simp only [f,g,l,r,c,u.logp]
    ring
  have HA : mediaCelda s r + mediaCelda s c = 0 :=
    axialCero s u (fun i => -u.r i - 1) (fun j => -u.c j - 1)
  have he := congrArg (mediaCelda s) H
  rw [mediaAdicion s (fun i j => f i j + g i j) l, mediaAdicion s f g,
    mediaAdicion s (fun i j => r i j + c i j) (fun i j => 3/2*(u.p i j)^2),
    mediaAdicion s r c, HA, zero_add,
    mediaEscala s (3/2) (fun i j => (u.p i j)^2)] at he
  unfold accionPrima vacanciaPrima
  rw [oblicuaCeldas,oblicuaCeldas]
  change mediaCelda s f - (-mediaCelda s g - mediaCelda s l) = _
  rw [← show mediaCelda s f + mediaCelda s g + mediaCelda s l = (3/2)*segundoFisico s u from he]
  ring

theorem pendienteDiagonal (s : ℝ) (u : Variacion n) :
    diagonalPrima s u = 6*segundoFisico s u := by
  let w := fun (i j : Fin n) => 3*(u.p i j)^2
  have c : mediaCelda s (fun i j => w j i) = mediaCelda s w := (mediaCambio s w).symm
  have d : mediaCelda s w = 3*segundoFisico s u :=
    mediaEscala s 3 (fun i j => (u.p i j)^2)
  change (mediaCelda s w + mediaCelda s (fun i j => w j i) +
    oblicua s w idD (fun _ => 1) + oblicua s w idA (fun _ => 1))/2 = _
  rw [c,oblicuaCeldas,oblicuaCeldas]
  simp only [mul_one,d]
  ring

theorem logLocal (s : ℝ) (u : Variacion n) :
    logLocalDos s u = 3*segundoFisico s u := by
  unfold logLocalDos segundoFisico
  rw [← mediaEscala]
  congr 1
  funext i j
  ring

theorem variacion : LeyVariacion := by
  intro n s u
  refine ⟨pendienteAccion s u, pendienteDiagonal s u, logLocal s u, ?_⟩
  rw [pendienteAccion,pendienteDiagonal,logLocal]
  ring

theorem arranque : LeyArranque := by
  intro det M₂ B T J L h
  filter_upwards [h] with n hn
  obtain ⟨u,hd,hm,hb,ht,hj,h₀,h₁,h₂⟩ := hn
  refine ⟨hd,hb,ht,?_,h₀,h₁,?_⟩
  · rw [hj,pendienteAccion,pendienteDiagonal,hm]
  · rw [h₂,logLocal,hm]


theorem cierreVariacion : LeyCierreVariacion := by
  intro D P det M₂ B T J L b hf hw hr h hJ hL hb hg
  exact cierreCampos D P det M₂ B T J L b hf hw hr (arranque h) hJ hL hb hg


end
end ReinasEnergia
