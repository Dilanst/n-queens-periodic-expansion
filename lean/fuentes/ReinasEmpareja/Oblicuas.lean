import ReinasRamas

namespace ReinasEmpareja.Oblicuas
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasRamas.Perdidas
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {κ : Type} {D : κ → κ → Prop} {A S : Finset κ} {i j : κ}

/-- La relación de ataque es simétrica. No se prueba una casilla consigo misma. -/
def vale (D : κ → κ → Prop) (S : Finset κ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬D x y

def legal (D : κ → κ → Prop) (S : Finset κ) : ℝ :=
  if vale D S then 1 else 0

def toca (D : κ → κ → Prop) (i : κ) (S : Finset κ) := S.filter (fun j => D i j)
def libre (D : κ → κ → Prop) (i : κ) (S : Finset κ) := S.filter (fun j => ¬D i j)

theorem vacio (D : κ → κ → Prop) : legal D ∅ = 1 := by simp [legal,vale]

theorem sola (D : κ → κ → Prop) (i : κ) : legal D {i} = 1 := by simp [legal,vale]

theorem misma (hs : Symmetric D) (h : ∀ j ∈ S, ¬D i j) :
    legal D (insert i S) = legal D S := by
  have he : vale D (insert i S) ↔ vale D S := by
    refine ⟨fun hl x hx y hy => hl x (mem_insert_of_mem hx) y (mem_insert_of_mem hy),?_⟩
    intro hl x hx y hy hne
    rcases mem_insert.mp hx with rfl|hSx <;> rcases mem_insert.mp hy with rfl|hSy
    · exact (hne rfl).elim
    · exact h y hSy
    · exact fun hxy => h x hSx (hs hxy)
    · exact hl x hSx y hSy hne
  simp only [legal,he]

theorem veto (hj : j ∈ S) (hne : i ≠ j) (h : D i j) :
    legal D (insert i S) = 0 :=
  if_neg (fun hv => hv i (mem_insert_self _ _) j (mem_insert_of_mem hj) hne h)

/-- Primero sumar las caras de signo opuesto de cada vecino.
    Los demás sitios conservan exactamente su indicador físico. -/
theorem cambia (hs : Symmetric D) (hi : i ∉ S) :
    diferenciaActiva (fun T => legal D (insert i T)) S =
      (-1:ℝ)^(toca D i S).card * diferenciaActiva (legal D) (libre D i S) := by
  induction' S using Finset.strongInductionOn with S ih
  by_cases h : ∀ j ∈ S, ¬D i j
  · have hn : toca D i S = ∅ := by
      ext j
      simp only [toca,mem_filter,not_mem_empty,iff_false]
      exact fun ht => h j ht.1 ht.2
    have hl : libre D i S = S := filter_true_of_mem h
    rw [hn,hl,card_empty,pow_zero,one_mul,diferenciaActiva,diferenciaActiva]
    refine sum_congr rfl fun T ht => ?_
    rw [misma hs (fun j hj => h j (mem_powerset.mp ht hj))]
  push_neg at h
  obtain ⟨j,hj,hd⟩ := h
  have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
  let V := S.erase j
  have hv : j ∉ V := not_mem_erase _ _
  have hiV : i ∉ V := fun he => hi (mem_of_mem_erase he)
  have hr := ih V (erase_ssubset hj) hiV
  have he : S = insert j V := (insert_erase hj).symm
  have hc : toca D i (insert j V) = insert j (toca D i V) := by
    simp [toca,filter_insert,hd]
  have hl : libre D i (insert j V) = libre D i V := by
    simp [libre,filter_insert,hd]
  have hz : j ∉ toca D i V := fun h => hv (mem_filter.mp h).1
  rw [he,diferenciaInserta hv,hc,hl,card_insert_of_not_mem hz,pow_succ]
  have hn : (fun T => legal D (insert i (insert j T)) - legal D (insert i T)) =
      fun T => -legal D (insert i T) := by
    funext T
    rw [veto (mem_insert_self j T) hne hd,zero_sub]
  rw [hn,show diferenciaActiva (fun T => -legal D (insert i T)) V =
      -diferenciaActiva (fun T => legal D (insert i T)) V by
        simp only [diferenciaActiva,mul_neg,sum_neg_distrib],hr]
  ring

theorem recurrencia (hs : Symmetric D) (hi : i ∉ S) :
    diferenciaActiva (legal D) (insert i S) =
      (-1:ℝ)^(toca D i S).card * diferenciaActiva (legal D) (libre D i S)
      - diferenciaActiva (legal D) S := by
  rw [diferenciaInserta hi,← cambia hs hi]
  simp only [diferenciaActiva,mul_sub,sum_sub_distrib]

theorem aislada (hs : Symmetric D) (hi : i ∉ S) (h : ∀ j ∈ S, ¬D i j) :
    diferenciaActiva (legal D) (insert i S) = 0 := by
  rw [diferenciaInserta hi,diferenciaActiva]
  exact sum_eq_zero fun T ht => by
    rw [misma hs (fun j hj => h j (mem_powerset.mp ht hj)),sub_self,mul_zero]

theorem par (D : κ → κ → Prop) (hne : i ≠ j) (hd : D i j) :
    diferenciaActiva (legal D) (insert i {j}) = -1 := by
  rw [diferenciaInserta (show i ∉ ({j} : Finset κ) by simpa using hne)]
  rw [show ({j} : Finset κ) = insert j ∅ by rfl,diferenciaInserta (not_mem_empty j)]
  change diferenciaActiva _ ∅ = _
  simp [diferenciaActiva,sola,vacio,veto (mem_singleton_self j) hne hd]

theorem cota (D : κ → κ → Prop) (S : Finset κ) :
    |diferenciaActiva (legal D) S| ≤ (2:ℝ)^S.card := by
  unfold diferenciaActiva
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ S.powerset, (1:ℝ) := by
      refine sum_le_sum fun T _ => ?_
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      unfold legal
      split <;> norm_num
    _ = _ := by simp

end
end ReinasEmpareja.Oblicuas
