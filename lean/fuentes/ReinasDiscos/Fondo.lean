import ReinasDiscos.Catalogo

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}

variable {R C : Finset Linea} {s₀ : ℝ}

/-- Fila firmada. Sumar las dos familias antes de aplicar módulos es
    indispensable para la contribución de los tres puertos. -/
theorem filaFirmada (hd : Disjoint R C) (hs : 0 < s₀)
    (hr : (R.card:ℝ) = s₀) (hc : (C.card:ℝ) = s₀) :
    ∑ j ∈ R ∪ C, filaT R C s₀ j = 1/2 := by
  rw [sum_union hd]
  have u : (∑ j ∈ R, filaT R C s₀ j) = ∑ _ ∈ R, 3/(4*s₀) := by
    exact sum_congr rfl (fun i hi => by simp [filaT,hi])
  have v : (∑ j ∈ C, filaT R C s₀ j) = ∑ _ ∈ C, -(1/(4*s₀)) := by
    refine sum_congr rfl (fun i hi => ?_)
    have hn : i ∉ R := fun h => disjoint_left.mp hd h hi
    simp [filaT,hn,hi]
  rw [u,v,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hr,hc]
  field_simp
  <;> ring

theorem filaTorresExacta (hd : Disjoint R C) (hs : 0 < s₀)
    (hr : (R.card:ℝ) = s₀) (hc : (C.card:ℝ) = s₀) {i : Linea} (hi : i ∈ R ∪ C) :
    dTorres R C s₀ i i = 3/(4*s₀) ∧
    (∑ j ∈ R ∪ C, dTorres R C s₀ i j) = 1/2 := by
  rcases mem_union.mp hi with h|h
  · simp only [dTorres, if_pos h]
    exact ⟨by simp [filaT,h],filaFirmada hd hs hr hc⟩
  · have hn : i ∉ R := fun t => disjoint_left.mp hd t h
    simp only [dTorres,if_neg hn,if_pos h]
    exact ⟨by simp [filaT,h],by rw [union_comm];exact filaFirmada hd.symm hs hc hr⟩

def contraccionPar (R C : Finset Linea) (s₀ : ℝ) (i j : Linea) :=
  (ReinasCoste.delta i j - dTorres R C s₀ i j) * dTorres R C s₀ i i

theorem parFirmado (hd : Disjoint R C) (hs : 0 < s₀)
    (hr : (R.card:ℝ) = s₀) (hc : (C.card:ℝ) = s₀) {i : Linea} (hi : i ∈ R ∪ C) :
    (∑ j ∈ R ∪ C, contraccionPar R C s₀ i j) = 3/(8*s₀) := by
  obtain ⟨hdg,hf⟩ := filaTorresExacta hd hs hr hc hi
  unfold contraccionPar
  rw [← sum_mul, sum_sub_distrib,hf,hdg]
  have hh : (∑ j ∈ R ∪ C, ReinasCoste.delta i j) = 1 := by
    simp [ReinasCoste.delta,hi]
  rw [hh]
  field_simp
  <;> ring

/-- Lectura normalizada de un nudo cúbico axial. Cada uno de sus tres
    puertos puede emparejarse con la marca, y los otros dos entre sí.
    La identidad de lazo está prohibida. El par saliente suma I y −d. -/
def masaCubica (R C : Finset Linea) (s₀ : ℝ) : ℝ :=
  s₀ * ((1/(2*s₀)) * ReinasCoste.pesoNudo 3 *
    ∑ _ ∈ range 3, ∑ i ∈ R ∪ C, ∑ j ∈ R ∪ C, contraccionPar R C s₀ i j)

theorem masaCubicaExacta (hd : Disjoint R C) (hs : 0 < s₀)
    (hr : (R.card:ℝ) = s₀) (hc : (C.card:ℝ) = s₀) :
    masaCubica R C s₀ = 3/8 := by
  have eq : (∑ i ∈ R ∪ C, ∑ j ∈ R ∪ C, contraccionPar R C s₀ i j) =
      ∑ _ ∈ R ∪ C, 3/(8*s₀) := sum_congr rfl fun _ hi => parFirmado hd hs hr hc hi
  have ht : ReinasCoste.pesoNudo 3 = 1/3 := by
    norm_num [ReinasCoste.pesoNudo,Nat.factorial]
  rw [masaCubica,ht,eq,sum_const,sum_const,card_range,card_union_of_disjoint hd,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,hr,hc]
  push_cast
  field_simp
  <;> ring

end
end ReinasDiscos
