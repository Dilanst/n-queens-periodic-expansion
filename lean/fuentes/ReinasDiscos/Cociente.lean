import ReinasDiscos.Peso

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}
open ReinasUnica.Bloques ReinasOperador
variable {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}
  {E : Serie2}

theorem fondoNombres (E : Serie2) (a : ℕ) :
    contraeNombres E false a 0 = E a 0 := by
  simp [contraeNombres, min_eq_right (by omega : 1 ≤ a+1), salto, brutoInicial]

theorem sinNombres (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) :
    momentoNombres U L R x P r 0 0 = 1 ∧ momentoNombres U L R x P r 0 1 = 0 := by
  rw [← momentosRepartidos H hp hx]
  have t := sinCero H hp hx r 0
  simp [fondoW,brutoInicial] at t
  simp [transformada, t]

theorem primerSalto (h : E 0 1 = 0) (a : ℕ) :
    contraeNombres E true a 1 = 3/8 * E a 0 - 1/2 * E a 1 := by
  cases a with
  | zero => simp [contraeNombres, salto, valorUno, h]
  | succ a =>
    have hr : min (a+1+1) 2 = 2 := min_eq_right (by omega)
    simp only [contraeNombres, if_true, Nat.mul_one, hr, sum_range_succ,
      sum_range_zero,salto,valorUno]
    push_cast
    ring

/-- División por el vacío de grado auxiliar cero. El primer momento
    numera las filas usadas, con los mismos pesos de cada soporte. -/
def filasConexas (E : Serie2) (a : ℕ) :=
  ∑ i ∈ range (a+1), E i 1 *
    lee (inversoFin (contraeNombres E false) (a+1+3*1)) (a-i) 0

def blancoMarca (E : Serie2) (a : ℕ) : ℂ :=
  (if a = 0 then 3/8 else 0) - 1/2 * filasConexas E a

theorem marcaAislada (he : E 0 0 = 1) (h : E 0 1 = 0) (a : ℕ) :
    lee (aisladoV (contraeNombres E false) (contraeNombres E true) (a+1+3*1)) a 1 =
    blancoMarca E a := by
  have key := invFinCerca (Y := contraeNombres E false)
    (by rw [fondoNombres, he]) (a+1+3*1) 0 a (by omega) 0 le_rfl
  rw [leePor,leeUno] at key
  simp only [estrella, Nat.zero_add, sum_range_one, leeDos, fondoNombres, Nat.sub_zero, and_true,
    Nat.mul_zero, Nat.add_zero] at key
  rw [aisladoV, leePor]
  have dosTerminos (f : ℕ → ℂ) : (∑ i ∈ range (1+1), f i) = f 0 + f 1 := by
    rw [sum_range_succ, sum_range_one]
  simp only [estrella, dosTerminos, zero_add, leeDos, contraeCero,
    zero_mul, Nat.sub_self, primerSalto h]
  unfold blancoMarca filasConexas
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  have hh : a + 1 + 3 * 1 = a + 4 := by omega
  rw [hh]
  rw [key]
  split <;> ring

theorem criterioMarca (M : Motor s K) (he : E 0 0 = 1) (h : E 0 1 = 0) (a : ℕ) :
    LocalV M (contraeNombres E false) (contraeNombres E true) a 1 ↔
      lee (serieV M (a+3*1)) a 1 = blancoMarca E a := by
  rw [LocalV, marcaAislada he h, eq_comm]

theorem sinSoporte (M : Motor s K) (he : E 0 0 = 1) (h : E 0 1 = 0) :
    LocalV M (contraeNombres E false) (contraeNombres E true) 0 1 ↔
      lee (serieV M 3) 0 1 = 3/8 := by
  rw [criterioMarca M he h]
  simp [blancoMarca, filasConexas, h]

def Pendientes (M : Motor s K) (E : Serie2) (N G : ℕ) : Prop :=
  (∀ a < N, ∀ g ≤ G, LocalU M (contraeNombres E false) a g) ∧
  (1 ≤ G → ∀ a ≤ N, lee (serieV M (a+3*1)) a 1 = blancoMarca E a) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G,
    LocalV M (contraeNombres E false) (contraeNombres E true) a g)

theorem reduceCatalogo (M : Motor s K) (he : E 0 0 = 1) (h : E 0 1 = 0) (N G : ℕ) :
    PruebaNombres M E N G ↔ Pendientes M E N G := by
  rw [pruebaSinCero]
  constructor
  · rintro ⟨hu,hv⟩
    refine ⟨hu, fun hG a ha => (criterioMarca M he h a).mp
      (hv a ha 1 (mem_Icc.mpr ⟨le_rfl,hG⟩)),?_⟩
    intro a ha g hg
    exact hv a ha g (mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2)
      (mem_Icc.mp hg).1,(mem_Icc.mp hg).2⟩)
  · rintro ⟨hu,ho,hv⟩
    refine ⟨hu,?_⟩
    intro a ha g hg
    obtain ⟨hl,hr⟩ := mem_Icc.mp hg
    by_cases e : g = 1
    · subst g; exact (criterioMarca M he h a).mpr (ho hr a ha)
    exact hv a ha g (mem_Icc.mpr ⟨by omega, hr⟩)

end
end ReinasDiscos
