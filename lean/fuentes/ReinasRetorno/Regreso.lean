import ReinasTerna
import ReinasRetorno.Axial
import ReinasRetorno.Bucles
import ReinasRetorno.Marca

/-! Dos lecturas sobre el mismo par ordenado de átomos.
Primero se restituye la diagonal con el margen derivado nulo.
Se cuentan por separado el eje que vuelve y el par fila-columna. -/
namespace ReinasRetorno.Regreso
open Finset ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasInserta ReinasDiscos
open ReinasFibras.Insercion ReinasMetas.Exterior ReinasRefina ReinasRamas
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2000
variable {n s J p : ℕ} {L R C D : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

def cuenta (A X : Finset ℕ) : ℂ := ((A ∩ X).card:ℂ)

theorem paga (A X : Finset ℕ) (x : ℂ) :
    (∑ i ∈ A, if i ∈ X then x else 0) = cuenta A X * x := by
  unfold cuenta
  rw [← sum_filter,show A.filter (fun i => i ∈ X) = A ∩ X by ext i; simp,
    sum_const,nsmul_eq_mul]

def lazo (Y : DatosRama n s J p b B K r D L R C w) :=
  let I := fibrasFila (catalogo n D) L
  ∑ a ∈ I, ∑ e ∈ I, cuenta (R ∪ C) (a ∩ e) *
    ((((a ∩ e).card-1:ℕ):ℂ) * Marca.masas Y a * Marca.masas Y e)

theorem axial (Y : DatosRama n s J p b B K r D L R C w) :
    (s:ℂ) * ReinasTerna.Vuelta.retorno Y =
      (-3/4:ℂ) * ∑ i ∈ soporte n R ∪ soporte n C, Bucles.vuelta Y i := by
  rw [Bucles.fisica]
  exact ReinasRetorno.Axial.fisica Y (Bucles.vuelta Y)

theorem comun (Y : DatosRama n s J p b B K r D L R C w) :
    (∑ i ∈ soporte n R ∪ soporte n C, Marca.vuelta Y i) = lazo Y := by
  dsimp only [soporte,lazo]
  rw [← image_union,sum_image (inyectivo n).injOn]
  have hh : R ∪ C ⊆ L := union_subset Y.H.filas Y.H.cols
  rw [sum_congr rfl (fun k hk => Marca.dosAtomos Y (hh hk)),sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e _ => paga _ _ _

theorem regreso (Y : DatosRama n s J p b B K r D L R C w) :
    (s:ℂ) * ReinasTerna.Vuelta.retorno Y =
      (3/4:ℂ) * ((2*r:ℝ):ℂ)^2 * lazo Y := by
  rw [axial,← comun]
  change (-3/4:ℂ) * (∑ i ∈ soporte n R ∪ soporte n C,
    -(((2*r:ℝ):ℂ)^2) * Marca.vuelta Y i) = _
  rw [← mul_sum]
  ring

def rejilla (Y : DatosRama n s J p b B K r D L R C w) :=
  let I := fibrasFila (catalogo n D) L
  ∑ a ∈ I, ∑ e ∈ I, cuenta R (a ∩ e) *
    (cuenta C (a ∩ e) * (Marca.masas Y a * Marca.masas Y e))

theorem cuadrado (Y : DatosRama n s J p b B K r D L R C w)
    {k : ℕ} (hk : k ∈ L) (j : ℕ) :
    let I := fibrasFila (catalogo n D) L
    let H := Cuadrado.H n (catalogo n D) L (viva L Y.x)
    H (nombre n k) (nombre n j) ^ 2 =
      ∑ a ∈ I, ∑ e ∈ I, if k ∈ a ∩ e then
        (if j ∈ a ∩ e then Marca.masas Y a * Marca.masas Y e else 0) else 0 := by
  intro I H
  dsimp only [H]
  rw [pow_two,Cuadrado.entrada n k j (Margenes.derivada Y hk),sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h₁ : k ∈ a <;> by_cases h₂ : j ∈ a <;>
    by_cases h₃ : k ∈ e <;> by_cases h₄ : j ∈ e <;>
    simp [mem_inter,h₁,h₂,h₃,h₄,Marca.masas]

theorem bloque (Y : DatosRama n s J p b B K r D L R C w) :
    let H := Cuadrado.H n (catalogo n D) L (viva L Y.x)
    (∑ i ∈ soporte n R, ∑ j ∈ soporte n C, H i j ^ 2) = rejilla Y := by
  intro H
  dsimp only [soporte,rejilla]
  rw [sum_image (inyectivo n).injOn]
  simp_rw [sum_image (inyectivo n).injOn]
  let I := fibrasFila (catalogo n D) L
  have paso (k) (hk : k ∈ R) :
      (∑ j ∈ C, H (nombre n k) (nombre n j) ^ 2) =
        ∑ a ∈ I, ∑ e ∈ I, if k ∈ a ∩ e then
          cuenta C (a ∩ e) * (Marca.masas Y a * Marca.masas Y e) else 0 := by
    rw [sum_congr rfl (fun j _ => cuadrado Y (Y.H.filas hk) j),sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : k ∈ a ∩ e
    · simp only [if_pos h]
      exact paga _ _ _
    simp only [if_neg h,sum_const_zero]
  rw [sum_congr rfl paso,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e _ => paga _ _ _

end
end ReinasRetorno.Regreso
