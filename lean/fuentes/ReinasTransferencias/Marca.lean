import ReinasNudos

/-! La contribución marcada se cobra una sola vez por línea común.
Las dos sumas se mantienen con sus signos hasta la última contracción. -/
namespace ReinasTransferencias.Marca
open ReinasEmpareja ReinasMetas ReinasFibras.Insercion ReinasUnica.Bloques ReinasComponentes ReinasDiscos
open Finset ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre ReinasCoste
open ReinasCorrespondencia ReinasMascara ReinasExtraccion ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRecorte ReinasFisica
open ReinasMetas.Puertos ReinasFirmada
open ReinasRetorno.Marca (coeficiente total masas masaEje sexto ordinarios cruces)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 2700
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

def linea (D : Diagrama) (i : ℕ) : ℂ :=
  if (nombre n i).1 = D.fam 0 then
    if D.tipo .marca = .identidad then 1 else
      -masaEje (D.lineasMarca (Balance.motor Y).T) (D.marca.getD .R)
        (soporte n R) (soporte n C) s (nombre n i)
  else 0

def precio (i : ℕ) : ℂ :=
  ∑ D ∈ ReinasTerna.Puerto.sinSitio (Balance.motor Y).T, linea Y D i

theorem porLinea {M : Finset ℕ} (hm : M ⊆ L) :
    6 * (s:ℂ) * total Y M = ∑ i ∈ M, precio Y i := by
  unfold total precio
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun D hd => ?_
  rw [mul_assoc,sexto Y hd hm,← mul_assoc,show (6:ℂ)*(1/6) = 1 by norm_num,one_mul]
  rw [sum_filter]
  rfl

def defecto (a e : Finset ℕ) : ℂ :=
  ((∑ i ∈ a ∩ e, precio Y i) - 3) * (((a ∩ e).card-1:ℕ):ℂ) * masas Y a * masas Y e

def porAncho (q : ℕ) : ℂ :=
  ∑ a ∈ fibrasFila (catalogo n U) L, ∑ e ∈ fibrasFila (catalogo n U) L,
    if (a ∩ e).card = q then defecto Y a e else 0

theorem dosAnchos {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n U) L)
    (he : e ∈ fibrasFila (catalogo n U) L) (hj : 2 ≤ (a ∩ e).card) :
    (a ∩ e).card = 2 ∨ (a ∩ e).card = 4 := by
  have hA := card_le_card (inter_subset_left : a ∩ e ⊆ a)
  have hE := card_le_card (inter_subset_right : a ∩ e ⊆ e)
  rcases Peso.clasifica ha with ⟨i,j,rfl⟩|h|⟨i,_,j,_,rfl⟩
  · rcases Peso.clasifica he with ⟨u,v,rfl⟩|h|⟨u,_,v,_,rfl⟩
    · have eq : (i,j) = (u,v) := by
        by_contra h
        have hh := encuentro i j u v h
        omega
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      right
      rw [inter_self]
      exact cardCuatro i j
    · omega
    · have h := card_insert_le u ({v} : Finset ℕ)
      rw [card_singleton] at h
      omega
  · omega
  · have h := card_insert_le i ({j} : Finset ℕ)
    rw [card_singleton] at h
    omega

theorem contabilidad :
    6 * (s:ℂ) * ReinasRetorno.Marca.cruces Y - 3 * Pares.sobrante (catalogo n U) L (masas Y) =
    porAncho Y 2 + porAncho Y 4 := by
  dsimp only [ReinasRetorno.Marca.cruces,Pares.sobrante,porAncho]
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hm : a ∩ e ⊆ L := inter_subset_left.trans (mem_filter.mp ha).2
  rw [← mul_assoc,porLinea Y hm]
  by_cases h : 2 ≤ (a ∩ e).card
  · rcases dosAnchos ha he h with h₂|h₄
    · rw [if_pos h₂,if_neg (by omega),defecto]
      ring
    · rw [if_neg (by omega),if_pos h₄,defecto]
      ring
  · rw [if_neg (by omega),if_neg (by omega),show (a ∩ e).card-1 = 0 by omega]
    simp

theorem criterio :
    ReinasEtiquetas.Fila.marca Y ↔
      ((2*r:ℝ):ℂ)^2 * (6 * (s:ℂ) * ordinarios Y - porAncho Y 2 - porAncho Y 4) = 0 := by
  rw [sub_sub,← contabilidad,ReinasEtiquetas.Fila.marca]
  constructor
  · intro h
    linear_combination 6*h
  · intro h
    linear_combination (1/6)*h

end
end ReinasTransferencias.Marca

