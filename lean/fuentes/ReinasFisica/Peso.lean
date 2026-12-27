import ReinasRetorno
/-! Evaluación geométrica del precio objetivo del vacío. Las torres de
la ampliación no crean un término de contacto adicional. -/
namespace ReinasFisica.Peso
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}

variable {γ A : ℝ}


open ReinasRamas

open Balance (motor pares)


open ReinasFirmada.Cierre ReinasMetas



open ReinasRetorno.Regreso (cuenta)
variable {i j : ℕ} {a e X : Finset ℕ}

def localPar (R C X : Finset ℕ) : ℂ :=
  ((X.card-1:ℕ):ℂ) * (1 - 3*(cuenta R X + cuenta C X)/4) + cuenta R X * cuenta C X / 2

theorem separa (hd : Disjoint R C) (X : Finset ℕ) :
    cuenta (R ∪ C) X = cuenta R X + cuenta C X := by
  unfold cuenta
  rw [union_inter_distrib_right,card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left hd),Nat.cast_add]

theorem porAtomos (Y : DatosRama n s J p b B K r D L R C w) :
    let I := fibrasFila (catalogo n D) L
    let u := ReinasRetorno.Marca.masas Y
    ReinasRetorno.Cierre.precio Y = ∑ a ∈ I, ∑ e ∈ I, localPar R C (a ∩ e) * u a * u e := by
  dsimp only [ReinasRetorno.Cierre.precio, ReinasRetorno.Regreso.lazo,
    ReinasRetorno.Regreso.rejilla,Pares.sobrante]
  rw [mul_sum,Finset.sum_div,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,Finset.sum_div,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [separa Y.H.separa]
  unfold localPar
  ring

theorem corto (hd : Disjoint R C) (hx : X.card ≤ 1) : localPar R C X = 0 := by
  have h : (R ∩ X).card + (C ∩ X).card ≤ 1 := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hd)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hx
  have ho : (R ∩ X).card = 0 ∨ (C ∩ X).card = 0 := by omega
  rcases ho with ho|ho <;> simp [localPar,cuenta,ho,Nat.sub_eq_zero_of_le hx]

theorem entero (hx : X.card = 2 ∨ X.card = 4)
    (hy : (X ∩ R).card = 1) (hz : (X ∩ C).card = 1) :
    localPar R C X = if X.card = 4 then -1 else 0 := by
  rw [inter_comm X R] at hy
  rw [inter_comm X C] at hz
  rcases hx with hx|hx <;> norm_num [localPar,cuenta,hx,hy,hz]

theorem par (hh : Disjoint R C) (hi : i ∈ R) (hj : j ∈ C) :
    localPar R C {i,j} = 0 := by
  have h₁ := disjoint_left.mp hh hi
  have h₂ := disjoint_right.mp hh hj
  have hne : i ≠ j := by rintro rfl; contradiction
  have hr : ({i,j} : Finset ℕ) ∩ R = {i} := by
    ext k
    by_cases h : k = j
    · simp [h,h₂,hne.symm]
    simp only [mem_inter,mem_insert,mem_singleton,h,or_false]
    exact and_iff_left_of_imp (by rintro rfl; exact hi)
  have hc : ({i,j} : Finset ℕ) ∩ C = {j} := by
    ext k
    by_cases h : k = i
    · simp [h,h₁,hne]
    simp only [mem_inter,mem_insert,mem_singleton,h,false_or]
    exact and_iff_left_of_imp (by rintro rfl; exact hj)
  have h : ({i,j} : Finset ℕ).card = 2 := by simp [hne]
  rw [entero (.inl h) (by rw [hr,card_singleton]) (by rw [hc,card_singleton]),h]
  norm_num

theorem torre (hd : Disjoint R C) (hi : i ∈ R) (hj : j ∈ C) (e : Finset ℕ) :
    localPar R C ({i,j} ∩ e) = 0 := by
  by_cases hx : ({i,j} ∩ e).card ≤ 1
  · exact corto hd hx
  have he : ({i,j} ∩ e) = ({i,j} : Finset ℕ) := by
    apply eq_of_subset_of_card_le inter_subset_left
    have ht := card_insert_le i ({j}:Finset ℕ)
    rw [card_singleton] at ht
    omega
  rw [he,par hd hi hj]

theorem clasifica {a : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n D) L) :
    (∃ i j : Fin n, a = cuatro i j) ∨ a.card ≤ 1 ∨ parOrigen (ReinasCorrespondencia.filas n L) (ReinasCorrespondencia.columnas n L) a := by
  have hs := (mem_filter.mp ha).2
  rcases enCatalogo.mp (mem_filter.mp ha).1 with h|⟨i,hi,j,hj,rfl⟩
  · rcases (memAtomo.mp h).2 with ⟨i,j,rfl⟩|⟨k,_,_,rfl⟩
    · exact .inl ⟨i,j,rfl⟩
    exact .inr (.inl (card_singleton _).le)
  exact .inr (.inr ⟨i,enFilas.mpr ⟨hs (mem_insert_self i _),(enFilas.mp hi).2⟩,
    j,enColumnas.mpr ⟨hs (by simp),(enColumnas.mp hj).2⟩,rfl⟩)

theorem precio (ha : a ∈ fibrasFila (catalogo n D) L) (he : e ∈ fibrasFila (catalogo n D) L) :
    localPar (ReinasCorrespondencia.filas n L) (ReinasCorrespondencia.columnas n L) (a ∩ e) = if (a ∩ e).card = 4 then -1 else 0 := by
  have hd := separacion n L
  by_cases hx : (a ∩ e).card ≤ 1
  · rw [corto hd hx,if_neg (by omega)]
  have hp {i j : ℕ} (hi : i ∈ ReinasCorrespondencia.filas n L) (hj : j ∈ ReinasCorrespondencia.columnas n L) (b : Finset ℕ) :
      localPar (ReinasCorrespondencia.filas n L) (ReinasCorrespondencia.columnas n L) ({i,j} ∩ b) =
        if ({i,j} ∩ b).card = 4 then -1 else 0 := by
    rw [torre hd hi hj,if_neg]
    have ht := card_insert_le i ({j}:Finset ℕ)
    rw [card_singleton] at ht
    have hl := card_le_card (inter_subset_left : ({i,j} ∩ b) ⊆ _)
    omega
  rcases clasifica ha with ⟨i,j,rfl⟩|h|⟨i,hi,j,hj,rfl⟩
  · rcases clasifica he with ⟨u,v,rfl⟩|h|⟨u,hu,v,hv,rfl⟩
    · have heq : (i,j) = (u,v) := by
        by_contra h
        exact hx (ReinasMascara.encuentro i j u v h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨hf,hc⟩ := cortesCuatro (show cuatro i j ⊆ L from (mem_filter.mp ha).2)
      rw [inter_self]
      exact entero (.inr (cardCuatro _ _)) (by rw [hf,card_singleton]) (by rw [hc,card_singleton])
    · exact False.elim (hx ((card_le_card inter_subset_right).trans h))
    rw [inter_comm]
    exact hp hu hv _
  · exact False.elim (hx ((card_le_card inter_subset_left).trans h))
  exact hp hi hj _

theorem invierte (R C X : Finset ℕ) : localPar R C X = localPar C R X := by
  unfold localPar
  ring

end
end ReinasFisica.Peso

