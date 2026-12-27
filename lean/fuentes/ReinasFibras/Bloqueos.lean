import ReinasFirmada
namespace ReinasFibras.Insercion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {s : ℕ} {U Y : Atomos} {L R C e : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {z : ℂ} {u : Finset ℕ → ℂ}


def juegos (U : Atomos) (L : Finset ℕ) := U.powerset.filter (cabe U L)

def disponibles (U : Atomos) (L : Finset ℕ) (Y : Atomos) :=
  (fibrasFila U L).filter fun e => e ∉ Y ∧ cabe U L (insert e Y)

def vetos (U : Atomos) (L : Finset ℕ) (Y : Atomos) :=
  fibrasFila U L \ disponibles U L Y

theorem enJuegos : Y ∈ juegos U L ↔ cabe U L Y := by
  rw [juegos,mem_filter]
  exact ⟨And.right, fun h => ⟨mem_powerset.mpr
    ((seleccionCabe h).1.trans (filter_subset _ _)),h⟩⟩

theorem vacia (H : FondoAxial U L R C s) : ∅ ∈ juegos U L :=
  enJuegos.mpr ((cabeIff H).mpr ⟨empty_subset _,by simp⟩)

theorem uno (H : FondoAxial U L R C s) (he : e ∈ fibrasFila U L) :
    {e} ∈ juegos U L :=
  enJuegos.mpr ((cabeIff H).mpr ⟨singleton_subset_iff.mpr he,by simp⟩)

theorem sinVetos (H : FondoAxial U L R C s) : vetos U L ∅ = ∅ := by
  apply sdiff_eq_empty_iff_subset.mpr
  intro e he
  exact mem_filter.mpr ⟨he,by simp,enJuegos.mp (uno H he)⟩

theorem vetoEsChoque (H : FondoAxial U L R C s) (hY : Y ∈ juegos U L)
    (he : e ∈ fibrasFila U L) :
    e ∈ vetos U L Y ↔ e ∈ Y ∨ ∃ a ∈ Y, ¬Disjoint e a := by
  have h := (cabeIff H).mp (enJuegos.mp hY)
  rw [vetos,mem_sdiff,disponibles,mem_filter]
  constructor
  · rintro ⟨_,hh⟩
    by_contra! f
    refine hh ⟨he,f.1,(cabeIff H).mpr ⟨insert_subset he h.1,?_⟩⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha'
    · rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact f.2 b hb
    rcases mem_insert.mp hb with hbe | hb'
    · subst b
      exact (f.2 a ha').symm
    exact h.2 ha' hb' hab
  · intro f
    refine ⟨he,?_⟩
    rintro ⟨_,hne,hc⟩
    rcases f with hy|⟨a,ha,hx⟩
    · exact hne hy
    exact hx (((cabeIff H).mp hc).2 (show e ∈ (insert e Y : Atomos) from mem_insert_self _ _)
      (show a ∈ (insert e Y : Atomos) from mem_insert_of_mem ha) (fun eq => hne (eq.symm ▸ ha)))

/-- Una selección con una inserción marcada se recorre una sola vez. -/
theorem borra (U : Atomos) (L : Finset ℕ) (f : Atomos → Finset ℕ → ℂ) :
    ∑ Y ∈ juegos U L, ∑ e ∈ Y, f Y e =
      ∑ T ∈ juegos U L, ∑ e ∈ disponibles U L T, f (insert e T) e := by
  rw [sum_sigma' (σ:=fun _ => Finset ℕ) (juegos U L) (fun Y => Y) f,
    sum_sigma' (σ:=fun _ => Finset ℕ) (juegos U L) (disponibles U L)
      (fun T e => f (insert e T) e)]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Y,e⟩ h
    obtain ⟨hY,he⟩ := mem_sigma.mp h
    have hy := enJuegos.mp hY
    refine mem_sigma.mpr ⟨enJuegos.mpr ?_,mem_filter.mpr
      ⟨(seleccionCabe hy).1 he,by simp,?_⟩⟩
    · obtain ⟨X,hX,hh⟩ := hy
      exact ⟨X,hX,(erase_subset _ _).trans hh⟩
    · simpa only [insert_erase he] using hy
  · rintro ⟨T,e⟩ h
    exact mem_sigma.mpr ⟨enJuegos.mpr (mem_filter.mp (mem_sigma.mp h).2).2.2,
      mem_insert_self _ _⟩
  · rintro ⟨Y,e⟩ h
    have he : e ∈ Y := (mem_sigma.mp h).2
    simp only [insert_erase he]
  · rintro ⟨T,e⟩ h
    have he : e ∉ T := (mem_filter.mp (mem_sigma.mp h).2).2.1
    simp only [erase_insert he]
  · rintro ⟨Y,e⟩ h
    have he : e ∈ Y := (mem_sigma.mp h).2
    simp only [insert_erase he]

def tangente (U : Atomos) (L R : Finset ℕ) (u : Finset ℕ → ℂ) :=
  ∑ e ∈ fibrasFila U L, ((e ∩ R).card : ℂ) * u e

theorem porMargen (U : Atomos) (L R : Finset ℕ) (u : Finset ℕ → ℂ) :
    tangente U L R u = ∑ i ∈ R, ∑ e ∈ ramaFila U L i, u e := by
  simp only [ramaFila,sum_filter]
  rw [sum_comm (s:=R)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  have h : R.filter (fun i => i ∈ a) = a ∩ R := by ext i; simp [and_comm]
  rw [h]

theorem cambiaNivel (H : FondoAxial U L R C s) (hu : tangente U L R u = 0)
    (F : ℕ → ℂ) (h : ℕ) :
    ∑ e ∈ fibrasFila U L, F (h + (e ∩ R).card) * u e =
    F h * ∑ e ∈ fibrasFila U L, u e := by
  calc
    _ = ∑ e ∈ fibrasFila U L, (F h*u e +
          (F (h+1) - F h)*(((e ∩ R).card:ℂ)*u e)) := by
      refine sum_congr rfl fun a ha => ?_
      have h1 := (H.ejes a ha).2
      rcases Nat.eq_zero_or_pos (a ∩ R).card with hz|hz
      · simp [hz]
      rw [show (a ∩ R).card = 1 by omega,Nat.cast_one]
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum, ← tangente,hu,mul_zero,add_zero]

/-- Cancelación con la variación de la acción, para cada selección. -/
theorem soloVetos (H : FondoAxial U L R C s) (hu : tangente U L R u = 0)
    (F : ℕ → ℂ) (h : ℕ) (Y : Atomos) :
    (∑ e ∈ disponibles U L Y, F (h + (e ∩ R).card) * u e) -
      F h * (∑ e ∈ fibrasFila U L, u e) =
    -(∑ e ∈ vetos U L Y, F (h + (e ∩ R).card) * u e) := by
  have hi : disponibles U L Y ⊆ fibrasFila U L := filter_subset _ _
  rw [← cambiaNivel H hu F h]
  rw [← sum_sdiff hi,vetos]
  ring

end
end ReinasFibras.Insercion
