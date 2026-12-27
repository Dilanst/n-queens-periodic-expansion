import ReinasLeyHC2.ParadaMeta
import ReinasLeyHC2.Ley
import ReinasLeyHC2.Inicial

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
open ReinasTrayecto ReinasEstabilidad ReinasPaso ReinasDiscrepancia
variable {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

theorem memFibra {Ω Y : Type} {D : Niveles Ω Y} {t : ℕ} {x : Y} {y : Ω} :
    y ∈ fibraHC D t x ↔ y ∈ D.nivel (t+1) ∧ D.leer (D.padre t y) = x :=
  Finset.mem_filter

theorem radioComun (D : DatosTC n) {π σ : OrdenFila n} {a : Historia n}
    (h : vista π a = vista σ a) : totalTC D π a.1 a.2 = totalTC D σ a.1 a.2 := by
  apply prefijoTC
  intro i hi
  have he := congrArg (fun v : Vista n => v.2 i) h
  simpa only [vista,if_pos hi,Option.some.injEq] using he

theorem leyRadioVista : LeyRadioVista := by
  intro n D π a
  have h : ∃ σ, vista σ (vista π a).1 = vista π a := ⟨π,rfl⟩
  rw [radioVista,dif_pos h]
  exact radioComun D h.choose_spec

theorem leyDetecta : LeyDetecta := by
  intro n D X b ρ hd v hv hm
  obtain ⟨⟨π,a⟩,ha,_,rfl⟩ := hv
  change malaVista X b ρ (vista π a) at hm
  change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
    (fun σ => tramoReal σ ((para X b ρ).F σ) (parada b n)) at ha
  have ht := (memTramo.mp (mem_sigma.mp ha).2).2.2.2
  change ρ ≤ radioVista D (vista π a)
  rw [leyRadioVista,← hd]
  rcases ht with he | he
  · have hb := (leyVista hd π a).mp hm
    by_contra! h
    rw [he] at h
    exact hb ⟨he,h⟩
  exact he

theorem leyDetenido : LeyDetenido := by
  intro n D X b ρ hd t v hv y hy
  obtain ⟨π,a⟩ := y
  obtain ⟨hy',eq⟩ := memFibra.mp hy
  change vista π (prevReal π t a) = v at eq
  subst v
  rw [leyRadioVista,← hd] at hv
  change vista π a = vista π (prevReal π t a)
  change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
    (fun σ => tramoReal σ ((para X b ρ).F σ) (t+1)) at hy'
  have hs := (memTramo.mp (mem_sigma.mp hy').2).2.2.1
  by_cases ha : a.1 ≤ t
  · rw [prevReal,if_pos ha]
  rw [prevReal,if_neg ha] at hv
  exact (hs t (lt_of_not_ge ha) hv).elim

theorem desdeActivos : LeyDesdeActivos := by
  intro n ι D X b ρ A B α F L hn hr hA hB hd hM hm hc
  refine ⟨fun i => (hc.arranque i).trans ((precioInicial hn hM).trans hm),
    leyDetecta hd,hc.domina,?_,?_⟩
  · intro i t ht y hy hnz
    let R := tablero X b ρ
    let v := R.leer (R.padre t y)
    have he : y ∈ fibraHC R t v := memFibra.mpr ⟨hy,rfl⟩
    rcases lt_or_ge (radioVista D v) ρ with h | h
    · exact hc.salto i t ht v h y he hnz
    change |(n:ℝ) * (F i (R.leer y) - F i v)| ≤ B
    have hy' : R.leer y = v := leyDetenido hd t v h y he
    rw [hy',sub_self,mul_zero,abs_zero]
    exact hB
  intro i t ht x hx
  rcases lt_or_ge (radioVista D x) ρ with h | h
  · exact hc.deriva i t ht x hx h
  rw [sum_eq_zero,abs_zero]
  · exact mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg hA (hr.le.trans h))
  intro y hy
  rw [leyDetenido hd t x h y hy,sub_self,mul_zero,mul_zero]

end
end ReinasLeyHC2
