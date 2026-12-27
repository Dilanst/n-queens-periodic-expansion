import ReinasTercero.TerceroMeta
import ReinasCoste.Final
import ReinasCoste.Conteo

/-! # `LeyForma`, 1: enlaces, posiciones y grupos

`fo_E D F i j` dice que las identidades del diagrama obligan a los sitios i y j a estar en la misma línea de la
familia F. Aquí está lo que relaciona los enlaces con las posiciones:

- unas posiciones enteras cumplen las identidades si y sólo si respetan todos los enlaces (`fo_cumple`);
- dos sitios del mismo grupo están en la misma casilla (`fo_cumple_mismo`);
- al revés, dos sitios que coinciden en toda solución real de los enlaces son del mismo grupo (`fo_mismoDe`). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama
noncomputable section

variable {D : Diagrama} {F G : Fam} {i j a b : Fin D.q}

/-! ## Enlaces -/

/-- Las identidades obligan a i y j a estar en la misma línea de la familia F. -/
def fo_E (D : Diagrama) (F : Fam) (i j : Fin D.q) : Prop := ecu D F i j ∈ Submodule.span ℝ D.Ecu

theorem fo_E_unido (h : D.Unido F i j) : fo_E D F i j := rg_unido_mem h

theorem fo_E_vuelta (h : fo_E D F i j) : fo_E D F j i := by
  have e : ecu D F j i = -ecu D F i j := by funext x; simp only [ecu,Pi.neg_apply]; ring
  unfold fo_E
  rw [e]
  exact Submodule.neg_mem _ h

/-- Dentro de un grupo hay enlace en todas las familias. -/
theorem fo_E_mismo (h : D.Mismo i j) (F : Fam) : fo_E D F i j := by
  unfold fo_E
  rw [ecu_eq_dif]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h.1) (Submodule.smul_mem _ _ h.2)

/-- Un enlace se traslada dentro de los grupos de sus extremos. -/
theorem fo_E_lleva (hi : D.Mismo i a) (hj : D.Mismo j b) (h : fo_E D F i j) : fo_E D F a b :=
  rg_ecu_mismo hi hj h

/-- Entre grupos distintos hay enlace en una familia a lo sumo. -/
theorem fo_E_unica (hn : ¬ D.Mismo i j) (h : fo_E D F i j) (h' : fo_E D G i j) : F = G := by
  by_contra hne
  exact hn (rg_mismo_dos hne h h')

/-! ## Soluciones reales -/

/-- La forma de la familia F en un punto de coordenadas reales. -/
def fo_idx (F : Fam) (r c : ℝ) : ℝ := cf F 0 * r + cf F 1 * c

theorem fo_idx_entero (F : Fam) (r c : ℤ) : fo_idx F r c = ((idx F r c : ℤ) : ℝ) := by
  cases F <;> simp [fo_idx,cf,idx,sub_eq_add_neg]

/-- La ecuación de un enlace, contra un vector de coordenadas. -/
theorem fo_suma (F : Fam) (i j : Fin D.q) (y : D.Coord → ℝ) :
    ∑ x, ecu D F i j x * y x = fo_idx F (y (i,0)) (y (i,1)) - fo_idx F (y (j,0)) (y (j,1)) := by
  simp only [ecu,sub_mul,sum_sub_distrib]
  rw [ct_suma_sitio i (cf F) y,ct_suma_sitio j (cf F) y]
  rfl

/-- Lo que anula las identidades anula todo lo que se sigue de ellas. -/
theorem fo_orto {y : D.Coord → ℝ} (h : ∀ v ∈ D.Ecu, ∑ x, v x * y x = 0) :
    ∀ v ∈ Submodule.span ℝ D.Ecu, ∑ x, v x * y x = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simp
  | add v w _ _ hv hw => simp only [Pi.add_apply,add_mul,sum_add_distrib,hv,hw,add_zero]
  | smul c v _ hv => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hv,mul_zero]

/-- Una forma que no se sigue de las identidades la separa una solución real. -/
theorem fo_separa {v : D.Coord → ℝ} (hv : v ∉ Submodule.span ℝ D.Ecu) :
    ∃ y : D.Coord → ℝ, (∀ w ∈ Submodule.span ℝ D.Ecu, ∑ x, w x * y x = 0) ∧ ∑ x, v x * y x ≠ 0 := by
  classical
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hv inferInstance
  have e (w : D.Coord → ℝ) : ∑ x, w x * f (fun z => if x = z then 1 else 0) = f w := by
    rw [LinearMap.pi_apply_eq_sum_univ f w]; rfl
  refine ⟨fun x => f (fun z => if x = z then 1 else 0),fun w hw => ?_,?_⟩
  · rw [e]
    have : f w ∈ (Submodule.span ℝ D.Ecu).map f := Submodule.mem_map_of_mem hw
    rwa [hf0,Submodule.mem_bot] at this
  · rwa [e]

/-- Dos sitios que coinciden en toda solución real de los enlaces son del mismo grupo. -/
theorem fo_mismoDe (h : ∀ r c : Fin D.q → ℝ,
    (∀ F a b, fo_E D F a b → fo_idx F (r a) (c a) = fo_idx F (r b) (c b)) → r i = r j ∧ c i = c j) :
    D.Mismo i j := by
  have paso (k : Fin 2) : dif D k i j ∈ Submodule.span ℝ D.Ecu := by
    by_contra hn
    obtain ⟨y,hy,hne⟩ := fo_separa hn
    obtain ⟨h0,h1⟩ := h (fun a => y (a,0)) (fun a => y (a,1)) fun F a b hab => by
      have := hy _ hab
      rw [fo_suma] at this
      linarith
    apply hne
    fin_cases k
    · change ∑ x, dif D 0 i j x * y x = 0
      rw [← ecu_R,fo_suma]; rw [h0,h1]; ring
    · change ∑ x, dif D 1 i j x * y x = 0
      rw [← ecu_C,fo_suma]; rw [h0,h1]; ring
  exact ⟨paso 0,paso 1⟩

/-! ## Posiciones enteras -/

/-- Las posiciones que cumplen las identidades respetan todos los enlaces. -/
theorem fo_cumple {pos : Fin D.q → ℤ × ℤ} : Cumple D pos ↔
    ∀ F i j, fo_E D F i j → idx F (pos i).1 (pos i).2 = idx F (pos j).1 (pos j).2 := by
  constructor
  · intro h F i j hE
    let y : D.Coord → ℝ := fun x => if x.2 = 0 then ((pos x.1).1 : ℝ) else ((pos x.1).2 : ℝ)
    have hy : ∀ (F : Fam) (i j : Fin D.q), ∑ x, ecu D F i j x * y x =
        ((idx F (pos i).1 (pos i).2 : ℤ) : ℝ) - ((idx F (pos j).1 (pos j).2 : ℤ) : ℝ) := by
      intro F i j
      rw [fo_suma,← fo_idx_entero,← fo_idx_entero]
      simp [y]
    have h0 := fo_orto (y := y) (fun v hv => by
      obtain ⟨F,i,j,hu,rfl⟩ := hv
      rw [hy,h F i j hu,sub_self]) _ hE
    rw [hy] at h0
    exact_mod_cast sub_eq_zero.mp h0
  · intro h F i j hu
    exact h F i j (fo_E_unido hu)

/-- Dos sitios del mismo grupo están en la misma casilla. -/
theorem fo_cumple_mismo {pos : Fin D.q → ℤ × ℤ} (h : Cumple D pos) (hm : D.Mismo i j) : pos i = pos j :=
  Prod.ext (fo_cumple.mp h .R i j (fo_E_mismo hm _)) (fo_cumple.mp h .C i j (fo_E_mismo hm _))

end
end ReinasTercero
