import ReinasEstabilidad.NewtonMeta
import ReinasEstabilidad.Balance

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia Finset
noncomputable section
variable {n : ℕ}

/-- El espacio de trabajo es exactamente la imagen de las cuatro familias.
No hace falta elegir representantes para el calibre de filas y columnas. -/
def espacioNewton (n : ℕ) : Submodule ℝ (Indice n → ℝ) where
  carrier := Set.range (@levanta n)
  zero_mem' := by
    refine ⟨⟨0,0,0,0⟩,?_⟩
    funext i
    rcases i with ij|k|k <;> simp [levanta,z]
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨⟨x.r + y.r,x.c + y.c,x.d + y.d,x.a + y.a⟩,?_⟩
    funext i
    rcases i with ij|k|k
    · simp only [levanta,Sum.elim_inl,z,Pi.add_apply]
      ring
    · rfl
    · rfl
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    refine ⟨⟨a • x.r,a • x.c,a • x.d,a • x.a⟩,?_⟩
    funext i
    rcases i with ij|k|k
    · simp only [levanta,Sum.elim_inl,z,Pi.smul_apply,smul_add]
    · rfl
    · rfl

theorem memEspacioNewton (u : Indice n → ℝ) :
    u ∈ espacioNewton n ↔ ∃ x : Tabla n, levanta x = u := Iff.rfl

/-- Cada casilla aporta una unidad a sus dos oblicuas. Para completar el
segundo miembro se añade n menos la longitud, también en las fibras vacías. -/
def blancoNewton (n : ℕ) : Indice n → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim
    (fun k => (n:ℝ) - (sitio idD k).card)
    (fun k => (n:ℝ) - (sitio idA k).card))

theorem pruebaBlancoNewton (t : Tabla n) :
    (∑ i, blancoNewton n i * levanta t i) = blanco t := by
  have hr : (∑ i, ∑ _j : Fin n, t.r i) = ∑ i, (n:ℝ)*t.r i := by simp
  have hc : (∑ _i : Fin n, ∑ j, t.c j) = ∑ j, (n:ℝ)*t.c j := by
    rw [sum_comm]
    simp
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,blancoNewton,levanta,
    Sum.elim_inl,Sum.elim_inr,one_mul,z,sub_mul,sum_add_distrib,sum_sub_distrib,blanco]
  rw [hr,hc,costeFibras idD t.d,costeFibras idA t.a]
  ring

theorem raizTabla {x : Tabla n} (hx : Exacta x) :
    RaizProy (espacioNewton n) (masas n) (blancoNewton n) (levanta x) := by
  refine ⟨(memEspacioNewton _).mpr ⟨x,rfl⟩,?_⟩
  intro u hu
  obtain ⟨t,rfl⟩ := (memEspacioNewton u).mp hu
  have h : trabajo x t = blanco t := pruebaLineal hx t
  rw [pruebaBlancoNewton,← h]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,
    Sum.elim_inl,Sum.elim_inr,trabajo,p,one_mul,mul_sum,mul_assoc,add_assoc]

theorem masaNewton (n : ℕ) : (∑ i, masas n i) = 5*(n:ℝ)^2 := by
  simp [Fintype.sum_sum_type,masas]
  ring

theorem levantaFisico : LeyLevanta := by
  intro n hn
  refine ⟨?_,(masaNewton n).le,espacioNewton n,blancoNewton n,memEspacioNewton,
    fun _ hx => raizTabla hx⟩
  rintro (ij|k)
  · exact le_rfl
  · change (1:ℝ) ≤ n
    exact_mod_cast (show 1 ≤ n from hn)

end
end ReinasEstabilidad
