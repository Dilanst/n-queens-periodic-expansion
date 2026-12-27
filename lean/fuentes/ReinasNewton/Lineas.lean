import ReinasNewton.LineasMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasOperador Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {n : ℕ}

/-- Se agrupan las casillas por etiqueta antes de añadir la vacante.
La identidad de incidencia admite cualquier peso, también el linealizado. -/
theorem pruebaFibraLineal (y : Tabla n) (u : Indice n → ℝ)
    (F : Fin n → Fin n → Fin (2*n)) (v : Fin (2*n) → ℝ) :
    (∑ i, ∑ j, lineal y u i j * v (F i j)) = ∑ k, fibraLineal y u F k * v k := by
  simpa only [oblicua,mediaCelda,mediaLinea,one_mul,fibraLineal] using
    (oblicuaCeldas 1 (lineal y u) F v).symm

def ensayoLineas (y : Tabla n) (u : Indice n → ℝ) (t : Tabla n) :=
  (∑ i, (∑ j, lineal y u i j) * t.r i) +
  (∑ j, (∑ i, lineal y u i j) * t.c j) +
  (∑ k, (fibraLineal y u idD k + (n:ℝ)*vacanteD y u k) * t.d k) +
   ∑ k, (fibraLineal y u idA k + (n:ℝ)*vacanteA y u k) * t.a k

/-- Los cuatro ensayos puntuales detectan todas las ecuaciones, sin
necesidad de fijar un calibre para las coordenadas de la tabla. -/
theorem ensayoEquiv (y : Tabla n) (u : Indice n → ℝ) :
    Lineas y u ↔ ∀ t : Tabla n, ensayoLineas y u t = blanco t := by
  constructor
  · intro h t
    simp only [ensayoLineas,h.r,h.c,h.d,h.a,blanco]
  · intro h
    constructor
    · intro i
      simpa [ensayoLineas,blanco,mul_ite] using h ⟨fun j => if j = i then 1 else 0,0,0,0⟩
    · intro j
      simpa [ensayoLineas,blanco,mul_ite] using h ⟨0,fun i => if i = j then 1 else 0,0,0⟩
    · intro k
      simpa [ensayoLineas,blanco,mul_ite] using h ⟨0,0,fun l => if l = k then 1 else 0,0⟩
    · intro k
      simpa [ensayoLineas,blanco,mul_ite] using h ⟨0,0,0,fun l => if l = k then 1 else 0⟩

/-- Al descomponer el índice levantado, la masa n multiplica precisamente
las dos correcciones de las vacantes. -/
theorem ensayoLevanta (y : Tabla n) (s : Indice n → ℝ) (t : Tabla n) :
    (∑ i, masas n i * (Real.exp (levanta y i) +
      Real.exp (levanta y i) * (s i - levanta y i)) * levanta t i) =
    ensayoLineas y (s - levanta y) t := by
  let u := s - levanta y
  have hr : (∑ i, ∑ j, lineal y u i j * t.r i) =
      ∑ i, (∑ j, lineal y u i j) * t.r i := by simp only [sum_mul]
  have hc : (∑ i, ∑ j, lineal y u i j * t.c j) =
      ∑ j, (∑ i, lineal y u i j) * t.c j := by
    rw [sum_comm]
    simp only [sum_mul]
  have factor (v d : ℝ) : Real.exp v + Real.exp v * d = Real.exp v * (1+d) := by ring
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,
    Sum.elim_inl,Sum.elim_inr,one_mul,factor]
  change (∑ i, ∑ j, lineal y u i j * z t i j) +
    ((∑ k, (n:ℝ)*vacanteD y u k * t.d k) + ∑ k, (n:ℝ)*vacanteA y u k * t.a k) =
    ensayoLineas y u t
  simp only [z,mul_add,sum_add_distrib]
  rw [hr,hc,pruebaFibraLineal,pruebaFibraLineal]
  simp only [ensayoLineas,add_mul,sum_add_distrib]
  ring

theorem pasoLineas : LeyPasoLineas := by
  intro n y s
  rw [ensayoEquiv]
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun t => ?_⟩
    rw [← ensayoLevanta,← pruebaBlancoNewton]
    exact h _ ((memEspacioNewton _).mpr ⟨t,rfl⟩)
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro v hv
    obtain ⟨t,rfl⟩ := (memEspacioNewton _).mp hv
    rw [ensayoLevanta,pruebaBlancoNewton,h]

theorem incremento : LeyIncremento := by
  intro n y u
  have hy : levanta y ∈ espacioNewton n := (memEspacioNewton _).mpr ⟨y,rfl⟩
  rw [pasoLineas y _,add_sub_cancel_left]
  constructor
  · rintro ⟨hs,h⟩
    have hu := (espacioNewton n).sub_mem hs hy
    rw [add_sub_cancel_left] at hu
    exact ⟨hu,h⟩
  · exact fun h => ⟨(espacioNewton n).add_mem hy h.1,h.2⟩

theorem lineas : LeyLineas := by
  intro n F Y hY k
  have hk : Y k ∈ espacioNewton n := by
    cases k with
    | zero => exact (memEspacioNewton _).mpr ⟨muestraLog F n,hY.1.symm⟩
    | succ j => exact (hY.2 j).1
  have hs := hY.2 k
  refine ⟨(memEspacioNewton _).mp hk,(espacioNewton n).sub_mem hs.1 hk,?_⟩
  intro y hy
  rw [← hy] at hs ⊢
  exact ((pasoLineas y _).mp hs).2

theorem primerPaso : LeyPrimerPaso := by
  intro n F Y hY
  exact (lineas hY 0).2.2 (muestraLog F n) hY.1.symm

end
end ReinasNewton
