import ReinasMalla.GanaB

/-! # El operador físico gana un orden, con los cortes doce veces más finos. Demostrado.

La imagen es una suma sobre las seis hojas: la densidad, que es el factor de la hoja por una de las cuatro
integrales de un perfil cambiado (`GanaB`), y una constante. Cada integral gana un orden (`GanaA`). -/
namespace ReinasMalla
open Set ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 MeasureTheory
noncomputable section
open scoped Classical

theorem ga_extremos (j : Fin 6) : ((iniZ j:ℤ):ℝ) = origenHoja j ∧ ((finZ j:ℤ):ℝ) = finHoja j := by
  have v2 : ((2:Fin 6):ℕ) = 2 := rfl
  have v3 : ((3:Fin 6):ℕ) = 3 := rfl
  fin_cases j <;> norm_num [iniZ,finZ,origenHoja,finHoja,anchoHoja,Fin.ext_iff,v2,v3]

theorem ga_origenLe (j : Fin 6) : origenHoja j ≤ finHoja j := by
  have : 0 ≤ anchoHoja j := by unfold anchoHoja; split <;> norm_num
  unfold finHoja; linarith

theorem ga_campoMul {m p : ℕ} {L R : ℤ} {f g : ℝ → ℝ} (hf : Campo m p L R f) (hg : Campo m p L R g) :
    Campo m p L R fun z => f z * g z :=
  fun a b ha hab hb hl => regMul (hf a b ha hab hb hl) (hg a b ha hab hb hl)

/-- El perfil cambiado conserva la regularidad de sus cuatro factores. -/
theorem ga_nivel {m p : ℕ} {P : Perfil} (h : Nivel m p P) {φ : ℝ → ℝ} (j : Fin 6)
    (hφ : Campo m p (iniZ j) (finZ j) φ) : Nivel m p (ga_cambia P j φ) := by
  unfold ga_cambia
  have hj := j.isLt
  split_ifs with h0 h1 h2
  · obtain rfl : j = 0 := Fin.ext h0
    exact ⟨ga_campoMul h.fila hφ,h.columna,h.resta,h.suma⟩
  · obtain rfl : j = 1 := Fin.ext h1
    exact ⟨h.fila,ga_campoMul h.columna hφ,h.resta,h.suma⟩
  · have hc : j = 2 ∨ j = 3 := by omega
    refine ⟨h.fila,h.columna,ga_campoMul h.resta ?_,h.suma⟩
    rcases hc with rfl | rfl <;> exact hφ
  · have hc : j = 4 ∨ j = 5 := by omega
    refine ⟨h.fila,h.columna,h.resta,ga_campoMul h.suma ?_⟩
    rcases hc with rfl | rfl <;> exact hφ

/-- La integral de cada hoja gana un orden. -/
theorem ga_campoInt {m p : ℕ} (hm : 0 < m) {P : Perfil} (h : Nivel m p P) (i : Fin 6) :
    Campo (12*m) (p+1) (iniZ i) (finZ i) (ga_int i P) := by
  have hc : i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3) ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | (rfl | rfl) | rfl | rfl
  · exact ga_fila hm h.columna h.resta h.suma
  · exact ga_columna hm h.fila h.resta h.suma
  · exact ga_resta hm h.fila h.columna h.suma
  · exact ga_resta hm h.fila h.columna h.suma
  · exact ga_suma hm h.fila h.columna h.resta
  · exact ga_suma hm h.fila h.columna h.resta

theorem ga_campoFactor {m p : ℕ} {P : Perfil} (h : Nivel m p P) (i : Fin 6) :
    Campo m p (iniZ i) (finZ i) (ga_factor P i) := by
  have hc : i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3) ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | (rfl | rfl) | rfl | rfl
  exacts [h.fila,h.columna,h.resta,h.resta,h.suma,h.suma]

theorem ga_regTotal {ι : Type} (S : Finset ι) {a b : ℝ} {p : ℕ} {g : ι → ℝ → ℝ} (h : ∀ j, Reg a b p (g j)) :
    Reg a b p fun s => ∑ j ∈ S, g j s := by
  induction S using Finset.induction_on with
  | empty => simpa using regK a b p 0
  | insert j S hj ih => simpa only [Finset.sum_insert hj] using regSuma (h j) ih

/-- La imagen, escrita como suma sobre las seis hojas. -/
theorem ga_imagen {P : Perfil} (hp : Fisico P) {f : Linea → ℝ} {v : Espacio} (hf : Representa f v)
    (hc : ∀ j, ContinuousOn (fun z => f (j,z)) (Icc (origenHoja j) (finHoja j))) (i : Fin 6) (s : ℝ) :
    imagen P v (i,s) = ∑ j, (1/anchoHoja j) * (ga_parte P (fun z => f (j,z)) i j s +
      proy i j * ∫ z in origenHoja j..finHoja j, f (j,z)) := by
  obtain ⟨h1,h2⟩ := parL2 hp (i,s) f v hf
  obtain ⟨h3,h4⟩ := integralTab _ h1
  rw [imagen,h2,h4]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hf' : IntervalIntegrable (fun z => proy i j * f (j,z)) volume (origenHoja j) (finHoja j) := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul _
    rw [uIcc_of_le (ga_origenLe j)]
    exact hc j
  have e : ∀ z, Hfis P (j,z) (i,s) * f (j,z) =
      (if z ∈ activo (i,s) j then densidad P (ReinasOperador.recta (i,s) j) z * f (j,z) else 0) +
        proy i j * f (j,z) := by
    intro z
    rw [simetria P (j,z) (i,s),Hfis,add_mul,ite_mul,zero_mul]
  have hg : IntervalIntegrable (fun z => if z ∈ activo (i,s) j then
      densidad P (ReinasOperador.recta (i,s) j) z * f (j,z) else 0) volume (origenHoja j) (finHoja j) := by
    have := (h3 j).sub hf'
    simpa only [e,add_sub_cancel_right] using this
  simp only [e]
  rw [intervalIntegral.integral_add hg hf',intervalIntegral.integral_const_mul]
  rfl

theorem leyGana : LeyGana := by
  intro P hp p f v hf hfc i a b ha hab hb hl
  have hm : 0 < 12^p := by positivity
  have hN := regularidad hp p
  have hN' := regularidad hp (p+1)
  have hcont : ∀ j, ContinuousOn (fun z => f (j,z)) (Icc (origenHoja j) (finHoja j)) := fun j => by
    have := ga_continua hm (hfc j)
    rwa [(ga_extremos j).1,(ga_extremos j).2] at this
  have hl' : Limpio (12*12^p) a b := by rwa [← pow_succ']
  refine regIgual (f := fun s => ∑ j, (1/anchoHoja j) * ((if enlace i j then |detL i j| else 0) *
    (ga_factor P i s * ga_int i (ga_cambia P j fun z => f (j,z)) s) +
      proy i j * ∫ z in origenHoja j..finHoja j, f (j,z))) (ga_regTotal _ fun j => ?_) fun s hs => ?_
  · exact regMul (regK ..) (regSuma (regMul (regK ..) (regMul (ga_campoFactor hN' i a b ha hab hb hl)
      (ga_campoInt hm (ga_nivel hN j (hfc j)) i a b ha hab hb hl'))) (regK ..))
  · dsimp only
    rw [ga_imagen hp hf hcont]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ga_hoja P _ i j s ⟨ha.trans hs.1,hs.2.trans hb⟩]

end
end ReinasMalla
#print axioms ReinasMalla.leyGana
