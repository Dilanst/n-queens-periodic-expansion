import ReinasTercero.HojaFija

/-! # Módulo común de las reducciones de c₃, parte D: el intercambio de hojas y las líneas extremas

1. El núcleo no cambia al intercambiar las dos hojas de cada familia oblicua en sus dos argumentos, y la
   medida de las líneas tampoco. De ahí que σ conmute con K.
2. Las columnas de las líneas extremas son cero en el espacio, en las cuatro hojas oblicuas, y siguen siéndolo
   al aplicarles una potencia del operador. -/
namespace ReinasTercero
open ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 MeasureTheory Set
open scoped ENNReal
noncomputable section

/-! ## 1. El intercambio de hojas -/

/-- Par con impar en las diferencias y en las sumas. -/
def cambia : Fin 6 → Fin 6 := ![0,1,3,2,5,4]
def otraHoja (x : Linea) : Linea := (cambia x.1,x.2)

theorem cambiaDos (i : Fin 6) : cambia (cambia i) = i := by fin_cases i <;> rfl

theorem ejes (i : Fin 6) : ax (cambia i) = ax i ∧ ay (cambia i) = ay i ∧ omegaRC (cambia i) = omegaRC i := by
  have h1 : (cambia i).val = 1 ↔ i.val = 1 := by revert i; decide
  have h0 : (cambia i).val = 0 ↔ i.val = 0 := by revert i; decide
  have h2 : ((cambia i).val = 2 ∨ (cambia i).val = 3) ↔ (i.val = 2 ∨ i.val = 3) := by revert i; decide
  unfold ax ay omegaRC
  simp only [h0,h1,h2,and_self]

theorem enlaza (i j : Fin 6) : enlace (cambia i) (cambia j) ↔ enlace i j := by
  have h : ((cambia i).val < 2 ∨ (cambia j).val < 2 ∨ (cambia i).val % 2 ≠ (cambia j).val % 2) ↔
      (i.val < 2 ∨ j.val < 2 ∨ i.val % 2 ≠ j.val % 2) := by revert i j; decide
  unfold enlace detL
  rw [(ejes i).1,(ejes i).2.1,(ejes j).1,(ejes j).2.1,h]

/-- El núcleo es invariante por el intercambio simultáneo. -/
theorem nucleoHojas (P : Perfil) (x y : Linea) : Hfis P (otraHoja x) (otraHoja y) = Hfis P x y := by
  have hr : ReinasOperador.recta (otraHoja x) (otraHoja y).1 = ReinasOperador.recta x y.1 := by
    simp only [ReinasOperador.recta,otraHoja,detL,(ejes x.1).1,(ejes x.1).2.1,(ejes y.1).1,(ejes y.1).2.1]
  have ha : (otraHoja y).2 ∈ activo (otraHoja x) (otraHoja y).1 ↔ y.2 ∈ activo x y.1 := by
    simp only [activo,mem_setOf_eq,hr]
    exact and_congr_left fun _ => enlaza x.1 y.1
  have hp : proy (otraHoja x).1 (otraHoja y).1 = proy x.1 y.1 := by
    simp only [proy,otraHoja,(ejes x.1).2.2,(ejes y.1).2.2]
  unfold Hfis
  rw [hr,hp]
  congr 1
  by_cases h : y.2 ∈ activo x y.1
  · rw [if_pos h,if_pos (ha.mpr h)]; rfl
  · rw [if_neg h,if_neg fun k => h (ha.mp k)]

theorem medibleOtra : Measurable otraHoja :=
  ((measurable_of_finite cambia).comp measurable_fst).prodMk measurable_snd

/-- La medida de las líneas es invariante. -/
theorem medidaHojas : MeasurePreserving otraHoja tab tab := by
  have h (j : Fin 6) : Measure.map otraHoja (medidaHoja j) = medidaHoja (cambia j) := by
    have m (j : Fin 6) : Measurable (Prod.mk j : ℝ → Linea) := measurable_const.prodMk measurable_id
    have a1 : (cambia j).val < 2 ↔ j.val < 2 := by revert j; decide
    have a2 : (cambia j = 2 ∨ cambia j = 3) ↔ (j = 2 ∨ j = 3) := by revert j; decide
    have a : escHoja (cambia j) = escHoja j ∧ intervalo (cambia j) = intervalo j := by
      simp only [escHoja,intervalo,finHoja,origenHoja,anchoHoja,a1,a2,and_self]
    rw [medidaHoja,medidaHoja,simple,simple,Measure.map_smul,Measure.map_map medibleOtra (m j),a.1,a.2]
    rfl
  refine ⟨medibleOtra,?_⟩
  ext s hs
  rw [Measure.map_apply medibleOtra hs,tab,Measure.finset_sum_apply,Measure.finset_sum_apply]
  simp only [← Measure.map_apply medibleOtra hs,h]
  exact Fintype.sum_equiv ⟨cambia,cambia,cambiaDos,cambiaDos⟩ _ _ fun _ => rfl

/-- σ, el intercambio de hojas en el espacio: una isometría. -/
def sigma : Espacio →ₗᵢ[ℝ] Espacio := Lp.compMeasurePreservingₗᵢ ℝ otraHoja medidaHojas

theorem sigmaVale (v : Espacio) : (sigma v : Linea → ℝ) =ᵐ[tab] fun x => v (otraHoja x) :=
  Lp.coeFn_compMeasurePreserving v medidaHojas

theorem otraDos (x : Linea) : otraHoja (otraHoja x) = x := Prod.ext (cambiaDos x.1) rfl

/-- σ² = 1. -/
theorem sigmaDos (v : Espacio) : sigma (sigma v) = v := by
  apply Lp.ext
  refine (sigmaVale _).trans ?_
  have h := medidaHojas.quasiMeasurePreserving.ae_eq_comp (sigmaVale v)
  refine h.trans (Filter.Eventually.of_forall fun x => ?_)
  change v (otraHoja (otraHoja x)) = v x
  rw [otraDos]

/-- σ lleva la columna de una línea en la de la misma línea leída en la otra hoja. -/
theorem sigmaColumna {P : Perfil} (hp : Fisico P) (y : Linea) :
    sigma (columnas P y) = columnas P (otraHoja y) := by
  apply Lp.ext
  refine (sigmaVale _).trans ?_
  have h := medidaHojas.quasiMeasurePreserving.ae_eq_comp (filaL2 hp y).2
  refine (h.symm.trans (Filter.Eventually.of_forall fun x => ?_)).trans (filaL2 hp (otraHoja y)).2
  change Hfis P (otraHoja x) y = Hfis P x (otraHoja y)
  rw [← nucleoHojas P x (otraHoja y),otraDos]

/-- σ conmuta con el operador. -/
theorem sigmaConmuta {P : Perfil} (hp : Fisico P) (v : Espacio) :
    operador hp (sigma v) = sigma (operador hp v) := by
  have hi (x : Linea) : imagen P (sigma v) x = imagen P v (otraHoja x) := by
    change innerₗ Espacio (columnas P x) (sigma v) = innerₗ Espacio (columnas P (otraHoja x)) v
    rw [← sigmaColumna hp x,innerₗ_apply,innerₗ_apply,← sigma.inner_map_map (sigma (columnas P x)) v,sigmaDos]
  have k (w : Espacio) : (operador hp w : Linea → ℝ) =ᵐ[tab] imagen P w := by
    rw [(coincide hp).1 w]; exact (accionL2 hp w).2.symm
  apply Lp.ext
  refine (k _).trans ?_
  have h := medidaHojas.quasiMeasurePreserving.ae_eq_comp (k v)
  exact (Filter.EventuallyEq.of_eq (funext hi)).trans (h.symm.trans (sigmaVale _).symm)

/-- La hoja par y la impar de Φ se llevan una en otra. -/
theorem sigmaPotencia {P : Perfil} (hp : Fisico P) (k : ℕ) (y : Linea) :
    sigma (((operador hp)^k) (columnas P y)) = ((operador hp)^k) (columnas P (otraHoja y)) := by
  induction k with
  | zero => simpa using sigmaColumna hp y
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← sigmaConmuta,ih]

/-! ## 2. Las líneas extremas -/

/-- Las ocho líneas extremas de las hojas oblicuas. -/
def extrema (y : Linea) : Prop :=
  ((y.1 = 2 ∨ y.1 = 3) ∧ (y.2 = 1 ∨ y.2 = -1)) ∨ ((y.1 = 4 ∨ y.1 = 5) ∧ (y.2 = 0 ∨ y.2 = 2))

/-- Una línea extrema sólo toca el cuadrado en un vértice: en cada hoja la corta una línea como mucho. -/
theorem unVertice (P : Perfil) {y : Linea} (hy : extrema y) :
    ∃ X Y : ℝ, ∀ x, Hfis P x y ≠ 0 → x.2 = ax x.1 * X + ay x.1 * Y := by
  have hp (i : Fin 6) : proy i y.1 = 0 := by
    have : omegaRC y.1 = 0 := by rcases hy with ⟨h | h,_⟩ | ⟨h | h,_⟩ <;> rw [h] <;> rfl
    simp [proy,this]
  have en (x : Linea) (h : Hfis P x y ≠ 0) : enlace x.1 y.1 ∧
      ReinasOperador.dentro (ReinasOperador.recta x y.1) y.2 := by
    by_contra k
    refine h ?_
    unfold Hfis
    have k' : ¬ y.2 ∈ activo x y.1 := k
    rw [hp,if_neg k',add_zero]
  have ejeD : (ax 2 = 1 ∧ ay 2 = -1) ∧ (ax 3 = 1 ∧ ay 3 = -1) ∧ (ax 4 = 1 ∧ ay 4 = 1) ∧ ax 5 = 1 ∧
      ay 5 = 1 := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
      norm_num [ax,ay,show ((2:Fin 6):ℕ) = 2 from rfl,show ((3:Fin 6):ℕ) = 3 from rfl,
        show ((4:Fin 6):ℕ) = 4 from rfl,show ((5:Fin 6):ℕ) = 5 from rfl]
  obtain ⟨⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩,a5,b5⟩ := ejeD
  have key (A B : ℝ) (h : ∀ X Y : ℝ, X ∈ Icc (0:ℝ) 1 → Y ∈ Icc (0:ℝ) 1 → ax y.1 * X + ay y.1 * Y = y.2 →
      X = A ∧ Y = B) : ∃ X Y : ℝ, ∀ x, Hfis P x y ≠ 0 → x.2 = ax x.1 * X + ay x.1 * Y := by
    refine ⟨A,B,fun x hx => ?_⟩
    obtain ⟨h1,h2,h3⟩ := en x hx
    obtain ⟨e1,e2⟩ := rectas x y h1
    obtain ⟨u,v⟩ := h _ _ h2 h3 e2
    rw [← e1,u,v]
  rcases hy with ⟨h | h,k | k⟩ | ⟨h | h,k | k⟩
  · exact key 1 0 fun X Y hX hY e => by
      rw [h,k,a2,b2] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 0 1 fun X Y hX hY e => by
      rw [h,k,a2,b2] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 1 0 fun X Y hX hY e => by
      rw [h,k,a3,b3] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 0 1 fun X Y hX hY e => by
      rw [h,k,a3,b3] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 0 0 fun X Y hX hY e => by
      rw [h,k,a4,b4] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 1 1 fun X Y hX hY e => by
      rw [h,k,a4,b4] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 0 0 fun X Y hX hY e => by
      rw [h,k,a5,b5] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith
  · exact key 1 1 fun X Y hX hY e => by
      rw [h,k,a5,b5] at e; obtain ⟨_,_⟩ := hX; obtain ⟨_,_⟩ := hY; constructor <;> linarith

/-- La columna de una línea extrema es cero. -/
theorem columnaExtrema (P : Perfil) {y : Linea} (hy : extrema y) : columnas P y = 0 := by
  obtain ⟨X,Y,h⟩ := unVertice P hy
  have hf : tab univ ≠ ∞ := by rw [masaTab.1]; norm_num
  have z (j : Fin 6) (u : ℝ) : tab (franja j u 0) = 0 := by
    have h1 := masaTab.2.banda j u 0 le_rfl
    have h2 : tab (franja j u 0) ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
    rw [mul_zero] at h1
    have h3 := le_antisymm h1 measureReal_nonneg
    exact (measureReal_eq_zero_iff h2).mp h3
  have hz : (fun x => Hfis P x y) =ᵐ[tab] 0 := by
    have hs : {x | ¬ Hfis P x y = (0 : Linea → ℝ) x} ⊆ ⋃ j : Fin 6, franja j (ax j * X + ay j * Y) 0 := by
      intro x hx
      refine mem_iUnion.mpr ⟨x.1,rfl,?_⟩
      rw [h x hx,sub_self,abs_zero]
    exact measure_mono_null hs (measure_iUnion_null fun j => z j _)
  unfold columnas clase
  split_ifs with hm
  · exact (MemLp.toLp_eq_toLp_iff hm MemLp.zero).mpr hz |>.trans (MemLp.toLp_zero _)
  · rfl

/-- Lo mismo tras una potencia del operador: Φ es cero en los extremos, en las dos hojas. -/
theorem potenciaExtrema {P : Perfil} (hp : Fisico P) (k : ℕ) {y : Linea} (hy : extrema y) :
    ((operador hp)^k) (columnas P y) = 0 := by rw [columnaExtrema P hy,map_zero]

end
end ReinasTercero
#print axioms ReinasTercero.nucleoHojas
#print axioms ReinasTercero.medidaHojas
#print axioms ReinasTercero.sigmaPotencia
#print axioms ReinasTercero.potenciaExtrema
