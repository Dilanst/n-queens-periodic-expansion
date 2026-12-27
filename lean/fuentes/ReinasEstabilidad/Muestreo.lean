import ReinasEstabilidad.Base

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasTaylor Set
noncomputable section
open scoped Classical
variable {n : ℕ}

/-- Las cuatro bandas de los factores controlan también el producto por casilla. -/
theorem bandaMuestreo {y : Tabla n} {L U : ℝ} (hl : 0 < L)
    (hr : ∀ i, Real.exp (y.r i) ∈ Icc L U)
    (hc : ∀ j, Real.exp (y.c j) ∈ Icc L U)
    (hd : ∀ k, Real.exp (y.d k) ∈ Icc L U)
    (ha : ∀ k, Real.exp (y.a k) ∈ Icc L U) :
    Banda y (min L (L*L*L*L)) (max U (U*U*U*U)) := by
  have amplia {v : ℝ} (hv : v ∈ Icc L U) : v ∈ Icc (min L (L*L*L*L)) (max U (U*U*U*U)) :=
    ⟨(min_le_left _ _).trans hv.1, hv.2.trans (le_max_left _ _)⟩
  have prod {x v l u : ℝ} (hx : x ∈ Icc l u) (hv : v ∈ Icc L U) (h : 0 ≤ l) :
      x*v ∈ Icc (l*L) (u*U) :=
    ⟨mul_le_mul hx.1 hv.1 hl.le (h.trans hx.1),
      mul_le_mul hx.2 hv.2 (hl.le.trans hv.1) ((h.trans hx.1).trans hx.2)⟩
  refine ⟨fun i => amplia (hr i), fun j => amplia (hc j),
    fun k => amplia (hd k), fun k => amplia (ha k), ?_⟩
  intro i j
  have hrc := prod (hr i) (hc j) hl.le
  have hrcd := prod hrc (hd (idD i j)) (by positivity)
  have h := prod hrcd (ha (idA i j)) (by positivity)
  simp only [p,z,Real.exp_add]
  exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩

/-- Se deshace la normalización de las cuatro ecuaciones. La forma oblicua
incluye la holgura incluso cuando la fibra no contiene ninguna casilla. -/
theorem errorMuestreo {y : Tabla n} {F : Perfil} {ε : ℝ} (hn : 0 < n)
    (hm : Margenes n F ε)
    (hd : ∀ k, Real.exp (y.d k) = F.resta (nd n k))
    (ha : ∀ k, Real.exp (y.a k) = F.suma (na n k))
    (hp : ∀ i j, p y i j = peso F i j) : ErrorTabla y ε := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have escala (s b : ℝ) (h : |1/(n:ℝ)*s - b| ≤ ε) :
      |s - (n:ℝ)*b| ≤ (n:ℝ)*ε := by
    have e : (n:ℝ) * (1/(n:ℝ)*s - b) = s - (n:ℝ)*b := by
      rw [mul_sub,← mul_assoc,mul_one_div,div_self hn'.ne',one_mul]
    rw [← e,abs_mul,abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left h hn'.le
  have diagonal (s b : ℝ) (h : |1/(n:ℝ)*s - (1-b)| ≤ ε) :
      |s + (n:ℝ)*b - (n:ℝ)| ≤ (n:ℝ)*ε := by
    rw [show s + (n:ℝ)*b - n = s - (n:ℝ)*(1-b) by ring]
    exact escala _ _ h
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simpa only [hp,mul_one] using escala _ _ (hm.1 i)
  · intro j
    simpa only [hp,mul_one] using escala _ _ (hm.2.1 j)
  · intro k
    simp only [fibra,hp,hd]
    exact diagonal _ _ (hm.2.2.1 k)
  · intro k
    simp only [fibra,hp,ha]
    exact diagonal _ _ (hm.2.2.2 k)

/-- Los logaritmos se toman en los puntos medios de los ejes y en las
etiquetas completas de las oblicuas, con las mismas constantes para todo n. -/
theorem muestreo : LeyMuestreo := by
  intro F hf heq
  obtain ⟨⟨r,hr,er⟩,⟨c,hc,ec⟩,⟨d,hd,ed⟩,⟨a,ha,ea⟩⟩ := bandasPos hf
  obtain ⟨B,br,bc,bd,ba⟩ := cotaCompartida hf
  obtain ⟨A,hA,hM⟩ := margenesSegundo hf
  let L := min (min r c) (min d a)
  have hl : 0 < L := lt_min (lt_min hr hc) (lt_min hd ha)
  have hB : 0 < B := by
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    exact (hr.trans_le (er 0 h0)).trans_le ((le_abs_self _).trans (br.2.1 0 h0))
  refine ⟨min L (L*L*L*L),max B (B*B*B*B),A,lt_min hl (by positivity),
    hB.trans_le (le_max_left _ _),hA,?_⟩
  intro n hn
  have ha' (k : Fin (2*n)) : na n k ∈ Icc (0:ℝ) 2 := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold na
    exact ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
  have hd' (k : Fin (2*n)) : nd n k ∈ Icc (-1:ℝ) 1 := by
    change na n k - 1 ∈ _
    exact ⟨by linarith only [(ha' k).1],by linarith only [(ha' k).2]⟩
  have R (i : Fin n) : F.fila (medio i) ∈ Icc L B :=
    ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (er _ (marCentro i)),
      (le_abs_self _).trans (br.2.1 _ (marCentro i))⟩
  have C (j : Fin n) : F.columna (medio j) ∈ Icc L B :=
    ⟨((min_le_left _ _).trans (min_le_right _ _)).trans (ec _ (marCentro j)),
      (le_abs_self _).trans (bc.2.1 _ (marCentro j))⟩
  have D (k : Fin (2*n)) : F.resta (nd n k) ∈ Icc L B :=
    ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (ed _ (hd' k)),
      (le_abs_self _).trans (bd.2.1 _ (hd' k))⟩
  have S (k : Fin (2*n)) : F.suma (na n k) ∈ Icc L B :=
    ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (ea _ (ha' k)),
      (le_abs_self _).trans (ba.2.1 _ (ha' k))⟩
  let y : Tabla n := ⟨fun i => Real.log (F.fila (medio i)),
    fun j => Real.log (F.columna (medio j)),fun k => Real.log (F.resta (nd n k)),
    fun k => Real.log (F.suma (na n k))⟩
  have yr (i : Fin n) : Real.exp (y.r i) = F.fila (medio i) :=
    Real.exp_log (hl.trans_le (R i).1)
  have yc (j : Fin n) : Real.exp (y.c j) = F.columna (medio j) :=
    Real.exp_log (hl.trans_le (C j).1)
  have yd (k : Fin (2*n)) : Real.exp (y.d k) = F.resta (nd n k) :=
    Real.exp_log (hl.trans_le (D k).1)
  have ya (k : Fin (2*n)) : Real.exp (y.a k) = F.suma (na n k) :=
    Real.exp_log (hl.trans_le (S k).1)
  have nodos : IgualesNodos n (tablaPerfil y) F :=
    ⟨fun i => (pasoLee hn pasoMedio y.r i).trans (yr i),
     fun j => (pasoLee hn pasoMedio y.c j).trans (yc j),
     fun k => (pasoLee hn pasoNd y.d k).trans (yd k),
     fun k => (pasoLee hn pasoNa y.a k).trans (ya k)⟩
  have hp (i j : Fin n) : p y i j = peso F i j :=
    (pasoPeso (x:=y) hn i j).symm.trans (interpDiscreto nodos i j)
  refine ⟨y,?_,?_,errorMuestreo hn (hM n hn) yd ya hp,yr,yc,yd,ya,hp⟩
  · funext i
    exact congrArg Real.log (heq _ (marCentro i))
  · exact bandaMuestreo hl (fun i => by rw [yr]; exact R i) (fun j => by rw [yc]; exact C j)
      (fun k => by rw [yd]; exact D k) (fun k => by rw [ya]; exact S k)

end
end ReinasEstabilidad
