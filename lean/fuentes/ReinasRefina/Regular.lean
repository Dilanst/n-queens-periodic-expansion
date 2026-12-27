import ReinasDoble.InversaMalla

namespace ReinasRefina
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {n m : ℕ}

/-- La cota es simultánea para las seis copias cerradas. No se intercambian
las copias de distinta paridad ni se descartan las caras de coincidencia. -/
def ModuloRegular (N : Nucleo Linea ReinasL2.Espacio) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (i j : Fin 6) (s t u v : ℝ),
    Dom i s → Dom i t → Dom j u → Dom j v →
    |ReinasOperador.correccion N (i,t) (j,v) - ReinasOperador.correccion N (i,s) (j,u)| ≤
      C * (|t-s| + |v-u|)

theorem moduloRegular {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) : ∃ C, ModuloRegular N C := by
  obtain ⟨hp,hH,hc,hq,hK⟩ := hN
  obtain ⟨δ,hδ,_,d⟩ := datosFisicos hp
  obtain ⟨W,_,_,_,hk,hl⟩ := nucleoHilbert (Hfis P) (ReinasL2.columnas P)
    (ReinasL2.operador hp) (simetria P) d.adj d.pos d.energia
  have eK : N.K = W.K := hK.trans hk.symm
  have eL : N.L = W.L := by
    calc
      _ = N.L * ((1+W.K)*W.L) := by rw [W.der,mul_one]
      _ = W.L := by rw [← mul_assoc,← eK,N.izq,one_mul]
  rw [← eL] at hl
  have sec : Secciones N ReinasL2.Representa := by
    unfold Secciones
    rw [hH,hc,hq,hK]
    exact ⟨d.resta,d.fila,d.accion⟩
  have em : Empareja N ReinasL2.Representa tab := by
    constructor
    · rw [hH]; exact d.integrable
    · rw [hH,hq,hc]; exact d.par
  obtain ⟨M,hM⟩ := controlH hp
  have hm := hM.1
  have hh : ∀ x y, |N.H x y| ≤ M := by rw [hH]; exact hM.2.1
  letI : IsFiniteMeasure tab := ⟨by rw [masaTab.1]; norm_num⟩
  have hcol := cotaIntegral N tab sec hq em hh masaTab.2.total
    (show 0 ≤ 3*M by positivity) (by nlinarith [sq_nonneg M])
  have est := correccionHilbert N sec hq hδ hm (show 0 ≤ 3*M by positivity) hl hh hcol
  have hv := variacionFisicaCon saltoH N tab em hH hM masaTab.2
  refine ⟨390*M*costeHilbert δ M (3*M),by unfold costeHilbert; positivity,?_⟩
  intro i j s t u v hs ht hu hw
  have e := (est.cambio _ _ (j,v) _ (hv i s t hs ht)).1
  have f := (est.cambio _ _ (i,s) _ (hv j u v hu hw)).2
  refine (abs_sub_le _ (ReinasOperador.correccion N (i,s) (j,v)) _).trans ?_
  exact (add_le_add e f).trans_eq (by ring)

/-- La proyección se puede evaluar en el centro grueso conservando
la hoja fina, incluso si el factor de refinamiento es par. -/
def puntoHoja (i : Fin 6) (x y : ℝ) : Linea := (i,ax i*x+ay i*y)

theorem domPuntoHoja (i : Fin 6) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Dom i (puntoHoja i x y).2 := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  fin_cases i <;> norm_num [puntoHoja,Dom,ax,ay,Set.mem_Icc,geo3val,geo4val,geo5val] <;>
    constructor <;> linarith

theorem distanciaPuntoHoja (i : Fin 6) (x y u v : ℝ) :
    |(puntoHoja i u v).2 - (puntoHoja i x y).2| ≤ |u-x| + |v-y| := by
  have he : (puntoHoja i u v).2 - (puntoHoja i x y).2 = ax i*(u-x)+ay i*(v-y) := by
    simp only [puntoHoja]; ring
  have hb : |ax i| ≤ 1 ∧ |ay i| ≤ 1 := by unfold ax ay; split_ifs <;> norm_num
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hb.1)
    (mul_le_of_le_one_left (abs_nonneg _) hb.2)

def centroHoja (p : PuntoV n) (i : Fin 6) := puntoHoja i (medio p.1) (medio p.2)

def distanciaCentro (p : PuntoV n) (q : PuntoV m) :=
  |medio q.1 - medio p.1| + |medio q.2 - medio p.2|

theorem centroCara (p : PuntoV n) (i : Fin 4) :
    centroHoja p (ReinasEnergia.caras p.1 p.2 i).1 = ReinasEnergia.caras p.1 p.2 i :=
  Prod.ext rfl (geoCara p.1 p.2 i).2.2

theorem ModuloRegular.centros {N : Nucleo Linea ReinasL2.Espacio} {C : ℝ}
    (h : ModuloRegular N C) (p r : PuntoV n) (q s : PuntoV m) (i j : Fin 6) :
    |ReinasOperador.correccion N (centroHoja q i) (centroHoja s j) -
      ReinasOperador.correccion N (centroHoja p i) (centroHoja r j)| ≤
      C*(distanciaCentro p q + distanciaCentro r s) := by
  have he := h.2 i j _ _ _ _
    (domPuntoHoja i (geoMedio p.1) (geoMedio p.2))
    (domPuntoHoja i (geoMedio q.1) (geoMedio q.2))
    (domPuntoHoja j (geoMedio r.1) (geoMedio r.2))
    (domPuntoHoja j (geoMedio s.1) (geoMedio s.2))
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (distanciaPuntoHoja i _ _ _ _)
    (distanciaPuntoHoja j _ _ _ _)) h.1)

/-- El criterio entero de pertenencia a una celda no requiere
elegir una biyección concreta para reagrupar la suma. -/
def refinaIndice (i : Fin n) (a : Fin (m*n)) : Prop :=
  m*i.val ≤ a.val ∧ a.val < m*(i.val+1)

def refinaCentro (p : PuntoV n) (q : PuntoV (m*n)) : Prop :=
  refinaIndice p.1 q.1 ∧ refinaIndice p.2 q.2

theorem refinaPorResto (i : Fin n) (a : Fin (m*n)) (k : Fin m)
    (he : a.val = m*i.val + k.val) : refinaIndice i a := by
  rw [refinaIndice,he,Nat.mul_add,Nat.mul_one]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left k.isLt _⟩

theorem refinaIndice.medio {i : Fin n} {a : Fin (m*n)} (h : refinaIndice i a) :
    |ReinasEnergia.medio a - ReinasEnergia.medio i| ≤ 1/(2*n:ℝ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hm : 0 < m := by
    by_contra e
    have hz : m = 0 := by omega
    have := Nat.zero_lt_of_lt a.isLt
    rw [hz,zero_mul] at this
    omega
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have h₁ : (m:ℝ)*i.val ≤ a.val := by exact_mod_cast h.1
  have h₂ : (a.val:ℝ)+1 ≤ (m:ℝ)*(i.val+1) := by exact_mod_cast h.2
  simp only [ReinasEnergia.medio,Nat.cast_mul]
  rw [div_mul_eq_div_div,← sub_div,abs_div,abs_of_pos hn',div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hn'.le
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hm',div_le_iff₀ hm']
  constructor <;> linarith

theorem refinaCentro.distancia {p : PuntoV n} {q : PuntoV (m*n)} (h : refinaCentro p q) :
    distanciaCentro p q ≤ 1/(n:ℝ) :=
  (add_le_add h.1.medio h.2.medio).trans_eq (by ring)

theorem ModuloRegular.refinamiento {N : Nucleo Linea ReinasL2.Espacio} {C : ℝ}
    (h : ModuloRegular N C) {p r : PuntoV n} {q s : PuntoV (m*n)}
    (hq : refinaCentro p q) (hs : refinaCentro r s) (i j : Fin 6) :
    |ReinasOperador.correccion N (centroHoja q i) (centroHoja s j) -
      ReinasOperador.correccion N (centroHoja p i) (centroHoja r j)| ≤ 2*C/n :=
  (h.centros p r q s i j).trans ((mul_le_mul_of_nonneg_left
    (add_le_add hq.distancia hs.distancia) h.1).trans_eq (by ring))

/-- Se permiten simultáneamente las dos casillas y todas sus coincidencias.
La estimación es uniforme incluso en el factor de subdivisión. -/
theorem regularUniforme {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (p r : PuntoV n) (q s : PuntoV (m*n)),
      refinaCentro p q → refinaCentro r s → ∀ i j : Fin 6,
      |ReinasOperador.correccion N (centroHoja q i) (centroHoja s j) -
        ReinasOperador.correccion N (centroHoja p i) (centroHoja r j)| < ε := by
  obtain ⟨C,h⟩ := moduloRegular hN
  have ht : Tendsto (fun n : ℕ => 2*C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  intro m p r q s hq hs i j
  exact (h.refinamiento hq hs i j).trans_lt hn

/-- Acoplamiento por la paridad de la diferencia. Fija también la
paridad de la etiqueta de suma, que es la opuesta. -/
def parCentro (p : PuntoV n) := ((p.1.val:ℤ)-p.2.val) % 2

theorem hojasCarasCentro {p : PuntoV n} {q : PuntoV m} (he : parCentro p = parCentro q)
    (i : Fin 4) : (ReinasEnergia.caras p.1 p.2 i).1 = (ReinasEnergia.caras q.1 q.2 i).1 := by
  have h {k : ℕ} (r : PuntoV k) :
      ((ReinasEnergia.caras r.1 r.2 2).1,(ReinasEnergia.caras r.1 r.2 3).1) =
      if parCentro r = 0 then (2,5) else (3,4) := by
    have hk : 0 < k := Nat.zero_lt_of_lt r.1.isLt
    rw [← fotoCeldaV hk r 2,← fotoCeldaV hk r 3]
    exact hojasConjuntasV hk r
  have e := h p
  rw [he,← h q] at e
  fin_cases i
  · rfl
  · rfl
  · have h₁ := congrArg Prod.fst e
    exact h₁
  · have h₂ := congrArg Prod.snd e
    exact h₂

theorem ModuloRegular.caras {N : Nucleo Linea ReinasL2.Espacio} {C : ℝ}
    (h : ModuloRegular N C) {p r : PuntoV n} {q s : PuntoV m}
    (hq : parCentro p = parCentro q) (hs : parCentro r = parCentro s) (i j : Fin 4) :
    |ReinasOperador.correccion N (ReinasEnergia.caras q.1 q.2 i) (ReinasEnergia.caras s.1 s.2 j) -
      ReinasOperador.correccion N (ReinasEnergia.caras p.1 p.2 i) (ReinasEnergia.caras r.1 r.2 j)| ≤
      C*(distanciaCentro p q + distanciaCentro r s) := by
  have he := h.centros p r q s (ReinasEnergia.caras p.1 p.2 i).1 (ReinasEnergia.caras r.1 r.2 j).1
  rw [centroCara p i,centroCara r j,hojasCarasCentro hq i,hojasCarasCentro hs j,
    centroCara q i,centroCara s j] at he
  exact he

end
end ReinasRefina
