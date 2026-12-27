import ReinasRefina.Centros
import ReinasRefina.Secciones
namespace ReinasRefina.Centros
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

open ReinasDoble.Cubo

variable {n p m : ℕ}

def junta (f : PuntoV n → ℝ) (x : PuntoV n) := (f x + f (vuelta n x))/2

theorem conserva (f : PuntoV n → ℝ) :
    promedioPlano (junta f) = promedioPlano f := by
  unfold promedioPlano junta
  rw [← sum_div, sum_add_distrib, Equiv.sum_comp]
  ring

theorem reune (hn : 0<n) (hp : 0<p) (f : PuntoV n → ℝ) (g : PuntoV (p*n) → ℝ) :
    promedioPlano g - promedioPlano f =
      (∑ x : PuntoV n, ∑ r : PuntoV p, (junta g (bloque n p (x,r)) - junta f x)) /
        ((p:ℝ)*n)^2 := by
  rw [← conserva f, ← conserva g, promedioPlano, promedioPlano, ← Equiv.sum_comp (bloque n p) (junta g),
    Fintype.sum_prod_type, Nat.cast_mul]
  simp only [sum_sub_distrib, sum_const, card_univ, PuntoV, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  field_simp; ring

theorem borde (hn : 0<n) (hp : 0<p) (C M : ℝ) :
    (∑ x : PuntoV n, ∑ _ : PuntoV p,
        (C/n + if x.1.val+1<n then 0 else 2*M)) / ((p:ℝ)*n)^2 =
      (C+2*M)/n := by
  have e : ∀ i : Fin n, (if i.val+1<n then (0:ℝ) else 2*M) =
      if i = (⟨n-1,by omega⟩ : Fin n) then 2*M else 0 := by
    intro i
    by_cases hi : i.val+1<n
    · have ne : i ≠ (⟨n-1,by omega⟩ : Fin n) := by
        intro h; have := congrArg Fin.val h; simp only at this; omega
      simp [hi,ne]
    · have eq : i = (⟨n-1,by omega⟩ : Fin n) := Fin.ext (by simp; omega)
      rw [if_neg hi, if_pos eq]
  rw [Fintype.sum_prod_type]
  simp only [e,sum_const, card_univ, PuntoV, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  field_simp; ring

structure Prueba (n : ℕ) where
  m : ℕ
  le : n ≤ m
  x : PuntoV n
  y : PuntoV m
  vinculo : cerca x y

def Concorde (u : (n : ℕ) → PuntoV n → ℝ) : Prop :=
  Par Prueba (fun n i => u n i.x) (fun _ i => u i.m i.y)

variable {u : (n : ℕ) → PuntoV n → ℝ}

theorem acotada (h : Concorde u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ x : PuntoV n, |u n x| ≤ M := by
  obtain ⟨M,hM,hb⟩ := h
  refine ⟨M,hM,?_⟩
  filter_upwards [hb] with n hn x
  have he : cerca x x := ⟨rfl,by simp; positivity,by simp; positivity⟩
  exact (hn ⟨n,le_rfl,x,x,he⟩).1

theorem cotaJunta (hn : 0<n) (hp : 0<p) {C M : ℝ} (hc : 0 ≤ C)
    (f : PuntoV n → ℝ) (g : PuntoV (p*n) → ℝ)
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ y, |g y| ≤ M)
    (h : ∀ x y, cerca x y → (n:ℝ)*|f x - g y| ≤ C) :
    |promedioPlano g - promedioPlano f| ≤ (C+2*M)/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : ∀ x y, cerca x y → |g y - f x| ≤ C/n := by
    intro x y hxy
    rw [abs_sub_comm,le_div_iff₀ hn',mul_comm]
    exact h x y hxy
  rw [reune hn hp, abs_div, abs_of_nonneg (sq_nonneg ((p:ℝ)*n)), ← borde hn hp C M]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  let y := bloque n p (x,r)
  change |junta g y - junta f x| ≤ _
  unfold junta
  rw [abs_le]
  split_ifs with hi
  · rcases empareja hp hi r with ⟨a,b⟩ | ⟨a,b⟩
    · have va := abs_le.mp (hb x y a)
      have vb := abs_le.mp (hb (vuelta n x) (vuelta (p*n) y) b)
      constructor <;> linarith
    · have va := abs_le.mp (hb x (vuelta (p*n) y) a)
      have vb := abs_le.mp (hb (vuelta n x) y b)
      constructor <;> linarith
  · have hz : 0 ≤ C/(n:ℝ) := by positivity
    have a := abs_le.mp (hf x)
    have b := abs_le.mp (hf (vuelta n x))
    have c := abs_le.mp (hg y)
    have d := abs_le.mp (hg (vuelta (p*n) y))
    constructor <;> linarith

theorem tasa (h : Concorde u) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
      |promedioPlano (u (p*n)) - promedioPlano (u n)| ≤ D/n := by
  obtain ⟨M,_,hm⟩ := acotada h
  obtain ⟨C,hc,hb⟩ := h
  obtain ⟨k,hk⟩ := eventually_atTop.1 hm
  refine ⟨C+2*M,?_⟩
  filter_upwards [eventually_ge_atTop k, hb, eventually_gt_atTop 0] with n hn hi hn' p hp
  have he := Nat.le_mul_of_pos_left n hp
  exact cotaJunta hn' hp hc _ _ (hk n hn) (hk _ (hn.trans he))
    fun x y hy => (hi ⟨p*n,he,x,y,hy⟩).2.2

theorem porMallas (h : Concorde u) :
    ReinasDoble.Fijos.Estable (fun n => promedioPlano (u n)) := by
  intro p hp
  obtain ⟨D,hD⟩ := tasa h
  have hd := hD.mono (fun _ hj => hj p hp)
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0))
  simpa only [Real.norm_eq_abs] using hd


/-- Paso por la malla común nm. El error a la malla común no contiene el
factor de refinamiento. Cerramos el límite y su tasa sin suponer la convergencia
de la segunda respuesta de la inversa. -/
theorem limiteConTasa (h : Concorde u) :
    ∃ a D : ℝ, Tendsto (fun n => promedioPlano (u n)) atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |promedioPlano (u n) - a| ≤ D/n := by
  obtain ⟨D,hD⟩ := tasa h
  let v := fun n => promedioPlano (u n)
  have lim : Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have cau : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hD.and ((eventually_gt_atTop 0).and
      (lim.eventually (gt_mem_nhds (show 0 < ε/2 by linarith)))))
    refine ⟨N,?_⟩
    intro n hn m hm
    have a : |v (m*n)-v n| < ε/2 := ((hN n hn).1 m (hN m hm).2.1).trans_lt (hN n hn).2.2
    have b : |v (n*m)-v m| < ε/2 := ((hN m hm).1 n (hN n hn).2.1).trans_lt (hN m hm).2.2
    rw [Nat.mul_comm n m] at b
    rw [Real.dist_eq]
    refine (abs_sub_le _ (v (m*n)) _).trans_lt ?_
    rw [abs_sub_comm (v n)]
    linarith
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨a,D,ha,?_⟩
  filter_upwards [hD,eventually_gt_atTop 0] with n hn hn'
  rw [abs_sub_comm]
  apply le_of_tendsto ((ha.comp (ReinasDoble.Fijos.porFijo hn')).sub_const (v n)).abs
  filter_upwards [eventually_gt_atTop 0] with m hm
  change |v (n*m)-v n| ≤ _
  rw [Nat.mul_comm]
  exact hn m hm

variable {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

abbrev Valor := (n : ℕ) → PuntoV n → ℝ

def pesoV (P : Perfil) : Valor := fun _ x => ReinasEnergia.peso P x.1 x.2
def areaV (P : Perfil) : Valor :=
  fun _ x => cuatroAreas (perfilPot P 2) (medio x.1) (medio x.2)
def caraJ (N : Nucleo Linea ReinasL2.Espacio) (i j : Fin 4) : Valor :=
  fun _ x => N.J (ReinasEnergia.caras x.1 x.2 i) (ReinasEnergia.caras x.1 x.2 j)
def cargaV (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) : Valor :=
  fun n => ReinasMetas.Malla.accion (muestraJ N.J n) (areas P)

def Vecinas (u : Valor) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ {n m : ℕ} (x : PuntoV n) (y : PuntoV m),
    cerca x y → |u m y - u n x| ≤ L/n

def Uniforme (u : Valor) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ x, |u n x| ≤ B

theorem deVecinas {u : Valor} (hu : Uniforme u) (hc : Vecinas u) : Concorde u := by
  obtain ⟨B,hb,hB⟩ := hu
  obtain ⟨L,hl,hL⟩ := hc
  obtain ⟨k,hk⟩ := eventually_atTop.1 hB
  refine ⟨B+L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with n hn hn' t
  refine ⟨(hk n hn t.x).trans (le_add_of_nonneg_right hl),
    (hk t.m (hn.trans t.le) t.y).trans (le_add_of_nonneg_right hl),?_⟩
  rw [abs_sub_comm, mul_comm]
  exact ((le_div_iff₀ (by exact_mod_cast hn' : (0:ℝ)<n)).mp (hL _ _ t.vinculo)).trans
    (le_add_of_nonneg_left hb)

theorem leeCara (hn : 0<n) (N : Nucleo Linea ReinasL2.Espacio)
    (x : PuntoV n) (i j : Fin 4) :
    (n:ℝ)*muestraJ N.J n (caraFisicaV hn x i) (caraFisicaV hn x j) = caraJ N i j n x := by
  have hz : (0:ℝ)<n := by exact_mod_cast hn
  simp only [muestraJ,dif_pos hn,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
    muestraInv,Matrix.of_apply,fotoCeldaV,caraJ]
  field_simp

theorem comparacionCara (hN : nucleoFisicoJ P N) (i j : Fin 4) :
    Concorde (caraJ N i j) := by
  obtain ⟨C,hc,hC⟩ := cambioCaras hN
  refine deVecinas ?_ ⟨C,hc,fun x y h => (hC x y h.1 h.2.1 h.2.2).2 i j⟩
  obtain ⟨B,hb,hB⟩ := precioMuestra hN
  refine ⟨B,hb,?_⟩
  filter_upwards [hB, eventually_gt_atTop 0] with n hn hn' x
  have ha : (0:ℝ)<n := by exact_mod_cast hn'
  rw [← leeCara hn',abs_mul,abs_of_pos ha,mul_comm]
  exact (le_div_iff₀ ha).mp (hn _ _)

theorem comparacionPeso (hN : nucleoFisicoJ P N) : Concorde (pesoV P) := by
  obtain ⟨C,hc,hC⟩ := cambioCaras hN
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  exact deVecinas ⟨B,hb,Eventually.of_forall (fun n x => hB n x.1 x.2)⟩
    ⟨C,hc,fun x y h => (hC x y h.1 h.2.1 h.2.2).1⟩

theorem uniformeCarga (hN : nucleoFisicoJ P N) : Uniforme (cargaV P N) := by
  obtain ⟨D,hd,hD⟩ := precioMuestra hN
  obtain ⟨M,hm,hM⟩ := cotaAreas hN.choose
  refine ⟨24*D*M,by positivity,?_⟩
  filter_upwards [hD,eventually_gt_atTop 0] with n hn hn' x
  exact accionMuestra hn' hm hd (hM n hn') hn x

theorem sumaFija {ι : Type} (s : Finset ι) (u : ι → Valor)
    (h : ∀ i, Concorde (u i)) : Concorde (fun n x => ∑ i ∈ s, u i n x) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold Concorde
    simp only [sum_empty]
    exact cte Prueba 0
  | @insert i s hi ih =>
    unfold Concorde at *
    simp only [sum_insert hi]
    exact (h i).mas ih

theorem reescribe (hn : 0<n) (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (x : PuntoV n) :
    pieza P (muestraJ N.J n) x =
      lectura (pesoV P n x) (∑ i, ∑ j, caraJ N i j n x) (∑ i, caraJ N i i n x)
        (areaV P n x) (cargaV P N n x) := by
  have hz : cargaV P N n x = ∑ i, respuesta P (muestraJ N.J n) (caraFisicaV hn x i) :=
    sumaCarasV hn x (respuesta P (muestraJ N.J n))
  rw [piezaPorCaras hn,hz]
  simp only [mul_sum,leeCara,pesoV,areaV]

theorem comparacionPieza (hN : nucleoFisicoJ P N)
    (ha : Vecinas (areaV P)) (hz : Concorde (cargaV P N)) :
    Concorde (fun n => pieza P (muestraJ N.J n)) := by
  obtain ⟨B,hb,hB⟩ := cotaCuatroAreas hN.choose
  have ar : Concorde (areaV P) := deVecinas
    ⟨B,hb,(eventually_gt_atTop 0).mono fun n hn => hB n hn⟩ ha
  have t := sumaFija univ (fun i n x => ∑ j, caraJ N i j n x)
    (fun i => sumaFija univ (caraJ N i) (comparacionCara hN i))
  have d := sumaFija univ (fun i => caraJ N i i) (fun i => comparacionCara hN i i)
  have w := comparacionPeso hN
  have e := t
  have b := d
  have a := ar
  have z := hz
  unfold Concorde at w e b a z ⊢
  let c := cte Prueba
  have part1 := ((c 3 |>.por e).menos ((c (3/2)).por b)).por (w.pot 2)
  have part2 := (((c (3/2)).por (e.menos b)).por w).por a
  have aux := ((c (9/2)).por (w.pot 2)).mas (((e.menos b).por w).por (c (1/2)))
  have q := (part1.menos part2).menos (((c 3).por aux).por z)
  apply q.igual
  filter_upwards [eventually_gt_atTop 0] with n hn i
  exact ⟨(reescribe hn P N i.x).symm,(reescribe (lt_of_lt_of_le hn i.le) P N i.y).symm⟩

end
end ReinasRefina.Centros

