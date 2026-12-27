import ReinasMetas.Malla

namespace ReinasMetas.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
variable {n : ℕ}

/-- La identificación de la función inversa depende sólo del perfil.
La identidad se prueba también sobre las trazas de dimensión menor. -/
theorem unicaJ {P : Perfil} {N W : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) (hW : nucleoFisicoJ P W) : N.J = W.J := by
  obtain ⟨_,he,hc,hq,hk⟩ := hN
  obtain ⟨_,he',hc',hq',hk'⟩ := hW
  have hk0 : N.K = W.K := hk.trans hk'.symm
  have hl : N.L = W.L := by
    calc
      _ = N.L * ((1+W.K)*W.L) := by rw [W.der,mul_one]
      _ = W.L := by rw [← mul_assoc,← hk0,N.izq,one_mul]
  funext x y
  rw [Nucleo.J,Nucleo.J,he,he',hc,hc',hq,hq',hl]

def costeRegular (M T C : ℝ) := |2*costeD T| * M + |costeCampo T C 0 0 1|

/-- La cota de filas de la inversa X permite leer (I−X)/h como XH
sin una pérdida de orden 1/h en la diagonal. -/
theorem regularAcotada {ι : Type} [Fintype ι] [DecidableEq ι]
    {J H : Matrix ι ι ℝ} {h T C M : ℝ}
    (hh : 0 < h) (hl : h ≤ 1) (hm : 0 ≤ M) (hH : Entradas H M)
    (hc : Conclusion J H H h T C 0 0 1) :
    Entradas (ReinasOperador.regular h H J 1) (costeRegular M T C) := by
  obtain ⟨X,hx,_,hf,he⟩ := hc
  have hmX : X + h • (X * H) = 1 := by
    simpa only [pasoInv,mul_add,mul_one,mul_smul_comm] using hx
  have hd : 1 - X = h • (X * H) := by
    rw [← hmX,add_sub_cancel_left]
  intro i j
  have hp : |(X*H) i j| ≤ |2*costeD T| * M := by
    rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hf i).trans (le_abs_self _)) hm)
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hH k j) (abs_nonneg _)
  let y := ReinasOperador.regular h H J 1 i j
  have he' : |(X*H) i j + y| ≤ costeCampo T C 0 0 1 * h^2 := by
    have e := he 0 i j
    rw [pasoInv,smul_zero,add_zero,hd,Matrix.smul_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hh.ne',ReinasOperador.campo,Matrix.sub_apply,Matrix.zero_apply,
      zero_sub,sub_neg_eq_add] at e
    exact e
  have ht := abs_sub ((X*H) i j + y) ((X*H) i j)
  rw [add_sub_cancel_left] at ht
  have hle : h^2 ≤ 1 := pow_le_one₀ hh.le hl
  have hu : costeCampo T C 0 0 1 * h^2 ≤ |costeCampo T C 0 0 1| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg h)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hle)
  exact ht.trans ((add_le_add (he'.trans hu) hp).trans_eq (add_comm _ _))

theorem entradasPerfil {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      Entradas (cortaPerfilV P N.J n) (A/(n:ℝ)) := by
  obtain ⟨δ,_,_,W,M,he,hc,hq,hk,hm,⟨k,h⟩,_⟩ := inversaFisica hN.choose
  let T := costeHilbert δ M (3*M)
  let C := costeHJ M T
  have hJ : N.J = W.J := unicaJ hN ⟨hN.choose,he,hc,hq,hk⟩
  have h0 := hm.1
  refine ⟨costeRegular M T C,by unfold costeRegular; positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with n hn h₀
  have hs : 0 < n := by omega
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  have hx : 0 < 1/(n:ℝ) := by positivity
  have hy : 1/(n:ℝ) ≤ 1 := div_le_self zero_le_one hp
  have hh : Entradas (muestraInv (lineaFis (hn:=hs)) (Hfis P)) M :=
    fun _ _ => hm.2.1 _ _
  have hr := regularAcotada hx hy h0 hh (h n hn hs 1)
  intro i j
  rw [hJ,cortaPerfilV,dif_pos hs,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
    pesosPerfil,abs_mul,abs_of_pos hx]
  exact (mul_le_mul_of_nonneg_left (hr _ _) hx.le).trans_eq (by ring)

theorem filasPerfil (hn : 0 < n) {X : MatV n} {A : ℝ}
    (ha : 0 ≤ A) (hx : Entradas X (A/(n:ℝ))) : Filas X (6*A) := by
  have hp : (0:ℝ) < n := by positivity
  have hc : (Fintype.card (LineasD n) : ℝ) ≤ 6*n := by
    change (Fintype.card (Fin (raiz n).card) : ℝ) ≤ _
    rw [Fintype.card_fin,cuentaRaiz hn]
    exact_mod_cast Nat.sub_le (6*n) 2
  intro i
  refine (sum_le_sum fun j _ => hx i j).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A/(n:ℝ))).trans_eq
    (by field_simp; ring)

theorem pesoAcotado {P : Perfil} (hp : ReinasGanancia.Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ i j : Fin n, |ReinasEnergia.peso P i j| ≤ B := by
  obtain ⟨B,hB⟩ := cotaM hp
  have hb : 0 ≤ B := (hB 0 1 (fun t => t) (fun t => t) (fun _ ht => ht)
    (fun _ ht => ht) (by intro x _ y _;rw [one_mul]) (by intro x _ y _;rw [one_mul])).1
  refine ⟨B,hb,?_⟩
  intro n i j
  have hf := hB 0 1 (fun _ => medio i) (fun _ => medio j) (fun _ _ => marCentro _)
    (fun _ _ => marCentro _) (by intro x _ y _; simp) (by intro x _ y _; simp)
  exact hf.2.1 0 ⟨le_rfl,zero_le_one⟩

def costeFactor (u A B : ℝ) := |u| * B^2 + (20*A)*B*|1/2|

theorem cotaFactor (hn : 0 < n) {r : Fin n → Fin n → ℝ} {X : MatV n} {A B : ℝ}
    (ha : 0 ≤ A) (hx : Entradas X (A/(n:ℝ))) (hr : ∀ i j, |r i j| ≤ B)
    (u : ℝ) (p : PuntoV n) : |factorParV r X p u| ≤ costeFactor u A B := by
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨hd,he⟩ := escalaEnlacesV hx p p
  have h : |entradaEscaladaV X p p - diagonalEscaladaV X p| ≤ 20*A :=
    (abs_sub _ _).trans ((add_le_add he hd).trans_eq (by field_simp; ring))
  dsimp only [factorParV,costeFactor]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hr _ _) 2) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul h (hr _ _) (abs_nonneg _) (by positivity))
      (abs_nonneg _))

theorem costeCuatroPerfil {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |mediaCuatroV (ReinasEnergia.peso P) (cortaPerfilV P N.J n) -
        cuatroIntegrada P (cortaPerfilV P N.J n)| ≤ K/(n:ℝ)^2 := by
  obtain ⟨A,ha,hA⟩ := entradasPerfil hN
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  obtain ⟨D,hd,hD⟩ := rectasPot hN.choose 2
  refine ⟨12*costeFactor (9/2) A B*(6*A)*D,by unfold costeFactor; positivity,?_⟩
  filter_upwards [hA,eventually_ge_atTop 1] with n hx hn
  exact errorIntegrada hn (cotaFactor hn ha hx (hB n) (9/2)) (filasPerfil hn ha hx) hd hD

theorem sinResiduo {f : ℕ → ℝ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, |f n| ≤ K/(n:ℝ)^2) :
    Tendsto (fun n : ℕ => (n:ℝ)*f n) atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := h
  have h0 : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hk,eventually_ge_atTop 1] with n hn h₀
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn']
  refine (mul_le_mul_of_nonneg_left hn hn'.le).trans_eq ?_
  field_simp
  ring

theorem limiteCuatroPerfil {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    Tendsto (fun n : ℕ => (n:ℝ)*(mediaCuatroV (ReinasEnergia.peso P) (cortaPerfilV P N.J n) -
        cuatroIntegrada P (cortaPerfilV P N.J n))) atTop (𝓝 0) :=
  sinResiduo (costeCuatroPerfil hN)

theorem limiteContactoLocal {P : Perfil} (hp : ReinasGanancia.Fisico P) :
    Tendsto (fun n : ℕ => (n:ℝ)*(mediaTresV (ReinasEnergia.peso P) (0 : MatV n) -
        contactoIntegrado P (0 : MatV n))) atTop (𝓝 0) := by
  obtain ⟨B,hb,hB⟩ := pesoAcotado hp
  obtain ⟨D,hd,hD⟩ := rectasPot hp 2
  apply sinResiduo
  refine ⟨(3*costeFactor (21/4) 0 B)*(4*D),by unfold costeFactor; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : Entradas (0 : MatV n) (0/(n:ℝ)) := by intro i j; simp
  exact costeContactoIntegrado hD hn _ (cotaFactor hn le_rfl hx (hB n) (21/4))

/-- Una única media sobre casillas. El término de contacto y la acción de la
matriz usan las mismas cuatro áreas. No se presupone simetría de X. -/
def pieza (P : Perfil) (X : MatV n) (p : PuntoV n) :=
  let w := ReinasEnergia.peso P p.1 p.2
  let e := entradaEscaladaV X p p
  let d := diagonalEscaladaV X p
  (3*e-3/2*d)*w^2 -
    3/2*(e-d)*w*cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2) -
    3*factorParV (ReinasEnergia.peso P) X p (9/2)*accion X (areas P) p

/-- El vector de la acción se calcula una vez por tamaño. -/
def respuesta (P : Perfil) (X : MatV n) (i : LineasD n) :=
  ∑ j, X i j * areas P j

def lectura (w e d a z : ℝ) :=
  (3*e-3/2*d)*w^2 - 3/2*(e-d)*w*a -
    3*(9/2*w^2+(e-d)*w*(1/2))*z

/-- Las cuatro etiquetas se leen conjuntamente, sin una elección
independiente de la paridad de cada una de las dos oblicuas. -/
theorem piezaPorCaras (hn : 0 < n) (P : Perfil) (X : MatV n) (p : PuntoV n) :
    pieza P X p = lectura (ReinasEnergia.peso P p.1 p.2)
      ((n:ℝ) * ∑ i, ∑ j, X (caraFisicaV hn p i) (caraFisicaV hn p j))
      ((n:ℝ) * ∑ i, X (caraFisicaV hn p i) (caraFisicaV hn p i))
      (cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2))
      (∑ i, respuesta P X (caraFisicaV hn p i)) := by
  have he : entradaEscaladaV X p p = (n:ℝ) *
      ∑ i, ∑ j, X (caraFisicaV hn p i) (caraFisicaV hn p j) := by
    rw [entradaEscaladaV,enlaceCarasV hn]
  have hd : diagonalEscaladaV X p = (n:ℝ) *
      ∑ i, X (caraFisicaV hn p i) (caraFisicaV hn p i) := by
    rw [diagonalEscaladaV,diagonalLeidaV,sumaCarasV hn]
  have hz : accion X (areas P) p = ∑ i, respuesta P X (caraFisicaV hn p i) :=
    sumaCarasV hn p (respuesta P X)
  simp only [pieza,lectura,factorParV,he,hd,hz]

def mediaExterior (P : Perfil) (X : MatV n) := promedioPlano (pieza P X)

theorem separaPieza (P : Perfil) (X : MatV n) :
    mediaExterior P X = (mediaDosV (ReinasEnergia.peso P) X -
        mediaDosV (ReinasEnergia.peso P) (0 : MatV n)) -
      (contactoIntegrado P X - contactoIntegrado P (0 : MatV n)) - cuatroIntegrada P X := by
  unfold mediaExterior cuatroIntegrada mediaLineas contactoIntegrado promedioPlano mediaDosV
  simp only [← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  have he : entradaEscaladaV (0 : MatV n) p p = 0 := by simp [entradaEscaladaV,enlaceV]
  have hd : diagonalEscaladaV (0 : MatV n) p = 0 := by simp [diagonalEscaladaV,diagonalLeidaV]
  dsimp only [pieza,piezaDosV,factorParV]
  rw [he,hd]
  ring

theorem residuoExterior (hn : 0 < n) (P : Perfil) (X : MatV n) :
    amplificadaC P X - localC P n - mediaExterior P X =
      (mediaTresV (ReinasEnergia.peso P) (0 : MatV n) - contactoIntegrado P (0 : MatV n)) -
      (mediaCuatroV (ReinasEnergia.peso P) X - cuatroIntegrada P X) := by
  rw [amplificadaC,← localSinNucleo hn,separaPieza]
  ring

def juntaExterior (a : ℝ) (n : ℕ) :=
  (n:ℝ)*(mediaExterior perfilIntegradoC (cortaPerfilV perfilIntegradoC nucleoIntegradoC.J n) - a) +
    cuboSegundoV (corta nucleoV.J 1 n)

theorem restoExterior (a : ℝ) :
    Tendsto (fun n => juntaReducida a n - juntaExterior a n) atTop (𝓝 0) := by
  have h := (limiteContactoLocal fisicoIntegradoC.choose).sub
    (limiteCuatroPerfil fisicoIntegradoC)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold juntaReducida mallaFibras juntaExterior
  rw [← mul_sub,← residuoExterior (show 0 < n by omega)]
  ring

theorem exteriorIff (a b : ℝ) :
    Tendsto (juntaReducida a) atTop (𝓝 b) ↔ Tendsto (juntaExterior a) atTop (𝓝 b) := by
  constructor
  · intro h
    have u := h.sub (restoExterior a)
    rw [sub_zero] at u
    exact u.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have u := (restoExterior a).add h
    rw [zero_add] at u
    exact u.congr' (Eventually.of_forall (by intro n; ring))

end
end ReinasMetas.Malla
