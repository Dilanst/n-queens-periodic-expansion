import ReinasC2Campo

/-! Cada arista de K se lee sobre una casilla, cada diagonal de D sobre
su margen. Para la traza mixta son dos casillas independientes. -/
namespace ReinasC2Radios.Bandas
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto hiding corte
open ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente
open ReinasInserta hiding pares
open ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Paso.Exterior (pares corte porCeldas)
open ReinasC2Campo.Malla (pesoCorte margenDiago dosTrazasSinD)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600

variable {n m p : ℕ}


/-- Peso físico, que ya lleva el divisor de la casilla. -/
def masaK (q : PuntoV n) := pesoUnoV (restoGram n) (atomoCeldaV q)

def lee (hn : 0<n) (F : LineasD n → LineasD n → ℝ) : ℝ :=
  ∑ q : PuntoV n, ∑ a : Fin 4, ∑ b : Fin 4,
    let i := caraFisicaV hn q a
    let j := caraFisicaV hn q b
    if i = j then 0 else F i j * masaK q

theorem restringe {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (f : ι → ℝ) :
    (∑ i, if i ∈ T then f i else 0) = ∑ i ∈ T, f i := by
  rw [← sum_filter]
  congr
  ext
  simp

theorem leeK (hn : 128 ≤ n) (hd : 0 < detFis n)
    (F : LineasD n → LineasD n → ℝ) :
    (∑ i, ∑ j, F i j * pares n i j) = lee (by omega : 0<n) F := by
  let f := fun (q : PuntoV n) i j => if i = j then 0 else F i j * masaK q
  have h (i j : LineasD n) : F i j * pares n i j =
      ∑ q : PuntoV n, if i ∈ soportePuntoV q then
        (if j ∈ soportePuntoV q then f q i j else 0) else 0 := by
    rw [porCeldas hn hd]
    by_cases e : i = j
    · subst j; simp [f]
    rw [if_neg e,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases a : i ∈ soportePuntoV q <;> by_cases b : j ∈ soportePuntoV q <;>
      simp [a,b,e,f,masaK]
  simp_rw [h]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have hq (i : LineasD n) :
      (∑ j, if i ∈ soportePuntoV q then
          (if j ∈ soportePuntoV q then f q i j else 0) else 0) =
        if i ∈ soportePuntoV q then ∑ j ∈ soportePuntoV q, f q i j else 0 := by
    by_cases a : i ∈ soportePuntoV q
    · simp only [if_pos a]; exact restringe _ _
    · simp [a]
  simp_rw [hq]
  rw [restringe]
  simp only [soportePuntoV,sumaCarasV (by omega : 0<n),f]

theorem trazaK (hn : 128 ≤ n) (hd : 0<detFis n) (F : MatV n) :
    (F*pares n).trace = lee (by omega : 0<n) (fun i j => F j i) := by
  rw [← leeK hn hd]
  change (∑ i, (F*pares n) i i) = _
  simp only [Matrix.mul_apply]
  exact sum_comm

/-- Una etiqueta libre para D que se convierte en la cara de una segunda
casilla. Nótese que no se exige compartir una línea. -/
def segundaD (hn : 0<n) (X : MatV n) (i j : LineasD n) : ℝ :=
  (∑ q : PuntoV n, (∑ k : Fin 4, X j (caraFisicaV hn q k) * X (caraFisicaV hn q k) i)
    * pesoCorte n q)/(n:ℝ)

theorem margenX (hn : 0<n) (X : MatV n) (i j : LineasD n) :
    (X*corte n*X) j i = segundaD hn X i j := by
  rw [segundaD,← margenDiago hn (fun k => X j k * X k i)]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [corte,Matrix.mul_diagonal]
  ring

theorem mixta (hn : 128 ≤ n) (hd : 0<detFis n) (X : MatV n) :
    (X*pares n*X*corte n).trace = lee (by omega : 0<n) (segundaD (by omega) X) := by
  rw [Matrix.mul_assoc (X * pares n), Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,trazaK hn hd]
  exact congrArg (lee _) (funext fun i => funext fun j => margenX _ X i j)

def segundaK (hn : 0<n) (X : MatV n) (i j : LineasD n) : ℝ :=
  lee hn fun k l => X j k * X l i

theorem abierta (hn : 128 ≤ n) (hd : 0<detFis n) (X : MatV n) (i j : LineasD n) :
    (X*pares n*X) j i = segundaK (by omega : 0<n) X i j := by
  rw [segundaK,← leeK hn hd,Matrix.mul_apply,sum_comm (s:=univ)
    (f:=fun k l => X j k * X l i * pares n k l)]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem cuatro (hn : 128 ≤ n) (hd : 0<detFis n) (X : MatV n) :
    (X*pares n*X*pares n).trace = lee (by omega : 0<n) (segundaK (by omega) X) := by
  rw [trazaK hn hd]
  exact congrArg (lee _) (funext fun i => funext fun j => abierta hn hd X i j)

/-- La única incidencia interior con línea fijada por la casilla exterior.
Es la de X K K. En las otras dos trazas se lee un par independiente. -/
def misma (hn : 0<n) (X : MatV n) (i j : LineasD n) : ℝ :=
  lee hn fun k l => if l = i then X j k else 0

theorem coincide (hn : 128 ≤ n) (hd : 0<detFis n) (X : MatV n) (i j : LineasD n) :
    (X*pares n) j i = misma (by omega : 0<n) X i j := by
  rw [misma,← leeK hn hd,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem tres (hn : 128 ≤ n) (hd : 0<detFis n) (X : MatV n) :
    (X*pares n*pares n).trace = lee (by omega : 0<n) (misma (by omega) X) := by
  rw [trazaK hn hd]
  exact congrArg (lee _) (funext fun i => funext fun j => coincide hn hd X i j)

def celda (hn : 0<n) (F : LineasD n → LineasD n → ℝ) (q : PuntoV n) : ℝ :=
  (n:ℝ)^2 * ∑ a : Fin 4, ∑ b : Fin 4,
    let i := caraFisicaV hn q a
    let j := caraFisicaV hn q b
    if i = j then 0 else F i j * masaK q

theorem completa (hn : 0<n) (F : LineasD n → LineasD n → ℝ) :
    promedioPlano (celda hn F) = lee hn F := by
  unfold promedioPlano celda
  rw [← mul_sum,mul_div_cancel_left₀ _ (by positivity)]
  rfl

def reunido : Valor := fun n q =>
  let hn := Nat.zero_lt_of_lt q.1.isLt
  let X := restoGram n
  (n:ℝ) * ReinasFibras.Malla.lectura perfilIntegradoC nucleoIntegradoC hn q -
    (2*celda hn (misma hn X) q + celda hn (segundaK hn X) q + 2*celda hn (segundaD hn X) q)/4

theorem conjunta (hn : 128 ≤ n) (hd : 0<detFis n) :
    ReinasC2Campo.Malla.residual n = promedioPlano (reunido n) := by
  have hp : 0<n := by omega
  rw [ReinasC2Campo.Malla.residual,dosTrazasSinD,
    ReinasFibras.Malla.contacto,dif_pos hp,tres hn hd,cuatro hn hd,mixta hn hd]
  simp only [← completa,promedioPlano,reunido,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum]
  ring

theorem casi : ReinasC2Campo.Malla.residual =ᶠ[atTop]
    (fun n => promedioPlano (reunido n)) := by
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  exact conjunta hn hd


/-- El cargo de una banda se mide en la malla pequeña.
Esto admite un contorno de anchura fija en índices por cada línea. -/
theorem cota (hn : 0<n) (hp : 0<p) {C M : ℝ} (hc : 0 ≤ C)
    (f : PuntoV n → ℝ) (g : PuntoV (p*n) → ℝ) (E : PuntoV n → ℝ)
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ y, |g y| ≤ M)
    (he : ∀ x, 0 ≤ E x)
    (h : ∀ x y, cerca x y → |f x - g y| ≤ C/n + E x) :
    |promedioPlano g - promedioPlano f| ≤ (C+2*M)/n + promedioPlano E := by
  have hn' : (0:ℝ) < n := by positivity
  have hb : ∀ x y, cerca x y → |g y - f x| ≤ C/n + E x := by
    intro x y hxy
    rw [abs_sub_comm]
    exact h x y hxy
  have total : (∑ x : PuntoV n, ∑ _r : PuntoV p, junta E x) / ((p:ℝ)*n)^2 =
      promedioPlano E := by
    rw [← ReinasRefina.Centros.conserva E]
    simp only [promedioPlano,sum_const,card_univ,PuntoV,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,← mul_sum]
    field_simp
    ring
  rw [reune hn hp,abs_div,abs_of_nonneg (sq_nonneg ((p:ℝ)*n)),← borde hn hp C M,
      ← total,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  let y := bloque n p (x,r)
  change |junta g y - junta f x| ≤ _
  unfold ReinasRefina.Centros.junta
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
    constructor <;> linarith [he x,he (vuelta n x)]



/-- Un corte puede moverse con la fila. Su radio está en unidades de índice. -/
def franja (n : ℕ) (a : ℝ) (R : ℕ) : Finset (Fin n) :=
  univ.filter fun i => |(i.val : ℝ)-a| ≤ R

theorem cuenta (a : ℝ) (R : ℕ) : (franja n a R).card ≤ 2*R+1 := by
  let S := franja n a R
  by_cases h : S.Nonempty
  · let m := S.min' h
    let f := fun i : Fin n => i.val - m.val
    have hb (i : Fin n) (hi : i ∈ S) : m.val ≤ i.val := Finset.min'_le S i hi
    have hf : Set.InjOn f (S : Set (Fin n)) := by
      intro i hi j hj he
      have ha := hb i hi
      have hc := hb j hj
      dsimp only [f] at he
      apply Fin.ext
      omega
    have hc : S.image f ⊆ range (2*R+1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have hm : m ∈ S := min'_mem S h
      have u : |(i.val:ℝ)-a| ≤ R := (mem_filter.mp hi).2
      have v : |(m.val:ℝ)-a| ≤ R := (mem_filter.mp hm).2
      have he : i.val ≤ 2*R+m.val := by
        exact_mod_cast (show (i.val:ℝ) ≤ 2*R+m.val by
          linarith [(abs_le.mp u).2,(abs_le.mp v).1])
      rw [mem_range]
      dsimp only [f]
      omega
    exact (card_image_of_injOn hf).ge.trans ((card_le_card hc).trans (card_range _).le)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

def banda (a : Fin n → ℝ) (R : ℕ) (M : ℝ) (q : PuntoV n) :=
  if q.2 ∈ franja n (a q.1) R then M else 0

theorem masaBanda (hn : 0<n) (a : Fin n → ℝ) (R : ℕ) {M : ℝ} (hm : 0 ≤ M) :
    promedioPlano (banda a R M) ≤ (2*R+1)*M/(n:ℝ) := by
  rw [promedioPlano,Fintype.sum_prod_type]
  have h (i : Fin n) : (∑ j : Fin n, banda a R M (i,j)) ≤ (2*R+1)*M := by
    simp only [banda,← sum_filter]
    rw [show univ.filter (fun j => j ∈ franja n (a i) R) = franja n (a i) R by ext; simp,
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cuenta (n:=n) (a i) R) hm
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem masaTranspuesta (f : PuntoV n → ℝ) :
    promedioPlano (fun p => f p.swap) = promedioPlano f := by
  unfold promedioPlano
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact congrArg (fun x : ℝ => x/(n:ℝ)^2) sum_comm



/-- En un refinamiento se puede gastar un error pequeño arbitrario en
el promedio de las excepciones. C y M pueden depender de ese error.
Este orden de cuantificadores permite truncar la inversa primero. -/
def Control (u : Valor) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C M : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
    (∀ x, |u n x| ≤ M) ∧ (∀ y, |u (p*n) y| ≤ M) ∧
    ∃ E : PuntoV n → ℝ, (∀ x, 0 ≤ E x) ∧ promedioPlano E ≤ ε ∧
      ∀ x y, cerca x y → |u n x - u (p*n) y| ≤ C/n + E x

theorem uniforme {u : Valor} (h : Control u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
      |promedioPlano (u (p*n)) - promedioPlano (u n)| < ε := by
  obtain ⟨C,M,hc,hb⟩ := h (ε/2) (by linarith)
  have ht : Tendsto (fun n : ℕ => (C+2*M)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hb,eventually_gt_atTop 0,ht.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/2 by linarith))] with n hn hp ht' p hpos
  obtain ⟨a,b,E,c,d,e⟩ := hn p hpos
  exact (cota hp hpos hc _ _ E a b c e).trans_lt (by linarith)

theorem limite {u : Valor} (h : Control u) :
    ∃ b : ℝ, Tendsto (fun n => promedioPlano (u n)) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((uniforme h (show 0 < ε/2 by linarith)).and (eventually_gt_atTop 0))
  refine ⟨N,?_⟩
  intro n hn m hm
  have a := (hN n hn).1 m (hN m hm).2
  have b := (hN m hm).1 n (hN n hn).2
  rw [Nat.mul_comm n m] at b
  rw [Real.dist_eq]
  refine (abs_sub_le _ (promedioPlano (u (m*n))) _).trans_lt ?_
  rw [abs_sub_comm (promedioPlano (u n))]
  linarith

theorem fisica (h : Control reunido) :
    ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := limite h
  exact ⟨b,hb.congr' casi.symm⟩


def amplitud : Valor := fun n p => (n:ℝ) * masaK p

theorem masaConcorde : Concorde amplitud := by
  obtain ⟨w,_,_,r⟩ := concordancia
  have he : amplitud = (fun n p => pCel n p * (primeraCelda restoGram n p + 3*pCel n p)) := by
    funext n p
    unfold amplitud masaK pesoUnoV primeraCelda
    rw [ReinasC2Paso.Exterior.jota,← mul_assoc]
    rfl
  rw [he]
  unfold Concorde at *
  exact w.por (r.mas ((cte Prueba 3).por w))

theorem limiteMasa :
    ∃ a D : ℝ, Tendsto (fun n => promedioPlano (amplitud n)) atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |promedioPlano (amplitud n) - a| ≤ D/n :=
  limiteConTasa masaConcorde


theorem tope (hn : 0<n) (q : PuntoV n) (i : Fin 4) :
    caraFisicaV hn q i ∈ soportePuntoV q := by
  rw [soportePuntoV,reduce_mem,soporteCeldaV,sobreCara hn]
  simp only [caraFisicaV,Equiv.eq_symm_apply]
  exact ⟨i,Equiv.apply_symm_apply _ _⟩

theorem cuadricula {T : ℝ} (f : PuntoV n → ℝ) (h : ∀ q, |f q| ≤ T) :
    |∑ q, f q| ≤ (n:ℝ)^2*T := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  simp [PuntoV,pow_two]

theorem parCota {X : MatV n} (hn : 0<n) {A T : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    (hx : Entradas X (T/(n:ℝ))) (i j : LineasD n) :
    |segundaK hn X i j| ≤ (16*T*T*A)/n := by
  have v := show (0:ℝ)<n by positivity
  unfold segundaK lee
  refine (cuadricula (n:=n) (T:=4*(4*(T/n*(T/n)*(A/n)))) _ ?_).trans_eq ?_
  · intro q
    refine ReinasFirmada.Doble.cuatro fun a => ReinasFirmada.Doble.cuatro fun b => ?_
    try dsimp only
    split
    · rw [abs_zero]; positivity
    · exact productoAbsoluto (productoAbsoluto (hx _ _) (hx _ _)) (hw q)
  field_simp
  <;> ring

theorem corteCota {X : MatV n} (hn : 0<n) {B T : ℝ}
    (hw : ∀ q : PuntoV n, |pesoCorte n q| ≤ B)
    (hx : Entradas X (T/(n:ℝ))) (i j : LineasD n) :
    |segundaD hn X i j| ≤ (4*T*T*B)/n := by
  have v := show (0:ℝ)<n by positivity
  rw [segundaD,abs_div,abs_of_pos v]
  apply div_le_div_of_nonneg_right _ v.le
  refine (cuadricula (n:=n) (T:=4*(T/n*(T/n))*B) _ ?_).trans_eq ?_
  · intro q
    refine productoAbsoluto (ReinasFirmada.Doble.cuatro fun k => ?_) (hw q)
    exact productoAbsoluto (hx _ _) (hx _ _)
  field_simp
  <;> ring

theorem mismaCota {X : MatV n} (hn : 0<n) {A T : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    (hx : Entradas X (T/(n:ℝ))) (i j : LineasD n) :
    |misma hn X i j| ≤ (16*T*A)/n := by
  have v := show (0:ℝ)<n by positivity
  unfold misma lee
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ q : PuntoV n, if i ∈ soportePuntoV q then
      4*(4*(T/n*(A/n))) else 0) (sum_le_sum fun q _ => ?_) ?_
  · split
    next hi =>
      refine ReinasFirmada.Doble.cuatro fun a => ReinasFirmada.Doble.cuatro fun b => ?_
      try dsimp only
      split
      · rw [abs_zero]; positivity
      · split
        · exact productoAbsoluto (hx _ _) (hw q)
        · rw [zero_mul,abs_zero]; positivity
    next hi =>
      have hg (a : Fin 4) : caraFisicaV hn q a ≠ i := fun he => hi (he ▸ tope hn q a)
      simp [hg]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((univ.filter (fun q : PuntoV n => i ∈ soportePuntoV q)).card:ℝ) ≤ n :=
    by exact_mod_cast cupoPorLineaV i
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*(4*(T/n*(A/n))))).trans_eq ?_
  field_simp
  <;> ring

theorem celdaCota (hn : 0<n) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    {F : LineasD n → LineasD n → ℝ} (hf : ∀ i j, |F i j| ≤ B/n)
    (q : PuntoV n) :
    |celda hn F q| ≤ 16*B*A := by
  have v := show (0:ℝ)<n by positivity
  rw [celda,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (c:=4*(4*(B/n*(A/n)))) ?_ (sq_nonneg _)).trans_eq ?_
  · refine ReinasFirmada.Doble.cuatro fun a => ReinasFirmada.Doble.cuatro fun b => ?_
    try dsimp only
    split
    · rw [abs_zero]; positivity
    · exact productoAbsoluto (hf _ _) (hw q)
  field_simp
  <;> ring

def contactoFis : Valor := fun n p => (n:ℝ) *
    ReinasFibras.Malla.lectura perfilIntegradoC nucleoIntegradoC (Nat.zero_lt_of_lt p.1.isLt) p

theorem contactoAcotado : Uniforme contactoFis := by
  let P := perfilIntegradoC
  let N := nucleoIntegradoC
  have hN := fisicoIntegradoC
  obtain ⟨A,ha,hA⟩ := precioIncremento hN
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  obtain ⟨C,hc,hC⟩ := cotaCuatroAreas hN.choose
  obtain ⟨D,hd,hD⟩ := ReinasFirmada.cotaPotencial hN
  let U := 3*B^2 + 3/2*B*(C+4*D)
  let V := 3/2*B^2
  let T := 16*A*U + 4*A*(V+U)
  refine ⟨T,by unfold T U V; positivity,?_⟩
  filter_upwards [hA,eventually_gt_atTop 0] with n hx hn
  have hp : (0:ℝ)<n := by positivity
  intro p
  let w := pesoV P n p
  let z := areaV P n p + ReinasFirmada.Doble.centro P N p
  let u := 3*w^2 - 3/2*w*z
  let d := 3/2*w^2
  have hw : |w| ≤ B := hB n _ _
  have hz : |z| ≤ C+4*D := (abs_add_le _ _).trans (add_le_add (hC n hn p)
    (ReinasFirmada.Doble.cuatro (fun i => hD (ReinasEnergia.caras p.1 p.2 i))))
  have hs : |w^2| ≤ B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h3 : |(3:ℝ)| ≤ 3 := by norm_num
  have h2 : |(3/2:ℝ)| ≤ 3/2 := (abs_of_pos (by norm_num : (0:ℝ) < 3/2)).le
  have hu : |u| ≤ U := (abs_sub _ _).trans (add_le_add (productoAbsoluto h3 hs)
    (productoAbsoluto (productoAbsoluto h2 hw) hz))
  have hv : |d| ≤ V := productoAbsoluto h2 hs
  let a := atomoCeldaV p
  have he := ReinasDoble.Cubo.enlace (by positivity) hx a a
  have hi : |diagonalLeidaV (ReinasC2Paso.Exterior.salto n) a| ≤ 4*(A/(n:ℝ)^2) :=
    corto a (by positivity) (fun i => hx i i)
  have hu' : |(ReinasC2Paso.Exterior.salto n *
      ReinasC2Paso.Exterior.bloque p u d).trace| ≤ T/(n:ℝ)^2 := by
    rw [ReinasC2Paso.Exterior.trazaBloque]
    exact ((abs_add_le _ _).trans (add_le_add (productoAbsoluto he hu)
      (productoAbsoluto hi ((abs_sub _ _).trans (add_le_add hv hu))))).trans_eq
      (by unfold T; ring)
  have eq : contactoFis n p = (n:ℝ)^2 * (ReinasC2Paso.Exterior.salto n *
      ReinasC2Paso.Exterior.bloque p u d).trace := by
    rw [ReinasC2Paso.Exterior.trazaBloque,contactoFis,← ReinasFibras.Malla.dosLecturas]
    simp only [ReinasFibras.Malla.conserva,ReinasFirmada.Doble.desplaza,
      entradaEscaladaV,diagonalEscaladaV,mul_zero,sub_zero,ReinasC2Paso.Exterior.salto,
      P,N,u,w,z,d]
    ring
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans_eq (by field_simp)


theorem uniformeFisico : Uniforme reunido := by
  obtain ⟨A,ha,hA⟩ := acotada masaConcorde
  obtain ⟨B,hb,hB⟩ := acotada ReinasC2Campo.Malla.pesoCC
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  obtain ⟨W,hw,hW⟩ := contactoAcotado
  let L := 16*(16*T*A)*A
  let I := 16*(16*T*T*A)*A
  let J := 16*(4*T*T*B)*A
  refine ⟨W + (2*L + I + 2*J)/4,by unfold L I J; positivity,?_⟩
  filter_upwards [hA,hB,hT,hW,eventually_gt_atTop 0] with n a b t w hn q
  have hp : (0:ℝ)<n := by positivity
  have h (r : PuntoV n) : |masaK r| ≤ A/n := by
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul]
    exact a r
  have l : |celda hn (misma hn (restoGram n)) q| ≤ L :=
    celdaCota hn ha (by positivity : 0 ≤ 16*T*A) h (mismaCota hn ha ht h t) q
  have i : |celda hn (segundaK hn (restoGram n)) q| ≤ I :=
    celdaCota hn ha (by positivity : 0 ≤ 16*T*T*A) h (parCota hn ha ht h t) q
  have j : |celda hn (segundaD hn (restoGram n)) q| ≤ J :=
    celdaCota hn ha (by positivity : 0 ≤ 4*T*T*B) h (corteCota hn b t) q
  have h2 : |(2:ℝ)| ≤ 2 := by norm_num
  unfold reunido
  refine (abs_sub _ _).trans (add_le_add (w q) ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (productoAbsoluto h2 l) i)) (productoAbsoluto h2 j))

/-- Sólo queda controlar las oscilaciones, con los signos del mismo punto.
Se permite una banda excepcional distinta en cada refinamiento. -/
def Oscilacion : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
    ∃ E : PuntoV n → ℝ, (∀ x, 0 ≤ E x) ∧ promedioPlano E ≤ ε ∧
      ∀ x y, cerca x y → |reunido n x - reunido (p*n) y| ≤ C/n + E x

theorem desdeOscilacion (h : Oscilacion) :
    ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) := by
  apply fisica
  intro ε he
  obtain ⟨M,_,hM⟩ := uniformeFisico
  obtain ⟨C,hc,hC⟩ := h ε he
  obtain ⟨k,hk⟩ := eventually_atTop.1 hM
  refine ⟨C,M,hc,?_⟩
  filter_upwards [hC,eventually_ge_atTop k] with n hn hk' p hp
  exact ⟨hk n hk',hk _ (hk'.trans (Nat.le_mul_of_pos_left n hp)),hn p hp⟩


/-- El error de la aproximante se estima después de sumar con signo.
La aproximante puede depender del nivel de precisión. -/
def MediaFirmada : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : Valor, Control u ∧ ∀ᶠ n : ℕ in atTop,
    |promedioPlano (fun x => reunido n x - u n x)| ≤ ε

theorem desdeMediaFirmada (h : MediaFirmada) :
    ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) := by
  have hm : CauchySeq (fun n => promedioPlano (reunido n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨u,hc,hf⟩ := h (ε/4) (by linarith)
    obtain ⟨a,ha⟩ := limite hc
    have hnear : ∀ᶠ n : ℕ in atTop, |promedioPlano (reunido n) - a| < ε/2 := by
      filter_upwards [hf, (Metric.tendsto_nhds.mp ha (ε/4) (by linarith))] with n hn ht
      rw [Real.dist_eq] at ht
      change |promedioPlano (u n) - a| < ε/4 at ht
      have hr : |promedioPlano (reunido n) - promedioPlano (u n)| ≤ ε/4 := by
        simpa only [promedioPlano,sum_sub_distrib,sub_div] using hn
      exact (abs_sub_le _ (promedioPlano (u n)) _).trans_lt (by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hnear
    refine ⟨N,?_⟩
    intro n hn m hm
    rw [Real.dist_eq]
    refine (abs_sub_le _ a _).trans_lt ?_
    rw [abs_sub_comm a]
    linarith [hN n hn,hN m hm]
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hm
  exact ⟨b,hb.congr' casi.symm⟩


end
end ReinasC2Radios.Bandas

