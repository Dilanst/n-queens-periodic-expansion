import ReinasUnica

namespace ReinasComponentes
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
variable {n : ℕ}

/-- Los extremos se leen sobre sus dos soportes originales. La orientación
de X importa y no se excluyen las visitas repetidas a una misma línea. -/
def enlaceV (X : MatV n) (a b : Ind n (raiz n)) : ℝ :=
  ∑ i ∈ inc n (raiz n) a, ∑ j ∈ inc n (raiz n) b, X i j

theorem sumaCruceFirmadaV (X : MatV n) (x : VectorR n) :
    (∑ i, ∑ j, X i j * matrizV x i j) = ∑ a, enlaceV X a a * x a := by
  let S := inc n (raiz n)
  let f := fun (i j : LineasD n) (a : Ind n (raiz n)) =>
    if i ∈ S a ∧ j ∈ S a then X i j * x a else 0
  calc
    _ = ∑ i, ∑ j, ∑ a, f i j a := by
      simp only [matrizV, Matrix.of_apply, ReinasMascara.cruce, f, S,
        sum_filter, mul_sum, mul_ite, mul_zero]
    _ = ∑ a, ∑ i, ∑ j, f i j a := by
      rw [show (∑ i, ∑ j, ∑ a, f i j a) = ∑ i, ∑ a, ∑ j, f i j a from
        sum_congr rfl fun _ _ => sum_comm, sum_comm]
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      have hf (i) : (∑ j, f i j a) =
          if i ∈ S a then ∑ j ∈ S a, X i j * x a else 0 := by
        by_cases hi : i ∈ S a
        · simp only [f,hi,true_and,if_true,← sum_filter,filter_mem_eq_inter,univ_inter]
        · simp [f,hi]
      simp_rw [hf]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      simp only [enlaceV,S,sum_mul]

theorem simetriaCruceV (x : VectorR n) (i j : LineasD n) :
    matrizV x j i = matrizV x i j := by
  simp only [matrizV,Matrix.of_apply,ReinasMascara.cruce,and_comm]

theorem trazaCruceV (X : MatV n) (x : VectorR n) :
    (X * matrizV x).trace = ∑ a, enlaceV X a a * x a := by
  rw [← sumaCruceFirmadaV]
  change (∑ i, (X * matrizV x) i i) = _
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun j _ => congrArg (X i j * ·) (simetriaCruceV x i j)

theorem puenteCruceV (X Y : MatV n) (x : VectorR n) (p q : LineasD n) :
    (X * matrizV x * Y) p q =
      ∑ a, ((∑ i ∈ inc n (raiz n) a, X p i) *
        (∑ j ∈ inc n (raiz n) a, Y j q)) * x a := by
  let Z : MatV n := Matrix.of fun i j => X p i * Y j q
  calc
    _ = ∑ i, ∑ j, Z i j * matrizV x i j := by
      simp only [Matrix.mul_apply,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        mul_right_comm (X p i) (matrizV x i j) (Y j q)
    _ = _ := by
      rw [sumaCruceFirmadaV]
      simp only [enlaceV,Z,Matrix.of_apply,sum_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_comm

theorem enlaceCruceV (X Y : MatV n) (x : VectorR n) (b c : Ind n (raiz n)) :
    enlaceV (X * matrizV x * Y) b c =
      ∑ a, enlaceV X b a * enlaceV Y a c * x a := by
  let S := inc n (raiz n)
  let f := fun (p q : LineasD n) (a : Ind n (raiz n)) =>
    ((∑ i ∈ S a, X p i) * (∑ j ∈ S a, Y j q)) * x a
  calc
    _ = ∑ p ∈ S b, ∑ q ∈ S c, ∑ a, f p q a := by
      simp only [enlaceV,puenteCruceV,f,S]
    _ = ∑ a, ∑ p ∈ S b, ∑ q ∈ S c, f p q a := by
      rw [show (∑ p ∈ S b, ∑ q ∈ S c, ∑ a, f p q a) =
        ∑ p ∈ S b, ∑ a, ∑ q ∈ S c, f p q a from
          sum_congr rfl fun _ _ => sum_comm, sum_comm]
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      have hy : enlaceV Y a c = ∑ q ∈ S c, ∑ j ∈ S a, Y j q := sum_comm
      rw [hy]
      simp only [f,← sum_mul,← mul_sum]
      rfl

/-- El mismo par de átomos fija las dos evaluaciones del núcleo. -/
theorem trazaDobleV (X Y : MatV n) (x y : VectorR n) :
    (X * matrizV x * Y * matrizV y).trace =
      ∑ a, ∑ b, enlaceV X a b * enlaceV Y b a * x b * y a := by
  rw [trazaCruceV]
  simp only [enlaceCruceV,sum_mul]

theorem enlaceUnidadV (a b : Ind n (raiz n)) :
    enlaceV (1 : MatV n) a b =
      ((inc n (raiz n) a ∩ inc n (raiz n) b).card : ℝ) := by
  simp [enlaceV,Matrix.one_apply,← sum_filter,filter_mem_eq_inter]

def fueraV (n : ℕ) : MatV n := Matrix.of fun i j => if i = j then 0 else 1

theorem cuentaFueraV (a : Ind n (raiz n)) :
    enlaceV (fueraV n) a a = if (inc n (raiz n) a).card = 4 then 12 else 0 := by
  let S := inc n (raiz n) a
  have hs (i) (hi : i ∈ S) : (∑ j ∈ S, fueraV n i j) = (S.card:ℝ)-1 := by
    have he (j) : fueraV n i j = 1 - (if i = j then 1 else 0) := by
      by_cases h : i = j <;> simp [fueraV,h]
    simp [he,sum_sub_distrib,hi]
  change (∑ i ∈ S, ∑ j ∈ S, fueraV n i j) = if S.card = 4 then 12 else 0
  rw [sum_congr rfl hs,sum_const,nsmul_eq_mul]
  rcases (soporte n (raiz n) a).2.1 with h|h <;> unfold S <;> norm_num [h]

theorem cruceCuadradoV (x : VectorR n) {i j : LineasD n} (h : i ≠ j) :
    (matrizV x i j)^2 = matrizV (fun a => (x a)^2) i j := by
  change (∑ a ∈ ambosE n i j, x a)^2 = ∑ a ∈ ambosE n i j, (x a)^2
  by_cases he : (ambosE n i j).Nonempty
  · obtain ⟨a,ha⟩ := he
    have hu : ambosE n i j = {a} := by
      ext b
      rw [mem_singleton]
      exact (show b ∈ ambosE n i j ↔ b = a from
        ⟨fun hb => card_le_one.mp (ambosCelda h).1 b hb a ha, fun e => e.symm ▸ ha⟩)
    simp [hu]
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- El cuadrado sin resolventes se concentra en las doce parejas de
líneas por casilla y el defecto de la diagonal. Incluye las vacancias. -/
theorem cuadradoSinNucleoV (x : VectorR n) (d : LineasD n → ℝ) :
    ((matrizV x - Matrix.diagonal d) * (matrizV x - Matrix.diagonal d)).trace =
      (∑ i, (matrizV x i i - d i)^2) + 12 * ∑ a ∈ interiorT n, (x a)^2 := by
  let C := matrizV x - Matrix.diagonal d
  let y : VectorR n := fun a => (x a)^2
  have he (i j : LineasD n) : C i j * C j i =
      (if i = j then (matrizV x i i - d i)^2 else 0) + fueraV n i j * matrizV y i j := by
    by_cases h : i = j
    · subst j
      simp [C,fueraV,pow_two]
    · simp only [C,Matrix.sub_apply,Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h),sub_zero,simetriaCruceV x i j,
        fueraV,Matrix.of_apply,if_neg h,zero_add,one_mul]
      exact (pow_two _).symm.trans (cruceCuadradoV x h)
  change (∑ i, (C*C) i i) = _
  simp only [Matrix.mul_apply,he,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [sumaCruceFirmadaV]
  simp only [cuentaFueraV,interiorT,sum_filter,y,mul_sum,mul_ite,mul_zero,ite_mul,zero_mul]

/-- Las dos apariciones de la diagonal de primer orden se cancelan.
Solo se rota dentro de la traza, sin permutar el orden circular. -/
theorem cancelaBaseV (X C A : MatV n) :
    2*(X*C*A).trace + ((C + X*C - A) * (C + X*C - A)).trace =
      ((C-A)*(C-A)).trace + 2*(X*C*C).trace + (X*C*X*C).trace := by
  have he : C + X*C - A = C - A + X*C := by abel
  rw [he,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_add,Matrix.trace_mul_comm (C-A) (X*C),
    Matrix.mul_sub (X*C) C A,Matrix.trace_sub,← Matrix.mul_assoc (X*C) X C]
  ring

def linealV (X : MatV n) (x : VectorR n) : ℝ :=
  ∑ a, enlaceV X a a * x a

def contactoV (X : MatV n) (x : VectorR n) : ℝ :=
  ∑ a, ∑ b, enlaceV X a b * ((inc n (raiz n) b ∩ inc n (raiz n) a).card:ℝ) * x b * x a

def retornoV (X : MatV n) (x : VectorR n) : ℝ :=
  ∑ a, ∑ b, enlaceV X a b * enlaceV X b a * x b * x a

theorem trazaContactoV (X : MatV n) (x : VectorR n) :
    (X * matrizV x * matrizV x).trace = contactoV X x := by
  have h := trazaDobleV X 1 x x
  simp only [Matrix.mul_one,enlaceUnidadV] at h
  exact h

/-- El índice de línea se escoge una vez para el par. Esto mantiene
la condición de coincidencia antes de separar clases de paridad. -/
theorem contactoPorLineaV (X : MatV n) (x : VectorR n) :
    contactoV X x = ∑ i, ∑ a ∈ vecinosM n i, ∑ b ∈ vecinosM n i,
      enlaceV X a b * x b * x a := by
  let S := inc n (raiz n)
  let f := fun (a b : Ind n (raiz n)) (i : LineasD n) =>
    if i ∈ S b ∩ S a then enlaceV X a b * x b * x a else 0
  calc
    _ = ∑ a, ∑ b, ∑ i, f a b i := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      unfold f S
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      ring
    _ = ∑ i, ∑ a, ∑ b, f a b i := by
      rw [show (∑ a, ∑ b, ∑ i, f a b i) = ∑ a, ∑ i, ∑ b, f a b i from
        sum_congr rfl fun _ _ => sum_comm, sum_comm]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      unfold vecinosM
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : i ∈ inc n (raiz n) a <;> simp [f,S,ha,sum_filter]

def defectoV (v : VectorR n) : ℝ :=
  ∑ i, (cruceUno n v i i - baseV n i)^2

def segundoAbiertoV (X : MatV n) (v w : VectorR n) : ℝ :=
  let x := v + aporte1 n
  let y := w + aporte2 (n:=n) v
  (linealV X y - 2*contactoV X x - retornoV X x -
    12*(∑ a ∈ interiorT n, (x a)^2))/4

theorem abreSegundaTrazaV (X : MatV n) (v w : VectorR n) :
    trazaV X v w = segundoAbiertoV X v w - defectoV v/4 := by
  let C := cruceUno n v
  let A := diagonalUno n
  have h₁ : (X * cruceDos n v w).trace = linealV X (w + aporte2 (n:=n) v) :=
    trazaCruceV X _
  have h₂ : (X*C*C).trace = contactoV X (v + aporte1 n) := trazaContactoV X _
  have h₃ : (X*C*X*C).trace = retornoV X (v + aporte1 n) :=
    trazaDobleV X X _ _
  have h₄ : ((C-A)*(C-A)).trace =
      defectoV v + 12 * ∑ a ∈ interiorT n, ((v + aporte1 n) a)^2 :=
    cuadradoSinNucleoV (v + aporte1 n) (baseV n)
  have ht := cancelaBaseV X C A
  rw [h₂,h₃,h₄] at ht
  change ((X * cruceDos n v w).trace - 2*(X*C*A).trace -
    ((C + X*C - A) * (C + X*C - A)).trace)/4 = _
  rw [h₁]
  dsimp only [segundoAbiertoV]
  linear_combination -ht/4

/-- El margen de la primera respuesta exacta se anula. Su sustitución
deja un error de orden cúbico después de sumar los cuadrados. -/
theorem precioDefectoV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |defectoV (vCorta J n)| ≤ K/(n:ℝ)^3 := by
  obtain ⟨A,C,_,_,hc⟩ := cambioCruceUnoV hd he
  refine ⟨6*C^2,by positivity,?_⟩
  filter_upwards [hc,detFisPos,eventually_ge_atTop 128] with n h hg hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard : ((raiz n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)
  unfold defectoV
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ ≤ ∑ _i : LineasD n, (C/(n:ℝ)^2)^2 := by
      refine sum_le_sum fun i _ => ?_
      have hl := (diagonalesCruce hn hg i).2.1
      rw [baseSinRespuestaV,Matrix.diagonal_apply_eq] at hl
      rw [← sq_abs,abs_sub_comm,← hl]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (single_le_sum (f:=fun j => |(cruceUno n (vM n) - cruceUno n (vCorta J n)) i j|)
        (fun j _ => abs_nonneg _) (mem_univ i)).trans (h.2 i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq ?_
      field_simp
      ring

theorem limiteDefectoV :
    Tendsto (fun n => defectoV (vCorta nucleoV.J n)) atTop (𝓝 0) := by
  obtain ⟨D,hd,he⟩ := controlNucleoV.2
  obtain ⟨K,_,hk⟩ := precioDefectoV hd he
  have h0 : Tendsto (fun n : ℕ => K/(n:ℝ)^3) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono' _ ?_ (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_self_pow₀ (by exact_mod_cast hn) (by decide : 3 ≠ 0)
  refine squeeze_zero_norm' ?_ h0
  simpa only [Real.norm_eq_abs] using hk

def mediaPrimeraV (J : Linea → Linea → ℝ) (n : ℕ) :=
  let v := vCorta J n
  let X := corta J 1 n
  (∑ a ∈ interiorT n, celdaUnoV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a)
    (leeBaseV n a))/(n:ℝ)^2 + linealV X (v + aporte1 n)/2

def mediaSegundaV (J : Linea → Linea → ℝ) (n : ℕ) :=
  let v := vCorta J n
  let w := wCorta J n
  let X := corta J 1 n
  (∑ a ∈ interiorT n, celdaDosV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a)
    ((n:ℝ)*w a) (leeBaseV n a) (leeCuadradoV n a))/(n:ℝ)^2 + segundoAbiertoV X v w

theorem mallaAbiertaV (hn : 0 < n) (J : Linea → Linea → ℝ) :
    mallaV J n = (n:ℝ)*mediaPrimeraV J n + mediaSegundaV J n - defectoV (vCorta J n)/4 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h (X : MatV n) (v : VectorR n) :
      (X * cruceUno n v).trace = linealV X (v + aporte1 n) := trazaCruceV X _
  rw [mallaPorCasillasV hn]
  dsimp only [mediaPrimeraV,mediaSegundaV]
  rw [abreSegundaTrazaV,h]
  field_simp
  ring

theorem limiteAbiertoV :
    Tendsto (fun n : ℕ => sumaPares n -
      ((n:ℝ)*mediaPrimeraV nucleoV.J n + mediaSegundaV nucleoV.J n)) atTop (𝓝 0) := by
  have h := limiteMallaV.sub (limiteDefectoV.div_const 4)
  rw [zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mallaAbiertaV (show 0 < n by omega)]
  ring

/-- En la media amplificada se conserva también la corrección de orden
inverso. La segunda media solo necesita convergencia ordinaria. -/
theorem afinDesdeMediasV {a b c : ℝ}
    (h₁ : Tendsto (fun n : ℕ => (n:ℝ)*(mediaPrimeraV nucleoV.J n - a)) atTop (𝓝 b))
    (h₂ : Tendsto (mediaSegundaV nucleoV.J) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => mallaV nucleoV.J n - (n:ℝ)*a) atTop (𝓝 (b+c)) := by
  have h := (h₁.add h₂).sub (limiteDefectoV.div_const 4)
  rw [zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mallaAbiertaV (show 0 < n by omega)]
  ring

/-- Toda casilla detalla sus propias caras. La igualdad de casillas se
resuelve en los índices enteros antes de evaluar las hojas. -/
def atomoCeldaV (p : Fin n × Fin n) : Ind n (raiz n) :=
  (atomos n (raiz n)).equivFin
    ⟨cuatro p.1 p.2, (ReinasTrayecto.celda _ _).mpr (todaCelda _ _)⟩

theorem soporteCeldaV (p : Fin n × Fin n) :
    enumera (atomos n (raiz n)) (atomoCeldaV p) = cuatro p.1 p.2 := by
  simp [atomoCeldaV,enumera]

theorem sumaCeldasV (f : VectorR n) :
    (∑ a ∈ interiorT n, f a) = ∑ p : Fin n × Fin n, f (atomoCeldaV p) := by
  symm
  apply sum_bij (fun p _ => atomoCeldaV p)
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,(soporte n (raiz n) _).2.2.mpr
      ⟨p.1,p.2,soporteCeldaV p⟩⟩
  · intro p _ q _ h
    apply fo_cuatroIny
    exact (soporteCeldaV p).symm.trans ((congrArg (enumera _) h).trans (soporteCeldaV q))
  · intro a ha
    obtain ⟨i,j,h⟩ := (soporte n (raiz n) a).2.2.mp (mem_filter.mp ha).2
    exact ⟨(i,j),mem_univ _,enum_iny _ ((soporteCeldaV (i,j)).trans h.symm)⟩
  · intro _ _
    rfl

def caraFisicaV (hn : 0 < n) (p : Fin n × Fin n) (i : Fin 4) : LineasD n :=
  (lineasHojas hn).symm (geoTestigo hn p.1 p.2 i)

theorem fotoCeldaV (hn : 0 < n) (p : Fin n × Fin n) (i : Fin 4) :
    lineaFis (lineasHojas hn (caraFisicaV hn p i)) = caras p.1 p.2 i := by
  rw [caraFisicaV,Equiv.apply_symm_apply,geoFoto]

theorem sumaCarasV (hn : 0 < n) (p : Fin n × Fin n) (f : LineasD n → ℝ) :
    (∑ u ∈ inc n (raiz n) (atomoCeldaV p), f u) = ∑ i, f (caraFisicaV hn p i) := by
  have hm (u : LineasD n) :
      u ∈ inc n (raiz n) (atomoCeldaV p) ↔ ∃ i, u = caraFisicaV hn p i := by
    rw [reduce_mem,soporteCeldaV,sobreCara hn]
    simp only [caraFisicaV,Equiv.eq_symm_apply]
  symm
  apply sum_bij (fun i _ => caraFisicaV hn p i)
  · exact fun i _ => (hm _).mpr ⟨i,rfl⟩
  · intro i _ j _ h
    have he := congrArg (fun u => lineaFis (lineasHojas hn u)) h
    dsimp only at he
    rw [fotoCeldaV,fotoCeldaV] at he
    exact (geoCara p.1 p.2 i).2.1.symm.trans
      ((congrArg (fun l => geoId l.1) he).trans (geoCara p.1 p.2 j).2.1)
  · intro u hu
    obtain ⟨i,hi⟩ := (hm _).mp hu
    exact ⟨i,mem_univ _,hi.symm⟩
  · intro _ _
    rfl

theorem enlaceCarasV (hn : 0 < n) (X : MatV n) (p q : Fin n × Fin n) :
    enlaceV X (atomoCeldaV p) (atomoCeldaV q) =
      ∑ i, ∑ j, X (caraFisicaV hn p i) (caraFisicaV hn q j) := by
  unfold enlaceV
  rw [sumaCarasV hn]
  exact sum_congr rfl fun _ _ => sumaCarasV hn q _

/-- Una sola paridad fija por completo las dos hojas oblicuas. La
traslación por n de la etiqueta codificada no figura en el residuo. -/
theorem hojasConjuntasV (hn : 0 < n) (p : Fin n × Fin n) :
    (hojaFis (lineasHojas hn (caraFisicaV hn p 2)),
     hojaFis (lineasHojas hn (caraFisicaV hn p 3))) =
      if ((p.1.val:ℤ) - p.2.val) % 2 = 0 then (2,5) else (3,4) := by
  change ((lineaFis (lineasHojas hn (caraFisicaV hn p 2))).1,
    (lineaFis (lineasHojas hn (caraFisicaV hn p 3))).1) = _
  rw [fotoCeldaV,fotoCeldaV]
  change ((linD n (idD p.1 p.2)).1,(linA n (idA p.1 p.2)).1) = _
  simp only [linD,linA,idD,idA]
  split_ifs <;> first | rfl | omega

/-- Coincidir en las dos oblicuas ya fuerza igualdad entera de casillas.
Esto se usa antes de separar las hojas de cada cara. -/
theorem coincidenDosV (hn : 0 < n) {p q : Fin n × Fin n}
    (hd : caraFisicaV hn p 2 = caraFisicaV hn q 2)
    (ha : caraFisicaV hn p 3 = caraFisicaV hn q 3) : p = q := by
  have he (i : Fin 4) (h : caraFisicaV hn p i = caraFisicaV hn q i) :
      codigoCara p.1 p.2 i = codigoCara q.1 q.2 i :=
    (enumeraFoto hn p.1 p.2 i).symm.trans
      ((congrArg (enumera (raiz n)) h).trans (enumeraFoto hn q.1 q.2 i))
  have h1 : 2*n + (idD p.1 p.2).val = 2*n + (idD q.1 q.2).val := he 2 hd
  have h2 : 4*n + (idA p.1 p.2).val = 4*n + (idA q.1 q.2).val := he 3 ha
  simp only [idD,idA] at h1 h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def diagonalLeidaV (X : MatV n) (a : Ind n (raiz n)) :=
  ∑ i ∈ inc n (raiz n) a, X i i

theorem diagonalVacanciaV (X : MatV n) (a : Ind n (raiz n))
    (ha : (inc n (raiz n) a).card ≠ 4) :
    enlaceV X a a = diagonalLeidaV X a := by
  have hs : (inc n (raiz n) a).card = 1 := by
    rcases (soporte n (raiz n) a).2.1 with h|h <;> omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hs
  simp only [enlaceV,diagonalLeidaV,hi,sum_singleton]

def residualV (X : MatV n) (v : VectorR n) :=
  ∑ i, X i i * (cruceUno n v i i - baseV n i)

theorem residualMargenV (X : MatV n) (v : VectorR n) :
    residualV X v = ∑ a, diagonalLeidaV X a * v a := by
  have hi (i : LineasD n) :
      cruceUno n v i i - baseV n i = ∑ a ∈ vecinosM n i, v a := by
    simp [cruceUno,ReinasMascara.cruce,baseV,vecinosM,sum_add_distrib]
  unfold residualV
  simp_rw [hi]
  exact incidenciaV (fun i => X i i) v

def aportaTrazaV (X : MatV n) (v : VectorR n) (a : Ind n (raiz n)) :=
  enlaceV X a a * (v + aporte1 n) a - diagonalLeidaV X a * v a

theorem primeraTrazaCeldasV (X : MatV n) (v : VectorR n) :
    linealV X (v + aporte1 n) =
      (∑ a ∈ interiorT n, aportaTrazaV X v a) + residualV X v := by
  rw [← sub_eq_iff_eq_add,residualMargenV,linealV,← sum_sub_distrib,interiorT,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : (inc n (raiz n) a).card = 4
  · rw [if_pos ha]; rfl
  · rw [if_neg ha,diagonalVacanciaV X a ha,Pi.add_apply,(fuenteJota a).2]
    simp [campoJota,ha]

theorem precioResidualV {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |residualV (corta J 1 n) (vCorta J n)| ≤ K/(n:ℝ)^2 := by
  obtain ⟨A,C,_,hc₀,hc⟩ := cambioCruceUnoV hd he
  obtain ⟨T,ht₀,ht⟩ := entradasInversaFisica
  refine ⟨6*(T+D)*C,by positivity,?_⟩
  filter_upwards [hc,ht,he,detFisPos,eventually_ge_atTop 128] with n h hT hD hg hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard : ((raiz n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)
  unfold residualV
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : LineasD n, (T+D)/(n:ℝ)*(C/(n:ℝ)^2) := by
      refine sum_le_sum fun i _ => ?_
      have hl := (diagonalesCruce hn hg i).2.1
      rw [baseSinRespuestaV,Matrix.diagonal_apply_eq] at hl
      rw [abs_mul,abs_sub_comm,← hl]
      refine mul_le_mul (cotaCorta (by omega) hd hT hD i i) ?_ (abs_nonneg _) (by positivity)
      exact (single_le_sum (f:=fun j => |(cruceUno n (vM n) - cruceUno n (vCorta J n)) i j|)
        (fun j _ => abs_nonneg _) (mem_univ i)).trans (h.2 i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ (T+D)/(n:ℝ)*(C/(n:ℝ)^2) by positivity)).trans_eq ?_
      field_simp
      ring

theorem limiteResidualV :
    Tendsto (fun n : ℕ => (n:ℝ) * residualV (corta nucleoV.J 1 n) (vCorta nucleoV.J n))
      atTop (𝓝 0) := by
  obtain ⟨D,hd,he⟩ := controlNucleoV.2
  obtain ⟨K,_,hk⟩ := precioResidualV hd he
  have h0 : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hk,eventually_ge_atTop 1] with n h hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn']
  refine (mul_le_mul_of_nonneg_left h hn'.le).trans_eq ?_
  field_simp
  ring

def integrandoPrimeroV (J : Linea → Linea → ℝ) (n : ℕ) (a : Ind n (raiz n)) :=
  let v := vCorta J n
  let X := corta J 1 n
  celdaUnoV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*v a) (leeBaseV n a) +
    (n:ℝ)^2*aportaTrazaV X v a/2

def cuboPrimeroV (J : Linea → Linea → ℝ) (n : ℕ) :=
  (∑ p : Fin n × Fin n, integrandoPrimeroV J n (atomoCeldaV p))/(n:ℝ)^2

theorem primeraEnCuboV (hn : 0 < n) (J : Linea → Linea → ℝ) :
    mediaPrimeraV J n =
      cuboPrimeroV J n + residualV (corta J 1 n) (vCorta J n)/2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold cuboPrimeroV
  rw [← sumaCeldasV]
  dsimp only [mediaPrimeraV,integrandoPrimeroV]
  rw [primeraTrazaCeldasV,sum_add_distrib,← sum_div,← mul_sum]
  field_simp
  ring

theorem limiteCuboV :
    Tendsto (fun n : ℕ => mallaV nucleoV.J n -
      ((n:ℝ)*cuboPrimeroV nucleoV.J n + mediaSegundaV nucleoV.J n)) atTop (𝓝 0) := by
  have h := (limiteResidualV.div_const 2).sub (limiteDefectoV.div_const 4)
  rw [zero_div,zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < n := by omega
  rw [mallaAbiertaV hp,primeraEnCuboV hp]
  ring

theorem afinDesdeCuboV {a b c : ℝ}
    (h₁ : Tendsto (fun n : ℕ => (n:ℝ)*(cuboPrimeroV nucleoV.J n - a)) atTop (𝓝 b))
    (h₂ : Tendsto (mediaSegundaV nucleoV.J) atTop (𝓝 c)) : AfinV := by
  refine ⟨a,b+c,?_⟩
  have h := limiteCuboV.add (h₁.add h₂)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall (by intro n; ring))

/-- Lectura de cualquier fuente por pares orientados de átomos.
La matriz unidad sigue contando las líneas comunes con multiplicidad. -/
theorem lecturaPorEnlacesV (X : MatV n) (x : VectorR n) (a : Ind n (raiz n)) :
    lecturaJ X x a = ∑ b, enlaceV X a b * x b := by
  let f := fun (i : LineasD n) (b : Ind n (raiz n)) =>
    (∑ j ∈ inc n (raiz n) b, X i j) * x b
  calc
    _ = ∑ i ∈ inc n (raiz n) a, ∑ b, f i b := by
      unfold lecturaJ ReinasMascara.lectura
      refine sum_congr rfl fun i _ => ?_
      exact incidenciaV (X i) x
    _ = _ := by
      rw [sum_comm]
      simp only [f,enlaceV,sum_mul]

theorem segundaRespuestaPorEnlacesV (J : Linea → Linea → ℝ)
    (a : Ind n (raiz n)) :
    wCorta J n a = segundaFuenteV J n a - familiaRaiz n 0 a *
      ∑ b, (((inc n (raiz n) a ∩ inc n (raiz n) b).card : ℝ) +
        enlaceV (corta J 1 n) a b) * segundaFuenteV J n b := by
  rw [segundaSinCocienteV]
  change segundaFuenteV J n a - familiaRaiz n 0 a *
    lecturaJ (1+corta J 1 n) (segundaFuenteV J n) a = _
  have he (X Y : MatV n) (b) :
      enlaceV (X+Y) a b = enlaceV X a b + enlaceV Y a b := by
    simp only [enlaceV,Matrix.add_apply,sum_add_distrib]
  rw [lecturaPorEnlacesV]
  simp_rw [he,enlaceUnidadV]

theorem tablaCeldaV (p : Fin n × Fin n) :
    (n:ℝ) * familiaRaiz n 0 (atomoCeldaV p) = tablaRaiz n p.1 p.2 := by
  rw [tablaRaiz,masaPoisson,← soporteCeldaV p,fp_pesoEnumera,familiaRaiz,mul_zero]

theorem aporteCeldaV (p : Fin n × Fin n) :
    (n:ℝ) * aporte1 n (atomoCeldaV p) = 3*(tablaRaiz n p.1 p.2)^2 := by
  have h : (inc n (raiz n) (atomoCeldaV p)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  rw [(fuenteJota _).2,campoJota,if_pos h,← mul_assoc,tablaCeldaV]
  ring

def cargaCuboV (X : MatV n) (p : Fin n × Fin n) :=
  (∑ q : Fin n × Fin n, enlaceV X (atomoCeldaV p) (atomoCeldaV q) *
    (3*(tablaRaiz n q.1 q.2)^2))/(n:ℝ)

theorem cargaDesdeCuboV (hn : 0 < n) (X : MatV n) (p : Fin n × Fin n) :
    lecturaJ X (fuenteUno n) (atomoCeldaV p) = cargaCuboV X p := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hf : fuenteUno n = aporte1 n :=
    funext fun a => (fuenteJota a).1.trans (fuenteJota a).2.symm
  rw [hf,lecturaPorEnlacesV]
  let f := fun b => enlaceV X (atomoCeldaV p) b * aporte1 n b
  have h : (∑ b, f b) = ∑ b ∈ interiorT n, f b := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : (inc n (raiz n) b).card = 4
    · rw [if_pos hb]
    · rw [if_neg hb]
      unfold f
      rw [(fuenteJota _).2,campoJota,if_neg hb,mul_zero,mul_zero]
  change (∑ b, f b) = _
  rw [h,sumaCeldasV,cargaCuboV,sum_div]
  refine sum_congr rfl fun q _ => ?_
  unfold f
  rw [← aporteCeldaV q]
  field_simp
  ring

theorem baseDesdeCuboV (hn : 0 < n) (p : Fin n × Fin n) :
    leeBaseV n (atomoCeldaV p) = cargaCuboV 1 p := by
  have hf : fuenteUno n = aporte1 n :=
    funext fun a => (fuenteJota a).1.trans (fuenteJota a).2.symm
  rw [← cargaDesdeCuboV hn,hf,lecturaJ,Matrix.one_mulVec]
  rfl

theorem cargaContactosV (p : Fin n × Fin n) :
    cargaCuboV 1 p =
      (∑ q : Fin n × Fin n, ((inc n (raiz n) (atomoCeldaV p) ∩
        inc n (raiz n) (atomoCeldaV q)).card:ℝ) * (3*(tablaRaiz n q.1 q.2)^2))/(n:ℝ) := by
  simp only [cargaCuboV,enlaceUnidadV]

theorem respuestaDesdeCuboV (hn : 0 < n) (J : Linea → Linea → ℝ) (p : Fin n × Fin n) :
    (n:ℝ) * vCorta J n (atomoCeldaV p) = tablaRaiz n p.1 p.2 *
      (3*tablaRaiz n p.1 p.2 - cargaCuboV 1 p - cargaCuboV (corta J 1 n) p) := by
  have hc : (inc n (raiz n) (atomoCeldaV p)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  have hadd (X Y : MatV n) (x : VectorR n) (a) :
      lecturaJ (X+Y) x a = lecturaJ X x a + lecturaJ Y x a := by
    simp only [lecturaJ,Matrix.add_mulVec,ReinasMascara.lectura,Pi.add_apply,sum_add_distrib]
  rw [primeraSinCocienteV]
  dsimp only [coeficienteV]
  rw [campoJota,if_pos hc,← mul_assoc,tablaCeldaV,hadd,
    cargaDesdeCuboV hn,cargaDesdeCuboV hn]
  ring

/-- Los argumentos d y e corresponden a la suma de la diagonal y a
la suma completa del núcleo escalado sobre las mismas cuatro caras. -/
def polinomioCuboV (p u z d e : ℝ) :=
  let y := p*(3*p-u-z)
  celdaUnoV p y u + (e*(y+3*p^2) - d*y)/2

def muestraCuboV (X : MatV n) (p : Fin n × Fin n) :=
  let a := atomoCeldaV p
  polinomioCuboV (tablaRaiz n p.1 p.2) (cargaCuboV 1 p) (cargaCuboV X p)
    ((n:ℝ)*diagonalLeidaV X a) ((n:ℝ)*enlaceV X a a)

theorem integrandoCuboV (hn : 0 < n) (J : Linea → Linea → ℝ) (p : Fin n × Fin n) :
    integrandoPrimeroV J n (atomoCeldaV p) = muestraCuboV (corta J 1 n) p := by
  dsimp only [integrandoPrimeroV,muestraCuboV,polinomioCuboV,aportaTrazaV]
  rw [tablaCeldaV,baseDesdeCuboV hn,Pi.add_apply,← respuestaDesdeCuboV hn J p,
    ← aporteCeldaV p]
  ring

theorem cuboSinRespuestasV (hn : 0 < n) (J : Linea → Linea → ℝ) :
    cuboPrimeroV J n =
      (∑ p : Fin n × Fin n, muestraCuboV (corta J 1 n) p)/(n:ℝ)^2 := by
  simp only [cuboPrimeroV,integrandoCuboV hn]

/-- El mismo núcleo actúa dos veces. La fuente cuadrática conserva la
masa de la vacancia y el factor de la segunda derivada. -/
def transmisionV (X : MatV n) (a b : Ind n (raiz n)) :=
  ((inc n (raiz n) a ∩ inc n (raiz n) b).card:ℝ) + enlaceV X a b

def razonUnoV (X : MatV n) (a : Ind n (raiz n)) :=
  campoJota n a - ∑ b, transmisionV X a b * (familiaRaiz n 0 b * campoJota n b)

def fuenteBrutaV (X : MatV n) (a : Ind n (raiz n)) :=
  let r := razonUnoV X a
  let g := campoJota n a
  r^2 + 2*g*r + g^2/3

def razonDosV (X : MatV n) (a : Ind n (raiz n)) :=
  fuenteBrutaV X a - ∑ b, transmisionV X a b * (familiaRaiz n 0 b * fuenteBrutaV X b)

def pesoUnoV (X : MatV n) : VectorR n := fun a =>
  familiaRaiz n 0 a * (razonUnoV X a + campoJota n a)

def pesoDosV (X : MatV n) : VectorR n := fun a =>
  familiaRaiz n 0 a * (razonDosV X a + 4*campoJota n a*razonUnoV X a + 8/3*(campoJota n a)^2)

theorem coeficientePorEnlacesV (J : Linea → Linea → ℝ) (a : Ind n (raiz n)) :
    coeficienteV J n a = razonUnoV (corta J 1 n) a := by
  have he (X : MatV n) (b) : enlaceV (1+X) a b = transmisionV X a b := by
    rw [transmisionV,← enlaceUnidadV]
    simp only [enlaceV,Matrix.add_apply,sum_add_distrib]
  rw [coeficienteV,lecturaPorEnlacesV,razonUnoV]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [he,(fuenteJota b).1]

theorem dosRespuestasV (J : Linea → Linea → ℝ) (a : Ind n (raiz n)) :
    vCorta J n a = familiaRaiz n 0 a * razonUnoV (corta J 1 n) a ∧
    wCorta J n a = familiaRaiz n 0 a * razonDosV (corta J 1 n) a := by
  constructor
  · simp only [primeraSinCocienteV,coeficientePorEnlacesV]
  · rw [segundaRespuestaPorEnlacesV,razonDosV,mul_sub]
    simp only [segundaFuenteV,coeficientePorEnlacesV,fuenteBrutaV,transmisionV]

theorem dosPesosV (J : Linea → Linea → ℝ) (n : ℕ) :
    vCorta J n + aporte1 n = pesoUnoV (corta J 1 n) ∧
    wCorta J n + aporte2 (n:=n) (vCorta J n) = pesoDosV (corta J 1 n) := by
  constructor
  · funext a
    rw [Pi.add_apply,(dosRespuestasV J a).1,(fuenteJota a).2,pesoUnoV,mul_add]
  · funext a
    rw [Pi.add_apply,(dosRespuestasV J a).2,abreAporteV,(dosRespuestasV J a).1,pesoDosV]
    ring

def corrienteV (X : MatV n) :=
  (linealV X (pesoDosV X) - 2*contactoV X (pesoUnoV X) - retornoV X (pesoUnoV X))/4

def segundaCeldaV (X : MatV n) (a : Ind n (raiz n)) :=
  let p := (n:ℝ) * familiaRaiz n 0 a
  celdaDosV p (p * razonUnoV X a) (p * razonDosV X a) (leeBaseV n a) (leeCuadradoV n a)
    - 3*(p * (razonUnoV X a + campoJota n a))^2

def cuboSegundoV (X : MatV n) :=
  (∑ p : Fin n × Fin n, segundaCeldaV X (atomoCeldaV p))/(n:ℝ)^2 + corrienteV X

theorem segundaEnCuboV (hn : 0 < n) (J : Linea → Linea → ℝ) :
    mediaSegundaV J n = cuboSegundoV (corta J 1 n) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  let X := corta J 1 n
  let f := fun a => celdaDosV ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*vCorta J n a)
    ((n:ℝ)*wCorta J n a) (leeBaseV n a) (leeCuadradoV n a)
  have hs (a) : segundaCeldaV X a = f a - (3*(n:ℝ)^2)*(pesoUnoV X a)^2 := by
    dsimp only [f,segundaCeldaV,pesoUnoV,X]
    rw [(dosRespuestasV J a).1,(dosRespuestasV J a).2,← mul_assoc,← mul_assoc]
    ring
  have ht : (∑ p : Fin n × Fin n, segundaCeldaV X (atomoCeldaV p)) =
      (∑ a ∈ interiorT n, f a) - (3*(n:ℝ)^2)*∑ a ∈ interiorT n, (pesoUnoV X a)^2 := by
    rw [← sumaCeldasV]
    simp only [hs,sum_sub_distrib,← mul_sum]
  obtain ⟨h₁,h₂⟩ := dosPesosV J n
  dsimp only [mediaSegundaV,cuboSegundoV,segundoAbiertoV,corrienteV]
  rw [h₁,h₂,ht]
  unfold f X
  field_simp
  ring

def casillasFisicasV (X : MatV n) :=
  (∑ p : Fin n × Fin n, muestraCuboV X p)/(n:ℝ)^2

theorem limiteCasillasFisicasV :
    Tendsto (fun n : ℕ => mallaV nucleoV.J n -
      ((n:ℝ)*casillasFisicasV (corta nucleoV.J 1 n) + cuboSegundoV (corta nucleoV.J 1 n)))
      atTop (𝓝 0) := by
  apply limiteCuboV.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < n := by omega
  rw [cuboSinRespuestasV hp,segundaEnCuboV hp]
  rfl

theorem afinDesdeCasillasFisicasV {a b c : ℝ}
    (h₁ : Tendsto (fun n : ℕ =>
      (n:ℝ)*(casillasFisicasV (corta nucleoV.J 1 n) - a)) atTop (𝓝 b))
    (h₂ : Tendsto (fun n : ℕ => cuboSegundoV (corta nucleoV.J 1 n)) atTop (𝓝 c)) :
    AfinV := by
  refine ⟨a,b+c,?_⟩
  have h := limiteCasillasFisicasV.add (h₁.add h₂)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall (by intro n; ring))

end
end ReinasComponentes
