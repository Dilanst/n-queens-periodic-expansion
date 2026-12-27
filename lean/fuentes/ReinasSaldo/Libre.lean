import ReinasContraccion

/-! Grado auxiliar cero de la lectura sin marca. Se conservan todos los
átomos vivos, incluidas las vacantes, y se usan los márgenes de la rama. -/
namespace ReinasSaldo.Libre
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior ReinasRefina ReinasFibras.Insercion
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasPaso ReinasEstabilidad ReinasExistencia
open ReinasUnica.Bloques ReinasMarca ReinasRamas
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 2500000
set_option maxRecDepth 2400

variable {s n J p : ℕ} {b B K r : ℝ} {U : Atomos} {L R C D : Finset ℕ}
  {x w : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ} {u : Finset ℕ → ℂ}

theorem primerPar (β : Serie2) (h₀ : fondoW β 0 0 = 1) (h₁ : ∀ h, β 1 h = 0) :
    lee (aisladoU (fondoW β) 2) 1 0 = 2 * ∑ h ∈ range 3, β 2 h := by
  have h : fondoW β 1 0 = 0 := by simp [fondoW,h₁]
  have h₂ : fondoW β 2 0 = ∑ h ∈ range 3, β 2 h := by simp [fondoW,brutoInicial]
  have hi := inversoEnOrigen h₀ (l := 2) (by decide)
  rw [aisladoU,leePorD]
  norm_num [estrella,sum_range_succ,leeDos,h,hi,h₂]

theorem unidad (H : FondoAxial U L R C s)
    (hne : ∀ a ∈ fibrasFila U L, a.Nonempty)
    (hm : ∀ i ∈ L, Pares.proyecta U L u i = 0) :
    (∑ h ∈ range 3, parOrdenado U L R u (indicador h)) = -Pares.sobrante U L u := by
  have hb : Pares.bilineal U L u u = 0 := by
    rw [Pares.contrae]
    exact sum_eq_zero fun i hi => by rw [hm i hi,zero_mul]
  calc
    _ = Pares.bilineal U L u u - Pares.sobrante U L u := by
      simp_rw [Pares.porChoque H hne]
      unfold Pares.bilineal Pares.sobrante
      simp only [← sum_sub_distrib]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      have hk : (a ∩ R).card + (e ∩ R).card < 3 := by
        have := (H.ejes a ha).2
        have := (H.ejes e he).2
        omega
      have hi : (∑ h ∈ range 3, indicador h ((a ∩ R).card + (e ∩ R).card)) = 1 := by
        simp [indicador,hk]
      by_cases h : 0 < (a ∩ e).card
      · simp only [if_pos h,← mul_sum,← sum_mul,hi,Nat.cast_sub (show 1 ≤ (a ∩ e).card from h)]
        ring
      · have hz : (a ∩ e).card = 0 := by omega
        simp [hz]
    _ = _ := by rw [hb,zero_sub]

theorem fisica (Y : DatosRama n s J p b B K r D L R C w) :
    lee (aisladoU (fondoW (Balance.pares Y)) 2) 1 0 =
      ((2*r:ℝ):ℂ)^2 * Pares.sobrante (catalogo n D) L (dx (viva L Y.x) 0) := by
  rw [primerPar _ (Balance.origen Y) (fun _ => rfl)]
  have h := unidad (u := dx (viva L Y.x) 0) Y.H
    (fun a ha => noVacioCatalogo n D a (mem_filter.mp ha).1)
    (fun _ hi => Margenes.derivada Y hi)
  simp only [Balance.pares,conflictos,Complex.real_smul,Complex.ofReal_pow,
    ← sum_div,← mul_sum,sum_neg_distrib,h]
  ring

/-- Convolución univariante. El cociente se identifica por multiplicación
en cada rectángulo finito, incluida la longitud mínima de la inversa. -/
theorem cociente (β : Serie2) (h₀ : fondoW β 0 0 = 1)
    (F G : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (he : deriv F =ᶠ[𝓝 0] fun z => G z * F z)
    (ρ : ℂ) (hx : ∀ k, fondoW β k 0 = ρ^k * jet F k) (a : ℕ) :
    lee (aisladoU (fondoW β) (a+1)) a 0 = ρ^(a+1) * jet G a := by
  let A : Serie2 := fun i _ => ρ^(i+1) * jet G i
  have hh : Cerca (a+1) 0 (dz (dos (fondoW β))) (dos A * dos (fondoW β)) := by
    intro i _ g hg
    have heq : g = 0 := by omega
    subst g
    rw [leeD,leeDos,hx]
    simp only [leePor,estrella,Nat.zero_add,sum_range_one,Nat.sub_zero,leeDos,hx,A]
    rw [mul_left_comm,← jetDeriv hF,jetCongr he,jetProducto hG hF,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hk : i+1 = j+1+(i-j) := by rw [mem_range] at hj;omega
    rw [hk,pow_add]
    ring
  have hh' : Cerca (a+1) 0 (aisladoU (fondoW β) (a+1)) (dos A) :=
    (derecha (invFinCerca h₀ (a+1) 0)).mp hh
  exact (hh' a (by omega) 0 le_rfl).trans (leeDos A a 0)

def total (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (P : ℂ → ℂ) :=
  ReinasFibras.Insercion.masa U L R x P (fun _ => 1)

/-- El corte h ≤ k no elimina ningún término del jet de orden k. -/
theorem completa (H : FondoAxial U L R C s) (W : Camino U L R x P) (r : ℝ) (k : ℕ) :
    fondoW (bruta U L x P (cuentaFila R) r) k 0 =
      ((2*r:ℝ):ℂ)^k * jet (total U L R x P) k := by
  have hy : ∀ T ∈ juegos U L, AnalyticAt ℂ (ReinasExtraccion.pieza P x T) 0 :=
    fun _ hT => piezaAnalitica W.accionA
      fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hT)).1 he)
  have hb (h : ℕ) : bruta U L x P (cuentaFila R) r k h =
      ∑ T ∈ juegos U L, if cuentaFila R T = h then
        ((2*r:ℝ):ℂ)^k * jet (ReinasExtraccion.pieza P x T) k else 0 := by
    simp only [bruta,juegos,sum_filter,ite_and,Complex.real_smul,Complex.ofReal_pow]
  have he : total U L R x P = fun z =>
      ∑ T ∈ juegos U L, ReinasExtraccion.pieza P x T z := by
    funext z
    simp only [total,ReinasFibras.Insercion.masa,one_mul]
  simp only [fondoW,brutoInicial,one_mul,hb]
  rw [he,ReinasExtraccion.jetFinito (juegos U L) (ReinasExtraccion.pieza P x) hy,
    mul_sum,sum_comm]
  refine sum_congr rfl fun T hT => ?_
  by_cases hk : cuentaFila R T ≤ k
  · rw [sum_eq_single_of_mem (cuentaFila R T) (mem_range.mpr (Nat.lt_succ_of_le hk)),if_pos rfl]
    exact fun j _ hj => if_neg (Ne.symm hj)
  · have hh := (lt_of_not_ge hk).trans_le (cuentaPar H (seleccionCabe (enJuegos.mp hT))).2
    have hn := anulaPieza W.accionA
      (fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hT)).1 he)) k hh
    simp [hn]

theorem totalCero (H : FondoAxial U L R C s) (W : Camino U L R x P) :
    total U L R x P 0 = 1 := by
  have h := (completa H W 0 0).symm.trans (arranque H W 0)
  simpa only [pow_zero,one_mul,jetCero] using h

theorem sinMarca (H : FondoAxial U L R C s) (W : Camino U L R x P) (r : ℝ) (a : ℕ) :
    lee (aisladoU (fondoW (conflictos U L R x P r)) (a+1)) a 0 =
      ((2*r:ℝ):ℂ)^(a+1) * jet (fun z =>
        fuente U L R x P (fun _ => 1) z / total U L R x P z) a := by
  let F := total U L R x P
  let G := fun z => deriv F z / F z
  have hF : AnalyticAt ℂ F 0 := analiticaMasa W _
  have hn : F 0 ≠ 0 := by rw [show F 0 = 1 from totalCero H W];exact one_ne_zero
  have hG : AnalyticAt ℂ G 0 := hF.deriv.fun_div hF hn
  have he : deriv F =ᶠ[𝓝 0] fun z => G z * F z := by
    filter_upwards [hF.continuousAt.eventually_ne hn] with z hz
    exact (div_mul_cancel₀ _ hz).symm
  have hg : G =ᶠ[𝓝 0] fun z => fuente U L R x P (fun _ => 1) z / total U L R x P z := by
    filter_upwards [ReinasFibras.Insercion.germen H W (fun _ => 1)] with z hz
    exact congrArg (fun v => v / F z) hz
  rw [← tablaDirecta H W r,← jetCongr hg]
  exact cociente _ (arranque H W r) F G hF hG he _ (completa H W r) a

/-- Líneas ocupadas por una selección admisible. -/
def ocupadas (T : Atomos) := T.biUnion id

theorem ocupa {T : Atomos} (hT : T ∈ juegos U L) : ocupadas T ⊆ L := by
  intro i hi
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp ((seleccionCabe (enJuegos.mp hT)).1 ha)).2 h

theorem vetado (H : FondoAxial U L R C s) {T : Atomos} (hT : T ∈ juegos U L)
    {e : Finset ℕ} (he : e ∈ fibrasFila U L) (hne : e.Nonempty) :
    e ∈ vetos U L T ↔ 0 < (ocupadas T ∩ e).card := by
  rw [vetoEsChoque H hT he,card_pos]
  constructor
  · rintro (h|⟨a,ha,h⟩)
    · obtain ⟨i,hi⟩ := hne
      exact ⟨i,mem_inter.mpr ⟨mem_biUnion.mpr ⟨e,h,hi⟩,hi⟩⟩
    · obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨i,mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,ha,hj⟩,hi⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨hj,hk⟩ := mem_inter.mp hi
    obtain ⟨a,ha,hl⟩ := mem_biUnion.mp hj
    exact Or.inr ⟨a,ha,Finset.not_disjoint_iff.mpr ⟨i,hk,hl⟩⟩

theorem lineas (A : Finset ℕ) (ha : A ⊆ L)
    (hm : ∀ i ∈ L, Pares.proyecta U L u i = 0) :
    ∑ e ∈ fibrasFila U L, ((A ∩ e).card:ℂ) * u e = 0 := by
  have h : (∑ i ∈ A, Pares.proyecta U L u i) = 0 := sum_eq_zero fun i hi => hm i (ha hi)
  rw [← h]
  unfold Pares.proyecta
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,show A.filter (fun i => i ∈ e) = A ∩ e by ext; simp,sum_const,nsmul_eq_mul]

theorem exceso (H : FondoAxial U L R C s) {T : Atomos} (hT : T ∈ juegos U L)
    (hne : ∀ e ∈ fibrasFila U L, e.Nonempty)
    (hm : ∀ i ∈ L, Pares.proyecta U L u i = 0) :
    -(∑ e ∈ vetos U L T, u e) =
      ∑ e ∈ fibrasFila U L, (((ocupadas T ∩ e).card-1:ℕ):ℂ) * u e := by
  have hv : vetos U L T =
      (fibrasFila U L).filter (fun e => 0 < (ocupadas T ∩ e).card) := by
    ext e
    rw [mem_filter]
    constructor
    · intro h
      have he := (mem_sdiff.mp h).1
      exact ⟨he,(vetado H hT he (hne _ he)).mp h⟩
    · exact fun h => (vetado H hT h.1 (hne _ h.1)).mpr h.2
  rw [hv,sum_filter,← zero_sub]
  conv_lhs => lhs; rw [← lineas _ (ocupa hT) hm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : 0 < (ocupadas T ∩ e).card
  · rw [if_pos hp,Nat.cast_sub (show 1 ≤ (ocupadas T ∩ e).card from hp),Nat.cast_one,sub_mul,one_mul]
  · have hh : (ocupadas T ∩ e).card = 0 := by omega
    simp [hh]

/-- La partición del cociente sólo usa incrementos de los pesos físicos. -/
def particion (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) :=
  ∑ T ∈ juegos U L, cambio x T z

def numerador (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) :=
  ∑ T ∈ juegos U L, cambio x T z *
    ∑ e ∈ fibrasFila U L, (((ocupadas T ∩ e).card-1:ℕ):ℂ) * dx x z e

def razon (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) :=
  numerador U L x z / particion U L x z

theorem simplifica (H : FondoAxial U L R C s)
    (hne : ∀ e ∈ fibrasFila U L, e.Nonempty)
    (P : ℂ → ℂ) {z : ℂ} (hm : ∀ i ∈ L, Pares.proyecta U L (dx x z) i = 0) :
    fuente U L R x P (fun _ => 1) z / total U L R x P z = razon U L x z := by
  have ht : total U L R x P z = particion U L x z * Complex.exp (P 0 - P z) := by
    simp only [total,ReinasFibras.Insercion.masa,particion,one_mul,ReinasExtraccion.pieza,sum_mul]
  have hn : fuente U L R x P (fun _ => 1) z =
      numerador U L x z * Complex.exp (P 0 - P z) := by
    simp only [ReinasFibras.Insercion.fuente,ReinasFibras.Insercion.choques,
      numerador,← sum_neg_distrib,sum_mul,one_mul]
    refine sum_congr rfl fun T hT => ?_
    rw [← exceso H hT hne hm,ReinasExtraccion.pieza]
    ring
  rw [ht,hn,razon,mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem margenes (Y : DatosRama n s J p b B K r D L R C w) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ L,
      Pares.proyecta (catalogo n D) L (dx (viva L Y.x) z) i = 0 := by
  filter_upwards [ReinasFibras.Insercion.entorno (caminoDeRama Y).pesos,
    Y.hm.eventually_nhds] with z hz hm
  intro i hi
  rw [Pares.proyecta,← sum_filter]
  have h := HasDerivAt.sum (u:=ramaFila (catalogo n D) L i) (A:=viva L Y.x)
    (A':=dx (viva L Y.x) z) (x:=z) (fun _ he => hz _ (mem_filter.mp he).1)
  apply h.unique
  exact (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq
    (hm.mono fun _ h => margenVivo h i hi)

/-- Para todo orden de inserción, los únicos contactos que aparecen
en el numerador tienen al menos dos líneas ocupadas en común. -/
theorem todos (Y : DatosRama n s J p b B K r D L R C w) (a : ℕ) :
    lee (aisladoU (fondoW (Balance.pares Y)) (a+1)) a 0 =
      ((2*r:ℝ):ℂ)^(a+1) * jet (razon (catalogo n D) L (viva L Y.x)) a := by
  rw [Balance.pares,sinMarca Y.H (caminoDeRama Y)]
  refine congrArg (fun v => ((2*r:ℝ):ℂ)^(a+1) * v) (jetCongr ?_ _)
  filter_upwards [margenes Y] with z hz
  exact simplifica Y.H (fun e he => noVacioCatalogo n D e (mem_filter.mp he).1) _ hz

theorem equivalencia (Y : DatosRama n s J p b B K r D L R C w) (a : ℕ) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) a 0 ↔
      ((2*r:ℝ):ℂ)^(a+1) * jet (razon (catalogo n D) L (viva L Y.x)) a =
        ((a:ℂ)+1) * lee (serieU (Balance.motor Y) (a+1)) (a+1) 0 := by
  simp only [LocalU,Nat.mul_zero,Nat.add_zero,todos,leeD]

theorem inicial (H : FondoAxial U L R C s) (W : Camino U L R x P) :
    particion U L x 0 = 1 := by
  simpa only [total,ReinasFibras.Insercion.masa,particion,one_mul,ReinasExtraccion.pieza,
    sub_self,Complex.exp_zero,mul_one] using totalCero H W

theorem analiticas (W : Camino U L R x P) :
    AnalyticAt ℂ (particion U L x) 0 ∧ AnalyticAt ℂ (numerador U L x) 0 := by
  have h (T) (hT : T ∈ juegos U L) : AnalyticAt ℂ (cambio x T) 0 :=
    cambioAnalitico fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hT)).1 he)
  constructor
  · exact Finset.analyticAt_sum (f:=cambio x) _ h
  · unfold numerador
    apply Finset.analyticAt_sum
    intro T hT
    apply AnalyticAt.fun_mul (h T hT)
    apply Finset.analyticAt_sum
    intro e he
    unfold dx
    exact analyticAt_const.mul (W.pesos e he).deriv

theorem triangular {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (h₀ : F 0 = 1) (ρ : ℂ) (B : ℕ → ℂ) (A : ℕ) :
    (∀ a ≤ A, ρ^(a+1) * jet (fun z => G z / F z) a = B a) ↔
      ∀ a ≤ A, ρ^(a+1) * jet G a =
        ∑ j ∈ range (a+1), B j * (ρ^(a-j) * jet F (a-j)) := by
  let V := fun z => G z / F z
  have hn : F 0 ≠ 0 := by rw [h₀]; exact one_ne_zero
  have hv : AnalyticAt ℂ V 0 := hG.fun_div hF hn
  have he : G =ᶠ[𝓝 0] fun z => V z * F z := by
    filter_upwards [hF.continuousAt.eventually_ne hn] with z hz
    exact (div_mul_cancel₀ _ hz).symm
  have base (a : ℕ) : ρ^(a+1) * jet G a =
      ∑ j ∈ range (a+1), (ρ^(j+1) * jet V j) * (ρ^(a-j) * jet F (a-j)) := by
    rw [jetCongr he,jetProducto hv hF,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hk : a+1 = j+1+(a-j) := by rw [mem_range] at hj; omega
    rw [hk,pow_add]
    ring
  constructor
  · intro h a ha
    rw [base]
    refine sum_congr rfl fun j hj => ?_
    exact congrArg (fun v => v * (ρ^(a-j) * jet F (a-j)))
      (h j (le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) ha))
  · intro h a ha
    induction a using Nat.strong_induction_on with
    | h a ih =>
      have ee := (base a).symm.trans (h a ha)
      have hh : (∑ j ∈ range a, (ρ^(j+1) * jet V j) * (ρ^(a-j) * jet F (a-j))) =
          ∑ j ∈ range a, B j * (ρ^(a-j) * jet F (a-j)) := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        exact congrArg (fun v => v * (ρ^(a-j) * jet F (a-j)))
          (ih j hj' (hj'.le.trans ha))
      rw [sum_range_succ,sum_range_succ,hh] at ee
      simpa only [Nat.sub_self,pow_zero,jetCero,h₀,mul_one] using add_left_cancel ee

/-- Identidad finita sin divisiones por la escala ni por series. El corte
del motor que interviene en cada sumando es el propio del orden j. -/
theorem criterio (Y : DatosRama n s J p b B K r D L R C w) (A : ℕ) :
    (∀ a ≤ A, LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) a 0) ↔
      ∀ a ≤ A, ((2*r:ℝ):ℂ)^(a+1) * jet (numerador (catalogo n D) L (viva L Y.x)) a =
        ∑ j ∈ range (a+1), (((j:ℂ)+1) * lee (serieU (Balance.motor Y) (j+1)) (j+1) 0) *
          (((2*r:ℝ):ℂ)^(a-j) * jet (particion (catalogo n D) L (viva L Y.x)) (a-j)) := by
  simp only [equivalencia]
  obtain ⟨hf,hg⟩ := analiticas (caminoDeRama Y)
  exact triangular hf hg (inicial Y.H (caminoDeRama Y)) ((2*r:ℝ):ℂ)
    (fun j => ((j:ℂ)+1) * lee (serieU (Balance.motor Y) (j+1)) (j+1) 0) A

end Trabajo
end
end ReinasSaldo.Libre
