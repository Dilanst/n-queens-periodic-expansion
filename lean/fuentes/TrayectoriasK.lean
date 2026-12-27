import TasasK

/-! Las trayectorias del motor físico a todo orden, sin hipótesis. Cada precisión J elige por su cuenta la
fracción, el radio y la partición; a la precisión K se la atiende con J = K+2. -/
namespace ReinasOrdenK
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas ReinasInserta
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasLeyHC2
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Cuanto pide la vía a la precisión J, con las constantes a la vista. Los defectos de fila y de llegada
llevan la misma tasa n^(-(J+1)). -/
structure Ficha (J m : ℕ) (b ρ M ι γ α U C E : ℝ) (N : ℕ) : Prop where
  corte : 0 < b ∧ b < 1 ∧ 0 < ρ ∧ b + ρ/b < α
  signos : 0 < M ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ C ∧ 0 ≤ E
  mallas : MallasFirmadas (procesoFisico Λlazos m J) b ρ
  filas : ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
      (procesoFisico Λlazos m J n).desvio π t z < ρ →
      |ReinasTasas.fila J m b ρ π t h z - 1| ≤ C/(n:ℝ)^(J+1)
  fijo : ∀ n ≥ N, 0 < n → PasoFijo (Dfis m n) (procesoFisico Λlazos m J n) b ρ α M ι γ U J 1 0
    (C/(n:ℝ)^(J+1)) (C/(n:ℝ)^(J+1)) (E * (1 + (n:ℝ)^(2/3:ℝ)))

/-- M precede a α, α al corte b = α/8, y después van el radio, la partición y el umbral en n. -/
theorem hayFicha (J : ℕ) (hJ : 3 ≤ J) :
    ∃ (b ρ : ℝ) (m : ℕ) (M ι γ α U C E : ℝ) (N : ℕ), Ficha J m b ρ M ι γ α U C E N := by
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ1,hI⟩ := interiorFisico Λlazos reconstruccionFisica cotaLazos
  obtain ⟨α₀,hα₀,h6⟩ := llegadas J (by omega) M hM
  obtain ⟨α,hα,hαα₀,hα2⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ α ≤ 1/2 :=
    ⟨min α₀ (1/2),lt_min hα₀ (by norm_num),min_le_left _ _,min_le_right _ _⟩
  have hb : 0 < α/8 := by positivity
  have hb1 : α/8 < 1 := by linarith only [hα2]
  obtain ⟨U,ρ₁,hρ₁,hI⟩ := hI J (α/8) hb hb1
  obtain ⟨ρ₂,hρ₂,h5⟩ := ReinasOrdenK.filas J hJ (α/8) hb hb1
  obtain ⟨ρ₃,hρ₃,h6⟩ := h6 α hα hαα₀ (α/8) hb hb1
  obtain ⟨ρ₄,hρ₄,h7⟩ := salidaFisica J (α/8) hb hb1
  obtain ⟨ρ₅,hρ₅,h8⟩ := mallasFirmadasFisicas (α/8) hb hb1
  have hαb : 0 < α*(α/8)/2 := by positivity
  obtain ⟨ρ,hρ,hr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ ≤ ρ₄ ∧ ρ ≤ ρ₅ ∧ ρ ≤ α*(α/8)/2 :=
    ⟨min ρ₁ (min ρ₂ (min ρ₃ (min ρ₄ (min ρ₅ (α*(α/8)/2))))),
      lt_min hρ₁ (lt_min hρ₂ (lt_min hρ₃ (lt_min hρ₄ (lt_min hρ₅ hαb)))),
      by simp only [← le_min_iff]; exact le_rfl⟩
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆⟩ := hr
  have hbα : α/8 + ρ/(α/8) < α := by
    have h : ρ/(α/8) ≤ α/2 := by rw [div_le_iff₀ hb]; linarith only [r₆]
    linarith only [h,hα]
  obtain ⟨m₁,hI⟩ := hI ρ hρ r₁
  obtain ⟨m₂,h5⟩ := h5 ρ hρ r₂
  obtain ⟨m₃,h6⟩ := h6 ρ hρ r₃ hbα
  obtain ⟨m₄,h7⟩ := h7 ρ hρ r₄
  obtain ⟨m₅,h8⟩ := h8 ρ hρ r₅
  let m := m₁+m₂+m₃+m₄+m₅
  obtain ⟨N₁,hI⟩ := hI m (by omega)
  obtain ⟨C₂,hC₂,N₂,h5⟩ := h5 m (by omega)
  obtain ⟨C₃,hC₃,N₃,h6⟩ := h6 m (by omega)
  obtain ⟨E,hE,N₄,h7⟩ := h7 m (by omega)
  obtain ⟨N₅,h2⟩ := inicioFisico m ρ hρ
  have hf : ∀ n ≥ N₂, 0 < n → ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada (α/8) n →
      ∀ z, ParcialLegal π t z → sinSalida π ((para (procesoFisico Λlazos m J n) (α/8) ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        |ReinasTasas.fila J m (α/8) ρ π t h z - 1| ≤ (C₂+C₃)/(n:ℝ)^(J+1) := by
    intro n hn hp π t h ht z hz hs hd
    exact (h5 n hn hp π t h ht z hz hs hd).trans
      (div_le_div_of_nonneg_right (by linarith only [hC₃]) (by positivity))
  refine ⟨α/8,ρ,m,M,ι,γ,α,U,C₂+C₃,E,N₁+N₂+N₃+N₄+N₅,⟨hb,hb1,hρ,hbα⟩,
    ⟨hM,hι,hγ,hγ1,by positivity,hE⟩,h8 m (by omega) Λlazos J,fun n hn hp => hf n (by omega) hp,?_⟩
  intro n hn hp
  exact {
    medida := rfl
    inicio := ⟨1,id,h2 n (by omega) hp⟩
    interior := hI n (by omega) hp
    paso := fun π t h ht z hz hs hd => sinPaquetes (hf n (by omega) hp π t h ht z hz hs hd)
    llegada := fun π z hz hd hc ha => ampliar (h6 n (by omega) hp π z hz hd hc ha) (by
      rw [sub_self,abs_zero,zero_add]
      exact div_le_div_of_nonneg_right (by linarith only [hC₂]) (by positivity))
    salida := h7 n (by omega) hp }

variable {J m : ℕ} {b ρ M ι γ α U C E : ℝ} {N : ℕ}

/-- La ficha, leída con las tasas gruesas del segundo orden. Basta para las piezas de la cola. -/
theorem baseFicha (hJ : 3 ≤ J) (h : Ficha J m b ρ M ι γ α U C E N) :
    BaseTC (procesoFisico Λlazos m J) J b ρ 1 1 1 0 := by
  obtain ⟨⟨hb,hb1,hρ,hα⟩,⟨hM,hι,hγ,hγ1,hC,hE⟩,-,-,hf⟩ := h
  refine ⟨hb,hb1,hρ,fun n => C/(n:ℝ)^(J+1),C,1,E,0,M,ι,γ,α,U,N,⟨C,0,hC,?_⟩,hC,one_pos,hE,le_rfl,
    hM,hι,hγ,hγ1,hα,fun n hn hp => ⟨Dfis m n,?_⟩⟩
  · intro n _ hp
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp) (by omega))
  · have q := hf n hn hp
    refine ⟨q.medida,q.inicio,q.interior,q.paso,fun π z hz hd hc ha =>
      ampliar (q.llegada π z hz hd hc ha) ?_,q.salida⟩
    rw [sub_self,abs_zero,zero_add]
    have h3 : 1/(n:ℝ)^(J+1) ≤ 1/(n:ℝ)^3 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp) (by omega))
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (h3.trans (pisoCoste (J:=J) hp 1 1 0 1)) hC

/-- La masa excepcional media decae de forma exponencial. -/
theorem masaFicha (hJ : 3 ≤ J) (h : Ficha J m b ρ M ι γ α U C E N) :
    ∃ (A c : ℝ) (N' : ℕ), 0 ≤ A ∧ 0 < c ∧ ∀ n ≥ N', 0 < n →
      rara (para (procesoFisico Λlazos m J n) b ρ) ≤ A * Real.exp (-c*(n:ℝ)) := by
  have hfis := baseFicha hJ h
  have he := ingresoDirecto hfis (colaTablero hfis (localesTol hfis (firmadas hfis h.mallas)))
  obtain ⟨_,_,A,c,_,_,_,N',_,_,hA,hc,_,_,_,hN⟩ :=
    desdeProb (insumos (ReinasMascara.aInsumos (ReinasMascara.entrada he)))
  exact ⟨A,c,N',hA,hc,fun n hn hp => (hN n hn hp).1⟩

/-- Los controles de cada recorrido, con las tasas finas. -/
theorem localFicha (h : Ficha J m b ρ M ι γ α U C E N) :
    ∃ N' : ℕ, ∀ n ≥ N', 0 < n → Local (para (procesoFisico Λlazos m J n) b ρ) J 1 0
      (C/(n:ℝ)^(J+1)) (C/(n:ℝ)^(J+1)) (E * (1 + (n:ℝ)^(2/3:ℝ))) := by
  obtain ⟨⟨hb,hb1,hρ,hα⟩,⟨hM,-,-,-,-,-⟩,-,-,hf⟩ := h
  obtain ⟨P,hP⟩ := umbrales (K:=388) hρ hα
  obtain ⟨R,hR⟩ := ReinasTrayecto.corte hb hb1
  refine ⟨N+P+R,fun n hn hp => ?_⟩
  have hh := hf n (by omega) hp
  obtain ⟨med⟩ := monitorTC (Dfis m n) b hh.medida
  obtain ⟨ha,hk⟩ := hP n (by omega) hp
  obtain ⟨h1,ht,_⟩ := hR n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  exact localDesde hp hb hb1 hρ hM.le h1 ht ha hz
    ⟨hh.paso,fun π z => ReinasTrayecto.lectura hp med π _ le_rfl z,hh.llegada,hh.salida⟩

/-- El valor de una fila cualquiera del recorrido: uno si está parado y, si no, la suma de la tasa. -/
theorem filaFicha (h : Ficha J m b ρ M ι γ α U C E N) {n : ℕ} (hn : N ≤ n) (hp : 0 < n)
    (hT : parada b n < n) (π : OrdenFila n) {t : ℕ} (ht : t < parada b n) {a : Historia n}
    (ha : a ∈ tramoReal π ((para (procesoFisico Λlazos m J n) b ρ).F π) t) :
    |ReinasExistencia.fila (recorrido (para (procesoFisico Λlazos m J n) b ρ) π) t a - 1|
      ≤ C/(n:ℝ)^(J+1) := by
  have hC := h.signos.2.2.2.2.1
  by_cases hF : (para (procesoFisico Λlazos m J n) b ρ).F π a.1 a.2
  · rw [conserva ha hF,sub_self,abs_zero]
    positivity
  · rw [despliega ha hF]
    have he := (activo ha hF).1
    subst t
    have hz : ParcialLegal π a.1 a.2 := (memTramo.mp ha).2.1
    rw [sumaFisica _ _ _ (ht.trans hT) _ hz]
    exact h.filas n hn hp π a.1 (ht.trans hT) ht a.2 hz (memTramo.mp ha).2.2.1 (lt_of_not_ge hF)

theorem relajaPrefijos {n : ℕ} {r : Recorrido n} {δ ε : ℝ} (h : PrefijosBuenos r δ) (he : δ ≤ ε) :
    PrefijosBuenos r ε := by
  intro i hi hh
  obtain ⟨I,z,h1,h2,h3,h4⟩ := h i hi hh
  exact ⟨I,z,h1,h2,h3,h4.trans he⟩

/-- La vía a la precisión J para el motor físico con un corte, un radio y una partición dados. -/
def ViaFina (J m : ℕ) (b ρ : ℝ) : Prop :=
  ∃ (C A c : ℝ) (e : ℕ → ℝ) (N : ℕ), 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∃ N' : ℕ, ∀ n ≥ N', e n ≤ ε * (n:ℝ)) ∧
    ∀ n : ℕ, N ≤ n → 0 < n →
      let D := ReinasPaso.motor (fun k => para (procesoFisico Λlazos m J k) b ρ) J n
      OrdenMedia D ≤ A * Real.exp (-c*(n:ℝ)) ∧
      ∀ i ∈ D.s, 0 < D.peso i →
        let r := D.ruta i
        1 ≤ r.T ∧ r.T < n ∧
        (∀ t < r.T, ∀ j ∈ r.s t, 0 < ReinasExistencia.fila r t j ∧
          |Real.log (ReinasExistencia.fila r t j)| ≤ C/(n:ℝ)^(J+1)) ∧
        PrefijosBuenos r (C/(n:ℝ)^(J+1)) ∧
        ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (e n)

theorem viaFicha (hJ : 3 ≤ J) (h : Ficha J m b ρ M ι γ α U C E N) : ViaFina J m b ρ := by
  obtain ⟨A,c,N₁,hA,hc,hm⟩ := masaFicha hJ h
  obtain ⟨N₂,hl⟩ := localFicha h
  have hC := h.signos.2.2.2.2.1
  obtain ⟨T,hT⟩ := exists_nat_gt (2*C)
  refine ⟨2*C,A,c,fun n => E * (1 + (n:ℝ)^(2/3:ℝ)),N+N₁+N₂+T,by positivity,hA,hc,
    dosTercios E h.signos.2.2.2.2.2,?_⟩
  intro n hn hp
  refine ⟨?_,fun π _ _ => ?_⟩
  · rw [promedio]
    exact hm n (by omega) hp
  have hL := hl n (by omega) hp
  obtain ⟨h1,ht,-,hg,hb⟩ := adapta le_rfl hL π
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hs : C/(n:ℝ)^(J+1) ≤ 1/2 := by
    have hTn : (T:ℝ) ≤ n := by exact_mod_cast (show T ≤ n by omega)
    have hj := le_self_pow₀ hn1 (show J+1 ≠ 0 by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hT,hTn,hj]
  refine ⟨h1,ht,?_,relajaPrefijos hg (div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)),hb⟩
  intro t htT a ha
  have hx := filaFicha h (by omega) hp ht π htT ha
  have hpos : 0 < ReinasExistencia.fila (recorrido (para (procesoFisico Λlazos m J n) b ρ) π) t a := by
    linarith only [(abs_le.mp hx).1,hs]
  refine ⟨hpos,(logRelativo hpos ((abs_nonneg _).trans hx) hs hx).trans_eq ?_⟩
  rw [mul_div_assoc]

theorem hayVia (J : ℕ) : ∃ (b ρ : ℝ) (m : ℕ), 3 ≤ J → ViaFina J m b ρ := by
  by_cases hJ : 3 ≤ J
  · obtain ⟨b,ρ,m,M,ι,γ,α,U,C,E,N,h⟩ := hayFicha J hJ
    exact ⟨b,ρ,m,fun _ => viaFicha hJ h⟩
  · exact ⟨0,0,0,fun h => absurd h hJ⟩

/-- Las trayectorias del motor físico, a todo orden y sin hipótesis. -/
theorem trayectorias : ReinasPuente.Trayectorias := by
  choose a ρ m h using hayVia
  refine ⟨a,ρ,m,fun K hK => ?_⟩
  obtain ⟨C,A,c,e,N,hC,hA,hc,he,hN⟩ := h (K+2) (by omega)
  refine ⟨K+2,C,A,c,e,N,by omega,hC,hA,hc,he,fun n hn hp => ?_⟩
  obtain ⟨h1,h2⟩ := hN n hn hp
  refine ⟨h1,fun i hi hi' => ?_⟩
  obtain ⟨u1,u2,u3,u4,u5⟩ := h2 i hi hi'
  have baja {k : ℕ} (hk : k ≤ K+2+1) : C/(n:ℝ)^(K+2+1) ≤ C/(n:ℝ)^k :=
    div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hp) hk)
  exact ⟨u1,u2,fun t ht j hj => ⟨(u3 t ht j hj).1,(u3 t ht j hj).2.trans (baja (by omega))⟩,
    relajaPrefijos u4 (baja (by omega)),u5⟩

/-- El cociente entre Q y el predictor físico, a todo orden, con las filas normalizadas. -/
theorem transferencia :
    ReinasExistencia.Transferencia (ReinasAnaliticas.residuoLog ReinasExistencia.Q
      ReinasFila.Fisico.predictorFis) ReinasPuente.filaN := ReinasTramo.transferenciaK trayectorias

/-- La expansión a todo orden. Sólo quedan como hipótesis las dos entradas de malla. -/
theorem expansion (hem : Mallas (estacionarios Efis Lfis bfis)) (hd : MallasDiagramas) :
    ReinasPuente.TodosK := ReinasTramo.expansionK trayectorias hem hd

end
end ReinasOrdenK
#print axioms ReinasOrdenK.trayectorias
#print axioms ReinasOrdenK.transferencia
#print axioms ReinasOrdenK.expansion
