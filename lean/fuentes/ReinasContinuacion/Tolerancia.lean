import ReinasContinuacion.ParcelaMeta
import ReinasFila.Injerto

/-!
# Pieza 0. Tolerancia en la deriva del resto

Pruebas de las leyes de la parte 0 de ParcelaMeta. Son copias de las pruebas de `injerto`,
`casillasDesdeMedia`, `desdeActivos`, `sinMargenACasillas`, `mallas` y `particionFija`, con el
radio desplazado en ε.
-/

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-- El radio leído en la vista nunca es negativo. -/
theorem tol_radio (D : DatosTC n) (v : Vista n) : 0 ≤ radioVista D v := by
  unfold radioVista
  split_ifs with h
  · obtain ⟨hd,hm,hs⟩ := divide D h.choose v.1.1 v.1.2
    rw [hd]
    exact add_nonneg hm hs
  · exact le_rfl

/-- Una constante no cambia el salto. -/
theorem tol_cambio (f g : Vista n → ℝ) (ε : ℝ) (x y : Vista n) :
    cambio (fun v => f v + g v + ε) x y = cambio f x y + cambio g x y := by
  unfold cambio
  ring

/-- Los ejes firmados se suman con el desplazamiento ε. -/
theorem injertoTol : LeyInjertoTol := by
  intro n J p X D b ρ C c γ U A B ε F hd hb hr he hz hc h
  have card : Fintype.card (Seleccion D × Fin p) = 2 ^ (2 * D.p) * p := by
    rw [Fintype.card_prod,Fintype.card_fin,numeroSignos D]
  let e : Seleccion D × Fin p ≃ Fin (2 ^ (2 * D.p) * p) := Fintype.equivFinOfCardEq card
  let G := fun (i : Fin (2 ^ (2 * D.p) * p)) (v : Vista n) =>
    ejeFirmado D (e.symm i).1 v + F (e.symm i).2 v + ε
  refine ⟨G,?_,?_,?_,?_⟩
  · intro i
    have hR : (tablero X b ρ).raiz = ReinasLeyHC2.vista (1 : OrdenFila n) (0,id) := by
      simp [tablero,ReinasLeyHC2.vista]
    unfold G
    rw [(divide D 1 0 id).1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ (h.arranque _))) (abs_of_nonneg he).le)
    rw [hR]
    exact (encierra D 1 0 id).1 _
  · intro π t ht z hl hs
    obtain ⟨s,hs'⟩ := (encierra D π t z).2
    obtain ⟨i,hi⟩ := h.domina π t ht z hl hs
    refine ⟨e (s,i),?_⟩
    simp only [G,Equiv.symm_apply_apply,hs',(divide D π t z).1]
    exact (add_le_add (add_le_add le_rfl hi) le_rfl).trans (le_abs_self _)
  · intro i π t ht z hl hs ha r hk k ht'
    have hn : t < n := ht.trans_le (Nat.sub_le _ _)
    unfold G
    rw [tol_cambio]
    exact (abs_add_le _ _).trans (add_le_add
      (saltoMarginal D _ π hn z r k hk ht') (h.salto _ π t ht z hl hs ha r hk k ht'))
  intro i π t ht z hl hs ha
  have hp := (hz.interior π t ht.le z hl (by rw [hd]; linarith)).1
  obtain ⟨hd',_,hp'⟩ := divide D π t z
  have hu : marginal D π t z ≤ totalTC D π t z := hd'.symm ▸ le_add_of_nonneg_right hp'
  have hf : cambio (G i) (vista π (t,z)) =
      cambio (fun v => ejeFirmado D (e.symm i).1 v + F (e.symm i).2 v) (vista π (t,z)) := by
    funext y
    unfold G cambio
    ring
  rw [hf,filaSuma]
  have h1 := (cotaMarginal (X:=X) hb ht hp D hc (e.symm i).1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))
  have h2 := h.deriva (e.symm i).2 π t ht z hl hs ha
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-- Copia de `casillasDesdeMedia` con el radio desplazado. -/
theorem desdeCasillasTol : LeyDesdeCasillasTol := by
  intro n J ι X D b ρ C c γ U A B ε F hd hx hr hz hc
  refine ⟨hc.arranque,?_,?_,?_⟩
  · intro t ht x h
    obtain ⟨⟨π,a⟩,ha,_,he⟩ := h
    change vista π a = x at he
    change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
      (fun σ => tramoReal σ ((para X b ρ).F σ) t) at ha
    obtain ⟨hk,hl,hs,_⟩ := memTramo.mp (mem_sigma.mp ha).2
    rw [← he,leyRadioVista]
    exact hc.domina π a.1 (hk.trans ht) a.2 hl hs
  · intro i t ht x hl y hy _
    have hn : t < n := ht.trans_le (Nat.sub_le _ _)
    obtain ⟨he,hp,hs,k,hk,hf⟩ := arista hd hn x hl y hy
    have hg := hl
    rw [he,leyRadioVista] at hg
    have hq : y.1 ⟨t,hn⟩ ∈ (filasRuta y.1 t)ᶜ := by simp [filasRuta]
    have hh := hc.salto i y.1 t ht x.1.2 hp hs hg _ hq k hk
    rw [leyInserta,← hf,← he] at hh
    exact hh
  intro i t ht x ha hl
  obtain ⟨⟨π,a⟩,hy,hw,he⟩ := ha
  change vista π a = x at he
  subst x
  have reach : llegaHC (tablero X b ρ) t (vista π a) := ⟨⟨π,a⟩,hy,hw,rfl⟩
  change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
    (fun σ => tramoReal σ ((para X b ρ).F σ) t) at hy
  obtain ⟨hk,hp,hs,hg⟩ := padreActivo (b:=b) (ρ:=ρ) (t:=t) hd (mem_sigma.mp hy).2 hl
  let f := cambio (F i) (vista π a)
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hpos : (0 : ℝ) < (↑(n-t) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hmean := mediaCondicional hd hx hr hz ht π a hk hg reach f
  have hbound := hc.deriva i π t ht a.2 hp hs hg
  have heq : (t,a.2) = a := Prod.ext hk.symm rfl
  rw [heq] at hbound
  let L := tablero X b ρ
  change |∑ y ∈ fibraHC L t (vista π a), (L.peso y : ℝ) * f (L.leer y)| ≤ _
  rw [← leyMediaReal,abs_mul,abs_of_nonneg (NNReal.coe_nonneg _),leyRadioVista,hk]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [hmean,abs_div,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr (by rw [mul_comm (A * _ + ε)]; exact hbound)

/-- Copia de `desdeActivos`. La deriva usa `A·r + ε ≤ (A+1)(r+ε)`. -/
theorem desdeActivosTol : LeyDesdeActivosTol := by
  intro n ι D X b ρ A B ε α F L hn hr hA hB he hd hM hm hc
  refine ⟨fun i => (hc.arranque i).trans
      ((add_le_add_right (precioInicial hn hM) ε).trans hm),
    fun v hv hb => (leyDetecta hd v hv hb).trans (le_add_of_nonneg_right he),hc.domina,?_,?_⟩
  · intro i t ht y hy hnz
    let R := tablero X b ρ
    let v := R.leer (R.padre t y)
    have hy' : y ∈ fibraHC R t v := memFibra.mpr ⟨hy,rfl⟩
    rcases lt_or_ge (radioVista D v) ρ with h | h
    · exact hc.salto i t ht v h y hy' hnz
    change |(n:ℝ) * (F i (R.leer y) - F i v)| ≤ B
    have hl : R.leer y = v := leyDetenido hd t v h y hy'
    rw [hl,sub_self,mul_zero,abs_zero]
    exact hB
  intro i t ht x hx
  have h0 := tol_radio D x
  show _ ≤ _ * ((A + 1) * (radioVista D x + ε))
  rcases lt_or_ge (radioVista D x) ρ with h | h
  · refine (hc.deriva i t ht x hx h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    nlinarith [mul_nonneg hA he]
  rw [sum_eq_zero,abs_zero]
  · exact mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by linarith) (by linarith))
  intro y hy
  rw [leyDetenido hd t x h y hy,sub_self,mul_zero,mul_zero]

/-- Une `sinMargenACasillas`, `mallas` y `particionFija`. Como ε < α, la partición fija deja
sitio para el precio inicial. -/
theorem localesTol : LeyLocalesTol := by
  intro X b ρ J lam cara fuera σ hf hx
  obtain ⟨hb,_,hr,η,C,d₀,E,L,M,ι,γ,δ,U,N,_,_,_,_,_,_,_,_,_,ha,hf⟩ := hf
  obtain ⟨A,B,K,ε,P,N₀,hA,hB,hK,he,hc,hx⟩ := hx
  obtain ⟨Z,hZ⟩ := umbrales (K:=388) hr ha
  have hexp := Real.exp_pos (2 * (1/b + A + 1))
  let α := (ρ/4) / Real.exp (2 * (1/b + A + 1))
  have hα : α * Real.exp (2 * (1/b + A + 1)) ≤ ρ / 4 := (div_mul_cancel₀ _ hexp.ne').le
  have hεα : ε < α := (lt_div_iff₀ hexp).mpr hc
  have hαε : 0 < α - ε := sub_pos.mpr hεα
  let R := 6*(P:ℝ) + 128*(P:ℝ)^4 + 64
  obtain ⟨Z',hZ'⟩ := exists_nat_gt (R / (α - ε))
  refine ⟨1/b + A + 1,4 + B,α,2 ^ (2 * P) * K,N+N₀+Z+Z',by positivity,by positivity,
    he.trans_lt hεα,hα,by positivity,?_⟩
  intro n hn hp
  obtain ⟨D,hh⟩ := hf n (by omega) hp
  obtain ⟨_,hk⟩ := hZ n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  obtain ⟨D',L',p,F,hd,hu,hi,hk',hv,hc',hs⟩ := hx n (by omega) hp
  obtain ⟨G,hG⟩ := injertoTol hd hb hr he hz hc' hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hp
  have h1 : R / (α - ε) ≤ (n : ℝ) := hZ'.le.trans (Nat.cast_le.mpr (by omega))
  have h2 : R ≤ (α - ε) * n := by rw [mul_comm]; exact (div_le_iff₀ hαε).mp h1
  have h3 : (6*(D'.p:ℝ) + 128*(D'.p:ℝ)^4 + 64) / n + ε ≤ α := by
    have h4 : (6*(D'.p:ℝ) + 128*(D'.p:ℝ)^4 + 64) / n ≤ α - ε := by
      apply (div_le_iff₀ hn0).mpr
      refine le_trans ?_ h2
      have sz : (D'.p:ℝ) ≤ P := by exact_mod_cast hu
      dsimp only [R]
      gcongr
    linarith
  refine ⟨_,G,fun x => radioVista D' x + ε,?_,desdeActivosTol hp hr (by positivity)
    (by positivity) he hd hi h3 (desdeCasillasTol hd hv hr hz hG)⟩
  rw [Nat.cast_mul,Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*D'.p ≤ 2*P))
    hk' (by positivity) (by positivity)

/-- Sin tolerancia se recupera la forma anterior. -/
theorem restoTol : LeyRestoTol := by
  intro X b ρ hr h
  obtain ⟨A,B,K,P,N,hA,hB,hK,hx⟩ := h
  refine ⟨A,B,K,0,P,N,hA,hB,hK,le_rfl,by rw [zero_mul]; linarith,?_⟩
  intro n hn hp
  obtain ⟨D,L,p,F,hd,hu,hi,hk,hv,hc,hs⟩ := hx n hn hp
  refine ⟨D,L,p,F,hd,hu,hi,hk,hv,hc,⟨hs.arranque,hs.domina,hs.salto,?_⟩⟩
  intro i π t ht z hl hss ha
  rw [add_zero]
  exact hs.deriva i π t ht z hl hss ha

/-- Reindexar las coordenadas y aumentar la tolerancia conserva SinEjesTol. -/
theorem tolReindexa : LeyTolReindexa := by
  intro n ι κ D X b ρ A B ε ε' F e hε h
  refine ⟨fun i => h.arranque (e i),?_,fun i => h.salto (e i),?_⟩
  · intro π t ht z hl hs
    obtain ⟨i,hi⟩ := h.domina π t ht z hl hs
    refine ⟨e.symm i,?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hi
  intro i π t ht z hl hs ha
  refine (h.deriva (e i) π t ht z hl hs ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith

section Cierre
open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

/-- El criterio de cierre con el resto bajo tolerancia. -/
theorem cierreRestoTol : LeyCierreRestoTol := by
  intro X a ρ J lam cara fuera σ P det M₂ E L b 𝔠 c₂ α lado x F T T₀ hj hf hx hi h0 ho hr
  exact cierreHC hj hf (localesTol hf hx) hi (origenEnTableros h0 ho) hr

end Cierre

end
end ReinasFila
