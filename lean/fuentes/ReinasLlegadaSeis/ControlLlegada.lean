import ReinasLlegadaSeis.LlegadaR6Meta
import ReinasLlegadaSeis.TrasladoCara

/-!
# Controles positivos del diseño

* `fondoEstado`: en el catálogo extendido el fondo axial existe en todo estado alcanzable, y quedan
  s − |Y| + |T| filas. Es la condición que falla en `Cara.atomos` (`sinFondo`).
* `datosHoja`: la hoja biestocástica es un `DatosRama` en sus propias líneas. Sus datos locales (simetría,
  campo, soporte y ciclos) los da ya `ReinasC2Absorcion.datosFila` (bloque Q1).
* `hojaDeRama`: la ley de pesos da `Recorte.Primitivas` de la hoja en toda ventana menor.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasMascara (cuatro cardCuatro)
open ReinasTrayecto (memAtomo atomos)
open ReinasC2Fisica
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasMetas.Exterior (viva Margen Borde)
open ReinasComponentes.Llegada (centrada)
open ReinasDiscos.Ancla (Clase)
open ReinasC2Pesos.Torres (camino base lineas)
open ReinasOperador (gradoAux)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

section Fondo
variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
  {D : Finset ℕ} {T : Finset (Fin n)}

theorem fondoCara (hR : Function.Injective R) (hG : Function.Injective G) :
    FondoAxial (catalogoCara R G) (Cara.lineas R G) (ejesF n (Cara.lineas R G))
      (ejesC n (Cara.lineas R G)) s := by
  have hf : ejesF n (Cara.lineas R G) = univ.image (fun i => (R i).val) := by
    ext k
    rw [enFilas,Cara.ejes,mem_image]
    constructor
    · rintro ⟨⟨i,h⟩|⟨j,h⟩|h,hk⟩
      · exact ⟨i,mem_univ _,h⟩
      · omega
      · have := (mem_Ico.mp h).1
        omega
    · rintro ⟨i,_,rfl⟩
      exact ⟨.inl ⟨i,rfl⟩,(R i).isLt⟩
  have hc : ejesC n (Cara.lineas R G) = univ.image (fun j => n+(G j).val) := by
    ext k
    rw [enColumnas,Cara.ejes,mem_image]
    constructor
    · rintro ⟨⟨i,h⟩|⟨j,h⟩|h,hk,hk'⟩
      · have := (R i).isLt
        omega
      · exact ⟨j,mem_univ _,h⟩
      · have := (mem_Ico.mp h).1
        omega
    · rintro ⟨j,_,rfl⟩
      exact ⟨.inr (.inl ⟨j,rfl⟩),by omega,by omega⟩
  refine ⟨fun _ h => (enFilas.mp h).1,fun _ h => (enColumnas.mp h).1,separacion _ _,?_,?_,
    fun a ha b hb => enCatalogo.mpr (.inr ⟨a,ha,b,hb,rfl⟩),?_,fun _ he => ejesCatalogo (mem_filter.mp he).1⟩
  · rw [hf,card_image_of_injective _ (fun i j h => hR (Fin.ext h)),card_univ,Fintype.card_fin]
  · rw [hc,card_image_of_injective _ (fun i j h => hG (Fin.ext (Nat.add_left_cancel h))),card_univ,
      Fintype.card_fin]
  · intro v hv hvf hvc
    rcases (Cara.ejes v).mp hv with ⟨i,rfl⟩|⟨j,rfl⟩|h
    · exact (hvf (enFilas.mpr ⟨hv,(R i).isLt⟩)).elim
    · exact (hvc (enColumnas.mpr ⟨hv,by omega,by omega⟩)).elim
    · have h' := mem_Ico.mp h
      exact enCatalogo.mpr (.inl (memAtomo.mpr ⟨singleton_subset_iff.mpr hv,.inr ⟨v,h'.1,h'.2,rfl⟩⟩))

/-- El fondo axial se conserva en todos los estados del árbol, con filas y columnas físicas, y en cada uno
quedan s − |Y| + |T| filas. -/
theorem fondoEstado (hR : Function.Injective R) (hG : Function.Injective G)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T) :
    FondoAxial (catalogoCara R G) D (ejesF n D) (ejesC n D) (talla n D) ∧ talla n D + Y.card = s + T.card := by
  suffices H : ∃ m, FondoAxial (catalogoCara R G) D (ejesF n D) (ejesC n D) m ∧
      m + (Y.image R).card = s + T.card by
    obtain ⟨m,H,hm⟩ := H
    rw [card_image_of_injective _ hR,← H.nr] at hm
    exact ⟨by rwa [← H.nr] at H,hm⟩
  induction h with
  | inicio => exact ⟨s,fondoCara hR hG,rfl⟩
  | @hijo D T j e h hj he _ ih =>
    obtain ⟨m,ih,hm⟩ := ih
    have hc := conservaFilas (Cara.tipos R G A Y) h
    have hj' : j.val ∈ ejesF n D := enFilas.mpr ⟨(hc.2.2 j (hc.2.1 hj)).mp hj,j.isLt⟩
    have he' : e ∈ ramaFila (catalogoCara R G) D j.val := by
      obtain ⟨h1,h2⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨incluye (mem_filter.mp h1).1,(mem_filter.mp h1).2⟩,h2⟩
    have hh := fondoHija ih hj' he'
    rw [ReinasFirmada.filasHija,ReinasFirmada.columnasHija] at hh
    refine ⟨m-1,hh,?_⟩
    have h1 : 0 < m := by rw [← ih.nr]; exact card_pos.mpr ⟨_,hj'⟩
    have h2 : 0 < T.card := card_pos.mpr ⟨_,hj⟩
    rw [card_erase_of_mem hj]
    omega

end Fondo

section Hoja
variable {s : ℕ} {D : Fin s → Fin s → ℝ} {C ρ b K r : ℝ} {J p : ℕ}

theorem filasHoja (s : ℕ) : ejesF s (lineas s) = ReinasC2Pesos.Torres.filas s := by
  ext k
  rw [enFilas,lineas,ReinasSaldo.Torres.ejes,ReinasC2Pesos.Torres.filas,mem_image]
  constructor
  · rintro ⟨⟨i,h⟩|⟨j,h⟩,hk⟩
    · exact ⟨i,mem_univ _,by omega⟩
    · omega
  · rintro ⟨i,_,rfl⟩
    exact ⟨.inl ⟨i,rfl⟩,i.isLt⟩

theorem columnasHoja (s : ℕ) : ejesC s (lineas s) = ReinasC2Pesos.Torres.cols s := by
  ext k
  rw [enColumnas,lineas,ReinasSaldo.Torres.ejes,ReinasC2Pesos.Torres.cols,mem_image]
  constructor
  · rintro ⟨⟨i,h⟩|⟨j,h⟩,hk,hk'⟩
    · omega
    · exact ⟨j,mem_univ _,by omega⟩
  · rintro ⟨j,_,rfl⟩
    exact ⟨.inr ⟨j,rfl⟩,by omega,by omega⟩

/-- El catálogo de las líneas de la hoja es su cuadrado de torres. -/
theorem catalogoHoja (s : ℕ) : catalogo s (lineas s) = base s := by
  have hl {k : ℕ} (h : k ∈ lineas s) : k < 2*s := by
    rcases (ReinasSaldo.Torres.ejes s s k).mp h with ⟨i,h⟩|⟨j,h⟩ <;> omega
  ext e
  rw [enCatalogo,show ReinasCorrespondencia.filas s (lineas s) = _ from filasHoja s,
    show columnas s (lineas s) = _ from columnasHoja s,base,ReinasSaldo.Torres.atomos,mem_image]
  constructor
  · rintro (h|⟨a,ha,c,hc,rfl⟩)
    · obtain ⟨hs,⟨i,j,rfl⟩|⟨k,hk,_,rfl⟩⟩ := memAtomo.mp h
      · have h1 : 2*s + (s+i.val-j.val) ∈ cuatro i j ∨ ∃ k ∈ cuatro i j, 2*s ≤ k := by
          right
          by_contra! hno
          have h4 := cardCuatro i j
          have hsub : cuatro i j ⊆ {i.val,s+j.val} := by
            intro k hk
            have h' := hno k hk
            simp only [cuatro,mem_insert,mem_singleton] at hk ⊢
            omega
          have := card_le_card hsub
          have := card_le_two (a:=i.val) (b:=s+j.val)
          omega
        rcases h1 with h1|⟨k,hk,hk'⟩
        · have := hl (hs h1)
          omega
        · have := hl (hs hk)
          omega
      · have := hl (hs (mem_singleton_self k))
        omega
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact ⟨(i,j),mem_univ _,rfl⟩
  · rintro ⟨⟨i,j⟩,_,rfl⟩
    exact .inr ⟨i.val,mem_image_of_mem _ (mem_univ i),s+j.val,mem_image_of_mem _ (mem_univ j),rfl⟩

theorem vivaHoja (D : Fin s → Fin s → ℝ) : viva (lineas s) (camino D) = camino D := by
  funext e z
  unfold viva
  split
  · rfl
  next h =>
    have hne : ¬ ∃ x : Fin s × Fin s, ReinasSaldo.Torres.par s x = e := by
      rintro ⟨x,rfl⟩
      apply h
      intro k hk
      simp only [ReinasSaldo.Torres.par,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact (ReinasSaldo.Torres.ejes s s _).mpr (.inl ⟨x.1,rfl⟩)
      · exact (ReinasSaldo.Torres.ejes s s _).mpr (.inr ⟨x.2,rfl⟩)
    rw [ReinasC2Pesos.Torres.camino,Function.extend_apply' _ _ _ hne]

/-- La hoja equilibrada como dato de rama, sin calibre. -/
theorem datosHoja (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hK : 2 ≤ K) (hb : b ≤ 1) (hor : ordenInsercion J s ≤ s) (e : ReinasRefina.Escala C K r p) :
    ∃ Y : DatosRama s s J p b C K r (lineas s) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) (camino D),
      Y.x = camino D := by
  have hs := h.tam
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hC := zero_le_one.trans h.uno
  have H : FondoAxial (catalogo s (lineas s)) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) s := by
    rw [catalogoHoja,filasHoja,columnasHoja]
    exact ReinasC2Pesos.Torres.fondo s
  have hcard : ((lineas s).card:ℝ) ≤ K*s := by
    have h1 : (lineas s).card ≤ s+s := by
      refine (card_union_le _ _).trans (add_le_add ?_ ?_) <;>
      exact card_image_le.trans (by simp)
    have h2 : ((lineas s).card:ℝ) ≤ 2*s := by exact_mod_cast (by omega : (lineas s).card ≤ 2*s)
    nlinarith
  have hmarg (z : ℂ) : Margen (catalogo s (lineas s)) (lineas s) (camino D) z := by
    intro k hk
    have hsum (Q : Fin s × Fin s → Prop) [DecidablePred Q]
        (hQ : ∀ x, k ∈ ReinasSaldo.Torres.par s x ↔ Q x) :
        ∑ a ∈ ramaFila (catalogo s (lineas s)) (lineas s) k, camino D a z =
          ∑ x ∈ univ.filter Q, ((s:ℂ)⁻¹ + (centrada D x : ℂ)*z) := by
      have hset : ramaFila (catalogo s (lineas s)) (lineas s) k =
          (univ.filter Q).image (ReinasSaldo.Torres.par s) := by
        ext a
        rw [ramaFila,mem_filter,fibrasFila,mem_filter,catalogoHoja,base,ReinasSaldo.Torres.atomos,mem_image,
          mem_image]
        constructor
        · rintro ⟨⟨⟨x,_,rfl⟩,_⟩,hk'⟩
          exact ⟨x,mem_filter.mpr ⟨mem_univ _,(hQ x).mp hk'⟩,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          refine ⟨⟨⟨x,mem_univ _,rfl⟩,?_⟩,(hQ x).mpr (mem_filter.mp hx).2⟩
          intro i hi
          simp only [ReinasSaldo.Torres.par,mem_insert,mem_singleton] at hi
          rcases hi with rfl|rfl
          · exact (ReinasSaldo.Torres.ejes s s _).mpr (.inl ⟨x.1,rfl⟩)
          · exact (ReinasSaldo.Torres.ejes s s _).mpr (.inr ⟨x.2,rfl⟩)
      rw [hset,sum_image (ReinasSaldo.Torres.inyectiva (le_refl s)).injOn]
      exact sum_congr rfl fun x _ => congrFun (ReinasC2Pesos.Torres.valor D x) z
    have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hsr : (s:ℝ) ≠ 0 := hs'.ne'
    rcases (ReinasSaldo.Torres.ejes s s k).mp hk with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [hsum (fun x => x.1 = i) (fun x => by
        simp only [ReinasSaldo.Torres.par,mem_insert,mem_singleton,Fin.ext_iff]; omega)]
      have hr : univ.filter (fun x : Fin s × Fin s => x.1 = i) = univ.image (fun j => (i,j)) := by
        ext ⟨a,c⟩
        simp [eq_comm]
      rw [hr,sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2),sum_add_distrib,← sum_mul,
        ← Complex.ofReal_sum]
      have h0 : ∑ j, centrada D (i,j) = 0 := by
        simp [centrada,sum_sub_distrib,hf i,mul_inv_cancel₀ hsr]
      rw [h0]
      simp [mul_inv_cancel₀ hs0]
    · rw [hsum (fun x => x.2 = j) (fun x => by
        simp only [ReinasSaldo.Torres.par,mem_insert,mem_singleton,Fin.ext_iff]; omega)]
      have hr : univ.filter (fun x : Fin s × Fin s => x.2 = j) = univ.image (fun i => (i,j)) := by
        ext ⟨a,c⟩
        simp [eq_comm]
      rw [hr,sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).1),sum_add_distrib,← sum_mul,
        ← Complex.ofReal_sum]
      have h0 : ∑ i, centrada D (i,j) = 0 := by
        simp [centrada,sum_sub_distrib,hc j,mul_inv_cancel₀ hsr]
      rw [h0]
      simp [mul_inv_cancel₀ hs0]
  have hborde : Borde (catalogo s (lineas s)) (lineas s) (camino D) s (1/64) (20*C) := by
    have hpar {a : Finset ℕ} (ha : a ∈ fibrasFila (catalogo s (lineas s)) (lineas s)) :
        ∃ x : Fin s × Fin s, ReinasSaldo.Torres.par s x = a := by
      have h := (mem_filter.mp ha).1
      rw [catalogoHoja] at h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact ⟨x,rfl⟩
    have hcot (x : Fin s × Fin s) (z : ℂ) (hz : ‖z‖ = 1/64) :
        ‖camino D (ReinasSaldo.Torres.par s x) z - camino D (ReinasSaldo.Torres.par s x) 0‖ ≤ 20*C/s := by
      have he := h.entrada x.1 x.2
      have hinv : (s:ℝ)⁻¹ ≤ C/s := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right h.uno hs'.le
      have hle : D x.1 x.2 ≤ C/s := (le_div_iff₀ hs').mpr (by rw [mul_comm]; exact he.2)
      have habs : |centrada D x| ≤ C/s := by
        rw [centrada,abs_le]
        have := inv_nonneg.mpr hs'.le
        constructor <;> linarith [he.1]
      rw [ReinasC2Pesos.Torres.valor]
      simp only [mul_zero,add_zero,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,hz]
      have h0 : 0 ≤ C/s := by positivity
      calc |centrada D x| * (1/64) ≤ C/s*(1/64) := by gcongr
        _ ≤ 20*(C/s) := by linarith
        _ = 20*C/s := by ring
    refine ⟨by norm_num,by positivity,?_,?_,?_⟩
    · intro a ha
      obtain ⟨x,rfl⟩ := hpar ha
      rw [ReinasC2Pesos.Torres.valor]
      fun_prop
    · intro k hk z hz
      obtain ⟨x,hx⟩ := hpar hk
      rw [← hx]
      refine (hcot x z hz).trans (div_le_self (by positivity) (by exact_mod_cast hs))
    · intro a ha _ z hz
      obtain ⟨x,rfl⟩ := hpar ha
      exact hcot x z hz
  have ho : OrigenPlano (catalogo s (lineas s)) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) s
      (camino D) := by
    rw [catalogoHoja,filasHoja,columnasHoja]
    exact ReinasC2Pesos.Torres.origen D
  have hn : (s:ℝ) ≤ K*s := le_mul_of_one_le_left hs'.le (by linarith)
  exact ⟨{ x := camino D, v := fun _ _ => 0, hs := hs,
           hb := (mul_le_mul_of_nonneg_right hb hs'.le).trans_eq (one_mul _), hor := hor, hk := by linarith,
           hn := hn, ht := hcard, H := H, ho := ho, hv := fun _ _ => analyticAt_const,
           hcal := fun a _ z => by simp, hm := Eventually.of_forall hmarg, h := hborde, e := e,
           pequena := fun _ => by norm_num },rfl⟩

/-- La ley de pesos basta para la igualdad `hoja`, en cualquier ventana que quepa en la del motor. -/
theorem hojaDeRama (hw : LeyPesosRama) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hK : 2 ≤ K) (hor : ordenInsercion J s ≤ s)
    (e : ReinasRefina.Escala C K r p) {N G : ℕ} (hN : N ≤ ordenInsercion J s)
    (hG : G ≤ gradoAux (ordenInsercion J s) J) :
    ∃ Y : DatosRama s s J p 1 C K r (lineas s) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) (camino D),
      Y.x = camino D ∧ ReinasC2Restos.Recorte.Primitivas (ReinasRamas.Balance.motor Y) D r N G := by
  obtain ⟨Y,hY⟩ := datosHoja (b:=1) h hf hc hK le_rfl hor e
  refine ⟨Y,hY,(ReinasC2Pesos.viaHoja _ h.tam hf r N G).mp ?_⟩
  have hr := (ReinasC2Absorcion.ramaIff Y).mp (hw Y rfl rfl)
  have hi := (ReinasC2Pesos.Bajas.basta Y le_rfl).mp hr
  intro m a ha g hg
  have ha' : if m then a ≤ ordenInsercion J s else a < ordenInsercion J s := by
    cases m <;> simp only [Bool.false_eq_true,if_false,if_true] at ha ⊢ <;> omega
  have h1 := hi m a ha' g (hg.trans hG)
  rw [hY,vivaHoja,catalogoHoja] at h1
  have ht : ReinasC2Pesos.Comun.tabla (base s) (lineas s) (ejesF s (lineas s)) (camino D) r =
      ReinasC2Pesos.Comun.tabla (base s) (lineas s) (ReinasC2Pesos.Torres.filas s) (camino D) r := by
    rw [filasHoja]
  exact h1.trans (by rw [ht])

end Hoja

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.fondoEstado
#print axioms ReinasLlegadaSeis.hojaDeRama
