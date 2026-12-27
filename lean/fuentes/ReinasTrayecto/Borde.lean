import ReinasTrayecto.Arbol
import ReinasTrayecto.BordeMeta
import ReinasTrayecto.Espectro
import ReinasTrayecto.Corte
import ReinasTrayecto.Factor
import ReinasTrayecto.Momentos
import ReinasTrayecto.Traza
import ReinasTrayecto.Rayleigh
import ReinasTrayecto.Coerciva
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem determinanteDesde (hm : LeyMomentos) (ht : LeyTrazaFisica)
    (hray : LeyRayleigh) (hp : LeyProyectada) : LeyDet := by
  intro r s n a p g x D γ hn hr hd hγ hb he hz hs
  have hpos : 0 < min γ 1 := by positivity
  have hlow (k : Fin r) : min γ 1 ≤ x k := by
    obtain ⟨U,_,hU,hx⟩ := hs
    have hh := hp hγ hb hz (fun i => U i k)
    rw [hU k,mul_one,←hray a p g (fun i => U i k)] at hh
    apply hh.trans
    apply le_of_eq
    calc
      _ = ∑ i, x k * (U i k)^2 := by
        refine sum_congr rfl fun i _ => ?_
        change (∑ j, corregida a p g i j * U j k) * U i k = _
        rw [hx]; ring
      _ = x k := by rw [←mul_sum,hU k,mul_one]
  obtain ⟨h1,h2⟩ := hm hs
  obtain ⟨h1',h2'⟩ := ht hn hr hd hb he hz
  exact ⟨prod_pos fun i _ => hpos.trans_le (hlow i),
    logEspectro hpos (min_le_right _ _) hlow (h1.trans h1') (h2.le.trans h2')⟩

theorem dos : LeyDos := by
  intro r s n a p D hn hr hd he hp hu
  have hh : (∑ i, p i * ((a i).card:ℝ)) = (r:ℝ) := by
    have h := parMargen (a:=a) (I:=univ) (J:=univ) (fun _ _ => subset_univ _) p (fun _ => 1)
    have h1 (j) : margen a univ p j = 1 := he j (mem_univ _)
    simpa [lectura,h1] using h
  unfold casillasDos
  refine ⟨sum_nonneg (fun i _ => ite_nonneg (sq_nonneg _) le_rfl),?_⟩
  have hd' : 0 ≤ 2*D/(n:ℝ) := by positivity
  calc
    _ ≤ ∑ i, (2*D/(n:ℝ)/4)*(p i*((a i).card:ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      split
      next h4 =>
        have h' := mul_le_mul_of_nonneg_right (hu i h4) (hp i)
        rw [h4]; norm_num; nlinarith only [h']
      next =>
        have := hp i
        positivity
    _ = (2*D/(n:ℝ)/4)*r := by rw [←mul_sum,hh]
    _ ≤ (2*D/(n:ℝ)/4)*(6*n) := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by positivity)
    _ = 3*D := by field_simp; ring

theorem noNulo {n t : ℕ} (π : OrdenFila n) (h : t < n) (z : Posicion n) :
    (∑ i, (polar n (vivas π t z) i)^2) ≠ 0 := by
  obtain ⟨j,hj⟩ := enum_ex (activa π h z)
  refine ne_of_gt (sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,?_⟩)
  rw [polar,hj,if_pos (π ⟨t,h⟩).isLt]
  norm_num

theorem extremoDesde (det : LeyDet) : LeyExtremo := by
  intro n t J π z q C b c γ U y hC hb hc hγ hγ1 hN ht hz hm hp hform
  let L := vivas π t z
  let p := etiquetaReal n L q
  let D := C/b
  let g := pleno c γ
  have hD : 0 < D := div_pos hC hb
  have hg : 0 < g := by unfold g pleno; positivity
  have hd : 0 ≤ D/(n:ℝ) := by positivity
  have hr := seis π t z
  have h := puente (Nat.zero_lt_of_lt ht) hC hb hγ hγ1 (padreReal ht.le hz hm hp)
  have hB := bandaPadre hd hc hγ h
  obtain ⟨u,_,_,he,hband,hy,_⟩ := pesos hr hD hg hN hB h.eq (semillaCerca hd hN.2.1 h)
  let w := cambia (inc n L) (semilla (inc n L) p) u
  obtain ⟨v,hv⟩ := h.estacionaria
  have hw (i) : w i = Real.exp (lectura (inc n L) (v+u) i) := by
    rw [sumaCampos,Real.exp_add,←hv]; rfl
  obtain ⟨x,B,hx,hU,ey⟩ := hform w (v+u) hw he
  have hband' : Banda (inc n L) univ univ w (polar n L) (2*D/(n:ℝ)) (g/2) := by
    rw [mul_div_assoc]; exact hband
  obtain ⟨hpos,hlog⟩ := det (Nat.zero_lt_of_lt ht) hr (by positivity) (by positivity)
    hband' he (noNulo π ht z) hx
  have hlim (i) (h4 : (inc n L i).card = 4) : w i ≤ 2*D/(n:ℝ) := by
    rw [mul_div_assoc]
    exact (hy i).2.trans (mul_le_mul_of_nonneg_left (h.dif i h4) (by norm_num))
  obtain ⟨hl,hs⟩ := dos (Nat.zero_lt_of_lt ht) hr hD.le he
    (fun i => hband'.pos i (mem_univ _)) hlim
  have hu : |∑ i, B i| ≤ J*U := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s:=univ) (fun i _ => hU i))
  rw [ey,Real.log_div hpos.ne' (by norm_num)]
  change |baseTorres _ - (Real.log (∏ i, x i) - Real.log 2) / 2 -
      3/2*casillasDos (inc n L) w + (∑ i, B i) - baseTorres _ - Real.log 2 / 2| ≤ recargo J D g U
  unfold recargo
  rw [abs_le] at hlog hu ⊢
  constructor <;> linarith only [hl,hs,hlog.1,hlog.2,hu.1,hu.2]

theorem trayectoriaDesde (extremo : LeyExtremo) : LeyTrayectoria := by
  intro C b c γ U J hC hb hb1 hc hγ hγ1
  obtain ⟨M,hM⟩ := corte hb hb1
  obtain ⟨N,hN⟩ := arbol hC hb hc hγ hγ1
  have hg : 0 < pleno c γ := by unfold pleno; positivity
  obtain ⟨K,hK⟩ := umbral (div_pos hC hb) hg
  let P := recargo J (C/b) (pleno c γ) U
  refine ⟨K+N+M,1/b+2*P,?_⟩
  intro n hn hn' D π q hT hr hf
  obtain ⟨_,ht,hm⟩ := hM n (by omega) hn'
  rw [←hT] at ht hm
  have hu := hK n (by omega)
  apply hN n (by omega) hn' hm hr
  intro a ha
  have ha' := mem_filter.mp ha
  have hs := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha'.1).1)
  have hz := ha'.2.1
  have hz' := vuelveLegal (a:=a) (π:=π) hz (Nat.zero_le a.1)
  obtain ⟨q0,h0,e0⟩ := hf.1 _ hz'
  obtain ⟨q1,h1,e1⟩ := hf.2 a ha
  have hh := extremo hC hb hc hγ hγ1 hu (hs.trans_lt ht) hz (hm _ hs) h1 e1
  have h0' := extremo hC hb hc hγ hγ1 hu hn' hz' (hm 0 (Nat.zero_le _)) h0 e0
  have hb' := torreAcotada hb hn' (Nat.sub_le n a.1) (hm _ hs)
  simp only [Nat.sub_zero] at h0'
  unfold P
  rw [abs_le] at hh h0' hb' ⊢
  constructor <;> linarith only [hh.1,hh.2,h0'.1,h0'.2,hb'.1,hb'.2]

theorem determinante : LeyDet := determinanteDesde momentos trazaFisica rayleigh proyectada

theorem extremo : LeyExtremo := extremoDesde determinante

theorem trayectoria : LeyTrayectoria := trayectoriaDesde extremo

end
end ReinasTrayecto
