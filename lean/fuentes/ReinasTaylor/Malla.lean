import ReinasTaylor.EnunciadosMalla
import ReinasTaylor.Recinto
import ReinasTaylor.Salto
import ReinasTaylor.Centro
import ReinasTaylor.Mueve
import ReinasTaylor.Fisica
import ReinasExistencia.Compatibilidad

namespace ReinasTaylor
open ReinasExistencia ReinasAnaliticas Finset

theorem mueve : LeyMueve := mueveCon centro
theorem recinto : LeyRecinto := recintoCon mueve salto

theorem fijaCon (hd : LeyDatosRed) : LeyFija := by
  intro g p M F w hf hw hp
  obtain ⟨hab,hl,hr,datos⟩ := hd g
  constructor
  · intro s n
    unfold Malla.coef
    rw [hl n,hr n]
  intro n hn
  obtain ⟨hi,ht,z1,z2,z3,z4⟩ := datos n hn
  have h0 : g.iz ≤ g.inicio n := by
    rw [hi]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : g.inicio n - g.iz ≤ 1/(n:ℝ) := by
    rw [hi,add_sub_cancel_left]
    exact div_le_div_of_nonneg_right z2 (by positivity)
  have h2 : g.de ≤ g.inicio n + (g.cuenta n:ℝ)/n := by
    rw [ht]
    exact le_add_of_nonneg_right (by positivity)
  have h3 : g.inicio n + (g.cuenta n:ℝ)/n - g.de ≤ 1/(n:ℝ) := by
    rw [ht,add_sub_cancel_left]
    exact div_le_div_of_nonneg_right z4 (by positivity)
  have hc := recinto hf hw hp hn hab (g.inicio n) h0 h1 h2 h3
  have eq : sumaMalla (g.coef F w) p n =
      evalExt F p n w g.de (g.inicio n + (g.cuenta n:ℝ)/n) -
        evalExt F p n w g.iz (g.inicio n) := by
    rw [ht,hi,reagrupar p n F w g.de (g.z' n) hn,reagrupar p n F w g.iz (g.z n) hn]
    simp only [sumaMalla,Malla.coef,sub_div,sum_sub_distrib]
  rw [eq]
  exact hc

theorem corteFijo (hd : LeyDatosRed) (g : Malla) {f : ℝ → ℝ}
    {p : ℕ} {M : ℝ} (hp : 1 ≤ p) (hf : Uniforme p g.iz g.de M f) :
    ∃ A, (∀ s, Periodo (A s) g.D.toNat) ∧ Corte (g.suma f) A p := by
  obtain ⟨F,_,rfl,ha,_⟩ := hf
  obtain ⟨w,hw⟩ := pesosEuler p
  obtain ⟨per,h⟩ := fijaCon hd g ha hw hp
  have hb := (hd g).1
  have hno : 0 ≤ g.de-g.iz+2 := by linarith
  have hc : 0 ≤ carga p w := sum_nonneg (fun _ _ => abs_nonneg _)
  have hM := ha.1.noNeg
  exact ⟨_,per,fun i _ => ⟨_,Int.pos_iff_toNat_pos.mp g.positivo,per i⟩,
    (g.de-g.iz+2)*carga p w*M,0,by positivity,fun n _ hn => h n hn⟩

theorem piezaCon (hd : LeyDatosRed) : LeyPieza := by
  intro g f hf
  have cortes (p : ℕ) : ∃ A, (∀ s, Periodo (A s) g.D.toNat) ∧ Corte (g.suma f) A p := by
    obtain ⟨M,hM⟩ := hf (p+1)
    obtain ⟨A,per,h⟩ := corteFijo hd g (Nat.succ_pos p) hM
    exact ⟨A,per,truncacionCorte h (Nat.le_succ p)⟩
  choose B hB using cortes
  have hm : Mallas (fun _ => g.suma f) := fun _ _ p => ⟨B p,(hB p).2⟩
  obtain ⟨A,hA⟩ := compatible _ hm
  refine ⟨A 1,?_,hA 1 le_rfl⟩
  intro s
  rw [unicidadCorte (hA 1 le_rfl s) (hB s).2 s le_rfl le_rfl]
  exact (hB s).1 s

theorem perfilCon (hd : LeyDatosRed) : LeyPerfil := by
  intro g P L h
  constructor
  · apply piezaCon hd
    intro p
    obtain ⟨B,S,h'⟩ := h p
    exact ⟨_,(fisica h').1⟩
  · intro activo e
    apply piezaCon hd
    intro p
    obtain ⟨B,S,h'⟩ := h p
    exact ⟨_,(fisica h').2 activo e⟩

end ReinasTaylor
