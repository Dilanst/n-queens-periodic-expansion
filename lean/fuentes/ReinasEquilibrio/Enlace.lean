import ReinasEquilibrio.FinalMeta
import ReinasEquilibrio.Total
import ReinasEquilibrio.Ejes
import ReinasEquilibrio.Oblicuas
import ReinasEquilibrio.Interior
import ReinasEquilibrio.Geometria
import ReinasEquilibrio.Minimo
import ReinasEquilibrio.SimetricoMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

open Filter ReinasOperador ReinasL2 ReinasAnaliticas ReinasExistencia

theorem subirSaltos {m : ℕ} {v : Fin m → ℝ} {C B : ℝ}
    (h : Saltos v (C/n)) (hb : C ≤ B) : Saltos v (B/n) :=
  fun i j e => (h i j e).trans (div_le_div_of_nonneg_right hb (by positivity))

theorem saltos : LeySaltos := by
  obtain ⟨C,hc,he⟩ := ejes
  obtain ⟨B,hb,ho⟩ := oblicuas C hc
  refine ⟨max C B, hc.trans (le_max_left _ _), ?_⟩
  intro n hn x hx
  have ht := total hn hx
  obtain ⟨hr,hc'⟩ := he hn hx ht
  obtain ⟨hd,ha⟩ := ho hn hx ht hr
  exact ⟨subirSaltos hr (le_max_left _ _),subirSaltos hc' (le_max_left _ _),
    subirSaltos hd (le_max_right _ _),subirSaltos ha (le_max_right _ _)⟩

theorem equilibrio : ∀ n : ℕ, 128 ≤ n → ∃ x : Tabla n, Exacta x := by
  intro n hn
  obtain ⟨x,h⟩ := minimo n hn
  exact ⟨x,interior hueco hn h⟩

theorem nodos : ∃ U B, AproximantesNodos U B := paso minimo (interior hueco) saltos

theorem existePerfil : LeyPerfil := criterioNodos.mpr nodos

theorem eligeSimetrico (hm : LeySimetrico) : LeyDiscretos := by
  obtain ⟨C,hc,hs⟩ := saltos
  have ht : ∀ n, ∃ x : Tabla n, 128 ≤ n → Minimo x ∧ x.r = x.c := by
    intro n
    by_cases h : 128 ≤ n
    · obtain ⟨x,hx⟩ := hm n h
      exact ⟨x,fun _ => hx⟩
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩, fun g => (h g).elim⟩
  choose X hX using ht
  refine ⟨X,limiteNodos C, by unfold limiteNodos; positivity, ?_⟩
  intro n hn
  obtain ⟨hx,hq⟩ := hX n hn
  have he := interior hueco hn hx
  obtain ⟨hr,ht',hd,ha⟩ := hs hn he
  exact ⟨he,hq,nodosExactos (by omega) hc he hr ht' hd ha⟩

theorem conservaCalibre (hd : LeyDiscretos) : LeyFamilia := by
  obtain ⟨X,B,_,hx⟩ := hd
  have ha : AproximantesNodos (fun n => tablaPerfil (X n)) B := by
    refine ⟨(eventually_ge_atTop 128).mono (fun n hn => (hx n hn).2.2.1),?_⟩
    intro ε he
    exact (eventually_ge_atTop 128).mono (fun n hn => monoMargenes (hx n hn).2.2.2 he.le)
  obtain ⟨U,hu,hi⟩ := interpolar ha
  obtain ⟨l,P,hl,ht,hc,eq,hp⟩ := limiteFisico hu
  haveI : l.NeBot := hl
  have hi' := hi.filter_mono ht
  refine ⟨X,B,ha,hx,U,l,P,hl,ht,hi',eq,hc,hp,?_⟩
  have hdiff : ∀ t ∈ Set.Icc (0:ℝ) 1, (P.fila - P.columna) t = 0 := by
    apply determinaRed redRC ((contDeControl hc.1).sub (contDeControl hc.2.1)) ht
    intro ε he
    filter_upwards [hi',eq (ε/2) (by positivity), (eventually_ge_atTop 128).filter_mono ht] with n hn hv hm
    intro i
    have hr := (hx n hm).2.1
    have hu : (U n).fila (medio i) = (U n).columna (medio i) := by
      rw [hn.1 i,hn.2.1 i]
      simp only [tablaPerfil,hr]
    have hb := marCentro i
    have hf := hv.1 _ hb
    have hg := hv.2.1 _ hb
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hf).1,(abs_le.mp hf).2,
      (abs_le.mp hg).1,(abs_le.mp hg).2,hu]
  exact fun t h => sub_eq_zero.mp (hdiff t h)

theorem conEnergia (h : LeyFamilia) : LeyEnergiaReal := by
  obtain ⟨_,_,_,_,_,_,P,_,_,_,_,_,hp,hc⟩ := h
  exact ⟨P,hp,hc,datosFisicos hp,margenesSegundo hp⟩

theorem pasoAlCierre (h : LeyEnergiaReal) : LeyCierreSinPerfil := by
  obtain ⟨F,hf,heq,⟨δ,hd,hs,he⟩,_⟩ := h
  refine ⟨F,hf,δ,hd,hs,he,heq,?_⟩
  intro D P det M₂ B T J L b hw hr h hJ hL hb hg
  exact ReinasOperador.cierre F D P det principalExacto coefStirling (logPredictor P det J L b)
    (estacionarios J L b) B T hf hw hr stirlingPi
    (fun k _ => origen (P:=P) (arranque h) hJ hL hb k) hg
end
end ReinasEquilibrio
