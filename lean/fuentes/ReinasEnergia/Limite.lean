import ReinasEnergia.Compacto
import ReinasEnergia.Mapa
import ReinasEnergia.Distancia
import ReinasEnergia.Densa
import ReinasEnergia.Minimos

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter Topology
set_option maxHeartbeats 950000

theorem signoLimite {L : Filter ℕ} [L.NeBot] {v : ℕ → ℝ} {p : ℝ}
    (hv : ∀ᶠ n in L, 0 ≤ v n)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, |v n - p| ≤ ε) : 0 ≤ p := by
  by_contra! h
  obtain ⟨n,hn,he'⟩ := (hv.and (he (-p/2) (by linarith))).exists
  linarith [(abs_le.mp he').2]

theorem heredaMargenes {B : ℝ} {P : Perfil} {U : ℕ → Perfil} {L : Filter ℕ} [L.NeBot]
    (hu : Aproximantes U B) (hl : L ≤ atTop) (hc : ControlPerfil B P)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, CercaPerfil ε (U n) P) :
    PositivoDebil P ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, Margenes n P ε := by
  have hh := hu.1.filter_mono hl
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      exact signoLimite (v:=fun n => (U n).fila x) (hh.mono fun n h => h.2.1 x hx)
        fun ε hε => (he ε hε).mono fun n h => h.1 x hx
    · intro x hx
      exact signoLimite (v:=fun n => (U n).columna x) (hh.mono fun n h => h.2.2.1 x hx)
        fun ε hε => (he ε hε).mono fun n h => h.2.1 x hx
    · intro x hx
      exact signoLimite (v:=fun n => (U n).resta x) (hh.mono fun n h => h.2.2.2.1 x hx)
        fun ε hε => (he ε hε).mono fun n h => h.2.2.1 x hx
    · intro x hx
      exact signoLimite (v:=fun n => (U n).suma x) (hh.mono fun n h => h.2.2.2.2 x hx)
        fun ε hε => (he ε hε).mono fun n h => h.2.2.2 x hx
  · intro ε hε
    have hb := hc.1.1
    let η := ε/(4*B^3+2)
    have hη : 0 < η := by unfold η;positivity
    have id : (4*B^3+2)*η = ε := mul_div_cancel₀ _ (by positivity)
    filter_upwards [hh, (eventually_gt_atTop (0:ℕ)).filter_mono hl,
      he η hη, (hu.2 η hη).filter_mono hl] with n h hn hc' hm
    exact id ▸ cercaMargenes hn h.1 hc hη.le hc' hm

theorem identidadContinua {P : Perfil} {B : ℝ} {L : Filter ℕ} [L.NeBot]
    (hl : L ≤ atTop) (hc : ControlPerfil B P) (hs : PositivoDebil P)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, Margenes n P ε) : Fisico P := by
  obtain ⟨R,C,D,A,h⟩ := mapa hc
  obtain ⟨K,_,hk⟩ := mapaCota hc
  have mu := mallaGeneral hk R C D A h.fila h.columna h.resta h.suma
  have sera (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in L,
      Errores n P R C D A (K/n) ∧ K/n ≤ ε/2 ∧ Margenes n P (ε/2) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (K/(ε/2))
    filter_upwards [(eventually_gt_atTop (0:ℕ)).filter_mono hl,
      (eventually_ge_atTop N).filter_mono hl,hm (ε/2) (by positivity)] with n hn hn' mm
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨mu n hn,?_,mm⟩
    rw [div_le_iff₀ hnr,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp (hN.le.trans (by exact_mod_cast hn'))
  have dos {x y z e t : ℝ} (hx : |x-y| ≤ t) (ht : t ≤ e/2) (hz : |x-z| ≤ e/2) : |y-z| ≤ e := by
    rw [abs_sub_comm] at hx
    exact (abs_sub_le _ x _).trans (by linarith)
  apply recupera hc hs h
  · have eq := determinaRed redRC (h.r.sub (continuousOn_const (c:=(1:ℝ)))) hl (by
      intro ε he;filter_upwards [sera ε he] with n hn i
      exact dos (hn.1.1 i) hn.2.1 (hn.2.2.1 i))
    exact fun x hx => sub_eq_zero.mp (eq x hx)
  · have eq := determinaRed redRC (h.c.sub (continuousOn_const (c:=(1:ℝ)))) hl (by
      intro ε he;filter_upwards [sera ε he] with n hn i
      exact dos (hn.1.2.1 i) hn.2.1 (hn.2.2.2.1 i))
    exact fun x hx => sub_eq_zero.mp (eq x hx)
  · have red : RedPrueba (-1) 1 (fun n => 2*n) (fun n k => (k.val:ℝ)/n-1) := by
      simpa only [sub_eq_add_neg,show (-1:ℝ)+2 = 1 by norm_num] using redOblicua (-1)
    have eq := determinaRed red (h.d.sub ((continuousOn_const (c:=(1:ℝ))).sub
      (contDeControl hc.2.2.1))) hl (by
      intro ε he;filter_upwards [sera ε he] with n hn i
      exact dos (hn.1.2.2.1 i) hn.2.1 (hn.2.2.2.2.1 i))
    exact fun x hx => sub_eq_zero.mp (eq x hx)
  · have red : RedPrueba 0 2 (fun n => 2*n) (fun n k => (k.val:ℝ)/n) := by
      simpa only [zero_add,add_zero] using redOblicua 0
    have eq := determinaRed red (h.s.sub ((continuousOn_const (c:=(1:ℝ))).sub
      (contDeControl hc.2.2.2))) hl (by
      intro ε he;filter_upwards [sera ε he] with n hn i
      exact dos (hn.1.2.2.2 i) hn.2.1 (hn.2.2.2.2.2 i))
    exact fun x hx => sub_eq_zero.mp (eq x hx)

theorem limiteFisico : LeyLimiteFisico := by
  intro U B h
  obtain ⟨l,P,hl,ht,hc,he⟩ := compacto (U:=U) (B:=B) (h.1.mono fun _ hg => hg.1)
  obtain ⟨hs,hm⟩ := heredaMargenes h ht hc he
  exact ⟨l,P,hl,ht,hc,he,identidadContinua ht hc hs hm⟩

end
end ReinasEnergia
