import ReinasInserta.Mascaras
import ReinasInserta.CarasActivas
import ReinasInserta.Grado

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

def masaActiva (U : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (L : Finset ℕ) : ℝ :=
  (Zfila U L (fun e => (w e : ℂ))).re

theorem extraeReal {j : ℕ} {L : Finset ℕ} (hj : j ∈ L) (U : Finset (Finset ℕ))
    (w : Finset ℕ → ℝ) :
    masaActiva U w L = ∑ e ∈ ramaFila U L j, w e * masaActiva U w (L \ e) := by
  unfold masaActiva
  rw [extraeParticion hj,Complex.re_sum]
  simp

/-- Una máscara real fija por cara. Cada arista elimina el átomo
completo. Los caminos analíticos auxiliares pueden variar por nodo. -/
inductive Bosque (n J p : ℕ) (b A B l : ℝ) (U : Finset (Finset ℕ))
    (w P : Finset ℕ → ℝ) : Finset ℕ → ℕ → Prop where
  | hoja {L : Finset ℕ} {h : ℕ}
      (hc : Encierra (masaActiva U w L) (P L) l) : Bosque n J p b A B l U w P L h
  | paso {L : Finset ℕ} {h : ℕ} {j : ℕ} (hj : j ∈ L)
      (hw : ∀ e ∈ ramaFila U L j, 0 ≤ w e)
      (hex : ∃ W F, EntradaMascara n J p b A B U L j W F ∧
        ∀ e ∈ ramaFila U L j, pesoMascara L W F e 1 =
          ((w e * Real.exp (P (L \ e) - P L) : ℝ) : ℂ))
      (hijos : ∀ e ∈ ramaFila U L j, 0 < w e → Bosque n J p b A B l U w P (L \ e) h) :
      Bosque n J p b A B l U w P L (h+1)

theorem caraDelBosque {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (B l : ℝ), constanteRecorte b A J ≤ B →
    ∀ (U : Finset (Finset ℕ)) (w P : Finset ℕ → ℝ) (L : Finset ℕ) (h : ℕ),
      Bosque n J p b A B l U w P L h →
      CaraInserta n J p B l h (masaActiva U w L) (P L) := by
  filter_upwards [filaDeMascaras hb hA J] with n hn
  intro p B l hB U w P L h ht
  induction ht with
  | hoja hc => exact .hoja hc
  | @paso L h j hj hw hex _ ih =>
    obtain ⟨W,F,h₁,h₂⟩ := hex
    rw [extraeReal hj]
    exact .fila (ramaFila U L j) w (fun e => masaActiva U w (L \ e))
      (fun e => P (L \ e)) (P L) hw (hn p B U L j W F _ hB hj h₁ h₂) ih


end
end ReinasInserta
