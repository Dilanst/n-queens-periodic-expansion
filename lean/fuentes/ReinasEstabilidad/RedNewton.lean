import ReinasEstabilidad.RedNewtonCortaMeta
import ReinasEstabilidad.Trayecto
import ReinasOperador.Red

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section
set_option maxHeartbeats 900000

variable {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)}
    {w : ∀ n, ι n → ℝ} {d M N : ℕ} {L A : ℝ}

/-- La banda exacta y el error en cada casilla bastan para controlar las
dos familias de factores con un mayorante independiente de la red. -/
theorem redPorCasillas (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ} {k q : ℕ} {E : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hE : 0 < E)
    (ht : ∀ n ≥ M, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d)
    (hw : ∀ n ≥ M, 0 < n → ∀ i ∈ S n, |w n i| ≤ A)
    (h : ∀ n ≥ max M N, 0 < n → Exacta (X n) ∧
      ∀ i j, |p (X n) i j - aprox (Y n) k i j| ≤ E*(1/(n:ℝ))^(q+1)) :
    RedAcotada S s w (leeCasillas e (fun n => p (X n)))
      (leeCasillas e (fun n => aprox (Y n) k)) d q (max M N) L A (max 1 (alto+E)) E := by
  refine ⟨hL,hA,le_max_left _ _,hE.le,fun n hn => ht n (le_of_max_le_left hn),?_⟩
  intro n hn hp i hi
  refine ⟨hw n (le_of_max_le_left hn) hp i hi,?_⟩
  intro b _
  let u := (e n i b).1
  let v := (e n i b).2
  obtain ⟨hx,he⟩ := h n hn hp
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp)
  have hf : |p (X n) u v| ≤ alto := by
    rw [abs_of_pos (show 0 < p (X n) u v from Real.exp_pos _)]
    exact ((bandaExacta hx).celda u v).2
  have herr := he u v
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at herr
  have h₀ := herr.trans (div_le_self hE.le (one_le_pow₀ h1))
  have hg : |aprox (Y n) k u v| ≤ alto+E := by
    rw [abs_sub_comm] at h₀
    rw [← sub_add_cancel (aprox (Y n) k u v) (p (X n) u v),add_comm]
    exact (abs_add_le _ _).trans (add_le_add hf h₀)
  exact ⟨hf.trans ((le_add_of_nonneg_right hE.le).trans (le_max_right _ _)),
    hg.trans (le_max_right _ _),herr⟩

/-- La relación entre redes es simétrica. La cota del error no requiere
ramas y la transferencia de cortes conserva los coeficientes dados. -/
theorem redEquivalente (F : ReinasTaylor.Perfil)
    {s : Finset β} {f g : ∀ n, ι n → β → ℝ} {q : ℕ} {B C : ℝ}
    (h : RedAcotada S s w f g d q N L A B C) :
    let U := normalizada S d (red s w f)
    let V := normalizada S d (red s w g)
    ErrorO (q+1) (fun n => U n - V n) ∧
      (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q := by
  have rev : RedAcotada S s w g f d q N L A B C := by
    refine ⟨h.hL,h.hA,h.hB,h.hC,h.tam,?_⟩
    intro n hn hp i hi
    obtain ⟨hw,hb⟩ := h.entrada n hn hp i hi
    refine ⟨hw,?_⟩
    intro b hbs
    obtain ⟨hf,hg,he⟩ := hb b hbs
    exact ⟨hg,hf,by rw [abs_sub_comm]; exact he⟩
  have hL := h.hL
  have hA := h.hA
  have hB := zero_le_one.trans h.hB
  have hC := h.hC
  exact ⟨⟨L*(A*((2*B)^s.card*C)),N,by positivity,errorRed h⟩,
    ⟨Rama.producto h,Rama.producto rev⟩,fun a => ⟨corteRed h a,corteRed rev a⟩⟩

theorem redNewton : LeyRedNewton := by
  intro F hf hg k ι β S s w e X Y d M L A hL hA hx ht hw f g U V
  obtain ⟨E,N,hE,_,h⟩ := tasaNewton hf hg k
  have hr : RedAcotada S s w f g d (k+1) (max M N) L A (max 1 (alto+E)) E := by
    apply redPorCasillas (X:=X) (Y:=Y) (k:=k) s e hL hA hE ht hw
    intro n hn hp
    obtain ⟨ha,hb,hc⟩ := hx n (le_of_max_le_left hn) hp
    exact ⟨ha,(h n (le_of_max_le_right hn) (Y n) hc (X n) ha hb).2⟩
  refine ⟨⟨_,_,_,hr⟩,(redEquivalente F hr).1,?_⟩
  intro q hq
  have hq' : RedAcotada S s w f g d q (max M N) L A (max 1 (alto+E)) E := by
    refine ⟨hL,hA,hr.hB,hE.le,hr.tam,?_⟩
    intro n hn hp i hi
    obtain ⟨ha,hb⟩ := hr.entrada n hn hp i hi
    refine ⟨ha,?_⟩
    intro b hbs
    obtain ⟨h₁,h₂,h₃⟩ := hb b hbs
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp)
    exact ⟨h₁,h₂,h₃.trans (div_le_div_of_nonneg_left hE.le (by positivity)
      (pow_le_pow_right₀ hn' (Nat.succ_le_succ hq)))⟩
  exact (redEquivalente F hq').2

theorem redNewtonCorta (ho : LeyOrdenCorto) : LeyRedNewtonCorta := by
  intro F hf hg
  obtain ⟨N,hN,h⟩ := ho hf hg
  refine ⟨N,hN,?_⟩
  intro k
  obtain ⟨E,hE,hk⟩ := h k
  refine ⟨E,hE,?_⟩
  intro ι β S s w e X Y d M L A hL hA hx ht hw f g U V q hq
  have hr : RedAcotada S s w f g d q (max M N) L A (max 1 (alto+E)) E := by
    apply redPorCasillas (X:=X) (Y:=Y) (k:=k) s e hL hA hE ht hw
    intro n hn hp
    obtain ⟨ha,hb,hc⟩ := hx n (le_of_max_le_left hn) hp
    exact ⟨ha,hk n (le_of_max_le_right hn) (Y n) hc (X n) ha hb q hq⟩
  exact ⟨hr,redEquivalente F hr⟩

end
end ReinasEstabilidad
