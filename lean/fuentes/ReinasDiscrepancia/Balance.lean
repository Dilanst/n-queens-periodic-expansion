import ReinasDiscrepancia.BalanceIIMeta
import ReinasDiscrepancia.Rectas
import ReinasDiscrepancia.Masas
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem errorCuenta {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {S T : Finset ι} (I : ι → κ) {N : ℕ} (F G : κ → ℝ) (hn : 0 < N) (hs : T ⊆ S) :
    errorPart T I N G ≤ errorPart S I N F + (↑(S.card - T.card):ℝ) / N + ∑ k, |F k - G k| := by
  have h := errorCajas I F G hn hs
  rw [card_sdiff hs] at h
  exact h

theorem ejesDos (L : Finset ℕ) (i j : Fin n) :
    ejes n (L \ cuatro i j) ⊆ ejes n L ∧
    (ejes n L \ ejes n (L \ cuatro i j)).card ≤ 2 := by
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
  apply le_trans (b := ({i.val,n+j.val} : Finset ℕ).card) (card_le_card ?_)
  · exact (card_insert_le _ _).trans (by simp)
  intro k hk
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hk
  obtain ⟨hl,he⟩ := mem_filter.mp h1
  by_contra hh
  apply h2
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hl,?_⟩,he⟩
  simp only [cuatro,mem_insert,mem_singleton] at hh ⊢
  omega

theorem patrones : (univ : Finset Patron).card = 16 := by
  simp [Patron,Esquina]

theorem balance : LeyBalance := by
  intro n t D π z ht hz
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let L := vivas π t (restringe π t z)
  let i := π ⟨t,ht⟩
  have hm : marginal D π (t+1) z ≤ marginal D π t (restringe π t z) + 4/n := by
    unfold marginal
    rw [reduccion ht hz]
    obtain ⟨hs,hc⟩ := ejesDos L i (z i)
    refine (errorCuenta D.eje (referencia D.N (fraccion n t)) _ hn hs).trans ?_
    have h2 := div_le_div_of_nonneg_right (show ((ejes n L \ ejes n (L \ cuatro i (z i))).card:ℝ) ≤ 2 by exact_mod_cast hc) hn'.le
    rw [card_sdiff hs] at h2
    apply (add_le_add (add_le_add le_rfl h2) (mezcla D.N ht)).trans
    apply le_of_eq
    push_cast
    ring
  have hr (T : Patron) : parcela D π (t+1) z T ≤ parcela D π t (restringe π t z) T + 24/n := by
    unfold parcela
    rw [reduccion ht hz]
    obtain ⟨hs,hc⟩ := rectas L T i (z i)
    refine (errorCuenta (caja D) (referencia (D.R T) (fraccion n t)) _ (pow_pos hn 4) hs).trans ?_
    have hu : ((cuadros n L T \ cuadros n (L \ cuatro i (z i)) T).card:ℝ) ≤ 12*(n:ℝ)^3 := by exact_mod_cast hc
    have h2 := div_le_div_of_nonneg_right hu (show (0:ℝ) ≤ ↑(n^4:ℕ) by positivity)
    rw [card_sdiff hs] at h2
    apply (add_le_add (add_le_add le_rfl h2) (mezcla (D.R T) ht)).trans
    apply le_of_eq
    push_cast
    field_simp
    ring
  refine ⟨hm,hr,?_⟩
  have hsum := sum_le_sum (s := univ) (fun T _ => hr T)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,patrones] at hsum
  apply (add_le_add hm hsum).trans
  unfold comun
  apply le_of_eq
  push_cast
  ring
end
end ReinasDiscrepancia
