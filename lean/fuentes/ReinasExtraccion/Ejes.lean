import ReinasExtraccion.Fibras

namespace ReinasExtraccion
open Finset ReinasInserta ReinasTrayecto ReinasPaso ReinasMascara
  ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {U : Finset (Finset ℕ)}
  {D L : Finset ℕ} {w : Finset ℕ → ℝ} {Y T : Finset (Fin n)}

def ejeF (n : ℕ) (L : Finset ℕ) := univ.filter fun i : Fin n => i.val ∈ L
def ejeC (n : ℕ) (L : Finset ℕ) := univ.filter fun j : Fin n => n+j.val ∈ L

/-- La numeración del artículo de trayectoria determina los dos cardinales.
No se incluye en estos ejes ninguna diagonal de relleno. -/
theorem ejesDeVivas (ht : t ≤ n) (hz : ParcialLegal π t z) :
    (ejeF n (vivas π t z)).card = n-t ∧ (ejeC n (vivas π t z)).card = n-t := by
  obtain ⟨R,G,hRG⟩ := dosEjes ht hz
  have hf : ejeF n (vivas π t z) = univ.image R := by
    ext k
    simp only [ejeF,mem_filter,mem_univ,true_and,mem_image]
    have h := dosFamilias hRG k.val
    constructor
    · intro hk
      rcases h.mp ⟨hk,by omega⟩ with ⟨i,he⟩|⟨j,he⟩
      · exact ⟨i,Fin.ext he⟩
      · omega
    · rintro ⟨i,rfl⟩
      exact ((dosFamilias hRG _).mpr (Or.inl ⟨i,rfl⟩)).1
  have hc : ejeC n (vivas π t z) = univ.image G := by
    ext k
    simp only [ejeC,mem_filter,mem_univ,true_and,mem_image]
    have h := dosFamilias hRG (n+k.val)
    constructor
    · intro hk
      rcases h.mp ⟨hk,by omega⟩ with ⟨i,he⟩|⟨j,he⟩
      · omega
      · exact ⟨j,Fin.ext (Nat.add_left_cancel he)⟩
    · rintro ⟨j,rfl⟩
      exact ((dosFamilias hRG _).mpr (Or.inr ⟨j,rfl⟩)).1
  rw [hf,hc,card_image_of_injective _ hRG.1,card_image_of_injective _ hRG.2.1]
  simp

theorem dosIndices {j : Fin n} {e : Finset ℕ}
    (ht : Tipos Y U w L) (ha : Alcance U w L Y D T)
    (he : e ∈ ramaFila U D j.val) (hw : 0 < w e) :
    ∃ a b : Fin n, (∀ i : Fin n, i.val ∈ e ↔ i = a) ∧
      (∀ k : Fin n, n+k.val ∈ e ↔ k = b) := by
  obtain ⟨he,hj⟩ := mem_filter.mp he
  obtain ⟨hu,hd⟩ := mem_filter.mp he
  have h := (ht.2 e (mem_filter.mpr ⟨hu,hd.trans (conservaFilas ht ha).1⟩)).2 hw
  rcases h with ⟨a,h,rfl⟩|⟨a,b,rfl⟩|⟨a,_,b,rfl⟩
  · rw [mem_singleton] at hj
    omega
  · refine ⟨a,b,?_,?_⟩ <;> intro i <;> simp only [mem_insert,mem_singleton,Fin.ext_iff] <;> omega
  · exact ⟨a,b,filasOriginales a b,colOriginal a b⟩

/-- En cada hijo se pierde exactamente un índice de cada eje, incluso
si la rama toma una torre en lugar de una reina. -/
theorem ejesAlcance (ht : Tipos Y U w L) (ha : Alcance U w L Y D T) :
    (ejeF n D).card + Y.card = (ejeF n L).card + T.card ∧
    (ejeC n D).card + Y.card = (ejeC n L).card + T.card := by
  induction ha with
  | inicio => exact ⟨rfl,rfl⟩
  | @hijo D T j e ha hj he hw ih =>
    obtain ⟨a,b,hf,hc⟩ := dosIndices ht ha he hw
    have hd := (mem_filter.mp (mem_filter.mp he).1).2
    have hF : ejeF n (D \ e) = (ejeF n D).erase a := by
      ext i
      simp only [ejeF,mem_filter,mem_univ,true_and,mem_sdiff,mem_erase,hf]
      exact and_comm
    have hC : ejeC n (D \ e) = (ejeC n D).erase b := by
      ext i
      simp only [ejeC,mem_filter,mem_univ,true_and,mem_sdiff,mem_erase,hc]
      exact and_comm
    have h₁ : a ∈ ejeF n D := mem_filter.mpr ⟨mem_univ _,hd ((hf a).mpr rfl)⟩
    have h₂ : b ∈ ejeC n D := mem_filter.mpr ⟨mem_univ _,hd ((hc b).mpr rfl)⟩
    rw [hF,hC,card_erase_of_mem h₁,card_erase_of_mem h₂,card_erase_of_mem hj]
    have := card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
    have := card_pos.mpr (show (ejeF n D).Nonempty from ⟨a,h₁⟩)
    have := card_pos.mpr (show (ejeC n D).Nonempty from ⟨b,h₂⟩)
    omega

/-- El constructor del plano desde ejes de igual cardinalidad.
La hipótesis sobre las vacantes sólo pide pertenencia, nunca peso positivo. -/
theorem planoConEjes {s : ℕ} (ht : Tipos Y U w L) (ha : Alcance U w L Y D T)
    (hs : SoloTorres U w D)
    (hf : (ejeF n D).card = s) (hc : (ejeC n D).card = s)
    (hv : ∀ v ∈ L, 2*n ≤ v → {v} ∈ U) :
    Nonempty (PlanoTorres s U D w) := by
  obtain ⟨r,hr,er⟩ := numera hf
  obtain ⟨c,hc,ec⟩ := numera hc
  refine ⟨planoAlcanzado ht ha hs r c hr hc ?_ ?_ ?_⟩
  · intro k hk
    let x : Fin n := ⟨k,hk⟩
    constructor
    · intro h
      have hm : x ∈ ejeF n D := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [← er] at hm
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      exact ⟨i,congrArg Fin.val hi.symm⟩
    · rintro ⟨i,hi⟩
      rw [hi]
      have hm : r i ∈ ejeF n D := er ▸ mem_image_of_mem r (mem_univ i)
      exact (mem_filter.mp hm).2
  · intro k hk hk'
    let x : Fin n := ⟨k-n,by omega⟩
    have h₁ : k = n+x.val := by dsimp [x]; omega
    constructor
    · intro h
      have hm : x ∈ ejeC n D := mem_filter.mpr ⟨mem_univ _,h₁ ▸ h⟩
      rw [← ec] at hm
      obtain ⟨j,_,hj⟩ := mem_image.mp hm
      exact ⟨j,h₁.trans (congrArg (fun j : Fin n => n+j.val) hj.symm)⟩
    · rintro ⟨j,hj⟩
      rw [hj]
      have hm : c j ∈ ejeC n D := ec ▸ mem_image_of_mem c (mem_univ j)
      exact (mem_filter.mp hm).2
  · intro v h h'
    exact mem_filter.mpr ⟨hv v ((conservaFilas ht ha).1 h) h', singleton_subset_iff.mpr h⟩

/-- Tamaño positivo y plano de cualquier hoja de la máscara física.
El tamaño depende del número de filas ya consumidas, no del camino. -/
theorem planoDeHoja (ht : t ≤ n) (hz : ParcialLegal π t z)
    (hy : Y.card < n-t) (hu : Tipos Y U w (vivas π t z))
    (ha : Alcance U w (vivas π t z) Y D T) (hs : SoloTorres U w D)
    (hv : ∀ v ∈ vivas π t z, 2*n ≤ v → {v} ∈ U) :
    0 < n-t+T.card-Y.card ∧ Nonempty (PlanoTorres (n-t+T.card-Y.card) U D w) := by
  obtain ⟨hf,hc⟩ := ejesDeVivas ht hz
  obtain ⟨h₁,h₂⟩ := ejesAlcance hu ha
  exact ⟨by omega,planoConEjes hu ha hs (by omega) (by omega) hv⟩

theorem vacantesDeAtomos {v : ℕ} (hv : v ∈ vivas π t z) (hm : 2*n ≤ v) :
    {v} ∈ atomos n (vivas π t z) := by
  have h : v < 6*n :=
    mem_range.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1
  exact memAtomo.mpr ⟨singleton_subset_iff.mpr hv,Or.inr ⟨v,hm,h,rfl⟩⟩

end
end ReinasExtraccion
