import ReinasPuente.Tramo
import ReinasMomentos.Holomorfa
import ReinasMomentos.DiscoMargen
namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {n : ℕ}

/-- Coordenada del disco asociada al soporte. La rama de reserva no se usa
en los átomos de la raíz. -/
def indiceT (hn : 0 < n) (T : Finset ℕ) : Indice n :=
  if h : ∃ q : Fin n × Fin n, cuatro q.1 q.2 = T then .inl h.choose
  else if h : ∃ i : Fin (2*n), T = {2*n+i.val} then .inr (.inl h.choose)
  else if h : ∃ i : Fin (2*n), T = {4*n+i.val} then .inr (.inr h.choose)
  else .inl (⟨0,hn⟩,⟨0,hn⟩)

theorem indiceCelda (hn : 0 < n) (i j : Fin n) :
    indiceT hn (cuatro i j) = .inl (i,j) := by
  have h : ∃ q : Fin n × Fin n, cuatro q.1 q.2 = cuatro i j := ⟨(i,j),rfl⟩
  rw [indiceT,dif_pos h]
  exact congrArg Sum.inl (fo_cuatroIny (show cuatro h.choose.1 h.choose.2 = cuatro i j
    from h.choose_spec) : h.choose = (i,j))

theorem noCelda {l : ℕ} (hl : 2*n ≤ l) :
    ¬∃ q : Fin n × Fin n, cuatro q.1 q.2 = {l} := by
  rintro ⟨q,h⟩
  have hmem : q.1.val ∈ cuatro q.1 q.2 := (filasOriginales _ _ _).mpr rfl
  rw [h,mem_singleton] at hmem
  omega

theorem indiceD (hn : 0 < n) (k : Fin (2*n)) :
    indiceT hn {2*n+k.val} = .inr (.inl k) := by
  have h : ∃ i : Fin (2*n), ({2*n+k.val} : Finset ℕ) = {2*n+i.val} := ⟨k,rfl⟩
  rw [indiceT,dif_neg (noCelda (by omega)),dif_pos h]
  have e := h.choose_spec
  rw [singleton_inj,Nat.add_left_cancel_iff] at e
  rw [show h.choose = k from Fin.ext e.symm]

theorem indiceA (hn : 0 < n) (k : Fin (2*n)) :
    indiceT hn {4*n+k.val} = .inr (.inr k) := by
  have h : ∃ i : Fin (2*n), ({4*n+k.val} : Finset ℕ) = {4*n+i.val} := ⟨k,rfl⟩
  have ho : ¬∃ i : Fin (2*n), ({4*n+k.val} : Finset ℕ) = {2*n+i.val} := by
    rintro ⟨i,e⟩
    simp only [singleton_inj] at e
    omega
  rw [indiceT,dif_neg (noCelda (by omega)),dif_neg ho,dif_pos h]
  have e := h.choose_spec
  rw [singleton_inj,Nat.add_left_cancel_iff] at e
  rw [show h.choose = k from Fin.ext e.symm]

def divisorT : Indice n → ℝ := Sum.elim (fun _ => (n:ℝ)) (fun _ => 1)
def pesoT (hn : 0 < n) (g : Indice n → ℝ) (T : Finset ℕ) :=
  g (indiceT hn T) / divisorT (indiceT hn T)

theorem fibraNula (hn : 0 < n) (g : Indice n → ℝ)
    (F : Fin n → Fin n → Fin (2*n)) (k : Fin (2*n)) (u : ℝ)
    (he : (∑ q ∈ sitio F k, g (.inl q)) + (n:ℝ)*u = 0) :
    (∑ i : Fin n, ∑ j : Fin n, if F i j = k then g (.inl (i,j)) / n else 0) + u = 0 := by
  have hc : ((n:ℝ) ≠ 0) := by positivity
  simp only [sitio,sum_filter,Fintype.sum_prod_type] at he
  have hdiv (i j : Fin n) : (if F i j = k then g (.inl (i,j)) / n else 0) =
      (if F i j = k then g (.inl (i,j)) else 0) / n := by split <;> simp
  simp_rw [hdiv,←Finset.sum_div]
  field_simp
  linarith only [he]

theorem margenNulo (hn : 0 < n) (g : Indice n → ℝ) (hg : SumasCero g)
    (l : ℕ) (hl : l ∈ raiz n) :
    (∑ T ∈ (atomos n (raiz n)).filter (fun T => l ∈ T), pesoT hn g T) = 0 := by
  rw [sumaRaizX _ l hl]
  simp only [pesoT,indiceCelda,divisorT,Sum.elim_inl]
  by_cases hr : l < n
  · let r : Fin n := ⟨l,hr⟩
    have h (i j : Fin n) : l ∈ cuatro i j ↔ r = i := filasOriginales i j r
    rw [if_neg (by omega : ¬ 2*n ≤ l),add_zero]
    simp only [h]
    simp [Finset.sum_ite_irrel,← Finset.sum_div,hg.r]
  by_cases hc' : l < 2*n
  · let c : Fin n := ⟨l-n,by omega⟩
    have h (i j : Fin n) : l ∈ cuatro i j ↔ c = j := by
      have eh : n+c.val = l := by simp [c]; omega
      exact eh ▸ colOriginal i j c
    rw [if_neg (by omega : ¬ 2*n ≤ l),add_zero]
    simp only [h]
    simp [← Finset.sum_div,hg.c]
  rw [if_pos (by omega : 2*n ≤ l)]
  have h6 := (memRaiz.mp hl).1
  by_cases hd : l < 4*n
  · let k : Fin (2*n) := ⟨l-2*n,by omega⟩
    have hk : 2*n + k.val = l := by dsimp [k]; omega
    have h (i j : Fin n) : l ∈ cuatro i j ↔ idD i j = k := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff]
      omega
    have hu : indiceT hn {l} = .inr (.inl k) := by rw [←hk,indiceD]
    simp only [hu,h,Sum.elim_inr,div_one]
    exact fibraNula hn _ _ _ _ (hg.d k)
  · let k : Fin (2*n) := ⟨l-4*n,by omega⟩
    have hk : 4*n + k.val = l := by dsimp [k]; omega
    have h (i j : Fin n) : l ∈ cuatro i j ↔ idA i j = k := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff]
      omega
    have hu : indiceT hn {l} = .inr (.inr k) := by rw [←hk,indiceA]
    simp only [hu,h,Sum.elim_inr,div_one]
    exact fibraNula hn _ _ _ _ (hg.a k)

end
end ReinasTramo
