import ReinasUnica.Doble

namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open Filter Topology ReinasExtraccion ReinasInserta
variable {s N : ℕ} {K r : ℝ} {f g : ℂ → ℂ} {F H : SerieUna}
def AlRadio (r : ℝ) (N : ℕ) (f : ℂ → ℂ) (F : SerieUna) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ k ≤ N, ((2*r)^k) • jet f k = F k

theorem AlRadio.uno (r : ℝ) (N : ℕ) :
    AlRadio r N (fun _ => 1) (fun k => if k=0 then 1 else 0) := by
  refine ⟨analyticAt_const,?_⟩
  intro k hk
  cases k with
  | zero => simp [jetCero]
  | succ k => simp [jetConstante]

theorem AlRadio.mas (hf : AlRadio r N f F) (hg : AlRadio r N g H) :
    AlRadio r N (fun z => f z + g z) (fun k => F k + H k) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro k hk
  rw [jetSuma hf.1 hg.1,smul_add,hf.2 k hk,hg.2 k hk]

theorem AlRadio.por (hf : AlRadio r N f F) (hg : AlRadio r N g H) :
    AlRadio r N (fun z => f z * g z) (convUna F H) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro k hk
  rw [jetProducto hf.1 hg.1, Finset.smul_sum,convUna]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← hf.2 i (by omega),← hg.2 (k-i) (by omega)]
  simp only [Complex.real_smul,Complex.ofReal_pow]
  rw [show ((↑(2*r:ℝ):ℂ)^k) = ((↑(2*r:ℝ):ℂ)^i)*((↑(2*r:ℝ):ℂ)^(k-i)) by
        rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  ring

theorem AlRadio.peso (hf : AlRadio r N f F) (c : ℂ) :
    AlRadio r N (fun z => c*f z) (fun k => c*F k) := by
  refine ⟨analyticAt_const.mul hf.1,?_⟩
  intro k hk
  change ((2*r)^k) • jet (fun z => c*f z) k = c * F k
  rw [jetEscala _ hf.1,← hf.2 k hk]
  simp only [Complex.real_smul]
  ring

theorem radioFin {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ) (F : ι → SerieUna)
    (h : ∀ i ∈ S, AlRadio r N (f i) (F i)) :
    AlRadio r N (fun z => ∑ i ∈ S, f i z) (fun k => ∑ i ∈ S, F i k) := by
  have ha : ∀ i ∈ S, AnalyticAt ℂ (f i) 0 := fun i hi => (h i hi).1
  refine ⟨Finset.analyticAt_sum (f:=f) S ha,?_⟩
  intro k hk
  rw [jetFinito S f ha,Finset.smul_sum]
  exact sum_congr rfl fun i hi => (h i hi).2 k hk

def cadenas (v : ℕ → ℂ → ℂ) : List ℕ → ℂ → ℂ
  | [] => fun _ => 1
  | j::l => fun z => v j z * cadenas v l z

theorem radioLista {v : ℕ → ℂ → ℂ} {V : ℕ → SerieUna} (l : List ℕ)
    (hl : ∀ i ∈ l, AlRadio r N (v i) (V i)) :
    AlRadio r N (cadenas v l) (prodUna V l) := by
  induction l with
  | nil => exact AlRadio.uno _ _
  | cons j l ih => exact (hl j (by simp)).por (ih fun i hi => hl i (by simp [hi]))

theorem radioListas {v : ℕ → ℂ → ℂ} {V : ℕ → SerieUna} (C : List (List ℕ))
    (h : ∀ l ∈ C, ∀ i ∈ l, AlRadio r N (v i) (V i)) :
    AlRadio r N (fun z => (C.map fun l => cadenas v l z).sum)
      (fun k => (C.map fun l => prodUna V l k).sum) := by
  induction C with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact ⟨analyticAt_const,fun k _ => by rw [jetNulo,smul_zero]⟩
  | cons l C ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (radioLista l (h l (by simp))).mas (ih fun q hq => h q (by simp [hq]))

open ReinasCoste (composiciones)

theorem admisibleLista {p j : ℕ} {l : List ℕ} (hl : l ∈ composiciones p j) (i : ℕ) (hi : i ∈ l) :
    1 ≤ i ∧ i ≤ j := by
  induction p generalizing j l with
  | zero =>
    simp only [composiciones] at hl
    split at hl
    · simp at hl
      simp [hl] at hi
    · simp at hl
  | succ p ih =>
    rw [composiciones,List.mem_flatMap] at hl
    obtain ⟨a,ha,h⟩ := hl
    rw [List.mem_map] at h
    obtain ⟨c,hc,rfl⟩ := h
    rw [List.mem_range] at ha
    rcases List.mem_cons.mp hi with h|h
    · omega
    · have := ih hc h
      omega

def filaCampo (u v : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  u j z + ∑ p ∈ Icc 1 j, ((-1:ℂ)^(p-1)/(p:ℂ)) *
    ((composiciones p j).map fun l => cadenas v l z).sum

def campoOrden (u v : ℕ → ℂ → ℂ) (J : ℕ) (z : ℂ) :=
  ∑ j ∈ range (J+1), filaCampo u v j z

theorem radioCampo {u v : ℕ → ℂ → ℂ} {A V : ℕ → SerieUna} {J : ℕ}
    (hu : ∀ i ≤ J, AlRadio r N (u i) (A i))
    (hv : ∀ i ∈ Icc 1 J, AlRadio r N (v i) (V i)) :
    AlRadio r N (campoOrden u v J)
      (fun k => ∑ j ∈ range (J+1), marcaUna A V j k) := by
  unfold campoOrden
  apply radioFin
  intro j hj
  rw [mem_range] at hj
  unfold filaCampo marcaUna
  apply (hu j (by omega)).mas
  apply radioFin
  intro p hp
  apply AlRadio.peso
  apply radioListas
  intro l hl i hi
  obtain ⟨h1,h2⟩ := admisibleLista hl i hi
  apply hv
  exact mem_Icc.mpr ⟨h1,by omega⟩

/-- Se cotejan solamente los gérmenes conexos a su propio coste.
    Ningún producto de marcas se exige como dato. -/
def CampoConexo (M : Motor s K) (P W : ℂ → ℂ) (r : ℝ) (J N : ℕ) : Prop :=
  ∃ u v : ℕ → ℂ → ℂ,
    (∀ j ≤ J, AlRadio r N (u j) (sinMarcaUna M.X (ordenes M) M.ciclos j)) ∧
    (∀ j ∈ Icc 1 J, AlRadio r N (v j) (conMarcaUna M.X (ordenes M) j)) ∧
    relativo P W =ᶠ[𝓝 0] (fun z => campoOrden u v J z - campoOrden u v J 0)

theorem identificaCampo {M : Motor s K} {P W : ℂ → ℂ} {J : ℕ}
    (h : CampoConexo M P W r J N) (a : ℕ) (ha : a < N) :
    ((2*r)^(a+1)) • coefGermen (relativo P W) a = logCampo M J a := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  have hc := radioCampo hu hv
  change ((2*r)^(a+1)) • jet (relativo P W) (a+1) = _
  rw [jetCongr he,jetCentrado hc.1]
  exact hc.2 (a+1) ha
end
end ReinasUnica
