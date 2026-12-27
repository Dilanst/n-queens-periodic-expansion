import ReinasCorrespondencia.Puertos
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Evaluación de los dos grados antes de la compresión.
En el camino B(HB)^l la longitud cero es B y admite una identidad.
En la arista completa el caso de longitud cero se trata por separado. -/
namespace ReinasCorrespondencia
noncomputable section
open Finset ReinasCoste ReinasExtraccion ReinasRecorte
open scoped Classical
set_option maxHeartbeats 1800000

def gCamino (c : Cadena) : ℕ :=
  ((range (longitud c + 1)).filter fun t => c.usaCampo t = true).card

def monomio (z t : ℂ) (c : Cadena) : ℂ :=
  z ^ (longitud c + c.sitios.sum) * t ^ gCamino c

theorem gProlonga (c : Cadena) (h : ℕ) (b : Bool) :
    gCamino (prolonga c h b) = gCamino c + b.toNat := by
  unfold gCamino
  rw [(prolongaCampos _ _ _).1, range_add_one]
  have he : (range (longitud c+1)).filter (fun t => (prolonga c h b).usaCampo t = true) =
      (range (longitud c+1)).filter (fun t => c.usaCampo t = true) := by
    exact filter_congr fun i hi =>
      by rw [(prolongaCampos _ _ _).2.2 i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hn : longitud c+1 ∉ (range (longitud c+1)).filter (fun t => c.usaCampo t = true) := by simp
  rw [filter_insert, (prolongaCampos _ _ _).2.1, he]
  cases b <;> simp [hn]

theorem monomioProlonga (z t : ℂ) (c : Cadena) (h : ℕ) (b : Bool) :
    monomio z t (prolonga c h b) = monomio z t c * z^(h+1) * t^b.toNat := by
  have he : longitud (prolonga c h b) + (prolonga c h b).sitios.sum =
      longitud c + c.sitios.sum + (h+1) := by
    simp [prolonga, longitud]
    omega
  rw [monomio, he, gProlonga, pow_add z, pow_add t, monomio]
  ring

section
variable {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
def valorB (t : ℂ) (i j : Linea) : ℂ :=
  ∑ x ∈ (B i j).claves, (B i j).peso x * t^(β i j x).toNat

def valorH (z : ℂ) (i j : Linea) : ℂ :=
  ∑ x ∈ (H i j).claves, (H i j).peso x * z^(δ i j x+1)
end

theorem valorTorres (R C : Finset Linea) (s : ℝ) (t : ℂ) (i j : Linea) :
    valorB (tramosTorres R C s) t i j = (if i = j then 1 else 0) - t * (dTorres R C s i j : ℂ) := by
  unfold valorB
  simp only [pTorres, unePaq, sum_sigma, sum_range_succ]
  simp [tramosTorres, escalaPaq, eTorres, atomoPaq]
  ring

section
variable (S : Finset Linea) {B H : MatPaq}
def valorCamino (β : TramosB B) (δ : GradosH H) (z t : ℂ) (l : ℕ) (i j : Linea) : ℂ :=
  ∑ x ∈ (camino S B H l i j).claves,
    (camino S B H l i j).peso x * monomio z t (leeCamino S β δ l i j x)

theorem valorInicial (β : TramosB B) (δ : GradosH H) (z t : ℂ) (i j : Linea) :
    valorCamino S β δ z t 0 i j = valorB β t i j := by
  unfold valorCamino valorB
  apply sum_congr rfl
  intro x _
  change (B i j).peso x * monomio z t ⟨[], fun _ => β i j x⟩ = _
  cases he : β i j x <;> simp [monomio, gCamino, longitud]

theorem valorPaso (β : TramosB B) (δ : GradosH H) (z t : ℂ) (l : ℕ) (i j : Linea) :
    valorCamino S β δ z t (l+1) i j =
      ∑ k ∈ S, (∑ u ∈ S, valorCamino S β δ z t l i u * valorH δ z u k) * valorB β t k j := by
  unfold valorCamino valorH valorB
  simp only [camino, caminoProd, unePaq, cruzaPaq, sum_sigma, sum_product, mul_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro x _
  change (camino S B H l i u).peso x * (H u k).peso y * (B k j).peso w *
    monomio z t (prolonga (leeCamino S β δ l i u x) (δ u k y) (β k j w)) = _
  rw [monomioProlonga]
  ring

def matrizDe (f : Linea → Linea → ℂ) : Matrix S S ℂ :=
  fun i j => f i j

theorem matrizMultiplica (f g : Linea → Linea → ℂ) :
    matrizDe S (fun i j => ∑ k ∈ S, f i k * g k j) = matrizDe S f * matrizDe S g := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, univ_eq_attach]
  exact (sum_attach S (fun k => f i k * g k j)).symm

theorem matrizCamino (β : TramosB B) (δ : GradosH H) (z t : ℂ) (l : ℕ) :
    matrizDe S (valorCamino S β δ z t l) =
      (matrizDe S (valorB β t) * matrizDe S (valorH δ z))^l * matrizDe S (valorB β t) := by
  induction l with
  | zero =>
    simp only [pow_zero,one_mul]
    exact congrArg (matrizDe S) (funext fun i => funext fun j => valorInicial S β δ z t i j)
  | succ l ih =>
    have h := funext fun i => funext fun j => valorPaso S β δ z t l i j
    rw [h, matrizMultiplica S (fun i k => ∑ u ∈ S, valorCamino S β δ z t l i u * valorH δ z u k) (valorB β t),
      matrizMultiplica S (valorCamino S β δ z t l) (valorH δ z), ih, pow_succ, mul_assoc _ (matrizDe S (valorB β t))]

def valorTrazas (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) : ℂ :=
  ∑ x ∈ (serieTrazas S B H L).claves, (serieTrazas S B H L).peso x *
    (z ^ (gradosTraza S β δ L x).1 * t ^ (gradosTraza S β δ L x).2)

theorem valorTrazasFirma (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) :
    valorTrazas S β δ L z t =
    ∑ l ∈ range L, ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
      ∑ i ∈ S, ∑ j ∈ S, valorCamino S β δ z t l i j * valorH δ z j i := by
  unfold valorTrazas gradosTraza valorCamino valorH
  simp only [serieTrazas, traza, escalaPaq, caminoProd, unePaq, cruzaPaq,
    sum_sigma, sum_product, mul_sum, sum_mul]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have aux (a b c : ℕ) : a+1+b+c = (a+b)+(c+1) := by omega
  rw [aux, pow_add z, monomio, gCamino]
  ring

theorem trazaPonderada (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) :
    valorTrazas S β δ L z t =
      ∑ l ∈ range L, ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
        Matrix.trace ((matrizDe S (valorB β t) * matrizDe S (valorH δ z))^(l+1)) := by
  rw [valorTrazasFirma]
  apply sum_congr rfl
  intro l _
  congr 1
  rw [pow_succ, ← mul_assoc, ← matrizCamino, ← matrizMultiplica, Matrix.trace, univ_eq_attach]
  exact (sum_attach S (fun i => ∑ j ∈ S, valorCamino S β δ z t l i j * valorH δ z j i)).symm


theorem porGradosEvalua (P : Paquete) (d : P.indice → ℕ × ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ u ∈ P.claves.image d, porGrados P d u.1 u.2 * f u =
      ∑ x ∈ P.claves, P.peso x * f (d x) := by
  rw [← sum_fiberwise_of_maps_to (s := P.claves) (t := P.claves.image d) (g := d)
    (fun x hx => mem_image_of_mem d hx)
    (fun x => P.peso x * f (d x))]
  apply sum_congr rfl
  intro u _
  unfold porGrados
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem serieCiclosExacta (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) :
    ∑ u ∈ (serieTrazas S B H L).claves.image (gradosTraza S β δ L),
      ciclosTraza S β δ L u.1 u.2 * (z^u.1 * t^u.2) =
      ∑ l ∈ range L, ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
        Matrix.trace ((matrizDe S (valorB β t) * matrizDe S (valorH δ z))^(l+1)) :=
  (porGradosEvalua (serieTrazas S B H L) (gradosTraza S β δ L)
    (fun u => z^u.1 * t^u.2)).trans (trazaPonderada S β δ L z t)

def leeTraza (β : TramosB B) (δ : GradosH H) (l : ℕ) (x : (traza S B H l).indice) :=
  gradosTraza S β δ 0 ⟨l,x⟩

theorem sumaDeCiclos (β : TramosB B) (δ : GradosH H) (L a g : ℕ) :
    ciclosTraza S β δ L a g =
      ∑ l ∈ range L, porGrados (traza S B H l) (leeTraza S β δ l) a g := by
  unfold ciclosTraza porGrados
  simp only [serieTrazas, unePaq, sum_filter, sum_sigma]
  rfl

theorem cortaCiclos (β : TramosB B) (δ : GradosH H) (L a g : ℕ) (h : a ≤ L) :
    ciclosTraza S β δ L a g = ciclosTraza S β δ a a g := by
  rw [sumaDeCiclos, sumaDeCiclos]
  symm
  apply sum_subset (range_mono h)
  intro l _ hl
  unfold porGrados
  apply sum_eq_zero
  intro x hx
  have hlt : a ≤ l := by simpa using hl
  have hle : l+1 ≤ (leeTraza S β δ l x).1 := by
    unfold leeTraza gradosTraza
    dsimp only
    rw [longitudCamino]
    omega
  rw [(mem_filter.mp hx).2] at hle
  change l+1 ≤ a at hle
  omega


/-- La parte abierta oscila con el signo opuesto al de un ciclo de la
misma longitud. La identidad de longitud cero queda fuera. -/
def valorArista (E : MatPaq) (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (z t : ℂ) (i j : Linea) : ℂ :=
  ∑ u ∈ (arista S E B H L i j).claves, (arista S E B H L i j).peso u *
    monomio z t (leeArista S E β δ L i j u)

theorem valorAristaFirma (E : MatPaq) (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (z t : ℂ) (i j : Linea) :
    valorArista S E β δ L z t i j =
      totalPaq (E i j) * t + ∑ l ∈ range L, (-1:ℂ)^l *
        valorCamino S β δ z t (l+1) i j := by
  unfold valorArista
  simp only [arista, unePaq, sum_sigma, sum_range_succ']
  rw [add_comm]
  congr 1
  · change (∑ u ∈ (E i j).claves, (E i j).peso u * monomio z t elemental) = _
    simp [totalPaq, elemental, monomio, gCamino, longitud, sum_mul]
  apply sum_congr rfl
  intro l _
  change (∑ u ∈ (camino S B H (l+1) i j).claves, ((-1:ℂ)^l *
    (camino S B H (l+1) i j).peso u) *
      monomio z t (leeCamino S β δ (l+1) i j u)) = _
  simp only [valorCamino, mul_sum, mul_assoc]

theorem matrizArista (E : MatPaq) (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (z t : ℂ) :
    matrizDe S (valorArista S E β δ L z t) =
      matrizDe S (fun i j => totalPaq (E i j) * t) +
      ∑ l ∈ range L, ((-1:ℂ)^l) •
        ((matrizDe S (valorB β t) * matrizDe S (valorH δ z))^(l+1) * matrizDe S (valorB β t)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  change valorArista S E β δ L z t i j = _ + _
  rw [valorAristaFirma]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [← matrizCamino, Matrix.smul_apply, smul_eq_mul]
  rfl

end
end
end ReinasCorrespondencia
