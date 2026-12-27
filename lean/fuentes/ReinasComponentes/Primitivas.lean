import ReinasComponentes.Fisica
namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}


/-- Sólo se invierte el fondo sin marca, en el rectángulo que se compara. -/
def inversoFin (Y : Serie2) (l : ℕ) : Dos :=
  ∑ j ∈ range l, (1 - dos Y)^j

theorem invFinExacto (Y : Serie2) (l : ℕ) :
    dos Y * inversoFin Y l = 1 - (1 - dos Y)^l := by
  induction l with
  | zero => simp [inversoFin]
  | succ l ih =>
    unfold inversoFin at *
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem invFinCerca (h : Y 0 0 = 1) (N G : ℕ) :
    Cerca N G (dos Y * inversoFin Y (N+3*G)) 1 := by
  have hu : Piso 1 (1 - dos Y) := by
    intro a g hg
    have ha : a = 0 := by omega
    have gz : g = 0 := by omega
    rw [ha,gz,ReinasUnica.leeResta,leeDos,h,leeUno,if_pos ⟨rfl,rfl⟩,sub_self]
  rw [invFinExacto]
  intro a ha g hg
  rw [ReinasUnica.leeResta, hu.pot (N+3*G) a g (by omega),sub_zero]

theorem derecha {X W F D : Dos} (h : Cerca N G (W*D) 1) :
    Cerca N G X (F*W) ↔ Cerca N G (X*D) F := by
  have m (P : Dos) : Cerca N G (P*W*D) P := by
    have z := h.por P
    rwa [mul_comm (W*D) P, ← mul_assoc, one_mul] at z
  constructor
  · exact fun e => (e.por D).trans (m F)
  · intro e
    have k := e.por W
    rw [mul_assoc X, mul_comm D W, ← mul_assoc] at k
    exact (m X).sim.trans k

theorem insertaSerie :
    Inserta N G A Y ↔ Cerca N G (dz (dos Y)) (dz A * dos Y) := by
  simp only [Inserta,Cerca,leeD,leePorD,leeDos,estrella]

theorem uneSerie :
    Une N G B Y Z ↔ Cerca (N+1) G (dos Z) (B * dos Y) := by
  simp only [Une,Cerca,Nat.lt_succ_iff,leeDos,leePor,prodZ,estrella]

/-- Primero extraer la masa conexa. Se elimina el mismo fondo en ambos cocientes. -/
def aisladoU (Y : Serie2) (l : ℕ) := dz (dos Y) * inversoFin Y l
def aisladoV (Y Z : Serie2) (l : ℕ) := dos Z * inversoFin Y l

theorem dosPrimitivas (h : Y 0 0 = 1) :
    (Inserta N G A Y ∧ Une N G B Y Z) ↔
      Cerca N G (aisladoU Y (N+1+3*G)) (dz A) ∧
      Cerca (N+1) G (aisladoV Y Z (N+1+3*G)) B := by
  have e := invFinCerca h (N+1) G
  rw [insertaSerie,uneSerie,derecha e.baja,derecha e]
  rfl

theorem gradoCeroV (b : Serie2) (l a : ℕ) :
    lee (aisladoV (fondoW b) (marcaWick b) l) a 0 = 0 := by
  simp [aisladoV,leePor,estrella,leeDos,marcaCero]

theorem cotejoAislado (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (N G : ℕ) :
    let b := bruta U L x (accion U x) (cuentaFila R) r
    ReinasUnica.Canon.cotejo M U L R C x r N G ↔
      Cerca N G (aisladoU (fondoW b) (N+1+3*G)) (dz (serieU M (N+3*G))) ∧
      Cerca (N+1) G (aisladoV (fondoW b) (marcaWick b) (N+1+3*G)) (serieV M (N+3*G)) := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  refine Iff.trans (cotejoBruto M H hx r N G) ?_
  exact dosPrimitivas ((sinCero H hp hx r 0).trans (brutoInicial 0))

theorem marcaNecesaria (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (hc : ReinasUnica.Canon.cotejo M U L R C x r N G) (ha : a ≤ N) :
    lee (serieV M (N+3*G)) a 0 = 0 := by
  have hf := (cotejoAislado M H hx r N G).mp hc
  exact (hf.2 a (Nat.lt_succ_of_le ha) 0 (Nat.zero_le _)).symm.trans (gradoCeroV _ _ _)

/-- La longitud de la suma geométrica se puede escoger en cada coeficiente,
    independientemente del orden de los demás. -/
theorem invEstable (h : Y 0 0 = 1) {l : ℕ} (hl : N+3*G ≤ l) :
    Cerca N G (inversoFin Y l) (inversoFin Y (N+3*G)) := by
  have hu : Piso 1 (1 - dos Y) := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    rw [hi,hj,ReinasUnica.leeResta,leeDos,h,leeUno,if_pos ⟨rfl,rfl⟩,sub_self]
  have hm : Cerca N G (dos Y * inversoFin Y l) 1 := by
    rw [invFinExacto]
    intro a ha g hg
    rw [ReinasUnica.leeResta,hu.pot l a g (by omega),sub_zero]
  have hn := (invFinCerca h N G).por (inversoFin Y l)
  have hp := hm.por (inversoFin Y (N+3*G))
  rw [mul_assoc,mul_comm (inversoFin Y (N+3*G)),← mul_assoc,one_mul] at hn
  rw [one_mul] at hp
  exact hn.sim.trans hp

theorem filaInversa (h : Y 0 0 = 1) (P : Dos) {l : ℕ} (hl : a+1+3*g ≤ l) :
    lee (P * inversoFin Y l) a g = lee (P * inversoFin Y (a+1+3*g)) a g := by
  rw [mul_comm P,mul_comm P]
  exact ((invEstable (N:=a+1) (G:=g) h hl).por P) a (by omega) g (le_refl _)
end
end ReinasComponentes
