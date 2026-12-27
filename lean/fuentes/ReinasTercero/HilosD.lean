import ReinasTercero.HilosC

/-! # Hilos, parte D: los hilos sin interior y el cruce directo

Un hilo sin interior es una red en los dos extremos. Lo son el producto de un peso en cada extremo (parte E) y
el cruce directo (partes F y G). Aquí van las condiciones que hay que comprobar en los extremos, y su núcleo. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G : Fam}

/-! ## 1. Hilos sin interior -/

/-- Lo que suben los dos extremos en bloque. -/
def hi_bl (F G : Fam) (a b : ℤ) (t : Bool) : ℤ := if t then sigue G a b else sigue F a b

/-- Pasos pares de los dos extremos. -/
def hi_ex (u v : ℤ) (t : Bool) : ℤ := if t then 2*v else 2*u

/-- Dos caras de la red de los extremos se dejan quietas en bloque. -/
def hi_Junto (F G : Fam) (C C' : Cara Bool) : Prop := ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ),
  C.sube (hi_bl F G a b) = 0 ∧ C'.sube (hi_bl F G a b) = 0

def hi_letra (F G : Fam) (R : Red Bool) (p : ℕ → (Bool → ℤ) → ℝ) : Hilo F G where
  Y := Empty
  red := hi_red Sum.inl R
  radio := 2
  peso := fun n x => p n fun t => x (.inl t)
  fila := fun y => y.elim
  columna := fun y => y.elim

/-- La red de los extremos con sus dos rangos. -/
def hi_conRango (F G : Fam) (R : Red Bool) : Red Bool :=
  { R with caras := R.caras ++ rangoCaras F false ++ rangoCaras G true }

theorem hi_conRangoDentro (R : Red Bool) (n : ℕ) (y : Bool → ℤ) : (hi_conRango F G R).dentro n y ↔
    R.dentro n y ∧ y false ∈ lineasFis n F ∧ y true ∈ lineasFis n G := by
  rw [← hi_rango F false n y,← hi_rango G true n y]
  unfold Red.dentro hi_conRango
  simp only [List.forall_mem_append]
  tauto

/-- Lo que hay que comprobar en los extremos para que un hilo sin interior tenga nivel uno. -/
structure hi_Letra (F G : Fam) (R : Red Bool) (p : ℕ → (Bool → ℤ) → ℝ) : Prop where
  regular : Regular (hi_conRango F G R) p
  par : ∀ s : Bool → ℤ, (Oblicua F → (2:ℤ) ∣ s false) → (Oblicua G → (2:ℤ) ∣ s true) → R.licito s
  uno : ∀ C ∈ R.caras, (∀ u, ∃ w, C.sube (hi_ex u w) = 0) ∧ ∀ v, ∃ w, C.sube (hi_ex w v) = 0
  dos : ∀ C ∈ R.caras, ∀ C' ∈ R.caras, Libres C C' → hi_Junto F G C C'
  muros : ∀ W ∈ R.muros, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), W.sube (hi_bl F G a b) = 0
  trans : ∀ W ∈ R.muros ++ R.mallas, ∃ a b : ℤ, co_val W.c (hi_bl F G a b) ≠ 0
  der : (∀ C ∈ R.caras, ∀ C' ∈ rangoCaras G true, Libres C C' → hi_Junto F G C C') ∨
    ∀ n y, R.dentro n y → y false ∈ lineasFis n F → y true ∈ lineasFis n G
  izq : (∀ C ∈ R.caras, ∀ C' ∈ rangoCaras F false, Libres C C' → hi_Junto F G C C') ∨
    ∀ n y, R.dentro n y → y true ∈ lineasFis n G → y false ∈ lineasFis n F

section Letra
variable {R : Red Bool} {p : ℕ → (Bool → ℤ) → ℝ}

theorem hi_letraGlobal (a b : ℤ) : (fun t => (hi_letra F G R p).global a b (.inl t)) = hi_bl F G a b := by
  funext t; cases t <;> rfl

theorem hi_letraLicito (s : Bool ⊕ Empty → ℤ) :
    (hi_letra F G R p).red.licito s ↔ R.licito fun t => s (.inl t) := hi_redLicito Sum.inl R s

theorem hi_letraRangoF {C : Cara (Bool ⊕ Empty)} {F : Fam} {t : Bool} (k : C ∈ rangoCaras F (.inl t)) :
    ∃ C₀ ∈ rangoCaras F t, hi_cara (Sum.inl : Bool → Bool ⊕ Empty) C₀ = C := by
  rw [← hi_rangoCara (Sum.inl : Bool → Bool ⊕ Empty) F t] at k
  exact List.mem_map.mp k

theorem hi_letraBase (h : hi_Letra F G R p) : hi_Base (hi_letra F G R p) := by
  have q0 : hi_S0 (hi_letra F G R p) := fun s _ hF hG => (hi_letraLicito s).mpr (h.par _ hF hG)
  have bq : ∀ a ∈ ({0,2} : Set ℤ), ∀ b ∈ ({0,2} : Set ℤ),
      (hi_letra F G R p).red.licito ((hi_letra F G R p).global a b) := fun a ha b hb => by
    rw [hi_letraLicito,hi_letraGlobal]
    exact h.par _ (fun _ => hi_siguePar F ha hb) fun _ => hi_siguePar G ha hb
  have bl {C C' : Cara Bool} (k : hi_Junto F G C C') :
      hi_Blo (hi_letra F G R p) (hi_Par (hi_cara Sum.inl C) (hi_cara Sum.inl C')) := by
    obtain ⟨a,ha,b,hb,k1,k2⟩ := k
    exact ⟨a,ha,b,hb,bq a ha b hb,by rw [hi_caraSube,hi_letraGlobal]; exact k1,
      by rw [hi_caraSube,hi_letraGlobal]; exact k2⟩
  have lb {C C' : Cara Bool} (k : Libres (hi_cara (Sum.inl : Bool → Bool ⊕ Empty) C) (hi_cara Sum.inl C')) :
      Libres C C' := hi_libres (hi_sg Sum.inl) rfl rfl k
  have cn (u v : ℤ) : (hi_letra F G R p).Con (Sum.elim (hi_ex u v) Empty.elim) u v :=
    ⟨(hi_letraLicito _).mpr (h.par _ (fun _ => dvd_mul_right 2 u) fun _ => dvd_mul_right 2 v),rfl,rfl⟩
  refine ⟨fun n x hn hx v => ?_,?_,q0,bq,fun C hC => ?_,fun C hC C' hC' l => ?_,fun W hW => ?_,
    fun W hW => ?_,?_,?_⟩
  · obtain ⟨_,h1,h2⟩ := (hi_redTDentro (hi_letra F G R p) n x).mp hx
    rcases v with (_ | _) | y
    · exact abs_le.mpr (mem_Icc.mp (cajaLinea hn F h1))
    · exact abs_le.mpr (mem_Icc.mp (cajaLinea hn G h2))
    · exact y.elim
  · refine hi_lee Sum.inl h.regular (fun n y hy => ?_)
      (fun s hs => (hi_letraLicito (F := F) (G := G) (R := R) (p := p) s).mp hs)
      (fun C hC => List.mem_map.mpr ⟨C,hC,rfl⟩) fun C hC => List.mem_map.mpr ⟨C,hC,rfl⟩
    obtain ⟨h0,h1,h2⟩ := (hi_redTDentro (hi_letra F G R p) n y).mp hy
    exact (hi_conRangoDentro R n _).mpr ⟨(hi_redDentro Sum.inl R n y).mp h0,h1,h2⟩
  · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    obtain ⟨k1,k2⟩ := h.uno D hD
    refine ⟨fun u => ?_,fun v => ?_⟩
    · obtain ⟨w,k⟩ := k1 u
      exact ⟨w,_,cn u w,by beta_reduce; rw [hi_caraSube]; exact k⟩
    · obtain ⟨w,k⟩ := k2 v
      exact ⟨w,_,cn w v,by beta_reduce; rw [hi_caraSube]; exact k⟩
  · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    obtain ⟨D',hD',rfl⟩ := List.mem_map.mp hC'
    exact Or.inl (bl (h.dos D hD D' hD' (lb l)))
  · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hW
    obtain ⟨a,ha,b,hb,k⟩ := h.muros D hD
    exact ⟨a,ha,b,hb,by rw [hi_caraSube,hi_letraGlobal]; exact k⟩
  · have k : W ∈ (R.muros ++ R.mallas).map (hi_cara (Sum.inl : Bool → Bool ⊕ Empty)) := by
      rw [List.map_append]; exact hW
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp k
    obtain ⟨a,b,k⟩ := h.trans D hD
    exact ⟨a,b,by rw [hi_caraVal,hi_letraGlobal]; exact k⟩
  · refine h.der.imp (fun k C hC C' hC' l => ?_) fun k n x hx h1 => ?_
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      obtain ⟨D',hD',rfl⟩ := hi_letraRangoF hC'
      exact Or.inl (bl (k D hD D' hD' (lb l)))
    · exact k n _ ((hi_redDentro Sum.inl R n x).mp hx) h1
  · refine h.izq.imp (fun k C hC C' hC' l => ?_) fun k n x hx h1 => ?_
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      obtain ⟨D',hD',rfl⟩ := hi_letraRangoF hC'
      exact Or.inl (bl (k D hD D' hD' (lb l)))
    · exact k n _ ((hi_redDentro Sum.inl R n x).mp hx) h1

/-- El núcleo de un hilo sin interior es su peso en la región. -/
theorem hi_letraValor (n : ℕ) (l m : ℤ) : (hi_letra F G R p).valor n l m =
    if R.dentro n (fun t => if t then m else l) then p n fun t => if t then m else l else 0 := by
  have e : (hi_letra F G R p).valor n l m = (1/(n:ℝ))^Fintype.card Empty *
      ∑ y ∈ cajaT Empty 2 n, if (hi_red (Sum.inl : Bool → Bool ⊕ Empty) R).dentro n (hi_z l m y) then
        p n (fun t => if t then m else l) else 0 := rfl
  have d (y : Empty → ℤ) : (hi_red (Sum.inl : Bool → Bool ⊕ Empty) R).dentro n (hi_z l m y) ↔
      R.dentro n fun t => if t then m else l := hi_redDentro Sum.inl R n _
  rw [e]
  simp only [d]
  have u : cajaT Empty 2 n = {fun y => y.elim} := by
    ext y
    exact ⟨fun _ => mem_singleton.mpr (funext fun a => a.elim),fun _ => enCajaT.mpr fun a => a.elim⟩
  rw [u,sum_singleton,Fintype.card_empty,pow_zero,one_mul]

end Letra

end
end ReinasTercero
