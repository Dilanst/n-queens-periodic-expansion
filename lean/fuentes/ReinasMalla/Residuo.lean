import ReinasMalla.Nucleos
import ReinasMalla.PerfilManso
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # El residuo liso: un núcleo ⟨Φ(x), L Φ(y)⟩ con Φ lisa por tramos es manso del nivel de Φ. Demostrado. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasOperador
noncomputable section
open scoped Classical

/-- Hoja de una línea física, según la paridad de su etiqueta en las oblicuas. -/
def hojaL : Fam → ℤ → Fin 6
  | .R, _ => 0
  | .C, _ => 1
  | .D, v => if v % 2 = 0 then 2 else 3
  | .A, v => if (v+1) % 2 = 0 then 4 else 5

/-- Dos veces el desplazamiento del nodo, en unidades de h. -/
def paso : Fam → ℕ
  | .R => 1
  | .C => 1
  | .D => 0
  | .A => 2

/-- Punto del espacio de líneas que corresponde a una línea física. -/
def nodoL (n : ℕ) (l : Fam × ℤ) : Linea := (hojaL l.1 l.2,((l.2:ℝ)+paso l.1/2)/n)

def imposible : List (Atomo Unit) := [.positivo 0 0 (-1)]

def atomosHoja : Fam → Fin 6 → List (Atomo Unit)
  | .R, i => if i = 0 then [] else imposible
  | .C, i => if i = 1 then [] else imposible
  | .D, i => if i = 2 then [.divide 1 (fun _ => 1) 0 0] else
      if i = 3 then [.divide 1 (fun _ => 1) 0 1] else imposible
  | .A, i => if i = 4 then [.divide 1 (fun _ => 1) 0 1] else
      if i = 5 then [.divide 1 (fun _ => 1) 0 0] else imposible

theorem tablaHojas : (iniZ 0 = 0 ∧ iniZ 1 = 0 ∧ iniZ 2 = -1 ∧ iniZ 3 = -1 ∧ iniZ 4 = 0 ∧ iniZ 5 = 0) ∧
    finZ 0 = 1 ∧ finZ 1 = 1 ∧ finZ 2 = 1 ∧ finZ 3 = 1 ∧ finZ 4 = 2 ∧ finZ 5 = 2 := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> rfl

theorem valeUno (b : ℤ) (n : ℕ) (x : Unit → ℤ) :
    (Atomo.divide 1 (fun _ => 1) 0 b).vale n x ↔ (x () + b) % 2 = 0 := by
  simp only [Atomo.vale,afin,univ_unique,sum_singleton,one_mul,zero_mul,add_zero]
  exact Int.dvd_iff_emod_eq_zero

theorem valeHoja (F : Fam) (i : Fin 6) (n : ℕ) (x : Unit → ℤ) :
    (∀ a ∈ atomosHoja F i, a.vale n x) ↔ hojaL F (x ()) = i := by
  have no : ¬ ∀ a ∈ imposible, a.vale n x := fun h => by
    have := h _ (List.mem_singleton.mpr rfl)
    simp [Atomo.vale,afin] at this
  have si (b : ℤ) : (∀ a ∈ [Atomo.divide 1 (fun _ : Unit => 1) 0 b], a.vale n x) ↔ (x () + b) % 2 = 0 := by
    rw [List.forall_mem_singleton,valeUno]
  have vacio : ∀ a ∈ ([] : List (Atomo Unit)), a.vale n x := fun _ h => absurd h List.not_mem_nil
  cases F
  · rw [show hojaL .R (x ()) = 0 from rfl]
    fin_cases i
    · exact iff_of_true vacio rfl
    all_goals exact iff_of_false no (by decide)
  · rw [show hojaL .C (x ()) = 1 from rfl]
    fin_cases i
    · exact iff_of_false no (by decide)
    · exact iff_of_true vacio rfl
    all_goals exact iff_of_false no (by decide)
  · have h0 := si 0
    have h1 := si 1
    rw [add_zero] at h0
    by_cases h : x () % 2 = 0
    · rw [show hojaL .D (x ()) = 2 from if_pos h]
      fin_cases i
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_true (h0.mpr h) rfl
      · exact iff_of_false (fun a => by have := h1.mp a; omega) (by decide)
      all_goals exact iff_of_false no (by decide)
    · rw [show hojaL .D (x ()) = 3 from if_neg h]
      fin_cases i
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_false (fun a => h (h0.mp a)) (by decide)
      · exact iff_of_true (h1.mpr (by omega)) rfl
      all_goals exact iff_of_false no (by decide)
  · have h0 := si 0
    have h1 := si 1
    rw [add_zero] at h0
    by_cases h : (x () + 1) % 2 = 0
    · rw [show hojaL .A (x ()) = 4 from if_pos h]
      fin_cases i
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_true (h1.mpr h) rfl
      · exact iff_of_false (fun a => by have := h0.mp a; omega) (by decide)
    · rw [show hojaL .A (x ()) = 5 from if_neg h]
      fin_cases i
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_false no (by decide)
      · exact iff_of_false (fun a => h (h1.mp a)) (by decide)
      · exact iff_of_true (h0.mpr (by omega)) rfl

theorem rangoNodo {F : Fam} {n : ℕ} (hn : 0 < n) {v : ℤ} (hv : v ∈ lineasFis n F) :
    (iniZ (hojaL F v):ℝ) ≤ ((v:ℝ)+paso F/2)/n ∧ ((v:ℝ)+paso F/2)/n < finZ (hojaL F v) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨a0,a1,a2,a3,a4,a5⟩,b0,b1,b2,b3,b4,b5⟩ := tablaHojas
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  cases F
  · have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ)+1 ≤ n := by exact_mod_cast h.2
    simp only [hojaL,paso,a0,b0]; push_cast; constructor <;> linarith
  · have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ)+1 ≤ n := by exact_mod_cast h.2
    simp only [hojaL,paso,a1,b1]; push_cast; constructor <;> linarith
  · have h := mem_Ioo.mp hv
    have h1 : -(n:ℝ) < v := by exact_mod_cast h.1
    have h2 : (v:ℝ) < n := by exact_mod_cast h.2
    simp only [hojaL,paso]
    split_ifs <;> simp only [a2,a3,b2,b3] <;> push_cast <;> constructor <;> linarith
  · have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ) < 2*n-1 := by exact_mod_cast h.2
    simp only [hojaL,paso]
    split_ifs <;> simp only [a4,a5,b4,b5] <;> push_cast <;> constructor <;> linarith

/-- Indicador de hoja y tramo. -/
def marcaT (F : Fam) (S : ℕ) (j : Fin 6 × ℤ) (n : ℕ) (x : Unit → ℤ) : ℝ :=
  (if ∀ a ∈ atomosHoja F j.1, a.vale n x then 1 else 0) *
    if ∀ a ∈ atomosTramo S (paso F) j.2, a.vale n x then 1 else 0

def tramosT (S : ℕ) : Finset (Fin 6 × ℤ) :=
  univ.biUnion fun i => (Ico (iniZ i*12^S) (finZ i*12^S)).image fun k => (i,k)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ℕ} {Φ : Linea → E}

/-- Φ en una línea física es la suma de sus tramos. -/
theorem abreNodo {g : Fin 6 × ℤ → ℝ → E} (he : ∀ i k, iniZ i*12^S ≤ k → k+1 ≤ finZ i*12^S → ∀ s : ℝ,
    (k:ℝ) ≤ 12^S*s → 12^S*s < k+1 → Φ (i,s) = g (i,k) s) {F : Fam} {n : ℕ} (hn : 0 < n) {v : ℤ}
    (hv : v ∈ lineasFis n F) : Φ (nodoL n (F,v)) =
      ∑ j ∈ tramosT S, marcaT F S j n (fun _ => v) • g j (((v:ℝ)+paso F/2)/n) := by
  obtain ⟨h1,h2⟩ := rangoNodo hn hv
  unfold tramosT
  rw [sum_biUnion]
  · rw [sum_eq_single (hojaL F v)]
    · rw [sum_image fun a _ b _ h => (Prod.mk.inj h).2]
      refine (sumaTramos (he (hojaL F v)) h1 h2).trans (sum_congr rfl fun k _ => ?_)
      unfold marcaT
      have h0 : ∀ a ∈ atomosHoja F (hojaL F v), a.vale n fun _ => v := (valeHoja F _ n fun _ => v).mpr rfl
      dsimp only
      rw [if_pos h0,one_mul,if_congr (valeTramo S (paso F) k hn fun _ => v) rfl rfl]
      split_ifs <;> simp
    · intro i _ hi
      refine sum_eq_zero fun j hj => ?_
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      unfold marcaT
      rw [if_neg fun h => hi ((valeHoja F i n _).mp h).symm,zero_mul,zero_smul]
    · exact fun h => absurd (mem_univ _) h
  · intro i _ i' _ h
    refine disjoint_left.mpr fun j h1 h2 => h ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,e⟩ := mem_image.mp h2
    exact (Prod.mk.inj e).1.symm

theorem mansaMarca (F : Fam) (j : Fin 6 × ℤ) (b : Bool) :
    MansaS S fun n (x : Bool → ℤ) => marcaT F S j n (fun _ => x b) :=
  ((mansaRegion (atomosHoja F j.1)).por (mansaRegion (atomosTramo S (paso F) j.2))).renombra fun _ => b

/-- El núcleo ⟨Φ(x), L Φ(y)⟩ en las líneas físicas. -/
theorem mansaPar (L : E →L[ℝ] E) (hΦ : ∀ i k, iniZ i*12^S ≤ k → k+1 ≤ finZ i*12^S → ∃ g : ℝ → E,
    ContDiff ℝ (S:ℕ∞) g ∧ ∀ s : ℝ, (k:ℝ) ≤ 12^S*s → 12^S*s ≤ k+1 → Φ (i,s) = g s) :
    NM S fun n => Matrix.of fun a b => innerₗ E (Φ (nodoL n a.val)) (L (Φ (nodoL n b.val))) := by
  have ex (j : Fin 6 × ℤ) : ∃ g : ℝ → E, ContDiff ℝ (S:ℕ∞) g ∧ (iniZ j.1*12^S ≤ j.2 → j.2+1 ≤ finZ j.1*12^S →
      ∀ s : ℝ, (j.2:ℝ) ≤ 12^S*s → 12^S*s < j.2+1 → Φ (j.1,s) = g s) := by
    by_cases h : iniZ j.1*12^S ≤ j.2 ∧ j.2+1 ≤ finZ j.1*12^S
    · obtain ⟨g,hg,he⟩ := hΦ j.1 j.2 h.1 h.2
      exact ⟨g,hg,fun _ _ s h1 h2 => he s h1 h2.le⟩
    · exact ⟨fun _ => 0,contDiff_const,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose g hg he using ex
  intro F F'
  let G (j j' : Fin 6 × ℤ) (z : ℝ × (Bool → ℝ)) : ℝ :=
    innerₗ E (g j (z.2 false + (paso F:ℝ)/2*z.1)) (L (g j' (z.2 true + (paso F':ℝ)/2*z.1)))
  have hG (j j') : ContDiff ℝ (S:ℕ∞) (G j j') := by
    have h (b : Bool) (c : ℝ) : ContDiff ℝ (S:ℕ∞) fun z : ℝ × (Bool → ℝ) => z.2 b + c*z.1 :=
      ((contDiff_apply ℝ ℝ b).comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
    exact ((hg j).comp (h false _)).inner ℝ (L.contDiff.comp ((hg j').comp (h true _)))
  have hd : MansaS S (dosLineas F F') := by
    refine MansaS.por ?_ ?_
    · exact (mansaRegion (atomosLinea F false)).igual fun n _ x => if_congr (valeLinea F false n x).symm rfl rfl
    · exact (mansaRegion (atomosLinea F' true)).igual fun n _ x => if_congr (valeLinea F' true n x).symm rfl rfl
  have hs : MansaS S fun n (x : Bool → ℤ) => dosLineas F F' n x * ∑ j ∈ tramosT S, ∑ j' ∈ tramosT S,
      marcaT F S j n (fun _ => x false) * marcaT F' S j' n (fun _ => x true) * G j j' (punto n x) :=
    hd.por (MansaS.suma _ fun j _ => MansaS.suma _ fun j' _ =>
      ((mansaMarca F j false).por (mansaMarca F' j' true)).por (mansaPeso (hG j j')))
  refine hs.igual fun n hn x => ?_
  have hnz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e (b : Bool) (c : ℝ) : (punto n x).2 b + c/2*(punto n x).1 = ((x b:ℝ)+c/2)/n := by
    simp only [punto]; field_simp; ring
  rw [nucleoZ_de]
  split_ifs with h
  · rw [dosUno h,one_mul,Matrix.of_apply]
    dsimp only
    rw [abreNodo (fun i k => he (i,k)) hn h.1,abreNodo (fun i k => he (i,k)) hn h.2]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,G,e]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    ring
  · rw [dosCero h,zero_mul]

end
end ReinasMalla
