import ReinasTercero.MargenE

/-! # `LeySumaLineas`: la suma de un vector regular en las líneas de una familia y una paridad

Es el lema general sin etiquetas de fuera: la única etiqueta es la línea. Los pasos paralelos son pares: 0 y 2
en los ejes, −2, 0 y 2 en las diferencias, y 0, 2 y 4 en las sumas. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

/-! ## 1. La red de una sola etiqueta -/

/-- Forma α q + a n + b en una sola etiqueta. -/
def mg_o (α a b : ℤ) : Cara (Option Empty) := ⟨fun _ => α,a,b⟩

theorem mg_oSola : (default : Option Empty) = none := rfl

theorem mg_oEn (α a b : ℤ) (n : ℕ) (y : Option Empty → ℤ) : (mg_o α a b).en n y = α*y none + a*n + b := by
  simp [Cara.en,afin,mg_o,mg_oSola]

theorem mg_oSube (α a b : ℤ) (s : Option Empty → ℤ) : (mg_o α a b).sube s = α*s none + 2*a := by
  simp [Cara.sube,mg_o,mg_oSola]

def mg_oCaras : Fam → List (Cara (Option Empty))
  | .R => [mg_o 1 0 0,mg_o (-1) 1 (-1)]
  | .C => [mg_o 1 0 0,mg_o (-1) 1 (-1)]
  | .D => [mg_o 1 1 (-1),mg_o (-1) 1 (-1)]
  | .A => [mg_o 1 0 0,mg_o (-1) 2 (-2)]

def mg_oMuros : Fam → List (Cara (Option Empty))
  | .D => [mg_o 1 0 0,mg_o 1 (-1) 0,mg_o 1 1 0]
  | .A => [mg_o 1 (-1) 1,mg_o 1 0 0,mg_o 1 (-2) 2]
  | _ => []

/-- La etiqueta de la línea, leída como etiqueta interior. -/
def mg_oLee : Unit → Option Empty → ℤ := fun _ _ => 1

theorem mg_oLleva (y : Option Empty → ℤ) : lleva mg_oLee y = fun _ => y none := by
  funext v; simp [lleva,mg_oLee,mg_oSola]

def mg_oRed (F : Fam) (e : ℤ) (mallas : List (Cara Unit)) : Red (Option Empty) :=
  ⟨mg_oCaras F,if Oblicua F then [(fun _ => 1,e)] else [],mg_oMuros F,mallas.map (Cara.trae mg_oLee)⟩

theorem mg_oDentro (F : Fam) (e : ℤ) (mallas : List (Cara Unit)) (n : ℕ) (y : Option Empty → ℤ) :
    (mg_oRed F e mallas).dentro n y ↔ y none ∈ lineasFis n F ∧ (Oblicua F → (2:ℤ) ∣ y none + e) := by
  refine and_congr ?_ ?_
  · cases F <;> simp only [mg_oRed,mg_oCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,mg_oEn,lineasFis,mem_Ico,mem_Ioo] <;> omega
  · by_cases h : Oblicua F <;> simp [mg_oRed,h,mg_oSola]

theorem mg_oDentroVieja (F : Fam) (e : ℤ) (mallas : List (Cara Unit)) (n : ℕ) (x : Unit → ℤ) :
    (redLineaPar F e mallas).dentro n x ↔ x () ∈ lineasFis n F ∧ (Oblicua F → (2:ℤ) ∣ x () + e) := by
  refine and_congr ?_ ?_
  · cases F <;>
    · simp only [redLineaPar,rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
        and_true,Cara.en,afin,univ_unique,sum_singleton,lineasFis,mem_Ico,mem_Ioo]
      have u : (default : Unit) = () := rfl
      simp only [u,Pi.single_eq_same]
      generalize x () = y
      omega
  · by_cases h : Oblicua F <;> simp [redLineaPar,h]

theorem mg_oLicito (F : Fam) (e : ℤ) (mallas : List (Cara Unit)) (s : Option Empty → ℤ) :
    (mg_oRed F e mallas).licito s ↔ (Oblicua F → (2:ℤ) ∣ s none) := by
  by_cases h : Oblicua F <;> simp [mg_oRed,Red.licito,h,mg_oSola]

theorem mg_oMuro (F : Fam) : (rangoMuros F ()).map (Cara.trae mg_oLee) = mg_oMuros F := by
  cases F <;> simp [rangoMuros,mg_oMuros,Cara.trae,mg_oLee,mg_o]

theorem mg_oRegular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Fam} {e : ℤ}
    {mallas : List (Cara Unit)} {g : ℕ → (Unit → ℤ) → E} (hg : Regular (redLineaPar F e mallas) g) :
    Regular (mg_oRed F e mallas) fun n y => g n fun _ => y none := by
  have := hg.trae (R' := mg_oRed F e mallas) mg_oLee (fun n y h => ?_) (fun s h => ?_) (fun G hG => ?_)
    fun G hG => List.mem_map.mpr ⟨G,hG,rfl⟩
  · simpa only [mg_oLleva] using this
  · rw [mg_oDentroVieja,mg_oLleva]; exact (mg_oDentro F e mallas n y).mp h
  · rw [mg_oLleva]
    rw [mg_oLicito] at h
    by_cases ho : Oblicua F
    · simpa [redLineaPar,Red.licito,ho] using h ho
    · simp [redLineaPar,Red.licito,ho]
  · show _ ∈ mg_oMuros F
    rw [← mg_oMuro]
    exact List.mem_map.mpr ⟨G,hG,rfl⟩

/-! ## 2. Los datos del lema general -/

/-- Los pasos paralelos a los dos extremos de cada familia. -/
def mg_oBajo : Fam → ℤ
  | .D => -2
  | _ => 0

def mg_oAlto : Fam → ℤ
  | .A => 4
  | _ => 2

theorem mg_oDatos (F : Fam) (e : ℤ) {mallas : List (Cara Unit)} (hm : ∀ W ∈ mallas, W.c ≠ 0) :
    mg_Datos (mg_oRed F e mallas) (⟨[],[],[],[]⟩ : Red Empty) 2 where
  caja n y hn h := by
    have := ((mg_oDentro F e mallas n y).mp h).1
    rw [abs_le]
    cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at this <;> push_cast <;> constructor <;> omega
  quietas G hG h0 := by
    exfalso
    cases F <;> simp only [mg_oRed,mg_oCaras,List.mem_cons,List.not_mem_nil,or_false] at hG <;>
      rcases hG with rfl | rfl <;> simp [mg_o] at h0
  licito s _ := (mg_oLicito F e mallas _).mpr fun _ => dvd_zero _
  paralelo G hG _ := by
    have key (p : ℤ) (hp : (2:ℤ) ∣ p) (h : G.sube (pon p fun _ => 0) = 0) :
        ∃ p, (mg_oRed F e mallas).licito (pon p fun _ => 0) ∧ G.sube (pon p fun _ => 0) = 0 :=
      ⟨p,(mg_oLicito F e mallas _).mpr fun _ => hp,h⟩
    cases F <;> simp only [mg_oRed,mg_oCaras,mg_oMuros,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at hG
    · rcases hG with rfl | rfl
      · exact key 0 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 2 (by decide) (by rw [mg_oSube]; rfl)
    · rcases hG with rfl | rfl
      · exact key 0 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 2 (by decide) (by rw [mg_oSube]; rfl)
    · rcases hG with (rfl | rfl) | rfl | rfl | rfl
      · exact key (-2) (by decide) (by rw [mg_oSube]; rfl)
      · exact key 2 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 0 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 2 (by decide) (by rw [mg_oSube]; rfl)
      · exact key (-2) (by decide) (by rw [mg_oSube]; rfl)
    · rcases hG with (rfl | rfl) | rfl | rfl | rfl
      · exact key 0 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 4 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 2 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 0 (by decide) (by rw [mg_oSube]; rfl)
      · exact key 4 (by decide) (by rw [mg_oSube]; rfl)
  muros G hG h0 := by
    exfalso
    cases F <;> simp only [mg_oRed,mg_oMuros,List.mem_cons,List.not_mem_nil,or_false] at hG <;>
      rcases hG with rfl | rfl | rfl <;> simp [mg_o] at h0
  mallas G hG h0 := by
    exfalso
    obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hG
    refine hm W hW (funext fun u => ?_)
    simpa [Cara.trae,mg_oLee] using h0
  cruces G _ G' _ h := absurd (Subsingleton.elim _ _) h
  extremos B := by
    refine ⟨4,fun Q => ⟨0,2*Q+3,fun n hn x s t _ _ _ _ _ _ => ⟨mg_oBajo F,mg_oAlto F,?_,?_,?_,?_,?_⟩⟩⟩
    · cases F <;> decide
    · cases F <;> decide
    · refine (mg_oLicito F e mallas _).mpr fun _ => ?_
      show (2:ℤ) ∣ mg_oBajo F
      cases F <;> decide
    · refine (mg_oLicito F e mallas _).mpr fun _ => ?_
      show (2:ℤ) ∣ mg_oAlto F
      cases F <;> decide
    · intro q _
      have u (p : ℤ) (z : Empty → ℤ) : pon p z none = p := rfl
      cases F <;> simp only [mg_oRed,mg_oCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
        and_true,mg_oEn,mg_oSube,u,mg_oBajo,mg_oAlto] <;> omega

/-- LEY. La suma normalizada en las líneas de una familia y una paridad sólo ve la paridad de n. -/
theorem leySumaLineas : LeySumaLineas := by
  intro E _ _ F e mallas g hm hg
  have h := mg_general (mg_oDatos F e hm) (mg_oRegular hg)
  refine (congrArg _ (funext fun n => funext fun x => ?_)).mp h
  congr 1
  unfold mg_S
  have s : Function.support (fun q : ℤ =>
      mg_H (mg_oRed F e mallas) (fun n y => g n fun _ => y none) n (pon q x)) ⊆ lineasFis n F := fun q hq => by
    by_contra h
    exact hq (mg_H0 fun hd => h ((mg_oDentro F e mallas n _).mp hd).1)
  rw [finsum_eq_sum_of_support_subset _ s]
  refine sum_congr rfl fun q hq => ?_
  unfold mg_H
  exact if_congr ((mg_oDentro F e mallas n _).trans (and_iff_right hq)) rfl rfl

end
end ReinasTercero
#print axioms ReinasTercero.leySumaLineas
