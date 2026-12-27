import ReinasTercero.DoceValorB

/-! # La parte principal de las doce parejas, tercera parte: los pesos son regulares y sólo hay una esquina mala

El producto de las cuatro masas y el cuadrado del paso son pesos regulares en la región. Todas las parejas de
caras tienen desplazamiento paralelo salvo la de la coordenada larga, que tiene contenido tres. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}

/-! ## 1. Los dos pesos -/

theorem dv_enMuros {k : Fin 4} {F : Cara Bool} (h : F ∈ (redCasilla []).muros) :
    F.trae (dv_sig τ (a k) (b k)) ∈ (dv_red w ε τ a b L).muros :=
  List.mem_flatMap.mpr ⟨k,List.mem_finRange k,List.mem_map.mpr ⟨F,h,rfl⟩⟩

theorem dv_enMallas {k : Fin 4} {F : Cara Bool} (h : F ∈ L) :
    F.trae (dv_sig τ (a k) (b k)) ∈ (dv_red w ε τ a b L).mallas :=
  List.mem_flatMap.mpr ⟨k,List.mem_finRange k,List.mem_map.mpr ⟨F,h,rfl⟩⟩

/-- El producto de las cuatro masas es regular en la región. -/
theorem dv_pesoRegular (h : dv_Llena w a b) (hε : 0 ≤ ε) (hT : Regular (redCasilla L) (tablaZ T)) :
    Regular (dv_red w ε τ a b L) (dv_peso T τ a b) := by
  refine co_regularProd univ (φ := fun k n x => tablaZ T n (dv_ve τ (x 0 + a k * x 2) (x 1 + b k * x 2)))
    fun k _ => ?_
  have := hT.trae (R' := dv_red w ε τ a b L) (dv_sig τ (a k) (b k)) (fun n y hy => ?_)
    (fun s _ => by intro π hπ; cases hπ) (fun F hF => dv_enMuros hF) fun F hF => dv_enMallas hF
  · simpa only [dv_sigVale] using this
  · rw [dv_sigVale,dentroCasilla]
    have e := dv_enTablero h hε hy k
    cases τ
    · exact e
    · exact ⟨e.2,e.1⟩

/-- El peso con que se compara: c (3 s/n)². En la esquina de la coordenada larga vale c salvo O(1/n). -/
def dv_cuad (c : ℝ) (n : ℕ) (x : Fin 3 → ℤ) : ℝ := c * (3 * (x 2 : ℝ)/n)^2

theorem dv_cuadRegular (h : dv_Llena w a b) (hε : 0 ≤ ε) (c : ℝ) :
    Regular (dv_red w ε τ a b L) (dv_cuad c) := by
  have e (y : Fin 3 → ℤ) : lleva (fun _ : Unit => ![0,0,1]) y = fun _ => y 2 := by
    funext u
    simp [lleva,Fin.sum_univ_three]
  have p := posicionRegular.trae (R' := dv_red w ε τ a b L) (fun _ => ![0,0,1]) (fun n y hy => ?_)
    (fun s _ => by intro π hπ; cases hπ) (fun F hF => by cases hF) fun F hF => by cases hF
  · simp only [e] at p
    refine (((p.co_mul p).co_escala (9*c))).co_igual (N := 0) fun n _ _ x _ => ?_
    simp only [dv_cuad,smul_eq_mul]
    ring
  · rw [e,dentroLinea]
    have h1 := dv_caja h hε hy 2
    obtain ⟨h2,h3,h4⟩ := (dv_dentro y).mp hy
    simp only [lineasFis,mem_Ico]
    omega

/-! ## 2. Desplazamientos paralelos -/

theorem dv_licito (s : Fin 3 → ℤ) : (dv_red w ε τ a b L).licito s := by intro π hπ; cases hπ

/-- El desplazamiento que mueve cada casilla lo que se quiera, con el paso quieto. -/
theorem dv_mueve (α β : ℤ) (t : Bool → ℤ) : lleva (dv_sig τ α β) ![t τ,t (!τ),0] = t := by
  rw [dv_sigVale]
  funext q
  cases τ <;> cases q <;> simp [dv_ve]

theorem dv_muroParalelo : ∀ W ∈ (dv_red w ε τ a b L).muros,
    ∃ s, (dv_red w ε τ a b L).licito s ∧ W.sube s = 0 := by
  intro W hW
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hW
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hk
  obtain ⟨t,ht⟩ : ∃ t, F.sube t = 0 := by
    simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => 0,by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 0 else 2,by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 2 else 0,by simp [Cara.sube]⟩
    · exact ⟨fun b => if b then 0 else 2,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 0,by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,by simp [Cara.sube]⟩
  refine ⟨_,dv_licito ![t τ,t (!τ),0],?_⟩
  rw [Cara.traeSube,dv_mueve,ht]

theorem dv_noCero (hL : ∀ W ∈ L, W.c ≠ 0) :
    ∀ W ∈ (dv_red w ε τ a b L).muros ++ (dv_red w ε τ a b L).mallas, W.c ≠ 0 := by
  have key (F : Cara Bool) (hF : F.c ≠ 0) (α β : ℤ) : (F.trae (dv_sig τ α β)).c ≠ 0 := by
    intro e
    refine hF (funext fun q => ?_)
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Cara.trae,dv_sig,Fintype.sum_bool] at e0 e1
    cases τ <;> cases q <;> simp_all
  intro W hW
  rcases List.mem_append.mp hW with h | h
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hk
    refine key F (fun e => ?_) _ _
    have e1 := congrFun e false
    simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at e1
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hk
    exact key F (hL F hF) _ _

/-- Las dos caras de la coordenada larga: su esquina tiene contenido tres. -/
def dv_baja : Cara (Fin 3) := ⟨![1,0,0],0,0⟩
def dv_alta : Cara (Fin 3) := ⟨![-1,0,-3],1,-1⟩

/-- Cinco caras, y sólo una pareja sin desplazamiento paralelo a las dos. -/
theorem dv_carasParalelas (h : dv_Llena w a b) : ∀ F ∈ (dv_red w ε τ a b L).caras,
    ∀ G ∈ (dv_red w ε τ a b L).caras, (∃ s, (dv_red w ε τ a b L).licito s ∧ F.sube s = 0 ∧ G.sube s = 0) ∨
      (F = dv_baja ∧ G = dv_alta) ∨ (F = dv_alta ∧ G = dv_baja) := by
  intro F hF G hG
  have e (c : Fin 3 → ℤ) (p q : ℤ) (s : Fin 3 → ℤ) :
      (⟨c,p,q⟩ : Cara (Fin 3)).sube s = c 0 * s 0 + c 1 * s 1 + c 2 * s 2 + 2 * p := by
    simp only [Cara.sube,Fin.sum_univ_three]
  simp only [dv_red,List.mem_cons,List.not_mem_nil,or_false] at hF hG
  have hw := h.ancho
  rcases hF with rfl | rfl | rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    | (refine Or.inl ⟨![0,0,0],dv_licito _,?_,?_⟩ <;> simp [e]; done)
    | (refine Or.inl ⟨![2,0,0],dv_licito _,?_,?_⟩ <;> simp [e]; done)
    | (refine Or.inl ⟨![0,2,0],dv_licito _,?_,?_⟩ <;> simp [e]; done)
    | (refine Or.inl ⟨![2,2,0],dv_licito _,?_,?_⟩ <;> simp [e]; done)
    | (rcases hw with rfl | rfl
       · refine Or.inl ⟨![0,0,2],dv_licito _,?_,?_⟩ <;> simp [e]
       · refine Or.inl ⟨![0,0,1],dv_licito _,?_,?_⟩ <;> simp [e])

/-- La ley de los desplazamientos paralelos en la región: basta que el peso sea chico en la esquina mala. -/
theorem dv_paralelos (hP : LeyParalelos) (h : dv_Llena w a b) (hε : 0 ≤ ε) (hL : ∀ W ∈ L, W.c ≠ 0)
    {g : ℕ → (Fin 3 → ℤ) → ℝ} (hg : Regular (dv_red w ε τ a b L) g)
    (h1 : EsquinaChica (dv_red w ε τ a b L) 1 g dv_baja dv_alta)
    (h2 : EsquinaChica (dv_red w ε τ a b L) 1 g dv_alta dv_baja) :
    Pares 3 ((dv_red w ε τ a b L).suma 1 g) := by
  refine hP _ 1 g (fun n x _ hx => dv_caja h hε hx) (dv_noCero hL) hg (fun F hF => ?_) dv_muroParalelo
    fun F hF G hG _ => ?_
  · have := dv_carasParalelas (τ := τ) (ε := ε) (L := L) h F hF _ List.mem_cons_self
    simp only [dv_red,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0,0,0],dv_licito _,by simp [Cara.sube,Fin.sum_univ_three]⟩
    · exact ⟨![2,0,0],dv_licito _,by simp [Cara.sube,Fin.sum_univ_three]⟩
    · exact ⟨![0,0,0],dv_licito _,by simp [Cara.sube,Fin.sum_univ_three]⟩
    · exact ⟨![0,2,0],dv_licito _,by simp [Cara.sube,Fin.sum_univ_three]⟩
    · exact ⟨![0,0,0],dv_licito _,by simp [Cara.sube,Fin.sum_univ_three]⟩
  · rcases dv_carasParalelas h F hF G hG with s | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl s
    · exact Or.inr h1
    · exact Or.inr h2

end
end ReinasTercero
#print axioms ReinasTercero.dv_paralelos
