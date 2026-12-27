import ReinasTercero.MargenE

/-! # `LeyMargen`: el margen normalizado de una tabla regular es un vector de líneas regular

La casilla se lee en la línea ℓ (etiqueta de fuera) y en la etiqueta q de la suma, como en `ma_Casilla`: en una
fila q es la columna; en una columna, la fila; en una diferencia, r = ℓ + q y c = q; en una suma, r = ℓ − q y
c = q. Lo único propio de cada familia son las listas de caras y muros y los dos pasos de q. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

/-! ## 1. Formas en la línea y en la etiqueta de la suma -/

/-- Fila (`false`) y columna (`true`) como formas de q (`none`) y de ℓ (`some ()`). -/
def mg_lee : Fam → Bool → Option Unit → ℤ
  | .R => fun b => if b then pon 1 (fun _ => 0) else pon 0 fun _ => 1
  | .C => fun b => if b then pon 0 (fun _ => 1) else pon 1 fun _ => 0
  | .D => fun b => if b then pon 1 (fun _ => 0) else pon 1 fun _ => 1
  | .A => fun b => if b then pon 1 (fun _ => 0) else pon (-1) fun _ => 1

theorem mg_llevaLee (F : Fam) (q : ℤ) (x : Unit → ℤ) : lleva (mg_lee F) (pon q x) = ma_Casilla F (x ()) q := by
  funext b
  cases F <;> cases b <;> simp [lleva,mg_lee,ma_Casilla,Fintype.sum_option,pon] <;> ring

theorem mg_ponEta {V : Type} (y : Option V → ℤ) : pon (y none) (fun v => y (some v)) = y := by
  funext v; cases v <;> rfl

/-- Forma α q + β ℓ + a n + b. -/
def mg_p (α β a b : ℤ) : Cara (Option Unit) := ⟨pon α fun _ => β,a,b⟩

/-- Forma β ℓ + a n + b. -/
def mg_u (β a b : ℤ) : Cara Unit := ⟨fun _ => β,a,b⟩

theorem mg_pEn (α β a b : ℤ) (n : ℕ) (q : ℤ) (x : Unit → ℤ) :
    (mg_p α β a b).en n (pon q x) = α*q + β*x () + a*n + b := by
  simp [Cara.en,afin,mg_p,Fintype.sum_option,pon]

theorem mg_pSube (α β a b p : ℤ) (s : Unit → ℤ) : (mg_p α β a b).sube (pon p s) = α*p + β*s () + 2*a := by
  simp [Cara.sube,mg_p,Fintype.sum_option,pon]

theorem mg_pInterior (α β a b : ℤ) : (mg_p α β a b).c none = α := rfl
theorem mg_pRes (α β a b : ℤ) : mg_res (mg_p α β a b) = mg_u β a b := rfl

theorem mg_uEn (β a b : ℤ) (n : ℕ) (x : Unit → ℤ) : (mg_u β a b).en n x = β*x () + a*n + b := by
  simp [Cara.en,afin,mg_u]

theorem mg_uSube (β a b : ℤ) (s : Unit → ℤ) : (mg_u β a b).sube s = β*s () + 2*a := by simp [Cara.sube,mg_u]

/-- Fila ≥ 0, fila ≤ n − 1, columna ≥ 0 y columna ≤ n − 1. -/
def mg_pCaras : Fam → List (Cara (Option Unit))
  | .R => [mg_p 0 1 0 0,mg_p 0 (-1) 1 (-1),mg_p 1 0 0 0,mg_p (-1) 0 1 (-1)]
  | .C => [mg_p 1 0 0 0,mg_p (-1) 0 1 (-1),mg_p 0 1 0 0,mg_p 0 (-1) 1 (-1)]
  | .D => [mg_p 1 1 0 0,mg_p (-1) (-1) 1 (-1),mg_p 1 0 0 0,mg_p (-1) 0 1 (-1)]
  | .A => [mg_p (-1) 1 0 0,mg_p 1 (-1) 1 (-1),mg_p 1 0 0 0,mg_p (-1) 0 1 (-1)]

/-- Los seis muros: las diferencias 0, n y −n, y las sumas n − 1, 0 y 2n − 2. -/
def mg_pMuros : Fam → List (Cara (Option Unit))
  | .R => [mg_p (-1) 1 0 0,mg_p (-1) 1 (-1) 0,mg_p (-1) 1 1 0,mg_p 1 1 (-1) 1,mg_p 1 1 0 0,mg_p 1 1 (-2) 2]
  | .C => [mg_p 1 (-1) 0 0,mg_p 1 (-1) (-1) 0,mg_p 1 (-1) 1 0,mg_p 1 1 (-1) 1,mg_p 1 1 0 0,mg_p 1 1 (-2) 2]
  | .D => [mg_p 0 1 0 0,mg_p 0 1 (-1) 0,mg_p 0 1 1 0,mg_p 2 1 (-1) 1,mg_p 2 1 0 0,mg_p 2 1 (-2) 2]
  | .A => [mg_p (-2) 1 0 0,mg_p (-2) 1 (-1) 0,mg_p (-2) 1 1 0,mg_p 0 1 (-1) 1,mg_p 0 1 0 0,mg_p 0 1 (-2) 2]

/-- Forma u r + v c + a n + b de la casilla. -/
def mg_b (u v a b : ℤ) : Cara Bool := ⟨fun i => if i then v else u,a,b⟩

theorem mg_casCaras (mallas : List (Cara Bool)) : (redCasilla mallas).caras =
    [mg_b 1 0 0 0,mg_b (-1) 0 1 (-1),mg_b 0 1 0 0,mg_b 0 (-1) 1 (-1)] := by
  have h1 : (-(fun b : Bool => if b then (0:ℤ) else 1)) = fun i => if i then 0 else -1 := by
    funext i; cases i <;> rfl
  have h2 : (-(fun b : Bool => if b then (1:ℤ) else 0)) = fun i => if i then -1 else 0 := by
    funext i; cases i <;> rfl
  simp only [redCasilla,mg_b,h1,h2]

theorem mg_casMuros (mallas : List (Cara Bool)) : (redCasilla mallas).muros =
    [mg_b 1 (-1) 0 0,mg_b 1 (-1) (-1) 0,mg_b 1 (-1) 1 0,mg_b 1 1 (-1) 1,mg_b 1 1 0 0,mg_b 1 1 (-2) 2] := by
  have h1 : ((fun b : Bool => if b then (0:ℤ) else 1) - fun b : Bool => if b then (1:ℤ) else 0) =
      fun i => if i then -1 else 1 := by funext i; cases i <;> rfl
  have h2 : ((fun b : Bool => if b then (0:ℤ) else 1) + fun b : Bool => if b then (1:ℤ) else 0) =
      fun i => if i then 1 else 1 := by funext i; cases i <;> rfl
  simp only [redCasilla,mg_b,h1,h2]

theorem mg_traeB (F : Fam) (u v a b : ℤ) : (mg_b u v a b).trae (mg_lee F) = match F with
    | .R => mg_p v u a b
    | .C => mg_p u v a b
    | .D => mg_p (u+v) u a b
    | .A => mg_p (v-u) u a b := by
  have e {c c' : Option Unit → ℤ} (h : c none = c' none) (h' : c (some ()) = c' (some ())) :
      (⟨c,a,b⟩ : Cara (Option Unit)) = ⟨c',a,b⟩ := by
    congr 1; funext w; rcases w with _ | ⟨⟩ <;> assumption
  cases F <;> refine e ?_ ?_ <;> simp [mg_b,mg_lee,pon] <;> ring

theorem mg_traeCaras (F : Fam) (mallas : List (Cara Bool)) :
    (redCasilla mallas).caras.map (Cara.trae (mg_lee F)) = mg_pCaras F := by
  rw [mg_casCaras]
  cases F <;> simp only [List.map_cons,List.map_nil,mg_traeB,mg_pCaras] <;> norm_num

theorem mg_traeMuros (F : Fam) (mallas : List (Cara Bool)) :
    (redCasilla mallas).muros.map (Cara.trae (mg_lee F)) = mg_pMuros F := by
  rw [mg_casMuros]
  cases F <;> simp only [List.map_cons,List.map_nil,mg_traeB,mg_pMuros] <;> norm_num

/-- La red de la casilla en las etiquetas ℓ y q. -/
def mg_pRed (F : Fam) (mallas : List (Cara Bool)) : Red (Option Unit) :=
  ⟨mg_pCaras F,[],mg_pMuros F,mallas.map (Cara.trae (mg_lee F))⟩

theorem mg_pDentro (F : Fam) (mallas : List (Cara Bool)) (n : ℕ) (q : ℤ) (x : Unit → ℤ) :
    (mg_pRed F mallas).dentro n (pon q x) ↔
      (0 ≤ ma_Casilla F (x ()) q false ∧ ma_Casilla F (x ()) q false < n) ∧
      0 ≤ ma_Casilla F (x ()) q true ∧ ma_Casilla F (x ()) q true < n := by
  unfold Red.dentro
  rw [and_iff_left (by intro π hπ; cases hπ)]
  cases F <;> simp only [mg_pRed,mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,mg_pEn,ma_Casilla,Bool.false_eq_true,if_false,if_true] <;> omega

theorem mg_pRegular {T : ∀ n, Fin n → Fin n → ℝ} {mallas : List (Cara Bool)}
    (h : Regular (redCasilla mallas) (tablaZ T)) (F : Fam) :
    Regular (mg_pRed F mallas) fun n y => tablaZ T n (lleva (mg_lee F) y) := by
  refine h.trae (mg_lee F) (fun n y hd => ⟨fun G hG => ?_,by intro π hπ; cases hπ⟩)
    (fun s _ => by intro π hπ; cases hπ) (fun G hG => ?_) fun G hG => List.mem_map.mpr ⟨G,hG,rfl⟩
  · rw [← Cara.traeEn]
    refine hd.1 _ ?_
    show _ ∈ mg_pCaras F
    rw [← mg_traeCaras F mallas]; exact List.mem_map.mpr ⟨G,hG,rfl⟩
  · show _ ∈ mg_pMuros F
    rw [← mg_traeMuros F mallas]; exact List.mem_map.mpr ⟨G,hG,rfl⟩

/-! ## 2. La red de la línea -/

def mg_uMuros : Fam → List (Cara Unit)
  | .D => [mg_u 1 0 0,mg_u 1 (-1) 0,mg_u 1 1 0]
  | .A => [mg_u 1 (-1) 1,mg_u 1 0 0,mg_u 1 (-2) 2]
  | _ => []

theorem mg_sola [DecidableEq Unit] : (Pi.single () 1 : Unit → ℤ) = fun _ => 1 := by
  funext u; cases u; exact Pi.single_eq_same _ _

theorem mg_rangoMuros (F : Fam) : rangoMuros F () = mg_uMuros F := by
  cases F <;> simp only [rangoMuros,mg_uMuros,mg_u,mg_sola]

theorem mg_uDentro (F : Fam) (mallas : List (Cara Unit)) (n : ℕ) (x : Unit → ℤ) :
    (redLinea F mallas).dentro n x ↔ x () ∈ lineasFis n F := by
  cases F <;>
  · simp only [Red.dentro,redLinea,rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,Cara.en,afin,univ_unique,sum_singleton,lineasFis,mem_Ico,mem_Ioo]
    have u : (default : Unit) = () := rfl
    simp only [u,Pi.single_eq_same]
    generalize x () = y
    omega

/-! ## 3. Los pasos de q -/

/-- El paso s de la línea se completa con el paso de q paralelo al extremo inferior de la línea, y el paso t con
el paralelo al superior. Lejos de los muros de la línea manda siempre la misma cara en cada extremo; cerca de
uno, s y t son paralelos a él, y las dos caras de cada extremo son paralelas a la vez: en D = 0 y en A = n − 1
los pasos son 0 y 2. En una línea corta los dos pasos coinciden. -/
theorem mg_pExtremos (F : Fam) (B : ℕ) : ∃ P : ℕ, ∀ Q : ℕ, ∃ (M : ℤ) (N : ℕ), ∀ n ≥ N, ∀ x s t : Unit → ℤ,
    (∀ v, |s v| ≤ B) → (∀ v, |t v| ≤ B) → x () ∈ lineasFis n F →
    (∀ W ∈ mg_uMuros F, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0)) →
    ∃ p p' : ℤ, |p| ≤ P ∧ |p'| ≤ P ∧ ∀ q, (∀ G ∈ mg_pCaras F, -(Q:ℤ) ≤ G.en n (pon q x)) →
      (∀ G ∈ mg_pCaras F, G.c none ≠ 0 → G.en n (pon q x) ≤ Q → G.sube (pon p s) = 0) ∨
      ∀ G ∈ mg_pCaras F, G.c none ≠ 0 → G.en n (pon q x) ≤ Q → G.sube (pon p' t) = 0 := by
  refine ⟨B+4,fun Q => ⟨2*Q+2,8*Q+8,fun n hn x s t hs ht hx hW => ?_⟩⟩
  have hs := abs_le.mp (hs ())
  have ht := abs_le.mp (ht ())
  have hP : ((B+4:ℕ):ℤ) = B+4 := by push_cast; rfl
  rw [hP]
  have B0 : (0:ℤ) ≤ B := Int.natCast_nonneg B
  cases F
  · refine ⟨0,2,by simp; omega,by simp; omega,fun q hq => ?_⟩
    simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
      mg_pSube,mg_pInterior] at hq ⊢
    omega
  · refine ⟨0,2,by simp; omega,by simp; omega,fun q hq => ?_⟩
    simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
      mg_pSube,mg_pInterior] at hq ⊢
    omega
  · simp only [mg_uMuros,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_uEn,
      mg_uSube,lt_abs,lineasFis,mem_Ioo] at hW hx
    by_cases c1 : 2*(Q:ℤ)+2 < x ()
    · refine ⟨0,2-t (),by rw [abs_le]; omega,by rw [abs_le]; omega,fun q hq => ?_⟩
      simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
        mg_pSube,mg_pInterior] at hq ⊢
      omega
    · by_cases c2 : x () < -(2*(Q:ℤ)+2)
      · refine ⟨-s (),2,by rw [abs_le]; omega,by rw [abs_le]; omega,fun q hq => ?_⟩
        simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
          mg_pSube,mg_pInterior] at hq ⊢
        omega
      · refine ⟨0,2,by rw [abs_le]; omega,by rw [abs_le]; omega,fun q hq => ?_⟩
        simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
          mg_pSube,mg_pInterior] at hq ⊢
        omega
  · simp only [mg_uMuros,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_uEn,
      mg_uSube,lt_abs,lineasFis,mem_Ico] at hW hx
    by_cases c1 : x () - (n-1) < -(2*(Q:ℤ)+2)
    · refine ⟨0,t (),by rw [abs_le]; omega,by rw [abs_le]; omega,fun q hq => ?_⟩
      simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
        mg_pSube,mg_pInterior] at hq ⊢
      omega
    · by_cases c2 : 2*(Q:ℤ)+2 < x () - (n-1)
      · refine ⟨s ()-2,2,by rw [abs_le]; omega,by rw [abs_le]; omega,fun q hq => ?_⟩
        simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
          mg_pSube,mg_pInterior] at hq ⊢
        omega
      · refine ⟨0,2,by rw [abs_le]; omega,by rw [abs_le]; omega,fun q hq => ?_⟩
        simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mg_pEn,
          mg_pSube,mg_pInterior] at hq ⊢
        omega

/-! ## 4. Los datos del lema general y la ley -/

/-- Con la línea quieta hay un paso paralelo si el coeficiente de q divide a lo que sube la forma. -/
theorem mg_hayPaso {G : Cara (Option Unit)} (h : G.c none ∣ 2*G.a) : ∃ p, G.sube (pon p fun _ => 0) = 0 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨-c,?_⟩
  rw [mg_subePon]
  have : (mg_res G).sube (fun _ => 0) = 2*G.a := by simp [Cara.sube,mg_res]
  rw [this,hc]; ring

theorem mg_pDatos (F : Fam) {mallas : List (Cara Bool)} (hm : ∀ W ∈ mallas, W.c ≠ 0) :
    mg_Datos (mg_pRed F mallas) (redLinea F (mg_mallas (mg_pRed F mallas))) 1 where
  caja n y hn h := by
    have := (mg_pDentro F mallas n (y none) fun v => y (some v)).mp (by rwa [mg_ponEta])
    rw [abs_le]
    cases F <;> simp only [ma_Casilla,Bool.false_eq_true,if_false,if_true] at this <;> push_cast <;>
      constructor <;> omega
  quietas G hG h0 n x hx := by
    rw [mg_uDentro] at hx
    have : ∀ G ∈ mg_pCaras F, G.c none = 0 → 0 ≤ (mg_res G).en n x := by
      cases F <;> simp only [mg_pCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
        and_true,mg_pInterior,mg_pRes,mg_uEn,lineasFis,mem_Ico,mem_Ioo] at hx ⊢ <;> omega
    exact this G hG h0
  licito s _ := by intro π hπ; cases hπ
  paralelo G hG h0 := by
    have : ∀ G ∈ mg_pCaras F ++ mg_pMuros F, G.c none ≠ 0 → G.c none ∣ 2*G.a := by cases F <;> decide
    obtain ⟨p,hp⟩ := mg_hayPaso (this G hG h0)
    exact ⟨p,(by intro π hπ; cases hπ),hp⟩
  muros G hG h0 := by
    show _ ∈ rangoMuros F ()
    rw [mg_rangoMuros]
    have : ∀ G ∈ mg_pMuros F, G.c none = 0 → mg_res G ∈ mg_uMuros F := by
      cases F <;> simp [mg_pMuros,mg_uMuros,mg_pInterior,mg_pRes]
    exact this G hG h0
  mallas G hG h0 := by
    refine mg_mallaEsta (fun W hW h => ?_) hG h0
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    have e1 := congrFun h none
    have e2 := congrFun h (some ())
    simp only [Cara.trae,Fintype.sum_bool,Pi.zero_apply] at e1 e2
    refine hm U hU (funext fun b => ?_)
    cases F <;> simp only [mg_lee,pon,Bool.false_eq_true,if_false,if_true] at e1 e2 <;> cases b <;>
      simp only [Pi.zero_apply] <;> omega
  cruces _ hG _ hG' h := mg_cruceEsta hG hG' h
  extremos B := by
    obtain ⟨P,h⟩ := mg_pExtremos F B
    refine ⟨P,fun Q => ?_⟩
    obtain ⟨M,N,h⟩ := h Q
    refine ⟨M,N,fun n hn x s t hs ht _ _ hx hW => ?_⟩
    obtain ⟨p,p',h1,h2,h3⟩ := h n hn x s t hs ht ((mg_uDentro F _ n x).mp hx)
      (by rw [← mg_rangoMuros]; exact hW)
    exact ⟨p,p',h1,h2,(by intro π hπ; cases hπ),(by intro π hπ; cases hπ),h3⟩

/-- LEY. El margen normalizado de una tabla regular es regular en cada familia. -/
theorem leyMargen : LeyMargen := by
  rintro T ⟨mallas,hm,hT⟩ F
  refine ⟨mg_mallas (mg_pRed F mallas),mg_mallasNo,?_⟩
  refine (congrArg _ (funext fun n => funext fun x => ?_)).mp (mg_general (mg_pDatos F hm) (mg_pRegular hT F))
  unfold ma_Vec
  split_ifs with hx
  · change _ = ma_Mar n (T n) (F,x ())
    rw [ma_unaEtiqueta,smul_eq_mul]
    congr 1
    have s : Function.support (fun q : ℤ =>
        mg_H (mg_pRed F mallas) (fun n y => tablaZ T n (lleva (mg_lee F) y)) n (pon q x)) ⊆
        Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n) := fun q hq => by
      by_contra h
      refine hq (mg_H0 fun hd => h ?_)
      rw [mg_pDentro] at hd
      rw [mem_coe,mem_Icc]
      cases F <;> simp only [ma_Casilla,Bool.false_eq_true,if_false,if_true] at hd <;> push_cast <;>
        constructor <;> omega
    unfold mg_S
    rw [finsum_eq_sum_of_support_subset _ s]
    refine sum_congr rfl fun q _ => ?_
    unfold mg_H
    split_ifs with hd
    · show tablaZ T n (lleva (mg_lee F) (pon q x)) = _
      rw [mg_llevaLee]
    · rw [mg_pDentro] at hd
      unfold tablaZ
      rw [dif_neg hd]
  · have z (q : ℤ) : mg_H (mg_pRed F mallas) (fun n y => tablaZ T n (lleva (mg_lee F) y)) n (pon q x) = 0 := by
      refine mg_H0 fun hd => hx ?_
      rw [mg_pDentro] at hd
      cases F <;> simp only [ma_Casilla,Bool.false_eq_true,if_false,if_true,lineasFis,mem_Ico,
        mem_Ioo] at hd ⊢ <;> omega
    unfold mg_S
    simp only [z,finsum_zero,smul_zero]

end
end ReinasTercero
#print axioms ReinasTercero.leyMargen
