import ReinasLimites.IndicesBase
namespace ReinasLimites
open ReinasRedes ReinasExistencia ReinasOperador Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}
theorem abreCuadradoI (y : TripleI n) (hy : y ∈ indicesCuadrado n) :
    ∃ h a x, a+1*h < n ∧ x+1*h < n ∧ enlazaI 1 (fun _ => 0) y h a x := by
  rw [mem_cuadrado] at hy
  have := y.1.isLt
  have := y.2.1.isLt
  have := y.2.2.isLt
  by_cases hh : y.1.val ≤ y.2.2.val
  · refine ⟨y.2.2.val-y.1.val,y.1.val,y.2.1.val,by omega,by omega,Or.inl ?_⟩
    dsimp only
    refine ⟨?_,?_,?_⟩ <;> omega
  · refine ⟨y.1.val-y.2.2.val,y.2.2.val,y.2.1.val-(y.1.val-y.2.2.val),by omega,by omega,Or.inr ?_⟩
    dsimp only
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem indicesCuadradoBloque : LeyIndicesCuadrado := by
  intro V n
  unfold redCuadrado normalizada red
  refine prismaIndices (by decide : 0 < 1) (d:=fun _ => 0) (fun _ => by dsimp only; omega)
    (indicesCuadrado n) (factorCuadrado V n)
    (fun y => ∏ k : Fin 4, V n (casillaCuadrado n y k).1 (casillaCuadrado n y k).2)
    (1/2) abreCuadradoI ?_
  intro y h a x ha hx he
  simp only [enlazaI,one_mul,add_zero,tsub_zero] at he
  have hy : y ∈ indicesCuadrado n := by rw [mem_cuadrado]; omega
  refine ⟨hy,?_⟩
  dsimp only
  rw [Fin.prod_univ_four]
  simp only [casCuad0,casCuad1,casCuad2,casCuad3,muestraIndice V,colOp y (mem_cuadrado.mp hy),factorCuadrado]
  rcases he with ⟨hi,hj,hk⟩|⟨_,hi,hj,hk⟩
  · rw [hi,hj,hk,show x+(a+h)-a=x+h by omega]
  · rw [hi,hj,hk,show x+h+a-(a+h)=x by omega]
    ring

theorem indiceRomboI (y : TripleI n) (hy : y ∈ indicesRombo n) :
    ∃ h a x, a+2*h < n ∧ x+2*h < n ∧ enlazaI 2 (fun h => h) y h a x := by
  rw [mem_rombo] at hy
  have := y.1.isLt
  have := y.2.1.isLt
  have := y.2.2.isLt
  have hs := semi_eq y
  split_ifs at hs with h
  · refine ⟨semi y,y.1.val,y.2.1.val-semi y,by omega,by omega,Or.inl ?_⟩
    dsimp only
    refine ⟨?_,?_,?_⟩ <;> omega
  · refine ⟨semi y,y.2.2.val,y.2.1.val-semi y,by omega,by omega,Or.inr ?_⟩
    dsimp only
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem indicesRomboBloque : LeyIndicesRombo := by
  intro V n
  unfold redRombo normalizada red
  refine prismaIndices (by decide : 0 < 2) (d:=fun h => h) (fun _ => by dsimp only; omega)
    (indicesRombo n) (factorRombo V n)
    (fun y => ∏ k : Fin 4, V n (casillaRombo n y k).1 (casillaRombo n y k).2)
    (1/2) indiceRomboI ?_
  intro y h a x ha hx he
  simp only [enlazaI] at he
  have hs : semi y = h := by rw [semi_eq]; split <;> omega
  have hm : mitad y = a+h := by rw [mitad_eq]; omega
  have hj : y.2.1.val = x+h := by omega
  have hy : y ∈ indicesRombo n := by rw [mem_rombo]; omega
  have hc := (mem_rombo.mp hy).2
  refine ⟨hy,?_⟩
  dsimp only
  rw [Fin.prod_univ_four]
  simp only [casRombo0 y hc,casRombo1 y hc,muestraIndice V,(casRombo2 y hc).1,
    (casRombo2 y hc).2,(casRombo3 y hc).1,(casRombo3 y hc).2,hs,hm,hj,factorRombo]
  rw [show x+h-h=x by omega,show x+h+h=x+2*h by omega]
  rcases he with ⟨hi,_,hk⟩|⟨_,hi,_,hk⟩
  · rw [hi,hk]
  · rw [hi,hk]
    ring

theorem admisDiferenciaI (y : TripleI n) :
    y ∈ indicesDoble 2 n ↔ y ∈ indicesCuadrado n := by
  simp [indicesDoble,admisible,mem_cuadrado,show (2:Fin 4).val=2 from rfl,Nat.add_comm]

theorem admisSumaI (y : TripleI n) :
    y ∈ indicesDoble 3 n ↔ y.2.2.val ≤ y.1.val + y.2.1.val ∧
       y.1.val+y.2.1.val < n+y.2.2.val := by
  simp [indicesDoble,admisible,show (3:Fin 4).val=3 from rfl]

theorem abreSumaI (y : TripleI n) (hy : y ∈ indicesDoble 3 n) :
    ∃ h a x, a+1*h < n ∧ x+1*h < n ∧ enlazaI 1 (fun h => h) y h a x := by
  rw [admisSumaI] at hy
  have := y.1.isLt
  have := y.2.1.isLt
  have := y.2.2.isLt
  by_cases hh : y.1.val ≤ y.2.2.val
  · refine ⟨y.2.2.val-y.1.val,y.1.val,y.2.1.val-(y.2.2.val-y.1.val),by omega,by omega,Or.inl ?_⟩
    dsimp only
    refine ⟨?_,?_,?_⟩ <;> omega
  · refine ⟨y.1.val-y.2.2.val,y.2.2.val,y.2.1.val,by omega,by omega,Or.inr ?_⟩
    dsimp only
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem productoDobleI (V : ∀ n, Fin n → Fin n → ℝ) (F : Fin 4) (y : TripleI n) :
    (∏ k : Fin 4, V n (casillaDoble F n y k).1 (casillaDoble F n y k).2) =
    muestra V n y.1.val y.2.1.val ^ 2 *
    muestra V n (segundaDoble F n y).1.val (segundaDoble F n y).2.val ^ 2 := by
  rw [Fin.prod_univ_four]
  change V n y.1 y.2.1 * V n y.1 y.2.1 * V n (segundaDoble F n y).1 (segundaDoble F n y).2 *
    V n (segundaDoble F n y).1 (segundaDoble F n y).2 = _
  simp only [muestraIndice V]
  ring

theorem indicesDiferenciaBloque : LeyIndicesDiferencia := by
  intro V n
  unfold redDoble normalizada red
  refine prismaIndices (by decide : 0 < 1) (d:=fun _ => 0) (fun _ => by dsimp only; omega)
    (indicesDoble 2 n) (factorDiferencia V n)
    (fun y => ∏ k : Fin 4, V n (casillaDoble 2 n y k).1 (casillaDoble 2 n y k).2)
    (-9/2) (fun y hy => abreCuadradoI y ((admisDiferenciaI y).mp hy)) ?_
  intro y h a x ha hx he
  simp only [enlazaI,one_mul,add_zero,tsub_zero] at he
  have hc : y.1.val ≤ y.2.2.val+y.2.1.val ∧ y.2.2.val+y.2.1.val < n+y.1.val := by omega
  refine ⟨by rw [admisDiferenciaI,mem_cuadrado]; omega,?_⟩
  dsimp only
  rw [productoDobleI]
  have e : (segundaDoble 2 n y).1.val = y.2.2.val ∧ (segundaDoble 2 n y).2.val =
      y.2.2.val+y.2.1.val-y.1.val := by
    unfold segundaDoble
    rw [if_neg (by decide),if_neg (by decide),if_pos (by decide),dif_pos hc]
    exact ⟨rfl,rfl⟩
  rw [e.1,e.2,factorDiferencia]
  rcases he with ⟨hi,hj,hk⟩|⟨_,hi,hj,hk⟩
  · rw [hi,hj,hk,show a+h+x-a=x+h by omega]
  · rw [hi,hj,hk,show a+(x+h)-(a+h)=x by omega]
    ring

theorem indicesSumaBloque : LeyIndicesSuma := by
  intro V n
  unfold redDoble normalizada red
  refine prismaIndices (by decide : 0 < 1) (d:=fun h => h) (fun _ => by dsimp only; omega)
    (indicesDoble 3 n) (factorSuma V n)
    (fun y => ∏ k : Fin 4, V n (casillaDoble 3 n y k).1 (casillaDoble 3 n y k).2)
    (-9/2) abreSumaI ?_
  intro y h a x ha hx he
  simp only [enlazaI,one_mul,tsub_self,add_zero] at he
  have hc : y.2.2.val ≤ y.1.val+y.2.1.val ∧ y.1.val+y.2.1.val < n+y.2.2.val := by omega
  refine ⟨(admisSumaI y).mpr hc,?_⟩
  dsimp only
  rw [productoDobleI]
  have e : (segundaDoble 3 n y).1.val = y.2.2.val ∧ (segundaDoble 3 n y).2.val =
      y.1.val+y.2.1.val-y.2.2.val := by
    unfold segundaDoble
    rw [if_neg (by decide),if_neg (by decide),if_neg (by decide),dif_pos hc]
    exact ⟨rfl,rfl⟩
  rw [e.1,e.2,factorSuma]
  rcases he with ⟨hi,hj,hk⟩|⟨_,hi,hj,hk⟩
  · rw [hi,hj,hk,show a+(x+h)-(a+h)=x by omega]
  · rw [hi,hj,hk,show a+h+x-a=x+h by omega]
    ring

end
end ReinasLimites
